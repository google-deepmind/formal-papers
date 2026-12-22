module

public import PaperLib.Topology.CategoryTheory.Opposite
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Continuous Natural Transformations, Walking-Arrow Cylinders, and Nerve Products

Develops continuous natural transformations (`CategoryTheory.NatTrans.IsTopologicallyContinuous`,
over `CategoryTheory.NatTrans.totalApp` from `TauCeti.CategoryTheory.Category.QuiverTotal`),
the walking-arrow cylinder equivalence (`CategoryTheory.NatTrans.cylinderFunctor` on `C × Fin 2`),
levelwise product and opposite nerve homeomorphisms
(`CategoryTheory.ComposableArrows.prodHomeomorph`, `CategoryTheory.ComposableArrows.opHomeomorph`,
`TauCeti.topologicalNerveProdIso`), and pair-groupoid nerve coordinates and contraction homotopy
equivalences (`TauCeti.PairGroupoid.nerveHomeomorph`,
`TauCeti.PairGroupoid.fatClassifyingSpaceHomotopyEquivOfContraction`).

## Main declarations

- `CategoryTheory.NatTrans.IsTopologicallyContinuous`,
  `CategoryTheory.NatTrans.isTopologicallyContinuous_id`, `vcomp`, `whiskerLeft`, `whiskerRight`,
  `hcomp`, `isTopologicallyContinuous_inv_iff`.
- `CategoryTheory.NatTrans.cylinderFunctor`,
  `CategoryTheory.NatTrans.isTopologicallyContinuous_cylinderFunctor_iff_all`,
  `CategoryTheory.NatTrans.isTopologicallyContinuous_cylinderFunctor_iff`,
  `CategoryTheory.NatTrans.isTopologicallyContinuous_cylinderFunctor_iff_of_isTopologicalCategory`.
- `CategoryTheory.ComposableArrows.prodHomeomorph`, `CategoryTheory.ComposableArrows.opHomeomorph`,
  `TauCeti.isLimitTopologicalNerveBinaryFan`, `TauCeti.topologicalNerveProdIso`.
- `TauCeti.PairGroupoid.nerveHomeomorph`, `TauCeti.PairGroupoid.fatClassifyingSpaceHomotopy`,
  `TauCeti.PairGroupoid.fatClassifyingSpaceHomotopyEquivOfContraction`,
  `TauCeti.PairGroupoid.fatClassifyingSpaceHomotopyEquivModule`,
  `TauCeti.PairGroupoid.fatClassifyingSpaceHomotopyEquivReal`.
-/

@[expose] public section

open CategoryTheory ContinuousMap Opposite Topology
open scoped CategoryTheory.Prod

namespace CategoryTheory.Functor

/-- The map on total arrows induced by `Prod.fst C D` is continuous for the product arrow topology,
without requiring topologies on the object types. -/
@[fun_prop]
theorem continuous_mapTotal_fst (C D : Type*) [Category C] [Category D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] :
    Continuous (CategoryTheory.Prod.fst C D).toPrefunctor.mapTotal :=
  (continuous_fst.comp (TauCeti.totalProdHomeomorph C D).continuous).congr fun a ↦ by
    rw [Function.comp_apply, TauCeti.totalProdHomeomorph_apply]; rfl

/-- The map on total arrows induced by `Prod.snd C D` is continuous for the product arrow topology,
without requiring topologies on the object types. -/
@[fun_prop]
theorem continuous_mapTotal_snd (C D : Type*) [Category C] [Category D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] :
    Continuous (CategoryTheory.Prod.snd C D).toPrefunctor.mapTotal :=
  (continuous_snd.comp (TauCeti.totalProdHomeomorph C D).continuous).congr fun a ↦ by
    rw [Function.comp_apply, TauCeti.totalProdHomeomorph_apply]; rfl

/-- For any fixed object `z : D`, the left section functor `Prod.sectL C z : C ⥤ C × D` sending
`x ↦ (x, z)` and `f ↦ (f, 𝟙 z)` is topologically continuous. -/
@[simp]
theorem isTopologicallyContinuous_sectL {C D : Type*} [Category C] [Category D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] (z : D) :
    (CategoryTheory.Prod.sectL C z).IsTopologicallyContinuous :=
  ⟨continuous_id.prodMk continuous_const,
    (TauCeti.totalProdHomeomorph C D).isInducing.continuous_iff.mpr <|
      (continuous_id.prodMk (continuous_const (y := (⟨z, z, 𝟙 z⟩ : Quiver.Total D)))).congr
        fun a ↦ by rw [Function.comp_apply, TauCeti.totalProdHomeomorph_apply]; rfl⟩

/-- For any fixed object `x : C`, the right section functor `Prod.sectR x D : D ⥤ C × D` sending
`y ↦ (x, y)` and `g ↦ (𝟙 x, g)` is topologically continuous. -/
@[simp]
theorem isTopologicallyContinuous_sectR {C D : Type*} [Category C] [Category D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] (x : C) :
    (CategoryTheory.Prod.sectR x D).IsTopologicallyContinuous :=
  ⟨continuous_const.prodMk continuous_id,
    (TauCeti.totalProdHomeomorph C D).isInducing.continuous_iff.mpr <|
      ((continuous_const (y := (⟨x, x, 𝟙 x⟩ : Quiver.Total C))).prodMk continuous_id).congr
        fun a ↦ by rw [Function.comp_apply, TauCeti.totalProdHomeomorph_apply]; rfl⟩

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

section ContinuityCalculus

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total D)]

/-- A natural transformation `α : F ⟶ G` is topologically continuous if its total-arrow component
map `α.totalApp : C → Quiver.Total D` is continuous. -/
def IsTopologicallyContinuous {F G : C ⥤ D} (α : F ⟶ G) : Prop :=
  Continuous α.totalApp

/-- Definitional equality for `CategoryTheory.NatTrans.IsTopologicallyContinuous`. -/
theorem isTopologicallyContinuous_def {F G : C ⥤ D} (α : F ⟶ G) :
    α.IsTopologicallyContinuous = Continuous α.totalApp := rfl

/-- Explicit continuity characterization of `CategoryTheory.NatTrans.IsTopologicallyContinuous`. -/
@[simp, grind =]
theorem isTopologicallyContinuous_iff {F G : C ⥤ D} (α : F ⟶ G) :
    α.IsTopologicallyContinuous ↔ Continuous α.totalApp := Iff.rfl

/-- A topologically continuous natural transformation has continuous total-arrow component map. -/
@[fun_prop]
theorem IsTopologicallyContinuous.continuous_totalApp {F G : C ⥤ D} {α : F ⟶ G}
    (hα : α.IsTopologicallyContinuous) : Continuous α.totalApp := hα

/-- If `D` has continuous source and `α : F ⟶ G` is topologically continuous, then `F.obj` is
continuous. -/
theorem IsTopologicallyContinuous.continuous_obj_left [TopologicalSpace D] {F G : C ⥤ D}
    {α : F ⟶ G} (hα : α.IsTopologicallyContinuous)
    (hs : Continuous (Quiver.Total.left : Quiver.Total D → D)) : Continuous F.obj :=
  hs.comp hα.continuous_totalApp

/-- If `D` is a topological category and `α : F ⟶ G` is topologically continuous, then `F.obj` is
continuous. -/
theorem IsTopologicallyContinuous.continuous_obj_left_of_isTopologicalCategory [TopologicalSpace D]
    [IsTopologicalCategory D] {F G : C ⥤ D} {α : F ⟶ G} (hα : α.IsTopologicallyContinuous) :
    Continuous F.obj :=
  hα.continuous_obj_left IsTopologicalCategory.continuous_source

/-- If `D` has continuous target and `α : F ⟶ G` is topologically continuous, then `G.obj` is
continuous. -/
theorem IsTopologicallyContinuous.continuous_obj_right [TopologicalSpace D] {F G : C ⥤ D}
    {α : F ⟶ G} (hα : α.IsTopologicallyContinuous)
    (ht : Continuous (Quiver.Total.right : Quiver.Total D → D)) : Continuous G.obj :=
  ht.comp hα.continuous_totalApp

/-- If `D` is a topological category and `α : F ⟶ G` is topologically continuous, then `G.obj` is
continuous. -/
theorem IsTopologicallyContinuous.continuous_obj_right_of_isTopologicalCategory
    [TopologicalSpace D] [IsTopologicalCategory D] {F G : C ⥤ D} {α : F ⟶ G}
    (hα : α.IsTopologicallyContinuous) : Continuous G.obj :=
  hα.continuous_obj_right IsTopologicalCategory.continuous_target

/-- The identity natural transformation `𝟙 F` is topologically continuous whenever `F.obj` is
continuous and `D` has continuous units. -/
theorem isTopologicallyContinuous_id_of_continuous_unit [TopologicalSpace D] {F : C ⥤ D}
    (hF : Continuous F.obj) (hu : Continuous fun y : D ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total D)) :
    (𝟙 F : F ⟶ F).IsTopologicallyContinuous :=
  hu.comp hF

/-- For a topologically continuous functor `F : C ⥤ D` into a topological category `D`, the
identity natural transformation `𝟙 F` is topologically continuous. -/
theorem isTopologicallyContinuous_id [TopologicalSpace D] [TopologicalSpace (Quiver.Total C)]
    [IsTopologicalCategory D] {F : C ⥤ D} (hF : F.IsTopologicallyContinuous) :
    (𝟙 F : F ⟶ F).IsTopologicallyContinuous :=
  isTopologicallyContinuous_id_of_continuous_unit hF.continuous_obj
    IsTopologicalCategory.continuous_unit

/-- Vertical composition of topologically continuous natural transformations is topologically
continuous whenever `D` has continuous composition on composable pairs. -/
theorem IsTopologicallyContinuous.vcomp_of_continuous_comp {F G H : C ⥤ D} {α : F ⟶ G}
    {β : G ⟶ H} (hα : α.IsTopologicallyContinuous) (hβ : β.IsTopologicallyContinuous)
    (hc : Continuous fun p : {p : Quiver.Total D × Quiver.Total D // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property) :
    (α ≫ β).IsTopologicallyContinuous :=
  (hc.comp ((hα.continuous_totalApp.prodMk hβ.continuous_totalApp).subtype_mk fun _ ↦ rfl)).congr
    fun x ↦ (comp_totalApp α β x).symm

/-- Vertical composition of topologically continuous natural transformations valued in a
topological category `D` is topologically continuous. -/
theorem IsTopologicallyContinuous.vcomp [TopologicalSpace D] [IsTopologicalCategory D]
    {F G H : C ⥤ D} {α : F ⟶ G} {β : G ⟶ H} (hα : α.IsTopologicallyContinuous)
    (hβ : β.IsTopologicallyContinuous) : (α ≫ β).IsTopologicallyContinuous :=
  hα.vcomp_of_continuous_comp hβ IsTopologicalCategory.continuous_comp

/-- Left whiskering `Functor.whiskerLeft K α` preserves topological continuity whenever `K.obj` is
continuous. -/
theorem IsTopologicallyContinuous.whiskerLeft [TopologicalSpace E] {K : E ⥤ C} {F G : C ⥤ D}
    {α : F ⟶ G} (hK : Continuous K.obj) (hα : α.IsTopologicallyContinuous) :
    (Functor.whiskerLeft K α).IsTopologicallyContinuous :=
  hα.continuous_totalApp.comp hK

/-- Right whiskering `Functor.whiskerRight α H` preserves topological continuity whenever `H` is
continuous on total arrows. -/
theorem IsTopologicallyContinuous.whiskerRight [TopologicalSpace (Quiver.Total E)] {F G : C ⥤ D}
    {α : F ⟶ G} {H : D ⥤ E} (hα : α.IsTopologicallyContinuous)
    (hH : Continuous H.toPrefunctor.mapTotal) :
    (Functor.whiskerRight α H).IsTopologicallyContinuous :=
  hH.comp hα.continuous_totalApp

/-- Horizontal composition `α ◫ β` of topologically continuous natural transformations is
topologically continuous whenever `F.obj`, `G'.toPrefunctor.mapTotal`, and composition in `E` are
continuous. -/
theorem IsTopologicallyContinuous.hcomp_of_continuous_comp [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total E)] {F F' : C ⥤ D} {G G' : D ⥤ E}
    {α : F ⟶ F'} {β : G ⟶ G'} (hα : α.IsTopologicallyContinuous)
    (hβ : β.IsTopologicallyContinuous) (hF : Continuous F.obj)
    (hG' : Continuous G'.toPrefunctor.mapTotal)
    (hc : Continuous fun p : {p : Quiver.Total E × Quiver.Total E // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property) :
    (α ◫ β).IsTopologicallyContinuous := by
  have heq : Functor.whiskerLeft F β ≫ Functor.whiskerRight α G' = α ◫ β := by
    ext x; simp
  exact heq ▸ (hβ.whiskerLeft hF).vcomp_of_continuous_comp (hα.whiskerRight hG') hc

/-- Horizontal composition `α ◫ β` of topologically continuous natural transformations between
functors into a topological category `E` is topologically continuous whenever `F` and `G'` are
topologically continuous. -/
theorem IsTopologicallyContinuous.hcomp [TopologicalSpace D] [TopologicalSpace (Quiver.Total C)]
    [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] [IsTopologicalCategory E]
    {F F' : C ⥤ D} {G G' : D ⥤ E} {α : F ⟶ F'} {β : G ⟶ G'}
    (hα : α.IsTopologicallyContinuous) (hβ : β.IsTopologicallyContinuous)
    (hF : F.IsTopologicallyContinuous) (hG' : G'.IsTopologicallyContinuous) :
    (α ◫ β).IsTopologicallyContinuous :=
  hα.hcomp_of_continuous_comp hβ hF.continuous_obj hG'.continuous_mapTotal
    IsTopologicalCategory.continuous_comp

/-- In a groupoid `D` with continuous arrow inversion, if `e.hom` is topologically continuous for a
natural isomorphism `e : F ≅ G`, then `e.inv` is topologically continuous. -/
theorem IsTopologicallyContinuous.iso_inv_of_continuous_inverse [IsGroupoid D] {F G : C ⥤ D}
    {e : F ≅ G} (he : e.hom.IsTopologicallyContinuous)
    (hinv : Continuous fun a : Quiver.Total D ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total D)) :
    e.inv.IsTopologicallyContinuous :=
  (hinv.comp he.continuous_totalApp).congr fun x ↦ by
    rw [Function.comp_apply, ← IsIso.Iso.inv_hom e, inv_totalApp]
    rfl

/-- For a natural isomorphism `e : F ≅ G` valued in a topological groupoid `D`, `e.inv` is
topologically continuous if and only if `e.hom` is topologically continuous. -/
theorem isTopologicallyContinuous_inv_iff [TopologicalSpace D] [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D] {F G : C ⥤ D} (e : F ≅ G) :
    e.inv.IsTopologicallyContinuous ↔ e.hom.IsTopologicallyContinuous :=
  ⟨fun h ↦ h.iso_inv_of_continuous_inverse (e := e.symm)
      TauCeti.IsTopologicalGroupoid.continuous_inverse,
    fun h ↦ h.iso_inv_of_continuous_inverse TauCeti.IsTopologicalGroupoid.continuous_inverse⟩

end ContinuityCalculus

section CylinderFunctor

variable {C D : Type*} [Category C] [Category D]

/-- The cylinder functor `C × Fin 2 ⥤ D` associated to a natural transformation `α : F ⟶ G`,
restricting to `F` on `C × {0}`, to `G` on `C × {1}`, and acting on cross-slice arrows
`(f, 0 ⟶ 1)` as `F.map f ≫ α.app y = α.app x ≫ G.map f`. -/
def cylinderFunctor {F G : C ⥤ D} (α : F ⟶ G) : C × Fin 2 ⥤ D where
  obj
    | (x, ⟨0, _⟩) => F.obj x
    | (x, ⟨1, _⟩) => G.obj x
  map {p q} f :=
    match p, q, f with
    | (_, ⟨0, _⟩), (_, ⟨0, _⟩), f => F.map f.1
    | (_, ⟨0, _⟩), (y, ⟨1, _⟩), f => F.map f.1 ≫ α.app y
    | (_, ⟨1, _⟩), (_, ⟨1, _⟩), f => G.map f.1
    | (_, ⟨1, _⟩), (_, ⟨0, _⟩), f => absurd (Fin.le_def.mp (leOfHom f.2)) (Nat.not_succ_le_zero 0)
  map_id
    | (x, ⟨0, _⟩) => F.map_id x
    | (x, ⟨1, _⟩) => G.map_id x
  map_comp {p q r} f g := by
    rcases p with ⟨x, i⟩
    rcases q with ⟨y, j⟩
    rcases r with ⟨z, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact F.map_comp f.1 g.1
    · dsimp only
      change F.map (f.1 ≫ g.1) ≫ α.app z = F.map f.1 ≫ F.map g.1 ≫ α.app z
      rw [F.map_comp, Category.assoc]
    · exact absurd (Fin.le_def.mp (leOfHom g.2)) (Nat.not_succ_le_zero 0)
    · dsimp only
      change F.map (f.1 ≫ g.1) ≫ α.app z = (F.map f.1 ≫ α.app y) ≫ G.map g.1
      rw [F.map_comp, Category.assoc, α.naturality, Category.assoc]
    · exact absurd (Fin.le_def.mp (leOfHom f.2)) (Nat.not_succ_le_zero 0)
    · exact absurd (Fin.le_def.mp (leOfHom f.2)) (Nat.not_succ_le_zero 0)
    · exact absurd (Fin.le_def.mp (leOfHom g.2)) (Nat.not_succ_le_zero 0)
    · exact G.map_comp f.1 g.1

@[simp, grind =]
theorem cylinderFunctor_obj_zero {F G : C ⥤ D} (α : F ⟶ G) (x : C) :
    α.cylinderFunctor.obj (x, 0) = F.obj x := rfl

@[simp, grind =]
theorem cylinderFunctor_obj_one {F G : C ⥤ D} (α : F ⟶ G) (x : C) :
    α.cylinderFunctor.obj (x, 1) = G.obj x := rfl

@[simp, grind =]
theorem cylinderFunctor_map_zero_zero {F G : C ⥤ D} (α : F ⟶ G) {x y : C} (f : x ⟶ y)
    (h : (0 : Fin 2) ⟶ 0) : α.cylinderFunctor.map (f ×ₘ h) = F.map f := rfl

@[simp, grind =]
theorem cylinderFunctor_map_one_one {F G : C ⥤ D} (α : F ⟶ G) {x y : C} (f : x ⟶ y)
    (h : (1 : Fin 2) ⟶ 1) : α.cylinderFunctor.map (f ×ₘ h) = G.map f := rfl

@[simp, grind =]
theorem cylinderFunctor_map_zero_one {F G : C ⥤ D} (α : F ⟶ G) {x y : C} (f : x ⟶ y)
    (h : (0 : Fin 2) ⟶ 1) : α.cylinderFunctor.map (f ×ₘ h) = F.map f ≫ α.app y := rfl

/-- Restricting `α.cylinderFunctor` along `Prod.sectL C 0` recovers `F`. -/
@[simp, grind =]
theorem sectL_zero_comp_cylinderFunctor {F G : C ⥤ D} (α : F ⟶ G) :
    CategoryTheory.Prod.sectL C (0 : Fin 2) ⋙ α.cylinderFunctor = F := rfl

/-- Restricting `α.cylinderFunctor` along `Prod.sectL C 1` recovers `G`. -/
@[simp, grind =]
theorem sectL_one_comp_cylinderFunctor {F G : C ⥤ D} (α : F ⟶ G) :
    CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ α.cylinderFunctor = G := rfl

variable [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]

/-- Assuming continuous source and units on `C` and continuous composition on `D`, the cylinder
functor `α.cylinderFunctor : C × Fin 2 ⥤ D` (with `Fin 2` carrying its discrete topological
category structure) is topologically continuous if and only if `F`, `G`, and `α` are all
topologically continuous. -/
theorem isTopologicallyContinuous_cylinderFunctor_iff_all
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total D × Quiver.Total D // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    {F G : C ⥤ D} (α : F ⟶ G) :
    α.cylinderFunctor.IsTopologicallyContinuous ↔
      F.IsTopologicallyContinuous ∧ G.IsTopologicallyContinuous ∧ α.IsTopologicallyContinuous := by
  constructor
  · intro hH
    have hF : F.IsTopologicallyContinuous := by
      simpa only [sectL_zero_comp_cylinderFunctor] using
        (Functor.isTopologicallyContinuous_sectL (0 : Fin 2)).comp hH
    have hG : G.IsTopologicallyContinuous := by
      simpa only [sectL_one_comp_cylinderFunctor] using
        (Functor.isTopologicallyContinuous_sectL (1 : Fin 2)).comp hH
    refine ⟨hF, hG, ?_⟩
    rw [isTopologicallyContinuous_iff]
    let ι : C → Quiver.Total (C × Fin 2) := fun x ↦
      (TauCeti.totalProdHomeomorph C (Fin 2)).symm
        (⟨x, x, 𝟙 x⟩, ⟨0, 1, homOfLE (Fin.zero_le 1)⟩)
    have hι : Continuous ι :=
      (TauCeti.totalProdHomeomorph C (Fin 2)).symm.continuous.comp (hu.prodMk continuous_const)
    refine (hH.continuous_mapTotal.comp hι).congr fun x ↦ ?_
    simp only [Function.comp_apply, ι, TauCeti.totalProdHomeomorph_symm_apply,
      Prefunctor.mapTotal_mk]
    change (⟨F.obj x, G.obj x, F.map (𝟙 x) ≫ α.app x⟩ : Quiver.Total D) = α.totalApp x
    rw [F.map_id, Category.id_comp, totalApp_def]
  · rintro ⟨hF, hG, hα⟩
    refine ⟨?_, ?_⟩
    · rw [continuous_prod_of_discrete_right]
      intro i
      fin_cases i
      · exact hF.continuous_obj
      · exact hG.continuous_obj
    · rw [← (TauCeti.totalProdHomeomorph C (Fin 2)).symm.comp_continuous_iff']
      rw [continuous_prod_of_discrete_right]
      rintro ⟨i, j, g⟩
      fin_cases i <;> fin_cases j
      · exact hF.continuous_mapTotal.congr fun a ↦ by
          rw [Function.comp_apply, TauCeti.totalProdHomeomorph_symm_apply]; rfl
      · let pairMap : Quiver.Total C →
            {p : Quiver.Total D × Quiver.Total D // p.1.right = p.2.left} :=
          fun a ↦ ⟨(α.totalApp a.left, G.toPrefunctor.mapTotal a),
            (totalApp_right α a.left).trans (Prefunctor.mapTotal_left G.toPrefunctor a).symm⟩
        have hpair : Continuous pairMap :=
          ((hα.continuous_totalApp.comp hs).prodMk hG.continuous_mapTotal).subtype_mk _
        refine (hc.comp hpair).congr fun ⟨x, y, f⟩ ↦ ?_
        exact (Quiver.Total.comp_congr (totalApp_def α x)
          (Prefunctor.mapTotal_mk G.toPrefunctor f) _ rfl).trans
          ((Quiver.Total.mk_comp_mk (α.app x) (G.map f)).trans
            ((congrArg (Quiver.Total.mk (F.obj x) (G.obj y)) (α.naturality f).symm).trans
              (congrArg α.cylinderFunctor.toPrefunctor.mapTotal
                (TauCeti.totalProdHomeomorph_symm_apply (⟨x, y, f⟩, ⟨0, 1, g⟩))).symm))
      · exact absurd (Fin.le_def.mp (leOfHom g)) (Nat.not_succ_le_zero 0)
      · exact hG.continuous_mapTotal.congr fun a ↦ by
          rw [Function.comp_apply, TauCeti.totalProdHomeomorph_symm_apply]; rfl

/-- Walking-arrow cylinder equivalence: for topologically continuous functors `F, G : C ⥤ D` where
`C` has continuous source and units and `D` has continuous composition, `α : F ⟶ G` is
topologically continuous if and only if `α.cylinderFunctor : C × Fin 2 ⥤ D` is topologically
continuous. -/
theorem isTopologicallyContinuous_cylinderFunctor_iff
    {F G : C ⥤ D} (hF : F.IsTopologicallyContinuous) (hG : G.IsTopologicallyContinuous)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total D × Quiver.Total D // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (α : F ⟶ G) :
    α.cylinderFunctor.IsTopologicallyContinuous ↔ α.IsTopologicallyContinuous :=
  (isTopologicallyContinuous_cylinderFunctor_iff_all hs hu hc α).trans
    ⟨fun ⟨_, _, hα⟩ ↦ hα, fun hα ↦ ⟨hF, hG, hα⟩⟩

/-- Walking-arrow cylinder equivalence for topological categories `C` and `D`: given topologically
continuous functors `F, G : C ⥤ D`, `α.cylinderFunctor` is topologically continuous if and only if
`α` is topologically continuous. -/
theorem isTopologicallyContinuous_cylinderFunctor_iff_of_isTopologicalCategory
    [IsTopologicalCategory C] [IsTopologicalCategory D]
    {F G : C ⥤ D} (hF : F.IsTopologicallyContinuous) (hG : G.IsTopologicallyContinuous)
    (α : F ⟶ G) :
    α.cylinderFunctor.IsTopologicallyContinuous ↔ α.IsTopologicallyContinuous :=
  isTopologicallyContinuous_cylinderFunctor_iff hF hG
    IsTopologicalCategory.continuous_source IsTopologicalCategory.continuous_unit
    IsTopologicalCategory.continuous_comp α

end CylinderFunctor

end CategoryTheory.NatTrans

namespace CategoryTheory.ComposableArrows

section ProductNerve

variable (C D : Type*) [Category C] [Category D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]

/-- For categories `C` and `D` whose total arrows carry topologies, the space of `n`-composable
arrows in `C × D` (with the product total-arrow topology) is canonically homeomorphic to the
product of the spaces of `n`-composable arrows in `C` and `D`. -/
def prodHomeomorph (n : ℕ) :
    ComposableArrows (C × D) n ≃ₜ ComposableArrows C n × ComposableArrows D n where
  toFun F := (((CategoryTheory.Prod.fst C D).mapComposableArrows n).obj F,
    ((CategoryTheory.Prod.snd C D).mapComposableArrows n).obj F)
  invFun p := p.1.prod' p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_mapComposableArrows_obj (Functor.continuous_mapTotal_fst C D)).prodMk
      (continuous_mapComposableArrows_obj (Functor.continuous_mapTotal_snd C D))
  continuous_invFun := continuous_iff.mpr fun i j hij ↦
    ((TauCeti.totalProdHomeomorph C D).symm.continuous.comp
      (((continuous_totalArrow i j hij).comp continuous_fst).prodMk
        ((continuous_totalArrow i j hij).comp continuous_snd))).congr fun p ↦ by
      simp only [Function.comp_apply, totalArrow_def, TauCeti.totalProdHomeomorph_symm_apply]
      rfl

variable {C D}

/-- Inverse formula for `ComposableArrows.prodHomeomorph` via `Functor.prod'`. -/
theorem prodHomeomorph_symm_def (n : ℕ) (p : ComposableArrows C n × ComposableArrows D n) :
    (prodHomeomorph C D n).symm p = p.1.prod' p.2 := rfl

@[simp, grind =]
theorem prodHomeomorph_apply (n : ℕ) (F : ComposableArrows (C × D) n) :
    prodHomeomorph C D n F =
      (((CategoryTheory.Prod.fst C D).mapComposableArrows n).obj F,
        ((CategoryTheory.Prod.snd C D).mapComposableArrows n).obj F) := rfl

@[simp, grind =]
theorem prodHomeomorph_symm_apply_obj (n : ℕ) (p : ComposableArrows C n × ComposableArrows D n)
    (i : Fin (n + 1)) : ((prodHomeomorph C D n).symm p).obj i = (p.1.obj i, p.2.obj i) := rfl

@[simp, grind =]
theorem prodHomeomorph_symm_apply_totalArrow (n : ℕ)
    (p : ComposableArrows C n × ComposableArrows D n) (i j : Fin (n + 1)) (hij : i ≤ j) :
    ((prodHomeomorph C D n).symm p).totalArrow i j hij =
      (TauCeti.totalProdHomeomorph C D).symm (p.1.totalArrow i j hij, p.2.totalArrow i j hij) := by
  rw [totalArrow_def, totalArrow_def, totalArrow_def, TauCeti.totalProdHomeomorph_symm_apply]; rfl

/-- `ComposableArrows.prodHomeomorph` commutes naturally with simplicial poset reindexing
`whiskerLeft`. -/
theorem prodHomeomorph_whiskerLeft {n m : ℕ} (Φ : Fin (n + 1) ⥤ Fin (m + 1))
    (F : ComposableArrows (C × D) m) :
    prodHomeomorph C D n (F.whiskerLeft Φ) =
      ((prodHomeomorph C D m F).1.whiskerLeft Φ, (prodHomeomorph C D m F).2.whiskerLeft Φ) := rfl

/-- `(ComposableArrows.prodHomeomorph C D _).symm` commutes naturally with simplicial poset
reindexing `whiskerLeft`. -/
@[simp, grind =]
theorem whiskerLeft_prodHomeomorph_symm {n m : ℕ} (Φ : Fin (n + 1) ⥤ Fin (m + 1))
    (p : ComposableArrows C m × ComposableArrows D m) :
    ((prodHomeomorph C D m).symm p).whiskerLeft Φ =
      (prodHomeomorph C D n).symm (p.1.whiskerLeft Φ, p.2.whiskerLeft Φ) := rfl

end ProductNerve

section OppositeNerve

variable (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)]

/-- Reversing strings of `n` composable arrows yields a canonical homeomorphism
`ComposableArrows Cᵒᵖ n ≃ₜ ComposableArrows C n` sending the `(i, j)`-arrow to the
`(j.rev, i.rev)`-arrow under `Opposite.totalHomeomorph C`. -/
def opHomeomorph (n : ℕ) : ComposableArrows Cᵒᵖ n ≃ₜ ComposableArrows C n where
  toFun F :=
    { obj i := (F.obj i.rev).unop
      map {i j} hij := (F.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom hij)))).unop
      map_id i := by simp
      map_comp f g := by rw [← unop_comp, ← F.map_comp]; rfl }
  invFun G :=
    { obj i := op (G.obj i.rev)
      map {i j} hij := (G.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom hij)))).op
      map_id i := by simp
      map_comp f g := by rw [← op_comp, ← G.map_comp]; rfl }
  left_inv F := Functor.ext (fun i ↦ congrArg F.obj (Fin.rev_rev i)) fun i j f ↦ by
    change (F.map (homOfLE _)).unop.op = _
    simp only [Quiver.Hom.op_unop]
    rw [← eqToHom_map F (Fin.rev_rev i), ← eqToHom_map F (Fin.rev_rev j).symm,
      ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  right_inv G := Functor.ext (fun i ↦ congrArg G.obj (Fin.rev_rev i)) fun i j f ↦ by
    change (G.map (homOfLE _)).op.unop = _
    simp only [Quiver.Hom.unop_op]
    rw [← eqToHom_map G (Fin.rev_rev i), ← eqToHom_map G (Fin.rev_rev j).symm,
      ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)
  continuous_toFun := continuous_iff.mpr fun i j hij ↦
    ((Opposite.totalHomeomorph C).continuous.comp
      (continuous_totalArrow j.rev i.rev (Fin.rev_le_rev.mpr hij))).congr fun F ↦ by
      rw [Function.comp_apply, totalArrow_def, totalArrow_def, Opposite.totalHomeomorph_apply]
  continuous_invFun := continuous_iff.mpr fun i j hij ↦
    ((Opposite.totalHomeomorph C).symm.continuous.comp
      (continuous_totalArrow j.rev i.rev (Fin.rev_le_rev.mpr hij))).congr fun G ↦ by
      rw [Function.comp_apply, totalArrow_def, totalArrow_def, Opposite.totalHomeomorph_symm_apply]

variable {C}

@[simp, grind =]
theorem opHomeomorph_apply_obj (n : ℕ) (F : ComposableArrows Cᵒᵖ n) (i : Fin (n + 1)) :
    (opHomeomorph C n F).obj i = (F.obj i.rev).unop := rfl

@[simp, grind =]
theorem opHomeomorph_symm_apply_obj (n : ℕ) (G : ComposableArrows C n) (i : Fin (n + 1)) :
    ((opHomeomorph C n).symm G).obj i = op (G.obj i.rev) := rfl

@[simp, grind =]
theorem opHomeomorph_apply_totalArrow (n : ℕ) (F : ComposableArrows Cᵒᵖ n)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    (opHomeomorph C n F).totalArrow i j hij =
      Opposite.totalHomeomorph C (F.totalArrow j.rev i.rev (Fin.rev_le_rev.mpr hij)) := by
  rw [totalArrow_def, totalArrow_def, Opposite.totalHomeomorph_apply]; rfl

@[simp, grind =]
theorem opHomeomorph_symm_apply_totalArrow (n : ℕ) (G : ComposableArrows C n)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    ((opHomeomorph C n).symm G).totalArrow i j hij =
      (Opposite.totalHomeomorph C).symm (G.totalArrow j.rev i.rev (Fin.rev_le_rev.mpr hij)) := by
  rw [totalArrow_def, totalArrow_def, Opposite.totalHomeomorph_symm_apply]; rfl

end OppositeNerve

end CategoryTheory.ComposableArrows

namespace TauCeti

section SimplicialNerveProduct

universe v u

variable (C D : Type u) [Category.{v} C] [Category.{v} D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]

/-- The topological nerve `topologicalNerve (C × D)` together with the two projection maps induced
by `Prod.fst C D` and `Prod.snd C D` is a binary product cone in `SimplexCategoryᵒᵖ ⥤ TopCat`. -/
noncomputable def isLimitTopologicalNerveBinaryFan :
    Limits.IsLimit (Limits.BinaryFan.mk
      (topologicalNerveMap (CategoryTheory.Prod.fst C D) (Functor.continuous_mapTotal_fst C D))
      (topologicalNerveMap (CategoryTheory.Prod.snd C D)
        (Functor.continuous_mapTotal_snd C D))) where
  lift := fun S : Limits.BinaryFan _ _ ↦
    { app Δ := TopCat.ofHom ⟨fun x ↦
        (ComposableArrows.prodHomeomorph C D Δ.unop.len).symm (S.fst.app Δ x, S.snd.app Δ x),
        (ComposableArrows.prodHomeomorph C D Δ.unop.len).symm.continuous.comp
          ((S.fst.app Δ).hom.continuous.prodMk (S.snd.app Δ).hom.continuous)⟩
      naturality Δ Δ' φ := by
        ext x
        have hf : ((S.fst.app Δ x : ComposableArrows C Δ.unop.len)).whiskerLeft
            (SimplexCategory.toCat.map φ.unop).toFunctor = S.fst.app Δ' (S.pt.map φ x) :=
          ConcreteCategory.congr_hom (S.fst.naturality φ).symm x
        have hg : ((S.snd.app Δ x : ComposableArrows D Δ.unop.len)).whiskerLeft
            (SimplexCategory.toCat.map φ.unop).toFunctor = S.snd.app Δ' (S.pt.map φ x) :=
          ConcreteCategory.congr_hom (S.snd.naturality φ).symm x
        exact (congrArg (ComposableArrows.prodHomeomorph C D Δ'.unop.len).symm
          (Prod.ext hf.symm hg.symm)).trans
          (ComposableArrows.whiskerLeft_prodHomeomorph_symm _ _).symm }
  fac := by
    rintro (S : Limits.BinaryFan _ _) ⟨⟨⟩⟩
    · ext Δ x
      exact topologicalNerveMap_app_apply _ _ Δ _
    · ext Δ x
      exact topologicalNerveMap_app_apply _ _ Δ _
  uniq := fun (S : Limits.BinaryFan _ _) m h ↦ by
    ext Δ x
    have h₁ : ((CategoryTheory.Prod.fst C D).mapComposableArrows Δ.unop.len).obj (m.app Δ x) =
        S.fst.app Δ x :=
      (topologicalNerveMap_app_apply _ _ Δ (m.app Δ x)).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h ⟨Limits.WalkingPair.left⟩) Δ) x)
    have h₂ : ((CategoryTheory.Prod.snd C D).mapComposableArrows Δ.unop.len).obj (m.app Δ x) =
        S.snd.app Δ x :=
      (topologicalNerveMap_app_apply _ _ Δ (m.app Δ x)).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h ⟨Limits.WalkingPair.right⟩) Δ) x)
    exact ((ComposableArrows.prodHomeomorph C D Δ.unop.len).symm_apply_apply (m.app Δ x)).symm.trans
      (congrArg (ComposableArrows.prodHomeomorph C D Δ.unop.len).symm (Prod.ext h₁ h₂))

/-- Natural isomorphism of simplicial topological spaces identifying `topologicalNerve (C × D)`
with the binary product `topologicalNerve C ⨯ topologicalNerve D` in
`SimplexCategoryᵒᵖ ⥤ TopCat.{max u v}`. -/
noncomputable def topologicalNerveProdIso :
    topologicalNerve (C × D) ≅ topologicalNerve C ⨯ topologicalNerve D :=
  Limits.IsLimit.conePointUniqueUpToIso (isLimitTopologicalNerveBinaryFan C D)
    (Limits.limit.isLimit _)

/-- Definitional characterization of `TauCeti.topologicalNerveProdIso` via
`TauCeti.isLimitTopologicalNerveBinaryFan`. -/
theorem topologicalNerveProdIso_def :
    topologicalNerveProdIso C D =
      Limits.IsLimit.conePointUniqueUpToIso (isLimitTopologicalNerveBinaryFan C D)
        (Limits.limit.isLimit _) := rfl

@[reassoc (attr := simp)]
theorem topologicalNerveProdIso_hom_fst :
    (topologicalNerveProdIso C D).hom ≫ Limits.prod.fst =
      topologicalNerveMap (CategoryTheory.Prod.fst C D) (Functor.continuous_mapTotal_fst C D) :=
  Limits.IsLimit.conePointUniqueUpToIso_inv_comp (Limits.limit.isLimit _)
    (isLimitTopologicalNerveBinaryFan C D) ⟨Limits.WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem topologicalNerveProdIso_hom_snd :
    (topologicalNerveProdIso C D).hom ≫ Limits.prod.snd =
      topologicalNerveMap (CategoryTheory.Prod.snd C D) (Functor.continuous_mapTotal_snd C D) :=
  Limits.IsLimit.conePointUniqueUpToIso_inv_comp (Limits.limit.isLimit _)
    (isLimitTopologicalNerveBinaryFan C D) ⟨Limits.WalkingPair.right⟩

@[reassoc (attr := simp)]
theorem topologicalNerveProdIso_inv_fst :
    (topologicalNerveProdIso C D).inv ≫
        topologicalNerveMap (CategoryTheory.Prod.fst C D) (Functor.continuous_mapTotal_fst C D) =
      Limits.prod.fst :=
  Limits.IsLimit.conePointUniqueUpToIso_inv_comp (isLimitTopologicalNerveBinaryFan C D)
    (Limits.limit.isLimit _) ⟨Limits.WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem topologicalNerveProdIso_inv_snd :
    (topologicalNerveProdIso C D).inv ≫
        topologicalNerveMap (CategoryTheory.Prod.snd C D) (Functor.continuous_mapTotal_snd C D) =
      Limits.prod.snd :=
  Limits.IsLimit.conePointUniqueUpToIso_inv_comp (isLimitTopologicalNerveBinaryFan C D)
    (Limits.limit.isLimit _) ⟨Limits.WalkingPair.right⟩

end SimplicialNerveProduct

namespace PairGroupoid

/-- For any topological space `X`, the space `ComposableArrows (Codiscrete X) n` of `n`-simplices
of the topological nerve of the pair groupoid is homeomorphic to `(Fin (n + 1) → X)` via vertex
evaluation `F ↦ fun i ↦ (F.obj i).as`. -/
def nerveHomeomorph (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ComposableArrows (Codiscrete X) n ≃ₜ (Fin (n + 1) → X) where
  toFun F i := (F.obj i).as
  invFun v := Codiscrete.functor v
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ by
    simpa only [Function.comp_def, ComposableArrows.totalArrow_self, arrowHomeomorph_apply] using
      continuous_fst.comp ((arrowHomeomorph X).continuous.comp
        (ComposableArrows.continuous_totalArrow i i le_rfl))
  continuous_invFun := ComposableArrows.continuous_iff.mpr fun i j hij ↦
    (arrowHomeomorph X).isInducing.continuous_iff.mpr <|
      ((continuous_apply j (A := fun _ : Fin (n + 1) ↦ X)).prodMk
        (continuous_apply i (A := fun _ : Fin (n + 1) ↦ X))).congr fun v ↦ by
        rw [Function.comp_apply, ComposableArrows.totalArrow_def, arrowHomeomorph_apply]; rfl

/-- Inverse formula for `TauCeti.PairGroupoid.nerveHomeomorph` via `Codiscrete.functor`. -/
theorem nerveHomeomorph_symm_def {X : Type*} [TopologicalSpace X] (n : ℕ)
    (v : Fin (n + 1) → X) : (nerveHomeomorph X n).symm v = Codiscrete.functor v := rfl

@[simp, grind =]
theorem nerveHomeomorph_apply {X : Type*} [TopologicalSpace X] (n : ℕ)
    (F : ComposableArrows (Codiscrete X) n) :
    nerveHomeomorph X n F = fun i ↦ (F.obj i).as := rfl

@[simp, grind =]
theorem nerveHomeomorph_symm_apply_obj {X : Type*} [TopologicalSpace X] (n : ℕ)
    (v : Fin (n + 1) → X) (i : Fin (n + 1)) :
    ((nerveHomeomorph X n).symm v).obj i = Codiscrete.mk (v i) := rfl

/-- `TauCeti.PairGroupoid.nerveHomeomorph` commutes naturally with simplicial poset reindexing
`whiskerLeft`. -/
theorem nerveHomeomorph_whiskerLeft {X : Type*} [TopologicalSpace X] {n m : ℕ}
    (Φ : Fin (n + 1) ⥤ Fin (m + 1)) (F : ComposableArrows (Codiscrete X) m) :
    nerveHomeomorph X n (F.whiskerLeft Φ) = nerveHomeomorph X m F ∘ Φ.obj := rfl

/-- A continuous map `f : X → Y` induces a functor `Codiscrete.functorOfFun f` between pair
groupoids that is continuous on total arrows. -/
@[fun_prop]
theorem continuous_mapTotal_functorOfFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Continuous (Codiscrete.functorOfFun f).toPrefunctor.mapTotal :=
  (arrowHomeomorph Y).isInducing.continuous_iff.mpr <|
    ((hf.comp (continuous_fst.comp (arrowHomeomorph X).continuous)).prodMk
      (hf.comp (continuous_snd.comp (arrowHomeomorph X).continuous))).congr fun a ↦ by
      simp only [Function.comp_apply, arrowHomeomorph_apply]; rfl

/-- The functor `Codiscrete.functorOfFun f : Codiscrete X ⥤ Codiscrete Y` between pair groupoids is
topologically continuous if and only if `f : X → Y` is continuous. -/
@[simp, grind =]
theorem isTopologicallyContinuous_functorOfFun_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    (Codiscrete.functorOfFun f).IsTopologicallyContinuous ↔ Continuous f := by
  rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal]
  refine ⟨fun h ↦ ?_, continuous_mapTotal_functorOfFun⟩
  have hobj : Continuous (Codiscrete.functorOfFun f).obj :=
    ((Functor.isTopologicallyContinuous_iff_continuous_mapTotal _).mpr h).continuous_obj
  exact ((objectHomeomorph Y).continuous.comp
    (hobj.comp (objectHomeomorph X).symm.continuous)).congr fun x ↦ by
    simp only [Function.comp_apply, objectHomeomorph_symm_apply, objectHomeomorph_apply]; rfl

/-- A jointly continuous family `H : T × X → Y` induces functors
`Codiscrete.functorOfFun (H (t, ·))` acting jointly continuously on
`T × Quiver.Total (Codiscrete X)`. -/
theorem continuous_uncurry_mapTotal_functorOfFun {T X Y : Type*} [TopologicalSpace T]
    [TopologicalSpace X] [TopologicalSpace Y] {H : T × X → Y} (hH : Continuous H) :
    Continuous fun p : T × Quiver.Total (Codiscrete X) ↦
      (Codiscrete.functorOfFun (fun x ↦ H (p.1, x))).toPrefunctor.mapTotal p.2 :=
  (arrowHomeomorph Y).isInducing.continuous_iff.mpr <|
    ((hH.comp (continuous_fst.prodMk
        (continuous_fst.comp ((arrowHomeomorph X).continuous.comp continuous_snd)))).prodMk
      (hH.comp (continuous_fst.prodMk
        (continuous_snd.comp ((arrowHomeomorph X).continuous.comp continuous_snd))))).congr
      fun p ↦ by simp only [Function.comp_apply, arrowHomeomorph_apply]; rfl

section ContractionHomotopyEquiv

universe u

/-- A continuous homotopy `H : Homotopy f₀ f₁` between maps `f₀, f₁ : C(X, Y)` induces a homotopy
between the maps on fat classifying spaces of the pair groupoids `Codiscrete X` and
`Codiscrete Y`. -/
noncomputable def fatClassifyingSpaceHomotopy {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁) :
    ContinuousMap.Homotopy
      (fatClassifyingSpaceMap (Codiscrete.functorOfFun f₀)
        (continuous_mapTotal_functorOfFun f₀.continuous)).hom
      (fatClassifyingSpaceMap (Codiscrete.functorOfFun f₁)
        (continuous_mapTotal_functorOfFun f₁.continuous)).hom :=
  (TauCeti.fatClassifyingSpaceHomotopy
    (fun s ↦ Codiscrete.functorOfFun fun x ↦ H (s, x))
    (continuous_uncurry_mapTotal_functorOfFun H.continuous)).cast
    (by congr 2; rw [show (fun x ↦ H (0, x)) = ⇑f₀ from funext H.apply_zero])
    (by congr 2; rw [show (fun x ↦ H (1, x)) = ⇑f₁ from funext H.apply_one])

/-- Action of `TauCeti.PairGroupoid.fatClassifyingSpaceHomotopy` on characteristic simplices. -/
theorem fatClassifyingSpaceHomotopy_apply_ι {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁)
    (s : unitInterval) (n : SemiSimplexCategory)
    (F : ComposableArrows (Codiscrete X) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    fatClassifyingSpaceHomotopy H (s, fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n
        (((Codiscrete.functorOfFun fun x ↦ H (s, x)).mapComposableArrows _).obj F, t) :=
  TauCeti.fatClassifyingSpaceHomotopy_apply_ι _ _ s n F t

/-- If `X` contracts onto a point `x₀ : X` via a continuous homotopy `H` from `ContinuousMap.id X`
to `ContinuousMap.const X x₀`, then the terminal projection `X → PUnit` and the point inclusion
`PUnit → X` at `x₀` induce mutually inverse homotopy equivalences between the fat classifying space
of `Codiscrete X` and that of the one-point pair groupoid `Codiscrete PUnit`. -/
noncomputable def fatClassifyingSpaceHomotopyEquivOfContraction {X : Type u} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    fatClassifyingSpace (Codiscrete X) ≃ₕ fatClassifyingSpace (Codiscrete PUnit.{u + 1}) where
  toFun := (fatClassifyingSpaceMap (Codiscrete.functorOfFun fun _ ↦ PUnit.unit)
    (continuous_mapTotal_functorOfFun continuous_const)).hom
  invFun := (fatClassifyingSpaceMap (Codiscrete.functorOfFun fun _ ↦ x₀)
    (continuous_mapTotal_functorOfFun continuous_const)).hom
  left_inv := ⟨(fatClassifyingSpaceHomotopy H.symm).cast
    (by rw [← TopCat.hom_comp, ← fatClassifyingSpaceMap_comp]; congr 2)
    (by rw [← TopCat.hom_id, ← fatClassifyingSpaceMap_id]; congr 2)⟩
  right_inv := by
    rw [← TopCat.hom_comp, ← fatClassifyingSpaceMap_comp]
    refine ⟨(ContinuousMap.Homotopy.refl _).cast ?_ rfl⟩
    rw [← TopCat.hom_id, ← fatClassifyingSpaceMap_id]
    congr 2

@[simp]
theorem fatClassifyingSpaceHomotopyEquivOfContraction_toFun {X : Type u} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    (fatClassifyingSpaceHomotopyEquivOfContraction x₀ H).toFun =
      (fatClassifyingSpaceMap (Codiscrete.functorOfFun fun _ ↦ PUnit.unit)
        (continuous_mapTotal_functorOfFun continuous_const)).hom := rfl

@[simp]
theorem fatClassifyingSpaceHomotopyEquivOfContraction_invFun {X : Type u} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    (fatClassifyingSpaceHomotopyEquivOfContraction x₀ H).invFun =
      (fatClassifyingSpaceMap (Codiscrete.functorOfFun fun _ ↦ x₀)
        (continuous_mapTotal_functorOfFun continuous_const)).hom := rfl

/-- Evaluation of `fatClassifyingSpaceHomotopyEquivOfContraction` on a characteristic simplex. -/
theorem fatClassifyingSpaceHomotopyEquivOfContraction_apply_ι {X : Type u} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (n : SemiSimplexCategory)
    (F : ComposableArrows (Codiscrete X) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    fatClassifyingSpaceHomotopyEquivOfContraction x₀ H (fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n ((nerveHomeomorph PUnit.{u + 1} _).symm fun _ ↦ PUnit.unit, t) :=
  fatClassifyingSpaceMap_ι _ _ n F t

/-- Evaluation of `(fatClassifyingSpaceHomotopyEquivOfContraction x₀ H).symm` on a simplex. -/
theorem fatClassifyingSpaceHomotopyEquivOfContraction_symm_apply_ι {X : Type u}
    [TopologicalSpace X] (x₀ : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (n : SemiSimplexCategory)
    (F : ComposableArrows (Codiscrete PUnit.{u + 1})
      (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    (fatClassifyingSpaceHomotopyEquivOfContraction x₀ H).symm (fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n ((nerveHomeomorph X _).symm fun _ ↦ x₀, t) :=
  fatClassifyingSpaceMap_ι _ _ n F t

/-- Radial contraction `x ↦ (1 - s) • x` onto `0` gives a homotopy equivalence
`fatClassifyingSpace (Codiscrete E) ≃ₕ fatClassifyingSpace (Codiscrete PUnit)`. -/
noncomputable def fatClassifyingSpaceHomotopyEquivModule (E : Type u) [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] :
    fatClassifyingSpace (Codiscrete E) ≃ₕ fatClassifyingSpace (Codiscrete PUnit.{u + 1}) :=
  fatClassifyingSpaceHomotopyEquivOfContraction (0 : E)
    { toFun p := (unitInterval.symm p.1 : ℝ) • p.2
      continuous_toFun :=
        (continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
          continuous_snd
      map_zero_left x := by simp
      map_one_left x := by simp }

/-- Radial contraction exhibits
`fatClassifyingSpace (Codiscrete ℝ) ≃ₕ fatClassifyingSpace (Codiscrete PUnit)`. -/
noncomputable def fatClassifyingSpaceHomotopyEquivReal :
    fatClassifyingSpace (Codiscrete ℝ) ≃ₕ fatClassifyingSpace (Codiscrete PUnit.{1}) :=
  fatClassifyingSpaceHomotopyEquivModule ℝ

end ContractionHomotopyEquiv
end PairGroupoid
end TauCeti

namespace CategoryTheory.NatTrans
section Witnesses

/-- Order-preserving translation `x ↦ x + 1` as an endofunctor of the thin topological category
`ℝ`. -/
noncomputable def shiftOneFunctor : ℝ ⥤ ℝ :=
  (OrderHom.mk (fun x : ℝ ↦ x + 1) fun _ _ h ↦ add_le_add_left h 1).monotone.functor

@[simp, grind =]
theorem shiftOneFunctor_obj (x : ℝ) : shiftOneFunctor.obj x = x + 1 := rfl

/-- `shiftOneFunctor` is topologically continuous on the preorder topological category `ℝ`. -/
theorem isTopologicallyContinuous_shiftOneFunctor :
    shiftOneFunctor.IsTopologicallyContinuous :=
  ⟨continuous_id.add continuous_const,
    isEmbedding_total_preorder.continuous_iff.mpr <|
      ((continuous_fst.comp isEmbedding_total_preorder.continuous).add continuous_const).prodMk
        ((continuous_snd.comp isEmbedding_total_preorder.continuous).add continuous_const)⟩

/-- Non-invertible natural transformation `𝟭 ℝ ⟶ shiftOneFunctor` on the nontrivial preorder
topological category `ℝ` sending each `x : ℝ` to the inequality arrow `x ≤ x + 1`. -/
noncomputable def leAddOneNatTrans : 𝟭 ℝ ⟶ shiftOneFunctor where
  app x := homOfLE (show x ≤ x + 1 by linarith)

@[simp, grind =]
theorem leAddOneNatTrans_app (x : ℝ) :
    leAddOneNatTrans.app x = homOfLE (show x ≤ x + 1 by linarith) := rfl

/-- `leAddOneNatTrans` is a topologically continuous, non-invertible natural transformation on the
nontrivial topological category `ℝ`, and its cylinder functor on `ℝ × Fin 2` is topologically
continuous. -/
theorem isTopologicallyContinuous_leAddOneNatTrans :
    leAddOneNatTrans.IsTopologicallyContinuous ∧
      ¬ IsIso leAddOneNatTrans ∧
      leAddOneNatTrans.cylinderFunctor.IsTopologicallyContinuous := by
  have hcont : leAddOneNatTrans.IsTopologicallyContinuous :=
    isEmbedding_total_preorder.continuous_iff.mpr
      (continuous_id.prodMk (continuous_id.add continuous_const))
  refine ⟨hcont, ?_, ?_⟩
  · rintro ⟨β, -, -⟩
    have hle : (0 : ℝ) + 1 ≤ 0 := leOfHom (β.app (0 : ℝ))
    linarith
  · exact (isTopologicallyContinuous_cylinderFunctor_iff_of_isTopologicalCategory
      Functor.isTopologicallyContinuous_id isTopologicallyContinuous_shiftOneFunctor
      leAddOneNatTrans).mpr hcont

/-- Step function `ℝ → ℕ` taking value `1` on `(-∞, 0]` and `2` on `(0, ∞)`. -/
noncomputable def stepLabel (r : ℝ) : ℕ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ 1) r + 1

/-- Explicit definition of `stepLabel`. -/
theorem stepLabel_def (r : ℝ) :
    stepLabel r = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ 1) r + 1 := rfl

/-- Discontinuous natural transformation between the topologically continuous constant functor
`Discrete ℝ ⥤ SingleObj ℕ` and itself jumping at `0 : ℝ` from label `1` to label `2`. -/
noncomputable def stepNatTrans :
    (Functor.const (Discrete ℝ)).obj (SingleObj.star ℕ) ⟶
      (Functor.const (Discrete ℝ)).obj (SingleObj.star ℕ) where
  app x := (stepLabel x.as : SingleObj.star ℕ ⟶ SingleObj.star ℕ)
  naturality x y f := by
    obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl : f = 𝟙 x := Subsingleton.elim _ _
    change stepLabel x.as * 1 = 1 * stepLabel x.as
    omega

@[simp, grind =]
theorem stepNatTrans_app (x : Discrete ℝ) :
    stepNatTrans.app x = (stepLabel x.as : SingleObj.star ℕ ⟶ SingleObj.star ℕ) := rfl

/-- Even though both endpoint functors `Discrete ℝ ⥤ SingleObj ℕ` are topologically continuous on
nontrivial topological categories, `stepNatTrans` fails to be topologically continuous (and hence
its cylinder functor on `Discrete ℝ × Fin 2` also fails to be topologically continuous). -/
theorem not_isTopologicallyContinuous_stepNatTrans :
    ((Functor.const (Discrete ℝ)).obj (SingleObj.star ℕ)).IsTopologicallyContinuous ∧
      ¬ stepNatTrans.IsTopologicallyContinuous ∧
      ¬ stepNatTrans.cylinderFunctor.IsTopologicallyContinuous := by
  have hconst : ((Functor.const (Discrete ℝ)).obj (SingleObj.star ℕ)).IsTopologicallyContinuous :=
    ⟨continuous_const,
      (continuous_const (y := (⟨SingleObj.star ℕ, SingleObj.star ℕ, 𝟙 _⟩ :
        Quiver.Total (SingleObj ℕ)))).congr fun _ ↦ rfl⟩
  have hnot : ¬ stepNatTrans.IsTopologicallyContinuous := by
    rw [isTopologicallyContinuous_iff]
    intro hcont
    have hstep : Continuous stepLabel :=
      ((TauCeti.OneObjectGroupoid.arrowHomeomorph ℕ).continuous.comp
        (hcont.comp (TauCeti.UnitGroupoid.objectHomeomorph ℝ).symm.continuous)).congr fun r ↦ by
        rw [Function.comp_apply, Function.comp_apply,
          TauCeti.UnitGroupoid.objectHomeomorph_symm_apply, totalApp_def,
          TauCeti.OneObjectGroupoid.arrowHomeomorph_apply]
        rfl
    have hopen : IsOpen (stepLabel ⁻¹' {(1 : ℕ)}) := (isOpen_discrete {(1 : ℕ)}).preimage hstep
    have hmem0 : (0 : ℝ) ∈ stepLabel ⁻¹' {(1 : ℕ)} := by
      simp [stepLabel]
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hmem0)
    obtain ⟨r, hr0, hrb⟩ := exists_between hab.2
    have hr1 : stepLabel r = 1 := hsub ⟨hab.1.trans hr0, hrb⟩
    have hr2 : stepLabel r = 2 := by
      simp [stepLabel, Set.indicator_of_mem (Set.mem_Ioi.mpr hr0)]
    omega
  refine ⟨hconst, hnot, ?_⟩
  rwa [isTopologicallyContinuous_cylinderFunctor_iff_of_isTopologicalCategory hconst hconst]
end Witnesses
end CategoryTheory.NatTrans
