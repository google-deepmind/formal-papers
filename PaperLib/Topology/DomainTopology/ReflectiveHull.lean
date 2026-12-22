module

public import PaperLib.Topology.DomainTopology.HSober
public import PaperLib.Topology.DomainTopology.Skula
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Reflective Hulls in the Category of $T_0$ Spaces

This module develops replete reflective subcategories of $\mathbf{Top}_0$ (`T0TopCat.{u}`),
their closure under limits and Skula-closed (front-closed / $b$-closed) subspaces in the presence
of a non-$T_1$ space, the existence of the reflective hull $\mathscr{H}(\mathscr{C})$ of a class
$\mathscr{C}$ of $T_0$ spaces containing a non-$T_1$ space (Hou, Li, Miao & Zhao 2023), and the
embedding-puncture criterion guaranteeing $\mathscr{H}(\mathscr{C}) = \mathbf{Top}_0$.

## Main declarations

- `TopologicalSpace.IsReflectiveT0Subcategory`, `TopologicalSpace.isReflectiveT0Subcategory_def`,
  `TopologicalSpace.isReflectiveT0Subcategory_iff`,
  `TopologicalSpace.IsReflectiveT0Subcategory.isClosedUnderIsomorphisms`,
  `TopologicalSpace.IsReflectiveT0Subcategory.congr_homeomorph`,
  `TopologicalSpace.IsReflectiveT0Subcategory.of_reflective`,
  `TopologicalSpace.IsReflectiveT0Subcategory.reflective`,
  `TopologicalSpace.isReflectiveT0Subcategory_top`,
  `TopologicalSpace.SubsetSelection.isReflectiveT0Subcategory_sobProperty`:
  replete reflective full subcategories of `T0TopCat.{u}` and equivalence with
  `CategoryTheory.Reflective P.ι`.
- `TopologicalSpace.IsReflectiveT0Subcategory.isClosedUnderLimitsOfShape`,
  `TopologicalSpace.IsReflectiveT0Subcategory.of_isRetract`,
  `TopologicalSpace.isSkulaClosed_iff_forall_disjoint`,
  `TopologicalSpace.IsSkulaDense`,
  `TopologicalSpace.mem_skulaClosure_iff_forall_open_closed`,
  `TopologicalSpace.IsSkulaDense.eq_of_comp_eq`,
  `TopologicalSpace.IsSkulaDense.injective_nhdsPreimage`,
  `TopologicalSpace.IsReflectiveT0Subcategory.isSkulaClosed_subtype`,
  `TopologicalSpace.isReflectiveT0Subcategory_iInf`:
  closure of replete reflective subcategories of `T0TopCat.{u}` under small limits, retracts,
  Skula-closed ($b$-closed) subspaces (when a non-$T_1$ object is present), and arbitrary
  intersections.
- `TopologicalSpace.reflectiveHullT0`, `TopologicalSpace.reflectiveHullT0_def`,
  `TopologicalSpace.mem_reflectiveHullT0_iff`, `TopologicalSpace.le_reflectiveHullT0`,
  `TopologicalSpace.reflectiveHullT0_minimal`, `TopologicalSpace.reflectiveHullT0_mono`,
  `TopologicalSpace.isReflectiveT0Subcategory_reflectiveHullT0`,
  `TopologicalSpace.reflectiveHullT0_idem_of_exists_not_t1Space`,
  `TopologicalSpace.exists_reflectiveHullT0_of_exists_not_t1Space`:
  the reflective hull operator on `ObjectProperty T0TopCat.{u}` and its existence theorem.
- `TopologicalSpace.reflectiveHullT0_eq_top_of_contains`:
  density criterion showing `reflectiveHullT0 C = ⊤` whenever every $T_0$ space embeds into a
  member of `C` whose single-point complements outside the image also lie in `C`.

## Source correspondence

- Literature references: Gierz et al. (*Continuous Lattices and Domains*, Cambridge Univ. Press,
  2003, Ch. II & V); Baron (*Canad. Math. Bull.* **12**, 1969, 571–572); Hou, Li, Miao & Zhao
  (*Topology Appl.* **337**, 2023, 108632).
- `IsReflectiveT0Subcategory`,
  `isReflectiveT0Subcategory_def`, `isReflectiveT0Subcategory_iff`,
  `IsReflectiveT0Subcategory.isClosedUnderIsomorphisms`,
  `IsReflectiveT0Subcategory.congr_homeomorph`,
  `IsReflectiveT0Subcategory.of_reflective`, `IsReflectiveT0Subcategory.reflective`,
  `isReflectiveT0Subcategory_top`, `SubsetSelection.isReflectiveT0Subcategory_sobProperty`
- `isSkulaClosed_iff_forall_disjoint`,
  `IsSkulaDense`, `isSkulaDense_def`, `isSkulaDense_iff`, `isSkulaDense_iff_denseRange`,
  `mem_skulaClosure_iff_forall_open_closed`, `isSkulaDense_range_skulaClosure`
- `IsSkulaDense.eq_of_comp_eq`,
  `IsSkulaDense.injective_nhdsPreimage`
- `IsReflectiveT0Subcategory.isClosedUnderLimitsOfShape`,
  `IsReflectiveT0Subcategory.of_isRetract`, `IsReflectiveT0Subcategory.isSkulaClosed_subtype`,
  `isReflectiveT0Subcategory_iInf`
- `reflectiveHullT0`, `reflectiveHullT0_def`,
  `mem_reflectiveHullT0_iff`, `le_reflectiveHullT0`, `reflectiveHullT0_minimal`,
  `reflectiveHullT0_mono`
- `isReflectiveT0Subcategory_reflectiveHullT0`,
  `reflectiveHullT0_idem_of_exists_not_t1Space`,
  `exists_reflectiveHullT0_of_exists_not_t1Space`
- `reflectiveHullT0_eq_top_of_contains`
- `exists_nontrivial_isReflectiveT0Subcategory`,
  `not_isReflectiveT0Subcategory_bot`, `isSkulaDense_id`, `not_isSkulaDense_const_bool`

## References

* Ruoxi Chen, Qingguo Li, Longchun Wang, *$PF$-well-filtered spaces*, arXiv:2610.21578 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits Filter Function Set Topology

universe u v w

namespace TopologicalSpace

/-! ### 1. Replete Reflective Subcategories of $\mathbf{Top}_0$ -/

/-- A full subcategory `P : ObjectProperty T0TopCat.{u}` of $\mathbf{Top}_0$ is *replete
reflective* if it is closed under isomorphisms (`P.IsClosedUnderIsomorphisms`) and every $T_0$
space $X$ admits a reflection unit $\mu : X \to K_X$ into some $K_X \in \mathcal{P}$ such that
every continuous map $f : X \to Z$ with $Z \in \mathcal{P}$ factors uniquely as $f = g \circ \mu$
through a continuous map $g : K_X \to Z$. -/
def IsReflectiveT0Subcategory (P : CategoryTheory.ObjectProperty T0TopCat.{u}) : Prop :=
  P.IsClosedUnderIsomorphisms ∧
    ∀ X : T0TopCat.{u}, ∃ (KX : T0TopCat.{u}) (_ : P KX) (μ : C(X.obj, KX.obj)),
      ∀ (Z : T0TopCat.{u}), P Z → ∀ (f : C(X.obj, Z.obj)),
        ∃! g : C(KX.obj, Z.obj), g.comp μ = f

lemma isReflectiveT0Subcategory_def (P : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    IsReflectiveT0Subcategory P ↔
      P.IsClosedUnderIsomorphisms ∧
        ∀ X : T0TopCat.{u}, ∃ (KX : T0TopCat.{u}) (_ : P KX) (μ : C(X.obj, KX.obj)),
          ∀ (Z : T0TopCat.{u}), P Z → ∀ (f : C(X.obj, Z.obj)),
            ∃! g : C(KX.obj, Z.obj), g.comp μ = f :=
  Iff.rfl

@[simp, grind =]
lemma isReflectiveT0Subcategory_iff (P : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    IsReflectiveT0Subcategory P ↔
      P.IsClosedUnderIsomorphisms ∧
        ∀ X : T0TopCat.{u}, ∃ (KX : T0TopCat.{u}) (_ : P KX) (μ : C(X.obj, KX.obj)),
          ∀ (Z : T0TopCat.{u}), P Z → ∀ (f : C(X.obj, Z.obj)),
            ∃! g : C(KX.obj, Z.obj), g.comp μ = f :=
  Iff.rfl

/-- A replete reflective subcategory of `T0TopCat.{u}` is closed under isomorphisms. -/
theorem IsReflectiveT0Subcategory.isClosedUnderIsomorphisms
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P) :
    P.IsClosedUnderIsomorphisms :=
  hP.1

private def isoT0TopCatOfHomeomorph {X Y : T0TopCat.{u}} (e : X.obj ≃ₜ Y.obj) : X ≅ Y where
  hom := ObjectProperty.homMk (TopCat.ofHom ⟨e, e.continuous⟩)
  inv := ObjectProperty.homMk (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
  hom_inv_id := ObjectProperty.hom_ext _ <|
    ConcreteCategory.hom_ext _ _ fun x ↦ e.symm_apply_apply x
  inv_hom_id := ObjectProperty.hom_ext _ <|
    ConcreteCategory.hom_ext _ _ fun y ↦ e.apply_symm_apply y

/-- Replete reflective subcategories of `T0TopCat.{u}` are invariant under homeomorphism. -/
theorem IsReflectiveT0Subcategory.congr_homeomorph
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P)
    {X Y : T0TopCat.{u}} (e : X.obj ≃ₜ Y.obj) : P X ↔ P Y :=
  ⟨fun hX ↦ hP.isClosedUnderIsomorphisms.of_iso (isoT0TopCatOfHomeomorph e) hX,
    fun hY ↦ hP.isClosedUnderIsomorphisms.of_iso (isoT0TopCatOfHomeomorph e.symm) hY⟩

/-- Every replete full subcategory of `T0TopCat.{u}` whose inclusion functor `P.ι` is
`CategoryTheory.Reflective` satisfies `IsReflectiveT0Subcategory P`. -/
theorem IsReflectiveT0Subcategory.of_reflective
    (P : CategoryTheory.ObjectProperty T0TopCat.{u}) [P.IsClosedUnderIsomorphisms]
    [CategoryTheory.Reflective P.ι] : IsReflectiveT0Subcategory P := by
  refine ⟨inferInstance, fun X ↦ ?_⟩
  let L := CategoryTheory.reflector P.ι
  let adj := CategoryTheory.reflectorAdjunction P.ι
  let KX : T0TopCat.{u} := P.ι.obj (L.obj X)
  refine ⟨KX, (L.obj X).property, (adj.unit.app X).hom.hom, fun Z hZ f ↦ ?_⟩
  let Z' : P.FullSubcategory := ⟨Z, hZ⟩
  let fHom : X ⟶ P.ι.obj Z' := ObjectProperty.homMk (TopCat.ofHom f)
  let gHom : L.obj X ⟶ Z' := (adj.homEquiv X Z').symm fHom
  have hcomp : adj.unit.app X ≫ P.ι.map gHom = fHom :=
    (adj.homEquiv_unit X Z' gHom).symm.trans ((adj.homEquiv X Z').apply_symm_apply fHom)
  refine ⟨(P.ι.map gHom).hom.hom, ?_, fun g hg ↦ ?_⟩
  · ext x
    exact congrArg (fun k : X ⟶ P.ι.obj Z' ↦ k.hom x) hcomp
  · let g' : P.ι.obj (L.obj X) ⟶ P.ι.obj Z' := ObjectProperty.homMk (TopCat.ofHom g)
    have hunit : adj.unit.app X ≫ g' = fHom :=
      ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun x ↦ congrArg (fun k ↦ k x) hg
    let ff := P.ι.fullyFaithfulOfReflective
    let gPre : L.obj X ⟶ Z' := ff.preimage g'
    have hgPre_eq : gPre = gHom := by
      apply (adj.homEquiv X Z').injective
      exact (adj.homEquiv_unit X Z' gPre).trans
        ((congrArg (adj.unit.app X ≫ ·) (ff.map_preimage g')).trans
          (hunit.trans ((adj.homEquiv X Z').apply_symm_apply fHom).symm))
    have hg'_eq : g' = P.ι.map gHom := (ff.map_preimage g').symm.trans (congrArg P.ι.map hgPre_eq)
    ext k
    exact congrArg (fun m : P.ι.obj (L.obj X) ⟶ P.ι.obj Z' ↦ m.hom k) hg'_eq

/-- Every `P` satisfying `IsReflectiveT0Subcategory P` yields a `CategoryTheory.Reflective P.ι`
structure. -/
@[instance_reducible]
noncomputable def IsReflectiveT0Subcategory.reflective
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P) :
    CategoryTheory.Reflective P.ι := by
  let _ : P.IsClosedUnderIsomorphisms := hP.isClosedUnderIsomorphisms
  choose K hK μ huniv using hP.2
  let liftHom : ∀ (X : T0TopCat.{u}) (Z : P.FullSubcategory) (f : X ⟶ P.ι.obj Z),
      (⟨K X, hK X⟩ : P.FullSubcategory) ⟶ Z := fun X Z f ↦
    ObjectProperty.homMk (ObjectProperty.homMk (TopCat.ofHom
      (huniv X Z.obj Z.property f.hom.hom).choose))
  have liftHom_spec : ∀ (X : T0TopCat.{u}) (Z : P.FullSubcategory) (f : X ⟶ P.ι.obj Z),
      (P.ι.map (liftHom X Z f)).hom.hom.comp (μ X) = f.hom.hom := fun X Z f ↦
    (huniv X Z.obj Z.property f.hom.hom).choose_spec.1
  have liftHom_uniq : ∀ (X : T0TopCat.{u}) (Z : P.FullSubcategory) (f : X ⟶ P.ι.obj Z)
      (g : (⟨K X, hK X⟩ : P.FullSubcategory) ⟶ Z),
      (P.ι.map g).hom.hom.comp (μ X) = f.hom.hom → g = liftHom X Z f := fun X Z f g hg ↦
    ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun k ↦
      DFunLike.congr_fun
        ((huniv X Z.obj Z.property f.hom.hom).choose_spec.2 (P.ι.map g).hom.hom hg) k
  let L : T0TopCat.{u} ⥤ P.FullSubcategory :=
    { obj := fun X ↦ ⟨K X, hK X⟩
      map := fun {X Y} f ↦
        liftHom X ⟨K Y, hK Y⟩ (f ≫ ObjectProperty.homMk (TopCat.ofHom (μ Y)))
      map_id := fun X ↦ (liftHom_uniq X ⟨K X, hK X⟩ _ (𝟙 _) (by ext _; rfl)).symm
      map_comp := fun {X Y Z} f g ↦ (liftHom_uniq X ⟨K Z, hK Z⟩ _
        (liftHom X ⟨K Y, hK Y⟩ (f ≫ ObjectProperty.homMk (TopCat.ofHom (μ Y))) ≫
          liftHom Y ⟨K Z, hK Z⟩ (g ≫ ObjectProperty.homMk (TopCat.ofHom (μ Z)))) (by
        ext x
        have h1 := congrArg (fun m : C(↑Y.obj, ↑(K Z).obj) ↦ m (f.hom x))
          (liftHom_spec Y ⟨K Z, hK Z⟩ (g ≫ ObjectProperty.homMk (TopCat.ofHom (μ Z))))
        have h2 := congrArg (fun m : C(↑X.obj, ↑(K Y).obj) ↦
            ((P.ι.map (liftHom Y ⟨K Z, hK Z⟩
              (g ≫ ObjectProperty.homMk (TopCat.ofHom (μ Z))))).hom.hom (m x)))
          (liftHom_spec X ⟨K Y, hK Y⟩ (f ≫ ObjectProperty.homMk (TopCat.ofHom (μ Y))))
        exact h2.trans h1)).symm }
  let adj : L ⊣ P.ι := Adjunction.mkOfHomEquiv
    { homEquiv := fun X Z ↦
        { toFun := fun g ↦ ObjectProperty.homMk (TopCat.ofHom ((P.ι.map g).hom.hom.comp (μ X)))
          invFun := fun f ↦ liftHom X Z f
          left_inv := fun g ↦ (liftHom_uniq X Z _ g rfl).symm
          right_inv := fun f ↦ ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun x ↦
            DFunLike.congr_fun (liftHom_spec X Z f) x }
      homEquiv_naturality_left_symm := fun {X Y Z} f g ↦ by
        refine (liftHom_uniq X Z _ (L.map f ≫ liftHom Y Z g) ?_).symm
        ext x
        have h1 := congrArg (fun m : C(↑Y.obj, ↑Z.obj.obj) ↦ m (f.hom x))
          (liftHom_spec Y Z g)
        have h2 := congrArg (fun m : C(↑X.obj, ↑(K Y).obj) ↦
            ((P.ι.map (liftHom Y Z g)).hom.hom (m x)))
          (liftHom_spec X ⟨K Y, hK Y⟩ (f ≫ ObjectProperty.homMk (TopCat.ofHom (μ Y))))
        exact h2.trans h1
      homEquiv_naturality_right := fun _ _ ↦ rfl }
  exact { L := L, adj := adj }

/-- The whole category `T0TopCat.{u}` (`⊤`) is a replete reflective subcategory of itself. -/
theorem isReflectiveT0Subcategory_top :
    IsReflectiveT0Subcategory (⊤ : CategoryTheory.ObjectProperty T0TopCat.{u}) :=
  ⟨inferInstance, fun X ↦ ⟨X, trivial, ContinuousMap.id X.obj, fun _ _ f ↦
    ⟨f, ContinuousMap.comp_id f, fun g hg ↦ (ContinuousMap.comp_id g).symm.trans hg⟩⟩⟩

/-- For any $R$-subset system $H$, the full subcategory of $H$-sober spaces `H.sobProperty` is
replete reflective in `T0TopCat.{u}`. -/
theorem SubsetSelection.isReflectiveT0Subcategory_sobProperty {H : SubsetSelection.{u}}
    (hH : H.IsIrreducible) : IsReflectiveT0Subcategory H.sobProperty := by
  let _ := H.reflectiveSobInclusion hH
  exact IsReflectiveT0Subcategory.of_reflective H.sobProperty

/-! ### 2. Closure Under Limits, Retracts, $b$-Closed Subspaces, and Intersections -/

private lemma eq_of_isLimit_π_eq_t0Top {J : Type v} [Category.{w} J] {F : J ⥤ T0TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) {x y : c.pt.obj}
    (h : ∀ j, (c.π.app j).hom x = (c.π.app j).hom y) : x = y := by
  let pt : T0TopCat.{u} := ⟨TopCat.of (ULift.{u} Unit), (t0Property_apply _).mpr inferInstance⟩
  let fx : pt ⟶ c.pt := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ x))
  let fy : pt ⟶ c.pt := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ y))
  exact congrArg (fun g : pt ⟶ c.pt ↦ g.hom ⟨()⟩)
    (hc.hom_ext (f := fx) (f' := fy) fun j ↦ ObjectProperty.hom_ext _ (by ext _; exact h j))

/-- Every replete reflective subcategory of `T0TopCat.{u}` is closed under limits of arbitrary
shape. -/
theorem IsReflectiveT0Subcategory.isClosedUnderLimitsOfShape
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P)
    (J : Type v) [Category.{w} J] : P.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro L ⟨p⟩
    obtain ⟨KL, hKL, μ, huniv⟩ := hP.2 L
    let g : ∀ j : J, C(KL.obj, (p.diag.obj j).obj) := fun j ↦
      (huniv (p.diag.obj j) (p.prop_diag_obj j) (p.π.app j).hom.hom).choose
    have hg_comp : ∀ j : J, (g j).comp μ = (p.π.app j).hom.hom := fun j ↦
      (huniv (p.diag.obj j) (p.prop_diag_obj j) (p.π.app j).hom.hom).choose_spec.1
    have hg_nat : ∀ {j k : J} (u : j ⟶ k), (p.diag.map u).hom.hom.comp (g j) = g k := by
      intro j k u
      refine (huniv (p.diag.obj k) (p.prop_diag_obj k) (p.π.app k).hom.hom).choose_spec.2 _ ?_
      ext x
      have h1 := congrArg (fun m : C(L.obj, (p.diag.obj j).obj) ↦ m x) (hg_comp j)
      have h2 := congrArg (fun m : L ⟶ p.diag.obj k ↦ m.hom x) (p.cone.w u)
      exact (congrArg (p.diag.map u).hom h1).trans h2
    let c' : Cone p.diag :=
      { pt := KL
        π :=
          { app := fun j ↦ ObjectProperty.homMk (TopCat.ofHom (g j))
            naturality := fun _ _ u ↦ ObjectProperty.hom_ext _ (by
              ext x
              exact (congrArg (fun m : C(↑KL.obj, _) ↦ m x) (hg_nat u)).symm) } }
    let r : KL ⟶ L := p.isLimit.lift c'
    have hrμ : r.hom.hom.comp μ = ContinuousMap.id L.obj := by
      ext x
      refine eq_of_isLimit_π_eq_t0Top p.isLimit fun j ↦ ?_
      have h1 := congrArg (fun m : KL ⟶ p.diag.obj j ↦ m.hom (μ x)) (p.isLimit.fac c' j)
      have h2 := congrArg (fun m : C(L.obj, (p.diag.obj j).obj) ↦ m x) (hg_comp j)
      exact h1.trans h2
    have hμr : μ.comp r.hom.hom = ContinuousMap.id KL.obj := by
      refine ((huniv KL hKL μ).choose_spec.2 (μ.comp r.hom.hom) ?_).trans
        ((huniv KL hKL μ).choose_spec.2 (ContinuousMap.id KL.obj) (ContinuousMap.id_comp μ)).symm
      ext x
      exact congrArg μ (congrArg (fun m : C(L.obj, L.obj) ↦ m x) hrμ)
    let e : L.obj ≃ₜ KL.obj :=
      { toFun := μ
        invFun := r.hom.hom
        left_inv := fun x ↦ congrArg (fun m : C(L.obj, L.obj) ↦ m x) hrμ
        right_inv := fun k ↦ congrArg (fun m : C(KL.obj, KL.obj) ↦ m k) hμr
        continuous_toFun := μ.continuous
        continuous_invFun := r.hom.hom.continuous }
    exact (hP.congr_homeomorph e).mpr hKL

/-- Replete reflective subcategories of `T0TopCat.{u}` are closed under retracts. -/
theorem IsReflectiveT0Subcategory.of_isRetract
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P)
    {X Y : T0TopCat.{u}} (hY : P Y) (hXY : IsRetract X.obj Y.obj) : P X := by
  obtain ⟨i, r, hri⟩ := hXY
  obtain ⟨KX, hKX, μ, huniv⟩ := hP.2 X
  obtain ⟨g, hg, _⟩ := huniv Y hY i
  have hrgμ : (r.comp g).comp μ = ContinuousMap.id X.obj := by
    ext x
    have h1 := congrArg (fun m : C(X.obj, Y.obj) ↦ m x) hg
    have h2 := congrArg (fun m : C(X.obj, X.obj) ↦ m x) hri
    exact (congrArg r h1).trans h2
  have hμrg : μ.comp (r.comp g) = ContinuousMap.id KX.obj := by
    refine ((huniv KX hKX μ).choose_spec.2 (μ.comp (r.comp g)) ?_).trans
      ((huniv KX hKX μ).choose_spec.2 (ContinuousMap.id KX.obj) (ContinuousMap.id_comp μ)).symm
    ext x
    exact congrArg μ (congrArg (fun m : C(X.obj, X.obj) ↦ m x) hrgμ)
  let e : X.obj ≃ₜ KX.obj :=
    { toFun := μ
      invFun := r.comp g
      left_inv := fun x ↦ congrArg (fun m : C(X.obj, X.obj) ↦ m x) hrgμ
      right_inv := fun k ↦ congrArg (fun m : C(KX.obj, KX.obj) ↦ m k) hμrg
      continuous_toFun := μ.continuous
      continuous_invFun := (r.comp g).continuous }
  exact (hP.congr_homeomorph e).mpr hKX

/-- Characterization of Skula-closed ($b$-closed / front-closed) subsets: $S \subseteq X$ is
Skula-closed if and only if every $x \notin S$ admits an open set $U$ and a closed set $C$ with
$x \in U \cap C$ and $(U \cap C) \cap S = \emptyset$. -/
theorem isSkulaClosed_iff_forall_disjoint {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsSkulaClosed S ↔
      ∀ ⦃x : X⦄, x ∉ S → ∃ U C : Set X, IsOpen U ∧ IsClosed C ∧ x ∈ U ∧ x ∈ C ∧
        Disjoint (U ∩ C) S := by
  constructor
  · intro hS x hx
    have hopen : @IsOpen X (skulaTopology X) Sᶜ := isSkulaClosed_iff_isSkulaOpen_compl.mp hS
    have hmem : Sᶜ ∈ @nhds X (skulaTopology X) x :=
      @IsOpen.mem_nhds X (skulaTopology X) _ _ hopen hx
    obtain ⟨U, ⟨hU, hxU⟩, hsub⟩ := (hasBasis_nhds_skula x).mem_iff.mp hmem
    exact ⟨U, closure ({x} : Set X), hU, isClosed_closure, hxU,
      subset_closure (Set.mem_singleton x), Set.subset_compl_iff_disjoint_right.mp hsub⟩
  · intro h
    rw [isSkulaClosed_iff_isSkulaOpen_compl, isSkulaOpen_iff]
    refine @isOpen_iff_forall_mem_open X (skulaTopology X) Sᶜ |>.mpr fun x hx ↦ ?_
    obtain ⟨U, C, hU, hC, hxU, hxC, hdisj⟩ := h hx
    exact ⟨U ∩ C, Set.subset_compl_iff_disjoint_right.mpr hdisj,
      @IsOpen.inter X (skulaTopology X) U C
        (isSkulaOpen_iff.mp (isSkulaOpen_of_isOpen hU))
        (isSkulaOpen_iff.mp (isSkulaOpen_of_isClosed hC)),
      ⟨hxU, hxC⟩⟩

/-- Pointwise characterization of the Skula closure `skulaClosure S` in terms of pairs of open
and closed sets. -/
theorem mem_skulaClosure_iff_forall_open_closed {X : Type*} [TopologicalSpace X]
    {S : Set X} {x : X} :
    x ∈ skulaClosure S ↔
      ∀ U C : Set X, IsOpen U → IsClosed C → x ∈ U → x ∈ C →
        (S ∩ (U ∩ C)).Nonempty := by
  rw [mem_skulaClosure_iff]
  constructor
  · intro h U C hU hC hxU hxC
    obtain ⟨y, ⟨hyU, hycl⟩, hyS⟩ := h U hU hxU
    have hcl_sub : closure ({x} : Set X) ⊆ C :=
      closure_minimal (Set.singleton_subset_iff.mpr hxC) hC
    exact ⟨y, hyS, hyU, hcl_sub hycl⟩
  · intro h U hU hxU
    obtain ⟨y, hyS, hyU, hycl⟩ :=
      h U (closure ({x} : Set X)) hU isClosed_closure hxU (subset_closure (Set.mem_singleton x))
    exact ⟨y, ⟨hyU, hycl⟩, hyS⟩

/-- A map $e : X \to Y$ into a topological space is *Skula-dense* (front-dense / $b$-dense) if its
range meets every nonempty intersection $U \cap C$ of an open set $U \subseteq Y$ and a closed set
$C \subseteq Y$. -/
def IsSkulaDense {X Y : Type*} [TopologicalSpace Y] (e : X → Y) : Prop :=
  ∀ ⦃y : Y⦄ ⦃U C : Set Y⦄, IsOpen U → IsClosed C → y ∈ U → y ∈ C →
    ∃ x : X, e x ∈ U ∧ e x ∈ C

/-- Definitional unfolding of `IsSkulaDense`. -/
lemma isSkulaDense_def {X Y : Type*} [TopologicalSpace Y] (e : X → Y) :
    IsSkulaDense e ↔
      ∀ ⦃y : Y⦄ ⦃U C : Set Y⦄, IsOpen U → IsClosed C → y ∈ U → y ∈ C →
        ∃ x : X, e x ∈ U ∧ e x ∈ C :=
  Iff.rfl

/-- Characterization of `IsSkulaDense`. -/
@[simp, grind =]
lemma isSkulaDense_iff {X Y : Type*} [TopologicalSpace Y] (e : X → Y) :
    IsSkulaDense e ↔
      ∀ ⦃y : Y⦄ ⦃U C : Set Y⦄, IsOpen U → IsClosed C → y ∈ U → y ∈ C →
        ∃ x : X, e x ∈ U ∧ e x ∈ C :=
  Iff.rfl

/-- A map $e : X \to Y$ is Skula-dense if and only if it has dense range in the Skula topology
`skulaTopology Y`. -/
theorem isSkulaDense_iff_denseRange {X Y : Type*} [TopologicalSpace Y] (e : X → Y) :
    IsSkulaDense e ↔ @DenseRange Y (skulaTopology Y) X e := by
  have hmem : ∀ y : Y,
      y ∈ @closure Y (skulaTopology Y) (Set.range e) ↔ y ∈ skulaClosure (Set.range e) := by
    intro y
    rw [@mem_closure_iff_nhds_basis Y (skulaTopology Y) _ _ _ _ _ (hasBasis_nhds_skula y),
      mem_skulaClosure_iff]
    exact ⟨fun h U hU hyU ↦ let ⟨z, hz, hzU⟩ := h U ⟨hU, hyU⟩; ⟨z, hzU, hz⟩,
      fun h U ⟨hU, hyU⟩ ↦ let ⟨z, hzU, hz⟩ := h U hU hyU; ⟨z, hz, hzU⟩⟩
  change IsSkulaDense e ↔ ∀ y : Y, y ∈ @closure Y (skulaTopology Y) (Set.range e)
  simp_rw [hmem, mem_skulaClosure_iff_forall_open_closed]
  refine ⟨fun he y U C hU hC hyU hyC ↦ ?_, fun h y U C hU hC hyU hyC ↦ ?_⟩
  · obtain ⟨x, hxU, hxC⟩ := he hU hC hyU hyC
    exact ⟨e x, ⟨x, rfl⟩, hxU, hxC⟩
  · obtain ⟨_, ⟨x, rfl⟩, hxU, hxC⟩ := h y U C hU hC hyU hyC
    exact ⟨x, hxU, hxC⟩

/-- Every Skula-dense ($b$-dense) map $e : X \to Y$ is epimorphic with respect to continuous maps
into $T_0$ spaces. -/
theorem IsSkulaDense.eq_of_comp_eq {X Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T0Space Z] {e : X → Y} (he : IsSkulaDense e)
    {g₁ g₂ : Y → Z} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hcomp : ∀ x : X, g₁ (e x) = g₂ (e x)) : g₁ = g₂ := by
  funext y
  by_contra hne
  have hnot : ¬ Inseparable (g₁ y) (g₂ y) := fun hins ↦ hne hins.eq
  rw [inseparable_iff_forall_isOpen] at hnot
  push Not at hnot
  obtain ⟨W, hW, hiff⟩ := hnot
  rcases hiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx1, hx2⟩ := he (hW.preimage hg₁) (hW.isClosed_compl.preimage hg₂) h1 h2
    exact hx2 (hcomp x ▸ hx1)
  · obtain ⟨x, hx2, hx1⟩ := he (hW.preimage hg₂) (hW.isClosed_compl.preimage hg₁) h2 h1
    exact hx1 (hcomp x ▸ hx2)

/-- Baron's cardinality injection: for a Skula-dense ($b$-dense) map $e : X \to Y$ into a $T_0$
space $Y$, each point $y \in Y$ is uniquely determined by
$\{e^{-1}(U) \mid U \subseteq Y \text{ open}, y \in U\} \subseteq \mathcal{P}(X)$, so
$|Y| \le 2^{2^{|X|}}$. -/
theorem IsSkulaDense.injective_nhdsPreimage {X Y : Type*}
    [TopologicalSpace Y] [T0Space Y] {e : X → Y} (he : IsSkulaDense e) :
    Function.Injective
      (fun y : Y ↦ {S : Set X | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ e ⁻¹' U = S}) := by
  let Φ : Y → Set (Set X) := fun y ↦
    {S : Set X | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ e ⁻¹' U = S}
  change Function.Injective Φ
  intro y₁ y₂ heq
  by_contra hne
  have hnot : ¬ Inseparable y₁ y₂ := fun hins ↦ hne hins.eq
  rw [inseparable_iff_forall_isOpen] at hnot
  push Not at hnot
  obtain ⟨W, hW, hiff⟩ := hnot
  rcases hiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : e ⁻¹' W ∈ Φ y₁ := ⟨W, hW, h1, rfl⟩
    rw [heq] at hmem
    obtain ⟨V, hV, hy₂V, hVW⟩ := hmem
    obtain ⟨x, hxV, hxWc⟩ := he hV hW.isClosed_compl hy₂V h2
    have hxW : x ∈ e ⁻¹' W := hVW ▸ hxV
    exact hxWc hxW
  · have hmem : e ⁻¹' W ∈ Φ y₂ := ⟨W, hW, h2, rfl⟩
    rw [← heq] at hmem
    obtain ⟨V, hV, hy₁V, hVW⟩ := hmem
    obtain ⟨x, hxV, hxWc⟩ := he hV hW.isClosed_compl hy₁V h1
    have hxW : x ∈ e ⁻¹' W := hVW ▸ hxV
    exact hxWc hxW

private lemma subset_skulaClosure {X : Type*} [TopologicalSpace X] (S : Set X) :
    S ⊆ skulaClosure S :=
  fun _ hx ↦ mem_skulaClosure_iff_forall_open_closed.mpr fun _ _ _ _ hxU hxC ↦ ⟨_, hx, hxU, hxC⟩

private lemma isSkulaClosed_skulaClosure {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsSkulaClosed (skulaClosure S) := by
  rw [isSkulaClosed_iff_forall_disjoint]
  intro x hx
  rw [mem_skulaClosure_iff] at hx
  push Not at hx
  obtain ⟨U, hU, hxU, hemp⟩ := hx
  refine ⟨U, closure ({x} : Set X), hU, isClosed_closure, hxU,
    subset_closure (Set.mem_singleton x), Set.disjoint_left.mpr fun y hyUC hyb ↦ ?_⟩
  have hcl : closure ({y} : Set X) ⊆ closure ({x} : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr hyUC.2) isClosed_closure
  obtain ⟨z, ⟨hzU, hzy⟩, hzS⟩ := mem_skulaClosure_iff.mp hyb U hU hyUC.1
  have hne : (U ∩ closure ({x} : Set X) ∩ S).Nonempty := ⟨z, ⟨hzU, hcl hzy⟩, hzS⟩
  rw [hemp] at hne
  exact Set.not_nonempty_empty hne

/-- The corestriction of any map $f : X \to Y$ to the Skula closure of its range is Skula-dense.
-/
lemma isSkulaDense_range_skulaClosure {X Y : Type*} [TopologicalSpace Y]
    {f : X → Y} {e : X → skulaClosure (Set.range f)} (he : ∀ x : X, (e x).val = f x) :
    IsSkulaDense e := by
  intro b Ub Cb hUb hCb hbUb hbCb
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hUb
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.mp hCb
  obtain ⟨_, ⟨x, rfl⟩, hxU, hxC⟩ :=
    mem_skulaClosure_iff_forall_open_closed.mp b.property U C hU hC hbUb hbCb
  exact ⟨x, by simp [he x, hxU], by simp [he x, hxC]⟩

private lemma t0Space_withUpperSet_bool : T0Space (WithUpperSet Bool) :=
  ⟨fun a b hab ↦ WithUpperSet.ofUpperSet_inj.mp (le_antisymm
    (hab.symm.specializes.mem_open
      (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici a)) Set.self_mem_Ici)
    (hab.specializes.mem_open
      (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici b)) Set.self_mem_Ici))⟩

private lemma continuous_indicator_withUpperSet_bool {X : Type*} [TopologicalSpace X]
    {U : Set X} [DecidablePred (· ∈ U)] (hU : IsOpen U) :
    Continuous (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) := by
  rw [continuous_def]; intro S hS; rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hS
  by_cases hf : WithUpperSet.toUpperSet false ∈ S
  · have ht : WithUpperSet.toUpperSet true ∈ S := hS (Bool.false_le true) hf
    rw [show (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) ⁻¹' S = Set.univ by
      ext x; by_cases hx : x ∈ U <;> simp [hx, hf, ht]]; exact isOpen_univ
  · by_cases ht : WithUpperSet.toUpperSet true ∈ S
    · rw [show (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) ⁻¹' S = U by
        ext x; by_cases hx : x ∈ U <;> simp [hx, hf, ht]]; exact hU
    · rw [show (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) ⁻¹' S = ∅ by
        ext x; by_cases hx : x ∈ U <;> simp [hx, hf, ht]]; exact isOpen_empty

private abbrev sierpinskiT0 : T0TopCat.{u} :=
  let _ : T0Space (WithUpperSet Bool) := t0Space_withUpperSet_bool
  let _ : T0Space (ULift.{u} (WithUpperSet Bool)) := Homeomorph.ulift.isEmbedding.t0Space
  ⟨TopCat.of (ULift.{u} (WithUpperSet Bool)), (t0Property_apply _).mpr inferInstance⟩

private lemma not_t1Space_sierpinskiT0 : ¬ T1Space (sierpinskiT0.{u}).obj := by
  intro ht1
  have hcl : IsClosed ({ULift.up (WithUpperSet.toUpperSet true)} :
      Set (ULift.{u} (WithUpperSet Bool))) :=
    @isClosed_singleton _ _ ht1 _
  have hopen : IsOpen (({ULift.up (WithUpperSet.toUpperSet true)} :
      Set (ULift.{u} (WithUpperSet Bool)))ᶜ) :=
    hcl.isOpen_compl
  have hpre : IsOpen (ULift.up ⁻¹' (({ULift.up (WithUpperSet.toUpperSet true)} :
      Set (ULift.{u} (WithUpperSet Bool)))ᶜ)) :=
    hopen.preimage Homeomorph.ulift.symm.continuous
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hpre
  have hmemF : WithUpperSet.toUpperSet false ∈ ULift.up ⁻¹'
      (({ULift.up (WithUpperSet.toUpperSet true)} :
        Set (ULift.{u} (WithUpperSet Bool)))ᶜ) := by
    simp
  have hmemT := hpre (Bool.false_le true) hmemF
  exact hmemT rfl

private lemma sierpinskiT0_mem_of_exists_not_t1Space
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P)
    (hnotT1 : ∃ W₀ : T0TopCat.{u}, P W₀ ∧ ¬ T1Space W₀.obj) : P sierpinskiT0.{u} := by
  classical
  obtain ⟨W₀, hW₀, hnot⟩ := hnotT1
  have hex : ∃ w₀ : W₀.obj, ¬ IsClosed ({w₀} : Set W₀.obj) := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hall⟩
  obtain ⟨w₀, hncl⟩ := hex
  have hne_cl : closure ({w₀} : Set W₀.obj) ≠ {w₀} := fun heq ↦
    hncl (heq ▸ isClosed_closure)
  have hex₁ : ∃ w₁ : W₀.obj, w₁ ∈ closure ({w₀} : Set W₀.obj) ∧ w₁ ≠ w₀ := by
    by_contra hall
    push Not at hall
    apply hne_cl
    exact Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
      subset_closure
  obtain ⟨w₁, hw₁_cl, hne⟩ := hex₁
  have hsub : ∀ U : Set W₀.obj, IsOpen U → w₁ ∈ U → w₀ ∈ U := fun U hU hw₁U ↦ by
    obtain ⟨z, hzU, hz0⟩ := (mem_closure_iff.mp hw₁_cl) U hU hw₁U
    exact (Set.mem_singleton_iff.mp hz0) ▸ hzU
  have hw₀_nmem : w₀ ∉ closure ({w₁} : Set W₀.obj) := by
    intro hmem
    have hcl_eq : closure ({w₀} : Set W₀.obj) = closure ({w₁} : Set W₀.obj) :=
      Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure)
        (closure_minimal (Set.singleton_subset_iff.mpr hw₁_cl) isClosed_closure)
    exact hne (inseparable_iff_closure_eq.mpr hcl_eq.symm).eq
  let F : Set W₀.obj := closure ({w₁} : Set W₀.obj)
  let rFun : W₀.obj → (sierpinskiT0.{u}).obj := fun w ↦
    ULift.up (WithUpperSet.toUpperSet (decide (w ∉ F)))
  have hrCont : Continuous rFun :=
    Homeomorph.ulift.symm.continuous.comp
      (continuous_indicator_withUpperSet_bool isClosed_closure.isOpen_compl)
  let iFun : (sierpinskiT0.{u}).obj → W₀.obj := fun s ↦
    if WithUpperSet.ofUpperSet s.down then w₀ else w₁
  have hiCont : Continuous iFun := by
    rw [continuous_def]; intro U hU
    by_cases hw₁ : w₁ ∈ U
    · have hw₀ : w₀ ∈ U := hsub U hU hw₁
      rw [show iFun ⁻¹' U = Set.univ by
        ext ⟨s⟩; dsimp only [iFun]; cases s with
        | toUpperSet b => cases b <;> simp [hw₀, hw₁]]
      exact isOpen_univ
    · by_cases hw₀ : w₀ ∈ U
      · have hEq : iFun ⁻¹' U = ULift.up '' {WithUpperSet.toUpperSet true} := by
          ext ⟨s⟩; dsimp only [iFun]; cases s with
          | toUpperSet b => cases b <;> simp [hw₀, hw₁]
        rw [hEq]
        refine Homeomorph.ulift.symm.isOpenMap _ ?_
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
        rintro _ _ hle rfl
        exact WithUpperSet.ofUpperSet_inj.mp (Bool.eq_true_of_true_le hle)
      · rw [show iFun ⁻¹' U = ∅ by
          ext ⟨s⟩; dsimp only [iFun]; cases s with
          | toUpperSet b => cases b <;> simp [hw₀, hw₁]]
        exact isOpen_empty
  have hret : IsRetract (sierpinskiT0.{u}).obj W₀.obj := by
    refine ⟨⟨iFun, hiCont⟩, ⟨rFun, hrCont⟩, ContinuousMap.ext fun ⟨s⟩ ↦ ?_⟩
    dsimp only [Function.comp_apply, id_eq, iFun, rFun]
    cases s with
    | toUpperSet b =>
      cases b with
      | false =>
        have hw₁F : w₁ ∈ F := subset_closure (Set.mem_singleton w₁)
        simp [hw₁F]
      | true =>
        dsimp only [F]
        simp [hw₀_nmem]
  exact hP.of_isRetract hW₀ hret

/-- When a replete reflective subcategory `P` of `T0TopCat.{u}` contains a non-$T_1$ space, it is
closed under Skula-closed ($b$-closed) subspaces. -/
theorem IsReflectiveT0Subcategory.isSkulaClosed_subtype
    {P : CategoryTheory.ObjectProperty T0TopCat.{u}} (hP : IsReflectiveT0Subcategory P)
    (hnotT1 : ∃ W₀ : T0TopCat.{u}, P W₀ ∧ ¬ T1Space W₀.obj)
    {Z : T0TopCat.{u}} (hZ : P Z) {B : Set Z.obj} (hB : IsSkulaClosed B) :
    P ⟨TopCat.of B, (t0Property_apply _).mpr inferInstance⟩ := by
  classical
  have hSierp : P sierpinskiT0.{u} := sierpinskiT0_mem_of_exists_not_t1Space hP hnotT1
  let I : Type u := {z : Z.obj // z ∉ B}
  choose U C hU hC hzU hzC hdisj using fun z : I ↦
      (isSkulaClosed_iff_forall_disjoint B).mp hB z.property
  let Q : T0TopCat.{u} := Limits.piObj (fun _ : I ↦ sierpinskiT0.{u})
  have hQ : P Q := by
    have _ : P.IsClosedUnderLimitsOfShape (Discrete I) :=
      hP.isClosedUnderLimitsOfShape (Discrete I)
    exact P.prop_limit (Discrete.functor fun _ : I ↦ sierpinskiT0.{u}) fun ⟨_⟩ ↦ hSierp
  let α : Z ⟶ Q := Limits.Pi.lift fun z : I ↦
    ObjectProperty.homMk (TopCat.ofHom
      ⟨fun y : Z.obj ↦ ULift.up (WithUpperSet.toUpperSet (decide (y ∈ U z ∨ y ∉ C z))),
        Homeomorph.ulift.symm.continuous.comp
          (continuous_indicator_withUpperSet_bool ((hU z).union (hC z).isOpen_compl))⟩)
  let β : Z ⟶ Q := Limits.Pi.lift fun z : I ↦
    ObjectProperty.homMk (TopCat.ofHom
      ⟨fun y : Z.obj ↦ ULift.up (WithUpperSet.toUpperSet (decide (y ∉ C z))),
        Homeomorph.ulift.symm.continuous.comp
          (continuous_indicator_withUpperSet_bool (hC z).isOpen_compl)⟩)
  let BObj : T0TopCat.{u} := ⟨TopCat.of B, (t0Property_apply _).mpr inferInstance⟩
  let ι : BObj ⟶ Z := ObjectProperty.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
  have hι_eq : ι ≫ α = ι ≫ β := by
    refine Limits.Pi.hom_ext _ _ fun z ↦ ?_
    simp only [Category.assoc, α, β]
    refine ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    have hnotUC : b.val ∉ U z ∩ C z := Set.disjoint_right.mp (hdisj z) b.property
    simp only [Bool.decide_or, decide_not, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, TopCat.hom_comp,
      ConcreteCategory.hom_ofHom, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ULift.up.injEq,
      EmbeddingLike.apply_eq_iff_eq, Bool.or_eq_right_iff_imp, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact fun hU' hC' ↦ hnotUC ⟨hU', hC'⟩
  let fork : Fork α β := Fork.ofι ι hι_eq
  have hlim : IsLimit fork := Fork.IsLimit.mk _
    (fun s ↦ by
      have hmemB : ∀ w : s.pt.obj, s.ι.hom w ∈ B := fun w ↦ by
        by_contra hnB
        let z : I := ⟨s.ι.hom w, hnB⟩
        have hcomp := congrArg (fun k : s.pt ⟶ sierpinskiT0.{u} ↦ k.hom w)
          (congrArg (fun m : s.pt ⟶ Q ↦
            m ≫ Limits.Pi.π (fun _ : I ↦ sierpinskiT0.{u}) z) s.condition)
        simp only [Category.assoc, α, β] at hcomp
        have heq_bool : (s.ι.hom w ∈ U z ∨ s.ι.hom w ∉ C z) ↔ s.ι.hom w ∉ C z := by
          have h1 := congrArg
            (fun u : (sierpinskiT0.{u}).obj ↦ WithUpperSet.ofUpperSet u.down) hcomp
          simpa [ObjectProperty.homMk_hom] using h1
        exact (heq_bool.mp (Or.inl (hzU z))) (hzC z)
      exact ObjectProperty.homMk (TopCat.ofHom
        ⟨fun w ↦ ⟨s.ι.hom w, hmemB w⟩, s.ι.hom.hom.continuous.subtype_mk _⟩))
    (fun _ ↦ ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    (fun s m hm ↦ ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun w ↦
      Subtype.ext (congrArg (fun k : s.pt ⟶ Z ↦ k.hom w) hm))
  have _ : P.IsClosedUnderLimitsOfShape WalkingParallelPair :=
    hP.isClosedUnderLimitsOfShape WalkingParallelPair
  exact hP.isClosedUnderIsomorphisms.of_iso (limit.isoLimitCone ⟨_, hlim⟩)
    (P.prop_limit (parallelPair α β) fun j ↦ by cases j <;> assumption)

private structure SmallSkulaDenseExt (X : T0TopCat.{u})
    (H : CategoryTheory.ObjectProperty T0TopCat.{u}) where
  carrier : Set (Set (Set X.obj))
  top : TopologicalSpace carrier
  t0 : @T0Space carrier top
  mem : H ⟨{ carrier := ↑carrier, str := top }, t0⟩
  unit : @ContinuousMap X.obj carrier _ top
  skulaDense : @IsSkulaDense X.obj carrier top unit

/-- Arbitrary intersections of replete reflective subcategories of `T0TopCat.{u}` whose
intersection contains a non-$T_1$ space are replete reflective in `T0TopCat.{u}` (Hou, Li, Miao &
Zhao 2023). -/
theorem isReflectiveT0Subcategory_iInf {ι : Sort w}
    {P : ι → CategoryTheory.ObjectProperty T0TopCat.{u}}
    (hP : ∀ i, IsReflectiveT0Subcategory (P i))
    (hnotT1 : ∃ W₀ : T0TopCat.{u}, (⨅ i, P i) W₀ ∧ ¬ T1Space W₀.obj) :
    IsReflectiveT0Subcategory (⨅ i, P i) := by
  let H : CategoryTheory.ObjectProperty T0TopCat.{u} := ⨅ i, P i
  have hH_mem : ∀ {X : T0TopCat.{u}}, H X ↔ ∀ i, P i X := fun {X} ↦ by
    simp only [H, iInf_apply, iInf_Prop_eq]
  have hH_iso : H.IsClosedUnderIsomorphisms :=
    { of_iso := fun e hX ↦ hH_mem.mpr fun i ↦
        (hP i).isClosedUnderIsomorphisms.of_iso e (hH_mem.mp hX i) }
  have hH_lim : ∀ (J : Type u) [Category.{u} J], H.IsClosedUnderLimitsOfShape J := fun J _ ↦
    { limitsOfShape_le := by
        rintro L ⟨p⟩
        refine hH_mem.mpr fun i ↦ ?_
        have _ : (P i).IsClosedUnderLimitsOfShape J := (hP i).isClosedUnderLimitsOfShape J
        exact (hP i).isClosedUnderIsomorphisms.of_iso (limit.isoLimitCone ⟨_, p.isLimit⟩)
          ((P i).prop_limit p.diag fun j ↦ hH_mem.mp (p.prop_diag_obj j) i) }
  obtain ⟨W₀, hW₀H, hW₀_notT1⟩ := hnotT1
  have hH_skulaClosed : ∀ {Z : T0TopCat.{u}}, H Z → ∀ {B : Set Z.obj}, IsSkulaClosed B →
      H ⟨TopCat.of B, (t0Property_apply _).mpr inferInstance⟩ := fun {Z} hZ {B} hB ↦
    hH_mem.mpr fun i ↦
      (hP i).isSkulaClosed_subtype ⟨W₀, hH_mem.mp hW₀H i, hW₀_notT1⟩
        (hH_mem.mp hZ i) hB
  refine ⟨hH_iso, fun X ↦ ?_⟩
  let Yobj : SmallSkulaDenseExt X H → T0TopCat.{u} := fun j ↦
    ⟨{ carrier := ↑j.carrier, str := j.top }, j.t0⟩
  let PProd : T0TopCat.{u} := Limits.piObj Yobj
  have hPProd : H PProd := by
    have _ : H.IsClosedUnderLimitsOfShape (Discrete (SmallSkulaDenseExt X H)) :=
      hH_lim (Discrete (SmallSkulaDenseExt X H))
    exact H.prop_limit (Discrete.functor Yobj) fun ⟨j⟩ ↦ j.mem
  let Δ : X ⟶ PProd := Limits.Pi.lift fun j : SmallSkulaDenseExt X H ↦ by
    let _ : TopologicalSpace (↑j.carrier) := j.top
    exact ObjectProperty.homMk (TopCat.ofHom j.unit)
  let KSet : Set PProd.obj := skulaClosure (Set.range Δ.hom)
  let KX : T0TopCat.{u} := ⟨TopCat.of KSet, (t0Property_apply _).mpr inferInstance⟩
  have hKX : H KX := hH_skulaClosed hPProd (isSkulaClosed_skulaClosure (Set.range Δ.hom))
  let μ : C(X.obj, KX.obj) :=
    ⟨fun x ↦ ⟨Δ.hom x, subset_skulaClosure (Set.range Δ.hom) ⟨x, rfl⟩⟩,
      Δ.hom.hom.continuous.subtype_mk _⟩
  have hμ_dense : IsSkulaDense μ := isSkulaDense_range_skulaClosure fun _ ↦ rfl
  refine ⟨KX, hKX, μ, fun Z hZ f ↦ ?_⟩
  let BSet : Set Z.obj := skulaClosure (Set.range f)
  let BObj : T0TopCat.{u} := ⟨TopCat.of BSet, (t0Property_apply _).mpr inferInstance⟩
  have hBObj : H BObj := hH_skulaClosed hZ (isSkulaClosed_skulaClosure (Set.range f))
  let e : C(X.obj, BObj.obj) :=
    ⟨fun x ↦ ⟨f x, subset_skulaClosure (Set.range f) ⟨x, rfl⟩⟩, f.continuous.subtype_mk _⟩
  have he_dense : IsSkulaDense e := isSkulaDense_range_skulaClosure fun _ ↦ rfl
  let φ : ↑BObj.obj → Set (Set ↑X.obj) := fun b ↦
    {S : Set ↑X.obj | ∃ U : Set ↑BObj.obj, IsOpen U ∧ b ∈ U ∧ e ⁻¹' U = S}
  have hφ_inj : Function.Injective φ := he_dense.injective_nhdsPreimage
  let S := Set.range φ
  let eqv : ↑BObj.obj ≃ S := Equiv.ofInjective φ hφ_inj
  let τS : TopologicalSpace S := TopologicalSpace.coinduced eqv BObj.obj.str
  have hHomeo : ↑BObj.obj ≃ₜ S :=
    { toEquiv := eqv
      continuous_toFun := continuous_coinduced_rng
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        change IsOpen (eqv ⁻¹' (eqv.symm ⁻¹' U))
        have hpre : eqv ⁻¹' (eqv.symm ⁻¹' U) = U := by
          ext b; simp
        rw [hpre]; exact hU }
  have hT0S : @T0Space S τS := by
    have _ : T0Space ↑BObj.obj := BObj.property
    let _ : TopologicalSpace S := τS
    exact hHomeo.symm.isEmbedding.t0Space
  let SObj : T0TopCat.{u} := ⟨@TopCat.of S τS, hT0S⟩
  have hSObj : H SObj := hH_iso.of_iso (isoT0TopCatOfHomeomorph hHomeo) hBObj
  let unitS : @ContinuousMap X.obj S _ τS :=
    ⟨(hHomeo : ↑BObj.obj → S) ∘ e, hHomeo.continuous.comp e.continuous⟩
  have hunitS_dense : @IsSkulaDense X.obj S τS unitS := by
    intro s Us Cs hUs hCs hsUs hsCs
    have hsUs' : hHomeo.symm s ∈ hHomeo ⁻¹' Us := by
      change hHomeo (hHomeo.symm s) ∈ Us
      rw [hHomeo.apply_symm_apply]
      exact hsUs
    have hsCs' : hHomeo.symm s ∈ hHomeo ⁻¹' Cs := by
      change hHomeo (hHomeo.symm s) ∈ Cs
      rw [hHomeo.apply_symm_apply]
      exact hsCs
    obtain ⟨x, hxU, hxC⟩ := he_dense (hHomeo.continuous.isOpen_preimage Us hUs)
      ((hHomeo.isClosed_preimage (s := Cs)).mpr hCs) hsUs' hsCs'
    exact ⟨x, hxU, hxC⟩
  let j₀ : SmallSkulaDenseExt X H :=
    { carrier := S, top := τS, t0 := hT0S, mem := hSObj, unit := unitS,
      skulaDense := hunitS_dense }
  let g : C(KX.obj, Z.obj) :=
    ⟨fun k ↦ (hHomeo.symm ((Limits.Pi.π Yobj j₀).hom k.val)).val, by
      let _ : TopologicalSpace S := τS
      exact continuous_subtypeVal.comp
        (hHomeo.symm.continuous.comp
          ((Limits.Pi.π Yobj j₀).hom.hom.continuous.comp continuous_subtypeVal))⟩
  have hπ_eq : ∀ x : ↑X.obj, (Limits.Pi.π Yobj j₀).hom (Δ.hom x) = unitS x := fun x ↦ by
    have hcomp : Δ ≫ Limits.Pi.π Yobj j₀ =
        (by
          let _ : TopologicalSpace (↑j₀.carrier) := j₀.top
          exact ObjectProperty.homMk (TopCat.ofHom j₀.unit)) := by
      dsimp only [Δ, Limits.Pi.lift, Limits.Pi.π]
      exact Limits.limit.lift_π _ (⟨j₀⟩ : Discrete (SmallSkulaDenseExt X H))
    exact congrArg (fun m : X ⟶ Yobj j₀ ↦ m.hom x) hcomp
  refine ⟨g, ?_, fun g' hg' ↦ ?_⟩
  · ext x
    have hπ := hπ_eq x
    have hsymm : hHomeo.symm (unitS x) = e x := hHomeo.symm_apply_apply (e x)
    simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk, μ, hπ, hsymm, e]
  · ext k
    exact congrFun (hμ_dense.eq_of_comp_eq g'.continuous g.continuous fun x ↦ by
      have h1 := congrArg (fun m : C(X.obj, Z.obj) ↦ m x) hg'
      have hπ := hπ_eq x
      have hsymm : hHomeo.symm (unitS x) = e x := hHomeo.symm_apply_apply (e x)
      exact h1.trans (by
        simp only [g, ContinuousMap.coe_mk, μ, hπ, hsymm, e])) k

/-! ### 3. The Reflective Hull Operator and Existence Theorem -/

/-- The reflective hull `reflectiveHullT0 C` of an object property `C : ObjectProperty T0TopCat.{u}`
is the intersection of all replete reflective subcategories of `T0TopCat.{u}` containing `C`. -/
def reflectiveHullT0 (C : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    CategoryTheory.ObjectProperty T0TopCat.{u} :=
  ⨅ (P : CategoryTheory.ObjectProperty T0TopCat.{u}),
    ⨅ (_ : C ≤ P), ⨅ (_ : IsReflectiveT0Subcategory P), P

@[simp, grind =]
lemma mem_reflectiveHullT0_iff (C : CategoryTheory.ObjectProperty T0TopCat.{u})
    (X : T0TopCat.{u}) :
    reflectiveHullT0 C X ↔
      ∀ P : CategoryTheory.ObjectProperty T0TopCat.{u},
        C ≤ P → IsReflectiveT0Subcategory P → P X := by
  simp only [reflectiveHullT0, iInf_apply, iInf_Prop_eq]

lemma reflectiveHullT0_def (C : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    reflectiveHullT0 C =
      ⨅ (P : CategoryTheory.ObjectProperty T0TopCat.{u}),
        ⨅ (_ : C ≤ P), ⨅ (_ : IsReflectiveT0Subcategory P), P := by
  ext X
  simp only [mem_reflectiveHullT0_iff, iInf_apply, iInf_Prop_eq]

/-- Every object in `C` belongs to `reflectiveHullT0 C`. -/
theorem le_reflectiveHullT0 (C : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    C ≤ reflectiveHullT0 C :=
  fun _ hX ↦ (mem_reflectiveHullT0_iff C _).mpr fun _ hCP _ ↦ hCP _ hX

/-- `reflectiveHullT0 C` is contained in every replete reflective subcategory `P` containing `C`.
-/
theorem reflectiveHullT0_minimal {C P : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (hCP : C ≤ P) (hP : IsReflectiveT0Subcategory P) :
    reflectiveHullT0 C ≤ P :=
  fun _ hX ↦ (mem_reflectiveHullT0_iff C _).mp hX P hCP hP

/-- Monotonicity of `reflectiveHullT0`: if `C₁ ≤ C₂`, then
`reflectiveHullT0 C₁ ≤ reflectiveHullT0 C₂`. -/
theorem reflectiveHullT0_mono {C₁ C₂ : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : C₁ ≤ C₂) : reflectiveHullT0 C₁ ≤ reflectiveHullT0 C₂ :=
  fun _ hX ↦ (mem_reflectiveHullT0_iff C₂ _).mpr fun P hC₂P hP ↦
    (mem_reflectiveHullT0_iff C₁ _).mp hX P (h.trans hC₂P) hP

/-- Whenever `C` contains a non-$T_1$ $T_0$-space, `reflectiveHullT0 C` is a replete reflective
subcategory of `T0TopCat.{u}`. -/
theorem isReflectiveT0Subcategory_reflectiveHullT0
    {C : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : ∃ X : T0TopCat.{u}, C X ∧ ¬ T1Space X.obj) :
    IsReflectiveT0Subcategory (reflectiveHullT0 C) := by
  obtain ⟨X₀, hX₀, hnotT1⟩ := h
  refine isReflectiveT0Subcategory_iInf (fun P ↦ ?_)
    ⟨X₀, le_reflectiveHullT0 C X₀ hX₀, hnotT1⟩
  by_cases hCP : C ≤ P
  · by_cases hP : IsReflectiveT0Subcategory P
    · rw [iInf_pos hCP, iInf_pos hP]
      exact hP
    · rw [iInf_pos hCP, iInf_neg hP]
      exact isReflectiveT0Subcategory_top
  · rw [iInf_neg hCP]
    exact isReflectiveT0Subcategory_top

/-- Idempotence of `reflectiveHullT0` when `C` contains a non-$T_1$ $T_0$-space. -/
theorem reflectiveHullT0_idem_of_exists_not_t1Space
    {C : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : ∃ X : T0TopCat.{u}, C X ∧ ¬ T1Space X.obj) :
    reflectiveHullT0 (reflectiveHullT0 C) = reflectiveHullT0 C :=
  le_antisymm
    (reflectiveHullT0_minimal le_rfl (isReflectiveT0Subcategory_reflectiveHullT0 h))
    (le_reflectiveHullT0 (reflectiveHullT0 C))

/-- Existence of the reflective hull in $\mathbf{Top}_0$ (Hou, Li, Miao & Zhao 2023): any class
`C` of $T_0$ spaces containing at least one non-$T_1$ space has a smallest replete reflective
subcategory `H` containing `C`. -/
theorem exists_reflectiveHullT0_of_exists_not_t1Space
    {C : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : ∃ X : T0TopCat.{u}, C X ∧ ¬ T1Space X.obj) :
    ∃ H : CategoryTheory.ObjectProperty T0TopCat.{u},
      C ≤ H ∧ IsReflectiveT0Subcategory H ∧
        ∀ P : CategoryTheory.ObjectProperty T0TopCat.{u},
          C ≤ P → IsReflectiveT0Subcategory P → H ≤ P :=
  ⟨reflectiveHullT0 C, le_reflectiveHullT0 C, isReflectiveT0Subcategory_reflectiveHullT0 h,
    fun _ hCP hP ↦ reflectiveHullT0_minimal hCP hP⟩

/-! ### 4. Density Criterion for `reflectiveHullT0 C = ⊤` -/

/-- If every $T_0$ space $X$ embeds into some $Y \in \mathcal{C}$ such that every single-point
complement $Y \setminus \{p\}$ for $p \notin \mathrm{range}(e)$ also lies in $\mathcal{C}$,
then the reflective hull of $\mathcal{C}$ is all of $\mathbf{Top}_0$ (`⊤`). -/
theorem reflectiveHullT0_eq_top_of_contains
    {C : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : ∀ X : T0TopCat.{u}, ∃ (Y : T0TopCat.{u}) (e : X.obj → Y.obj),
      C Y ∧ Topology.IsEmbedding e ∧
      ∀ p : Y.obj, p ∉ Set.range e →
        C ⟨TopCat.of {z : Y.obj // z ≠ p}, (t0Property_apply _).mpr inferInstance⟩) :
    reflectiveHullT0 C = ⊤ := by
  obtain ⟨Y₀, e₀, hY₀, he₀, _⟩ := h sierpinskiT0.{u}
  have hY₀_notT1 : ¬ T1Space Y₀.obj := fun ht1 ↦
    not_t1Space_sierpinskiT0 (he₀.t1Space)
  have hP : IsReflectiveT0Subcategory (reflectiveHullT0 C) :=
    isReflectiveT0Subcategory_reflectiveHullT0 ⟨Y₀, hY₀, hY₀_notT1⟩
  have hCP : C ≤ reflectiveHullT0 C := le_reflectiveHullT0 C
  refine le_antisymm le_top fun X _ ↦ ?_
  obtain ⟨KX, hKX, μ, huniv⟩ := hP.2 X
  obtain ⟨Y, e, hY, he, hp⟩ := h X
  let ec : C(X.obj, Y.obj) := ⟨e, he.continuous⟩
  obtain ⟨f, hfμ, _⟩ := huniv Y (hCP Y hY) ec
  have hrange : Set.range f ⊆ Set.range e := by
    rintro _ ⟨k, rfl⟩
    by_contra hfp
    let p : Y.obj := f k
    let Ap : T0TopCat.{u} :=
      ⟨TopCat.of {z : Y.obj // z ≠ p}, (t0Property_apply _).mpr inferInstance⟩
    let ep : C(X.obj, Ap.obj) :=
      ⟨fun x ↦ ⟨e x, fun hxp ↦ hfp ⟨x, hxp⟩⟩, he.continuous.subtype_mk _⟩
    obtain ⟨fp, hfpμ, _⟩ := huniv Ap (hCP Ap (hp p hfp)) ep
    let valC : C(Ap.obj, Y.obj) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hval_eq : valC.comp fp = f := by
      refine ((huniv Y (hCP Y hY) ec).choose_spec.2 (valC.comp fp) ?_).trans
        ((huniv Y (hCP Y hY) ec).choose_spec.2 f hfμ).symm
      ext x
      exact congrArg Subtype.val (congrArg (fun m : C(X.obj, Ap.obj) ↦ m x) hfpμ)
    have hfk : (fp k).val = p := congrArg (fun m : C(KX.obj, Y.obj) ↦ m k) hval_eq
    exact (fp k).property hfk
  choose r hr using fun k : KX.obj ↦ hrange ⟨k, rfl⟩
  have hrCont : Continuous r :=
    he.isInducing.continuous_iff.mpr (by
      have hcomp : e ∘ r = f := funext hr
      rw [hcomp]; exact f.continuous)
  let rc : C(KX.obj, X.obj) := ⟨r, hrCont⟩
  have hrcμ : rc.comp μ = ContinuousMap.id X.obj := by
    ext x
    apply he.injective
    have h1 := hr (μ x)
    have h2 := congrArg (fun m : C(X.obj, Y.obj) ↦ m x) hfμ
    exact h1.trans h2
  have hμrc : μ.comp rc = ContinuousMap.id KX.obj := by
    refine ((huniv KX hKX μ).choose_spec.2 (μ.comp rc) ?_).trans
      ((huniv KX hKX μ).choose_spec.2 (ContinuousMap.id KX.obj) (ContinuousMap.id_comp μ)).symm
    ext x
    exact congrArg μ (congrArg (fun m : C(X.obj, X.obj) ↦ m x) hrcμ)
  let homeo : X.obj ≃ₜ KX.obj :=
    { toFun := μ
      invFun := rc
      left_inv := fun x ↦ congrArg (fun m : C(X.obj, X.obj) ↦ m x) hrcμ
      right_inv := fun k ↦ congrArg (fun m : C(KX.obj, KX.obj) ↦ m k) hμrc
      continuous_toFun := μ.continuous
      continuous_invFun := rc.continuous }
  exact (hP.congr_homeomorph homeo).mpr hKX

/-! ### 5. Positive and Negative Witnesses -/

/-- Positive concrete witness: for any $R$-subset system $H$, `H.sobProperty` is a replete
reflective subcategory of `T0TopCat.{u}`. -/
theorem exists_nontrivial_isReflectiveT0Subcategory (H : SubsetSelection.{u})
    (hH : H.IsIrreducible) :
    ∃ P : CategoryTheory.ObjectProperty T0TopCat.{u},
      IsReflectiveT0Subcategory P ∧ P ≠ ⊥ := by
  refine ⟨H.sobProperty, H.isReflectiveT0Subcategory_sobProperty hH, fun heq ↦ ?_⟩
  let pt : T0TopCat.{u} := ⟨TopCat.of (ULift.{u} Unit), (t0Property_apply _).mpr inferInstance⟩
  obtain ⟨_, hmem, _, _⟩ := (H.isReflectiveT0Subcategory_sobProperty hH).2 pt
  rw [heq] at hmem
  exact hmem

/-- Negative concrete witness: the empty object property `⊥` is not reflective in `T0TopCat.{u}`. -/
theorem not_isReflectiveT0Subcategory_bot :
    ¬ IsReflectiveT0Subcategory (⊥ : CategoryTheory.ObjectProperty T0TopCat.{u}) := by
  intro hbot
  let pt : T0TopCat.{u} := ⟨TopCat.of (ULift.{u} Unit), (t0Property_apply _).mpr inferInstance⟩
  obtain ⟨_, hmem, _, _⟩ := hbot.2 pt
  exact hmem

/-- Positive witness for `IsSkulaDense`: the identity map on any topological space is
Skula-dense ($b$-dense). -/
theorem isSkulaDense_id (X : Type*) [TopologicalSpace X] : IsSkulaDense (id : X → X) :=
  fun y _ _ _ _ hyU hyC ↦ ⟨y, hyU, hyC⟩

/-- Negative witness for `IsSkulaDense`: the constant map from `ULift.{u} Unit` into
`ULift.{u} Bool` is not Skula-dense ($b$-dense). -/
theorem not_isSkulaDense_const_bool :
    ¬ IsSkulaDense (fun _ : ULift.{u} Unit ↦ (ULift.up false : ULift.{u} Bool)) := by
  intro hdense
  obtain ⟨_, h, _⟩ := hdense
    (isOpen_discrete ({ULift.up true} : Set (ULift.{u} Bool)))
    (isClosed_discrete ({ULift.up true} : Set (ULift.{u} Bool)))
    (Set.mem_singleton _) (Set.mem_singleton _)
  exact Bool.noConfusion (congrArg ULift.down (Set.mem_singleton_iff.mp h))

end TopologicalSpace
