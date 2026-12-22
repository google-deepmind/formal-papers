module

public import PaperLib.Topology.DomainTopology.DirectedSpace
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# Directed Spaces Category $\mathbf{DTop}$ and Subcategory Exponentials

This module establishes Goubault-Larrecq's characterization of exponential objects in full
subcategories of $\mathbf{Top}$ containing the singleton terminal space
(`TopologicalSpace.prodPointEquiv`, `TopologicalSpace.exponentialHomeomorphOfTopSubcat`),
constructs the category `TopologicalSpace.DirectedTopCat` ($\mathbf{DTop}$) of directed spaces
and continuous maps together with its directed-space coreflection topology
(`TopologicalSpace.DirectedTopCat.directedTopology`), finite products (`dProdTopology`,
`instCartesianMonoidalCategory`), and exponential topology (`pointwiseTopology`, `dExpTopology`,
`instMonoidalClosed`, Kou--Yu 2015), proving $\mathbf{DTop}$ is cartesian closed.

## Main declarations

- `TopologicalSpace.prodPointEquiv`, `TopologicalSpace.exponentialHomeomorphOfTopSubcat`:
  canonical underlying set `[X → Y]` and unique exponential topology on any exponential object
  in a full subcategory of `TopCat` with finite products containing `1`.
- `TopologicalSpace.directedTopProperty`, `TopologicalSpace.DirectedTopCat`: the full subcategory
  $\mathbf{DTop}$ of `TopCat` consisting of directed spaces (`IsDirectedSpace`).
- `TopologicalSpace.DirectedTopCat.directedTopology`, `dProdTopology`, `dProdBinaryFanIsLimit`,
  `instCartesianMonoidalCategory`: finite products in $\mathbf{DTop}$ via directed-open
  coreflection.
- `TopologicalSpace.DirectedTopCat.pointwiseTopology`, `dExpTopology`, `dExpObj`, `dExpEv`,
  `dExpCurry`, `instMonoidalClosed`: cartesian closedness of $\mathbf{DTop}$ (`Kou--Yu 2015`).

## References

* Z. Lyu, X. Xie, H. Kou, *A Note on the Category of c-spaces*, arXiv:2211.12734 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Set Topology

namespace TopologicalSpace

section GoubaultAndDirectedTopCCC

universe u

/-- Canonical bijection `A ⊗ B ≃ A × B` in any full subcategory `P.FullSubcategory` of
`TopCat.{u}` with `[CartesianMonoidalCategory P.FullSubcategory]` containing the singleton terminal
object `TopCat.of PUnit.{u + 1}`, induced by projecting to the first and second factors. -/
noncomputable def prodPointEquiv {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1})) [CartesianMonoidalCategory P.FullSubcategory]
    (A B : P.FullSubcategory) :
    ((A ⊗ B : P.FullSubcategory).obj : Type u) ≃ A.obj × B.obj := by
  let pt : P.FullSubcategory := ⟨TopCat.of PUnit.{u + 1}, h1⟩
  let fst' : ((A ⊗ B : P.FullSubcategory).obj : Type u) → A.obj :=
    (CartesianMonoidalCategory.fst A B).hom
  let snd' : ((A ⊗ B : P.FullSubcategory).obj : Type u) → B.obj :=
    (CartesianMonoidalCategory.snd A B).hom
  refine ⟨fun p ↦ (fst' p, snd' p), fun ⟨a, b⟩ ↦ ?_, fun p ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · let fa : pt ⟶ A := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ a))
    let fb : pt ⟶ B := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ b))
    exact (CartesianMonoidalCategory.lift fa fb).hom PUnit.unit
  · let fp : pt ⟶ A ⊗ B := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ p))
    let ga : pt ⟶ A := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ (fst' p)))
    let gb : pt ⟶ B := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ (snd' p)))
    have heq : CartesianMonoidalCategory.lift ga gb = fp := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
        apply ObjectProperty.hom_ext; ext _; rfl
      · rw [CartesianMonoidalCategory.lift_snd]
        apply ObjectProperty.hom_ext; ext _; rfl
    exact congrArg (fun k : pt ⟶ A ⊗ B ↦ k.hom PUnit.unit) heq
  · let fa : pt ⟶ A := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} a))
    let fb : pt ⟶ B := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} b))
    have h1' : fst' ((CartesianMonoidalCategory.lift fa fb).hom PUnit.unit) = a :=
      ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom
        (CartesianMonoidalCategory.lift_fst fa fb)) PUnit.unit
    have h2' : snd' ((CartesianMonoidalCategory.lift fa fb).hom PUnit.unit) = b :=
      ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom
        (CartesianMonoidalCategory.lift_snd fa fb)) PUnit.unit
    exact Prod.ext h1' h2'

@[simp]
lemma prodPointEquiv_apply {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1})) [CartesianMonoidalCategory P.FullSubcategory]
    (A B : P.FullSubcategory) (p : (A ⊗ B : P.FullSubcategory).obj) :
    prodPointEquiv h1 A B p =
      ((CartesianMonoidalCategory.fst A B).hom p, (CartesianMonoidalCategory.snd A B).hom p) :=
  rfl

/-- **Goubault-Larrecq's Subcategory Exponential Characterization (`[Goubault13]`)**:
For any full subcategory `P.FullSubcategory` of `TopCat.{u}` with finite products
(`CartesianMonoidalCategory P.FullSubcategory`) containing the singleton terminal space
`1 = TopCat.of PUnit.{u + 1}`, if `X, Y : P.FullSubcategory` admit an exponential object
`(ihom X).obj Y` (`Closed X`), then there exists a unique topology `τ` on `C(X.obj, Y.obj)` and
a unique homeomorphism `θ : ((ihom X).obj Y).obj ≃ₜ @TopCat.of C(X.obj, Y.obj) τ` satisfying
`app (h, x) = θ h x` and `curry f z = θ⁻¹ (fun x ↦ f (z, x))`. -/
theorem exponentialHomeomorphOfTopSubcat {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    [CartesianMonoidalCategory P.FullSubcategory]
    (X Y : P.FullSubcategory) [Closed X] :
    ∃! (τ : TopologicalSpace C(X.obj, Y.obj)),
      ∃ (θ : (((ihom X).obj Y).obj : Type u) ≃ₜ @TopCat.of C(X.obj, Y.obj) τ),
        (∀ (h : ((ihom X).obj Y).obj) (x : X.obj),
          θ h x = (ihom.ev X).app Y ((prodPointEquiv h1 X ((ihom X).obj Y)).symm (x, h))) ∧
        (∀ {Z : P.FullSubcategory} (f : X ⊗ Z ⟶ Y) (z : Z.obj) (x : X.obj),
          θ ((MonoidalClosed.curry f).hom z) x =
            f.hom ((prodPointEquiv h1 X Z).symm (x, z))) := by
  let pt : P.FullSubcategory := ⟨TopCat.of PUnit.{u + 1}, h1⟩
  let YExp : P.FullSubcategory := (ihom X).obj Y
  have hprod_pt_left : ∀ (h : YExp.obj) (x : X.obj),
      (prodPointEquiv h1 X YExp).symm (x, h) =
        (CartesianMonoidalCategory.lift (𝟙 X)
          (ObjectProperty.homMk
            (TopCat.ofHom (ContinuousMap.const X.obj h)) : X ⟶ YExp)).hom x := by
    intro h x
    let kx : pt ⟶ X := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))
    let kh : pt ⟶ YExp := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} h))
    let m : X ⟶ X ⊗ YExp := CartesianMonoidalCategory.lift (𝟙 X)
      (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const X.obj h)) : X ⟶ YExp)
    have hcomp : kx ≫ m = CartesianMonoidalCategory.lift kx kh := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst]
        apply ObjectProperty.hom_ext; ext _; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd]
        apply ObjectProperty.hom_ext; ext _; rfl
    exact (congrArg (fun q : pt ⟶ X ⊗ YExp ↦ q.hom PUnit.unit) hcomp).symm
  have hprod_curry : ∀ {Z : P.FullSubcategory} (f : X ⊗ Z ⟶ Y) (z : Z.obj) (x : X.obj),
      (prodPointEquiv h1 X YExp).symm (x, (MonoidalClosed.curry f).hom z) =
        (X ◁ MonoidalClosed.curry f).hom ((prodPointEquiv h1 X Z).symm (x, z)) := by
    intro Z f z x
    let kx : pt ⟶ X := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))
    let kz : pt ⟶ Z := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} z))
    let kz' : pt ⟶ YExp := ObjectProperty.homMk
      (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} ((MonoidalClosed.curry f).hom z)))
    have hkz : kz ≫ MonoidalClosed.curry f = kz' := by
      apply ObjectProperty.hom_ext
      ext _
      rfl
    have hcomp : CartesianMonoidalCategory.lift kx kz ≫ (X ◁ MonoidalClosed.curry f) =
        CartesianMonoidalCategory.lift kx kz' := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, hkz]
    exact (congrArg (fun q : pt ⟶ X ⊗ YExp ↦ q.hom PUnit.unit) hcomp).symm
  let θ_fun (h : YExp.obj) : C(X.obj, Y.obj) :=
    ContinuousMap.mk (fun x ↦ (ihom.ev X).app Y ((prodPointEquiv h1 X YExp).symm (x, h))) (by
      have h_eq : (fun x : X.obj ↦ (ihom.ev X).app Y ((prodPointEquiv h1 X YExp).symm (x, h))) =
          (CartesianMonoidalCategory.lift (𝟙 X)
            (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const X.obj h)) : X ⟶ YExp) ≫
            (ihom.ev X).app Y).hom := by
        ext x
        exact congrArg ((ihom.ev X).app Y).hom (hprod_pt_left h x)
      rw [h_eq]
      exact ContinuousMap.continuous _)
  let θ_inv : C(X.obj, Y.obj) → (YExp.obj : Type u) := fun g ↦
    let f : X ⊗ pt ⟶ Y := (CartesianMonoidalCategory.fst X pt) ≫
      ObjectProperty.homMk (TopCat.ofHom g)
    (MonoidalClosed.curry f).hom PUnit.unit
  have hθ_curry : ∀ {Z : P.FullSubcategory} (f : X ⊗ Z ⟶ Y) (z : Z.obj) (x : X.obj),
      θ_fun ((MonoidalClosed.curry f).hom z) x =
        f.hom ((prodPointEquiv h1 X Z).symm (x, z)) := by
    intro Z f z x
    change (ihom.ev X).app Y ((prodPointEquiv h1 X YExp).symm (x, (MonoidalClosed.curry f).hom z)) =
      f.hom ((prodPointEquiv h1 X Z).symm (x, z))
    rw [hprod_curry f z x]
    have h_ev : (X ◁ MonoidalClosed.curry f) ≫ (ihom.ev X).app Y = f := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    exact congrArg (fun m : X ⊗ Z ⟶ Y ↦ m.hom ((prodPointEquiv h1 X Z).symm (x, z))) h_ev
  have h_left_inv : Function.LeftInverse θ_inv θ_fun := by
    intro h
    let f : X ⊗ pt ⟶ Y := (CartesianMonoidalCategory.fst X pt) ≫
      ObjectProperty.homMk (TopCat.ofHom (θ_fun h))
    let kh : pt ⟶ YExp :=
      ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} h))
    have hf_eq : (X ◁ kh) ≫ (ihom.ev X).app Y = f := by
      have h_id_fst : ∀ p : (X ⊗ pt).obj,
          (X ◁ kh).hom p =
            (prodPointEquiv h1 X YExp).symm ((CartesianMonoidalCategory.fst X pt).hom p, h) := by
        intro p
        let px : pt ⟶ X := ObjectProperty.homMk (TopCat.ofHom
          (ContinuousMap.const PUnit.{u + 1} ((CartesianMonoidalCategory.fst X pt).hom p)))
        let pu : pt ⟶ pt := ObjectProperty.homMk
          (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} PUnit.unit))
        let fp : pt ⟶ X ⊗ pt := ObjectProperty.homMk
          (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} p))
        have hfp : fp = CartesianMonoidalCategory.lift px pu := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [CartesianMonoidalCategory.lift_fst]
            apply ObjectProperty.hom_ext; ext _; rfl
          · rw [CartesianMonoidalCategory.lift_snd]
            apply ObjectProperty.hom_ext; ext _
        have hcomp : CartesianMonoidalCategory.lift px pu ≫ (X ◁ kh) =
            CartesianMonoidalCategory.lift px kh := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
              CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
              ← Category.assoc, CartesianMonoidalCategory.lift_snd,
              CartesianMonoidalCategory.lift_snd]
            apply ObjectProperty.hom_ext; ext _; rfl
        have hp_lhs : (X ◁ kh).hom p = (fp ≫ (X ◁ kh)).hom PUnit.unit := rfl
        rw [hp_lhs, hfp, hcomp]
        rfl
      apply ObjectProperty.hom_ext
      ext p
      change (ihom.ev X).app Y ((X ◁ kh).hom p) =
        (ihom.ev X).app Y ((prodPointEquiv h1 X YExp).symm
          ((CartesianMonoidalCategory.fst X pt).hom p, h))
      rw [h_id_fst p]
    have hcurry_eq : MonoidalClosed.curry f = kh :=
      (MonoidalClosed.curry_eq_iff f kh).mpr (by rw [MonoidalClosed.uncurry_eq]; exact hf_eq.symm)
    exact congrArg (fun q : pt ⟶ YExp ↦ q.hom PUnit.unit) hcurry_eq
  have h_right_inv : Function.RightInverse θ_inv θ_fun := by
    intro g
    ext x
    let f : X ⊗ pt ⟶ Y := (CartesianMonoidalCategory.fst X pt) ≫
      ObjectProperty.homMk (TopCat.ofHom g)
    rw [hθ_curry f PUnit.unit x]
    have hfst : (CartesianMonoidalCategory.fst X pt).hom
        ((prodPointEquiv h1 X pt).symm (x, PUnit.unit)) = x :=
      congrArg Prod.fst ((prodPointEquiv h1 X pt).apply_symm_apply (x, PUnit.unit))
    change g ((CartesianMonoidalCategory.fst X pt).hom
      ((prodPointEquiv h1 X pt).symm (x, PUnit.unit))) = g x
    rw [hfst]
  let θ_eqv : YExp.obj ≃ C(X.obj, Y.obj) := ⟨θ_fun, θ_inv, h_left_inv, h_right_inv⟩
  let τ₀ : TopologicalSpace C(X.obj, Y.obj) := TopologicalSpace.coinduced θ_eqv YExp.obj.str
  let θ₀ : YExp.obj ≃ₜ @TopCat.of C(X.obj, Y.obj) τ₀ :=
    { toEquiv := θ_eqv
      continuous_toFun := @continuous_coinduced_rng _ _ θ_eqv YExp.obj.str
      continuous_invFun := @continuous_def _ _ τ₀ YExp.obj.str θ_eqv.symm |>.mpr fun U hU ↦ by
        change @IsOpen _ YExp.obj.str (θ_eqv ⁻¹' (θ_eqv.symm ⁻¹' U))
        have hpre : θ_eqv ⁻¹' (θ_eqv.symm ⁻¹' U) = U := by
          ext y
          simp
        rwa [hpre] }
  refine ⟨τ₀, ⟨θ₀, fun _ _ ↦ rfl, hθ_curry⟩, ?_⟩
  rintro τ ⟨θ, hθ_app, _⟩
  have hθ_eq : (θ : YExp.obj → C(X.obj, Y.obj)) = θ_eqv := by
    ext h x
    exact hθ_app h x
  ext U
  have h1' : @IsOpen (@TopCat.of C(X.obj, Y.obj) τ) τ U ↔ @IsOpen _ YExp.obj.str (θ ⁻¹' U) :=
    (@Homeomorph.isOpen_preimage YExp.obj (@TopCat.of C(X.obj, Y.obj) τ) YExp.obj.str τ θ U).symm
  change @IsOpen (@TopCat.of C(X.obj, Y.obj) τ) τ U ↔ @IsOpen _ YExp.obj.str (θ_eqv ⁻¹' U)
  rw [h1', hθ_eq]

/-- Object property on `TopCat.{u}` cutting out directed spaces (`IsDirectedSpace`). -/
def directedTopProperty : ObjectProperty TopCat.{u} := fun X ↦ IsDirectedSpace X

lemma directedTopProperty_def (X : TopCat.{u}) :
    directedTopProperty X ↔ IsDirectedSpace X := Iff.rfl

@[simp, grind =]
lemma directedTopProperty_apply (X : TopCat.{u}) :
    directedTopProperty X ↔ IsDirectedSpace X := Iff.rfl

/-- The category $\mathbf{DTop}$ of directed spaces and continuous maps, realized as a full
subcategory of `TopCat.{u}`. -/
abbrev DirectedTopCat := (directedTopProperty.{u}).FullSubcategory

/-- Every object of `DirectedTopCat.{u}` carries its `IsDirectedSpace` instance. -/
instance instIsDirectedSpaceDirectedTopCatObj (X : DirectedTopCat.{u}) :
    IsDirectedSpace X.obj := X.property

namespace DirectedTopCat

/-- The directed-space coreflection topology on a topological space `X`: open sets are precisely
the `IsDirectedOpen` subsets of `X`. -/
@[instance_reducible]
def directedTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace X where
  IsOpen := IsDirectedOpen
  isOpen_univ := isDirectedOpen_univ
  isOpen_inter _ _ := IsDirectedOpen.inter
  isOpen_sUnion _ := isDirectedOpen_sUnion

lemma isOpen_directedTopology_iff {X : Type*} [TopologicalSpace X] {U : Set X} :
    IsOpen[directedTopology X] U ↔ IsDirectedOpen U := Iff.rfl

/-- Every open set in `X` is open in `directedTopology X`. -/
lemma directedTopology_le {X : Type*} [t : TopologicalSpace X] : directedTopology X ≤ t :=
  fun _ hU ↦ hU.isDirectedOpen

/-- `directedTopology X` has the same specialization preorder as `X`. -/
lemma specializes_directedTopology_iff {X : Type*} [t : TopologicalSpace X] {x y : X} :
    @Specializes X (directedTopology X) x y ↔ @Specializes X t x y := by
  constructor
  · intro h
    rw [@specializes_iff_forall_open X t]
    intro U hU hxU
    exact (@specializes_iff_forall_open X (directedTopology X) _ _).mp h U hU.isDirectedOpen hxU
  · intro h
    rw [@specializes_iff_forall_open X (directedTopology X)]
    intro U hU hxU
    exact (@IsDirectedOpen.stableUnderGeneralization X t U hU) h hxU

/-- If `X` is $T_0$, then `(X, directedTopology X)` is a directed space (`IsDirectedSpace`). -/
theorem isDirectedSpace_directedTopology {X : Type*} [t : TopologicalSpace X] [hT0 : T0Space X] :
    @IsDirectedSpace X (directedTopology X) := by
  have hT0' : @T0Space X (directedTopology X) := by
    refine @T0Space.mk X (directedTopology X) fun x y hxy ↦ ?_
    have hxy' : @Inseparable X t x y := by
      rw [@inseparable_iff_specializes_and X t]
      exact ⟨(@specializes_directedTopology_iff X t x y).mp
          ((@inseparable_iff_specializes_and X (directedTopology X) _ _).mp hxy).1,
        (@specializes_directedTopology_iff X t y x).mp
          ((@inseparable_iff_specializes_and X (directedTopology X) _ _).mp hxy).2⟩
    exact @Inseparable.eq X t hT0 x y hxy'
  refine @IsDirectedSpace.mk X (directedTopology X) hT0' fun V hV D x hDx hxV ↦ ?_
  have hDdir' : @IsDirectedSet X (directedTopology X) D := by
    refine ⟨hDx.1.1, fun a ha b hb ↦ ?_⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDx.1.2 a ha b hb
    exact ⟨c, hc, (@specializes_directedTopology_iff X t c a).mpr hac,
      (@specializes_directedTopology_iff X t c b).mpr hbc⟩
  exact hV ⟨hDdir', fun U (hU : @IsDirectedOpen X t U) hxU ↦ hU hDx hxU⟩ hxV

/-- For any directed space `X` and space `Z`, a map `f : X → Z` is continuous into
`(Z, directedTopology Z)` if and only if it preserves `DirectedConverges`. -/
theorem continuous_to_directedTopology_iff {X Z : Type*} [tX : TopologicalSpace X]
    [IsDirectedSpace X] [tZ : TopologicalSpace Z] {f : X → Z} :
    @Continuous X Z tX (directedTopology Z) f ↔
      ∀ ⦃D : Set X⦄ ⦃x : X⦄, DirectedConverges D x → DirectedConverges (f '' D) (f x) := by
  constructor
  · intro hf D x hDx
    refine ⟨⟨hDx.1.nonempty.image f, ?_⟩, fun U hU hfxU ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hca, hcb⟩ := hDx.1.directedOn a ha b hb
      have hca' : @Specializes Z (directedTopology Z) (f c) (f a) :=
        @Specializes.map X Z tX (directedTopology Z) _ _ f hca hf
      have hcb' : @Specializes Z (directedTopology Z) (f c) (f b) :=
        @Specializes.map X Z tX (directedTopology Z) _ _ f hcb hf
      exact ⟨f c, mem_image_of_mem f hc,
        (@specializes_directedTopology_iff Z tZ _ _).mp hca',
        (@specializes_directedTopology_iff Z tZ _ _).mp hcb'⟩
    · have hU_dir : IsOpen[directedTopology Z] U := hU.isDirectedOpen
      have hpre_open : IsOpen (f ⁻¹' U) :=
        @IsOpen.preimage X Z tX (directedTopology Z) f hf U hU_dir
      obtain ⟨d, hdD, hfdU⟩ := hDx.2 (f ⁻¹' U) hpre_open hfxU
      exact ⟨f d, mem_image_of_mem f hdD, hfdU⟩
  · intro hf
    rw [@continuous_def X Z tX (directedTopology Z)]
    intro V hV
    apply IsDirectedSpace.isOpen_of_isDirectedOpen
    intro D x hDx hfxV
    obtain ⟨_, ⟨d, hdD, rfl⟩, hfdV⟩ := hV (hf hDx) hfxV
    exact ⟨d, hdD, hfdV⟩

/-- On any directed space `X`, `directedTopology X` coincides with the original topology. -/
lemma directedTopology_eq_self (X : Type*) [t : TopologicalSpace X] [IsDirectedSpace X] :
    directedTopology X = t := by
  ext V
  exact (@isOpen_iff_isDirectedOpen X t _ V).symm

/-- Binary product space `X × Y` equipped with the directed-space coreflection of the product
topology (`directedTopology (X × Y)`). -/
@[instance_reducible]
def dProdTopology (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (X × Y) :=
  directedTopology (X × Y)

lemma isDirectedSpace_dProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [T0Space Y] :
    @IsDirectedSpace (X × Y) (dProdTopology X Y) :=
  isDirectedSpace_directedTopology

/-- On a directed-space product, a directed subset `D ⊆ X × Y` directed-converges to `p` in `X × Y`
if and only if its projections directed-converge to `p.1` and `p.2`. -/
lemma directedConverges_prod_iff_of_isDirectedSet {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {D : Set (X × Y)} (hDdir : IsDirectedSet D) {p : X × Y} :
    DirectedConverges D p ↔
      DirectedConverges (Prod.fst '' D) p.1 ∧ DirectedConverges (Prod.snd '' D) p.2 := by
  constructor
  · intro hDp
    exact ⟨hDp.image continuous_fst, hDp.image continuous_snd⟩
  · rintro ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
    refine ⟨hDdir, fun W hW hpW ↦ ?_⟩
    obtain ⟨U, V, hU, hV, hp₁, hp₂, hsub⟩ := isOpen_prod_iff.mp hW p.1 p.2 hpW
    obtain ⟨_, ⟨a, haD, rfl⟩, haU⟩ := h₁ U hU hp₁
    obtain ⟨_, ⟨b, hbD, rfl⟩, hbV⟩ := h₂ V hV hp₂
    obtain ⟨c, hcD, hac, hbc⟩ := hDdir.directedOn a haD b hbD
    have hac₁ : c.1 ⤳ a.1 := hac.map continuous_fst
    have hbc₂ : c.2 ⤳ b.2 := hbc.map continuous_snd
    exact ⟨c, hcD, hsub ⟨hac₁.mem_open hU haU, hbc₂.mem_open hV hbV⟩⟩

/-- Categorical product object of `A B : DirectedTopCat.{u}` equipped with
`directedTopology (A × B)`. -/
def dProdObj (A B : DirectedTopCat.{u}) : DirectedTopCat.{u} :=
  ⟨@TopCat.of (A.obj × B.obj) (dProdTopology A.obj B.obj), isDirectedSpace_dProd⟩

lemma continuous_dProdFst (A B : DirectedTopCat.{u}) :
    @Continuous (A.obj × B.obj) A.obj (dProdTopology A.obj B.obj) A.obj.str Prod.fst :=
  @continuous_def (A.obj × B.obj) A.obj (dProdTopology A.obj B.obj) A.obj.str Prod.fst |>.mpr
    fun _ hU ↦ (hU.preimage continuous_fst).isDirectedOpen

lemma continuous_dProdSnd (A B : DirectedTopCat.{u}) :
    @Continuous (A.obj × B.obj) B.obj (dProdTopology A.obj B.obj) B.obj.str Prod.snd :=
  @continuous_def (A.obj × B.obj) B.obj (dProdTopology A.obj B.obj) B.obj.str Prod.snd |>.mpr
    fun _ hU ↦ (hU.preimage continuous_snd).isDirectedOpen

/-- First projection from `dProdObj A B` to `A`. -/
def dProdFst (A B : DirectedTopCat.{u}) : dProdObj A B ⟶ A :=
  ObjectProperty.homMk (@TopCat.ofHom (A.obj × B.obj) A.obj (dProdTopology A.obj B.obj) A.obj.str
    (@ContinuousMap.mk (A.obj × B.obj) A.obj (dProdTopology A.obj B.obj) A.obj.str
      Prod.fst (continuous_dProdFst A B)))

/-- Second projection from `dProdObj A B` to `B`. -/
def dProdSnd (A B : DirectedTopCat.{u}) : dProdObj A B ⟶ B :=
  ObjectProperty.homMk (@TopCat.ofHom (A.obj × B.obj) B.obj (dProdTopology A.obj B.obj) B.obj.str
    (@ContinuousMap.mk (A.obj × B.obj) B.obj (dProdTopology A.obj B.obj) B.obj.str
      Prod.snd (continuous_dProdSnd A B)))

/-- Binary fan in `DirectedTopCat.{u}` for `A` and `B`. -/
def dProdBinaryFan (A B : DirectedTopCat.{u}) : BinaryFan A B :=
  BinaryFan.mk (dProdFst A B) (dProdSnd A B)

/-- `dProdBinaryFan A B` is a binary product limit cone in `DirectedTopCat.{u}`. -/
def dProdBinaryFanIsLimit (A B : DirectedTopCat.{u}) : IsLimit (dProdBinaryFan A B) where
  lift S := ObjectProperty.homMk (@TopCat.ofHom S.pt.obj (A.obj × B.obj) S.pt.obj.str
    (dProdTopology A.obj B.obj)
    (@ContinuousMap.mk S.pt.obj (A.obj × B.obj) S.pt.obj.str (dProdTopology A.obj B.obj)
      (fun s ↦ ((BinaryFan.fst S).hom s, (BinaryFan.snd S).hom s)) (by
        have hT : @IsDirectedSpace S.pt.obj S.pt.obj.str := S.pt.property
        exact @continuous_to_directedTopology_iff S.pt.obj (A.obj × B.obj) S.pt.obj.str hT
          (@instTopologicalSpaceProd _ _ A.obj.str B.obj.str) _ |>.mpr fun D x hDx ↦
          hDx.image ((BinaryFan.fst S).hom.hom.continuous.prodMk
            (BinaryFan.snd S).hom.hom.continuous))))
  fac := by
    rintro S (_ | _)
    · apply ObjectProperty.hom_ext; ext x; rfl
    · apply ObjectProperty.hom_ext; ext x; rfl
  uniq S m hm := by
    apply ObjectProperty.hom_ext
    ext x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom (hm ⟨.left⟩)) x
    · exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom (hm ⟨.right⟩)) x

/-- The singleton space `PUnit.{u + 1}` is a directed space
(`TopCat.of PUnit` in `DirectedTopCat`). -/
instance instIsDirectedSpacePUnit : IsDirectedSpace PUnit.{u + 1} where
  isOpen_of_isDirectedOpen V _ := isOpen_discrete V

/-- Terminal directed space `TopCat.of PUnit.{u + 1}`. -/
def dTerminal : DirectedTopCat.{u} :=
  ⟨TopCat.of PUnit.{u + 1}, (directedTopProperty_apply _).mpr inferInstance⟩

/-- Terminal object limit cone in `DirectedTopCat.{u}`. -/
def dTerminalIsTerminal : IsTerminal dTerminal :=
  .ofUniqueHom (fun X ↦ ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)))
    fun _ _ ↦ ObjectProperty.hom_ext _ (by ext _; rfl)

/-- **Cartesian monoidal category structure on `DirectedTopCat.{u}`** ($\mathbf{DTop}$): finite
products use the directed-space coreflection topology `dProdTopology`. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory DirectedTopCat.{u} :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone dTerminal, dTerminalIsTerminal⟩
    fun A B ↦ ⟨dProdBinaryFan A B, dProdBinaryFanIsLimit A B⟩

noncomputable instance instBraidedCategory : BraidedCategory DirectedTopCat.{u} :=
  .ofCartesianMonoidalCategory

/-- Pointwise convergence topology on `C(X, Y)` (the topology induced by evaluation at all
`x : X`). -/
@[instance_reducible]
def pointwiseTopology (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace C(X, Y) :=
  TopologicalSpace.induced (fun f : C(X, Y) ↦ (f : X → Y)) Pi.topologicalSpace

lemma continuous_eval_pointwise {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) :
    @Continuous C(X, Y) Y (pointwiseTopology X Y) _ (fun f ↦ f x) := by
  let : TopologicalSpace C(X, Y) := pointwiseTopology X Y
  exact (continuous_apply x).comp (continuous_induced_dom (f := fun f : C(X, Y) ↦ (f : X → Y)))

lemma t0Space_pointwise {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [hT0 : T0Space Y] :
    @T0Space C(X, Y) (pointwiseTopology X Y) := by
  let : TopologicalSpace C(X, Y) := pointwiseTopology X Y
  refine T0Space.mk fun f g hfg ↦ ?_
  ext x
  exact (hfg.map (continuous_eval_pointwise x)).eq

lemma specializes_pointwise_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} :
    @Specializes C(X, Y) (pointwiseTopology X Y) f g ↔ ∀ x : X, f x ⤳ g x := by
  let : TopologicalSpace C(X, Y) := pointwiseTopology X Y
  have h_ind : Topology.IsInducing (fun h : C(X, Y) ↦ (h : X → Y)) := ⟨rfl⟩
  rw [← h_ind.specializes_iff]
  exact @specializes_pi X (fun _ ↦ Y) _ (fun x ↦ f x) (fun x ↦ g x)

/-- The directed-space exponential topology on `C(X, Y)`: `directedTopology` applied to the
pointwise convergence topology on `C(X, Y)`. -/
@[instance_reducible]
def dExpTopology (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace C(X, Y) :=
  @directedTopology C(X, Y) (pointwiseTopology X Y)

lemma isDirectedSpace_dExp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y] :
    @IsDirectedSpace C(X, Y) (dExpTopology X Y) :=
  @isDirectedSpace_directedTopology C(X, Y) (pointwiseTopology X Y) t0Space_pointwise

/-- Exponential object `[X → Y]_d` in `DirectedTopCat.{u}`. -/
def dExpObj (X Y : DirectedTopCat.{u}) : DirectedTopCat.{u} :=
  ⟨@TopCat.of C(X.obj, Y.obj) (dExpTopology X.obj Y.obj), isDirectedSpace_dExp⟩

lemma eval_continuous_aux (X Y : DirectedTopCat.{u}) :
    @Continuous (X.obj × C(X.obj, Y.obj)) Y.obj
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      Y.obj.str (fun p ↦ p.2 p.1) := by
  have hT0Exp : @T0Space C(X.obj, Y.obj) (dExpTopology X.obj Y.obj) :=
    (@isDirectedSpace_dExp X.obj Y.obj _ _ _).toT0Space
  have hP : @IsDirectedSpace (X.obj × C(X.obj, Y.obj))
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj)) :=
    @isDirectedSpace_dProd X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj)
      (instIsDirectedSpaceDirectedTopCatObj X).toT0Space hT0Exp
  have hY : IsDirectedSpace Y.obj := Y.property
  have hYeq : directedTopology Y.obj = Y.obj.str := directedTopology_eq_self Y.obj
  suffices @Continuous (X.obj × C(X.obj, Y.obj)) Y.obj
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      (directedTopology Y.obj) (fun p ↦ p.2 p.1) by
    rwa [hYeq] at this
  refine @continuous_to_directedTopology_iff (X.obj × C(X.obj, Y.obj)) Y.obj
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj)) hP Y.obj.str
      (fun p ↦ p.2 p.1) |>.mpr fun D p hDp ↦ ?_
  obtain ⟨hDne, hDdir⟩ : D.Nonempty ∧
      DirectedOn (fun x y ↦ @Specializes _
        (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj)) y x) D := hDp.1
  have h_snd_cont : @Continuous (X.obj × C(X.obj, Y.obj)) C(X.obj, Y.obj)
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      (dExpTopology X.obj Y.obj) Prod.snd :=
    continuous_dProdSnd X (dExpObj X Y)
  have h_fst_cont : @Continuous (X.obj × C(X.obj, Y.obj)) X.obj
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      X.obj.str Prod.fst :=
    continuous_dProdFst X (dExpObj X Y)
  have hD_dir_pt : @IsDirectedSet Y.obj Y.obj.str
      ((fun q : X.obj × C(X.obj, Y.obj) ↦ q.2 q.1) '' D) := by
    refine ⟨hDne.image _, ?_⟩
    rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
    obtain ⟨c, hcD, hca, hcb⟩ := hDdir a haD b hbD
    have hc_fst₁ : c.1 ⤳ a.1 :=
      @Specializes.map _ _
        (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
        X.obj.str _ _ Prod.fst hca h_fst_cont
    have hc_snd₁ : @Specializes C(X.obj, Y.obj) (dExpTopology X.obj Y.obj) c.2 a.2 :=
      @Specializes.map _ _
        (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
        (dExpTopology X.obj Y.obj) _ _ Prod.snd hca h_snd_cont
    have hc_fst₂ : c.1 ⤳ b.1 :=
      @Specializes.map _ _
        (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
        X.obj.str _ _ Prod.fst hcb h_fst_cont
    have hc_snd₂ : @Specializes C(X.obj, Y.obj) (dExpTopology X.obj Y.obj) c.2 b.2 :=
      @Specializes.map _ _
        (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
        (dExpTopology X.obj Y.obj) _ _ Prod.snd hcb h_snd_cont
    have hca_pw : ∀ x : X.obj, c.2 x ⤳ a.2 x :=
      specializes_pointwise_iff.mp
        ((@specializes_directedTopology_iff C(X.obj, Y.obj) (pointwiseTopology X.obj Y.obj)
          _ _).mp hc_snd₁)
    have hcb_pw : ∀ x : X.obj, c.2 x ⤳ b.2 x :=
      specializes_pointwise_iff.mp
        ((@specializes_directedTopology_iff C(X.obj, Y.obj) (pointwiseTopology X.obj Y.obj)
          _ _).mp hc_snd₂)
    have hca_eval : c.2 c.1 ⤳ a.2 a.1 := (hc_fst₁.map c.2.continuous).trans (hca_pw a.1)
    have hcb_eval : c.2 c.1 ⤳ b.2 b.1 := (hc_fst₂.map c.2.continuous).trans (hcb_pw b.1)
    exact ⟨c.2 c.1, mem_image_of_mem _ hcD, hca_eval, hcb_eval⟩
  refine ⟨hD_dir_pt, fun U hU hpU ↦ ?_⟩
  have hD_exp : @DirectedConverges C(X.obj, Y.obj) (dExpTopology X.obj Y.obj)
      (Prod.snd '' D) p.2 :=
    @DirectedConverges.image (X.obj × C(X.obj, Y.obj))
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      C(X.obj, Y.obj) (dExpTopology X.obj Y.obj) Prod.snd h_snd_cont D p hDp
  have hU_pw : @IsOpen C(X.obj, Y.obj) (dExpTopology X.obj Y.obj)
      {f : C(X.obj, Y.obj) | f p.1 ∈ U} :=
    (@directedTopology_le _ (pointwiseTopology X.obj Y.obj)) _
      (@IsOpen.preimage _ _ (pointwiseTopology X.obj Y.obj) Y.obj.str _
        (continuous_eval_pointwise p.1) U hU)
  obtain ⟨_, ⟨f₀, hf₀D, rfl⟩, hf₀pU⟩ := hD_exp.2 _ hU_pw hpU
  have hD_x : @DirectedConverges X.obj X.obj.str (Prod.fst '' D) p.1 :=
    @DirectedConverges.image (X.obj × C(X.obj, Y.obj))
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      X.obj X.obj.str Prod.fst h_fst_cont D p hDp
  have hf₀_open : IsOpen (f₀.2 ⁻¹' U) := hU.preimage f₀.2.continuous
  obtain ⟨_, ⟨x₀, hx₀D, rfl⟩, hx₀U⟩ := hD_x.2 _ hf₀_open hf₀pU
  obtain ⟨c, hcD, hcf₀, hcx₀⟩ := hDdir f₀ hf₀D x₀ hx₀D
  have hc_fst : c.1 ⤳ x₀.1 :=
    @Specializes.map _ _
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      X.obj.str _ _ Prod.fst hcx₀ h_fst_cont
  have hc_snd : @Specializes C(X.obj, Y.obj) (dExpTopology X.obj Y.obj) c.2 f₀.2 :=
    @Specializes.map _ _
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj))
      (dExpTopology X.obj Y.obj) _ _ Prod.snd hcf₀ h_snd_cont
  have h_step₁ : c.2 c.1 ⤳ f₀.2 c.1 :=
    specializes_pointwise_iff.mp
      ((@specializes_directedTopology_iff C(X.obj, Y.obj) (pointwiseTopology X.obj Y.obj)
        _ _).mp hc_snd) c.1
  have h_step₂ : f₀.2 c.1 ⤳ f₀.2 x₀.1 := hc_fst.map f₀.2.continuous
  exact ⟨c.2 c.1, ⟨c, hcD, rfl⟩, (h_step₁.trans h_step₂).mem_open hU hx₀U⟩

/-- Evaluation morphism `dProdObj X (dExpObj X Y) ⟶ Y` in `DirectedTopCat.{u}`. -/
def dExpEv (X Y : DirectedTopCat.{u}) : dProdObj X (dExpObj X Y) ⟶ Y :=
  ObjectProperty.homMk (@TopCat.ofHom (dProdObj X (dExpObj X Y)).obj Y.obj
    (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj)) Y.obj.str
    (@ContinuousMap.mk (X.obj × C(X.obj, Y.obj)) Y.obj
      (@dProdTopology X.obj C(X.obj, Y.obj) X.obj.str (dExpTopology X.obj Y.obj)) Y.obj.str
      (fun (p : X.obj × C(X.obj, Y.obj)) ↦ p.2 p.1) (eval_continuous_aux X Y)))

/-- Currying helper continuous map `x ↦ f (x, z)` for `f : dProdObj X Z ⟶ Y`. -/
def dExpSlice {X Y Z : DirectedTopCat.{u}} (f : dProdObj X Z ⟶ Y) (z : Z.obj) :
    C(X.obj, Y.obj) :=
  ⟨fun x ↦ f.hom (x, z), by
    have hf := f.hom.hom.continuous
    let iota : @Continuous X.obj (X.obj × Z.obj) X.obj.str (dProdTopology X.obj Z.obj)
        (fun x ↦ (x, z)) := by
      have hX : IsDirectedSpace X.obj := X.property
      exact continuous_to_directedTopology_iff.mpr fun D x hDx ↦
        hDx.image (Continuous.prodMk_left z)
    exact hf.comp iota⟩

lemma dExpCurry_continuous_aux {X Y Z : DirectedTopCat.{u}} (f : dProdObj X Z ⟶ Y) :
    @Continuous Z.obj C(X.obj, Y.obj) Z.obj.str (dExpTopology X.obj Y.obj) (dExpSlice f) := by
  have hZ : IsDirectedSpace Z.obj := Z.property
  refine @continuous_to_directedTopology_iff Z.obj C(X.obj, Y.obj) Z.obj.str hZ
      (pointwiseTopology X.obj Y.obj) (dExpSlice f) |>.mpr fun D z hDz ↦ ?_
  have h_cur : ∀ (z₁ z₂ : Z.obj), z₁ ⤳ z₂ →
      @Specializes C(X.obj, Y.obj) (pointwiseTopology X.obj Y.obj)
        (dExpSlice f z₁) (dExpSlice f z₂) := by
    intro z₁ z₂ hz₁₂
    rw [specializes_pointwise_iff]
    intro x
    have h_pair : @Specializes (X.obj × Z.obj) (dProdTopology X.obj Z.obj) (x, z₁) (x, z₂) :=
      specializes_directedTopology_iff.mpr (specializes_prod.mpr ⟨specializes_rfl, hz₁₂⟩)
    exact @Specializes.map (X.obj × Z.obj) Y.obj (dProdTopology X.obj Z.obj) Y.obj.str
      _ _ f.hom h_pair f.hom.hom.continuous
  refine ⟨⟨hDz.1.nonempty.image _, ?_⟩, fun U hU hzU ↦ ?_⟩
  · rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
    obtain ⟨c, hcD, hca, hcb⟩ := hDz.1.directedOn a haD b hbD
    exact ⟨dExpSlice f c, mem_image_of_mem _ hcD, h_cur c a hca, h_cur c b hcb⟩
  · change IsOpen[pointwiseTopology X.obj Y.obj] U at hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV_pi, rfl⟩ := hU
    rw [isOpen_pi_iff] at hV_pi
    obtain ⟨I, W, hW_open, hIW_sub⟩ := hV_pi (fun x ↦ dExpSlice f z x) hzU
    have h_slice_cont : ∀ x : X.obj, Continuous (fun z' : Z.obj ↦ f.hom (x, z')) := by
      intro x
      have hf := f.hom.hom.continuous
      let jx : @Continuous Z.obj (X.obj × Z.obj) Z.obj.str (dProdTopology X.obj Z.obj)
          (fun z' ↦ (x, z')) :=
        continuous_to_directedTopology_iff.mpr fun E w hEw ↦ hEw.image (Continuous.prodMk_right x)
      exact hf.comp jx
    let G : Set Z.obj := ⋂ x ∈ (I : Set X.obj), (fun z' ↦ f.hom (x, z')) ⁻¹' W x
    have hG_open : IsOpen G :=
      I.finite_toSet.isOpen_biInter fun x hxI ↦ (hW_open x hxI).1.preimage (h_slice_cont x)
    have hzG : z ∈ G := by
      simp only [G, mem_iInter]
      intro x hxI
      exact (hW_open x hxI).2
    obtain ⟨d, hdD, hdG⟩ := hDz.2 G hG_open hzG
    refine ⟨dExpSlice f d, mem_image_of_mem _ hdD, hIW_sub ?_⟩
    intro x hxI
    exact mem_iInter₂.mp hdG x hxI

/-- Currying morphism `f : dProdObj X Z ⟶ Y` to `Z ⟶ dExpObj X Y` in `DirectedTopCat.{u}`. -/
def dExpCurry {X Y Z : DirectedTopCat.{u}} (f : dProdObj X Z ⟶ Y) : Z ⟶ dExpObj X Y :=
  ObjectProperty.homMk (@TopCat.ofHom Z.obj (dExpObj X Y).obj Z.obj.str (dExpTopology X.obj Y.obj)
    (@ContinuousMap.mk Z.obj C(X.obj, Y.obj) Z.obj.str (dExpTopology X.obj Y.obj)
      (dExpSlice f) (dExpCurry_continuous_aux f)))

/-- **Theorem (`[KouY15]`)**:
The category `DirectedTopCat.{u}` ($\mathbf{DTop}$) of directed spaces and continuous maps is
cartesian closed (`MonoidalClosed DirectedTopCat.{u}` with respect to
`CartesianMonoidalCategory`). -/
noncomputable instance instMonoidalClosed : MonoidalClosed DirectedTopCat.{u} where
  closed X :=
    { rightAdj :=
        { obj := dExpObj X
          map := fun {Y₁ Y₂} g ↦ dExpCurry ((dExpEv X Y₁) ≫ g)
          map_id := fun Y ↦ by
            apply ObjectProperty.hom_ext
            ext f
            exact ContinuousMap.ext fun _ ↦ rfl
          map_comp := fun {Y₁ Y₂ Y₃} g h ↦ by
            apply ObjectProperty.hom_ext
            ext f
            exact ContinuousMap.ext fun _ ↦ rfl }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y ↦
            { toFun := fun f ↦ dExpCurry f
              invFun := fun g ↦ (X ◁ g) ≫ dExpEv X Y
              left_inv := fun f ↦ by
                apply ObjectProperty.hom_ext
                ext p
                rfl
              right_inv := fun g ↦ by
                apply ObjectProperty.hom_ext
                ext z
                exact ContinuousMap.ext fun _ ↦ rfl }
          homEquiv_naturality_left_symm := fun f g ↦ by
            apply ObjectProperty.hom_ext
            ext p
            rfl
          homEquiv_naturality_right := fun f g ↦ by
            apply ObjectProperty.hom_ext
            ext z
            exact ContinuousMap.ext fun _ ↦ rfl } }

end DirectedTopCat

end GoubaultAndDirectedTopCCC

end TopologicalSpace
