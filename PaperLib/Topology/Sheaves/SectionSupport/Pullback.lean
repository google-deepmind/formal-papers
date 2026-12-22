module

public import PaperLib.Topology.Sheaves.SectionSupport.Family
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import TauCeti.Topology.Sheaves.LocallyConstant.Stalks

/-!
# Sheaf Pullback Supports, Proper Compact-Support Functoriality, and Locally Constant Witnesses

This module establishes the sheaf stalk pullback isomorphism `F_{f(x)} ≅ (f⁻¹ F)_x`, computes the
germ support of pulled-back global sections (`supp(f^* s) = f⁻¹(supp s)`), constructs proper
pullback homomorphisms `Γ_c(Y, F) →+ Γ_c(X, f⁻¹ F)` on compactly supported sections, and provides
stalk and support formulas for `TauCeti`'s locally constant abelian sheaf
`TopCat.locallyConstantAddCommGrpSheaf` together with the discrete `ℤ` finiteness characterization
and strictness witness `Γ_c(ℤ, ℤ_ℤ) < Γ(ℤ, ℤ_ℤ)`.

## Main declarations

- `TopCat.Sheaf.stalkPullbackIso`, `TopCat.Sheaf.germ_stalkPullbackIso_hom`: canonical stalk
  isomorphism `F_{f(x)} ≅ (f⁻¹ F)_x` intertwining germs along the pullback-pushforward adjunction
  unit.
- `TopCat.Sheaf.pullbackGlobalSectionsAddHom`,
  `TopCat.Sheaf.sectionSupport_pullbackGlobalSectionsAddHom`,
  `TopCat.Sheaf.globalSectionSupport_pullbackGlobalSectionsAddHom`: global-section pullback
  homomorphism and preimage support formula.
- `CategoryTheory.Sheaf.pullbackGlobalSectionsAddHom_mem_compactSupportedSections`,
  `CategoryTheory.Sheaf.pullbackCompactSupportedSectionsAddHom`: proper functoriality of `Γ_c`.
- `TopCat.locallyConstantAbStalkIso`, `TopCat.sectionSupport_locallyConstantAbSheaf`: stalk
  identification and pointwise support formula for `TopCat.locallyConstantAddCommGrpSheaf`.
- `CategoryTheory.Sheaf.mem_compactSupportedSections_locallyConstant_int_iff`,
  `CategoryTheory.Sheaf.intIndicatorZeroSection`,
  `CategoryTheory.Sheaf.nontrivial_compactSupportedSections_locallyConstant_int`,
  `CategoryTheory.Sheaf.compactSupportedSections_locallyConstant_int_lt_top`: discrete `ℤ`
  finiteness characterization, `[Nontrivial]` witness, and strictness `Γ_c(ℤ, ℤ_ℤ) < ⊤`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-! ### Proper pullback functoriality on compactly supported sections -/

namespace TopCat.Sheaf

open TopCat.Presheaf

section Pullback

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Y.Sheaf AddCommGrpCat.{u})

/-- Canonical stalk isomorphism `F_{f(x)} ≅ (f⁻¹ F)_x` for the sheaf inverse image
`(TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F` along a continuous map `f : X ⟶ Y`. -/
noncomputable def stalkPullbackIso (x : X) :
    F.presheaf.stalk (f x) ≅
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.stalk x :=
  let hIso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
    ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.presheaf)
  TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.presheaf x ≪≫
    @asIso _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.presheaf))) hIso ≪≫
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((sheafToPresheaf _ _).mapIso ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).symm.app F))

/-- `TopCat.Sheaf.stalkPullbackIso` intertwines germs of sections over `U ⊆ Y` with germs of their
pullbacks over `f⁻¹(U) ⊆ X` via the adjunction unit `F ⟶ f_* f⁻¹ F`. -/
@[reassoc]
theorem germ_stalkPullbackIso_hom (x : X) (U : Opens Y) (hU : x ∈ (Opens.map f).obj U) :
    F.presheaf.germ U (f x) hU ≫ (stalkPullbackIso f F x).hom =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom).app
        (op U) ≫
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.germ
        ((Opens.map f).obj U) x hU := by
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.presheaf
  let e : (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P ≅
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F :=
    (TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} f).symm.app F
  have e1 := TopCat.Presheaf.germ_stalkPullbackHom AddCommGrpCat.{u} f F.presheaf x U hU
  have e2 := TopCat.Presheaf.stalkFunctor_map_germ_assoc ((Opens.map f).obj U) x hU
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom.hom)
  have e3 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj U) x hU e.hom.hom
  let adj₀ := ((Opens.map f).op.lanAdjunction AddCommGrpCat.{u}).comp
    (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  let iY := sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
  let iX := Functor.id (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  let comm1 : iY ⋙ ((Opens.map f).op.lan ⋙ presheafToSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}) ≅
      Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) ⋙ iX := Iso.refl _
  let comm2 : iX ⋙ (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (Opens.map f).op) ≅
      (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) ⋙ iY := Iso.refl _
  have hunit₁ := Adjunction.map_restrictFullyFaithful_unit_app adj₀
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (Functor.FullyFaithful.id _) comm1 comm2 F
  let adj₁ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
    AddCommGrpCat.{u} (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let adj₂ := (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have hunit := iY.congr_map (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F)
  have h1 : (((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
        F.presheaf).app (op U) ≫
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P).app (op ((Opens.map f).obj U))) ≫
      e.hom.hom.app (op ((Opens.map f).obj U)) =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom).app
        (op U) := by
    rw [Functor.map_comp] at hunit
    have hunit₁_app := congrArg (fun φ ↦ φ.app (op U)) hunit₁
    dsimp only [adj₀, comm1, comm2, iY, iX, Adjunction.comp_unit_app, Iso.refl_hom,
      NatTrans.id_app, Functor.map_id, Category.comp_id, NatTrans.comp_app,
      Functor.whiskeringLeft_obj_map] at hunit₁_app
    have hunit_app := congrArg (fun φ ↦ φ.app (op U)) hunit
    dsimp only [NatTrans.comp_app] at hunit_app
    exact (congrArg (· ≫ _) hunit₁_app.symm).trans hunit_app
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) e1).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (e2.trans (congrArg (_ ≫ ·) e3))).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans h1))

/-- The pullback homomorphism `F(Y) →+ (f⁻¹ F)(X)` on global sections induced by the adjunction
unit `F ⟶ f_* f⁻¹ F` evaluated at `op ⊤`. -/
noncomputable def pullbackGlobalSectionsAddHom :
    F.obj.obj (op ⊤) →+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).obj.obj (op ⊤) :=
  ((((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom).app
    (op (⊤ : Opens Y))).hom

/-- Definitional expansion of `TopCat.Sheaf.pullbackGlobalSectionsAddHom`. -/
theorem pullbackGlobalSectionsAddHom_def :
    pullbackGlobalSectionsAddHom f F =
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom).app
        (op (⊤ : Opens Y))).hom := rfl

/-- The germ at `x : X` of the pulled-back global section `f^*(s)` is the image of the germ of
`s` at `f x` under `TopCat.Sheaf.stalkPullbackIso f F x`. -/
@[simp]
theorem germ_pullbackGlobalSectionsAddHom (x : X) (s : F.obj.obj (op ⊤)) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.germ ⊤ x True.intro
        (pullbackGlobalSectionsAddHom f F s) =
      (stalkPullbackIso f F x).hom (F.presheaf.germ ⊤ (f x) True.intro s) :=
  (ConcreteCategory.congr_hom
    (germ_stalkPullbackIso_hom f F x ⊤ (show x ∈ (Opens.map f).obj ⊤ from True.intro)) s).symm

/-- The global germ support of the pulled-back section `f^*(s) ∈ (f⁻¹ F)(X)` equals the preimage
`f ⁻¹' F.presheaf.sectionSupport s`. -/
@[simp]
theorem sectionSupport_pullbackGlobalSectionsAddHom (s : F.obj.obj (op ⊤)) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.sectionSupport
        (pullbackGlobalSectionsAddHom f F s) =
      f ⁻¹' F.presheaf.sectionSupport s := by
  ext x
  rw [mem_sectionSupport_iff_of_mem _ True.intro, Set.mem_preimage,
    mem_sectionSupport_iff_of_mem _ True.intro, germ_pullbackGlobalSectionsAddHom]
  refine ⟨fun h h0 ↦ ?_, fun h h0 ↦ h ?_⟩
  · rw [h0, map_zero] at h; exact h rfl
  · simpa [map_zero] using congrArg (stalkPullbackIso f F x).inv h0

/-- The closed global support of the pulled-back section `f^*(s)` is the closed preimage of the
global support of `s` along `f`. -/
@[simp]
theorem globalSectionSupport_pullbackGlobalSectionsAddHom (s : F.obj.obj (op ⊤)) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.globalSectionSupport
        (pullbackGlobalSectionsAddHom f F s) =
      (F.presheaf.globalSectionSupport s).preimage f.hom.continuous :=
  Closeds.ext (sectionSupport_pullbackGlobalSectionsAddHom f F s)

end Pullback

end TopCat.Sheaf

namespace CategoryTheory.Sheaf

open TopCat.Presheaf TopCat.Sheaf

/-- Along any continuous proper map `f : X ⟶ Y`, pulling back global sections preserves compact
closed support. -/
theorem pullbackGlobalSectionsAddHom_mem_compactSupportedSections
    {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsProperMap f)
    (F : Y.Sheaf AddCommGrpCat.{u}) {s : F.obj.obj (op ⊤)} (hs : s ∈ compactSupportedSections F) :
    pullbackGlobalSectionsAddHom f F s ∈
      compactSupportedSections ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F) := by
  rw [mem_compactSupportedSections_iff, sectionSupport_pullbackGlobalSectionsAddHom]
  exact hf.isCompact_preimage (mem_compactSupportedSections_iff.mp hs)

/-- Proper pullback homomorphism `Γ_c(Y, F) →+ Γ_c(X, f⁻¹ F)` induced by a proper continuous map
`f : X ⟶ Y`. -/
noncomputable def pullbackCompactSupportedSectionsAddHom
    {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsProperMap f)
    (F : Y.Sheaf AddCommGrpCat.{u}) :
    compactSupportedSections F →+
      compactSupportedSections ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F) :=
  ((pullbackGlobalSectionsAddHom f F).comp (compactSupportedSections F).subtype).codRestrict
    (compactSupportedSections ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F))
    fun s ↦ pullbackGlobalSectionsAddHom_mem_compactSupportedSections hf F s.property

/-- Underlying global section of `pullbackCompactSupportedSectionsAddHom hf F s`. -/
@[simp]
theorem coe_pullbackCompactSupportedSectionsAddHom_apply
    {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsProperMap f)
    (F : Y.Sheaf AddCommGrpCat.{u}) (s : compactSupportedSections F) :
    Subtype.val
        (p := (· ∈ compactSupportedSections ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F)))
        (pullbackCompactSupportedSectionsAddHom hf F s) =
      pullbackGlobalSectionsAddHom f F s.val := rfl

end CategoryTheory.Sheaf

/-! ### Locally constant abelian sheaf and non-vacuity / strictness witness on discrete `ℤ` -/

namespace TopCat

section LocallyConstantAbelian

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- Point evaluation identifies the stalk `(R_X)_x` of `locallyConstantAddCommGrpSheaf X R` with
`R`. -/
noncomputable def locallyConstantAbStalkIso (x : X) :
    (locallyConstantAddCommGrpSheaf X R).presheaf.stalk x ≅ AddCommGrpCat.of R :=
  (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ locallyConstantRingCatPresheaf X R)).symm ≪≫
    (forget₂ RingCat.{u} AddCommGrpCat.{u}).mapIso
      (locallyConstantRingCatStalkIso (X := X) (R := R) x)

/-- The stalk isomorphism `TopCat.locallyConstantAbStalkIso` sends the germ of a locally constant
section `f` at `x ∈ U` to its value `f ⟨x, hx⟩`. -/
@[simp]
theorem locallyConstantAbStalkIso_hom_germ
    (x : X) (U : Opens X) (hx : x ∈ U) (f : LocallyConstant U R) :
    (locallyConstantAbStalkIso (X := X) (R := R) x).hom
      ((locallyConstantAddCommGrpSheaf X R).presheaf.germ U x hx f) = f ⟨x, hx⟩ := by
  dsimp only [locallyConstantAbStalkIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    AddCommGrpCat.comp_apply]
  have h := ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv (forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ locallyConstantRingCatPresheaf X R) (op ⟨U, hx⟩)) f
  exact (congrArg ((forget₂ RingCat.{u} AddCommGrpCat.{u}).map
    (locallyConstantRingCatStalkIso (X := X) (R := R) x).hom) h).trans
    (locallyConstantRingCatStalkIso_hom_germ x U hx f)

/-- The germ support of a locally constant section `s` over `U` is `{x ∈ U | s x ≠ 0}`. -/
@[simp]
theorem sectionSupport_locallyConstantAbSheaf
    (U : Opens X) (s : LocallyConstant U R) :
    (locallyConstantAddCommGrpSheaf X R).presheaf.sectionSupport (U := U) s =
      {x : X | ∃ hx : x ∈ U, s ⟨x, hx⟩ ≠ 0} := by
  ext x
  refine (Presheaf.mem_sectionSupport_iff (F := (locallyConstantAddCommGrpSheaf X R).presheaf)
    (U := U) (x := x) (s := s)).trans ?_
  rw [Set.mem_ofPred_eq]
  refine exists_congr fun hx ↦ ⟨fun hg h0 ↦ hg ?_, fun hs hg ↦ hs ?_⟩
  · apply ((ConcreteCategory.isIso_iff_bijective
      (locallyConstantAbStalkIso (X := X) (R := R) x).hom).mp inferInstance).1
    rw [locallyConstantAbStalkIso_hom_germ, h0, map_zero]
  · have h0 := congrArg (locallyConstantAbStalkIso (X := X) (R := R) x).hom hg
    rwa [locallyConstantAbStalkIso_hom_germ, map_zero] at h0

end LocallyConstantAbelian

end TopCat

namespace CategoryTheory.Sheaf

open TopCat

/-- On discrete `ℤ`, a global section `s` of the locally constant sheaf `ℤ_ℤ` belongs to
`Γ_c(ℤ, ℤ_ℤ)` if and only if its support `{n : ℤ | s n ≠ 0}` is finite. -/
theorem mem_compactSupportedSections_locallyConstant_int_iff
    (s : (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ).obj.obj (op ⊤)) :
    s ∈ compactSupportedSections (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ) ↔
      (Function.support fun n : ℤ ↦
        DFunLike.coe (F := LocallyConstant (⊤ : Opens (TopCat.of ℤ)) ℤ) s
          ⟨n, True.intro⟩).Finite := by
  rw [mem_compactSupportedSections_iff]
  have hsupp := sectionSupport_locallyConstantAbSheaf
    (X := TopCat.of ℤ) (R := ℤ) (⊤ : Opens (TopCat.of ℤ)) s
  rw [hsupp]
  have hset : {n : TopCat.of ℤ | ∃ hn : n ∈ (⊤ : Opens (TopCat.of ℤ)),
      DFunLike.coe (F := LocallyConstant (⊤ : Opens (TopCat.of ℤ)) ℤ) s ⟨n, hn⟩ ≠ 0} =
      Function.support (fun n : ℤ ↦
        DFunLike.coe (F := LocallyConstant (⊤ : Opens (TopCat.of ℤ)) ℤ) s ⟨n, True.intro⟩) := by
    ext n; simp [Function.mem_support]
  rw [hset]
  exact isCompact_iff_finite

/-- The Kronecker indicator section at `0 : ℤ`, as a global section of `ℤ_ℤ` on discrete `ℤ`. -/
def intIndicatorZeroSection :
    (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ).obj.obj (op ⊤) :=
  (⟨fun x ↦ if x.val = (0 : ℤ) then 1 else 0, IsLocallyConstant.of_discrete _⟩ :
    LocallyConstant (⊤ : Opens (TopCat.of ℤ)) ℤ)

/-- The indicator section at `0 : ℤ` is nonzero and compactly supported on discrete `ℤ`. -/
theorem intIndicatorZeroSection_mem_compactSupportedSections_and_ne_zero :
    intIndicatorZeroSection ∈
        compactSupportedSections (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ) ∧
      intIndicatorZeroSection ≠ 0 := by
  refine ⟨(mem_compactSupportedSections_locallyConstant_int_iff _).mpr ?_, fun h0 ↦ ?_⟩
  · refine (Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_
    rw [Function.mem_support] at hn
    by_contra h0; exact hn (ite_eq_right h0)
  · have heval := DFunLike.congr_fun
      (F := LocallyConstant (⊤ : Opens (TopCat.of ℤ)) ℤ) h0 ⟨0, True.intro⟩
    change (if (0 : ℤ) = 0 then (1 : ℤ) else 0) = 0 at heval
    norm_num at heval

/-- `Γ_c(ℤ, ℤ_ℤ)` is a nontrivial group on discrete `ℤ`. -/
theorem nontrivial_compactSupportedSections_locallyConstant_int :
    Nontrivial (compactSupportedSections (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ)) := by
  obtain ⟨hmem, hne⟩ := intIndicatorZeroSection_mem_compactSupportedSections_and_ne_zero
  exact ⟨⟨intIndicatorZeroSection, hmem⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- The constant global section `1` of `ℤ_ℤ` on discrete `ℤ` is not compactly supported. -/
theorem const_one_notMem_compactSupportedSections_locallyConstant_int :
    (show (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ).obj.obj (op ⊤) from
      LocallyConstant.const (⊤ : Opens (TopCat.of ℤ)) (1 : ℤ)) ∉
      compactSupportedSections (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ) := by
  rw [mem_compactSupportedSections_locallyConstant_int_iff]
  have hsupp : (Function.support fun n : ℤ ↦
      DFunLike.coe (F := LocallyConstant (⊤ : Opens (TopCat.of ℤ)) ℤ)
        (LocallyConstant.const (⊤ : Opens (TopCat.of ℤ)) (1 : ℤ)) ⟨n, True.intro⟩) =
      Set.univ := by ext n; simp
  rw [hsupp]
  exact Set.infinite_univ

/-- On discrete `ℤ`, compactly supported global sections of `ℤ_ℤ` form a strict subgroup of all
global sections: `Γ_c(ℤ, ℤ_ℤ) < ⊤`. -/
theorem compactSupportedSections_locallyConstant_int_lt_top :
    compactSupportedSections (locallyConstantAddCommGrpSheaf (TopCat.of ℤ) ℤ) < ⊤ := by
  rw [lt_top_iff_ne_top]
  exact fun htop ↦ const_one_notMem_compactSupportedSections_locallyConstant_int
    (htop ▸ AddSubgroup.mem_top _)

end CategoryTheory.Sheaf
