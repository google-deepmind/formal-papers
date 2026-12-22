module

public import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.Construction
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme

import TauCeti.Algebra.MonoidAlgebra.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

/-!
# Minimality, Universal Property, Base Change, and Rational Witnesses for `G⁰`

This module packages the identity component `G⁰` of a locally connected group scheme `G` over a
field `K` as an open and closed subgroup scheme (`identityComponentOpenSubgroup`,
`identityComponentClosedSubgroup`), proves minimality among open subgroup schemes
(`OrderBot (OpenSubgroupScheme G)` and `existsUnique_identityComponent_lift`), establishes the
universal property for homomorphisms from connected group schemes (`liftToIdentityComponent` and
`identityComponentIsoOfConnectedOpenSubgroup`), characterizes connectedness and geometric
connectedness via `IsIso (identityComponentι G)`, proves field-extension base-change invariance
(`identityComponentBaseChangeIso`), and constructs nontrivial connected and disconnected rational
witnesses using `𝔾_{m, ℚ}` and `μ_{2, ℚ}`.

## Main declarations

* `TauCeti.GroupScheme.identityComponentOpenSubgroup`,
  `TauCeti.GroupScheme.identityComponentClosedSubgroup`,
  `TauCeti.GroupScheme.identityComponentLift`,
  `TauCeti.GroupScheme.existsUnique_identityComponent_lift`,
  `TauCeti.GroupScheme.instOrderBotOpenSubgroupScheme`
* `TauCeti.GroupScheme.liftToIdentityComponent`,
  `TauCeti.GroupScheme.existsUnique_liftToIdentityComponent`,
  `TauCeti.GroupScheme.identityComponentIsoOfConnectedOpenSubgroup`
* `TauCeti.GroupScheme.isIso_identityComponentι_iff_connectedSpace`,
  `TauCeti.GroupScheme.isIso_identityComponentι_iff_geometricallyConnected`,
  `TauCeti.GroupScheme.identityComponentBaseChangeIso`
* `TauCeti.GroupScheme.nontrivial_multiplicativeGroupScheme_rat`,
  `TauCeti.GroupScheme.connectedSpace_multiplicativeGroupScheme_rat`,
  `TauCeti.GroupScheme.isIso_identityComponentι_multiplicativeGroupScheme_rat`,
  `TauCeti.GroupScheme.not_connectedSpace_rootsOfUnity_two_rat`,
  `TauCeti.GroupScheme.nontrivial_rootsOfUnity_two_rat`,
  `TauCeti.GroupScheme.identityComponentRootsOfUnityTwoRatIso`
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

/-! ### Minimality, universal property, connectedness criteria, and base change -/

section IdentityComponent

variable {K : Type u} [Field K]

/-- The identity component `G⁰` packaged as an open subgroup scheme of `G`. -/
noncomputable def identityComponentOpenSubgroup (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : OpenSubgroupScheme G :=
  OpenSubgroupScheme.mk (identityComponentι G)

/-- Explicit definition of `identityComponentOpenSubgroup`. -/
theorem identityComponentOpenSubgroup_def (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    identityComponentOpenSubgroup G = OpenSubgroupScheme.mk (identityComponentι G) := by rfl

/-- The underlying subobject of `identityComponentOpenSubgroup G` is
`Subobject.mk (identityComponentι G)`. -/
@[simp, grind =]
theorem coe_identityComponentOpenSubgroup (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    (identityComponentOpenSubgroup G).val = Subobject.mk (identityComponentι G) := by
  rw [identityComponentOpenSubgroup_def, OpenSubgroupScheme.coe_mk]

/-- The identity component `G⁰` packaged as a closed subgroup scheme of `G`. -/
noncomputable def identityComponentClosedSubgroup (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : ClosedSubgroupScheme G :=
  (identityComponentOpenSubgroup G).toClosedSubgroupScheme

/-- Explicit definition of `identityComponentClosedSubgroup`. -/
theorem identityComponentClosedSubgroup_def (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    identityComponentClosedSubgroup G =
      (identityComponentOpenSubgroup G).toClosedSubgroupScheme := by rfl

/-- Every open subgroup-scheme homomorphism `j : H ⟶ G` over `Spec K` contains `G⁰` in its range. -/
theorem identityComponentOpen_subset_range_of_isOpenImmersion {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    (identityComponentOpen G : Set G.X.left) ⊆ Set.range j.hom.hom.left := by
  have hclopen : IsClopen (Set.range j.hom.hom.left) :=
    isClopen_range_of_isOpenImmersion_grpHom j.hom.hom
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  have he_mem : η[G.X].left ptK ∈ Set.range j.hom.hom.left := by
    rw [← IsMonHom.one_hom j.hom.hom]; exact ⟨η[H.X].left ptK, rfl⟩
  rw [coe_identityComponentOpen]
  exact hclopen.connectedComponent_subset he_mem

private lemma isMonHom_of_comp_mono {S : Scheme.{u}} {A B C : Over S} [GrpObj A] [GrpObj B]
    [GrpObj C] (f : A ⟶ B) (j : B ⟶ C) [IsMonHom j] [Mono j] [IsMonHom (f ≫ j)] :
    IsMonHom f where
  one_hom := (cancel_mono j).1
    (by rw [Category.assoc, IsMonHom.one_hom (f ≫ j), IsMonHom.one_hom j])
  mul_hom := (cancel_mono j).1 <| calc
    (μ[A] ≫ f) ≫ j = μ[A] ≫ f ≫ j := Category.assoc _ _ _
    _ = ((f ≫ j) ⊗ₘ (f ≫ j)) ≫ μ[C] := IsMonHom.mul_hom (f ≫ j)
    _ = (f ⊗ₘ f) ≫ (j ⊗ₘ j) ≫ μ[C] := by rw [tensorHom_comp_tensorHom_assoc]
    _ = (f ⊗ₘ f) ≫ μ[B] ≫ j := by rw [IsMonHom.mul_hom j]
    _ = ((f ⊗ₘ f) ≫ μ[B]) ≫ j := (Category.assoc _ _ _).symm

private lemma identityComponent_range_subset_open {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    Set.range (identityComponentι G).hom.hom.left ⊆ Set.range j.hom.hom.left := by
  rw [range_identityComponentι, ← coe_identityComponentOpen]
  exact identityComponentOpen_subset_range_of_isOpenImmersion j

/-- The canonical lift of `identityComponentι G` through any open subgroup homomorphism
`j : H ⟶ G`. -/
noncomputable def identityComponentLift {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    identityComponent G ⟶ H :=
  let hsub := identityComponent_range_subset_open j
  let fOver := openImmersionOverLift j.hom.hom (identityComponentι G).hom.hom hsub
  have hfcomp : fOver ≫ j.hom.hom = (identityComponentι G).hom.hom :=
    openImmersionOverLift_comp _ _ hsub
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (fOver ≫ j.hom.hom) := by rw [hfcomp]; infer_instance
  have : IsMonHom fOver := isMonHom_of_comp_mono fOver j.hom.hom
  Grp.homMk fOver

/-- Composing `identityComponentLift j` with `j` recovers `identityComponentι G`. -/
@[reassoc (attr := simp)]
theorem identityComponentLift_comp {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    identityComponentLift j ≫ j = identityComponentι G := by
  apply (Grp.forget _).map_injective
  exact openImmersionOverLift_comp j.hom.hom (identityComponentι G).hom.hom
    (identityComponent_range_subset_open j)

/-- **Minimality of the identity component among open subgroup schemes.** Every open subgroup
homomorphism `j : H ⟶ G` over `Spec K` admits a unique factorization of `identityComponentι G`. -/
theorem existsUnique_identityComponent_lift {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    ∃! f : identityComponent G ⟶ H, f ≫ j = identityComponentι G :=
  ⟨identityComponentLift j, identityComponentLift_comp j, fun _ hf ↦
    (cancel_mono j).1 (hf.trans (identityComponentLift_comp j).symm)⟩

/-- Every open subgroup scheme of `G` contains `identityComponentOpenSubgroup G`. -/
theorem identityComponentOpenSubgroup_le {G : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] (P : OpenSubgroupScheme G) :
    identityComponentOpenSubgroup G ≤ P := by
  refine Subtype.coe_le_coe.1 ?_
  rw [coe_identityComponentOpenSubgroup, ← Subobject.mk_arrow P.val]
  exact Subobject.mk_le_mk_of_comm (identityComponentLift P.val.arrow)
    (identityComponentLift_comp P.val.arrow)

/-- `identityComponentOpenSubgroup G` is the bottom element of `OpenSubgroupScheme G`. -/
noncomputable instance instOrderBotOpenSubgroupScheme (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] : OrderBot (OpenSubgroupScheme G) where
  bot := identityComponentOpenSubgroup G
  bot_le := identityComponentOpenSubgroup_le

/-- The bottom element `⊥ : OpenSubgroupScheme G` is `identityComponentOpenSubgroup G`. -/
@[simp]
theorem bot_eq_identityComponentOpenSubgroup (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    (⊥ : OpenSubgroupScheme G) = identityComponentOpenSubgroup G := by rfl

private lemma range_subset_identityComponent_of_connectedSpace {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (k : H ⟶ G) :
    Set.range k.hom.hom.left ⊆ Set.range (identityComponentι G).hom.hom.left := by
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  rw [range_identityComponentι]
  have heval : k.hom.hom.left (η[H.X].left ptK) = η[G.X].left ptK := by
    have hone := congrArg (fun f ↦ f.left ptK) (IsMonHom.one_hom k.hom.hom)
    simpa only [Over.comp_left, Scheme.Hom.comp_apply] using hone
  exact (isPreconnected_range k.hom.hom.left.continuous).subset_connectedComponent
    ⟨η[H.X].left ptK, heval⟩

/-- Lift any homomorphism `k : H ⟶ G` from a connected group scheme `H` over `Spec K` into `G⁰`. -/
noncomputable def liftToIdentityComponent {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (k : H ⟶ G) :
    H ⟶ identityComponent G :=
  let hsub := range_subset_identityComponent_of_connectedSpace k
  let gOver := openImmersionOverLift (identityComponentι G).hom.hom k.hom.hom hsub
  have hgcomp : gOver ≫ (identityComponentι G).hom.hom = k.hom.hom :=
    openImmersionOverLift_comp _ _ hsub
  have : Mono (identityComponentι G).hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (gOver ≫ (identityComponentι G).hom.hom) := by rw [hgcomp]; infer_instance
  have : IsMonHom gOver := isMonHom_of_comp_mono gOver (identityComponentι G).hom.hom
  Grp.homMk gOver

/-- Composing `liftToIdentityComponent k` with `identityComponentι G` recovers `k`. -/
@[reassoc (attr := simp)]
theorem liftToIdentityComponent_comp {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (k : H ⟶ G) :
    liftToIdentityComponent k ≫ identityComponentι G = k := by
  apply (Grp.forget _).map_injective
  exact openImmersionOverLift_comp (identityComponentι G).hom.hom k.hom.hom
    (range_subset_identityComponent_of_connectedSpace k)

/-- **Universal property of `G⁰` for connected sources.** Every homomorphism `k : H ⟶ G` from a
connected group scheme `H` over `Spec K` factors uniquely through `identityComponentι G`. -/
theorem existsUnique_liftToIdentityComponent {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (k : H ⟶ G) :
    ∃! g : H ⟶ identityComponent G, g ≫ identityComponentι G = k :=
  ⟨liftToIdentityComponent k, liftToIdentityComponent_comp k, fun _ hg ↦
    (cancel_mono (identityComponentι G)).1 (hg.trans (liftToIdentityComponent_comp k).symm)⟩

/-- Any connected group scheme `H` admitting an open-immersion homomorphism `j : H ⟶ G` over
`Spec K` is canonically isomorphic in `Grp (Over (Spec K))` to `identityComponent G`. -/
noncomputable def identityComponentIsoOfConnectedOpenSubgroup {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (j : H ⟶ G)
    [IsOpenImmersion j.hom.hom.left] : identityComponent G ≅ H where
  hom := identityComponentLift j
  inv := liftToIdentityComponent j
  hom_inv_id := (cancel_mono (identityComponentι G)).1 <| by
    rw [Category.assoc, liftToIdentityComponent_comp, identityComponentLift_comp, Category.id_comp]
  inv_hom_id := (cancel_mono j).1 <| by
    rw [Category.assoc, identityComponentLift_comp, liftToIdentityComponent_comp, Category.id_comp]

/-- The forward isomorphism `identityComponentIsoOfConnectedOpenSubgroup j` intertwines `j` with
`identityComponentι G`. -/
@[reassoc (attr := simp)]
theorem identityComponentIsoOfConnectedOpenSubgroup_hom_comp {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (j : H ⟶ G)
    [IsOpenImmersion j.hom.hom.left] :
    (identityComponentIsoOfConnectedOpenSubgroup j).hom ≫ j = identityComponentι G :=
  identityComponentLift_comp j

/-- The inverse isomorphism `identityComponentIsoOfConnectedOpenSubgroup j` intertwines
`identityComponentι G` with `j`. -/
@[reassoc (attr := simp)]
theorem identityComponentIsoOfConnectedOpenSubgroup_inv_comp {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [ConnectedSpace H.X.left] (j : H ⟶ G)
    [IsOpenImmersion j.hom.hom.left] :
    (identityComponentIsoOfConnectedOpenSubgroup j).inv ≫ identityComponentι G = j :=
  liftToIdentityComponent_comp j

/-- **Connectedness criterion for `identityComponentι`.** The inclusion `G⁰ ⟶ G` is an isomorphism
if and only if `G` is connected. -/
theorem isIso_identityComponentι_iff_connectedSpace (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    IsIso (identityComponentι G) ↔ ConnectedSpace G.X.left := by
  constructor
  · intro hIso
    have hLeftIso : IsIso (identityComponentι G).hom.hom.left :=
      inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map (identityComponentι G)))
    exact (asIso (identityComponentι G).hom.hom.left).hom.homeomorph.connectedSpace_iff.mp
      inferInstance
  · intro hConn
    have hsurj : Function.Surjective (identityComponentι G).hom.hom.left := fun x ↦ by
      rw [← Set.mem_range, range_identityComponentι,
        PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ x
    have : Epi (identityComponentι G).hom.hom.left.base := (TopCat.epi_iff_surjective _).mpr hsurj
    have : IsIso (identityComponentι G).hom.hom.left :=
      IsOpenImmersion.isIso (identityComponentι G).hom.hom.left
    exact (isIso_iff_of_reflects_iso (identityComponentι G)
      (Grp.forget₂Mon (Over (Spec (.of K))) ⋙ Mon.forget (Over (Spec (.of K))) ⋙
        Over.forget (Spec (.of K)))).mp ‹_›

/-- **Geometric connectedness criterion for `identityComponentι`.** The inclusion `G⁰ ⟶ G` is an
isomorphism if and only if `G ⟶ Spec K` is geometrically connected. -/
theorem isIso_identityComponentι_iff_geometricallyConnected (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    IsIso (identityComponentι G) ↔ GeometricallyConnected G.X.hom :=
  (isIso_identityComponentι_iff_connectedSpace G).trans
    (connectedSpace_iff_geometricallyConnected G)

/-- Base change of `identityComponent G` along any field extension `s : Spec L ⟶ Spec K` has
connected underlying scheme. -/
instance connectedSpace_pullback_mapGrp_identityComponent {L : Type u} [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K)) (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    ConnectedSpace ((Over.pullback s).mapGrp.obj (identityComponent G)).X.left := by
  change ConnectedSpace ↥(pullback (identityComponent G).X.hom s)
  exact pullback_of_geometrically (P := (ConnectedSpace ·))
    GeometricallyConnected.geometrically_connectedSpace L s

/-- **Field-extension base-change invariance of the identity component.** For any field extension
morphism `s : Spec L ⟶ Spec K` and locally connected `G` over `Spec K` whose base change `G_L` is
locally connected, `(G⁰)_L` is canonically isomorphic in `Grp (Over (Spec L))` to `(G_L)⁰`. -/
noncomputable def identityComponentBaseChangeIso {L : Type u} [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K)) (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left]
    [LocallyConnectedSpace ((Over.pullback s).mapGrp.obj G).X.left] :
    (Over.pullback s).mapGrp.obj (identityComponent G) ≅
      identityComponent ((Over.pullback s).mapGrp.obj G) :=
  (identityComponentIsoOfConnectedOpenSubgroup
    ((Over.pullback s).mapGrp.map (identityComponentι G))).symm

/-- The forward base-change isomorphism `(G⁰)_L ≅ (G_L)⁰` intertwines the identity-component
inclusion of `G_L` with the base change of `identityComponentι G`. -/
@[reassoc (attr := simp)]
theorem identityComponentBaseChangeIso_hom_comp_ι {L : Type u} [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K)) (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left]
    [LocallyConnectedSpace ((Over.pullback s).mapGrp.obj G).X.left] :
    (identityComponentBaseChangeIso s G).hom ≫
        identityComponentι ((Over.pullback s).mapGrp.obj G) =
      (Over.pullback s).mapGrp.map (identityComponentι G) :=
  identityComponentIsoOfConnectedOpenSubgroup_inv_comp _

/-- The inverse base-change isomorphism `(G_L)⁰ ≅ (G⁰)_L` intertwines the base change of
`identityComponentι G` with the identity-component inclusion of `G_L`. -/
@[reassoc (attr := simp)]
theorem identityComponentBaseChangeIso_inv_comp_map_ι {L : Type u} [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K)) (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left]
    [LocallyConnectedSpace ((Over.pullback s).mapGrp.obj G).X.left] :
    (identityComponentBaseChangeIso s G).inv ≫
        (Over.pullback s).mapGrp.map (identityComponentι G) =
      identityComponentι ((Over.pullback s).mapGrp.obj G) :=
  identityComponentIsoOfConnectedOpenSubgroup_hom_comp _

/-- Base change of a locally-of-finite-type group scheme remains locally of finite type. -/
instance locallyOfFiniteType_pullback_mapGrp_hom {S T : Scheme.{u}} (s : T ⟶ S)
    (G : Grp (Over S)) [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((Over.pullback s).mapGrp.obj G).X.hom := by
  change LocallyOfFiniteType (pullback.snd G.X.hom s); infer_instance

end IdentityComponent

/-! ### Connected vs. disconnected group-scheme witnesses over `ℚ` -/

section RationalWitnesses

/-- The multiplicative group scheme `𝔾_{m, ℚ}` over `Spec ℚ` has nontrivial underlying scheme. -/
theorem nontrivial_multiplicativeGroupScheme_rat :
    Nontrivial (DiagonalizableGroup.multiplicativeGroupScheme ℚ).X.left := by
  rw [DiagonalizableGroup.groupScheme_X_left]
  change Nontrivial (PrimeSpectrum (MonoidAlgebra ℚ
    (DiagonalizableGroup.multiplicativeCharacterGroup.{0})))
  let G := DiagonalizableGroup.multiplicativeCharacterGroup.{0}
  let χ₁ : G →* ℚˣ := DiagonalizableGroup.uliftZPowersMulEquiv ℚˣ 1
  let u₂ : ℚˣ := Units.mk0 2 (by norm_num)
  let χ₂ : G →* ℚˣ := DiagonalizableGroup.uliftZPowersMulEquiv ℚˣ u₂
  let f₁ : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
    ((DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ) (G := G)).symm χ₁).ofConv
  let f₂ : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
    ((DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ) (G := G)).symm χ₂).ofConv
  refine ⟨⟨PrimeSpectrum.comap f₁.toRingHom ⊥, PrimeSpectrum.comap f₂.toRingHom ⊥, fun h ↦ ?_⟩⟩
  let g : G := ULift.up (Multiplicative.ofAdd 1)
  have hfg (u : ℚˣ) :
      (((DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ) (G := G)).symm
        (DiagonalizableGroup.uliftZPowersMulEquiv ℚˣ u)).ofConv)
        (MonoidAlgebra.single g 1) = (u : ℚ) := by
    rw [DiagonalizableGroup.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
      DiagonalizableGroup.point_single_one]
    change (DiagonalizableGroup.uliftZPowersMulEquiv ℚˣ u
      (ULift.up (Multiplicative.ofAdd 1)) : ℚ) = (u : ℚ)
    simp
  have hf₁g : f₁ (MonoidAlgebra.single g 1) = 1 := hfg 1
  have hf₂g : f₂ (MonoidAlgebra.single g 1) = 2 := hfg u₂
  have hm₁ : MonoidAlgebra.single g (1 : ℚ) - 1 ∈ (PrimeSpectrum.comap f₁.toRingHom ⊥).asIdeal := by
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hf₁g]
  have hm₂ := h ▸ hm₁
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, hf₂g] at hm₂
  have hbot : (2 : ℚ) - 1 = 0 := Ideal.mem_bot.mp hm₂
  norm_num at hbot

/-- The multiplicative group scheme `𝔾_{m, ℚ}` over `Spec ℚ` has connected underlying scheme. -/
theorem connectedSpace_multiplicativeGroupScheme_rat :
    ConnectedSpace (DiagonalizableGroup.multiplicativeGroupScheme ℚ).X.left := by
  rw [DiagonalizableGroup.groupScheme_X_left]
  change ConnectedSpace (PrimeSpectrum (MonoidAlgebra ℚ
    (DiagonalizableGroup.multiplicativeCharacterGroup.{0})))
  let e : MonoidAlgebra ℚ (DiagonalizableGroup.multiplicativeCharacterGroup.{0}) ≃+*
      MonoidAlgebra ℚ (Multiplicative ℤ) :=
    (MonoidAlgebra.domCongr ℚ ℚ (MulEquiv.ulift :
      ULift.{0} (Multiplicative ℤ) ≃* Multiplicative ℤ)).toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mpr inferInstance

/-- The structural morphism of `𝔾_{m, ℚ}` over `Spec ℚ` is geometrically connected. -/
theorem geometricallyConnected_multiplicativeGroupScheme_rat :
    GeometricallyConnected (DiagonalizableGroup.multiplicativeGroupScheme ℚ).X.hom :=
  (connectedSpace_iff_geometricallyConnected
    (DiagonalizableGroup.multiplicativeGroupScheme ℚ)).mp
    connectedSpace_multiplicativeGroupScheme_rat

/-- The identity-component inclusion `(𝔾_{m, ℚ})⁰ ⟶ 𝔾_{m, ℚ}` is an isomorphism. -/
theorem isIso_identityComponentι_multiplicativeGroupScheme_rat :
    IsIso (identityComponentι (DiagonalizableGroup.multiplicativeGroupScheme ℚ)) :=
  (isIso_identityComponentι_iff_connectedSpace
    (DiagonalizableGroup.multiplicativeGroupScheme ℚ)).mpr
    connectedSpace_multiplicativeGroupScheme_rat

/-- The roots-of-unity group scheme `μ_{2, ℚ}` over `Spec ℚ` is not connected. -/
theorem not_connectedSpace_rootsOfUnity_two_rat :
    ¬ ConnectedSpace (RootsOfUnityGroup.groupScheme ℚ 2).X.left := by
  rw [DiagonalizableGroup.groupScheme_X_left]
  change ¬ ConnectedSpace (PrimeSpectrum (MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup.{0} 2)))
  rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
  push Not
  let G := RootsOfUnityGroup.characterGroup.{0} 2
  let g : G := ULift.up (RootsOfUnityGroup.generator 2)
  have hg_sq : g ^ 2 = 1 := by
    ext; exact RootsOfUnityGroup.generator_pow_eq_one 2
  let s : MonoidAlgebra ℚ G := MonoidAlgebra.single g 1
  have hs_sq : s ^ 2 = 1 := by rw [MonoidAlgebra.single_pow, one_pow, hg_sq, MonoidAlgebra.one_def]
  let halfR : MonoidAlgebra ℚ G := algebraMap ℚ (MonoidAlgebra ℚ G) (2⁻¹ : ℚ)
  let e : MonoidAlgebra ℚ G := halfR * (1 + s)
  refine ⟨e, ?_, ?_, ?_⟩
  · change e * e = e
    have hhalf_sq : halfR * halfR * 2 = halfR := by
      have hm := congrArg (algebraMap ℚ (MonoidAlgebra ℚ G))
        (by norm_num : (2⁻¹ : ℚ) * 2⁻¹ * 2 = 2⁻¹)
      simpa only [halfR, map_mul, map_ofNat] using hm
    calc
      e * e = halfR * halfR * (1 + 2 * s + s ^ 2) := by simp only [e]; ring
      _ = (halfR * halfR * 2) * (1 + s) := by rw [hs_sq]; ring
      _ = e := by rw [hhalf_sq]
  · intro h0
    let ε : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ := Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ G)
    have hεs : ε s = 1 := by
      change Coalgebra.counit (R := ℚ) (MonoidAlgebra.single g (1 : ℚ)) = 1; simp
    have hεe : ε e = 1 := by
      simp only [e, halfR, map_mul, AlgHom.commutes, map_add, map_one, hεs]; norm_num
    exact one_ne_zero (hεe.symm.trans (by rw [h0, map_zero]))
  · intro h1
    let ζ : rootsOfUnity 2 ℚ := ⟨-1, by ext; norm_num⟩
    let pSign := (RootsOfUnityGroup.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm ζ
    let χ : G →* ℚˣ :=
      (DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ) (G := Multiplicative (ZMod 2))
        pSign).comp (MulEquiv.ulift : G ≃* Multiplicative (ZMod 2)).toMonoidHom
    let fSign : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
      ((DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ) (G := G)).symm χ).ofConv
    have hfs : fSign s = -1 := by
      change ((DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ) (G := G)).symm χ).ofConv
        (MonoidAlgebra.single g 1) = -1
      rw [DiagonalizableGroup.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
        DiagonalizableGroup.point_single_one]
      exact RootsOfUnityGroup.pointsMulEquiv_symm_apply_single_generator (R := ℚ) (A := ℚ) 2 ζ
    have hfe : fSign e = 0 := by
      simp only [e, halfR, map_mul, AlgHom.commutes, map_add, map_one, hfs]; norm_num
    exact one_ne_zero ((by rw [h1, map_one] : fSign e = 1).symm.trans hfe)

/-- The roots-of-unity group scheme `μ_{2, ℚ}` over `Spec ℚ` has nontrivial underlying scheme. -/
theorem nontrivial_rootsOfUnity_two_rat :
    Nontrivial (RootsOfUnityGroup.groupScheme ℚ 2).X.left := by
  have hne : Nonempty (RootsOfUnityGroup.groupScheme ℚ 2).X.left :=
    ⟨η[(RootsOfUnityGroup.groupScheme ℚ 2).X].left (IsLocalRing.closedPoint ℚ)⟩
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact not_connectedSpace_rootsOfUnity_two_rat ⟨hne⟩

/-- The identity-component inclusion `(μ_{2, ℚ})⁰ ⟶ μ_{2, ℚ}` is not an isomorphism. -/
theorem not_isIso_identityComponentι_rootsOfUnity_two_rat :
    ¬ IsIso (identityComponentι (RootsOfUnityGroup.groupScheme ℚ 2)) :=
  mt (isIso_identityComponentι_iff_connectedSpace (RootsOfUnityGroup.groupScheme ℚ 2)).mp
    not_connectedSpace_rootsOfUnity_two_rat

/-- The canonical homomorphism from the trivial group scheme into `μ_{2, ℚ}` over `Spec ℚ` is an
open immersion on underlying schemes. -/
instance instIsOpenImmersionTrivialToRootsOfUnityTwoRat :
    IsOpenImmersion (0 : Grp.trivial (Over (Spec (.of ℚ))) ⟶
      RootsOfUnityGroup.groupScheme ℚ 2).hom.hom.left := by
  let μ₂ := RootsOfUnityGroup.groupScheme ℚ 2
  have hcard : Nat.card (RootsOfUnityGroup.characterGroup.{0} 2) = 2 :=
    (Nat.card_congr (Equiv.ulift : ULift.{0} (Multiplicative (ZMod 2)) ≃
      Multiplicative (ZMod 2))).trans <|
      (Nat.card_congr (Multiplicative.ofAdd : ZMod 2 ≃ Multiplicative (ZMod 2))).trans
        (Nat.card_zmod 2)
  have hetale_alg : Algebra.Etale ℚ
      (MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup.{0} 2)) :=
    TauCeti.MonoidAlgebra.etale_of_isUnit_card ℚ _ (by rw [hcard]; norm_num)
  have hunram_spec : TauCeti.AlgebraicGeometry.Unramified (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup.{0} 2))))) := by
    have : Etale (Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup.{0} 2))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr hetale_alg
    infer_instance
  have : MorphismProperty.RespectsIso @TauCeti.AlgebraicGeometry.Unramified :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hunram : TauCeti.AlgebraicGeometry.Unramified μ₂.X.hom := by
    change TauCeti.AlgebraicGeometry.Unramified
      ((DiagonalizableGroup.groupScheme ℚ (RootsOfUnityGroup.characterGroup 2)).X.hom)
    rw [DiagonalizableGroup.groupScheme_def, TauCeti.hopfSpec_obj_X_hom,
      MorphismProperty.cancel_left_of_respectsIso (P := @TauCeti.AlgebraicGeometry.Unramified)
        (eqToHom (TauCeti.hopfSpec_obj_X_left ℚ _))]
    exact hunram_spec
  change IsOpenImmersion η[μ₂.X].left
  have hcomp_open : IsOpenImmersion (η[μ₂.X].left ≫ μ₂.X.hom) := by
    rw [η[μ₂.X].w]; exact inferInstanceAs (IsOpenImmersion (𝟙 (Spec (.of ℚ))))
  exact MorphismProperty.of_postcomp @IsOpenImmersion
    (W' := @TauCeti.AlgebraicGeometry.Unramified) η[μ₂.X].left μ₂.X.hom hunram hcomp_open

/-- The underlying scheme of the trivial group scheme over `Spec K` is connected. -/
instance connectedSpace_trivial_over_field {K : Type u} [Field K] :
    ConnectedSpace (Grp.trivial (Over (Spec (.of K)))).X.left := by
  change ConnectedSpace ↥(Spec (.of K)); infer_instance

/-- The identity component `(μ_{2, ℚ})⁰` of `μ_{2, ℚ}` is canonically isomorphic in
`Grp (Over (Spec ℚ))` to the trivial group scheme `Spec ℚ`. -/
noncomputable def identityComponentRootsOfUnityTwoRatIso :
    identityComponent (RootsOfUnityGroup.groupScheme ℚ 2) ≅
      Grp.trivial (Over (Spec (.of ℚ))) :=
  identityComponentIsoOfConnectedOpenSubgroup
    (0 : Grp.trivial (Over (Spec (.of ℚ))) ⟶ RootsOfUnityGroup.groupScheme ℚ 2)

/-- Composing the forward isomorphism `(μ_{2, ℚ})⁰ ≅ Spec ℚ` with the zero homomorphism into
`μ_{2, ℚ}` recovers the identity-component inclusion `identityComponentι`. -/
@[reassoc]
theorem identityComponentRootsOfUnityTwoRatIso_hom_comp_zero :
    identityComponentRootsOfUnityTwoRatIso.hom ≫
        (0 : Grp.trivial (Over (Spec (.of ℚ))) ⟶ RootsOfUnityGroup.groupScheme ℚ 2) =
      identityComponentι (RootsOfUnityGroup.groupScheme ℚ 2) :=
  identityComponentIsoOfConnectedOpenSubgroup_hom_comp _

/-- Composing the inverse isomorphism `Spec ℚ ≅ (μ_{2, ℚ})⁰` with `identityComponentι` recovers
the zero homomorphism into `μ_{2, ℚ}`. -/
@[reassoc (attr := simp)]
theorem identityComponentRootsOfUnityTwoRatIso_inv_comp_ι :
    identityComponentRootsOfUnityTwoRatIso.inv ≫
        identityComponentι (RootsOfUnityGroup.groupScheme ℚ 2) =
      (0 : Grp.trivial (Over (Spec (.of ℚ))) ⟶ RootsOfUnityGroup.groupScheme ℚ 2) :=
  identityComponentIsoOfConnectedOpenSubgroup_inv_comp _

end RationalWitnesses

end TauCeti.GroupScheme
