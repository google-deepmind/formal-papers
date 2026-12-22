module

public import PaperLib.Topology.SurfaceMappingClass.PantsTileStar
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-!
# Global Homeomorphisms from Equivariant Tile Realizations of a Pants Decomposition

This module proves that any equivariant `TileRealization P φ` of a hyperbolic pants decomposition
`P : PantsDecomposition Γ ι` into a discrete subgroup `Γ' ≤ PSL(2, ℝ)` induces a `φ`-equivariant
global homeomorphism `P.GluedSpace ≃ₜ ℍ`:

* `TauCeti.UpperHalfPlane.isHomeomorph_of_isLocalHomeomorph_of_isCompact_preimage`: any local
  homeomorphism `f : X → ℍ` from a Hausdorff, path-connected space with compact preimages of
  compact sets is a global homeomorphism.
* `TauCeti.UpperHalfPlane.TileRealization`: an equivariant family of continuous tile maps
  `tileMap p b : (P.hex p).carrier → ℍ` respecting `P.TileStep` and locally embedding each star.
* `TauCeti.UpperHalfPlane.TileRealization.homeomorph`: the induced `φ`-equivariant global
  homeomorphism `P.GluedSpace ≃ₜ ℍ`.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

public section

/-! ### 1. General proper local homeomorphism criterion into `ℍ` -/

/-- Any local homeomorphism `f : X → ℍ` from a Hausdorff, path-connected space `X` whose preimages
of compact subsets of `ℍ` are compact is a global homeomorphism. -/
theorem isHomeomorph_of_isLocalHomeomorph_of_isCompact_preimage {X : Type*} [TopologicalSpace X]
    [T2Space X] [PathConnectedSpace X] {f : X → ℍ} (hloc : IsLocalHomeomorph f)
    (hcomp : ∀ K : Set ℍ, IsCompact K → IsCompact (f ⁻¹' K)) : IsHomeomorph f := by
  let _ : SimplyConnectedSpace ℍ := simplyConnectedSpace_upperHalfPlane
  let _ : LocallyPathConnectedSpace ℍ := locallyPathConnectedSpace_upperHalfPlane
  let _ : LocallyCompactSpace ℍ := locallyCompactSpace_upperHalfPlane
  have hcov : IsCoveringMap f :=
    isCoveringMap_iff_isCoveringMapOn_univ.2
      (IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
        hloc.isLocalHomeomorphOn fun K _ hK ↦ hcomp K hK)
  let x₀ : X := Classical.arbitrary X
  obtain ⟨s, ⟨hs0, hfs⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ℍ) (f x₀) x₀ rfl
  have hsf : (s : ℍ → X) ∘ f = id :=
    hcov.eq_of_comp_eq (s.continuous.comp hcov.continuous) continuous_id
      (by funext x; exact congrFun hfs (f x)) x₀ hs0
  let e : X ≃ₜ ℍ :=
    { toFun := f
      invFun := s
      left_inv := fun x ↦ congrFun hsf x
      right_inv := fun y ↦ congrFun hfs y
      continuous_toFun := hcov.continuous
      continuous_invFun := s.continuous }
  exact e.isHomeomorph

/-! ### 2. Equivariant tile realizations and global homeomorphisms -/

/-- An equivariant tile realization of a hyperbolic pants decomposition
`P : PantsDecomposition Γ ι` into a target subgroup `Γ' ≤ PSL(2, ℝ)` via an isomorphism
`φ : Γ ≃* Γ'`.

The maps `tileMap p b : (P.hex p).carrier → ℍ` extend `φ`-equivariantly across all tiles
`⟨γ, p, b, x⟩ ↦ (φ γ : PSL(2, ℝ)) • tileMap p b x`, descend to `P.GluedSpace → ℍ`, and locally
embed every star neighborhood onto a neighborhood in `ℍ`. -/
structure TileRealization {Γ Γ' : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ') where
  /-- Embedding of the reference tile `(1, p, b)` into `ℍ`. -/
  tileMap : (p : ι) → Bool → (P.hex p).carrier → ℍ
  /-- Continuity of each tile map. -/
  continuous_tileMap : ∀ p b, Continuous (tileMap p b)
  /-- Compatibility with all elementary gluing steps `P.TileStep`. -/
  respects_tileStep : ∀ {t₁ t₂ : P.Tile}, P.TileStep t₁ t₂ →
    (φ t₁.1 : PSL(2, ℝ)) • tileMap t₁.2.1 t₁.2.2.1 t₁.2.2.2 =
    (φ t₂.1 : PSL(2, ℝ)) • tileMap t₂.2.1 t₂.2.2.1 t₂.2.2.2
  /-- Local star injectivity and neighborhood surjectivity at every tile point `t`. -/
  local_star_embed : ∀ (t : P.Tile),
    ∃ r_inj : ℝ, 0 < r_inj ∧
      (∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ P.starTiles t → P.tileIdx u₂ ∈ P.starTiles t →
        dist (P.sourceMap u₁) (P.sourceMap t) ≤ r_inj →
        dist (P.sourceMap u₂) (P.sourceMap t) ≤ r_inj →
        (φ u₁.1 : PSL(2, ℝ)) • tileMap u₁.2.1 u₁.2.2.1 u₁.2.2.2 =
          (φ u₂.1 : PSL(2, ℝ)) • tileMap u₂.2.1 u₂.2.2.1 u₂.2.2.2 →
        P.mkGlued u₁ = P.mkGlued u₂) ∧
      (∀ r : ℝ, 0 < r → r ≤ r_inj →
        ((fun u : P.Tile ↦ (φ u.1 : PSL(2, ℝ)) • tileMap u.2.1 u.2.2.1 u.2.2.2) ''
          {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧
            dist (P.sourceMap u) (P.sourceMap t) < r}) ∈
          𝓝 ((φ t.1 : PSL(2, ℝ)) • tileMap t.2.1 t.2.2.1 t.2.2.2))

namespace TileRealization

noncomputable section

variable {Γ Γ' : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
variable {P : PantsDecomposition Γ ι} {φ : Γ ≃* Γ'} (R : TileRealization P φ)

/-- The raw tile-level realization map `P.Tile → ℍ`. -/
def rawMap (t : P.Tile) : ℍ :=
  (φ t.1 : PSL(2, ℝ)) • R.tileMap t.2.1 t.2.2.1 t.2.2.2

/-- Unfolding lemma for `TileRealization.rawMap`. -/
@[simp]
theorem rawMap_mk (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier) :
    R.rawMap ⟨γ, p, b, x⟩ = (φ γ : PSL(2, ℝ)) • R.tileMap p b x := by rfl

/-- The induced quotient map `R.proj : P.GluedSpace → ℍ`. -/
def proj : P.GluedSpace → ℍ :=
  P.gluedLift R.rawMap (fun _ _ h ↦ R.respects_tileStep h)

/-- Evaluation of `R.proj` on `P.mkGlued t`. -/
@[simp]
theorem proj_mk (t : P.Tile) : R.proj (P.mkGlued t) = R.rawMap t :=
  P.gluedLift_mk R.rawMap _ t

/-- `R.proj` is `φ`-equivariant. -/
@[simp]
theorem proj_gluedSmul (g : Γ) (q : P.GluedSpace) :
    R.proj (P.gluedSmul g q) = (φ g : PSL(2, ℝ)) • R.proj q := by
  refine P.gluedSpace_ind
    (motive := fun q ↦ R.proj (P.gluedSmul g q) = (φ g : PSL(2, ℝ)) • R.proj q)
    (fun t ↦ ?_) q
  rcases t with ⟨γ, p, b, x⟩
  rw [P.gluedSmul_mk, P.tileSmul_def, R.proj_mk, R.proj_mk, R.rawMap_mk, R.rawMap_mk,
    map_mul, Subgroup.coe_mul, mul_smul]

/-- `R.proj` is continuous. -/
theorem continuous_proj : Continuous R.proj := by
  refine P.continuous_gluedLift (fun _ _ h ↦ R.respects_tileStep h) ?_
  refine continuous_sigma fun γ ↦ continuous_sigma fun p ↦ continuous_sigma fun b ↦ ?_
  exact (continuous_const_smul (φ γ : PSL(2, ℝ))).comp (R.continuous_tileMap p b)

/-- `R.proj` is a local homeomorphism at every point of `P.GluedSpace`. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph R.proj := by
  intro q
  refine P.gluedSpace_ind
    (motive := fun q ↦ ∃ e : OpenPartialHomeomorph P.GluedSpace ℍ, q ∈ e.source ∧ R.proj = e)
    (fun t ↦ ?_) q
  obtain ⟨r_star, hr_star, hopen_star⟩ := P.exists_isOpen_starBall t
  obtain ⟨r_inj, hr_inj, hinj, hnhds⟩ := R.local_star_embed t
  set r := min r_star r_inj
  have hr : 0 < r := lt_min hr_star hr_inj
  have hrr_star : r ≤ r_star := min_le_left _ _
  have hrr_inj : r ≤ r_inj := min_le_right _ _
  obtain ⟨hU_open, hqU, _⟩ := hopen_star r hr hrr_star
  set U : Set P.GluedSpace := P.starBall t r
  set C : Set P.GluedSpace := P.closedStarBall t r
  have hUC : U ⊆ C := by
    rintro q' hq'
    obtain ⟨u, huS, hud, rfl⟩ := (P.mem_starBall_iff t r q').1 hq'
    exact (P.mem_closedStarBall_iff t r _).2 ⟨u, huS, hud.le, rfl⟩
  have hC_comp : IsCompact C := P.isCompact_closedStarBall t r
  have hInj_C : Set.InjOn R.proj C := by
    intro q₁ h1 q₂ h2 heq
    obtain ⟨u₁, h1S, h1d, rfl⟩ := (P.mem_closedStarBall_iff t r q₁).1 h1
    obtain ⟨u₂, h2S, h2d, rfl⟩ := (P.mem_closedStarBall_iff t r q₂).1 h2
    exact hinj u₁ u₂ h1S h2S (h1d.trans hrr_inj) (h2d.trans hrr_inj)
      (by simpa [R.proj_mk, rawMap] using heq)
  have hFU_nhds : R.proj '' U ∈ 𝓝 (R.proj (P.mkGlued t)) := by
    have heq : R.proj '' U = R.rawMap '' {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧
        dist (P.sourceMap u) (P.sourceMap t) < r} := by
      ext w; constructor
      · rintro ⟨q', hq', rfl⟩
        obtain ⟨u, huS, hud, rfl⟩ := (P.mem_starBall_iff t r q').1 hq'
        exact ⟨u, ⟨huS, hud⟩, (R.proj_mk u).symm⟩
      · rintro ⟨u, ⟨huS, hud⟩, rfl⟩
        exact ⟨P.mkGlued u, (P.mem_starBall_iff t r _).2 ⟨u, huS, hud, rfl⟩, R.proj_mk u⟩
    rw [heq, R.proj_mk]
    exact hnhds r hr hrr_inj
  set V : Set ℍ := interior (R.proj '' U)
  have hV_open : IsOpen V := isOpen_interior
  have hV_mem : R.proj (P.mkGlued t) ∈ V := mem_interior_iff_mem_nhds.2 hFU_nhds
  have hV_sub : V ⊆ R.proj '' U := interior_subset
  set U' : Set P.GluedSpace := U ∩ R.proj ⁻¹' V
  have hU'_open : IsOpen U' := hU_open.inter (hV_open.preimage R.continuous_proj)
  have hqU' : P.mkGlued t ∈ U' := ⟨hqU, hV_mem⟩
  have hU'_img : R.proj '' U' = V := by
    ext w; constructor
    · rintro ⟨x, ⟨_, hxw⟩, rfl⟩; exact hxw
    · intro hw
      obtain ⟨x, hxU, rfl⟩ := hV_sub hw
      exact ⟨x, ⟨hxU, hw⟩, rfl⟩
  let gC : C → R.proj '' C := fun x ↦ ⟨R.proj x.val, ⟨x.val, x.property, rfl⟩⟩
  have hgC_cont : Continuous gC :=
    (R.continuous_proj.comp continuous_subtypeVal).subtype_mk _
  have hgC_bij : Function.Bijective gC :=
    ⟨fun x y h ↦ Subtype.ext (hInj_C x.property y.property (congrArg Subtype.val h)),
     fun ⟨w, x, hx, hwx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hwx⟩⟩
  let _ : CompactSpace C := isCompact_iff_compactSpace.1 hC_comp
  let eC : C ≃ₜ R.proj '' C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective gC hgC_bij) hgC_cont
  have hmaps : MapsTo R.proj U' V := fun _ hx ↦ hx.2
  have hbij : BijOn R.proj U' V := by
    refine ⟨hmaps, hInj_C.mono (Set.inter_subset_left.trans hUC), ?_⟩
    intro w hw; rw [← hU'_img] at hw; exact hw
  have hinv_cont : ContinuousOn (Function.invFunOn R.proj U') V := by
    classical
    have hinv_eq : ∀ w (hw : w ∈ V), Function.invFunOn R.proj U' w =
        (eC.symm ⟨w, Set.image_mono hUC (hV_sub hw)⟩ : P.GluedSpace) := by
      intro w hw
      have hw' : w ∈ R.proj '' U' := by rwa [hU'_img]
      have hmem := Function.invFunOn_mem hw'
      have happly := Function.invFunOn_eq hw'
      have hC_eq : eC ⟨Function.invFunOn R.proj U' w, hUC hmem.1⟩ =
          ⟨w, Set.image_mono hUC (hV_sub hw)⟩ := Subtype.ext happly
      have hsymm : (⟨Function.invFunOn R.proj U' w, hUC hmem.1⟩ : C) =
          eC.symm ⟨w, Set.image_mono hUC (hV_sub hw)⟩ := by
        rw [← hC_eq, eC.symm_apply_apply]
      exact congrArg Subtype.val hsymm
    have hsub : V ⊆ R.proj '' C := hV_sub.trans (Set.image_mono hUC)
    have hcont_rhs : ContinuousOn
        (fun w : ℍ ↦ if h : w ∈ R.proj '' C then (eC.symm ⟨w, h⟩ : P.GluedSpace)
          else P.mkGlued t) V := by
      have hcont_sub : Continuous (fun w : V ↦ (eC.symm ⟨w.val, hsub w.property⟩ : P.GluedSpace)) :=
        continuous_subtypeVal.comp
          (eC.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont_sub.congr fun w ↦ ?_
      simp only [Set.domRestrict_apply]
      rw [dite_eq_left (hsub w.property)]
    refine hcont_rhs.congr fun w hw ↦ ?_
    dsimp only
    rw [hinv_eq w hw, dite_eq_left (hsub hw)]
  exact ⟨{
    toFun := R.proj
    invFun := Function.invFunOn R.proj U'
    source := U'
    target := V
    map_source' := hmaps
    map_target' := fun w hw ↦ Function.invFunOn_mem (show w ∈ R.proj '' U' by rwa [hU'_img])
    left_inv' := fun x hx ↦
      hbij.injOn (Function.invFunOn_mem (Set.mem_image_of_mem R.proj hx)) hx
        (Function.invFunOn_eq (Set.mem_image_of_mem R.proj hx))
    right_inv' := fun w hw ↦ Function.invFunOn_eq (show w ∈ R.proj '' U' by rwa [hU'_img])
    open_source := hU'_open
    open_target := hV_open
    continuousOn_toFun := R.continuous_proj.continuousOn
    continuousOn_invFun := hinv_cont }, hqU', rfl⟩

/-- When `Γ'` is discrete, preimages of compact subsets of `ℍ` under `R.proj` are compact. -/
theorem isCompact_preimage_proj [DiscreteTopology Γ'] {K : Set ℍ} (hK : IsCompact K) :
    IsCompact (R.proj ⁻¹' K) := by
  have hfin_tile : ∀ (p : ι) (b : Bool),
      {γ : Γ | ((φ γ : PSL(2, ℝ)) • Set.range (R.tileMap p b) ∩ K).Nonempty}.Finite := by
    intro p b
    have hcomp_range : IsCompact (Set.range (R.tileMap p b)) := by
      let _ : CompactSpace (P.hex p).carrier :=
        isCompact_iff_compactSpace.1 (P.hex p).isCompact_carrier
      exact isCompact_range (R.continuous_tileMap p b)
    have hfin' :
        {γ' : Γ' | ((γ' : PSL(2, ℝ)) • Set.range (R.tileMap p b) ∩ K).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image hcomp_range hK
    exact hfin'.preimage φ.injective.injOn
  have hsub : R.proj ⁻¹' K ⊆
      ⋃ p : ι, ⋃ b : Bool,
        ⋃ γ ∈ {γ : Γ | ((φ γ : PSL(2, ℝ)) • Set.range (R.tileMap p b) ∩ K).Nonempty},
          (fun x : (P.hex p).carrier ↦ P.mkGlued ⟨γ, p, b, x⟩) '' Set.univ := by
    intro q
    refine P.gluedSpace_ind (motive := fun q ↦ q ∈ R.proj ⁻¹' K →
      q ∈ ⋃ p : ι, ⋃ b : Bool,
        ⋃ γ ∈ {γ : Γ | ((φ γ : PSL(2, ℝ)) • Set.range (R.tileMap p b) ∩ K).Nonempty},
          (fun x : (P.hex p).carrier ↦ P.mkGlued ⟨γ, p, b, x⟩) '' Set.univ)
      (fun t hq ↦ ?_) q
    rcases t with ⟨γ, p, b, x⟩
    refine Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨b, ?_⟩⟩
    refine Set.mem_biUnion ?_ ⟨x, Set.mem_univ _, rfl⟩
    exact ⟨R.rawMap ⟨γ, p, b, x⟩,
      ⟨⟨R.tileMap p b x, mem_range_self x, rfl⟩, by simpa [R.proj_mk] using hq⟩⟩
  have hcomp_big : IsCompact
      (⋃ p : ι, ⋃ b : Bool,
        ⋃ γ ∈ {γ : Γ | ((φ γ : PSL(2, ℝ)) • Set.range (R.tileMap p b) ∩ K).Nonempty},
          (fun x : (P.hex p).carrier ↦ P.mkGlued ⟨γ, p, b, x⟩) '' Set.univ) := by
    refine isCompact_iUnion fun p ↦ isCompact_iUnion fun b ↦
      (hfin_tile p b).isCompact_biUnion fun γ _ ↦ ?_
    have hcomp_hex : IsCompact (Set.univ : Set (P.hex p).carrier) :=
      isCompact_iff_isCompact_univ.1 (P.hex p).isCompact_carrier
    have hcont : Continuous (fun x : (P.hex p).carrier ↦ P.mkGlued ⟨γ, p, b, x⟩) :=
      P.continuous_mkGlued.comp
        (continuous_sigmaMk.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp continuous_id)))
    exact hcomp_hex.image hcont
  exact hcomp_big.of_isClosed_subset (hK.isClosed.preimage R.continuous_proj) hsub

/-- **Global Homeomorphism Theorem**: every `TileRealization P φ` into a discrete subgroup
`Γ' ≤ PSL(2, ℝ)` induces a `φ`-equivariant global homeomorphism `P.GluedSpace ≃ₜ ℍ`. -/
def homeomorph [DiscreteTopology Γ'] : P.GluedSpace ≃ₜ ℍ :=
  let hf : IsHomeomorph R.proj :=
    isHomeomorph_of_isLocalHomeomorph_of_isCompact_preimage R.isLocalHomeomorph_proj
      (fun _ hK ↦ R.isCompact_preimage_proj hK)
  { toEquiv := Equiv.ofBijective R.proj hf.bijective
    continuous_toFun := hf.continuous
    continuous_invFun :=
      (Equiv.ofBijective R.proj hf.bijective).continuous_symm_iff.2 hf.isOpenMap }

/-- Evaluation of `R.homeomorph` agrees with `R.proj`. -/
@[simp]
theorem homeomorph_apply [DiscreteTopology Γ'] (q : P.GluedSpace) :
    R.homeomorph q = R.proj q := by rfl

/-- `R.homeomorph` is `φ`-equivariant. -/
theorem homeomorph_gluedSmul [DiscreteTopology Γ'] (g : Γ) (q : P.GluedSpace) :
    R.homeomorph (P.gluedSmul g q) = (φ g : PSL(2, ℝ)) • R.homeomorph q :=
  R.proj_gluedSmul g q

end

end TileRealization

end

end TauCeti.UpperHalfPlane
