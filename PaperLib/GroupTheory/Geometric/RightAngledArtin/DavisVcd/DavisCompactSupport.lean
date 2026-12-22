module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.CohomDimGluing
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotient
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Complement

import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Compactly Supported Cohomology Vanishing for the Davis Complex

Proves that compactly supported integral singular cohomology `H^i_c(|D_Γ|; ℤ)` of the Davis
complex of a finite simple graph `Γ` vanishes for `i > n + 1` whenever the clique complex
`Γ.cliqueComplex` and all face complements `|Γ.cliqueComplex| \ |σ|` have integral
singular cohomological dimension `≤ n`, by a Mayer–Vietoris induction along the Coxeter word
length filtration on `D_Γ`.

## Main declarations

- `SimpleGraph.isZero_compactSupportCohomology_davisComplex`:
  for a finite simple graph `Γ` on `V : Type`, if `|Γ.cliqueComplex|` and all face
  complements `|Γ.cliqueComplex| \ |σ|` satisfy `HasCohomDimLE _ n`, then
  `H^i_c(|D_Γ|; ℤ) = 0` for all `i > n + 1`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti TauCeti.SetLike
open scoped BigOperators

universe u

namespace SimpleGraph

section DavisCompactSupport

private abbrev ZModU : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

private lemma hasCohomDimLE_mayerVietoris_left {Z : TopCat.{u}} {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {n : ℕ}
    (hZ : Z.HasCohomDimLE n) (hVdim : (TopCat.of V).HasCohomDimLE 0)
    (hUVdim : (TopCat.of ↥(U ∩ V)).HasCohomDimLE n) :
    (TopCat.of U).HasCohomDimLE n := by
  rw [TopCat.hasCohomDimLE_iff_isZero]
  intro k hk
  have hZz : IsZero (Z.singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hZ k hk
  have hVz : IsZero ((TopCat.of V).singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hVdim k (lt_of_le_of_lt n.zero_le hk)
  have hUVz : IsZero ((TopCat.of ↥(U ∩ V)).singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hUVdim k hk
  have hex := TopCat.singularCohomologyMayerVietoris_exact₂
    ZModU.{u} ℤ ZModU.{u} hU hV hUV k
  have : Mono (TopCat.singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V k) :=
    hex.mono_g (hZz.eq_of_src _ _)
  have hg0 : TopCat.singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V k = 0 := hUVz.eq_of_tgt _ _
  have hid0 : 𝟙 ((TopCat.of U).singularCohomology ZModU.{u} ℤ ZModU.{u} k ⊞
      (TopCat.of V).singularCohomology ZModU.{u} ℤ ZModU.{u} k) = 0 :=
    (cancel_mono (TopCat.singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V k)).1 (by rw [Category.id_comp, zero_comp, hg0])
  have hmid : IsZero ((TopCat.of U).singularCohomology ZModU.{u} ℤ ZModU.{u} k ⊞
      (TopCat.of V).singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    (IsZero.iff_id_eq_zero _).2 hid0
  exact (IsZero.iff_id_eq_zero _).2 (by
    rw [← biprod.inl_fst, hmid.eq_of_src biprod.fst 0, comp_zero])

private lemma continuous_to_standardSimplex {ι X : Type*} [TopologicalSpace X] {σ : Finset ι}
    {f : X → AbstractSimplicialComplex.StandardSimplex σ}
    (hf : ∀ v : ι, Continuous fun x ↦ (f x).val v) :
    Continuous f :=
  continuous_induced_rng.mpr (continuous_pi hf)

private abbrev davisOrderComplex {V : Type u} (Γ : SimpleGraph V) :=
  AbstractSimplicialComplex.orderComplex
    { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes }

private def davisAvoidSubcomplex {V : Type u} (Γ : SimpleGraph V)
    (W : Set Γ.RightAngledCoxeterGroup) :
    PreAbstractSimplicialComplex { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes } where
  faces := { C | C ∈ Γ.davisOrderComplex ∧ ∀ σ ∈ C, ¬ ((σ.val : Set _) ⊆ W) }
  isRelLowerSet_faces := fun _ ⟨hC, hW⟩ ↦
    ⟨(Γ.davisOrderComplex.isRelLowerSet_faces hC).1, fun _ hsub hne ↦
      ⟨(Γ.davisOrderComplex.isRelLowerSet_faces hC).2 hsub hne, fun σ hσ ↦ hW σ (hsub hσ)⟩⟩

private lemma davisAvoidSubcomplex_le {V : Type u} (Γ : SimpleGraph V)
    (W : Set Γ.RightAngledCoxeterGroup) :
    Γ.davisAvoidSubcomplex W ≤ (Γ.davisOrderComplex).toPreAbstractSimplicialComplex :=
  fun _ hC ↦ hC.1

private lemma davisAvoidSubcomplex_empty {V : Type u} (Γ : SimpleGraph V) :
    Γ.davisAvoidSubcomplex ∅ = (Γ.davisOrderComplex).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun C ↦ ?_
  simp only [davisAvoidSubcomplex, subset_empty_iff, Finset.coe_eq_empty]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun σ _ h0 ↦
    (Γ.nonempty_of_mem_davisCubes σ.property).ne_empty h0⟩⟩

private def davisVertexCone {V : Type u} (Γ : SimpleGraph V)
    (w : Γ.RightAngledCoxeterGroup) :
    PreAbstractSimplicialComplex { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes } where
  faces := { C | C ∈ Γ.davisOrderComplex ∧ ∀ σ ∈ C, w ∈ σ.val }
  isRelLowerSet_faces := fun _ ⟨hC, hw⟩ ↦
    ⟨(Γ.davisOrderComplex.isRelLowerSet_faces hC).1, fun _ hsub hne ↦
      ⟨(Γ.davisOrderComplex.isRelLowerSet_faces hC).2 hsub hne, fun σ hσ ↦ hw σ (hsub hσ)⟩⟩

private lemma davisVertexCone_le {V : Type u} (Γ : SimpleGraph V)
    (w : Γ.RightAngledCoxeterGroup) :
    Γ.davisVertexCone w ≤ (Γ.davisOrderComplex).toPreAbstractSimplicialComplex :=
  fun _ hC ↦ hC.1

private lemma davisAvoidSubcomplex_insert_sup_cone {V : Type u} (Γ : SimpleGraph V)
    {W : Set Γ.RightAngledCoxeterGroup} {w : Γ.RightAngledCoxeterGroup} (hw : w ∉ W) :
    Γ.davisAvoidSubcomplex (insert w W) ⊔ Γ.davisVertexCone w = Γ.davisAvoidSubcomplex W := by
  refine SetLike.ext fun C ↦ ?_
  change C ∈ Γ.davisAvoidSubcomplex (insert w W) ∨ C ∈ Γ.davisVertexCone w ↔
    C ∈ Γ.davisAvoidSubcomplex W
  constructor
  · rintro (⟨hC, hsub⟩ | ⟨hC, hmem⟩)
    · exact ⟨hC, fun σ hσ hσW ↦ hsub σ hσ (hσW.trans (Set.subset_insert w W))⟩
    · exact ⟨hC, fun σ hσ hσW ↦ hw (hσW (hmem σ hσ))⟩
  · rintro ⟨hC, hW⟩
    by_cases hA : ∀ σ ∈ C, ¬ ((σ.val : Set _) ⊆ insert w W)
    · exact Or.inl ⟨hC, hA⟩
    · push Not at hA
      obtain ⟨σ₁, hσ₁, hσ₁sub⟩ := hA
      have hC' := AbstractSimplicialComplex.mem_orderComplex_iff.mp hC
      obtain ⟨σ₀, hσ₀, hmin⟩ := Finset.exists_min_image C (fun σ ↦ σ.val.card) hC'.1
      have hle : ∀ σ ∈ C, σ₀ ≤ σ := fun σ hσ ↦ by
        rcases hC'.2.total hσ₀ hσ with h | h
        · exact h
        · exact le_of_eq (Subtype.ext (Finset.eq_of_subset_of_card_le h (hmin σ hσ))).symm
      have hσ₀sub : (σ₀.val : Set _) ⊆ insert w W :=
        (Finset.coe_subset.mpr (hle σ₁ hσ₁)).trans hσ₁sub
      have hwσ₀ : w ∈ σ₀.val := by
        by_contra hnw
        apply hW σ₀ hσ₀
        intro x hx
        rcases hσ₀sub hx with rfl | hxW
        · exact (hnw hx).elim
        · exact hxW
      exact Or.inr ⟨hC, fun σ hσ ↦ hle σ hσ hwσ₀⟩

private lemma contractibleSpace_davisVertexCone {V : Type u} (Γ : SimpleGraph V)
    (w : Γ.RightAngledCoxeterGroup) :
    ContractibleSpace (Γ.davisVertexCone w).Realization := by
  classical
  let K := Γ.davisOrderComplex
  let B := Γ.davisVertexCone w
  let hBK : B ≤ K.toPreAbstractSimplicialComplex := Γ.davisVertexCone_le w
  let v₀ : { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes } :=
    ⟨{w}, Γ.singleton_mem_davisCubes w⟩
  let P := { x : K.Realization // x.val.support ∈ B }
  have hv₀_mem : ∀ C ∈ B, insert v₀ C ∈ B := fun C ⟨hC, hw⟩ ↦ by
    have hC' := AbstractSimplicialComplex.mem_orderComplex_iff.mp hC
    refine ⟨AbstractSimplicialComplex.mem_orderComplex_iff.mpr
      ⟨Finset.insert_nonempty v₀ C, fun a ha b hb hab ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · rcases Finset.mem_coe.mp ha |> Finset.mem_insert.mp with rfl | haC <;>
        rcases Finset.mem_coe.mp hb |> Finset.mem_insert.mp with rfl | hbC
      · exact Or.inl le_rfl
      · exact Or.inl (Finset.singleton_subset_iff.mpr (hw b hbC))
      · exact Or.inr (Finset.singleton_subset_iff.mpr (hw a haC))
      · exact hC'.2 haC hbC hab
    · rcases Finset.mem_insert.mp hσ with rfl | hσC
      · exact Finset.mem_singleton_self w
      · exact hw σ hσC
  let x₀ : P := ⟨AbstractSimplicialComplex.vertex K v₀, by
    rw [AbstractSimplicialComplex.support_vertex]
    exact ⟨K.singleton_mem v₀, fun σ hσ ↦ by
      rw [Finset.mem_singleton.mp hσ]; exact Finset.mem_singleton_self w⟩⟩
  let Hfun : unitInterval × P → P := fun p ↦ by
    let F := (1 - (p.1 : ℝ)) • p.2.val.val + (p.1 : ℝ) • Finsupp.single v₀ 1
    have hC : p.2.val.val.support ∈ B := p.2.property
    have hF_mem : F ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space := by
      rw [AbstractSimplicialComplex.mem_realization_iff]
      refine ⟨insert v₀ p.2.val.val.support, (hv₀_mem _ hC).1, ?_⟩
      have hconv := AbstractSimplicialComplex.StandardSimplex.smul_add_single_mem
        ⟨p.2.val.val, AbstractSimplicialComplex.mem_convexHull_carrier K p.2.val⟩ v₀ p.1
      simpa only [Finset.coe_image, AbstractSimplicialComplex.carrier_val] using hconv
    have hF_B : (⟨F, hF_mem⟩ : K.Realization).val.support ∈ B :=
      (B.isRelLowerSet_faces (hv₀_mem _ hC)).2 (fun v hv ↦ by
        rw [Finsupp.mem_support_iff] at hv
        simp only [F, add_apply, smul_apply, smul_eq_mul,
          Finsupp.single_apply] at hv
        by_contra hnv
        have hv0 : v ≠ v₀ := fun h ↦ hnv (h ▸ Finset.mem_insert_self _ _)
        have hp0 : p.2.val.val v = 0 := Finsupp.notMem_support_iff.mp fun h ↦
          hnv (Finset.mem_insert_of_mem h)
        simp [hv0, hp0] at hv)
        (K.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem K ⟨F, hF_mem⟩))
    exact ⟨⟨F, hF_mem⟩, hF_B⟩
  have hH_cont : Continuous Hfun := by
    apply (AbstractSimplicialComplex.continuous_prod_subtype_iff_faceInclusion hBK).mpr
    intro C hC
    let G : unitInterval × AbstractSimplicialComplex.StandardSimplex C →
        AbstractSimplicialComplex.StandardSimplex (insert v₀ C) := fun p ↦
      ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • Finsupp.single v₀ 1, by
        simpa only [Finset.coe_image] using p.2.smul_add_single_mem v₀ p.1⟩
    have hG_cont : Continuous G := by
      refine continuous_to_standardSimplex fun v ↦ ?_
      have hx : Continuous fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex C ↦
          p.2.val v :=
        ((continuous_apply v).comp (continuous_induced_dom :
          Continuous fun x : AbstractSimplicialComplex.StandardSimplex C ↦
            (x.val : { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes } → ℝ))).comp
          continuous_snd
      have ht : Continuous fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex C ↦
          (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
      exact (((continuous_const (y := (1 : ℝ))).sub ht).mul hx).add
        (ht.mul (continuous_const (y := Finsupp.single v₀ (1 : ℝ) v))) |>.congr fun p ↦ by
        dsimp [G]
        simp only [add_apply, smul_apply, smul_eq_mul]
    refine Continuous.subtype_mk
      (((AbstractSimplicialComplex.continuous_faceInclusion K
        ⟨insert v₀ C, (hv₀_mem C hC).1⟩).comp hG_cont).congr fun p ↦ ?_) _
    apply Subtype.ext
    simp [G, AbstractSimplicialComplex.faceInclusion_val]
  have hcontP : ContractibleSpace P := (contractible_iff_id_nullhomotopic P).mpr ⟨x₀, ⟨{
    toContinuousMap := ⟨Hfun, hH_cont⟩
    map_zero_left := fun x ↦ Subtype.ext (Subtype.ext (by
      ext v
      dsimp [Hfun]
      simp))
    map_one_left := fun x ↦ Subtype.ext (Subtype.ext (by
      ext v
      dsimp [Hfun, x₀]
      simp [AbstractSimplicialComplex.vertex_val])) }⟩⟩
  exact (B.ambientHomeomorph (PreAbstractSimplicialComplex.le_top B) hBK).contractibleSpace

private lemma mem_davisCube_compl_insert_iff {V : Type u} [Fintype V] {Γ : SimpleGraph V}
    {W : Set Γ.RightAngledCoxeterGroup} {w : Γ.RightAngledCoxeterGroup}
    (hW_le : ∀ u ∈ W, Γ.rightAngledCoxeterSystem.length u ≤ Γ.rightAngledCoxeterSystem.length w)
    (hW_lt : ∀ u, Γ.rightAngledCoxeterSystem.length u < Γ.rightAngledCoxeterSystem.length w → u ∈ W)
    {S : Finset V} (hS : Γ.IsClique (S : Set V)) :
    ¬ ((Γ.davisCube w S hS : Set Γ.RightAngledCoxeterGroup) ⊆ insert w W) ↔
      ¬ (S ⊆ Γ.rightDescentFinset w) := by
  classical
  constructor
  · intro hnot hSD
    apply hnot
    intro x hx
    rw [Finset.mem_coe, Γ.mem_davisCube_iff] at hx
    obtain ⟨T, hTS, hT, hTeq⟩ := Γ.exists_finset_prod_of_mem_parabolic hS hx
    have hTeq' : x = w * Γ.racgProd T hT := by rw [← hTeq]; group
    rw [hTeq']
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · right
      apply hW_lt
      rw [Γ.length_mul_racgProd_of_subset_rightDescentFinset (hTS.trans hSD) hT]
      have hTcard : 0 < T.card := Finset.card_pos.mpr hTne
      have hlen_w : Γ.rightAngledCoxeterSystem.length w =
          Γ.rightAngledCoxeterSystem.length
            (Γ.rightAngledCoxeterSystem.minimalCosetRep (Γ.rightDescentFinset w : Set V) w) +
            (Γ.rightDescentFinset w).card :=
        (Γ.eq_minimalCosetRep_mul_racgProd w).2.2
      have hle_D : T.card ≤ (Γ.rightDescentFinset w).card :=
        Finset.card_le_card (hTS.trans hSD)
      omega
  · intro hSD hsub
    obtain ⟨s, hsS, hsD⟩ := Finset.not_subset.mp hSD
    have hnot_rd : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent w s := by
      simpa [Γ.mem_rightDescentFinset_iff] using hsD
    have hlen_succ : Γ.rightAngledCoxeterSystem.length (w * Γ.racgSimple s) =
        Γ.rightAngledCoxeterSystem.length w + 1 := by
      have h1 := (Γ.rightAngledCoxeterSystem.not_isRightDescent_iff).mp hnot_rd
      have h2 := Γ.rightAngledCoxeterSystem.length_mul_simple w s
      rw [← Γ.racgSimple_def] at h1 h2
      omega
    have hmem_cube : w * Γ.racgSimple s ∈ (Γ.davisCube w S hS : Set Γ.RightAngledCoxeterGroup) := by
      rw [Finset.mem_coe, Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
      exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic (Finset.mem_coe.mpr hsS)
    rcases hsub hmem_cube with heq | hW
    · have := congrArg Γ.rightAngledCoxeterSystem.length heq
      omega
    · have := hW_le _ hW
      omega

private lemma hasCohomDimLE_davisAvoid_inter_cone {V : Type u} [Finite V] (Γ : SimpleGraph V)
    {W : Set Γ.RightAngledCoxeterGroup} {w : Γ.RightAngledCoxeterGroup}
    (hW_le : ∀ u ∈ W, Γ.rightAngledCoxeterSystem.length u ≤ Γ.rightAngledCoxeterSystem.length w)
    (hW_lt : ∀ u, Γ.rightAngledCoxeterSystem.length u < Γ.rightAngledCoxeterSystem.length w → u ∈ W)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n) :
    (TopCat.of (Γ.davisAvoidSubcomplex (insert w W) ⊓
      Γ.davisVertexCone w).Realization).HasCohomDimLE n := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let sigC := Γ.cliqueComplex
  let D := Γ.rightDescentFinset w
  let sdK := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    sigC.toPreAbstractSimplicialComplex
  let R : PreAbstractSimplicialComplex (Face sigC) :=
    { faces := { T | T ∈ sdK ∧ ∀ S ∈ T, ¬ (S.val ⊆ D) }
      isRelLowerSet_faces := fun _ ⟨hT, hTD⟩ ↦
        ⟨(sdK.isRelLowerSet_faces hT).1, fun _ hsub hne ↦
          ⟨(sdK.isRelLowerSet_faces hT).2 hsub hne, fun S hS ↦ hTD S (hsub hS)⟩⟩ }
  let φ : Face sigC ↪
      { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes } :=
    { toFun := fun S ↦ ⟨Γ.davisCube w S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2,
        Γ.davisCube_mem_davisCubes w S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2⟩
      inj' := fun S₁ S₂ h ↦ Subtype.ext
        (Γ.davisCube_inj_clique (SimpleGraph.mem_cliqueComplex_iff.mp S₁.property).2
          (SimpleGraph.mem_cliqueComplex_iff.mp S₂.property).2 (congrArg Subtype.val h)) }
  have hφ_mono : ∀ {S₁ S₂ : Face sigC}, S₁ ≤ S₂ → φ S₁ ≤ φ S₂ := fun {S₁ S₂} h ↦
    (Γ.davisCube_subset_davisCube_iff (SimpleGraph.mem_cliqueComplex_iff.mp S₁.property).2
      (SimpleGraph.mem_cliqueComplex_iff.mp S₂.property).2).mpr h
  have hR_le : R ≤ sdK.toPreAbstractSimplicialComplex := fun _ hT ↦ hT.1
  have hmap_eq : R.map φ = Γ.davisAvoidSubcomplex (insert w W) ⊓ Γ.davisVertexCone w := by
    refine SetLike.ext fun C ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨T, ⟨hT_sd, hTD⟩, rfl⟩
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hT_sd
      refine ⟨⟨AbstractSimplicialComplex.mem_orderComplex_iff.mpr ⟨hT_sd.1.image φ,
        fun a ha b hb _ ↦ ?_⟩, ?_⟩,
        ⟨AbstractSimplicialComplex.mem_orderComplex_iff.mpr ⟨hT_sd.1.image φ,
        fun a ha b hb _ ↦ ?_⟩, ?_⟩⟩
      · obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        rcases hT_sd.2.total hS₁ hS₂ with h | h
        · exact Or.inl (hφ_mono h)
        · exact Or.inr (hφ_mono h)
      · intro σ hσ
        obtain ⟨S, hST, rfl⟩ := Finset.mem_image.mp hσ
        change ¬ ((Γ.davisCube w S.val
            (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2 : Set _) ⊆
          insert w W)
        rw [Γ.mem_davisCube_compl_insert_iff hW_le hW_lt
          (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2]
        exact hTD S hST
      · obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        rcases hT_sd.2.total hS₁ hS₂ with h | h
        · exact Or.inl (hφ_mono h)
        · exact Or.inr (hφ_mono h)
      · intro σ hσ
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hσ
        exact Γ.self_mem_davisCube w S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2
    · rintro ⟨⟨hC_ord, hC_avoid⟩, ⟨_, hC_cone⟩⟩
      have hC_prop : ∀ σ ∈ C, ∃ S : Face sigC,
          σ.val = Γ.davisCube w S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2 :=
              fun σ hσ ↦ by
        obtain ⟨S, hScl, hσeq⟩ := Γ.exists_davisCube_eq σ.property (hC_cone σ hσ)
        have hSne : S.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          subst hem
          apply hC_avoid σ hσ
          intro x hx
          rw [Finset.mem_coe, hσeq, Γ.mem_davisCube_iff, Finset.coe_empty,
            CoxeterSystem.parabolic_empty, Subgroup.mem_bot, inv_mul_eq_one] at hx
          rw [← hx]
          exact Set.mem_insert w W
        exact ⟨⟨S, SimpleGraph.mem_cliqueComplex_iff.mpr ⟨hSne, hScl⟩⟩, hσeq⟩
      choose g hg using hC_prop
      let T : Finset (Face sigC) := C.attach.image fun σ ↦ g σ.val σ.property
      refine ⟨T, ⟨?_, ?_⟩, ?_⟩
      · rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
        have hC' := AbstractSimplicialComplex.mem_orderComplex_iff.mp hC_ord
        refine ⟨(Finset.attach_nonempty_iff.mpr hC'.1).image _, fun a ha b hb _ ↦ ?_⟩
        obtain ⟨⟨σ₁, hσ₁⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨⟨σ₂, hσ₂⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hle_iff := Γ.davisCube_subset_davisCube_iff (w := w)
          (SimpleGraph.mem_cliqueComplex_iff.mp (g σ₁ hσ₁).property).2
          (SimpleGraph.mem_cliqueComplex_iff.mp (g σ₂ hσ₂).property).2
        have hle_iff' := Γ.davisCube_subset_davisCube_iff (w := w)
          (SimpleGraph.mem_cliqueComplex_iff.mp (g σ₂ hσ₂).property).2
          (SimpleGraph.mem_cliqueComplex_iff.mp (g σ₁ hσ₁).property).2
        rcases hC'.2.total hσ₁ hσ₂ with h | h
        · refine Or.inl (hle_iff.mp ?_)
          rw [← hg σ₁ hσ₁, ← hg σ₂ hσ₂]; exact h
        · refine Or.inr (hle_iff'.mp ?_)
          rw [← hg σ₁ hσ₁, ← hg σ₂ hσ₂]; exact h
      · intro S hS
        obtain ⟨⟨σ, hσ⟩, _, rfl⟩ := Finset.mem_image.mp hS
        have hnot := hC_avoid σ hσ
        rw [hg σ hσ, Γ.mem_davisCube_compl_insert_iff hW_le hW_lt
          (SimpleGraph.mem_cliqueComplex_iff.mp (g σ hσ).property).2] at hnot
        exact hnot
      · ext σ
        constructor
        · intro hσ
          obtain ⟨S, hST, rfl⟩ := Finset.mem_image.mp hσ
          obtain ⟨⟨σ', hσ'⟩, _, rfl⟩ := Finset.mem_image.mp hST
          have heq : φ (g σ' hσ') = σ' := Subtype.ext (hg σ' hσ').symm
          rwa [heq]
        · intro hσ
          exact Finset.mem_image.mpr ⟨g σ hσ,
            Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩,
            Subtype.ext (hg σ hσ).symm⟩
  have hrelab := R.relabelingHomeomorph φ (PreAbstractSimplicialComplex.le_top R)
    (PreAbstractSimplicialComplex.le_top _)
  have hset_map :
      { y : (⊤ : AbstractSimplicialComplex _).Realization | y.val.support ∈ R.map φ } =
      { y : (⊤ : AbstractSimplicialComplex _).Realization |
        y.val.support ∈ Γ.davisAvoidSubcomplex (insert w W) ⊓ Γ.davisVertexCone w } := by
    rw [hmap_eq]
  have heq_homeo : R.Realization ≃ₜ
      (Γ.davisAvoidSubcomplex (insert w W) ⊓ Γ.davisVertexCone w).Realization :=
    hrelab.trans (Homeomorph.setCongr hset_map)
  rw [TopCat.HasCohomDimLE.homeomorph_iff heq_homeo.symm]
  rcases D.eq_empty_or_nonempty with hD_emp | hD_ne
  · have hR_eq : R = sdK.toPreAbstractSimplicialComplex := by
      refine SetLike.ext fun T ↦ ?_
      change (T ∈ sdK ∧ ∀ S ∈ T, ¬ (S.val ⊆ D)) ↔ T ∈ sdK
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun S _ hS0 ↦
        S.property.1.ne_empty (Finset.subset_empty.mp (hD_emp ▸ hS0))⟩⟩
    have hR_univ : { x : sdK.Realization | x.val.support ∈ R } = Set.univ := by
      rw [hR_eq]
      exact Set.eq_univ_of_forall fun x ↦ AbstractSimplicialComplex.support_mem _ x
    have hR_homeo : R.Realization ≃ₜ sigC.Realization :=
      ((R.ambientHomeomorph (PreAbstractSimplicialComplex.le_top R) hR_le).trans
        (Homeomorph.setCongr hR_univ)).trans
        ((Homeomorph.Set.univ _).trans
          (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph sigC))
    exact hSig.of_homeomorph hR_homeo
  · have hD_mem : D ∈ sigC :=
      SimpleGraph.mem_cliqueComplex_iff.mpr ⟨hD_ne, Γ.isClique_rightDescentFinset w⟩
    let P := PreAbstractSimplicialComplex.simplex D
    have hsub_eq : { x : sdK.Realization | x.val.support ∈ R } =
        { x : sdK.Realization | (x.val.support : Set (Face sigC)) ⊆
          { S : Face sigC | S.val ∉ P } } := by
      ext x
      have hx := AbstractSimplicialComplex.support_mem sdK x
      change (x.val.support ∈ sdK ∧ ∀ S ∈ x.val.support, ¬ (S.val ⊆ D)) ↔
        ∀ S ∈ x.val.support, S.val ∉ P
      simp only [hx, true_and]
      refine forall₂_congr fun S _ ↦ ?_
      simp [P, PreAbstractSimplicialComplex.mem_simplex, S.property.1]
    have hR_homeo : R.Realization ≃ₜ
        (sdK.restrict { S : Face sigC | S.val ∉ P }).Realization :=
      ((R.ambientHomeomorph (PreAbstractSimplicialComplex.le_top R) hR_le).trans
        (Homeomorph.setCongr hsub_eq)).trans
        (sdK.restrictRealizationHomeomorph { S : Face sigC | S.val ∉ P }).symm
    have hcompl_eq : { y : sigC.Realization | y.val.support ∉ P } =
        { y : sigC.Realization | ¬ ((y.val.support : Set V) ⊆ D) } := by
      ext y
      simp only [Set.mem_ofPred_eq, P, PreAbstractSimplicialComplex.mem_simplex,
        (AbstractSimplicialComplex.support_mem sigC y).1, true_and, Finset.coe_subset]
    have heqv := (hR_homeo.toHomotopyEquiv.trans (sigC.complementHomotopyEquiv P).symm).trans
      (Homeomorph.setCongr hcompl_eq).toHomotopyEquiv
    exact (hcompl D hD_mem hD_ne).of_homotopyEquiv heqv

private lemma openSimplicialNeighborhood_sup {ι : Type*} (K : AbstractSimplicialComplex ι)
    (A B : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood (A ⊔ B) =
      K.openSimplicialNeighborhood A ∪ K.openSimplicialNeighborhood B := by
  ext y
  simp only [AbstractSimplicialComplex.mem_openSimplicialNeighborhood_iff, Set.mem_union]
  change (∃ σ, (σ ∈ A ∨ σ ∈ B) ∧ ∀ v, v ∈ σ ↔ ∀ w, y.val w ≤ y.val v) ↔ _
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ hσ.elim (fun hA ↦ Or.inl ⟨σ, hA, h⟩) (fun hB ↦ Or.inr ⟨σ, hB, h⟩),
    fun h ↦ h.elim (fun ⟨σ, hA, h⟩ ↦ ⟨σ, Or.inl hA, h⟩) (fun ⟨σ, hB, h⟩ ↦ ⟨σ, Or.inr hB, h⟩)⟩

private lemma openSimplicialNeighborhood_inter_eq {ι : Type*} (K : AbstractSimplicialComplex ι)
    (A B : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood A ∩ K.openSimplicialNeighborhood B =
      K.openSimplicialNeighborhood (A ⊓ B) := by
  ext y
  simp only [Set.mem_inter_iff, AbstractSimplicialComplex.mem_openSimplicialNeighborhood_iff]
  change _ ↔ ∃ σ, (σ ∈ A ∧ σ ∈ B) ∧ ∀ v, v ∈ σ ↔ ∀ w, y.val w ≤ y.val v
  exact ⟨fun ⟨⟨σ₁, hσ₁, h1⟩, ⟨σ₂, hσ₂, h2⟩⟩ ↦
    ⟨σ₁, ⟨hσ₁, (Finset.ext fun v ↦ (h1 v).trans (h2 v).symm) ▸ hσ₂⟩, h1⟩,
    fun ⟨σ, ⟨hA, hB⟩, h⟩ ↦ ⟨⟨σ, hA, h⟩, ⟨σ, hB, h⟩⟩⟩

private def openSimplicialNeighborhoodHomotopyEquiv' {ι : Type*}
    (K : AbstractSimplicialComplex ι) {P : PreAbstractSimplicialComplex ι}
    (hPK : P ≤ K.toPreAbstractSimplicialComplex) :
    ContinuousMap.HomotopyEquiv P.Realization (K.openSimplicialNeighborhood P) :=
  letI := Classical.decEq ι
  (P.ambientHomeomorph (PreAbstractSimplicialComplex.le_top P) hPK).toHomotopyEquiv.trans
    { toFun := ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood P)
      invFun := K.openSimplicialNeighborhoodRetraction P
      left_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun y ↦
        K.openSimplicialNeighborhoodRetraction_inclusion P y)⟩
      right_inv := ⟨(K.openSimplicialNeighborhoodDeformation P).toHomotopy.symm⟩ }

private lemma hasCohomDimLE_openCover_left {ι : Type u} (K : AbstractSimplicialComplex ι)
    {A B : PreAbstractSimplicialComplex ι}
    (hAK : A ≤ K.toPreAbstractSimplicialComplex)
    (hBK : B ≤ K.toPreAbstractSimplicialComplex)
    {n : ℕ} (hAB : (TopCat.of (A ⊔ B).Realization).HasCohomDimLE n)
    [ContractibleSpace B.Realization]
    (hInter : (TopCat.of (A ⊓ B).Realization).HasCohomDimLE n) :
    (TopCat.of A.Realization).HasCohomDimLE n := by
  let U := K.openSimplicialNeighborhood (A ⊔ B)
  let UA' : Set U := { x | x.val ∈ K.openSimplicialNeighborhood A }
  let UB' : Set U := { x | x.val ∈ K.openSimplicialNeighborhood B }
  have hUA'_open : IsOpen UA' :=
    (K.isOpen_openSimplicialNeighborhood A).preimage continuous_subtypeVal
  have hUB'_open : IsOpen UB' :=
    (K.isOpen_openSimplicialNeighborhood B).preimage continuous_subtypeVal
  have hcover : UA' ∪ UB' = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, UA', UB']
    have hx : x.val ∈ K.openSimplicialNeighborhood (A ⊔ B) := x.property
    rw [openSimplicialNeighborhood_sup] at hx
    exact hx
  let hA_sub : K.openSimplicialNeighborhood A ⊆ U := by
    rw [show U = K.openSimplicialNeighborhood (A ⊔ B) from rfl, openSimplicialNeighborhood_sup]
    exact Set.subset_union_left
  let hB_sub : K.openSimplicialNeighborhood B ⊆ U := by
    rw [show U = K.openSimplicialNeighborhood (A ⊔ B) from rfl, openSimplicialNeighborhood_sup]
    exact Set.subset_union_right
  let eUA' : UA' ≃ₜ K.openSimplicialNeighborhood A :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, hA_sub y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal.comp continuous_subtypeVal |>.subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let eUB' : UB' ≃ₜ K.openSimplicialNeighborhood B :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, hB_sub y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal.comp continuous_subtypeVal |>.subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have hI_mem_to : ∀ x : ↥(UA' ∩ UB'), x.val.val ∈ K.openSimplicialNeighborhood (A ⊓ B) :=
      fun x ↦ by
    rw [← openSimplicialNeighborhood_inter_eq]; exact x.property
  have hI_mem_inv₁ : ∀ y : K.openSimplicialNeighborhood (A ⊓ B), y.val ∈ U := fun y ↦
    hA_sub (by
      have hy : y.val ∈ K.openSimplicialNeighborhood A ∩ K.openSimplicialNeighborhood B := by
        rw [openSimplicialNeighborhood_inter_eq]; exact y.property
      exact hy.1)
  have hI_mem_inv₂ : ∀ y : K.openSimplicialNeighborhood (A ⊓ B),
      (⟨y.val, hI_mem_inv₁ y⟩ : U) ∈ UA' ∩ UB' := fun y ↦ by
    have hy : y.val ∈ K.openSimplicialNeighborhood A ∩ K.openSimplicialNeighborhood B := by
      rw [openSimplicialNeighborhood_inter_eq]; exact y.property
    exact hy
  let eI' : ↥(UA' ∩ UB') ≃ₜ K.openSimplicialNeighborhood (A ⊓ B) :=
    { toFun := fun x ↦ ⟨x.val.val, hI_mem_to x⟩
      invFun := fun y ↦ ⟨⟨y.val, hI_mem_inv₁ y⟩, hI_mem_inv₂ y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk hI_mem_to
      continuous_invFun :=
        ((continuous_subtypeVal.subtype_mk hI_mem_inv₁).subtype_mk hI_mem_inv₂) }
  have hU_dim : (TopCat.of U).HasCohomDimLE n :=
    hAB.of_homotopyEquiv (openSimplicialNeighborhoodHomotopyEquiv' K (sup_le hAK hBK)).symm
  have hB'_dim : (TopCat.of UB').HasCohomDimLE 0 := by
    have : ContractibleSpace (K.openSimplicialNeighborhood B) :=
      (openSimplicialNeighborhoodHomotopyEquiv' K hBK).symm.contractibleSpace
    have hUB'_contr : ContractibleSpace ↥UB' := eUB'.contractibleSpace
    exact @TopCat.hasCohomDimLE_of_contractibleSpace (TopCat.of UB') hUB'_contr
  have hI'_dim : (TopCat.of ↥(UA' ∩ UB')).HasCohomDimLE n :=
    hInter.of_homotopyEquiv
      ((openSimplicialNeighborhoodHomotopyEquiv' K (inf_le_left.trans hAK)).trans
        eI'.symm.toHomotopyEquiv).symm
  have hA'_dim : (TopCat.of UA').HasCohomDimLE n :=
    hasCohomDimLE_mayerVietoris_left (Z := TopCat.of U) (U := UA') (V := UB')
      hUA'_open hUB'_open hcover hU_dim hB'_dim hI'_dim
  exact hA'_dim.of_homotopyEquiv ((openSimplicialNeighborhoodHomotopyEquiv' K hAK).trans
    eUA'.symm.toHomotopyEquiv)

private lemma hasCohomDimLE_davisAvoid_ball {V : Type u} [Finite V] (Γ : SimpleGraph V) (R : ℕ)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n) :
    (TopCat.of (Γ.davisAvoidSubcomplex
      { w | Γ.rightAngledCoxeterSystem.length w ≤ R }).Realization).HasCohomDimLE n := by
  classical
  let L := ((Γ.finite_length_le R).toFinset.toList).insertionSort
    (fun a b ↦ Γ.rightAngledCoxeterSystem.length a ≤ Γ.rightAngledCoxeterSystem.length b)
  have hL_perm : L.Perm (Γ.finite_length_le R).toFinset.toList := List.perm_insertionSort _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Γ.finite_length_le R).toFinset.nodup_toList
  have hL_sorted : L.Pairwise
      (fun a b ↦ Γ.rightAngledCoxeterSystem.length a ≤ Γ.rightAngledCoxeterSystem.length b) :=
    List.pairwise_insertionSort _ _
  have hL_mem : ∀ w, w ∈ L ↔ Γ.rightAngledCoxeterSystem.length w ≤ R := fun w ↦ by
    rw [hL_perm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
    rfl
  have hstep : ∀ (l : List Γ.RightAngledCoxeterGroup) (W : Set Γ.RightAngledCoxeterGroup),
      l.Nodup →
      l.Pairwise (fun a b ↦ Γ.rightAngledCoxeterSystem.length a ≤
        Γ.rightAngledCoxeterSystem.length b) →
      (∀ u ∈ W, ∀ v ∈ l, Γ.rightAngledCoxeterSystem.length u ≤
        Γ.rightAngledCoxeterSystem.length v) →
      (∀ x, x ∈ W ∨ x ∈ l ↔ Γ.rightAngledCoxeterSystem.length x ≤ R) →
      (∀ x ∈ W, x ∉ l) →
      (TopCat.of (Γ.davisAvoidSubcomplex W).Realization).HasCohomDimLE n →
      (TopCat.of (Γ.davisAvoidSubcomplex
        { w | Γ.rightAngledCoxeterSystem.length w ≤ R }).Realization).HasCohomDimLE n := by
    intro l
    induction l with
    | nil =>
      intro W _ _ _ hW _ hdim
      have hWeq : W = { w | Γ.rightAngledCoxeterSystem.length w ≤ R } := by
        ext x; simpa using hW x
      subst hWeq
      exact hdim
    | cons w t ih =>
      intro W hnd hpw hle hW hdisj hdim
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have hwt : w ∉ t := (List.nodup_cons.mp hnd).1
      have hpw_t : t.Pairwise (fun a b ↦ Γ.rightAngledCoxeterSystem.length a ≤
          Γ.rightAngledCoxeterSystem.length b) := (List.pairwise_cons.mp hpw).2
      have hw_tail : ∀ v ∈ t, Γ.rightAngledCoxeterSystem.length w ≤
          Γ.rightAngledCoxeterSystem.length v := (List.pairwise_cons.mp hpw).1
      have hw_notW : w ∉ W := fun hwW ↦ hdisj w hwW List.mem_cons_self
      have hw_leR : Γ.rightAngledCoxeterSystem.length w ≤ R :=
        (hW w).mp (Or.inr List.mem_cons_self)
      have hW_le_w : ∀ u ∈ W, Γ.rightAngledCoxeterSystem.length u ≤
          Γ.rightAngledCoxeterSystem.length w := fun u hu ↦ hle u hu w List.mem_cons_self
      have hW_lt_w : ∀ u, Γ.rightAngledCoxeterSystem.length u <
          Γ.rightAngledCoxeterSystem.length w → u ∈ W := by
        intro u hu
        rcases (hW u).mpr (by omega) with huW | hut
        · exact huW
        · exfalso
          rcases List.mem_cons.mp hut with rfl | hut'
          · exact lt_irrefl _ hu
          · have := hw_tail u hut'; omega
      have : ContractibleSpace (Γ.davisVertexCone w).Realization :=
        Γ.contractibleSpace_davisVertexCone w
      have hInter : (TopCat.of (Γ.davisAvoidSubcomplex (insert w W) ⊓
          Γ.davisVertexCone w).Realization).HasCohomDimLE n :=
        Γ.hasCohomDimLE_davisAvoid_inter_cone hW_le_w hW_lt_w hSig hcompl
      have hdim_sup : (TopCat.of (Γ.davisAvoidSubcomplex (insert w W) ⊔
          Γ.davisVertexCone w).Realization).HasCohomDimLE n := by
        rwa [Γ.davisAvoidSubcomplex_insert_sup_cone hw_notW]
      have hdim' : (TopCat.of (Γ.davisAvoidSubcomplex (insert w W)).Realization).HasCohomDimLE n :=
        hasCohomDimLE_openCover_left Γ.davisOrderComplex
          (Γ.davisAvoidSubcomplex_le _) (Γ.davisVertexCone_le _) hdim_sup hInter
      refine ih (insert w W) hnd_t hpw_t ?_ ?_ ?_ hdim'
      · intro u hu v hv
        rcases Set.mem_insert_iff.mp hu with rfl | huW
        · exact hw_tail v hv
        · exact hle u huW v (List.mem_cons_of_mem w hv)
      · intro x
        simp only [Set.mem_insert_iff]
        constructor
        · rintro ((rfl | hxW) | hxt)
          · exact hw_leR
          · exact (hW x).mp (Or.inl hxW)
          · exact (hW x).mp (Or.inr (List.mem_cons_of_mem w hxt))
        · intro hxR
          rcases (hW x).mpr hxR with hxW | hxc
          · exact Or.inl (Or.inr hxW)
          · rcases List.mem_cons.mp hxc with rfl | hxt
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hxt
      · intro x hx hxt
        rcases Set.mem_insert_iff.mp hx with rfl | hxW
        · exact hwt hxt
        · exact hdisj x hxW (List.mem_cons_of_mem w hxt)
  have hbase : (TopCat.of (Γ.davisAvoidSubcomplex ∅).Realization).HasCohomDimLE n := by
    have hset_univ : { x : Γ.davisOrderComplex.Realization |
        x.val.support ∈ Γ.davisAvoidSubcomplex ∅ } = Set.univ := by
      ext x
      change x.val.support ∈ Γ.davisAvoidSubcomplex ∅ ↔ True
      rw [Γ.davisAvoidSubcomplex_empty]
      exact iff_true_intro (AbstractSimplicialComplex.support_mem _ x)
    have heq : (Γ.davisAvoidSubcomplex ∅).Realization ≃ₜ Γ.davisOrderComplex.Realization :=
      ((Γ.davisAvoidSubcomplex ∅).ambientHomeomorph
        (PreAbstractSimplicialComplex.le_top _) (Γ.davisAvoidSubcomplex_le ∅)).trans
        ((Homeomorph.setCongr hset_univ).trans (Homeomorph.Set.univ _))
    have : ContractibleSpace (Γ.davisAvoidSubcomplex ∅).Realization :=
      have := Γ.contractibleSpace_realization_davisCubes
      heq.contractibleSpace
    exact (TopCat.hasCohomDimLE_of_contractibleSpace
      (TopCat.of (Γ.davisAvoidSubcomplex ∅).Realization)).mono (Nat.zero_le n)
  exact hstep L ∅ hL_nodup hL_sorted (fun _ h ↦ h.elim)
    (fun x ↦ by simp [hL_mem x]) (fun _ h ↦ h.elim) hbase

private lemma isZero_singularCohomology_pair_int_of_ulift {P : TopPair.{0}} {n : ℕ}
    (h : IsZero (P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)) :
    IsZero (P.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) := by
  let e : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
    ULift.moduleEquiv.toModuleIso
  let cIso : P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅
      P.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) :=
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ _).mapIso
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso e.symm).app
          (TopPair.toSSetPair.obj P)).op) ≪≫
      (((TopPair.toSSetPair.obj P).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjFunctor ℤ).mapIso
        e
  exact h.of_iso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ n).mapIso cIso).symm

/-- **Vanishing of compactly supported cohomology of the Davis complex above `n + 1`**:
for a finite simple graph `Γ` on `V : Type`, if the clique complex `Σ = Γ.cliqueComplex` and
all face complements `|Σ| \ |σ|` have integral singular cohomological dimension `≤ n`, then
`H^i_c(|D_Γ|; ℤ) = 0` for all `i > n + 1`. -/
theorem isZero_compactSupportCohomology_davisComplex {V : Type} [Finite V] (Γ : SimpleGraph V)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n)
    {i : ℕ} (hi : n + 1 < i) :
    IsZero ((TopCat.of (AbstractSimplicialComplex.orderComplex
        { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes }).Realization)
      |>.compactSupportCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let K_D := Γ.davisOrderComplex
  let X := TopCat.of K_D.Realization
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply TopCat.compactSupportCohomology_hom_ext
  intro K
  rw [comp_zero, Category.comp_id]
  ext y
  change TopCat.compactSupportCohomologyι (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) i K y = 0
  rw [TopCat.compactSupportCohomologyι_eq_zero_iff]
  obtain ⟨S, hSK⟩ := AbstractSimplicialComplex.exists_finset_support_subset_of_isCompact K.isCompact
  let R : ℕ := S.sup fun σ ↦ σ.val.sup fun w ↦ Γ.rightAngledCoxeterSystem.length w
  let R' : ℕ := R + Nat.card V
  let F_fin : Finset { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes } :=
    ((Γ.finite_davisCubes_subset_finite (Γ.finite_length_le R')).toFinset).subtype
      (· ∈ Γ.davisCubes)
  let C_fin : Finset (Finset { σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes }) :=
    F_fin.powerset.filter fun C ↦ C ∈ K_D
  let L_set' : Set K_D.Realization :=
    ⋃ C : { C // C ∈ C_fin },
      (AbstractSimplicialComplex.faceInclusion K_D
        ⟨C.val, (Finset.mem_filter.mp C.property).2⟩) '' Set.univ
  have hL_compact : IsCompact L_set' := isCompact_iUnion fun C ↦
    (CompactSpace.isCompact_univ).image
      (AbstractSimplicialComplex.continuous_faceInclusion K_D ⟨C.val,
          (Finset.mem_filter.mp C.property).2⟩)
  let L : TopologicalSpace.Compacts X := ⟨L_set', hL_compact⟩
  have hKL : K ≤ L := by
    intro x hx
    have hxS := hSK x hx
    have hsup_mem : x.val.support ∈ C_fin := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun σ hσ ↦ ?_,
        AbstractSimplicialComplex.support_mem K_D x⟩
      refine Finset.mem_subtype.mpr ((Set.Finite.mem_toFinset _).mpr fun w hw ↦ ?_)
      change Γ.rightAngledCoxeterSystem.length w ≤ R'
      have hwR : Γ.rightAngledCoxeterSystem.length w ≤ R :=
        le_trans (Finset.le_sup (f := fun w ↦ Γ.rightAngledCoxeterSystem.length w) hw)
          (Finset.le_sup (f := fun σ : { σ // σ ∈ Γ.davisCubes } ↦
            σ.val.sup fun w ↦ Γ.rightAngledCoxeterSystem.length w) (hxS hσ))
      omega
    refine Set.mem_iUnion.mpr ⟨⟨x.val.support, hsup_mem⟩, ⟨⟨x.val, by
      simpa only [AbstractSimplicialComplex.carrier_val] using
        AbstractSimplicialComplex.mem_convexHull_carrier K_D x⟩, Set.mem_univ _, ?_⟩⟩
    exact Subtype.ext (AbstractSimplicialComplex.faceInclusion_val K_D _ _)
  let W_R : Set Γ.RightAngledCoxeterGroup := { w | Γ.rightAngledCoxeterSystem.length w ≤ R }
  let Y_R : Set K_D.Realization := { z | z.val.support ∈ Γ.davisAvoidSubcomplex W_R }
  have hLY : (L : Set X)ᶜ ⊆ Y_R := by
    intro z hzL
    refine ⟨AbstractSimplicialComplex.support_mem K_D z, fun σ' hσ' hσ'W ↦ ?_⟩
    have hnsup : z.val.support ∉ C_fin := by
      intro hmem
      apply hzL
      refine Set.mem_iUnion.mpr ⟨⟨z.val.support, hmem⟩, ⟨⟨z.val, by
        simpa only [AbstractSimplicialComplex.carrier_val] using
          AbstractSimplicialComplex.mem_convexHull_carrier K_D z⟩, Set.mem_univ _, ?_⟩⟩
      exact Subtype.ext (AbstractSimplicialComplex.faceInclusion_val K_D _ _)
    rw [Finset.mem_filter, Finset.mem_powerset] at hnsup
    have hnsub : ¬ z.val.support ⊆ F_fin := fun hsub ↦
      hnsup ⟨hsub, AbstractSimplicialComplex.support_mem K_D z⟩
    obtain ⟨σ, hσ, hσF⟩ := Finset.not_subset.mp hnsub
    have hσ_sub : ¬ (σ.val : Set Γ.RightAngledCoxeterGroup) ⊆
        { w | Γ.rightAngledCoxeterSystem.length w ≤ R' } := by
      intro hsub
      exact hσF (Finset.mem_subtype.mpr ((Set.Finite.mem_toFinset _).mpr hsub))
    obtain ⟨w₁, hw₁σ, hw₁_gt⟩ := Set.not_subset.mp hσ_sub
    have hw₁_gt' : R' < Γ.rightAngledCoxeterSystem.length w₁ := by
      simpa only [Set.mem_ofPred_eq, not_le] using hw₁_gt
    have hchain := (AbstractSimplicialComplex.mem_orderComplex_iff.mp
      (AbstractSimplicialComplex.support_mem K_D z)).2
    rcases hchain.total hσ' hσ with hle | hle
    · obtain ⟨w₀, hw₀σ'⟩ := Γ.nonempty_of_mem_davisCubes σ'.property
      have hw₀W : Γ.rightAngledCoxeterSystem.length w₀ ≤ R := hσ'W hw₀σ'
      have hw₀σ : w₀ ∈ σ.val := hle hw₀σ'
      obtain ⟨T, hT, hσeq⟩ := Γ.exists_davisCube_eq σ.property hw₀σ
      have hw₁_par : w₀⁻¹ * w₁ ∈ Γ.rightAngledCoxeterSystem.parabolic (T : Set V) := by
        rw [Finset.mem_coe, hσeq, Γ.mem_davisCube_iff] at hw₁σ
        exact hw₁σ
      obtain ⟨T', hT'T, hT'cl, hT'eq⟩ := Γ.exists_finset_prod_of_mem_parabolic hT hw₁_par
      have hw₁eq : w₁ = w₀ * Γ.racgProd T' hT'cl := by rw [← hT'eq]; group
      have hlen_w₁ : Γ.rightAngledCoxeterSystem.length w₁ ≤ R' := by
        rw [hw₁eq]
        calc Γ.rightAngledCoxeterSystem.length (w₀ * Γ.racgProd T' hT'cl)
            ≤ Γ.rightAngledCoxeterSystem.length w₀ +
                Γ.rightAngledCoxeterSystem.length (Γ.racgProd T' hT'cl) :=
              Γ.rightAngledCoxeterSystem.length_mul_le w₀ _
          _ = Γ.rightAngledCoxeterSystem.length w₀ + T'.card := by rw [Γ.length_racgProd]
          _ ≤ R + Nat.card V := Nat.add_le_add hw₀W (Finset.card_le_univ T' |>.trans
              (by rw [← Nat.card_eq_fintype_card]))
      omega
    · have hw₁_W : Γ.rightAngledCoxeterSystem.length w₁ ≤ R := hσ'W (hle hw₁σ)
      omega
  have hYK : Y_R ⊆ (K : Set X)ᶜ := by
    intro z hzY hzK
    obtain ⟨σ, hσ⟩ := (AbstractSimplicialComplex.mem_orderComplex_iff.mp
      (AbstractSimplicialComplex.support_mem K_D z)).1
    apply hzY.2 σ hσ
    intro w hw
    change Γ.rightAngledCoxeterSystem.length w ≤ R
    exact le_trans (Finset.le_sup (f := fun w ↦ Γ.rightAngledCoxeterSystem.length w) hw)
      (Finset.le_sup (f := fun σ : { σ // σ ∈ Γ.davisCubes } ↦
        σ.val.sup fun w ↦ Γ.rightAngledCoxeterSystem.length w) (hSK z hzK hσ))
  have hY_dim : (TopCat.of Y_R).HasCohomDimLE n := by
    let eY := (Γ.davisAvoidSubcomplex W_R).ambientHomeomorph
      (PreAbstractSimplicialComplex.le_top _) (Γ.davisAvoidSubcomplex_le W_R)
    exact (Γ.hasCohomDimLE_davisAvoid_ball R hSig hcompl).of_homeomorph eY.symm
  have hY_zero : IsZero ((TopCat.of Y_R).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (i - 1)) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hY_dim (i - 1) (by omega)
  have : ContractibleSpace K_D.Realization := Γ.contractibleSpace_realization_davisCubes
  have hX_zero : IsZero (X.singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) i) :=
    TauCeti.isZero_singularCohomology_of_contractibleSpace _ ℤ _ X (by omega)
  let P_Y : TopPair.{0} := TopPair.ofSubset (X := X) Y_R
  have hex := P_Y.singularCohomology_exact_relative
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (i - 1) i (by omega)
  have hPY_zero_ulift : IsZero (P_Y.singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) i) :=
    hex.isZero_of_both_isZero hY_zero hX_zero
  have hPY_zero : IsZero (P_Y.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i) :=
    isZero_singularCohomology_pair_int_of_ulift hPY_zero_ulift
  refine ⟨L, hKL, ?_⟩
  let f₁ : TopPair.ofSubset (L : Set X)ᶜ ⟶ P_Y :=
    TopPair.ofSubsetMap (𝟙 X) fun x hx ↦ hLY hx
  let f₂ : P_Y ⟶ TopPair.ofSubset (K : Set X)ᶜ :=
    TopPair.ofSubsetMap (𝟙 X) fun x hx ↦ hYK hx
  have hcomp : TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hKL) = f₁ ≫ f₂ :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)).symm
  rw [hcomp, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  have hzero : TopPair.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) f₁ i = 0 := hPY_zero.eq_of_src _ _
  simp [hzero]

end DavisCompactSupport

end SimpleGraph
