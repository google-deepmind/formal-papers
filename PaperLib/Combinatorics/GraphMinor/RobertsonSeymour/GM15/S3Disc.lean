/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3DiscPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGlue
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.HandleModel
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.AddHandle
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.AddCrosscap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscRemove
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.Theorem65

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Disc`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3DiscPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Topology PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11 PaperLib.GraphMinor.GM14
universe w
variable {S : Type w} [TopologicalSpace S]

/-- Given a region `Λ` of `S` whose closure is a closed disc with boundary `subBd Λ`, a boundary
parametrization `g : Circle ≃ₜ subBd Λ`, and a nonempty closed subset `W_pts ⊆ Circle`, there exist
a continuous radial collar depth `δ : Circle → ℝ`, an open subdisc `D ⊆ Λ`, and a continuous map
`cMap : ℝ × Circle → S` parametrizing the pinched collar `closure Λ \ D`. -/
@[nolint unusedArguments] theorem exists_pinched_subdisc_of_region [ConnectedSpace S]
    (hS : IsClosedSurface S)
    {Λ : Set S} (hΛ_open : IsOpen Λ) (hCD : IsClosedDisc (closure Λ))
    (hdiscBd : discBd (closure Λ) = subBd Λ)
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ)
    (g : Circle ≃ₜ subBd Λ)
    {W_pts : Set Circle} (hW_cl : IsClosed W_pts) (hW_ne : W_pts.Nonempty) :
    ∃ (δ : Circle → ℝ) (D : Set S) (cMap : ℝ × Circle → S),
      Continuous δ ∧
      (∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) ∧
      (∀ z, δ z = 0 ↔ z ∈ W_pts) ∧
      IsOpen D ∧ D ⊆ Λ ∧
      IsClosedDisc (closure D) ∧
      subBd D = closure D \ D ∧
      IsOArc (subBd D) ∧
      (∀ x ∈ closure D \ D, x ∈ closure (closure D)ᶜ) ∧
      subBd D ∩ subBd Λ = (fun z => (g z).val) '' W_pts ∧
      subBd D \ ((fun z => (g z).val) '' W_pts) ⊆ Λ ∧
      subBd D \ ((fun z => (g z).val) '' W_pts) ⊆ closure (Λ \ closure D) ∧
      Continuous cMap ∧
      Set.InjOn cMap {p : ℝ × Circle | 0 ≤ p.1 ∧ p.1 ≤ δ p.2} ∧
      (∀ z : Circle, cMap (0, z) = (g z).val) ∧
      cMap '' {p : ℝ × Circle | 0 ≤ p.1 ∧ p.1 ≤ δ p.2} = closure Λ \ D ∧
      cMap '' {p : ℝ × Circle | p.1 = δ p.2} = subBd D ∧
      cMap '' {p : ℝ × Circle | 0 ≤ p.1 ∧ p.1 < δ p.2} = closure Λ \ closure D := by
  have : T2Space S := hS.2.1
  have : CompactSpace S := hS.1
  have hsubBd_eq : closure Λ \ Λ = subBd Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  obtain ⟨φ₀⟩ := hCD
  let f₀ : ClosedUnitDisc → S := fun x => (φ₀ x).val
  have hf₀_cont : Continuous f₀ := continuous_subtypeVal.comp φ₀.continuous
  have hf₀_inj : Function.Injective f₀ := Subtype.val_injective.comp φ₀.injective
  have hf₀_emb : IsClosedEmbedding f₀ := hf₀_cont.isClosedEmbedding hf₀_inj
  have hf₀_range : range f₀ = closure Λ := by
    ext y
    exact ⟨by rintro ⟨x, rfl⟩; exact (φ₀ x).property, fun hy => ⟨φ₀.symm ⟨y, hy⟩, by simp [f₀]⟩⟩
  have hf₀_bd : f₀ '' {x : ClosedUnitDisc | x.val ∈ UnitCircle} = subBd Λ := by
    rw [← hdiscBd, disc_boundary (closure Λ) φ₀]
  have hCD_split : ∀ x : ClosedUnitDisc, x.val ∈ OpenUnitDisc ↔ x.val ∉ UnitCircle := by
    intro x
    have hx_le : ‖x.val‖ ≤ 1 := by simpa [ClosedUnitDisc] using x.property
    simp only [OpenUnitDisc, UnitCircle, Metric.mem_ball, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun h => ne_of_lt h, fun h => lt_of_le_of_ne hx_le h⟩
  have hf₀_int : f₀ '' {x : ClosedUnitDisc | x.val ∈ OpenUnitDisc} = Λ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_cl : f₀ x ∈ closure Λ := (φ₀ x).property
      have hx_not_bd : f₀ x ∉ subBd Λ := by
        rw [← hf₀_bd]
        rintro ⟨x', hx', h_eq⟩
        have hxx' : x = x' := hf₀_inj h_eq.symm
        exact (hCD_split x).mp hx (hxx' ▸ hx')
      by_contra hyΛ
      exact hx_not_bd (hsubBd_eq ▸ ⟨hx_cl, hyΛ⟩)
    · intro hy
      obtain ⟨x, rfl⟩ : y ∈ range f₀ := hf₀_range ▸ subset_closure hy
      refine ⟨x, (hCD_split x).mpr fun hx_unit => ?_, rfl⟩
      have h_in_bd : f₀ x ∈ closure Λ \ Λ := by
        rw [hsubBd_eq, ← hf₀_bd]
        exact ⟨x, hx_unit, rfl⟩
      exact h_in_bd.2 hy
  have hgz_cl : ∀ z : Circle, (g z).val ∈ closure Λ := fun z => by
    have hmem : (g z).val ∈ closure Λ \ Λ := by
      rw [hsubBd_eq]
      exact (g z).property
    exact hmem.1
  let α₀ : Circle → ClosedUnitDisc := fun z =>
    φ₀.symm ⟨(g z).val, hgz_cl z⟩
  let α : Circle → EuclideanPlane := fun z => (α₀ z).val
  have hf₀_α₀ : ∀ z : Circle, f₀ (α₀ z) = (g z).val := fun z => by
    simp [f₀, α₀]
  have hα_cont : Continuous α :=
    continuous_subtypeVal.comp (φ₀.symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtypeVal.comp g.continuous) _))
  have hα_inj : Function.Injective α := by
    intro z₁ z₂ h
    have h₀ : α₀ z₁ = α₀ z₂ := Subtype.ext h
    have hg : (g z₁).val = (g z₂).val := by rw [← hf₀_α₀, h₀, hf₀_α₀]
    exact g.injective (Subtype.ext hg)
  have hα_unit : ∀ z : Circle, α z ∈ UnitCircle := by
    intro z
    have hmem : f₀ (α₀ z) ∈ f₀ '' {x : ClosedUnitDisc | x.val ∈ UnitCircle} := by
      rw [hf₀_bd, hf₀_α₀]
      exact (g z).property
    rcases hmem with ⟨x, hx, h_eq⟩
    have hxx : α z = x.val := congrArg Subtype.val (hf₀_inj h_eq.symm)
    exact hxx.symm ▸ hx
  have hα_norm : ∀ z : Circle, ‖α z‖ = 1 := fun z => by
    simpa [UnitCircle] using hα_unit z
  have hα_range : range α = UnitCircle := by
    refine subset_antisymm (range_subset_iff.mpr hα_unit) ?_
    intro u hu
    have hu_cl : u ∈ ClosedUnitDisc := Metric.sphere_subset_closedBall hu
    have hfu_bd : f₀ ⟨u, hu_cl⟩ ∈ subBd Λ := hf₀_bd ▸ ⟨⟨u, hu_cl⟩, hu, rfl⟩
    let z : Circle := g.symm ⟨f₀ ⟨u, hu_cl⟩, hfu_bd⟩
    refine ⟨z, ?_⟩
    have hfz : f₀ (α₀ z) = f₀ ⟨u, hu_cl⟩ := by
      rw [hf₀_α₀]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨f₀ ⟨u, hu_cl⟩, hfu_bd⟩)
    exact congrArg Subtype.val (hf₀_inj hfz)
  let S_pts : Set EuclideanPlane := α '' W_pts
  have hS_cl : IsClosed S_pts := (hW_cl.isCompact.image hα_cont).isClosed
  have hS_ne : S_pts.Nonempty := hW_ne.image α
  have hS_sub : S_pts ⊆ UnitCircle := image_subset_iff.mpr fun z _ => hα_unit z
  have hS_mem : ∀ z : Circle, α z ∈ S_pts ↔ z ∈ W_pts := fun z => hα_inj.mem_set_image
  let δ : Circle → ℝ := fun z => 1 - pinchScale S_pts (α z)
  have hδ_cont : Continuous δ :=
    continuous_const.sub ((continuous_pinchScale S_pts).comp hα_cont)
  have hδ_bounds : ∀ z : Circle, 0 ≤ δ z ∧ δ z ≤ 1 / 4 := by
    intro z
    have hb := pinchScale_bounds S_pts (α z)
    dsimp [δ]
    constructor <;> linarith
  have hδ_zero : ∀ z : Circle, δ z = 0 ↔ z ∈ W_pts := by
    intro z
    dsimp [δ]
    rw [sub_eq_zero, eq_comm, pinchScale_eq_one_iff hS_cl hS_ne (α z), hS_mem z]
  let U_E : Set EuclideanPlane := pinchHomeo S_pts '' OpenUnitDisc
  let K_E : Set EuclideanPlane := pinchHomeo S_pts '' ClosedUnitDisc
  let C_E : Set EuclideanPlane := pinchHomeo S_pts '' UnitCircle
  let U_sub : Set ClosedUnitDisc := Subtype.val ⁻¹' U_E
  let K_sub : Set ClosedUnitDisc := Subtype.val ⁻¹' K_E
  let C_sub : Set ClosedUnitDisc := Subtype.val ⁻¹' C_E
  let D : Set S := f₀ '' U_sub
  have hU_E_sub_open : U_E ⊆ OpenUnitDisc := image_openUnitDisc_pinchHomeo_subset S_pts
  have hK_E_sub_cl : K_E ⊆ ClosedUnitDisc := image_closedUnitDisc_pinchHomeo_subset S_pts
  have hC_E_eq : K_E \ U_E = C_E := image_closedUnitDisc_sdiff_openUnitDisc_pinchHomeo S_pts
  have hC_sub_eq : K_sub \ U_sub = C_sub := by
    ext x
    change x.val ∈ K_E \ U_E ↔ x.val ∈ C_E
    rw [hC_E_eq]
  have hU_sub_open : IsOpen U_sub :=
    ((pinchHomeo S_pts).isOpenMap _ Metric.isOpen_ball).preimage continuous_subtypeVal
  have hD_sub_Λ : D ⊆ Λ := by
    rw [← hf₀_int]
    refine image_mono ?_
    intro x hx
    exact hU_E_sub_open hx
  have hD_open : IsOpen D := by
    have hopen_cl : IsOpen (φ₀ '' U_sub) := φ₀.isOpenMap _ hU_sub_open
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hopen_cl
    have hD_eq : D = V ∩ Λ := by
      ext y
      constructor
      · intro hy
        have hy_Λ : y ∈ Λ := hD_sub_Λ hy
        rcases hy with ⟨x, hx, rfl⟩
        have hx_V : (φ₀ x).val ∈ V := by
          change φ₀ x ∈ Subtype.val ⁻¹' V
          rw [hV_eq]
          exact ⟨x, hx, rfl⟩
        exact ⟨hx_V, hy_Λ⟩
      · rintro ⟨hy_V, hy_Λ⟩
        have hy_cl : y ∈ closure Λ := subset_closure hy_Λ
        have h_in : (⟨y, hy_cl⟩ : ↥(closure Λ)) ∈ φ₀ '' U_sub := by
          rw [← hV_eq]
          exact hy_V
        rcases h_in with ⟨x, hx, h_eq⟩
        exact ⟨x, hx, congrArg Subtype.val h_eq⟩
    rw [hD_eq]
    exact hV_open.inter hΛ_open
  have hcl_U_sub : closure U_sub = K_sub := by
    apply subset_antisymm
    · have hK_sub_cl : IsClosed K_sub :=
        ((pinchHomeo S_pts).isClosedMap _ Metric.isClosed_closedBall).preimage
            continuous_subtypeVal
      exact hK_sub_cl.closure_subset_iff.mpr fun x hx =>
        image_mono Metric.ball_subset_closedBall hx
    · intro x hx
      rw [mem_closure_iff]
      intro V hV hxV
      obtain ⟨V', hV'_open, rfl⟩ := isOpen_induced_iff.mp hV
      have hx_clE : x.val ∈ closure U_E := by
        rw [closure_image_openUnitDisc_pinchHomeo]
        exact hx
      obtain ⟨y, hyV', hyU⟩ := mem_closure_iff.mp hx_clE V' hV'_open hxV
      exact ⟨⟨y, Metric.ball_subset_closedBall (hU_E_sub_open hyU)⟩, hyV', hyU⟩
  have hcl_D : closure D = f₀ '' K_sub := by
    rw [← hcl_U_sub]
    apply subset_antisymm
    · exact (hf₀_emb.isClosedMap _ isClosed_closure).closure_subset_iff.mpr
        (image_mono subset_closure)
    · exact image_closure_subset_closure_image hf₀_cont
  have hsubBd_D_eq : subBd D = closure D \ D := by
    rw [subBd_eq_frontier, hD_open.frontier_eq]
  have hsubBd_D_f₀ : subBd D = f₀ '' C_sub := by
    rw [hsubBd_D_eq, hcl_D, ← image_sdiff hf₀_inj, hC_sub_eq]
  have hCD_D : IsClosedDisc (closure D) := by
    let ψ_D : ClosedUnitDisc → S := fun x =>
      f₀ ⟨pinchHomeo S_pts x.val, hK_E_sub_cl ⟨x.val, x.property, rfl⟩⟩
    have hψ_cont : Continuous ψ_D :=
      hf₀_cont.comp (Continuous.subtype_mk ((pinchHomeo S_pts).continuous.comp
          continuous_subtypeVal) _)
    have hψ_inj : Function.Injective ψ_D := by
      intro x₁ x₂ h
      have h1 := Subtype.ext_iff.mp (hf₀_inj h)
      exact Subtype.ext ((pinchHomeo S_pts).injective h1)
    have hψ_emb : IsEmbedding ψ_D :=
      ( hψ_cont.isClosedEmbedding hψ_inj ).isEmbedding
    have hψ_range : range ψ_D = closure D := by
      rw [hcl_D]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨pinchHomeo S_pts x.val, hK_E_sub_cl ⟨x.val, x.property, rfl⟩⟩, ⟨x.val, x.property,
            rfl⟩, rfl⟩
      · rintro ⟨z, ⟨x, hx, hzx⟩, rfl⟩
        refine ⟨⟨x, hx⟩, ?_⟩
        dsimp [ψ_D]
        congr 1
        exact Subtype.ext hzx
    exact ⟨hψ_emb.toHomeomorph.trans (Homeomorph.setCongr hψ_range)⟩
  have hOArc_D : IsOArc (subBd D) := by
    let g_D : Circle → S := fun z =>
      f₀ ⟨pinchHomeo S_pts (α z), hK_E_sub_cl ⟨α z, Metric.sphere_subset_closedBall (hα_unit z),
          rfl⟩⟩
    have hg_D_cont : Continuous g_D :=
      hf₀_cont.comp (Continuous.subtype_mk ((pinchHomeo S_pts).continuous.comp hα_cont) _)
    have hg_D_inj : Function.Injective g_D := by
      intro z₁ z₂ h
      have h1 := Subtype.ext_iff.mp (hf₀_inj h)
      exact hα_inj ((pinchHomeo S_pts).injective h1)
    have hg_D_emb : IsEmbedding g_D :=
      (hg_D_cont.isClosedEmbedding hg_D_inj).isEmbedding
    have hg_D_range : range g_D = subBd D := by
      rw [hsubBd_D_f₀]
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨pinchHomeo S_pts (α z), hK_E_sub_cl ⟨α z,
            Metric.sphere_subset_closedBall (hα_unit z), rfl⟩⟩,
          ⟨α z, hα_unit z, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨u, hu, hxu⟩, rfl⟩
        obtain ⟨z, rfl⟩ : u ∈ range α := hα_range ▸ hu
        refine ⟨z, ?_⟩
        dsimp [g_D]
        congr 1
        exact Subtype.ext hxu
    exact ⟨hg_D_emb.toHomeomorph.trans (Homeomorph.setCongr hg_D_range)⟩
  have hsubBd_inter : subBd D ∩ subBd Λ = (fun z => (g z).val) '' W_pts := by
    have hinter_sub : C_sub ∩ {x : ClosedUnitDisc | x.val ∈ UnitCircle} = α₀ '' W_pts := by
      ext x
      change x.val ∈ (pinchHomeo S_pts '' UnitCircle) ∩ UnitCircle ↔ x ∈ α₀ '' W_pts
      rw [image_unitCircle_pinchHomeo_inter_unitCircle hS_cl hS_ne hS_sub]
      constructor
      · rintro ⟨z, hz, hzx⟩
        refine ⟨z, hz, Subtype.ext hzx⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    calc subBd D ∩ subBd Λ
      _ = f₀ '' C_sub ∩ f₀ '' {x : ClosedUnitDisc | x.val ∈ UnitCircle} := by
        rw [hsubBd_D_f₀, hf₀_bd]
      _ = f₀ '' (C_sub ∩ {x : ClosedUnitDisc | x.val ∈ UnitCircle}) :=
        (image_inter hf₀_inj).symm
      _ = (f₀ ∘ α₀) '' W_pts := by rw [hinter_sub, ← image_comp]
      _ = (fun z => (g z).val) '' W_pts := image_congr fun z _ => hf₀_α₀ z
  have hsubBd_sdiff_Λ : subBd D \ ((fun z => (g z).val) '' W_pts) ⊆ Λ := by
    intro y hy
    have hy_cl : y ∈ closure Λ := by
      have hy_clD : y ∈ closure D := (hsubBd_D_eq ▸ hy.1).1
      rw [hcl_D] at hy_clD
      rcases hy_clD with ⟨x, _, rfl⟩
      exact (φ₀ x).property
    have hy_not_bd : y ∉ subBd Λ := fun hy_bd => hy.2 (hsubBd_inter ▸ ⟨hy.1, hy_bd⟩)
    by_contra hy_not_Λ
    exact hy_not_bd (hsubBd_eq ▸ ⟨hy_cl, hy_not_Λ⟩)
  have hsubBd_sdiff_cl : subBd D \ ((fun z => (g z).val) '' W_pts) ⊆ closure (Λ \ closure D) := by
    intro y hy
    rcases (hsubBd_D_f₀ ▸ hy.1) with ⟨x, hxC, rfl⟩
    have hx_not_S : x.val ∉ S_pts := by
      rintro ⟨z, hz, hzx⟩
      apply hy.2
      refine ⟨z, hz, ?_⟩
      dsimp only
      rw [← hf₀_α₀]
      congr 1
      exact Subtype.ext hzx
    have hx_clE : x.val ∈ closure (OpenUnitDisc \ K_E) :=
      mem_closure_openUnitDisc_sdiff_pinchHomeo hS_cl hS_ne hS_sub ⟨hxC, hx_not_S⟩
    let W_sub : Set ClosedUnitDisc := {w : ClosedUnitDisc | w.val ∈ OpenUnitDisc \ K_E}
    have hx_clW : x ∈ closure W_sub := by
      rw [mem_closure_iff]
      intro V hV hxV
      obtain ⟨V', hV'_open, rfl⟩ := isOpen_induced_iff.mp hV
      obtain ⟨w, hwV', hwW⟩ := mem_closure_iff.mp hx_clE V' hV'_open hxV
      exact ⟨⟨w, Metric.ball_subset_closedBall hwW.1⟩, hwV', hwW⟩
    have hfx_cl : f₀ x ∈ closure (f₀ '' W_sub) :=
      image_closure_subset_closure_image hf₀_cont ⟨x, hx_clW, rfl⟩
    refine closure_mono ?_ hfx_cl
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hf₀_int]
      exact ⟨w, hw.1, rfl⟩
    · rw [hcl_D]
      rintro ⟨w', hw', h_eq⟩
      have hww' : w = w' := hf₀_inj h_eq.symm
      exact hw.2 (hww' ▸ hw')
  have hout_D : ∀ x ∈ closure D \ D, x ∈ closure (closure D)ᶜ := by
    intro x hx
    rw [← hsubBd_D_eq] at hx
    by_cases hxW : x ∈ (fun z => (g z).val) '' W_pts
    · have hx_bdΛ : x ∈ closure Λ \ Λ := by
        rw [hsubBd_eq]
        exact (hsubBd_inter ▸ hxW).2
      have hx_outΛ := hout x hx_bdΛ
      refine closure_mono (compl_subset_compl.mpr ?_) hx_outΛ
      exact closure_mono hD_sub_Λ
    · refine closure_mono ?_ (hsubBd_sdiff_cl ⟨hx, hxW⟩)
      intro y hy
      exact hy.2
  have hcMap_mem : ∀ p : ℝ × Circle, max 0 (min 1 (1 - p.1)) • α p.2 ∈ ClosedUnitDisc := by
    intro p
    have hr0 : 0 ≤ max 0 (min 1 (1 - p.1)) := le_max_left 0 _
    have hr1 : max 0 (min 1 (1 - p.1)) ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    simp only [ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hr0, hα_norm p.2, mul_one]
    exact hr1
  let cMap : ℝ × Circle → S := fun p => f₀ ⟨max 0 (min 1 (1 - p.1)) • α p.2, hcMap_mem p⟩
  have hcMap_cont : Continuous cMap := by
    refine hf₀_cont.comp (Continuous.subtype_mk ?_ _)
    have hcont_r : Continuous (fun p : ℝ × Circle => max (0 : ℝ) (min 1 (1 - p.1))) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_fst))
    exact hcont_r.smul (hα_cont.comp continuous_snd)
  have hcMap_clamp : ∀ p : ℝ × Circle, 0 ≤ p.1 → p.1 ≤ δ p.2 →
      max 0 (min 1 (1 - p.1)) = 1 - p.1 := by
    intro p hp0 hpδ
    have hδ_le : δ p.2 ≤ 1 / 4 := (hδ_bounds p.2).2
    have h1 : 1 - p.1 ≤ 1 := by linarith
    have h0 : 0 ≤ 1 - p.1 := by linarith
    rw [min_eq_right h1, max_eq_right h0]
  have hcMap_inj : Set.InjOn cMap {p : ℝ × Circle | 0 ≤ p.1 ∧ p.1 ≤ δ p.2} := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hsub := Subtype.ext_iff.mp (hf₀_inj heq)
    dsimp only at hsub
    rw [hcMap_clamp p₁ hp₁.1 hp₁.2, hcMap_clamp p₂ hp₂.1 hp₂.2] at hsub
    have hr₁_pos : 0 < 1 - p₁.1 := by linarith [(hδ_bounds p₁.2).2, hp₁.2]
    have hr₂_pos : 0 < 1 - p₂.1 := by linarith [(hδ_bounds p₂.2).2, hp₂.2]
    have hnorm := congrArg norm hsub
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁_pos.le, Real.norm_of_nonneg hr₂_pos.le,
      hα_norm p₁.2, hα_norm p₂.2, mul_one, mul_one] at hnorm
    have hp_fst : p₁.1 = p₂.1 := by linarith
    have hα_eq : α p₁.2 = α p₂.2 := by
      rw [← hnorm] at hsub
      exact smul_right_injective _ hr₁_pos.ne' hsub
    exact Prod.ext hp_fst (hα_inj hα_eq)
  have hcMap_zero : ∀ z : Circle, cMap (0, z) = (g z).val := by
    intro z
    dsimp [cMap]
    have hsub : (⟨max (0 : ℝ) (min 1 (1 - 0)) • α z, hcMap_mem (0, z)⟩ : ClosedUnitDisc) = α₀ z :=
        by
      apply Subtype.ext
      simp [α]
    rw [hsub, hf₀_α₀]
  have hcMap_collar : cMap '' {p : ℝ × Circle | 0 ≤ p.1 ∧ p.1 ≤ δ p.2} = closure Λ \ D := by
    ext y
    constructor
    · rintro ⟨p, ⟨hp0, hpδ⟩, rfl⟩
      let x : ClosedUnitDisc := ⟨max 0 (min 1 (1 - p.1)) • α p.2, hcMap_mem p⟩
      have hx_eq : x.val = (1 - p.1) • α p.2 := by
        dsimp [x]
        rw [hcMap_clamp p hp0 hpδ]
      have hr_pos : 0 < 1 - p.1 := by linarith [(hδ_bounds p.2).2, hpδ]
      have hx_norm : ‖x.val‖ = 1 - p.1 := by
        rw [hx_eq, norm_smul, Real.norm_of_nonneg hr_pos.le, hα_norm p.2, mul_one]
      have hx_dir : unitDir x.val = α p.2 := by
        rw [hx_eq, unitDir_smul hr_pos, unitDir_of_mem_unitCircle (hα_unit p.2)]
      refine ⟨(φ₀ x).property, ?_⟩
      rintro ⟨x', hx', h_eq⟩
      have hxx' : x = x' := hf₀_inj h_eq.symm
      have hx_in_UE : x.val ∈ U_E := hxx' ▸ hx'
      have hlt : ‖x.val‖ < pinchScale S_pts (unitDir x.val) :=
        (mem_image_openUnitDisc_pinchHomeo S_pts x.val).mp hx_in_UE
      rw [hx_norm, hx_dir] at hlt
      dsimp [δ] at hpδ
      linarith
    · rintro ⟨hy_cl, hy_not_D⟩
      obtain ⟨x, rfl⟩ : y ∈ range f₀ := hf₀_range ▸ hy_cl
      have hx_not_UE : x.val ∉ U_E := fun hx => hy_not_D ⟨x, hx, rfl⟩
      have hge : pinchScale S_pts (unitDir x.val) ≤ ‖x.val‖ :=
        not_lt.mp (mt (mem_image_openUnitDisc_pinchHomeo S_pts x.val).mpr hx_not_UE)
      have hx_pos : 0 < ‖x.val‖ := (pinchScale_pos S_pts (unitDir x.val)).trans_le hge
      have hx_le_one : ‖x.val‖ ≤ 1 := by simpa [ClosedUnitDisc] using x.property
      obtain ⟨z, hz⟩ : unitDir x.val ∈ range α := hα_range ▸ unitDir_mem_unitCircle hx_pos.ne'
      let t : ℝ := 1 - ‖x.val‖
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have htδ : t ≤ δ z := by
        dsimp [t, δ]
        rw [hz]
        linarith
      refine ⟨(t, z), ⟨ht0, htδ⟩, ?_⟩
      dsimp [cMap]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [hcMap_clamp (t, z) ht0 htδ]
      have h1 : 1 - t = ‖x.val‖ := by dsimp [t]; ring
      rw [h1, hz, norm_smul_unitDir]
  have hcMap_bd : cMap '' {p : ℝ × Circle | p.1 = δ p.2} = subBd D := by
    rw [hsubBd_D_f₀]
    ext y
    constructor
    · rintro ⟨p, hp_eq, rfl⟩
      have hp0 : 0 ≤ p.1 := hp_eq.symm ▸ (hδ_bounds p.2).1
      have hpδ : p.1 ≤ δ p.2 := hp_eq.le
      let x : ClosedUnitDisc := ⟨max 0 (min 1 (1 - p.1)) • α p.2, hcMap_mem p⟩
      refine ⟨x, ?_, rfl⟩
      change x.val ∈ pinchHomeo S_pts '' UnitCircle
      rw [mem_image_unitCircle_pinchHomeo]
      have hx_eq : x.val = (1 - δ p.2) • α p.2 := by
        dsimp [x]
        rw [hcMap_clamp p hp0 hpδ, hp_eq]
      have hr_pos : 0 < 1 - δ p.2 := by linarith [(hδ_bounds p.2).2]
      rw [hx_eq, norm_smul, Real.norm_of_nonneg hr_pos.le, hα_norm p.2, mul_one,
        unitDir_smul hr_pos, unitDir_of_mem_unitCircle (hα_unit p.2)]
      dsimp [δ]
      ring
    · rintro ⟨x, hxC, rfl⟩
      have hnorm_eq : ‖x.val‖ = pinchScale S_pts (unitDir x.val) :=
        (mem_image_unitCircle_pinchHomeo S_pts x.val).mp hxC
      have hx_pos : 0 < ‖x.val‖ := hnorm_eq.symm ▸ pinchScale_pos S_pts (unitDir x.val)
      obtain ⟨z, hz⟩ : unitDir x.val ∈ range α := hα_range ▸ unitDir_mem_unitCircle hx_pos.ne'
      refine ⟨(δ z, z), rfl, ?_⟩
      dsimp [cMap]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [hcMap_clamp (δ z, z) (hδ_bounds z).1 le_rfl]
      have h1 : 1 - δ z = ‖x.val‖ := by
        dsimp [δ]
        rw [hz, hnorm_eq]
        ring
      rw [h1, hz, norm_smul_unitDir]
  have hcMap_open_collar : cMap '' {p : ℝ × Circle | 0 ≤ p.1 ∧ p.1 < δ p.2} =
      closure Λ \ closure D := by
    ext y
    constructor
    · rintro ⟨p, ⟨hp0, hpδ⟩, rfl⟩
      let x : ClosedUnitDisc := ⟨max 0 (min 1 (1 - p.1)) • α p.2, hcMap_mem p⟩
      have hx_eq : x.val = (1 - p.1) • α p.2 := by
        dsimp [x]
        rw [hcMap_clamp p hp0 hpδ.le]
      have hr_pos : 0 < 1 - p.1 := by linarith [(hδ_bounds p.2).2, hpδ]
      have hx_norm : ‖x.val‖ = 1 - p.1 := by
        rw [hx_eq, norm_smul, Real.norm_of_nonneg hr_pos.le, hα_norm p.2, mul_one]
      have hx_dir : unitDir x.val = α p.2 := by
        rw [hx_eq, unitDir_smul hr_pos, unitDir_of_mem_unitCircle (hα_unit p.2)]
      refine ⟨(φ₀ x).property, ?_⟩
      rw [hcl_D]
      rintro ⟨x', hx', h_eq⟩
      have hxx' : x = x' := hf₀_inj h_eq.symm
      have hx_in_KE : x.val ∈ K_E := hxx' ▸ hx'
      have hle : ‖x.val‖ ≤ pinchScale S_pts (unitDir x.val) :=
        (mem_image_closedUnitDisc_pinchHomeo S_pts x.val).mp hx_in_KE
      rw [hx_norm, hx_dir] at hle
      dsimp [δ] at hpδ
      linarith
    · rintro ⟨hy_cl, hy_not_clD⟩
      obtain ⟨x, rfl⟩ : y ∈ range f₀ := hf₀_range ▸ hy_cl
      have hx_not_KE : x.val ∉ K_E := fun hx => hy_not_clD (hcl_D ▸ ⟨x, hx, rfl⟩)
      have hgt : pinchScale S_pts (unitDir x.val) < ‖x.val‖ :=
        not_le.mp (mt (mem_image_closedUnitDisc_pinchHomeo S_pts x.val).mpr hx_not_KE)
      have hx_pos : 0 < ‖x.val‖ := (pinchScale_pos S_pts (unitDir x.val)).trans hgt
      have hx_le_one : ‖x.val‖ ≤ 1 := by simpa [ClosedUnitDisc] using x.property
      obtain ⟨z, hz⟩ : unitDir x.val ∈ range α := hα_range ▸ unitDir_mem_unitCircle hx_pos.ne'
      let t : ℝ := 1 - ‖x.val‖
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have htδ : t < δ z := by
        dsimp [t, δ]
        rw [hz]
        linarith
      refine ⟨(t, z), ⟨ht0, htδ⟩, ?_⟩
      dsimp [cMap]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [hcMap_clamp (t, z) ht0 htδ.le]
      have h1 : 1 - t = ‖x.val‖ := by dsimp [t]; ring
      rw [h1, hz, norm_smul_unitDir]
  exact ⟨δ, D, cMap, hδ_cont, hδ_bounds, hδ_zero, hD_open, hD_sub_Λ, hCD_D, hsubBd_D_eq,
    hOArc_D, hout_D, hsubBd_inter, hsubBd_sdiff_Λ, hsubBd_sdiff_cl, hcMap_cont, hcMap_inj,
    hcMap_zero, hcMap_collar, hcMap_bd, hcMap_open_collar⟩

/-! ## Gluing a Compact Space along its Boundary -/

/-- The gluing relation on `X ⊕ ULift.{w} Y` identifying `b z ∈ X` with `z.1 ∈ B ⊆ Y`. -/
def glueRel {X : Type w} {Y : Type} {B : Set Y} (b : ↥B → X)
    (a a' : X ⊕ ULift.{w} Y) : Prop :=
  a = a' ∨
    (∃ z : ↥B, a = .inl (b z) ∧ a' = .inr (ULift.up z.val)) ∨
    (∃ z : ↥B, a = .inr (ULift.up z.val) ∧ a' = .inl (b z))

/-- The equivalence relation `glueRel b` when `b` is injective. -/
def glueSetoid {X : Type w} {Y : Type} {B : Set Y} {b : ↥B → X}
    (hb : Function.Injective b) : Setoid (X ⊕ ULift.{w} Y) where
  r := glueRel b
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro a a' (rfl | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
        · exact .inl rfl
        · exact .inr (.inr ⟨z, rfl, rfl⟩)
        · exact .inr (.inl ⟨z, rfl, rfl⟩)
      trans := by
        rintro a a' a'' (rfl | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩) h'
        · exact h'
        · obtain rfl | ⟨w, h1, rfl⟩ | ⟨w, h1, rfl⟩ := h'
          · exact .inr (.inl ⟨z, rfl, rfl⟩)
          · exact absurd h1 (by simp)
          · have hzw : z = w := Subtype.ext (ULift.up.inj (Sum.inr.inj h1))
            subst hzw
            exact .inl rfl
        · obtain rfl | ⟨w, h1, rfl⟩ | ⟨w, h1, rfl⟩ := h'
          · exact .inr (.inr ⟨z, rfl, rfl⟩)
          · have hzw : z = w := hb (Sum.inl.inj h1)
            subst hzw
            exact .inl rfl
          · exact absurd h1 (by simp) }

/-- The quotient space obtained by gluing `X` and `Y` along `b : ↥B → X`. -/
@[nolint unusedArguments] def GluedSpace {X : Type w} [TopologicalSpace X] {Y : Type}
    [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) : Type w :=
  Quotient (glueSetoid hb)

instance {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    TopologicalSpace (GluedSpace hb) :=
  inferInstanceAs (TopologicalSpace (Quotient (glueSetoid hb)))

/-- Left inclusion `X → GluedSpace hb`. -/
def GluedSpace.inl {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) (x : X) : GluedSpace hb :=
  Quotient.mk (glueSetoid hb) (.inl x)

/-- Right inclusion `Y → GluedSpace hb`. -/
def GluedSpace.inr {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) (y : Y) : GluedSpace hb :=
  Quotient.mk (glueSetoid hb) (.inr (ULift.up y))

theorem GluedSpace.inl_injective {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    Function.Injective (GluedSpace.inl hb) := by
  intro x x' h
  obtain h1 | ⟨z, -, h1⟩ | ⟨z, h1, -⟩ := Quotient.exact h
  · exact Sum.inl.inj h1
  · exact absurd h1 (by simp)
  · exact absurd h1 (by simp)

theorem GluedSpace.inr_injective {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    Function.Injective (GluedSpace.inr hb) := by
  intro y y' h
  obtain h1 | ⟨z, h1, -⟩ | ⟨z, -, h1⟩ := Quotient.exact h
  · exact ULift.up.inj (Sum.inr.inj h1)
  · exact absurd h1 (by simp)
  · exact absurd h1 (by simp)

theorem GluedSpace.inl_eq_inr {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) {x : X} {y : Y} :
    GluedSpace.inl hb x = GluedSpace.inr hb y ↔ ∃ hy : y ∈ B, x = b ⟨y, hy⟩ := by
  constructor
  · intro h
    obtain h1 | ⟨z, h1, h2⟩ | ⟨z, h1, -⟩ := Quotient.exact h
    · exact absurd h1 (by simp)
    · have hyz : y = z.val := ULift.up.inj (Sum.inr.inj h2)
      subst hyz
      exact ⟨z.property, Sum.inl.inj h1⟩
    · exact absurd h1 (by simp)
  · rintro ⟨hy, rfl⟩
    exact Quotient.sound (.inr (.inl ⟨⟨y, hy⟩, rfl, rfl⟩))

theorem GluedSpace.continuous_inl {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    Continuous (GluedSpace.inl hb) :=
  continuous_quotient_mk'.comp _root_.continuous_inl

theorem GluedSpace.continuous_inr {X : Type w} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    Continuous (GluedSpace.inr hb) :=
  continuous_quotient_mk'.comp (_root_.continuous_inr.comp continuous_uliftUp)

theorem GluedSpace.range_inl_union_range_inr {X : Type w} [TopologicalSpace X]
    {Y : Type} [TopologicalSpace Y] {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    range (GluedSpace.inl hb) ∪ range (GluedSpace.inr hb) = univ := by
  rw [eq_univ_iff_forall]
  intro p
  obtain ⟨x | y, rfl⟩ := Quotient.exists_rep p
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨y.down, rfl⟩

theorem GluedSpace.range_inl_inter_range_inr {X : Type w} [TopologicalSpace X]
    {Y : Type} [TopologicalSpace Y] {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    range (GluedSpace.inl hb) ∩ range (GluedSpace.inr hb) = GluedSpace.inl hb '' range b := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, he⟩⟩
    obtain ⟨hy, rfl⟩ := (GluedSpace.inl_eq_inr hb).mp he.symm
    exact ⟨b ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨⟨b z, rfl⟩, ⟨z.val, ((GluedSpace.inl_eq_inr hb).mpr ⟨z.property, rfl⟩).symm⟩⟩

theorem GluedSpace.range_inl_inter_range_inr_eq_inr {X : Type w} [TopologicalSpace X]
    {Y : Type} [TopologicalSpace Y] {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    range (GluedSpace.inl hb) ∩ range (GluedSpace.inr hb) = GluedSpace.inr hb '' B := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, he⟩⟩
    obtain ⟨hy, rfl⟩ := (GluedSpace.inl_eq_inr hb).mp he.symm
    exact ⟨y, hy, he⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨b ⟨y, hy⟩, (GluedSpace.inl_eq_inr hb).mpr ⟨hy, rfl⟩⟩, ⟨y, rfl⟩⟩

instance {X : Type w} [TopologicalSpace X] [CompactSpace X]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {B : Set Y} {b : ↥B → X} (hb : Function.Injective b) :
    CompactSpace (GluedSpace hb) :=
  inferInstanceAs (CompactSpace (Quotient (glueSetoid hb)))

theorem GluedSpace.t2Space {X : Type w} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {B : Set Y} (hB : IsClosed B) {b : ↥B → X}
    (hb_cont : Continuous b) (hb : Function.Injective b) :
    T2Space (GluedSpace hb) := by
  have : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB.isCompact
  refine t2Space_quotient_of_isClosed (glueSetoid hb) ?_
  let f : ↥B → (X ⊕ ULift.{w} Y) × (X ⊕ ULift.{w} Y) :=
    fun z => (.inl (b z), .inr (ULift.up z.val))
  have hf_cont : Continuous f :=
    (_root_.continuous_inl.comp hb_cont).prodMk
      (_root_.continuous_inr.comp (continuous_uliftUp.comp continuous_subtypeVal))
  have hG : IsCompact (range f) := isCompact_range hf_cont
  have hG' : IsCompact (Prod.swap '' range f) := hG.image continuous_swap
  have hrel : {p : (X ⊕ ULift.{w} Y) × (X ⊕ ULift.{w} Y) | (glueSetoid hb) p.1 p.2} =
      diagonal _ ∪ (range f ∪ Prod.swap '' range f) := by
    ext ⟨a, a'⟩
    constructor
    · rintro (h | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
      · exact .inl h
      · exact .inr (.inl ⟨z, Prod.ext h1.symm h2.symm⟩)
      · exact .inr (.inr ⟨f z, ⟨z, rfl⟩, Prod.ext h1.symm h2.symm⟩)
    · rintro (h | ⟨z, he⟩ | ⟨_, ⟨z, rfl⟩, he⟩)
      · exact .inl h
      · simp only [f, Prod.mk.injEq] at he
        exact .inr (.inl ⟨z, he.1.symm, he.2.symm⟩)
      · simp only [f, Prod.swap_prod_mk, Prod.mk.injEq] at he
        exact .inr (.inr ⟨z, he.1.symm, he.2.symm⟩)
  rw [hrel]
  exact isClosed_diagonal.union (hG.isClosed.union hG'.isClosed)

theorem GluedSpace.connectedSpace {X : Type w} [TopologicalSpace X] [ConnectedSpace X]
    {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    {B : Set Y} (hB_ne : B.Nonempty) {b : ↥B → X} (hb : Function.Injective b) :
    ConnectedSpace (GluedSpace hb) := by
  rw [connectedSpace_iff_univ, ← GluedSpace.range_inl_union_range_inr hb]
  refine (isConnected_range (GluedSpace.continuous_inl hb)).union ?_
    (isConnected_range (GluedSpace.continuous_inr hb))
  rw [GluedSpace.range_inl_inter_range_inr_eq_inr hb]
  exact hB_ne.image (GluedSpace.inr hb)

/-- Gluing `ClosedCylinder` onto `↥(univ \ (Λ₁ ∪ Λ₂))` along a homeomorphism `b` between their
boundaries yields a closed connected surface `GluedSpace hb` obtained by adding a handle to `S`. -/
theorem isClosedSurface_of_handle_glue [ConnectedSpace S] (hS : IsClosedSurface S)
    {Λ₁ Λ₂ : Set S} (hΛ₁ : IsOpenDisc Λ₁) (hΛ₂ : IsOpenDisc Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hout₁ : ∀ x ∈ closure Λ₁ \ Λ₁, x ∈ closure (closure Λ₁)ᶜ)
    (hout₂ : ∀ x ∈ closure Λ₂ \ Λ₂, x ∈ closure (closure Λ₂)ᶜ)
    {b : ↥(bd ↥ClosedCylinder) → ↥(univ \ (Λ₁ ∪ Λ₂) : Set S)}
    (hb_cont : Continuous b) (hb_inj : Function.Injective b)
    (hb_range : range b = bd ↥(univ \ (Λ₁ ∪ Λ₂) : Set S)) :
    IsClosedSurface (GluedSpace hb_inj) ∧
      ConnectedSpace (GluedSpace hb_inj) ∧
      IsObtainedByAddingHandle S (GluedSpace hb_inj) ∧
      IsSurface ↥(range (GluedSpace.inl hb_inj)) ∧
      IsSurface ↥(range (GluedSpace.inr hb_inj)) ∧
      range (GluedSpace.inl hb_inj) ∪ range (GluedSpace.inr hb_inj) = univ ∧
      range (GluedSpace.inl hb_inj) ∩ range (GluedSpace.inr hb_inj) =
        Subtype.val '' bd ↥(range (GluedSpace.inl hb_inj)) ∧
      range (GluedSpace.inl hb_inj) ∩ range (GluedSpace.inr hb_inj) =
        Subtype.val '' bd ↥(range (GluedSpace.inr hb_inj)) := by
  have : T2Space S := hS.2.1
  have : CompactSpace S := hS.1
  have hS_surf : IsSurface S := IsClosedSurface.isSurface hS
  have hbS : bd S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS.2.2 x)
  obtain ⟨hX_surf, hX_conn, hX_bd⟩ :=
    compl_two_open_isSurface hS hΛ₁.1 hΛ₂.1 hOArc₁ hOArc₂ hout₁ hout₂ hd
  have : CompactSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) := hX_surf.1
  obtain ⟨m_cyl⟩ := nonempty_cyl_homeo
  have hCyl_surf : IsSurface ↥ClosedCylinder :=
    isSurface_of_homeo m_cyl (isSurface_model 0 0 2).1
  have : CompactSpace ↥ClosedCylinder := hCyl_surf.1
  have : ConnectedSpace (SurfaceModel 0 0 2) := (isSurface_model 0 0 2).2
  have hCyl_conn : ConnectedSpace ↥ClosedCylinder :=
    m_cyl.surjective.connectedSpace m_cyl.continuous
  have : T2Space (GluedSpace hb_inj) := GluedSpace.t2Space (isClosed_bd ↥ClosedCylinder) hb_cont
      hb_inj
  have hbd_cyl_ne : (bd ↥ClosedCylinder).Nonempty := by
    rw [bd_cylinder]
    exact .inl ⟨cylEnd 1 (by norm_num) 1, 1, rfl⟩
  have hconn' : ConnectedSpace (GluedSpace hb_inj) :=
    @GluedSpace.connectedSpace _ _ hX_conn _ _ hCyl_conn _ hbd_cyl_ne _ hb_inj
  let S' := GluedSpace hb_inj
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let e₁ : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ≃ₜ ↥S₁ := hinl_emb.isEmbedding.toHomeomorph
  let e₂ : ↥ClosedCylinder ≃ₜ ↥S₂ := hinr_emb.isEmbedding.toHomeomorph
  have hS₁ : IsSurface ↥S₁ := isSurface_of_homeo e₁ hX_surf
  have hS₂ : IsSurface ↥S₂ := isSurface_of_homeo e₂ hCyl_surf
  have hu : S₁ ∪ S₂ = univ := GluedSpace.range_inl_union_range_inr hb_inj
  have h1 : S₁ ∩ S₂ = Subtype.val '' bd ↥S₁ := by
    rw [← image_bd_homeomorph e₁, image_image]
    change S₁ ∩ S₂ = GluedSpace.inl hb_inj '' bd ↥(univ \ (Λ₁ ∪ Λ₂) : Set S)
    rw [← hb_range, GluedSpace.range_inl_inter_range_inr hb_inj]
  have h2 : S₁ ∩ S₂ = Subtype.val '' bd ↥S₂ := by
    rw [← image_bd_homeomorph e₂, image_image]
    exact GluedSpace.range_inl_inter_range_inr_eq_inr hb_inj
  obtain ⟨a₀, b₀, c₀, ⟨e_S₀⟩⟩ := classification.{w} S hS_surf inferInstance
  obtain ⟨_, f₀, hf₀⟩ := presents_ew a₀ b₀ c₀
  have hc₀ : c₀ = 0 := by
    have h_cuffs : cuffs S = ∅ := by
      unfold cuffs
      rw [hbS]
      ext C
      simp [componentsIn]
    rw [← ncard_cuffs hf₀, ← ncard_cuffs_congr e_S₀, h_cuffs, ncard_empty]
  subst hc₀
  let e₁' : ↥(Λ₁ ∪ Λ₂)ᶜ ≃ₜ ↥S₁ := (Homeomorph.setCongr (compl_eq_univ_sdiff _)).trans e₁
  have hX : IsSurface ↥(Λ₁ ∪ Λ₂)ᶜ := isSurface_of_homeo e₁'.symm hS₁
  have hc₁ : CompactSpace ↥S₁ := hS₁.1
  have hval₂ : IsClosedEmbedding (Subtype.val : ↥S₂ → S') :=
    (isCompact_iff_compactSpace.mpr hS₂.1).isClosed.isClosedEmbedding_subtypeVal
  have hval₁ : IsClosedEmbedding (Subtype.val : ↥S₁ → S') :=
    (isCompact_iff_compactSpace.mpr hc₁).isClosed.isClosedEmbedding_subtypeVal
  have m1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have m2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  let f₁ : Circle → S' := fun w => (e₂ (cylEnd 1 m1 w)).val
  let f₂ : Circle → S' := fun w => (e₂ (cylEnd 2 m2 w)).val
  have hf₁ : IsEmbedding f₁ := hval₂.isEmbedding.comp (e₂.isEmbedding.comp
      (isEmbedding_cylEnd 1 m1))
  have hf₂ : IsEmbedding f₂ := hval₂.isEmbedding.comp (e₂.isEmbedding.comp
      (isEmbedding_cylEnd 2 m2))
  have hbd₂ : Subtype.val '' bd ↥S₂ = range f₁ ∪ range f₂ := by
    calc Subtype.val '' bd ↥S₂
      _ = (Subtype.val ∘ e₂) '' bd ↥ClosedCylinder := by
        rw [← image_bd_homeomorph e₂, image_comp]
      _ = (Subtype.val ∘ e₂) '' (range (cylEnd 1 m1) ∪ range (cylEnd 2 m2)) :=
        congrArg ((Subtype.val ∘ e₂) '' ·) bd_cylinder
      _ = range f₁ ∪ range f₂ := by
        rw [image_union, ← range_comp, ← range_comp]
        rfl
  have hs : Subtype.val '' bd ↥S₁ = range f₁ ∪ range f₂ := h1.symm.trans (h2.trans hbd₂)
  have hsub₁ : range f₁ ⊆ S₁ := fun x hx => (show x ∈ S₁ ∩ S₂ by rw [h2, hbd₂]; exact .inl hx).1
  have hsub₂ : range f₂ ⊆ S₁ := fun x hx => (show x ∈ S₁ ∩ S₂ by rw [h2, hbd₂]; exact .inr hx).1
  set J₁ : Set ↥S₁ := Subtype.val ⁻¹' range f₁ with hJ₁
  set J₂ : Set ↥S₁ := Subtype.val ⁻¹' range f₂ with hJ₂
  have hvJ₁ : Subtype.val '' J₁ = range f₁ := by
    rw [hJ₁, Subtype.image_preimage_coe]
    exact inter_eq_right.mpr hsub₁
  have hvJ₂ : Subtype.val '' J₂ = range f₂ := by
    rw [hJ₂, Subtype.image_preimage_coe]
    exact inter_eq_right.mpr hsub₂
  have hOJ₁ : IsOArc J₁ := isOArc_of_image hval₁.isEmbedding (hvJ₁ ▸ ⟨hf₁.toHomeomorph⟩)
  have hOJ₂ : IsOArc J₂ := isOArc_of_image hval₁.isEmbedding (hvJ₂ ▸ ⟨hf₂.toHomeomorph⟩)
  have hJu : J₁ ∪ J₂ = bd ↥S₁ := by
    rw [hJ₁, hJ₂, ← preimage_union, ← hs, preimage_image_eq _ Subtype.val_injective]
  have hrd : Disjoint (range f₁) (range f₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', he⟩
    have h3 := e₂.injective (Subtype.ext he)
    have h4 : (2 : ℝ) = 1 := congrArg (fun p : ClosedCylinder => p.val.1) h3
    norm_num at h4
  have hJd : Disjoint J₁ J₂ := Set.disjoint_left.mpr fun x h3 h4 => Set.disjoint_left.mp hrd h3 h4
  let P₁ : Set ↥(Λ₁ ∪ Λ₂)ᶜ := e₁'.symm '' J₁
  let P₂ : Set ↥(Λ₁ ∪ Λ₂)ᶜ := e₁'.symm '' J₂
  have hOP₁ : IsOArc P₁ := isOArc_image e₁'.symm.isEmbedding hOJ₁
  have hOP₂ : IsOArc P₂ := isOArc_image e₁'.symm.isEmbedding hOJ₂
  have hPu : P₁ ∪ P₂ = bd ↥(Λ₁ ∪ Λ₂)ᶜ := by
    rw [← image_union, hJu, image_bd_homeomorph]
  have hPd : Disjoint P₁ P₂ := (disjoint_image_iff e₁'.symm.injective).mpr hJd
  have hbX : ∀ x : ↥(Λ₁ ∪ Λ₂)ᶜ, x ∈ bd ↥(Λ₁ ∪ Λ₂)ᶜ ↔ x.val ∈ closure (Λ₁ ∪ Λ₂) := fun x => by
    have := bd_subset_iff hS.2.2 x
    rwa [compl_compl] at this
  have hne : ∀ {Λ Λ' : Set S}, IsOpenDisc Λ → IsOpenDisc Λ' → Disjoint (closure Λ) (closure Λ') →
      (closure Λ \ Λ).Nonempty := by
    intro Λ Λ' h3 h4 h5
    by_contra h6
    have h7 : closure Λ ⊆ Λ := fun z hz => by by_contra h8; exact h6 ⟨z, hz, h8⟩
    have h8 : IsClosed Λ := isClosed_of_closure_subset h7
    have h9 : Λ = univ := IsClopen.eq_univ ⟨h8, h3.1⟩ (IsOpenDisc.isPathConnected h3).nonempty
    obtain ⟨z, hz⟩ := (IsOpenDisc.isPathConnected h4).nonempty
    exact Set.disjoint_left.mp h5 (h9 ▸ subset_closure (mem_univ z)) (subset_closure hz)
  obtain ⟨a₁, b₁, ⟨e₃⟩, _⟩ : ∃ a₁ b₁, Nonempty (↥(Λ₁ ∪ Λ₂)ᶜ ≃ₜ SurfaceModel a₁ b₁ 2) ∧ 2 * a₁ + b₁ =
      2 * a₀ + b₀ := by
    rcases two_frontiers rfl hd (hne hΛ₁ hΛ₂ hd) (hne hΛ₂ hΛ₁ hd.symm) hbX hΛ₁.1 hΛ₂.1
        hOP₁.isPreconnected hOP₂.isPreconnected hPu with ⟨v1, v2⟩ | ⟨v1, v2⟩
    · exact handle_hole_model hS_surf hbS hΛ₁ hΛ₂ hd hX hOP₁ hOP₂ hPu hPd v1 v2 e_S₀
    · exact handle_hole_model hS_surf hbS hΛ₁ hΛ₂ hd hX hOP₂ hOP₁ ((union_comm _ _).trans hPu)
          hPd.symm v2 v1 e_S₀
  let e₄ : ↥S₁ ≃ₜ SurfaceModel a₁ b₁ 2 := e₁'.symm.trans e₃
  have hcJ₁ : J₁ ∈ cuffs ↥S₁ := cuff_of_split hOJ₁.isCompact.isClosed hOJ₂.isCompact.isClosed hJd
      hJu hOJ₁.isConnected'
  have hcJ₂ : J₂ ∈ cuffs ↥S₁ := cuff_of_split hOJ₂.isCompact.isClosed hOJ₁.isCompact.isClosed
      hJd.symm ((union_comm _ _).trans hJu) hOJ₂.isConnected'
  have hmem : ∀ p : Circle × unitInterval, (1 + (p.2 : ℝ), p.1) ∈ ClosedCylinder := fun p =>
      ⟨⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩, mem_univ _⟩
  let c : Circle × unitInterval → S' := fun p => (e₂ ⟨(1 + (p.2 : ℝ), p.1), hmem p⟩).val
  have hcc : Continuous c := by
    refine continuous_subtypeVal.comp (e₂.continuous.comp (Continuous.subtype_mk ?_ _))
    fun_prop
  have hci : Function.Injective c := by
    rintro ⟨w, t⟩ ⟨w', t'⟩ he
    have h3 := e₂.injective (Subtype.ext he)
    have h4 := Prod.ext_iff.mp (congrArg Subtype.val h3)
    have h5 : (t : ℝ) = t' := by
      have := h4.1
      simp only at this
      linarith
    exact Prod.ext h4.2 (Subtype.ext h5)
  have hc0 : ∀ w, c (w, 0) = f₁ w := fun w => by
    have : (⟨(1 + (((w, (0 : unitInterval)) : Circle × unitInterval).2 : ℝ), w), hmem (w, 0)⟩ :
        ClosedCylinder) = cylEnd 1 m1 w := Subtype.ext (Prod.ext (by simp [cylEnd]) rfl)
    simp only [c, this, f₁]
  have hc1 : ∀ w, c (w, 1) = f₂ w := fun w => by
    have : (⟨(1 + (((w, (1 : unitInterval)) : Circle × unitInterval).2 : ℝ), w), hmem (w, 1)⟩ :
        ClosedCylinder) = cylEnd 2 m2 w := Subtype.ext (Prod.ext (by simp [cylEnd]; norm_num) rfl)
    simp only [c, this, f₂]
  let j₁ : Circle → ↥S₁ := fun w => ⟨f₁ w, hsub₁ ⟨w, rfl⟩⟩
  have hj₁ : IsEmbedding j₁ := IsEmbedding.of_comp (hf₁.continuous.subtype_mk _)
      continuous_subtypeVal hf₁
  have hr₁ : range j₁ = J₁ := by
    ext x
    exact ⟨by rintro ⟨w, rfl⟩; exact ⟨w, rfl⟩, by rintro ⟨w, he⟩; exact ⟨w, Subtype.ext he⟩⟩
  let φ₁ : Circle ≃ₜ J₁ := hj₁.toHomeomorph.trans (Homeomorph.setCongr hr₁)
  have hφ₁ : ∀ w, (φ₁ w).val.val = f₁ w := fun w => rfl
  have hm' : ∀ (y : ↥S₁) (p : Circle × unitInterval), y.val = c p → ((p.2 : ℝ) = 0 ∧ y ∈ J₁) ∨
      ((p.2 : ℝ) = 1 ∧ y ∈ J₂) := by
    rintro y ⟨w, t⟩ he
    have h3 : y.val ∈ S₁ ∩ S₂ := ⟨y.property, he ▸ (e₂ _).property⟩
    rw [h2, hbd₂] at h3
    rcases h3 with ⟨w', hw⟩ | ⟨w', hw⟩
    · left
      refine ⟨?_, ⟨w', hw⟩⟩
      have h4 : f₁ w' = c (w, t) := hw.trans he
      have h5 := e₂.injective (Subtype.ext h4)
      have h6 : (1 : ℝ) = 1 + t := congrArg (fun p : ClosedCylinder => p.val.1) h5
      simp only; linarith
    · right
      refine ⟨?_, ⟨w', hw⟩⟩
      have h4 : f₂ w' = c (w, t) := hw.trans he
      have h5 := e₂.injective (Subtype.ext h4)
      have h6 : (2 : ℝ) = 1 + t := congrArg (fun p : ClosedCylinder => p.val.1) h5
      simp only; linarith
  have hcov : ∀ x : S', x ∈ range (Subtype.val : ↥S₁ → S') ∨ x ∈ range c := fun x => by
    rcases (hu ▸ mem_univ x : x ∈ S₁ ∪ S₂) with h3 | h3
    · exact .inl ⟨⟨x, h3⟩, rfl⟩
    · right
      obtain ⟨⟨⟨r, w⟩, hr, hru⟩, he⟩ := e₂.surjective ⟨x, h3⟩
      have ht : r - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      refine ⟨(w, ⟨r - 1, ht⟩), ?_⟩
      have h4 : (⟨(1 + (((w, (⟨r - 1, ht⟩ : unitInterval)) : Circle × unitInterval).2 : ℝ), w),
          hmem (w, ⟨r - 1, ht⟩)⟩ : ClosedCylinder) = ⟨(r, w), hr, hru⟩ :=
        Subtype.ext (Prod.ext (by simp) rfl)
      simp only [c, h4, he]
  have h1' : Subtype.val '' J₂ = range fun w => c (w, 1) := by
    rw [hvJ₂]
    ext x
    simp only [mem_range, hc1]
  obtain ⟨ψ, hψ, b1, b2, hpre⟩ := handle_cut hS₁ continuous_subtypeVal Subtype.val_injective hcc
      hci φ₁ hcJ₁ hOJ₂.isCompact.isClosed hJd (hJu ▸ subset_rfl)
    (fun w => (hφ₁ w).trans (hc0 w).symm) h1' hm' hcov
  obtain ⟨i, hi', j, hj, hij, φ, φ', g, hg, hs₁, hs₂⟩ := exists_two_holes e₄ hcJ₁ hcJ₂ (fun h => by
    obtain ⟨w, hw⟩ := hOJ₁.isConnected'.1
    exact Set.disjoint_left.mp hJd hw (show w ∈ J₂ by rw [← h]; exact hw))
  obtain ⟨hN, hLf⟩ := erase_erase_facts 2 i j
  obtain ⟨σ, g', hp⟩ := loop_two_aux hS₁ hψ hcJ₂ hOJ₁.isCompact.isClosed hOJ₂.isCompact.isClosed hJd
      hpre b1 b2 φ φ' hij hi' hj hLf hg hs₁ hs₂
  replace hp := hp.1
  have hn := nf_blkE (a := a₁) (b := b₁) (c := 2) hij hi' hj hN hLf σ
  have hlen := length_erase_erase hij hi' hj
  obtain ⟨a', b', ⟨e'⟩⟩ : ∃ a' b', Nonempty (S' ≃ₜ SurfaceModel a' b' 0) := by
    cases σ with
    | false =>
      obtain ⟨w, h5, h6⟩ := hn.1 rfl
      obtain ⟨e'⟩ := homeo_of_nf hp h5 h6
      rw [hlen] at e'
      exact ⟨a₁ + 1, b₁, ⟨e'⟩⟩
    | true =>
      obtain ⟨w, h5, h6⟩ := hn.2 rfl
      obtain ⟨e'⟩ := homeo_of_nf hp h5 h6
      rw [hlen] at e'
      exact ⟨a₁, b₁ + 2, ⟨e'⟩⟩
  have hS'_surf : IsSurface S' := isSurface_of_homeo e'.symm (isSurface_model a' b' 0).1
  obtain ⟨_, f_m, hf_m⟩ := presents_ew a' b' 0
  have hcuffs_zero : (cuffs S').ncard = 0 := (ncard_cuffs_congr e').trans (ncard_cuffs hf_m)
  have hcuffs_empty : cuffs S' = ∅ := (Set.ncard_eq_zero (cuff_statement.{w} S' hS'_surf).2.1).mp
      hcuffs_zero
  have hb' : bd S' = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    have hmem : connectedComponentIn (bd S') x ∈ cuffs S' := ⟨x, hx, rfl⟩
    rw [hcuffs_empty] at hmem
    exact hmem
  have hS'_closed : IsClosedSurface S' :=
    ⟨hS'_surf.1, hS'_surf.2.1, fun x => by by_contra hx; exact (hb' ▸ hx : x ∈ (∅ : Set S'))⟩
  refine ⟨hS'_closed, hconn', ?_, hS₁, hS₂, hu, h1, h2⟩
  exact ⟨hS_surf, hS'_surf, hb', Λ₁, Λ₂, S₁, S₂, hΛ₁, hΛ₂, hd,
    by rw [hbS]; exact disjoint_empty _, by rw [hbS]; exact disjoint_empty _,
    hu, h1, h2, ⟨e₁⟩, ⟨e₂⟩⟩

/-- Gluing `MobiusBand` onto `↥(univ \ Λ)` along a homeomorphism `b` between their boundaries
yields a closed connected surface `GluedSpace hb` obtained by adding a crosscap to `S`. -/
theorem isClosedSurface_of_crosscap_glue [ConnectedSpace S] (hS : IsClosedSurface S)
    {Λ : Set S} (hΛ : IsOpenDisc Λ) (hOArc : IsOArc (subBd Λ))
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ)
    {b : ↥(bd MobiusBand) → ↥(univ \ Λ : Set S)}
    (hb_cont : Continuous b) (hb_inj : Function.Injective b)
    (hb_range : range b = bd ↥(univ \ Λ : Set S)) :
    IsClosedSurface (GluedSpace hb_inj) ∧
      ConnectedSpace (GluedSpace hb_inj) ∧
      IsObtainedByAddingCrosscap S (GluedSpace hb_inj) ∧
      IsSurface ↥(range (GluedSpace.inl hb_inj)) ∧
      IsSurface ↥(range (GluedSpace.inr hb_inj)) ∧
      range (GluedSpace.inl hb_inj) ∪ range (GluedSpace.inr hb_inj) = univ ∧
      range (GluedSpace.inl hb_inj) ∩ range (GluedSpace.inr hb_inj) =
        Subtype.val '' bd ↥(range (GluedSpace.inl hb_inj)) ∧
      range (GluedSpace.inl hb_inj) ∩ range (GluedSpace.inr hb_inj) =
        Subtype.val '' bd ↥(range (GluedSpace.inr hb_inj)) := by
  have : T2Space S := hS.2.1
  have : CompactSpace S := hS.1
  have hS_surf : IsSurface S := IsClosedSurface.isSurface hS
  have hbS : bd S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS.2.2 x)
  obtain ⟨hX_surf, hX_conn, hX_bd, hOArc_bd⟩ :=
    compl_open_isSurface hS hΛ.1 hOArc hout
  have : CompactSpace ↥(univ \ Λ : Set S) := hX_surf.1
  obtain ⟨m_mob⟩ := nonempty_mob_homeo
  have hMob_surf : IsSurface MobiusBand :=
    isSurface_of_homeo m_mob (isSurface_model 0 1 1).1
  have : CompactSpace MobiusBand := hMob_surf.1
  have : ConnectedSpace (SurfaceModel 0 1 1) := (isSurface_model 0 1 1).2
  have hMob_conn : ConnectedSpace MobiusBand :=
    m_mob.surjective.connectedSpace m_mob.continuous
  have : T2Space (GluedSpace hb_inj) := GluedSpace.t2Space (isClosed_bd MobiusBand) hb_cont hb_inj
  have hbd_mob_oarc : IsOArc (bd MobiusBand) := isOArc_bd_one m_mob
  have hconn' : ConnectedSpace (GluedSpace hb_inj) :=
    @GluedSpace.connectedSpace _ _ hX_conn _ _ hMob_conn _ hbd_mob_oarc.isConnected'.1 _ hb_inj
  let S' := GluedSpace hb_inj
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let e₁ : ↥(univ \ Λ : Set S) ≃ₜ ↥S₁ := hinl_emb.isEmbedding.toHomeomorph
  let e₂ : MobiusBand ≃ₜ ↥S₂ := hinr_emb.isEmbedding.toHomeomorph
  have hS₁ : IsSurface ↥S₁ := isSurface_of_homeo e₁ hX_surf
  have hS₂ : IsSurface ↥S₂ := isSurface_of_homeo e₂ hMob_surf
  have hu : S₁ ∪ S₂ = univ := GluedSpace.range_inl_union_range_inr hb_inj
  have h1 : S₁ ∩ S₂ = Subtype.val '' bd ↥S₁ := by
    rw [← image_bd_homeomorph e₁, image_image]
    change S₁ ∩ S₂ = GluedSpace.inl hb_inj '' bd ↥(univ \ Λ : Set S)
    rw [← hb_range, GluedSpace.range_inl_inter_range_inr hb_inj]
  have h2 : S₁ ∩ S₂ = Subtype.val '' bd ↥S₂ := by
    rw [← image_bd_homeomorph e₂, image_image]
    exact GluedSpace.range_inl_inter_range_inr_eq_inr hb_inj
  have hOb₁ : IsOArc (bd ↥S₁) := by
    rw [← image_bd_homeomorph e₁]
    exact isOArc_image e₁.isEmbedding hOArc_bd
  have hval₁ : IsClosedEmbedding (Subtype.val : ↥S₁ → S') :=
    (isCompact_iff_compactSpace.mpr hS₁.1).isClosed.isClosedEmbedding_subtypeVal
  have hOF : IsOArc (Subtype.val '' bd ↥S₁) := isOArc_image hval₁.isEmbedding hOb₁
  obtain ⟨a₁, b₁, c₁, ⟨e₃⟩⟩ := classification.{w} ↥(univ \ Λ : Set S) hX_surf hX_conn
  obtain ⟨_, f₁, hf₁⟩ := presents_ew a₁ b₁ c₁
  have hc₁ : c₁ = 1 := by
    rw [← ncard_cuffs hf₁, ← ncard_cuffs_congr e₃, cuffs_eq_of_isConnected hOArc_bd.isConnected',
        ncard_singleton]
  subst hc₁
  have hran₁ : range (Subtype.val : ↥S₁ → S') ∪ S₂ = univ := by
    rw [Subtype.range_coe]
    exact hu
  have hm₁ : range (Subtype.val : ↥S₁ → S') ∩ S₂ = Subtype.val '' bd ↥S₁ := by
    rw [Subtype.range_coe]
    exact h1
  have hBb : Subtype.val ⁻¹' (Subtype.val '' bd ↥S₁) ⊆ bd ↥S₂ := fun z hz => by
    have h3 : z.val ∈ Subtype.val '' bd ↥S₂ := by
      rw [← h2, h1]
      exact hz
    obtain ⟨k, hk, he⟩ := h3
    exact Subtype.ext he ▸ hk
  obtain ⟨-, -, ⟨e₅⟩⟩ := glue_model hS₁ (isCuff_of_oArc hOb₁) hS₂ inferInstance hval₁
    hran₁ hm₁ hOF hBb (e₁.symm.trans e₃) (m_mob.trans e₂).symm
  have hS'_surf : IsSurface S' := isSurface_of_homeo e₅.symm (isSurface_model (0 + a₁) (1 + b₁) 0).1
  obtain ⟨_, f_m, hf_m⟩ := presents_ew (0 + a₁) (1 + b₁) 0
  have hcuffs_zero : (cuffs S').ncard = 0 := (ncard_cuffs_congr e₅).trans (ncard_cuffs hf_m)
  have hcuffs_empty : cuffs S' = ∅ := (Set.ncard_eq_zero (cuff_statement.{w} S' hS'_surf).2.1).mp
      hcuffs_zero
  have hb' : bd S' = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    have hmem : connectedComponentIn (bd S') x ∈ cuffs S' := ⟨x, hx, rfl⟩
    rw [hcuffs_empty] at hmem
    exact hmem
  have hS'_closed : IsClosedSurface S' :=
    ⟨hS'_surf.1, hS'_surf.2.1, fun x => by by_contra hx; exact (hb' ▸ hx : x ∈ (∅ : Set S'))⟩
  refine ⟨hS'_closed, hconn', ?_, hS₁, hS₂, hu, h1, h2⟩
  exact ⟨hS_surf, hS'_surf, hb', Λ, S₁, S₂, hΛ, by rw [hbS]; exact disjoint_empty _,
    hu, h1, h2, ⟨e₁⟩, ⟨e₂⟩⟩

end PaperLib.GraphMinor.GM15
