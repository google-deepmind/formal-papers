/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11d
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.AlphaExists
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.PushOff
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6a

/-!
# Graph Minors VII, Section 5 (Part B): (5.5)–(5.7)

This file formalizes (5.5), (5.6), and (5.7) of Robertson and Seymour,
*Graph Minors. VII. Disjoint Paths on a Surface*, J. Combin. Theory Ser. B **45** (1988), 212–254:
- `isSolid_closure_sUnion_regions`: the closure of the union of a collection of regions of a proper
  drawing `G` in a surface `S` is solid (`IsSolid`).
- `theorem_5_5`: (5.5) (page 231, proof on page 254).
- `theorem_5_6`: (5.6) (page 232).
- `theorem_5_7`: (5.7) (page 232).
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM07

open Set Function Topology Filter unitInterval
open PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11

universe u

variable {S : Type u} [TopologicalSpace S]

/-! ## 1. Closed Nice Sets from Unions of Regions and Solidarity -/

/-- On a closed surface `T`, the closure of the union of any collection `ℛ ⊆ Γ.R` of regions of a
drawing `Γ` is `Γ`-nice (`IsGammaNice Γ (closure (⋃₀ ℛ))`). -/
@[nolint unusedArguments] theorem isGammaNice_closure_sUnion_regions [ConnectedSpace S]
    (hS : IsClosedSurface S)
    (Γ : Drawing S) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) :
    IsGammaNice Γ (closure (⋃₀ ℛ)) := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  set Z := closure (⋃₀ ℛ)
  refine isGammaNice_of_sat fun a ha hne => ?_
  rcases ha with (⟨v, _, rfl⟩ | he) | hr
  · obtain ⟨x, rfl : x = v, hxZ⟩ := hne
    exact singleton_subset_iff.mpr hxZ
  · obtain ⟨y, hye, hyZ⟩ := hne
    obtain ⟨W, A₁, A₂, hW, hyW, -, hcov, c₁, c₂, d₁, d₂, h₁, h₂⟩ :=
      exists_edge_sides hS Γ he hye
    obtain ⟨w, hwW, hwR⟩ := mem_closure_iff.mp hyZ W hW hyW
    obtain ⟨r₀, hr₀ℛ, hwr₀⟩ := mem_sUnion.mp hwR
    have hr₀ : r₀ ∈ Γ.R := hℛ hr₀ℛ
    have hwU : w ∉ Γ.U := region_subset hr₀ hwr₀
    have hinc : (a ∩ closure r₀).Nonempty := by
      rcases hcov ⟨hwW, hwU⟩ with hA₁ | hA₂
      · exact ⟨y, hye, closure_mono (subset_region hr₀ c₁ d₁ hA₁ hwr₀) (h₁ ⟨hye, hyW⟩)⟩
      · exact ⟨y, hye, closure_mono (subset_region hr₀ c₂ d₂ hA₂ hwr₀) (h₂ ⟨hye, hyW⟩)⟩
    have he_sub : a ⊆ closure r₀ :=
      edge_subset_closure_of_incident hS he hr₀ hinc
    exact he_sub.trans (closure_mono (subset_sUnion_of_mem hr₀ℛ))
  · obtain ⟨y, hyr, hyZ⟩ := hne
    obtain ⟨w, hwr, hwR⟩ := mem_closure_iff.mp hyZ a (region_isOpen hr) hyr
    obtain ⟨r₀, hr₀ℛ, hwr₀⟩ := mem_sUnion.mp hwR
    have hr₀ : r₀ ∈ Γ.R := hℛ hr₀ℛ
    have h_eq : a = r₀ := region_eq_of_mem hr hr₀ hwr hwr₀
    subst h_eq
    exact (subset_sUnion_of_mem hr₀ℛ).trans subset_closure

/-- Adding boundary cuff drawings to a proper drawing `G` in `S` yields a drawing `G_bd : Drawing S`
with `G_bd.U = G.U ∪ bd S` and `G_bd.V ⊆ G.V ∪ bd S` such that `G.V ⊆ G_bd.V`. -/
theorem exists_drawing_union_bd (hS : IsSurface S) (G : Drawing S) (hG : G.IsProper) :
    ∃ G_bd : Drawing S, G_bd.U = G.U ∪ bd S ∧ G.V ⊆ G_bd.V ∧ G_bd.V ⊆ G.V ∪ bd S := by
  classical
  have : T2Space S := hS.2.1
  have hcuffs := cuff_statement.{u} S hS
  have hfin_cuffs : (cuffs S).Finite := hcuffs.2.1
  have key : ∀ L : Finset (Set S), (∀ C ∈ L, C ∈ cuffs S) →
      ∃ D : Drawing S, D.U = G.U ∪ ⋃ C ∈ L, C ∧ G.V ⊆ D.V ∧ D.V ⊆ G.V ∪ ⋃ C ∈ L, C := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨G, by simp, Subset.rfl, by simp⟩
    | insert C L hCL ih =>
      intro hL
      obtain ⟨D₀, hD₀U, hGV_D₀, hD₀V⟩ := ih fun C' hC' => hL C' (Finset.mem_insert_of_mem hC')
      have hC_cuff : C ∈ cuffs S := hL C (Finset.mem_insert_self C L)
      have hC_oarc : IsOArc C := hcuffs.2.2 C hC_cuff
      obtain ⟨c₀, hc₀⟩ := isOArc_nonempty hC_oarc
      let A : Set S := insert c₀ (G.V ∩ C)
      have hA_fin : A.Finite := (G.finite_V.inter_of_left C).insert c₀
      have hA_ne : A.Nonempty := insert_nonempty c₀ (G.V ∩ C)
      have hA_sub : A ⊆ C := insert_subset hc₀ inter_subset_right
      obtain ⟨D_C, hDC_U, hDC_V⟩ := exists_drawing_on_oArc hC_oarc hA_fin hA_ne hA_sub
      have hmeet : D₀.U ∩ D_C.U ⊆ D₀.V ∩ D_C.V := by
        rw [hD₀U, hDC_U, hDC_V]
        rintro x ⟨hxG | hxL, hxC⟩
        · have hxbd : x ∈ bd S := cuff_subset_bd hC_cuff hxC
          have hxV : x ∈ G.V := hG ⟨hxbd, hxG⟩
          exact ⟨hGV_D₀ hxV, mem_insert_of_mem c₀ ⟨hxV, hxC⟩⟩
        · obtain ⟨C', hC'L, hxC'⟩ := mem_iUnion₂.mp hxL
          have hC'_cuff : C' ∈ cuffs S := hL C' (Finset.mem_insert_of_mem hC'L)
          have hCC' : C' = C := by
            obtain ⟨y, hy, rfl⟩ := hC'_cuff
            obtain ⟨z, hz, rfl⟩ := hC_cuff
            have h1 := connectedComponentIn_eq hxC'
            have h2 := connectedComponentIn_eq hxC
            exact h1.trans h2.symm
          exact False.elim (hCL (hCC' ▸ hC'L))
      refine ⟨D₀.glue D_C hmeet, ?_, ?_, ?_⟩
      · change D₀.U ∪ D_C.U = _
        rw [hD₀U, hDC_U]
        ext x
        simp only [mem_union, mem_iUnion, Finset.mem_insert, exists_prop]
        constructor
        · rintro ((h | ⟨C', hC', hx⟩) | hx)
          · exact Or.inl h
          · exact Or.inr ⟨C', Or.inr hC', hx⟩
          · exact Or.inr ⟨C, Or.inl rfl, hx⟩
        · rintro (h | ⟨C', rfl | hC', hx⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr hx
          · exact Or.inl (Or.inr ⟨C', hC', hx⟩)
      · exact hGV_D₀.trans subset_union_left
      · change D₀.V ∪ D_C.V ⊆ _
        rw [hDC_V]
        rintro x (hxD₀ | rfl | ⟨hxV, hxC⟩)
        · rcases hD₀V hxD₀ with hxV | hxL
          · exact Or.inl hxV
          · obtain ⟨C', hC'L, hxC'⟩ := mem_iUnion₂.mp hxL
            exact Or.inr (mem_iUnion₂.mpr ⟨C', Finset.mem_insert_of_mem hC'L, hxC'⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨C, Finset.mem_insert_self C L, hc₀⟩)
        · exact Or.inl hxV
  obtain ⟨D, hDU, hGV, hDV⟩ := key hfin_cuffs.toFinset fun C hC => hfin_cuffs.mem_toFinset.mp hC
  have h_cuffs_eq_bd : (⋃ C ∈ hfin_cuffs.toFinset, C) = bd S := by
    ext x
    simp only [mem_iUnion, Finite.mem_toFinset]
    constructor
    · rintro ⟨C, hC, hxC⟩
      exact cuff_subset_bd hC hxC
    · intro hx
      exact ⟨connectedComponentIn (bd S) x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  rw [h_cuffs_eq_bd] at hDU hDV
  exact ⟨D, hDU, hGV, hDV⟩

/-- Pullback of `IsSolid` along a closed embedding `j : S → T`. -/
theorem isSolid_of_isClosedEmbedding [T2Space S] {T : Type u} [TopologicalSpace T]
    {j : S → T} (hj : IsClosedEmbedding j) {Z : Set S} (hZ : IsSolid (j '' Z)) :
    IsSolid Z := by
  refine ⟨fun z hz U hU hzU => ?_, ?_⟩
  · obtain ⟨U_T, hU_T_open, rfl⟩ := hj.isInducing.isOpen_iff.mp hU
    obtain ⟨V_T, hVT_sub, hjz_VT, hVT_open, h_arc⟩ :=
      hZ.1 (j z) ⟨z, hz, rfl⟩ U_T hU_T_open hzU
    refine ⟨j ⁻¹' V_T, preimage_mono hVT_sub, hjz_VT, hVT_open.preimage hj.continuous, ?_⟩
    intro a ha b hb hab
    have hja : j a ∈ j '' Z ∩ V_T := ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    have hjb : j b ∈ j '' Z ∩ V_T := ⟨⟨b, hb.1, rfl⟩, hb.2⟩
    obtain ⟨F_T, hFT_sub, hFT_line⟩ := h_arc (j a) hja (j b) hjb (hj.injective.ne hab)
    have hFT_range : F_T ⊆ range j := fun y hy => by
      obtain ⟨w, _, rfl⟩ := (hFT_sub hy).1
      exact ⟨w, rfl⟩
    obtain ⟨a', b', ha', hb', h_line⟩ := hFT_line.pull hj.isEmbedding hFT_range
    obtain rfl : a' = a := hj.injective ha'
    obtain rfl : b' = b := hj.injective hb'
    refine ⟨j ⁻¹' F_T, fun x hx => ?_, h_line⟩
    obtain ⟨⟨w, hwZ, hjw⟩, hxVT⟩ := hFT_sub hx
    obtain rfl : w = x := hj.injective hjw
    exact ⟨hwZ, hxVT⟩
  · have h_pre : Z = j ⁻¹' (j '' Z) := (preimage_image_eq Z hj.injective).symm
    rw [h_pre]
    exact hZ.2.preimage hj.continuous

/-- Embed a surface `S` with a proper drawing `G` into a closed surface `T` with a drawing
`Γ : Drawing T` such that for any `ℛ ⊆ G.R` and `Z = closure (⋃₀ ℛ)`, `j '' Z = closure (⋃₀ ℛ_T)`
for a subset `ℛ_T ⊆ Γ.R`. -/
theorem exists_capped_drawing [ConnectedSpace S] (hS : IsSurface S) (G : Drawing S)
    (hG : G.IsProper) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (j : S → T) (K : Set T) (Γ : Drawing T),
      IsClosedSurface T ∧ ConnectedSpace T ∧ IsClosedEmbedding j ∧ IsClosed K ∧
      range j ∪ K = univ ∧ range j ∩ K = j '' bd S ∧
      Γ.U = j '' (G.U ∪ bd S) ∧ j '' G.V ⊆ Γ.V ∧ Γ.V ⊆ j '' (G.V ∪ bd S) ∧
      ∀ ℛ : Set (Set S), ℛ ⊆ G.R →
        ∃ ℛ_T : Set (Set T), ℛ_T ⊆ Γ.R ∧ j '' closure (⋃₀ ℛ) = closure (⋃₀ ℛ_T) ∧
          ⋃₀ ℛ_T = j '' (⋃₀ ℛ \ bd S) := by
  obtain ⟨T, topT, j, K, hT, hj, hK, hunion, hinter, hconnT⟩ := exists_capAll S hS
  have hT_conn : ConnectedSpace T := hconnT inferInstance
  have : T2Space S := hS.2.1
  have : CompactSpace S := hS.1
  have : T2Space T := hT.2.1
  obtain ⟨G_bd, hGbd_U, hGV_Gbd, hGbd_V⟩ := exists_drawing_union_bd hS G hG
  obtain ⟨Γ, hΓ_U, hΓ_V, -, -⟩ :=
    exists_transport G_bd hj.continuous hj.injective.injOn
  rw [hGbd_U] at hΓ_U
  refine ⟨T, topT, j, K, Γ, hT, hT_conn, hj, hK, hunion, hinter, hΓ_U,
    (image_mono hGV_Gbd).trans (le_of_eq hΓ_V.symm),
    (le_of_eq hΓ_V).trans (image_mono hGbd_V), ?_⟩
  intro ℛ hℛ
  have h_open_S_int : IsOpen (j '' (bd S)ᶜ) := by
    have heq : j '' (bd S)ᶜ = Kᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ hyK
        have : j x ∈ range j ∩ K := ⟨⟨x, rfl⟩, hyK⟩
        rw [hinter] at this
        obtain ⟨x', hx', hjx⟩ := this
        exact hx (hj.injective hjx ▸ hx')
      · intro hyK
        have : y ∈ range j ∪ K := hunion.symm ▸ mem_univ y
        rcases this with ⟨x, rfl⟩ | hyK'
        · refine ⟨x, fun hxbd => hyK ?_, rfl⟩
          have : j x ∈ range j ∩ K := hinter ▸ ⟨x, hxbd, rfl⟩
          exact this.2
        · exact False.elim (hyK hyK')
    rw [heq]
    exact hK.isOpen_compl
  set ℛ_T : Set (Set T) := {R' ∈ Γ.R | R' ⊆ j '' (⋃₀ ℛ \ bd S)}
  have h_sUnion_eq : ⋃₀ ℛ_T = j '' (⋃₀ ℛ \ bd S) := by
    apply Subset.antisymm
    · exact sUnion_subset fun R' hR' => hR'.2
    · rintro _ ⟨x, ⟨hxℛ, hxbd⟩, rfl⟩
      obtain ⟨r, hrℛ, hxr⟩ := mem_sUnion.mp hxℛ
      have hr : r ∈ G.R := hℛ hrℛ
      have hjx_notU : j x ∉ Γ.U := by
        rw [hΓ_U]
        rintro ⟨x', hx'U | hx'bd, hjx⟩
        · have hxx' : x = x' := hj.injective hjx.symm
          exact region_subset hr hxr (hxx' ▸ hx'U)
        · have hxx' : x = x' := hj.injective hjx.symm
          exact hxbd (hxx' ▸ hx'bd)
      obtain ⟨R', hR'Γ, hjxR'⟩ := exists_region_of_notMem hjx_notU
      refine mem_sUnion.mpr ⟨R', ⟨hR'Γ, ?_⟩, hjxR'⟩
      have h_sub_range : R' ⊆ j '' (univ \ (G.U ∪ bd S)) := by
        intro y hy
        have hy_notU : y ∉ Γ.U := region_subset hR'Γ hy
        have hy_notK : y ∉ K := by
          have h_disj : Disjoint R' K := by
            by_contra hnot
            obtain ⟨z, hzR', hzK⟩ := not_disjoint_iff.mp hnot
            have hR'_pre : IsPreconnected R' := region_isPreconnected hR'Γ
            have h1 : R' ⊆ j '' (bd S)ᶜ ∪ (range j)ᶜ := by
              intro w hw
              by_cases hw_range : w ∈ range j
              · obtain ⟨x_w, hw_eq⟩ := hw_range
                left
                refine ⟨x_w, fun hx_bd => region_subset hR'Γ hw ?_, hw_eq⟩
                rw [hΓ_U]
                exact ⟨x_w, Or.inr hx_bd, hw_eq⟩
              · exact Or.inr hw_range
            have h_open1 : IsOpen (j '' (bd S)ᶜ) := h_open_S_int
            have h_open2 : IsOpen (range j)ᶜ := hj.isClosed_range.isOpen_compl
            have h_disj12 : Disjoint (j '' (bd S)ᶜ) (range j)ᶜ :=
              disjoint_left.mpr fun w ⟨x_w, _, hw_eq⟩ hw_c => hw_c ⟨x_w, hw_eq⟩
            have h_sub1 := hR'_pre.subset_left_of_subset_union h_open1 h_open2 h_disj12 h1
              ⟨j x, hjxR', ⟨x, hxbd, rfl⟩⟩
            obtain ⟨x_z, hx_z_bd, hxz_eq⟩ := h_sub1 hzR'
            have : j x_z ∈ range j ∩ K := ⟨⟨x_z, rfl⟩, hxz_eq.symm ▸ hzK⟩
            rw [hinter] at this
            obtain ⟨x', hx'bd, hjx'⟩ := this
            exact hx_z_bd (hj.injective hjx' ▸ hx'bd)
          exact disjoint_left.mp h_disj hy
        have hy_range : y ∈ range j := by
          have : y ∈ range j ∪ K := hunion.symm ▸ mem_univ y
          exact this.resolve_right hy_notK
        obtain ⟨x_y, rfl⟩ := hy_range
        refine ⟨x_y, ⟨mem_univ _, fun h_in => hy_notU ?_⟩, rfl⟩
        rw [hΓ_U]
        exact ⟨x_y, h_in, rfl⟩
      intro y hyR'
      obtain ⟨x_y, ⟨_, hx_y_not⟩, rfl⟩ := h_sub_range hyR'
      have hx_y_bd : x_y ∉ bd S := fun h => hx_y_not (Or.inr h)
      have h_pre : IsPreconnected (j ⁻¹' R') := by
        let h_homeo := hj.toHomeomorph
        have h_eq : j ⁻¹' R' = h_homeo.symm '' (Subtype.val ⁻¹' R' : Set (range j)) := by
          ext w
          constructor
          · intro hw
            exact ⟨⟨j w, ⟨w, rfl⟩⟩, hw, by simp [h_homeo]⟩
          · rintro ⟨⟨_, ⟨w', rfl⟩⟩, hw', rfl⟩
            simpa [h_homeo] using hw'
        have h_sub_eq : (Subtype.val ⁻¹' R' : Set (range j)) =
            (fun z : R' =>
              (⟨z.val, let ⟨w, _, hw⟩ := h_sub_range z.property; ⟨w, hw⟩⟩ : range j)) ''
              univ := by
          ext ⟨z, hz_range⟩
          constructor
          · intro hzR'
            exact ⟨⟨z, hzR'⟩, mem_univ _, rfl⟩
          · rintro ⟨⟨z', hz'R'⟩, _, h_eq'⟩
            obtain rfl : z' = z := congrArg Subtype.val h_eq'
            exact hz'R'
        rw [h_eq, h_sub_eq, ← image_comp]
        have : PreconnectedSpace R' := isPreconnected_iff_preconnectedSpace.mp
            (region_isPreconnected hR'Γ)
        refine isPreconnected_univ.image _ ?_
        exact (h_homeo.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal _)).continuousOn
      have h_sub_compl : j ⁻¹' R' ⊆ G.Uᶜ := fun w hw hwU =>
        region_subset hR'Γ hw (by rw [hΓ_U]; exact ⟨w, Or.inl hwU, rfl⟩)
      have hx_y_r : x_y ∈ r :=
        subset_region hr h_pre (disjoint_left.mpr h_sub_compl) hjxR' hxr hyR'
      exact ⟨x_y, ⟨mem_sUnion.mpr ⟨r, hrℛ, hx_y_r⟩, hx_y_bd⟩, rfl⟩
  refine ⟨ℛ_T, fun R' hR' => hR'.1, ?_, h_sUnion_eq⟩
  rw [h_sUnion_eq, hj.closure_image_eq (⋃₀ ℛ \ bd S)]
  congr 1
  have : LocallyConnectedSpace S := hS.locallyConnected
  apply Subset.antisymm
  · refine closure_minimal (fun x hx => ?_) isClosed_closure
    obtain ⟨r, hrℛ, hxr⟩ := mem_sUnion.mp hx
    have hr_open : IsOpen r := region_isOpen (hℛ hrℛ)
    rw [mem_closure_iff]
    intro V hV hxV
    have hx_cl : x ∈ closure (bd S)ᶜ := mem_closure_compl_bd (hS.2.2 x)
    obtain ⟨w, ⟨hwV, hwr⟩, hw_not_bd⟩ := mem_closure_iff.mp hx_cl (V ∩ r) (hV.inter hr_open)
        ⟨hxV, hxr⟩
    exact ⟨w, hwV, mem_sUnion.mpr ⟨r, hrℛ, hwr⟩, hw_not_bd⟩
  · exact closure_mono sdiff_subset

/-- If `G` is a proper drawing in a connected surface `S` and `ℛ ⊆ G.R` is a set of regions of `G`,
then `closure (⋃₀ ℛ)` is solid (`IsSolid (closure (⋃₀ ℛ))`). -/
theorem isSolid_closure_sUnion_regions [ConnectedSpace S] (hS : IsSurface S) (G : Drawing S)
    (hG : G.IsProper) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ G.R) :
    IsSolid (closure (⋃₀ ℛ)) := by
  obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, -, -, -, -, -, -, hℛ_map⟩ :=
    exists_capped_drawing hS G hG
  have : T2Space S := hS.2.1
  have : T2Space T := hT.2.1
  obtain ⟨ℛ_T, hℛ_T, h_cl_eq, -⟩ := hℛ_map ℛ hℛ
  have hZn : IsGammaNice Γ (closure (⋃₀ ℛ_T)) :=
    isGammaNice_closure_sUnion_regions hT Γ hℛ_T
  have hSolid_T : IsSolid (j '' closure (⋃₀ ℛ)) := by
    rw [h_cl_eq]
    exact isSolid_of_nice hT isClosed_closure hZn
  exact isSolid_of_isClosedEmbedding hj hSolid_T

/-! ## 2. Proof of (5.5) (pages 231, 254) -/

/-- An open set `O` is *good in `closure (⋃₀ ℛ)`* for a drawing `Γ` if `O ∩ closure (⋃₀ ℛ)` is
contained in a simply connected subset `K ⊆ closure (⋃₀ ℛ)` and any two points
`x, y ∈ O ∩ ⋃₀ ℛ` are joined in `closure (⋃₀ ℛ)` by a path `p` in `K` and a homotopic path `q`
in `(Γ.U \ Γ.V)ᶜ`. -/
def GoodOpenIn (Γ : Drawing S) (ℛ : Set (Set S)) (O : Set S) : Prop :=
  let Z := closure (⋃₀ ℛ)
  IsOpen O ∧ ∃ K : Set S, IsSimplyConnectedSet K ∧ K ⊆ Z ∧ O ∩ Z ⊆ K ∧
    ∀ x (hx : x ∈ O ∩ ⋃₀ ℛ) y (hy : y ∈ O ∩ ⋃₀ ℛ),
      ∃ (p q : Path (⟨x, subset_closure hx.2⟩ : Z) ⟨y, subset_closure hy.2⟩),
        (∀ u, (p u).val ∈ K) ∧ (∀ u, (q u).val ∈ (Γ.U \ Γ.V)ᶜ) ∧ p.Homotopic q

theorem goodOpenIn_of_joinedIn (Γ : Drawing S) (ℛ : Set (Set S)) {O K : Set S}
    (hO : IsOpen O) (hK : IsSimplyConnectedSet K) (hKZ : K ⊆ closure (⋃₀ ℛ))
    (hOK : O ∩ closure (⋃₀ ℛ) ⊆ K)
    (hjoin : ∀ x ∈ O ∩ ⋃₀ ℛ, ∀ y ∈ O ∩ ⋃₀ ℛ, JoinedIn (K ∩ (Γ.U \ Γ.V)ᶜ) x y) :
    GoodOpenIn Γ ℛ O := by
  refine ⟨hO, K, hK, hKZ, hOK, fun x hx y hy => ?_⟩
  obtain ⟨p₀, hp₀⟩ := hjoin x hx y hy
  let p : Path (⟨x, subset_closure hx.2⟩ : closure (⋃₀ ℛ)) ⟨y, subset_closure hy.2⟩ :=
    pathCod p₀ (subset_closure hx.2) (subset_closure hy.2) fun u => hKZ (hp₀ u).1
  exact ⟨p, p, fun u => (hp₀ u).1, fun u => (hp₀ u).2, Path.Homotopic.refl p⟩

theorem sub_path_trans_mem {Z A : Set S} {a b c : Z} {p : Path a b} {q : Path b c}
    (hp : ∀ u, (p u).val ∈ A) (hq : ∀ u, (q u).val ∈ A) (u : I) : ((p.trans q) u).val ∈ A := by
  have : (p.trans q) u ∈ range p ∪ range q := Path.trans_range p q ▸ mem_range_self u
  rcases this with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact hv ▸ hp v
  · exact hv ▸ hq v

theorem sub_path_symm_mem {Z A : Set S} {a b : Z} {p : Path a b}
    (hp : ∀ u, (p u).val ∈ A) (u : I) : (p.symm u).val ∈ A := by
  rw [Path.symm_apply]
  exact hp _

/-- Case 1: Every point `z ∈ closure (⋃₀ ℛ) \ Γ.U` has a `GoodOpenIn` neighborhood. -/
theorem exists_goodOpenIn_of_notMem_U [ConnectedSpace S] (hS : IsClosedSurface S)
    (Γ : Drawing S) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) {z : S}
    (hzZ : z ∈ closure (⋃₀ ℛ)) (hzU : z ∉ Γ.U) :
    ∃ O : Set S, z ∈ O ∧ GoodOpenIn Γ ℛ O := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hZn : IsGammaNice Γ (closure (⋃₀ ℛ)) := isGammaNice_closure_sUnion_regions hS Γ hℛ
  obtain ⟨r, hr, hzr⟩ := exists_region_of_notMem hzU
  have hrZ : r ⊆ closure (⋃₀ ℛ) := nice_region hZn hr ⟨z, hzr, hzZ⟩
  obtain ⟨D, D', hD, hD', hzD', hD'D, hDr, -⟩ :=
    exists_closedDisc_nbhd hS (region_isOpen hr) hzr
  refine ⟨D', hzD', goodOpenIn_of_joinedIn Γ ℛ hD' hD.isSimplyConnectedSet
    (hDr.trans hrZ) (inter_subset_left.trans hD'D) fun x hx y hy => ?_⟩
  refine (hD.isPathConnected.joinedIn x (hD'D hx.1) y (hD'D hy.1)).mono fun w hw => ?_
  exact ⟨hw, fun h => region_subset hr (hDr hw) h.1⟩

/-- Case 2a: A polar chart at `z ∈ Γ.V ∩ closure (⋃₀ ℛ)` gives a `GoodOpenIn` neighborhood. -/
theorem exists_goodOpenIn_of_isPolar [ConnectedSpace S] (hS : IsClosedSurface S)
    {Γ : Drawing S} {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) {z : S}
    (hzV : z ∈ Γ.V) (hzZ : z ∈ closure (⋃₀ ℛ)) {Φ : C(ClosedUnitDisc, S)}
    (hp : IsPolar Γ z Φ) :
    ∃ O : Set S, z ∈ O ∧ GoodOpenIn Γ ℛ O := by
  have : T2Space S := hS.2.1
  have hZn : IsGammaNice Γ (closure (⋃₀ ℛ)) := isGammaNice_closure_sUnion_regions hS Γ hℛ
  set Z := closure (⋃₀ ℛ)
  let T₀ : Set ClosedUnitDisc := Φ ⁻¹' Z
  have hT₀_star : ∀ x ∈ T₀, ∀ c : I, discScale c x ∈ T₀ :=
    fun x hx c => hp.star isClosed_closure hZn hx c
  have hcT₀ : polarCentre ∈ T₀ := by
    change Φ polarCentre ∈ Z
    rw [hp.centre]
    exact hzZ
  have hK_sc : IsSimplyConnectedSet (Φ '' T₀) :=
    isSimplyConnected_star hp.inj hT₀_star ⟨polarCentre, hcT₀⟩
  have hKZ : Φ '' T₀ ⊆ Z := by rintro _ ⟨x, hx, rfl⟩; exact hx
  have hOK : interior (range Φ) ∩ Z ⊆ Φ '' T₀ := by
    rintro y ⟨hy_int, hyZ⟩
    obtain ⟨x, rfl⟩ := interior_subset hy_int
    exact ⟨x, hyZ, rfl⟩
  refine ⟨interior (range Φ), hp.nhd,
    goodOpenIn_of_joinedIn Γ ℛ isOpen_interior hK_sc hKZ hOK fun x hx y hy => ?_⟩
  have hray_join : ∀ w ∈ interior (range Φ) ∩ ⋃₀ ℛ,
      JoinedIn (Φ '' T₀ ∩ (Γ.U \ Γ.V)ᶜ) z w := by
    intro w ⟨hw_int, hwℛ⟩
    obtain ⟨r₀, hr₀ℛ, hwr₀⟩ := mem_sUnion.mp hwℛ
    have hwU : w ∉ Γ.U := region_subset (hℛ hr₀ℛ) hwr₀
    obtain ⟨u, rfl⟩ := interior_subset hw_int
    have huT₀ : u ∈ T₀ := subset_closure hwℛ
    have huc : u ≠ polarCentre := by
      rintro rfl
      exact hwU (hp.centre.symm ▸ Γ.V_subset_U hzV)
    have hcont : Continuous fun t : I => Φ (discScale t u) :=
      (Φ.continuous.comp continuous_discScale).comp (Continuous.prodMk continuous_id
          continuous_const)
    refine ⟨⟨⟨fun t => Φ (discScale t u), hcont⟩, by simp [discScale_zero, hp.centre],
      by simp [discScale_one]⟩, fun t => ⟨⟨discScale t u, hT₀_star u huT₀ t, rfl⟩, ?_⟩⟩
    change Φ (discScale t u) ∈ (Γ.U \ Γ.V)ᶜ
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with h0 | h0
    · have ht0 : t = 0 := Subtype.ext h0.symm
      rw [ht0, discScale_zero, hp.centre]
      exact fun h => h.2 hzV
    · obtain ⟨a, ha, h1, h2⟩ := hp.ray u huc t h0
      intro hU_diff
      rcases ha with (⟨v, hv, rfl⟩ | he) | hr
      · exact hwU (h1.symm ▸ Γ.V_subset_U hv)
      · exact hwU (he.2.1 h1).1
      · exact region_subset hr h2 hU_diff.1
  exact (hray_join x hx).symm.trans (hray_join y hy)

/-- Case 2: Every vertex `z ∈ Γ.V ∩ closure (⋃₀ ℛ)` has a `GoodOpenIn` neighborhood. -/
theorem exists_goodOpenIn_of_mem_V [ConnectedSpace S] (hS : IsClosedSurface S)
    (Γ : Drawing S) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) {z : S}
    (hzV : z ∈ Γ.V) (hzZ : z ∈ closure (⋃₀ ℛ)) :
    ∃ O : Set S, z ∈ O ∧ GoodOpenIn Γ ℛ O := by
  classical
  have : T2Space S := hS.2.1
  have : Nonempty S := ⟨z⟩
  have : LocallyPathConnectedSpace S := IsClosedSurface.locallyPathConnectedSpace hS
  obtain ⟨γ, hγ⟩ := exists_edgePar Γ
  by_cases h2 : 2 ≤ Nat.card (halfEdges Γ γ z)
  · obtain ⟨Φ, hΦ⟩ := exists_isPolar_of_sectors hS hγ hzV h2
    exact exists_goodOpenIn_of_isPolar hS hℛ hzV hzZ hΦ
  · have hfinℛ : ℛ.Finite := (finite_R hS Γ).subset hℛ
    have hz_biUnion : z ∈ ⋃ r ∈ ℛ, closure r := by
      have h_eq : closure (⋃₀ ℛ) = ⋃ r ∈ ℛ, closure r := by
        rw [sUnion_eq_biUnion, hfinℛ.closure_biUnion]
      rwa [← h_eq]
    obtain ⟨r₀, hr₀ℛ, hzr₀⟩ := mem_iUnion₂.mp hz_biUnion
    have hr₀ : r₀ ∈ Γ.R := hℛ hr₀ℛ
    obtain ⟨W_r, hW_r, hzW_r, hW_r_sub⟩ := exists_nbhd_of_few hS hγ hzV h2 hr₀ hzr₀
    have hW_r_Z : W_r ⊆ closure (⋃₀ ℛ) :=
      hW_r_sub.trans (closure_mono (subset_sUnion_of_mem hr₀ℛ))
    have hfinH : Finite (halfEdges Γ γ z) := (finite_halfEdges Γ γ z).to_subtype
    have hss : Subsingleton (halfEdges Γ γ z) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    rcases isEmpty_or_nonempty (halfEdges Γ γ z) with h0 | ⟨⟨⟨e, b⟩, he, hb⟩⟩
    · have hno : ∀ g ∈ Γ.E, z ∉ closure g := by
        intro g hg hzg
        obtain ⟨b, hb⟩ := exists_end_eq hγ hg hzV hzg
        exact h0.false ⟨(g, b), hg, hb⟩
      let T : Set S := (Γ.V \ {z}) ∪ ⋃ g ∈ Γ.E, closure g
      have hT : IsClosed T := (Γ.finite_V.subset sdiff_subset).isClosed.union
        (Γ.finite_edges.isClosed_biUnion fun _ _ => isClosed_closure)
      have hzT : z ∉ T := by
        rintro (h | h)
        · exact h.2 rfl
        · obtain ⟨g, hg, hzg⟩ := mem_iUnion₂.mp h
          exact hno g hg hzg
      obtain ⟨D, D', hD, hD', hzD', hD'D, hDT, -⟩ :=
        exists_closedDisc_nbhd hS (hW_r.inter hT.isOpen_compl) ⟨hzW_r, hzT⟩
      have hDZ : D ⊆ closure (⋃₀ ℛ) := fun w hw => hW_r_Z (hDT hw).1
      refine ⟨D', hzD', goodOpenIn_of_joinedIn Γ ℛ hD' hD.isSimplyConnectedSet hDZ
        (inter_subset_left.trans hD'D) fun x hx y hy => ?_⟩
      refine (hD.isPathConnected.joinedIn x (hD'D hx.1) y (hD'D hy.1)).mono fun w hw => ⟨hw, ?_⟩
      rintro ⟨hwU, hwV⟩
      obtain ⟨g, hg, hwg⟩ := Γ.exists_edge_of_mem hwU hwV
      exact (hDT hw).2 (Or.inr (mem_iUnion₂.mpr ⟨g, hg, subset_closure hwg⟩))
    · have hleaf : ∀ f ∈ Γ.E, f ≠ e → z ∉ closure f := by
        intro f hf hfe hzf
        obtain ⟨b', hb'⟩ := exists_end_eq hγ hf hzV hzf
        have := congrArg (fun k : halfEdges Γ γ z => k.val.1)
          (hss.elim ⟨(f, b'), hf, hb'⟩ ⟨(e, b), he, hb⟩)
        exact hfe this
      have hzcl : z ∈ closure e := by
        have := end_mem_closure hγ he b
        rwa [hb] at this
      have hnot_loop : ∃ u : S, u ≠ z ∧ closure e ∩ Γ.V = {u, z} ∧ IsLineWithEnds (closure e) u z :=
          by
        rcases Γ.edge_cond e he with ⟨u, v, huv, hcap, hl⟩ | ⟨u, hu, -⟩
        · have hz_uv : z = u ∨ z = v := by
            have : z ∈ closure e ∩ Γ.V := ⟨hzcl, hzV⟩
            rwa [hcap, mem_insert_iff, mem_singleton_iff] at this
          rcases hz_uv with rfl | rfl
          · exact ⟨v, huv.symm, by rw [pair_comm]; exact hcap, hl.symm⟩
          · exact ⟨u, huv, hcap, hl⟩
        · exfalso
          have hend : ∀ c, γ e (endOf c) = z := by
            intro c
            have h₁ : γ e (endOf c) ∈ closure e ∩ Γ.V := by
              refine ⟨end_mem_closure hγ he c, ?_⟩
              cases c
              · exact hγ.zero e he
              · exact hγ.one e he
            have h₂ : z ∈ closure e ∩ Γ.V := ⟨hzcl, hzV⟩
            rw [hu] at h₁ h₂
            exact h₁.trans h₂.symm
          have := congrArg (fun k : halfEdges Γ γ z => k.val.2)
            (hss.elim ⟨(e, true), he, hend true⟩ ⟨(e, false), he, hend false⟩)
          simp at this
      obtain ⟨u, huz, hcap, hL⟩ := hnot_loop
      obtain ⟨D, D', hD, hD', hzD', hD'D, hDW_r, -⟩ :=
        exists_closedDisc_nbhd hS hW_r hzW_r
      have hDZ : D ⊆ closure (⋃₀ ℛ) := hDW_r.trans hW_r_Z
      obtain ⟨Z_leaf, hZ_leaf, hzZ_leaf, hZ_conn⟩ :=
        exists_leaf_nbhd hS Γ he huz hcap hL hleaf hD' hzD'
      refine ⟨Z_leaf ∩ D', ⟨hzZ_leaf, hzD'⟩,
        goodOpenIn_of_joinedIn Γ ℛ (hZ_leaf.inter hD') hD.isSimplyConnectedSet hDZ
          ((inter_subset_left.trans inter_subset_right).trans hD'D)
          fun x hx y hy => ?_⟩
      have hxU : x ∉ Γ.U := by
        obtain ⟨r, hrℛ, hxr⟩ := mem_sUnion.mp hx.2
        exact region_subset (hℛ hrℛ) hxr
      have hyU : y ∉ Γ.U := by
        obtain ⟨r, hrℛ, hyr⟩ := mem_sUnion.mp hy.2
        exact region_subset (hℛ hrℛ) hyr
      obtain ⟨A, hA_conn, hA_disj, hxA, hyA, hAD'⟩ :=
        hZ_conn x hx.1.1 hxU y hy.1.1 hyU
      have hAU : A ⊆ D' \ Γ.U := fun w hw => ⟨hAD' hw, disjoint_left.mp hA_disj hw⟩
      have hj := joinedIn_of_isOpen_of_isPreconnected (hD'.sdiff Γ.isClosed_U) hA_conn hAU hxA hyA
      exact hj.mono fun w ⟨hwD', hwU⟩ => ⟨hD'D hwD', fun h => hwU h.1⟩

/-- In an edge chart `c : IsEdgeChart Γ γ t₀ M a b` at `γ t₀ ∈ e ∩ closure (⋃₀ ℛ)`, the intersection
`c.disc ∩ closure (⋃₀ ℛ)` is simply connected (`IsSimplyConnectedSet`). -/
theorem IsEdgeChart.isSimplyConnectedSet_inter_closure_regions [ConnectedSpace S]
    (hS : IsClosedSurface S) {Γ : Drawing S} {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R)
    {e : Set S} (he : e ∈ Γ.E) {γ : I → S} (hγ : Continuous γ) (hγe : γ '' Ioo 0 1 = e)
    {t₀ a b : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) {M : ℂ → S}
    (c : IsEdgeChart Γ γ t₀ M a b) (hzZ : γ t₀ ∈ closure (⋃₀ ℛ)) :
    IsSimplyConnectedSet (c.disc ∩ closure (⋃₀ ℛ)) := by
  have : T2Space S := hS.2.1
  have hZn : IsGammaNice Γ (closure (⋃₀ ℛ)) := isGammaNice_closure_sUnion_regions hS Γ hℛ
  have heZ : e ⊆ closure (⋃₀ ℛ) :=
    nice_edge hZn he ⟨γ t₀, hγe ▸ mem_image_of_mem γ ht₀, hzZ⟩
  have hcl_eZ : closure e ⊆ closure (⋃₀ ℛ) := closure_minimal heZ isClosed_closure
  set Z := closure (⋃₀ ℛ)
  let B := Metric.closedBall (0 : ℂ) 1
  let c₀ : B := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let scale : I → B → B := fun s w =>
    ⟨(s : ℝ) • w.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (unitInterval.nonneg s)]
      have hw1 : ‖w.val‖ ≤ 1 := by
        have h := w.property
        rwa [Metric.mem_closedBall, dist_zero_right] at h
      nlinarith [unitInterval.nonneg s, unitInterval.le_one s, norm_nonneg w.val]⟩
  have hscale_cont : Continuous fun p : I × B => scale p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp continuous_fst).smul
        (continuous_subtypeVal.comp continuous_snd)
  have hscale_zero : ∀ w : B, scale 0 w = c₀ := fun w => Subtype.ext (by simp [scale, c₀])
  have hscale_one : ∀ w : B, scale 1 w = w := fun w => Subtype.ext (by simp [scale])
  let Φ : C(B, S) :=
    ⟨fun w => M w.val, c.cont.comp_continuous continuous_subtypeVal fun w => w.property⟩
  have hΦ_inj : Function.Injective Φ := fun u v h => Subtype.ext (c.inj u.property v.property h)
  let T₀ : Set B := Φ ⁻¹' Z
  have hcT₀ : c₀ ∈ T₀ := by
    change M 0 ∈ Z
    rw [c.zero]
    exact hzZ
  have hT₀_star : ∀ w ∈ T₀, ∀ s : I, scale s w ∈ T₀ := by
    intro w hwZ s
    rcases eq_or_lt_of_le (unitInterval.nonneg s) with h0 | hs_pos
    · have hs0 : s = 0 := Subtype.ext h0.symm
      rw [hs0, hscale_zero]
      exact hcT₀
    · have hs_pos' : (0 : ℝ) < (s : ℝ) := hs_pos
      rcases c.cases_of_closedBall w.property with hwL | hw0 | hwU
      · have hsw_L : (scale s w).val ∈ IsEdgeChart.lower := by
          refine ⟨(scale s w).property, ?_⟩
          change ((s : ℝ) • w.val).im < 0
          rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
             zero_mul, add_zero]
          exact mul_neg_of_pos_of_neg hs_pos' hwL.2
        obtain ⟨r, hr, hwr⟩ := exists_region_of_notMem
          (disjoint_left.mp c.lower_disjoint ⟨w.val, hwL, rfl⟩)
        have hrZ : r ⊆ Z := nice_region hZn hr ⟨M w.val, hwr, hwZ⟩
        have hL_r : M '' IsEdgeChart.lower ⊆ r :=
          subset_region hr c.lower_conn c.lower_disjoint ⟨w.val, hwL, rfl⟩ hwr
        exact hrZ (hL_r ⟨(scale s w).val, hsw_L, rfl⟩)
      · have hsw_0 : (scale s w).val ∈ {z : ℂ | z ∈ Metric.closedBall 0 1 ∧ z.im = 0} := by
          refine ⟨(scale s w).property, ?_⟩
          change ((s : ℝ) • w.val).im = 0
          rw [Complex.real_smul, Complex.mul_im, hw0, Complex.ofReal_im, mul_zero, zero_mul,
              add_zero]
        have hM_mem : M (scale s w).val ∈ γ '' Icc a b := by
          rw [← c.closed_eq]
          exact ⟨(scale s w).val, hsw_0, rfl⟩
        obtain ⟨t, _, hMt⟩ := hM_mem
        have ht_cl : γ t ∈ closure e := by
          have ht_Ioo : t ∈ closure (Ioo (0 : I) 1) := by
            rw [closure_Ioo (zero_ne_one' I)]
            exact ⟨t.property.1, t.property.2⟩
          have := image_closure_subset_closure_image hγ ⟨t, ht_Ioo, rfl⟩
          rwa [hγe] at this
        change M (scale s w).val ∈ Z
        rw [← hMt]
        exact hcl_eZ ht_cl
      · have hsw_U : (scale s w).val ∈ IsEdgeChart.upper := by
          refine ⟨(scale s w).property, ?_⟩
          change 0 < ((s : ℝ) • w.val).im
          rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          exact mul_pos hs_pos' hwU.2
        obtain ⟨r, hr, hwr⟩ := exists_region_of_notMem
          (disjoint_left.mp c.upper_disjoint ⟨w.val, hwU, rfl⟩)
        have hrZ : r ⊆ Z := nice_region hZn hr ⟨M w.val, hwr, hwZ⟩
        have hU_r : M '' IsEdgeChart.upper ⊆ r :=
          subset_region hr c.upper_conn c.upper_disjoint ⟨w.val, hwU, rfl⟩ hwr
        exact hrZ (hU_r ⟨(scale s w).val, hsw_U, rfl⟩)
  have h_eq : c.disc ∩ Z = Φ '' T₀ := by
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hyZ⟩
      exact ⟨⟨w, hw⟩, hyZ, rfl⟩
    · rintro ⟨⟨w, hw⟩, hwZ, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hwZ⟩
  rw [h_eq]
  have hcont : Continuous fun p : I × B => Φ (scale p.1 p.2) :=
    Φ.continuous.comp hscale_cont
  refine ⟨⟨Φ c₀, ⟨c₀, hcT₀, rfl⟩, ?_⟩, fun φ hφ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hp : Continuous fun t : I => Φ (scale t x) :=
      hcont.comp (Continuous.prodMk continuous_id continuous_const)
    refine ⟨⟨⟨fun t => Φ (scale t x), hp⟩, by simp [hscale_zero], by simp [hscale_one]⟩, fun t =>
        ?_⟩
    exact ⟨_, hT₀_star x hx t, rfl⟩
  · have : CompactSpace B := isCompact_iff_compactSpace.mp
        (ProperSpace.isCompact_closedBall (0 : ℂ) 1)
    have hemb : IsEmbedding Φ := (Φ.continuous.isClosedEmbedding hΦ_inj).isEmbedding
    have hex : ∀ z, ∃ x ∈ T₀, Φ x = φ z := fun z => hφ (mem_range_self z)
    choose ψ hψT hψ using hex
    have hψc : Continuous ψ := hemb.continuous_iff.mpr (by
      have : (Φ ∘ ψ) = φ := funext hψ
      rw [this]
      exact φ.continuous)
    refine ⟨Φ c₀, ⟨c₀, hcT₀, rfl⟩, ⟨⟨fun p => Φ (scale (σ p.2) (ψ p.1)), ?_⟩, ?_, ?_, ?_⟩⟩
    · exact hcont.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    · intro p
      exact ⟨_, hT₀_star _ (hψT _) _, rfl⟩
    · intro z
      change Φ (scale (σ 0) (ψ z)) = φ z
      rw [unitInterval.symm_zero, hscale_one, hψ]
    · intro z
      change Φ (scale (σ 1) (ψ z)) = Φ c₀
      rw [unitInterval.symm_one, hscale_zero]

/-- Case 3: Every point `z ∈ e ∩ closure (⋃₀ ℛ)` (`e ∈ Γ.E`) has a `GoodOpenIn` neighborhood. -/
theorem exists_goodOpenIn_of_mem_edge [ConnectedSpace S] (hS : IsClosedSurface S)
    (Γ : Drawing S) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) {e : Set S}
    (he : e ∈ Γ.E) {z : S} (hze : z ∈ e) (hzZ : z ∈ closure (⋃₀ ℛ)) :
    ∃ O : Set S, z ∈ O ∧ GoodOpenIn Γ ℛ O := by
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hZn : IsGammaNice Γ (closure (⋃₀ ℛ)) := isGammaNice_closure_sUnion_regions hS Γ hℛ
  have heZ : e ⊆ closure (⋃₀ ℛ) := nice_edge hZn he ⟨z, hze, hzZ⟩
  have hcl_eZ : closure e ⊆ closure (⋃₀ ℛ) := closure_minimal heZ isClosed_closure
  set Z := closure (⋃₀ ℛ)
  obtain ⟨γ, hγ, hγ0, hγ1, hinj, hγe⟩ := exists_edge_param Γ he
  have hγ_mem_Z : ∀ t : I, γ t ∈ Z := by
    intro t
    have ht_Ioo : t ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo (zero_ne_one' I)]
      exact ⟨t.property.1, t.property.2⟩
    have := image_closure_subset_closure_image hγ ⟨t, ht_Ioo, rfl⟩
    rw [hγe] at this
    exact hcl_eZ this
  let T : Set I := {t : I | ∃ O : Set S, γ t ∈ O ∧ GoodOpenIn Γ ℛ O}
  have h0T : (0 : I) ∈ T := exists_goodOpenIn_of_mem_V hS Γ hℛ hγ0 (hγ_mem_Z 0)
  have h1T : (1 : I) ∈ T := exists_goodOpenIn_of_mem_V hS Γ hℛ hγ1 (hγ_mem_Z 1)
  have hT_open : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    rintro t ⟨O, htO, hGO⟩
    exact ⟨γ ⁻¹' O, fun s hs => ⟨O, hs, hGO⟩, hGO.1.preimage hγ, htO⟩
  have hT_closed : IsClosed T := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀_cl
    rcases eq_or_lt_of_le (unitInterval.nonneg t₀) with h0 | h0
    · exact (Subtype.ext h0.symm : t₀ = 0) ▸ h0T
    rcases eq_or_lt_of_le (unitInterval.le_one t₀) with h1 | h1
    · exact (Subtype.ext h1 : t₀ = 1) ▸ h1T
    have ht₀ : t₀ ∈ Ioo (0 : I) 1 := ⟨h0, h1⟩
    obtain ⟨M, a, b, g₁, g₂, _, g₄, g₅, _, g₇, g₈, g₉, g₁₀, g₁₁⟩ :=
      exists_edge_chart hS Γ he hγ hγ0 hγ1 hinj hγe ht₀ ht₀.1 ht₀.2
    have c : IsEdgeChart Γ γ t₀ M a b := ⟨g₁, g₂, g₄, g₅, g₇, g₈, g₉, g₁₀, g₁₁⟩
    let O : Set S := M '' Metric.ball 0 1
    have hO_open : IsOpen O := by
      change IsOpen (M '' Metric.ball 0 1)
      rw [← c.discInt_eq]
      exact c.isClosedDisc.isOpen_discInt hman
    have ht₀_O : γ t₀ ∈ O := ⟨0, by simp, c.zero⟩
    have hOD : O ⊆ c.disc := image_mono Metric.ball_subset_closedBall
    let K : Set S := c.disc ∩ Z
    have hK_sc : IsSimplyConnectedSet K :=
      IsEdgeChart.isSimplyConnectedSet_inter_closure_regions hS hℛ he hγ hγe ht₀ c (hγ_mem_Z t₀)
    have hKZ : K ⊆ Z := inter_subset_right
    have hOK : O ∩ Z ⊆ K := fun w hw => ⟨hOD hw.1, hw.2⟩
    have h_side : ∀ w ∈ O ∩ ⋃₀ ℛ, w ∈ M '' IsEdgeChart.lower ∨ w ∈ M '' IsEdgeChart.upper := by
      rintro _ ⟨⟨z, hz, rfl⟩, hwℛ⟩
      obtain ⟨r, hrℛ, hwr⟩ := mem_sUnion.mp hwℛ
      have hnU : M z ∉ Γ.U := region_subset (hℛ hrℛ) hwr
      rcases c.cases_of_closedBall (Metric.ball_subset_closedBall hz) with h | h | h
      · exact Or.inl ⟨z, h, rfl⟩
      · exact absurd ((c.mem_U z (Metric.ball_subset_closedBall hz)).mpr h) hnU
      · exact Or.inr ⟨z, h, rfl⟩
    have hL_in_R : ∀ w ∈ M '' IsEdgeChart.lower, w ∈ ⋃₀ ℛ →
        M '' IsEdgeChart.lower ⊆ ⋃₀ ℛ ∧ M '' IsEdgeChart.lower ⊆ K ∩ (Γ.U \ Γ.V)ᶜ := by
      intro w hwL hwℛ
      obtain ⟨r, hrℛ, hwr⟩ := mem_sUnion.mp hwℛ
      have h_sub_r : M '' IsEdgeChart.lower ⊆ r :=
        subset_region (hℛ hrℛ) c.lower_conn c.lower_disjoint hwL hwr
      have h_sub_ℛ : M '' IsEdgeChart.lower ⊆ ⋃₀ ℛ := h_sub_r.trans (subset_sUnion_of_mem hrℛ)
      refine ⟨h_sub_ℛ, fun u huL => ⟨⟨?_, subset_closure (h_sub_ℛ huL)⟩, ?_⟩⟩
      · obtain ⟨z_u, hz_u, rfl⟩ := huL
        exact ⟨z_u, hz_u.1, rfl⟩
      · exact fun h => disjoint_left.mp c.lower_disjoint huL h.1
    have hU_in_R : ∀ w ∈ M '' IsEdgeChart.upper, w ∈ ⋃₀ ℛ →
        M '' IsEdgeChart.upper ⊆ ⋃₀ ℛ ∧ M '' IsEdgeChart.upper ⊆ K ∩ (Γ.U \ Γ.V)ᶜ := by
      intro w hwU hwℛ
      obtain ⟨r, hrℛ, hwr⟩ := mem_sUnion.mp hwℛ
      have h_sub_r : M '' IsEdgeChart.upper ⊆ r :=
        subset_region (hℛ hrℛ) c.upper_conn c.upper_disjoint hwU hwr
      have h_sub_ℛ : M '' IsEdgeChart.upper ⊆ ⋃₀ ℛ := h_sub_r.trans (subset_sUnion_of_mem hrℛ)
      refine ⟨h_sub_ℛ, fun u huU => ⟨⟨?_, subset_closure (h_sub_ℛ huU)⟩, ?_⟩⟩
      · obtain ⟨z_u, hz_u, rfl⟩ := huU
        exact ⟨z_u, hz_u.1, rfl⟩
      · exact fun h => disjoint_left.mp c.upper_disjoint huU h.1
    obtain ⟨t₁, ⟨ht₁_ab, ⟨O₁, ht₁_O₁, hO₁_open, K₁, hK₁_sc, hK₁Z, hO₁K₁, hO₁_join⟩⟩⟩ :=
      mem_closure_iff.mp ht₀_cl (Ioo a b) isOpen_Ioo ⟨c.left, c.right⟩
    have hγt₁_ball : γ t₁ ∈ M '' {z | z ∈ Metric.ball (0 : ℂ) 1 ∧ z.im = 0} := by
      rw [c.ball_eq]
      exact ⟨t₁, ht₁_ab, rfl⟩
    obtain ⟨z₁, ⟨hz₁_ball, hz₁_im⟩, hMz₁⟩ := hγt₁_ball
    have hγt₁_O : γ t₁ ∈ O₁ ∩ O := ⟨ht₁_O₁, z₁, hz₁_ball, hMz₁⟩
    obtain ⟨E, E', hE, hE', hγt₁_E', hE'E, hE_sub, -⟩ :=
      exists_closedDisc_nbhd hS (hO₁_open.inter hO_open) hγt₁_O
    have hcont_z₁ : ContinuousAt M z₁ :=
      c.cont.continuousAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hz₁_ball)
          Metric.ball_subset_closedBall)
    have hnhds : M ⁻¹' E' ∩ Metric.ball (0 : ℂ) 1 ∈ 𝓝 z₁ :=
      Filter.inter_mem (hcont_z₁.preimage_mem_nhds (hE'.mem_nhds (hMz₁.symm ▸ hγt₁_E')))
        (Metric.isOpen_ball.mem_nhds hz₁_ball)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    let w_low : ℂ := z₁ - ((δ / 2 : ℝ) : ℂ) * Complex.I
    let w_up : ℂ := z₁ + ((δ / 2 : ℝ) : ℂ) * Complex.I
    have hw_low_mem : w_low ∈ Metric.ball z₁ δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
          mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hw_up_mem : w_up ∈ Metric.ball z₁ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hw_low_in : w_low ∈ IsEdgeChart.lower := by
      refine ⟨Metric.ball_subset_closedBall (hδ_ball hw_low_mem).2, ?_⟩
      simp [w_low, hz₁_im]
      linarith
    have hw_up_in : w_up ∈ IsEdgeChart.upper := by
      refine ⟨Metric.ball_subset_closedBall (hδ_ball hw_up_mem).2, ?_⟩
      simp [w_up, hz₁_im]
      linarith
    let x_L : S := M w_low
    let x_U : S := M w_up
    have hx_L_L : x_L ∈ M '' IsEdgeChart.lower := ⟨w_low, hw_low_in, rfl⟩
    have hx_U_U : x_U ∈ M '' IsEdgeChart.upper := ⟨w_up, hw_up_in, rfl⟩
    have hx_L_E' : x_L ∈ E' := (hδ_ball hw_low_mem).1
    have hx_U_E' : x_U ∈ E' := (hδ_ball hw_up_mem).1
    refine ⟨O, ht₀_O, hO_open, K, hK_sc, hKZ, hOK, fun x hx y hy => ?_⟩
    rcases h_side x hx with hxL | hxU <;> rcases h_side y hy with hyL | hyU
    · obtain ⟨_, hL_sub⟩ := hL_in_R x hxL hx.2
      obtain ⟨p₀, hp₀⟩ := ((IsEdgeChart.lower_pathConnected c).joinedIn x hxL y hyL).mono hL_sub
      let p : Path (⟨x, subset_closure hx.2⟩ : Z) ⟨y, subset_closure hy.2⟩ :=
        pathCod p₀ (subset_closure hx.2) (subset_closure hy.2) fun u => hKZ (hp₀ u).1
      exact ⟨p, p, fun u => (hp₀ u).1, fun u => (hp₀ u).2, Path.Homotopic.refl p⟩
    · obtain ⟨hL_ℛ, hL_sub⟩ := hL_in_R x hxL hx.2
      obtain ⟨hU_ℛ, hU_sub⟩ := hU_in_R y hyU hy.2
      have hc_disc_Z : c.disc ⊆ Z := by
        rintro _ ⟨w, hw, rfl⟩
        rcases c.cases_of_closedBall hw with h | h | h
        · exact subset_closure (hL_ℛ ⟨w, h, rfl⟩)
        · have : M w ∈ γ '' Icc a b := c.closed_eq ▸ ⟨w, ⟨hw, h⟩, rfl⟩
          obtain ⟨t, _, hMt⟩ := this
          rw [← hMt]
          exact hγ_mem_Z t
        · exact subset_closure (hU_ℛ ⟨w, h, rfl⟩)
      have hEZ : E ⊆ Z := fun w hw => hc_disc_Z (hOD (hE_sub hw).2)
      have hEK : E ⊆ K := fun w hw => ⟨hOD (hE_sub hw).2, hEZ hw⟩
      have hEK₁ : E ⊆ K₁ := fun w hw => hO₁K₁ ⟨(hE_sub hw).1, hEZ hw⟩
      have hx_L_O₁ : x_L ∈ O₁ ∩ ⋃₀ ℛ := ⟨(hE_sub (hE'E hx_L_E')).1, hL_ℛ hx_L_L⟩
      have hx_U_O₁ : x_U ∈ O₁ ∩ ⋃₀ ℛ := ⟨(hE_sub (hE'E hx_U_E')).1, hU_ℛ hx_U_U⟩
      obtain ⟨p₁, q₀, hp₁K₁, hq₀G, hp₁q₀⟩ := hO₁_join x_L hx_L_O₁ x_U hx_U_O₁
      obtain ⟨p₀_S, hp₀E⟩ := hE.isPathConnected.joinedIn x_L (hE'E hx_L_E') x_U (hE'E hx_U_E')
      let p₀ : Path (⟨x_L, subset_closure hx_L_O₁.2⟩ : Z) ⟨x_U, subset_closure hx_U_O₁.2⟩ :=
        pathCod p₀_S (subset_closure hx_L_O₁.2) (subset_closure hx_U_O₁.2) fun u => hEZ (hp₀E u)
      have hp₀K : ∀ u, (p₀ u).val ∈ K := fun u => hEK (hp₀E u)
      have hp₀K₁ : ∀ u, (p₀ u).val ∈ K₁ := fun u => hEK₁ (hp₀E u)
      have hp₀p₁ : p₀.Homotopic p₁ :=
        homotopic_of_mem hK₁_sc hK₁Z p₀ p₁
          (hO₁K₁ ⟨hx_L_O₁.1, subset_closure hx_L_O₁.2⟩)
          (hO₁K₁ ⟨hx_U_O₁.1, subset_closure hx_U_O₁.2⟩) hp₀K₁ hp₁K₁
      have hp₀q₀ : p₀.Homotopic q₀ := hp₀p₁.trans hp₁q₀
      obtain ⟨α_S, hα⟩ := ((IsEdgeChart.lower_pathConnected c).joinedIn x hxL x_L hx_L_L).mono
          hL_sub
      obtain ⟨β_S, hβ⟩ := ((IsEdgeChart.upper_pathConnected c).joinedIn x_U hx_U_U y hyU).mono
          hU_sub
      let α : Path (⟨x, subset_closure hx.2⟩ : Z) ⟨x_L, subset_closure hx_L_O₁.2⟩ :=
        pathCod α_S (subset_closure hx.2) (subset_closure hx_L_O₁.2) fun u => hKZ (hα u).1
      let β : Path (⟨x_U, subset_closure hx_U_O₁.2⟩ : Z) ⟨y, subset_closure hy.2⟩ :=
        pathCod β_S (subset_closure hx_U_O₁.2) (subset_closure hy.2) fun u => hKZ (hβ u).1
      refine ⟨α.trans (p₀.trans β), α.trans (q₀.trans β),
        sub_path_trans_mem (fun u => (hα u).1) (sub_path_trans_mem hp₀K fun u => (hβ u).1),
        sub_path_trans_mem (fun u => (hα u).2) (sub_path_trans_mem hq₀G fun u => (hβ u).2),
        (Path.Homotopic.refl α).hcomp (hp₀q₀.hcomp (Path.Homotopic.refl β))⟩
    · obtain ⟨hU_ℛ, hU_sub⟩ := hU_in_R x hxU hx.2
      obtain ⟨hL_ℛ, hL_sub⟩ := hL_in_R y hyL hy.2
      have hc_disc_Z : c.disc ⊆ Z := by
        rintro _ ⟨w, hw, rfl⟩
        rcases c.cases_of_closedBall hw with h | h | h
        · exact subset_closure (hL_ℛ ⟨w, h, rfl⟩)
        · have : M w ∈ γ '' Icc a b := c.closed_eq ▸ ⟨w, ⟨hw, h⟩, rfl⟩
          obtain ⟨t, _, hMt⟩ := this
          rw [← hMt]
          exact hγ_mem_Z t
        · exact subset_closure (hU_ℛ ⟨w, h, rfl⟩)
      have hEZ : E ⊆ Z := fun w hw => hc_disc_Z (hOD (hE_sub hw).2)
      have hEK : E ⊆ K := fun w hw => ⟨hOD (hE_sub hw).2, hEZ hw⟩
      have hEK₁ : E ⊆ K₁ := fun w hw => hO₁K₁ ⟨(hE_sub hw).1, hEZ hw⟩
      have hx_L_O₁ : x_L ∈ O₁ ∩ ⋃₀ ℛ := ⟨(hE_sub (hE'E hx_L_E')).1, hL_ℛ hx_L_L⟩
      have hx_U_O₁ : x_U ∈ O₁ ∩ ⋃₀ ℛ := ⟨(hE_sub (hE'E hx_U_E')).1, hU_ℛ hx_U_U⟩
      obtain ⟨p₁, q₀, hp₁K₁, hq₀G, hp₁q₀⟩ := hO₁_join x_L hx_L_O₁ x_U hx_U_O₁
      obtain ⟨p₀_S, hp₀E⟩ := hE.isPathConnected.joinedIn x_L (hE'E hx_L_E') x_U (hE'E hx_U_E')
      let p₀ : Path (⟨x_L, subset_closure hx_L_O₁.2⟩ : Z) ⟨x_U, subset_closure hx_U_O₁.2⟩ :=
        pathCod p₀_S (subset_closure hx_L_O₁.2) (subset_closure hx_U_O₁.2) fun u => hEZ (hp₀E u)
      have hp₀K : ∀ u, (p₀ u).val ∈ K := fun u => hEK (hp₀E u)
      have hp₀K₁ : ∀ u, (p₀ u).val ∈ K₁ := fun u => hEK₁ (hp₀E u)
      have hp₀p₁ : p₀.Homotopic p₁ :=
        homotopic_of_mem hK₁_sc hK₁Z p₀ p₁
          (hO₁K₁ ⟨hx_L_O₁.1, subset_closure hx_L_O₁.2⟩)
          (hO₁K₁ ⟨hx_U_O₁.1, subset_closure hx_U_O₁.2⟩) hp₀K₁ hp₁K₁
      have hp₀q₀ : p₀.Homotopic q₀ := hp₀p₁.trans hp₁q₀
      obtain ⟨α_S, hα⟩ := ((IsEdgeChart.upper_pathConnected c).joinedIn x hxU x_U hx_U_U).mono
          hU_sub
      obtain ⟨β_S, hβ⟩ := ((IsEdgeChart.lower_pathConnected c).joinedIn x_L hx_L_L y hyL).mono
          hL_sub
      let α : Path (⟨x, subset_closure hx.2⟩ : Z) ⟨x_U, subset_closure hx_U_O₁.2⟩ :=
        pathCod α_S (subset_closure hx.2) (subset_closure hx_U_O₁.2) fun u => hKZ (hα u).1
      let β : Path (⟨x_L, subset_closure hx_L_O₁.2⟩ : Z) ⟨y, subset_closure hy.2⟩ :=
        pathCod β_S (subset_closure hx_L_O₁.2) (subset_closure hy.2) fun u => hKZ (hβ u).1
      refine ⟨α.trans (p₀.symm.trans β), α.trans (q₀.symm.trans β),
        sub_path_trans_mem (fun u => (hα u).1) (sub_path_trans_mem (sub_path_symm_mem hp₀K) fun u =>
            (hβ u).1),
        sub_path_trans_mem (fun u => (hα u).2) (sub_path_trans_mem (sub_path_symm_mem hq₀G) fun u =>
            (hβ u).2),
        (Path.Homotopic.refl α).hcomp ((path_homotopic_symm hp₀q₀).hcomp (Path.Homotopic.refl β))⟩
    · obtain ⟨_, hU_sub⟩ := hU_in_R x hxU hx.2
      obtain ⟨p₀, hp₀⟩ := ((IsEdgeChart.upper_pathConnected c).joinedIn x hxU y hyU).mono hU_sub
      let p : Path (⟨x, subset_closure hx.2⟩ : Z) ⟨y, subset_closure hy.2⟩ :=
        pathCod p₀ (subset_closure hx.2) (subset_closure hy.2) fun u => hKZ (hp₀ u).1
      exact ⟨p, p, fun u => (hp₀ u).1, fun u => (hp₀ u).2, Path.Homotopic.refl p⟩
  have hT_univ : T = univ := IsClopen.eq_univ ⟨hT_closed, hT_open⟩ ⟨0, h0T⟩
  obtain ⟨t, -, rfl⟩ : z ∈ γ '' Ioo 0 1 := hγe.symm ▸ hze
  have htT : t ∈ T := hT_univ.symm ▸ mem_univ t
  exact htT

/-- Every point `z ∈ closure (⋃₀ ℛ)` on a closed surface `S` has a `GoodOpenIn` neighborhood. -/
theorem exists_goodOpenIn [ConnectedSpace S] (hS : IsClosedSurface S) (Γ : Drawing S)
    {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) {z : S} (hzZ : z ∈ closure (⋃₀ ℛ)) :
    ∃ O : Set S, z ∈ O ∧ GoodOpenIn Γ ℛ O := by
  by_cases hzV : z ∈ Γ.V
  · exact exists_goodOpenIn_of_mem_V hS Γ hℛ hzV hzZ
  · by_cases hzU : z ∈ Γ.U
    · obtain ⟨e, he, hze⟩ := Γ.exists_edge_of_mem hzU hzV
      exact exists_goodOpenIn_of_mem_edge hS Γ hℛ he hze hzZ
    · exact exists_goodOpenIn_of_notMem_U hS Γ hℛ hzZ hzU

private theorem joinedIn_of_isArcConnected {X : Set S} (hX : IsArcConnected X) {x y : S}
    (hx : x ∈ X) (hy : y ∈ X) : JoinedIn X x y := by
  by_cases hxy : x = y
  · subst hxy; exact JoinedIn.refl hx
  · obtain ⟨L, hL, f, h0, h1⟩ := hX x hx y hy hxy
    exact (show JoinedIn L x y from
      ⟨⟨⟨fun t => (f t).val, by fun_prop⟩, h0, h1⟩, fun t => (f t).property⟩).mono hL

/-- Every path `p : Path a b` in `Z = closure (⋃₀ ℛ)` on a closed surface `S` whose endpoints lie in
`⋃₀ ℛ` is homotopic in `Z` (with fixed endpoints) to a path `q : Path a b` in `Z` with
`∀ t, (q t).1 ∈ (Γ.U \ Γ.V)ᶜ`. -/
theorem exists_homotopic_normal_path_in_closed [ConnectedSpace S] (hS : IsClosedSurface S)
    (Γ : Drawing S) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R)
    {a b : closure (⋃₀ ℛ)} (ha : a.val ∈ ⋃₀ ℛ) (hb : b.val ∈ ⋃₀ ℛ) (p : Path a b) :
    ∃ q : Path a b, p.Homotopic q ∧ ∀ t, (q t).val ∈ (Γ.U \ Γ.V)ᶜ := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  let Z := closure (⋃₀ ℛ)
  have hSolid : IsSolid Z := isSolid_of_nice hS isClosed_closure
      (isGammaNice_closure_sUnion_regions hS Γ hℛ)
  have hnotU_of_mem_ℛ : ∀ {w : S}, w ∈ ⋃₀ ℛ → w ∉ Γ.U := by
    rintro w ⟨r, hr, hwr⟩
    exact region_subset (hℛ hr) hwr
  let good : Set I → Prop :=
      fun W => IsOpen W ∧ ∃ U : Set S, GoodOpenIn Γ ℛ U ∧ ∀ t ∈ W, (p t).val ∈
      U
  have hp_cont : Continuous fun t : I => (p t).val := continuous_subtypeVal.comp p.continuous
  have hcover : (univ : Set I) ⊆ ⋃ W : {W : Set I // good W}, W.val := by
    intro t _
    obtain ⟨U, htU, hGU⟩ := exists_goodOpenIn hS Γ hℛ (p t).property
    exact mem_iUnion.mpr ⟨⟨(fun s => (p s).val) ⁻¹' U, hGU.1.preimage hp_cont, U, hGU, fun _ hw =>
        hw⟩, htU⟩
  obtain ⟨t, ht0, htmono, ⟨n₀, hn₀⟩, htW⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun W : {W : Set I // good W} => W.property.1) hcover
  have key : ∀ n (U : Set S), IsOpen U → (p (t n)).val ∈ U →
      ∃ (x : S) (hx : x ∈ U ∩ ⋃₀ ℛ) (α : Path (p (t n)) ⟨x, subset_closure hx.2⟩)
        (q : Path (p 0) ⟨x, subset_closure hx.2⟩),
        (∀ u, (α u).val ∈ U) ∧ (∀ u, (q u).val ∈ (Γ.U \ Γ.V)ᶜ) ∧
        (p.subpath 0 (t n)).Homotopic (q.trans α.symm) := by
    intro n
    induction n with
    | zero =>
      intro U _ hpU
      rw [ht0] at hpU ⊢
      have hp0_ℛ : (p 0).val ∈ ⋃₀ ℛ := by rw [p.source]; exact ha
      have hp0_notU : (p 0).val ∉ Γ.U := hnotU_of_mem_ℛ hp0_ℛ
      refine ⟨(p 0).val, ⟨hpU, hp0_ℛ⟩, Path.refl (p 0), Path.refl (p 0),
        fun _ => hpU, fun _ h => hp0_notU h.1, ?_⟩
      rw [Path.subpath_self]
      exact (Path.Homotopic.refl_trans (Path.refl (p 0))).symm
    | succ n ih =>
      intro U' hU'_open hp_U'
      obtain ⟨⟨W, _, U_n, hUn, hW_Un⟩, hsub⟩ := htW n
      have hle : t n ≤ t (n + 1) := htmono (Nat.le_succ n)
      have hp_Un : ∀ w ∈ Icc (t n) (t (n + 1)), (p w).val ∈ U_n := fun w hw => hW_Un w (hsub hw)
      obtain ⟨hUn_open, K_n, hK_n_sc, hK_n_Z, hUn_Kn, hUn_join⟩ := hUn
      obtain ⟨x_n, hx_n, α_n, q_n, hα_n, hq_n, hhom_n⟩ :=
        ih U_n hUn_open (hp_Un (t n) ⟨le_rfl, hle⟩)
      have hp_inter : (p (t (n + 1))).val ∈ U_n ∩ U' := ⟨hp_Un (t (n + 1)) ⟨hle, le_rfl⟩, hp_U'⟩
      obtain ⟨V, hV_sub, hp_V, hV_open, hZV_arc⟩ :=
        hSolid.1 (p (t (n + 1))).val (p (t (n +
            1))).property (U_n ∩ U') (hUn_open.inter hU'_open) hp_inter
      obtain ⟨x', hx'_V, hx'_ℛ⟩ := mem_closure_iff.mp (p (t (n + 1))).property V hV_open hp_V
      have hx'_Un : x' ∈ U_n ∩ ⋃₀ ℛ := ⟨(hV_sub hx'_V).1, hx'_ℛ⟩
      have hx'_U' : x' ∈ U' ∩ ⋃₀ ℛ := ⟨(hV_sub hx'_V).2, hx'_ℛ⟩
      obtain ⟨α'_S, hα'_ZV⟩ :=
        joinedIn_of_isArcConnected hZV_arc
          ⟨(p (t (n + 1))).property, hp_V⟩ ⟨subset_closure hx'_ℛ, hx'_V⟩
      let α' : Path (p (t (n + 1))) ⟨x', subset_closure hx'_ℛ⟩ :=
        pathCod α'_S (p (t (n + 1))).property (subset_closure hx'_ℛ) fun u => (hα'_ZV u).1
      obtain ⟨r, s, hrK, hsG, hrs⟩ := hUn_join x_n hx_n x' hx'_Un
      have hpiece : ∀ u, ((p.subpath (t n) (t (n + 1))) u).val ∈ K_n := by
        intro u
        have : (p.subpath (t n) (t (n + 1))) u ∈ p '' uIcc (t n) (t (n + 1)) := by
          rw [← Path.range_subpath]
          exact mem_range_self u
        obtain ⟨v, hv, hv'⟩ := this
        rw [uIcc_of_le hle] at hv
        rw [← hv']
        exact hUn_Kn ⟨hp_Un v hv, (p v).property⟩
      have hα_n_K : ∀ u, (α_n u).val ∈ K_n := fun u => hUn_Kn ⟨hα_n u, (α_n u).property⟩
      have hα'_K : ∀ u, (α' u).val ∈ K_n := fun u => hUn_Kn ⟨(hV_sub (hα'_ZV u).2).1, (hα'_ZV u).1⟩
      have h_K_hom : (α_n.symm.trans (p.subpath (t n) (t (n + 1)))).Homotopic (r.trans α'.symm) :=
        homotopic_of_mem hK_n_sc hK_n_Z _ _
          (hUn_Kn ⟨hx_n.1, subset_closure hx_n.2⟩)
          (hUn_Kn ⟨hp_inter.1, (p (t (n + 1))).property⟩)
          (sub_path_trans_mem (sub_path_symm_mem hα_n_K) hpiece)
          (sub_path_trans_mem hrK (sub_path_symm_mem hα'_K))
      have h_step_hom : (p.subpath 0 (t (n + 1))).Homotopic ((q_n.trans s).trans α'.symm) := by
        refine (Path.Homotopic.subpath_trans_subpath p 0 (t n) (t (n + 1))).symm.trans ?_
        refine (hhom_n.hcomp (Path.Homotopic.refl _)).trans ?_
        refine (Path.Homotopic.trans_assoc q_n α_n.symm _).trans ?_
        refine ((Path.Homotopic.refl q_n).hcomp (h_K_hom.trans
            (hrs.hcomp (Path.Homotopic.refl α'.symm)))).trans ?_
        exact (Path.Homotopic.trans_assoc q_n s α'.symm).symm
      exact ⟨x', hx'_U', α', q_n.trans s,
        fun u => (hV_sub (hα'_ZV u).2).2, sub_path_trans_mem hq_n hsG, h_step_hom⟩
  obtain ⟨r_b, hr_b, hb_rb⟩ := hb
  have hr_b_open : IsOpen r_b := region_isOpen (hℛ hr_b)
  have htn₀ : t n₀ = 1 := hn₀ n₀ le_rfl
  have hp_tn₀ : p (t n₀) = b := by rw [htn₀, p.target]
  obtain ⟨x, hx, α, q, hα_rb, hqG, hhom⟩ := key n₀ r_b hr_b_open (hp_tn₀.symm ▸ hb_rb)
  have hα_G : ∀ u, (α.symm u).val ∈ (Γ.U \ Γ.V)ᶜ := fun u => by
    change (α (σ u)).val ∈ (Γ.U \ Γ.V)ᶜ
    exact fun h => hnotU_of_mem_ℛ ⟨r_b, hr_b, hα_rb (σ u)⟩ h.1
  let q_final : Path a b := (q.trans α.symm).cast p.source.symm hp_tn₀.symm
  refine ⟨q_final, ?_, fun u => ?_⟩
  · have hsub01 : (p.subpath 0 (t n₀)).cast p.source.symm hp_tn₀.symm = p := by
      ext u
      change ((p.subpath 0 (t n₀)) u).val = (p u).val
      rw [htn₀, Path.subpath_zero_one]
      rfl
    rw [← hsub01]
    exact Path.Homotopic.pathCast hhom p.source.symm hp_tn₀.symm
  · change ((q.trans α.symm) u).val ∈ (Γ.U \ Γ.V)ᶜ
    exact sub_path_trans_mem hqG hα_G u

/-- Every closed curve `φ : C(Circle, S)` in `Z = closure (⋃₀ ℛ)` on a closed surface `S` is
homotopic in `Z` (`ClosedCurvesHomotopicIn Z φ ψ`) to a `Γ`-normal closed curve `ψ : C(Circle, S)`
in `Z`. -/
theorem exists_homotopic_normal_curve_in_closed [ConnectedSpace S] (hS : IsClosedSurface S)
    (Γ : Drawing S) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ Γ.R) (φ : C(Circle, S))
    (hφ : range φ ⊆ closure (⋃₀ ℛ)) :
    ∃ ψ : C(Circle, S), range ψ ⊆ closure (⋃₀ ℛ) ∩ (Γ.U \ Γ.V)ᶜ ∧
      ClosedCurvesHomotopicIn (closure (⋃₀ ℛ)) φ ψ := by
  have : T2Space S := hS.2.1
  set Z := closure (⋃₀ ℛ)
  have hSolid : IsSolid Z := isSolid_of_nice hS isClosed_closure
      (isGammaNice_closure_sUnion_regions hS Γ hℛ)
  have hφ_mem : ∀ z : Circle, φ z ∈ Z := fun z => hφ (mem_range_self z)
  obtain ⟨V, _, hp0_V, hV_open, hZV_arc⟩ :=
    hSolid.1 (φ 1) (hφ_mem 1) univ isOpen_univ (mem_univ _)
  obtain ⟨x₀, hx₀_V, hx₀_ℛ⟩ := mem_closure_iff.mp (hφ_mem 1) V hV_open hp0_V
  let z₀ : Z := ⟨x₀, subset_closure hx₀_ℛ⟩
  obtain ⟨α_S, hα_ZV⟩ :=
    joinedIn_of_isArcConnected hZV_arc ⟨hφ_mem 1, hp0_V⟩ ⟨z₀.property, hx₀_V⟩
  let α : Path (⟨φ 1, hφ_mem 1⟩ : Z) z₀ :=
    pathCod α_S (hφ_mem 1) z₀.property fun u => (hα_ZV u).1
  let p₀ : Path (⟨φ 1, hφ_mem 1⟩ : Z) ⟨φ 1, hφ_mem 1⟩ :=
    { toFun := fun t => ⟨φ (arcParam 1 t), hφ_mem (arcParam 1 t)⟩
      continuous_toFun := Continuous.subtype_mk (φ.continuous.comp (arcParam 1).continuous) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let p₁ : Path (⟨φ 1, hφ_mem 1⟩ : Z) ⟨φ 1, hφ_mem 1⟩ := p₀.trans (α.trans α.symm)
  have hp₀_p₁ : p₀.Homotopic p₁ :=
    (Path.Homotopic.trans_refl p₀).symm.trans
      ((Path.Homotopic.refl p₀).hcomp (Path.Homotopic.trans_symm α).symm)
  let f₁ : C(I, S) := ⟨fun t => (p₁ t).val, continuous_subtypeVal.comp p₁.continuous⟩
  have hf₁ : f₁ 0 = f₁ 1 := by simp [f₁]
  let φ₁ : C(Circle, S) := loopLift 1 f₁ hf₁
  have hφ₁_mem : ∀ z : Circle, φ₁ z ∈ Z := by
    intro z
    obtain ⟨t, rfl⟩ := arcParam_surjective 1 z
    change loopLift 1 f₁ hf₁ (arcParam 1 t) ∈ Z
    rw [loopLift_apply]
    exact (p₁ t).property
  have hhom₁ : ClosedCurvesHomotopicIn Z φ φ₁ :=
    closedCurvesHomotopicIn_of_path 1 φ φ₁ p₀ p₁
      (fun _ => rfl)
      (fun t => (loopLift_apply 1 f₁ hf₁ t).symm)
      hp₀_p₁
  have hz₀_range : z₀ ∈ range p₁ := by
    change z₀ ∈ range (p₀.trans (α.trans α.symm))
    rw [Path.trans_range, Path.trans_range]
    exact Or.inr (Or.inl ⟨1, α.target⟩)
  obtain ⟨t₁, ht₁⟩ := hz₀_range
  let w₁ : Circle := arcParam 1 t₁
  have hφ₁_w₁ : (⟨φ₁ w₁, hφ₁_mem w₁⟩ : Z) = z₀ := by
    ext
    change loopLift 1 f₁ hf₁ (arcParam 1 t₁) = x₀
    rw [loopLift_apply]
    exact congrArg Subtype.val ht₁
  let p₂ : Path (⟨φ₁ w₁, hφ₁_mem w₁⟩ : Z) ⟨φ₁ w₁, hφ₁_mem w₁⟩ :=
    { toFun := fun t => ⟨φ₁ (arcParam w₁ t), hφ₁_mem (arcParam w₁ t)⟩
      continuous_toFun := Continuous.subtype_mk (φ₁.continuous.comp (arcParam w₁).continuous) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hw₁_ℛ : (⟨φ₁ w₁, hφ₁_mem w₁⟩ : Z).val ∈ ⋃₀ ℛ := by
    rw [hφ₁_w₁]
    exact hx₀_ℛ
  obtain ⟨q, hp₂_q, hq_G⟩ := exists_homotopic_normal_path_in_closed hS Γ hℛ hw₁_ℛ hw₁_ℛ p₂
  let f₂ : C(I, S) := ⟨fun t => (q t).val, continuous_subtypeVal.comp q.continuous⟩
  have hf₂ : f₂ 0 = f₂ 1 := by simp [f₂]
  let ψ : C(Circle, S) := loopLift w₁ f₂ hf₂
  have hhom₂ : ClosedCurvesHomotopicIn Z φ₁ ψ :=
    closedCurvesHomotopicIn_of_path w₁ φ₁ ψ p₂ q
      (fun _ => rfl)
      (fun t => (loopLift_apply w₁ f₂ hf₂ t).symm)
      hp₂_q
  refine ⟨ψ, ?_, PaperLib.GraphMinor.Surface.ClosedCurvesHomotopicIn.trans hhom₁ hhom₂⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨t, rfl⟩ := arcParam_surjective w₁ w
  change loopLift w₁ f₂ hf₂ (arcParam w₁ t) ∈ Z ∩ (Γ.U \ Γ.V)ᶜ
  rw [loopLift_apply]
  exact ⟨(q t).property, hq_G t⟩

/-- Every closed curve `φ : C(Circle, S)` in `Z = closure (⋃₀ ℛ)` for a proper drawing `G` on a
connected surface `S` (`ℛ ⊆ G.R`) is homotopic in `Z` (`ClosedCurvesHomotopicIn Z φ ψ`) to a
`G`-normal closed curve `ψ : C(Circle, S)` in `Z`. -/
theorem exists_homotopic_normal_curve_in (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ G.R)
    (φ : C(Circle, S)) (hφ : range φ ⊆ closure (⋃₀ ℛ)) :
    ∃ ψ : C(Circle, S), range ψ ⊆ closure (⋃₀ ℛ) ∩ (G.U \ G.V)ᶜ ∧
      ClosedCurvesHomotopicIn (closure (⋃₀ ℛ)) φ ψ := by
  obtain ⟨T, topT, j, -, Γ, hT, hT_conn, hj, -, -, -, hΓU, -, hΓV, hℛ_map⟩ :=
    exists_capped_drawing hS G hG
  obtain ⟨ℛ_T, hℛ_T, hj_Z, -⟩ := hℛ_map ℛ hℛ
  let φ_T : C(Circle, T) := ⟨j ∘ φ, hj.continuous.comp φ.continuous⟩
  have hφ_T : range φ_T ⊆ closure (⋃₀ ℛ_T) := by
    rintro _ ⟨w, rfl⟩
    rw [← hj_Z]
    exact ⟨φ w, hφ (mem_range_self w), rfl⟩
  obtain ⟨ψ_T, hψ_T, H_T, hH_T, hH0, hH1⟩ :=
    exists_homotopic_normal_curve_in_closed hT Γ hℛ_T φ_T hφ_T
  have hψ_ex : ∀ w : Circle, ∃ x ∈ closure (⋃₀ ℛ), j x = ψ_T w := by
    intro w
    have hw : ψ_T w ∈ closure (⋃₀ ℛ_T) := (hψ_T (mem_range_self w)).1
    rwa [← hj_Z] at hw
  choose ψ₀ hψ₀_Z hψ₀_eq using hψ_ex
  have hψ₀_cont : Continuous ψ₀ := hj.isEmbedding.continuous_iff.mpr (by
    have : j ∘ ψ₀ = ψ_T := funext hψ₀_eq
    rw [this]
    exact ψ_T.continuous)
  let ψ : C(Circle, S) := ⟨ψ₀, hψ₀_cont⟩
  have hH_ex : ∀ p : Circle × I, ∃ x ∈ closure (⋃₀ ℛ), j x = H_T p := by
    intro p
    have hp : H_T p ∈ closure (⋃₀ ℛ_T) := hH_T p
    rwa [← hj_Z] at hp
  choose H₀ hH₀_Z hH₀_eq using hH_ex
  have hH₀_cont : Continuous H₀ := hj.isEmbedding.continuous_iff.mpr (by
    have : j ∘ H₀ = H_T := funext hH₀_eq
    rw [this]
    exact H_T.continuous)
  let H : C(Circle × I, S) := ⟨H₀, hH₀_cont⟩
  refine ⟨ψ, ?_, H, hH₀_Z, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨hψ₀_Z w, ?_⟩
    rintro ⟨hwU, hwV⟩
    have hw_not_bd : ψ w ∉ bd S := fun hbd => hwV (hG ⟨hbd, hwU⟩)
    have hjw_U : ψ_T w ∈ Γ.U := by
      rw [← hψ₀_eq w, hΓU]
      exact ⟨ψ w, Or.inl hwU, rfl⟩
    have hjw_notV : ψ_T w ∉ Γ.V := by
      intro hjV
      obtain ⟨y, hy, hjy⟩ := hΓV hjV
      rw [← hψ₀_eq w] at hjy
      rcases hj.injective hjy ▸ hy with h | h
      · exact hwV h
      · exact hw_not_bd h
    exact (hψ_T (mem_range_self w)).2 ⟨hjw_U, hjw_notV⟩
  · intro w
    exact hj.injective ((hH₀_eq (w, 0)).trans (hH0 w))
  · intro w
    exact hj.injective ((hH₀_eq (w, 1)).trans ((hH1 w).trans (hψ₀_eq w).symm))

/-- **(5.5)** of Graph Minors VII (Section 5, page 231):
"Let $G$ be a proper graph in a connected surface $\Sigma$, and let $Z$ be the closure of the
union of some of the regions of $G$, with $Z \ne \Sigma$. Then $Z$ is planar if and only if
every $G$-normal $O$-arc included in $Z$ is null-homotopic." -/
theorem theorem_5_5_proof (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ G.R)
    {Z : Set S} (hZ : Z = closure (⋃₀ ℛ)) (hZ_ne : Z ≠ univ) :
    IsPlanar Z ↔ ∀ F : Set S, F ⊆ Z → G.IsNormal F → IsOArc F → IsNullHomotopicOArc F := by
  have hZ_solid : IsSolid Z := hZ ▸ isSolid_closure_sUnion_regions hS G hG hℛ
  rw [theorem_5_1_proof hS hZ_solid hZ_ne]
  constructor
  · intro h F hFZ _ hF
    exact h F hF hFZ
  · intro h F₀ hF₀ hF₀Z
    by_contra hF₀_not_null
    obtain ⟨e₀⟩ := hF₀
    let φ₀ : C(Circle, S) := ⟨fun z => (e₀ z).val, continuous_subtypeVal.comp e₀.continuous⟩
    have hφ₀_Z : range φ₀ ⊆ closure (⋃₀ ℛ) := by
      rw [← hZ]
      rintro _ ⟨w, rfl⟩
      exact hF₀Z (e₀ w).property
    have hφ₀_not_null : ¬ ClosedCurveIsNullHomotopicIn univ φ₀ := fun hnull =>
      hF₀_not_null ⟨e₀, hnull⟩
    obtain ⟨ψ, hψ_sub, hhom_Z⟩ := exists_homotopic_normal_curve_in hS hG hℛ φ₀ hφ₀_Z
    have hhom_univ : ClosedCurvesHomotopicIn univ φ₀ ψ := by
      obtain ⟨H, _, hH0, hH1⟩ := hhom_Z
      exact ⟨H, fun _ => mem_univ _, hH0, hH1⟩
    have hψ_not_null : ¬ ClosedCurveIsNullHomotopicIn univ ψ := fun hnull =>
      hφ₀_not_null (null_of_homotopic subset_rfl hhom_univ hnull)
    obtain ⟨F, hF_oarc, hF_sub, hF_not_null⟩ := theorem_11_2_proof hS ψ hψ_not_null
    have hFZ : F ⊆ Z := by
      rw [hZ]
      exact fun x hx => (hψ_sub (hF_sub hx)).1
    have hF_norm : G.IsNormal F := fun x ⟨hxF, hxU⟩ =>
      by_contra fun hxV => (hψ_sub (hF_sub hxF)).2 ⟨hxU, hxV⟩
    exact hF_not_null (h F hFZ hF_norm hF_oarc)

/-! ## 3. Proof of (5.6) (page 232) -/

/-- Pushforward of `IsSolid` along a closed embedding `j : S → T`. -/
theorem isSolid_image_of_isClosedEmbedding {T : Type u} [TopologicalSpace T] [T2Space T]
    {j : S → T} (hj : IsClosedEmbedding j) {Z : Set S} (hZ : IsSolid Z) :
    IsSolid (j '' Z) := by
  refine ⟨?_, hj.isClosedMap Z hZ.2⟩
  rintro _ ⟨z, hz, rfl⟩ U_T hU_T hjz_UT
  obtain ⟨V, hV_sub, hzV, hV_open, h_arc⟩ :=
    hZ.1 z hz (j ⁻¹' U_T) (hU_T.preimage hj.continuous) hjz_UT
  obtain ⟨W_T, hW_T_open, hW_T_pre⟩ := hj.isInducing.isOpen_iff.mp hV_open
  have hjz_WT : j z ∈ W_T := by
    change z ∈ j ⁻¹' W_T
    rwa [hW_T_pre]
  refine ⟨W_T ∩ U_T, inter_subset_right, ⟨hjz_WT, hjz_UT⟩, hW_T_open.inter hU_T, ?_⟩
  rintro _ ⟨⟨a, haZ, rfl⟩, haW, haU⟩ _ ⟨⟨b, hbZ, rfl⟩, hbW, hbU⟩ hab
  have haV : a ∈ Z ∩ V := ⟨haZ, hW_T_pre ▸ haW⟩
  have hbV : b ∈ Z ∩ V := ⟨hbZ, hW_T_pre ▸ hbW⟩
  obtain ⟨L, hL_sub, hL_line⟩ := h_arc a haV b hbV (fun h => hab (congrArg j h))
  refine ⟨j '' L, ?_, hL_line.map_of_embedding hj.isEmbedding⟩
  rintro _ ⟨x, hxL, rfl⟩
  obtain ⟨hxZ, hxV⟩ := hL_sub hxL
  have hjx_WT : j x ∈ W_T := by
    change x ∈ j ⁻¹' W_T
    rwa [hW_T_pre]
  exact ⟨⟨x, hxZ, rfl⟩, hjx_WT, hV_sub hxV⟩

/-- Pullback of `IsOArc` along an embedding `j : S → T` when `F' ⊆ range j`. -/
@[nolint unusedArguments] theorem IsOArc.pull_of_embedding [T2Space S] {T : Type u}
    [TopologicalSpace T] [T2Space T]
    {j : S → T} (hj : IsEmbedding j) {F' : Set T} (hF' : IsOArc F') (hsub : F' ⊆ range j) :
    IsOArc (j ⁻¹' F') := by
  obtain ⟨e'⟩ := id hF'
  have hex : ∀ w : Circle, ∃ x : S, j x = (e' w).val := fun w => hsub (e' w).property
  choose f hf using hex
  have hfc : Continuous f := hj.continuous_iff.mpr (by
    have : j ∘ f = fun w => (e' w).val := funext hf
    rw [this]
    exact continuous_subtypeVal.comp e'.continuous)
  let g : Circle → j ⁻¹' F' := fun w => ⟨f w, by
    change j (f w) ∈ F'
    rw [hf w]
    exact (e' w).property⟩
  have hgc : Continuous g := Continuous.subtype_mk hfc _
  have hgbij : Function.Bijective g := by
    refine ⟨fun w₁ w₂ h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have h1 : j (f w₁) = j (f w₂) := congrArg (fun u : j ⁻¹' F' => j u.val) h
      rw [hf w₁, hf w₂] at h1
      exact e'.injective (Subtype.ext h1)
    · obtain ⟨w, hw⟩ := e'.surjective ⟨j x, hx⟩
      refine ⟨w, Subtype.ext (hj.injective ?_)⟩
      rw [hf w]
      exact congrArg Subtype.val hw
  exact ⟨hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgbij)⟩

/-- Capped-cuff version of (5.5): if `(S', j, D)` is a capped cuff of `(S, C)` and
`Z = closure (⋃₀ ℛ)` (`ℛ ⊆ G.R`), then `j '' Z` is planar in `S'` if and only if for every
`G`-normal `O`-arc `F ⊆ Z`, `j '' F` is null-homotopic in `S'`. -/
theorem theorem_5_5_cappedCuff (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {ℛ : Set (Set S)} (hℛ : ℛ ⊆ G.R)
    {Z : Set S} (hZ : Z = closure (⋃₀ ℛ))
    {C : Set S} {S' : Type u} [TopologicalSpace S'] {j : S → S'} {D : Set S'}
    (hCap : IsCappedCuff C S' j D) :
    IsPlanar (j '' Z) ↔
      ∀ F : Set S, F ⊆ Z → G.IsNormal F → IsOArc F → IsNullHomotopicOArc (j '' F) := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hS' : IsSurface S' := hCap.isSurface
  have : T2Space S' := hS'.2.1
  have : ConnectedSpace S' := hCap.connectedSpace hS
  have hj_closed : IsClosedEmbedding j :=
    hCap.isEmbedding.continuous.isClosedEmbedding hCap.isEmbedding.injective
  have hZ_solid : IsSolid (j '' Z) :=
    isSolid_image_of_isClosedEmbedding hj_closed (hZ ▸ isSolid_closure_sUnion_regions hS G hG hℛ)
  have hjZ_ne : j '' Z ≠ univ := by
    intro heq
    obtain ⟨w, hwD, hw_not_bd⟩ := hCap.isClosedDisc.nonempty_discInt
    have hw_range : w ∈ range j := (image_subset_range j Z) (heq.symm ▸ mem_univ w)
    have hw_inter : w ∈ range j ∩ D := ⟨hw_range, hwD⟩
    rw [hCap.inter_eq, ← hCap.discBd_eq] at hw_inter
    exact hw_not_bd hw_inter
  rw [theorem_5_1_proof hS' hZ_solid hjZ_ne]
  constructor
  · intro h F hFZ _ hF
    exact h (j '' F) (isOArc_image hF hCap.isEmbedding.continuous.continuousOn
        hCap.isEmbedding.injective.injOn)
      (image_mono hFZ)
  · intro h F' hF' hF'Z
    by_contra hF'_not_null
    obtain ⟨e₀'⟩ := hF'
    have hex : ∀ w : Circle, ∃ x ∈ Z, j x = (e₀' w).val := fun w => hF'Z (e₀' w).property
    choose φ₀_fun hφ₀_mem hφ₀_eq using hex
    have hφ₀_cont : Continuous φ₀_fun := hCap.isEmbedding.continuous_iff.mpr (by
      have : j ∘ φ₀_fun = fun w => (e₀' w).val := funext hφ₀_eq
      rw [this]
      exact continuous_subtypeVal.comp e₀'.continuous)
    let φ₀ : C(Circle, S) := ⟨φ₀_fun, hφ₀_cont⟩
    have hφ₀_Z : range φ₀ ⊆ closure (⋃₀ ℛ) := by
      rw [← hZ]
      rintro _ ⟨w, rfl⟩
      exact hφ₀_mem w
    obtain ⟨ψ, hψ_sub, hhom_Z⟩ := exists_homotopic_normal_curve_in hS hG hℛ φ₀ hφ₀_Z
    let φ₀' : C(Circle, S') := ⟨fun w => (e₀' w).val, continuous_subtypeVal.comp e₀'.continuous⟩
    let ψ' : C(Circle, S') := ⟨j ∘ ψ, hCap.isEmbedding.continuous.comp ψ.continuous⟩
    have hhom_S' : ClosedCurvesHomotopicIn univ φ₀' ψ' := by
      obtain ⟨H, _, hH0, hH1⟩ := hhom_Z
      refine ⟨⟨j ∘ H, hCap.isEmbedding.continuous.comp H.continuous⟩, fun _ => mem_univ _, ?_, ?_⟩
      · intro w; exact (congrArg j (hH0 w)).trans (hφ₀_eq w)
      · intro w; exact congrArg j (hH1 w)
    have hφ₀'_not_null : ¬ ClosedCurveIsNullHomotopicIn univ φ₀' := fun hnull =>
      hF'_not_null ⟨e₀', hnull⟩
    have hψ'_not_null : ¬ ClosedCurveIsNullHomotopicIn univ ψ' := fun hnull =>
      hφ₀'_not_null (null_of_homotopic subset_rfl hhom_S' hnull)
    obtain ⟨F₁', hF₁'_oarc, hF₁'_sub, hF₁'_not_null⟩ := theorem_11_2_proof hS' ψ' hψ'_not_null
    have hF₁'_range : F₁' ⊆ range j := by
      intro y hy
      obtain ⟨w, rfl⟩ := hF₁'_sub hy
      exact ⟨ψ w, rfl⟩
    let F₁ : Set S := j ⁻¹' F₁'
    have hF₁_oarc : IsOArc F₁ := IsOArc.pull_of_embedding hCap.isEmbedding hF₁'_oarc hF₁'_range
    have hjF₁ : j '' F₁ = F₁' := image_preimage_eq_of_subset hF₁'_range
    have hF₁_Z : F₁ ⊆ Z := by
      rw [hZ]
      intro x hx
      obtain ⟨w, hw⟩ := hF₁'_sub hx
      have hxw : ψ w = x := hCap.isEmbedding.injective hw
      exact hxw ▸ (hψ_sub (mem_range_self w)).1
    have hF₁_norm : G.IsNormal F₁ := by
      rintro x ⟨hxF₁, hxU⟩
      obtain ⟨w, hw⟩ := hF₁'_sub hxF₁
      have hxw : ψ w = x := hCap.isEmbedding.injective hw
      by_contra hxV
      exact (hψ_sub (mem_range_self w)).2 (hxw.symm ▸ ⟨hxU, hxV⟩)
    exact hF₁'_not_null (hjF₁ ▸ h F₁ hF₁_Z hF₁_norm hF₁_oarc)

/-- Every open subset of a surface `S` is locally arc-connected (`IsLocallyArcConnected`). -/
theorem isLocallyArcConnected_of_isOpen (hS : IsSurface S) {Z : Set S} (hZ : IsOpen Z) :
    IsLocallyArcConnected Z := by
  intro x hx A hA hxA
  obtain ⟨W, hW_sub, hxW, hW_open, hW_arc, _, _⟩ :=
    exists_chart_ball_subset hS x (hZ.inter hA) ⟨hx, hxA⟩
  exact ⟨W, hW_sub.trans inter_subset_right, hxW, hW_open,
    (inter_eq_right.mpr (hW_sub.trans inter_subset_left)).symm ▸ hW_arc⟩

/-- Every connected open subset of a surface `S` is arc-connected (`IsArcConnected`). -/
theorem isArcConnected_of_isOpen_of_isConnected (hS : IsSurface S) {Z : Set S}
    (hZ_open : IsOpen Z) (hZ_conn : IsConnected Z) : IsArcConnected Z :=
  theorem_11_4_proof hS hZ_conn (isLocallyArcConnected_of_isOpen hS hZ_open)

/-- For any proper drawing `G` on a connected surface `S`, `G.R` is finite. -/
theorem finite_regions_of_isProper (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) : G.R.Finite := by
  obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, -, -, -, -, -, -, hℛ_map⟩ :=
    exists_capped_drawing hS G hG
  have : T2Space S := hS.2.1
  have : T2Space T := hT.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  have hfinΓ : Γ.R.Finite := finite_R hT Γ
  have hex : ∀ r : G.R, ∃ R' ∈ Γ.R, R' ⊆ j '' (r.val \ bd S) := by
    rintro ⟨r, hr⟩
    obtain ⟨ℛ_T, hℛ_T, -, hsU⟩ := hℛ_map {r} (singleton_subset_iff.mpr hr)
    rw [sUnion_singleton] at hsU
    obtain ⟨x₀, hx₀r⟩ := region_nonempty hr
    have hx₀_cl : x₀ ∈ closure (bd S)ᶜ := mem_closure_compl_bd (hS.2.2 x₀)
    obtain ⟨x, hxr, hx_bd⟩ := mem_closure_iff.mp hx₀_cl r (region_isOpen hr) hx₀r
    have hjx : j x ∈ ⋃₀ ℛ_T := hsU ▸ ⟨x, ⟨hxr, hx_bd⟩, rfl⟩
    obtain ⟨R', hR'ℛ, hjxR'⟩ := mem_sUnion.mp hjx
    exact ⟨R', hℛ_T hR'ℛ, (subset_sUnion_of_mem hR'ℛ).trans (le_of_eq hsU)⟩
  choose f hf_mem hf_sub using hex
  have : Finite Γ.R := hfinΓ.to_subtype
  have h_inj : Function.Injective (fun r : G.R => (⟨f r, hf_mem r⟩ : Γ.R)) := by
    intro r₁ r₂ heq
    have hfeq : f r₁ = f r₂ := congrArg Subtype.val heq
    obtain ⟨y, hy⟩ := region_nonempty (hf_mem r₁)
    obtain ⟨x₁, ⟨hx₁, _⟩, hjx₁⟩ := hf_sub r₁ hy
    obtain ⟨x₂, ⟨hx₂, _⟩, hjx₂⟩ := hf_sub r₂ (hfeq ▸ hy)
    have hxx : x₁ = x₂ := hj.injective (hjx₁.trans hjx₂.symm)
    exact Subtype.ext (region_eq_of_mem r₁.property r₂.property hx₁ (hxx ▸ hx₂))
  exact Finite.of_injective _ h_inj

/-- For any proper drawing `G` on a connected surface `S`, `closure (⋃₀ G.R) = univ`. -/
theorem closure_sUnion_regions_eq_univ (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) : closure (⋃₀ G.R) = univ := by
  obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, hK, hunion, hinter, hΓU, -, -, -⟩ :=
    exists_capped_drawing hS G hG
  have : T2Space S := hS.2.1
  have : T2Space T := hT.2.1
  apply eq_univ_of_forall
  intro x
  rw [mem_closure_iff]
  intro O hO hxO
  have hx_cl : x ∈ closure (bd S)ᶜ := mem_closure_compl_bd (hS.2.2 x)
  obtain ⟨w, hwO, hw_bd⟩ := mem_closure_iff.mp hx_cl O hO hxO
  obtain ⟨W_T, hW_T_open, hW_T_pre⟩ := hj.isInducing.isOpen_iff.mp hO
  have hjw_WT : j w ∈ W_T ∩ Kᶜ := by
    refine ⟨?_, fun hjwK => ?_⟩
    · change w ∈ j ⁻¹' W_T; rwa [hW_T_pre]
    · have : j w ∈ range j ∩ K := ⟨⟨w, rfl⟩, hjwK⟩
      rw [hinter] at this
      obtain ⟨w', hw'bd, hjw'⟩ := this
      exact hw_bd (hj.injective hjw' ▸ hw'bd)
  obtain ⟨y, ⟨hyWT, hyK⟩, hyU⟩ :=
    exists_notMem_U (Γ := Γ) hT (hW_T_open.inter hK.isOpen_compl) ⟨j w, hjw_WT⟩
  have hy_range : y ∈ range j := (hunion.symm ▸ mem_univ y).resolve_right hyK
  obtain ⟨z, rfl⟩ := hy_range
  have hzO : z ∈ O := by rw [← hW_T_pre]; exact hyWT
  have hzU : z ∉ G.U := fun hzG => hyU (hΓU ▸ ⟨z, Or.inl hzG, rfl⟩)
  obtain ⟨r, hr, hzr⟩ := exists_region_of_notMem hzU
  exact ⟨z, hzO, mem_sUnion.mpr ⟨r, hr, hzr⟩⟩

end PaperLib.GraphMinor.GM07
end
