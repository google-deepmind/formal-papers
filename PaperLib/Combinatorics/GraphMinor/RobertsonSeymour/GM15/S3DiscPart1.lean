/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGlue
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.HandleModel
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.AddHandle
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.AddCrosscap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscRemove
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.Theorem65

/-!
# Closed Discs from Regions in Graph Minors XV, Section 3

This file proves that for a 2-cell drawing `H` in a closed connected surface `S` with a respectful
tangle `T` of order `θ ≥ 3`, the closure `closure Λ` of any region `Λ ∈ H.R` whose boundary
`subBd Λ` is an `O`-arc is a closed disc with boundary `subBd Λ`, and the complement of one or two
such regions with disjoint closures is a connected surface whose boundary consists of the
corresponding `O`-arcs.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Topology PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11 PaperLib.GraphMinor.GM14

universe w

variable {S : Type w} [TopologicalSpace S]

/-- Removing one point from `Circle` leaves a preconnected set. -/
theorem isPreconnected_circle_compl_singleton (w₀ : Circle) :
    IsPreconnected ((univ : Set Circle) \ {w₀}) := by
  obtain ⟨t₀, rfl⟩ := ee_surjective w₀
  have hEq : (univ : Set Circle) \ {ee t₀} = ee '' Ioo t₀ (t₀ + 1) := by
    ext w
    constructor
    · rintro ⟨-, hw⟩
      obtain ⟨t, rfl⟩ := ee_surjective w
      let u := t₀ + Int.fract (t - t₀)
      have hu_def : u = t₀ + Int.fract (t - t₀) := rfl
      have hu_eq : ee u = ee t := by
        apply ee_eq_iff.mpr
        refine ⟨-⌊t - t₀⌋, ?_⟩
        rw [hu_def, Int.fract]
        push_cast
        ring
      have h0 : 0 < Int.fract (t - t₀) := by
        refine lt_of_le_of_ne (Int.fract_nonneg (t - t₀)) fun h => hw ?_
        apply mem_singleton_iff.mpr
        rw [← hu_eq, hu_def, ← h, add_zero]
      have h1 : Int.fract (t - t₀) < 1 := Int.fract_lt_one (t - t₀)
      exact ⟨u, ⟨by linarith, by linarith⟩, hu_eq⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨m, hm⟩ := ee_eq_iff.mp (mem_singleton_iff.mp h)
      have hlt1 : (0 : ℝ) < m := by linarith
      have hlt2 : (m : ℝ) < 1 := by linarith
      have hm1 : (0 : ℤ) < m := by exact_mod_cast hlt1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt2
      omega
  rw [hEq]
  exact isPreconnected_Ioo.image ee continuous_ee.continuousOn

/-- Removing a finite set of at most one point from an `O`-arc leaves a preconnected set. -/
theorem IsOArc.isPreconnected_sdiff_of_ncard_le_one {F A : Set S} (hF : IsOArc F)
    (hfin : (A ∩ F).Finite) (hcard : (A ∩ F).ncard ≤ 1) : IsPreconnected (F \ A) := by
  have hEq : F \ A = F \ (A ∩ F) := by
    ext x
    exact ⟨fun ⟨hxF, hxA⟩ => ⟨hxF, fun h => hxA h.1⟩,
      fun ⟨hxF, h⟩ => ⟨hxF, fun hxA => h ⟨hxA, hxF⟩⟩⟩
  rw [hEq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : A ∩ F = ∅ := (ncard_eq_zero hfin).mp h0
    rw [hemp, sdiff_empty]
    exact hF.isPreconnected
  · obtain ⟨x₀, hx₀⟩ := ncard_eq_one.mp h1
    have hx₀F : x₀ ∈ F := by
      have : x₀ ∈ A ∩ F := hx₀ ▸ mem_singleton x₀
      exact this.2
    rw [hx₀]
    obtain ⟨φ⟩ := id hF
    let w₀ : Circle := φ.symm ⟨x₀, hx₀F⟩
    have himg : F \ {x₀} = (fun w : Circle => (φ w).val) '' ((univ : Set Circle) \ {w₀}) := by
      ext x
      constructor
      · rintro ⟨hxF, hne⟩
        refine ⟨φ.symm ⟨x, hxF⟩, ⟨mem_univ _, fun h => hne ?_⟩, ?_⟩
        · have h' := congrArg (fun z : Circle => (φ z).val) (mem_singleton_iff.mp h)
          simp only [w₀, Homeomorph.apply_symm_apply] at h'
          exact mem_singleton_iff.mpr h'
        · change (φ (φ.symm ⟨x, hxF⟩)).val = x
          rw [Homeomorph.apply_symm_apply]
      · rintro ⟨w, ⟨-, hw⟩, rfl⟩
        refine ⟨(φ w).property, fun h => hw ?_⟩
        have hw_eq : (φ w).val = x₀ := mem_singleton_iff.mp h
        apply mem_singleton_iff.mpr
        apply φ.injective
        change φ w = φ (φ.symm ⟨x₀, hx₀F⟩)
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext hw_eq
    rw [himg]
    exact (isPreconnected_circle_compl_singleton w₀).image _
      (continuous_subtypeVal.comp φ.continuous).continuousOn

/-- If `Λ` is an open disc in a connected surface `S` with `Disjoint (closure Λ) (bd S)`,
`IsOArc (closure Λ \ Λ)`, and `(closure Λ)ᶜ.Nonempty`, then every point of `closure Λ \ Λ` lies in
`closure (closure Λ)ᶜ`, and `closure Λ` is a closed disc with boundary `closure Λ \ Λ`. -/
theorem closure_disc_of_compl_nonempty [ConnectedSpace S] (hS : IsSurface S)
    {Λ : Set S} (hΛ : IsOpenDisc Λ) (hbd : Disjoint (closure Λ) (bd S))
    (hF : IsOArc (closure Λ \ Λ)) (hcompl : (closure Λ)ᶜ.Nonempty) :
    (∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ) ∧
      IsClosedDisc (closure Λ) ∧ discBd (closure Λ) = closure Λ \ Λ := by
  classical
  have ht2 : T2Space S := hS.2.1
  have hΛo : IsOpen Λ := hΛ.1
  obtain ⟨φ₀⟩ := id hF
  have hneΛ : (closure Λ).Nonempty := ⟨(φ₀ 1).val, (φ₀ 1).property.1⟩
  have hfr_ne : (frontier (closure Λ)).Nonempty := by
    by_contra hfr_emp
    have hclop : IsClopen (closure Λ) :=
      isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hfr_emp)
    have huniv : closure Λ = univ := hclop.eq_univ hneΛ
    obtain ⟨z, hz⟩ := hcompl
    exact hz (huniv ▸ mem_univ z)
  obtain ⟨x₀, hx₀_cl, hx₀_nint⟩ := hfr_ne
  rw [closure_closure] at hx₀_cl
  have hx₀_out : x₀ ∈ closure (closure Λ)ᶜ := by
    rw [closure_compl]
    exact hx₀_nint
  have hx₀_nΛ : x₀ ∉ Λ := fun hxΛ => hx₀_nint (interior_maximal subset_closure hΛo hxΛ)
  have hx₀_C : x₀ ∈ closure Λ \ Λ := ⟨hx₀_cl, hx₀_nΛ⟩
  set C : Set S := closure Λ \ Λ with hC_def
  have hbC : Disjoint C (bd S) := hbd.mono_left sdiff_subset
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsplit, -⟩ := exists_cut_loop hS hF hbC
  have hcY : CompactSpace Y := hY.1
  have hcl : IsClosedMap ψ := hψ.1.isClosedMap
  have hsurj := hψ.2.1
  have hc := hψ.1
  have hbdC : ψ ⁻¹' C ⊆ bd Y := hψ.2.2.2.2
  set O₁ : Set Y := ψ ⁻¹' Λ with hO₁
  set O₂ : Set Y := ψ ⁻¹' (closure Λ)ᶜ with hO₂
  have hO₁o : IsOpen O₁ := hΛo.preimage hc
  have hO₂o : IsOpen O₂ := isClosed_closure.isOpen_compl.preimage hc
  have hcover : ∀ y : Y, y ∈ O₁ ∨ y ∈ O₂ ∨ y ∈ ψ ⁻¹' C := fun y => by
    by_cases h1 : ψ y ∈ Λ
    · exact Or.inl h1
    · by_cases h2 : ψ y ∈ closure Λ
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl h2)
  have hdis12 : Disjoint O₁ O₂ :=
    disjoint_left.mpr fun y hy1 hy2 => hy2 (subset_closure hy1)
  have key : ∀ y ∈ ψ ⁻¹' C, y ∉ closure O₁ ∨ y ∉ closure O₂ := by
    intro y hy
    obtain ⟨V, P, hV, hyV, -, hPV, hPc, hPi, hVc⟩ :=
      (hY.2.2 y).exists_half isOpen_univ (mem_univ y)
    have hsub : P ⊆ O₁ ∪ O₂ := fun z hz => by
      rcases hcover z with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hPi z hz) (hbdC h)
    rcases hPc.subset_or_subset hO₁o hO₂o hdis12 hsub with h | h
    · right
      intro hcl2
      obtain ⟨z, ⟨hz1, hz2⟩⟩ :=
        mem_closure_iff_nhds.mp hcl2 _ (hV.mem_nhds hyV) |>.imp fun _ h => h
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hVc hz1) _ hO₂o hz2
      exact disjoint_left.mp hdis12 (h hw2) hw1
    · left
      intro hcl1
      obtain ⟨z, ⟨hz1, hz2⟩⟩ :=
        mem_closure_iff_nhds.mp hcl1 _ (hV.mem_nhds hyV) |>.imp fun _ h => h
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hVc hz1) _ hO₁o hz2
      exact disjoint_left.mp hdis12 hw1 (h hw2)
  set N₁ : Set Y := (closure O₂)ᶜ with hN₁
  set N₂ : Set Y := (closure O₁)ᶜ with hN₂
  have hN₁o : IsOpen N₁ := isClosed_closure.isOpen_compl
  have hN₂o : IsOpen N₂ := isClosed_closure.isOpen_compl
  have hN₁s : ∀ y ∈ N₁, y ∈ O₁ ∨ y ∈ ψ ⁻¹' C := fun y hy => by
    rcases hcover y with h | h | h
    · exact Or.inl h
    · exact absurd (subset_closure h) hy
    · exact Or.inr h
  have hNd : Disjoint N₁ N₂ := by
    refine disjoint_left.mpr fun y h3 h4 => ?_
    have hN : IsOpen (N₁ ∩ N₂) := hN₁o.inter hN₂o
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp (mem_closure_compl_bd (hY.2.2 y)) _ hN ⟨h3, h4⟩
    rcases hN₁s z hz.1 with h | h
    · exact hz.2 (subset_closure h)
    · exact hz' (hbdC h)
  have hkey2 : ψ ⁻¹' C ⊆ N₁ ∪ N₂ := fun y hy => by
    rcases key y hy with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hN₂_cl : N₂ ⊆ closure O₂ := fun y hy => by
    have hbd_compl : (bd Y)ᶜ ⊆ O₁ ∪ O₂ := fun z hz => by
      rcases hcover z with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hbdC h) hz
    have hcl_u : y ∈ closure O₁ ∪ closure O₂ := by
      rw [← closure_union]
      exact closure_mono hbd_compl (mem_closure_compl_bd (hY.2.2 y))
    exact hcl_u.resolve_left hy
  have hy₀_ex : ∃ y₀ ∈ ψ ⁻¹' C, y₀ ∈ N₂ := by
    have h3 : (closure Λ)ᶜ ⊆ ψ '' closure O₂ := fun z hz => by
      obtain ⟨y, rfl⟩ := hsurj z
      exact ⟨y, subset_closure hz, rfl⟩
    have h4 : x₀ ∈ ψ '' closure O₂ := (hcl _ isClosed_closure).closure_subset_iff.mpr h3 hx₀_out
    obtain ⟨y₀, hy₀_cl, rfl⟩ := h4
    rcases hkey2 hx₀_C with h | h
    · exact absurd hy₀_cl h
    · exact ⟨y₀, hx₀_C, h⟩
  obtain ⟨y₀, hy₀C, hy₀N₂⟩ := hy₀_ex
  have hout : ∀ x ∈ C, x ∈ closure (closure Λ)ᶜ := by
    have himg_cl : ψ '' closure O₂ ⊆ closure (closure Λ)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      have hsub : ψ '' O₂ ⊆ (closure Λ)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        exact hz
      exact closure_mono hsub (image_closure_subset_closure_image hc ⟨y, hy, rfl⟩)
    intro x hx
    rcases hsplit with ⟨X, X', -, hXX', hXO, hX'O, hbijX, hbijX'⟩ | hO_pre
    · have hy₀XX' : y₀ ∈ X ∪ X' := hXX'.symm ▸ hy₀C
      rcases hy₀XX' with hy₀X | hy₀X'
      · have hX_sub : X ⊆ N₂ :=
          hXO.isPreconnected.subset_right_of_subset_union hN₁o hN₂o hNd
            (subset_union_left.trans (hXX' ▸ hkey2)) ⟨y₀, hy₀X, hy₀N₂⟩
        obtain ⟨y, hyX, rfl⟩ := hbijX.surjOn hx
        exact himg_cl ⟨y, hN₂_cl (hX_sub hyX), rfl⟩
      · have hX'_sub : X' ⊆ N₂ :=
          hX'O.isPreconnected.subset_right_of_subset_union hN₁o hN₂o hNd
            (subset_union_right.trans (hXX' ▸ hkey2)) ⟨y₀, hy₀X', hy₀N₂⟩
        obtain ⟨y, hyX', rfl⟩ := hbijX'.surjOn hx
        exact himg_cl ⟨y, hN₂_cl (hX'_sub hyX'), rfl⟩
    · have hpre_sub : ψ ⁻¹' C ⊆ N₂ :=
        hO_pre.isPreconnected.subset_right_of_subset_union hN₁o hN₂o hNd hkey2 ⟨y₀, hy₀C, hy₀N₂⟩
      obtain ⟨y, rfl⟩ := hsurj x
      exact himg_cl ⟨y, hN₂_cl (hpre_sub hx), rfl⟩
  exact ⟨hout, closure_disc hS hΛ hbd hF hout⟩

/-- In a 2-cell drawing `H` in a closed connected surface `S` with a respectful tangle `T` of
order `θ ≥ 3`, every region `Λ ∈ H.R` whose boundary `subBd Λ` is an `O`-arc has
`(closure Λ)ᶜ.Nonempty`. -/
theorem compl_closure_nonempty_of_region_tangle [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 3 ≤ θ)
    {Λ : Set S} (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) :
    (closure Λ)ᶜ.Nonempty := by
  classical
  have : T2Space S := hS.2.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  by_contra hcompl
  have hcl_univ : closure Λ = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hcompl)
  have hΛo : IsOpen Λ := GM11.region_isOpen hΛ
  have hsubBd_eq : subBd Λ = closure Λ \ Λ := by
    rw [subBd_eq_frontier, hΛo.frontier_eq]
  have hHU_eq : H.U = subBd Λ := by
    apply subset_antisymm
    · intro x hx
      rw [hsubBd_eq, hcl_univ]
      exact ⟨mem_univ x, fun hxΛ => GM11.region_subset hΛ hxΛ hx⟩
    · intro x hx
      rw [hsubBd_eq] at hx
      by_contra hxU
      obtain ⟨r, hr, hxr⟩ := GM11.exists_region_of_notMem hxU
      obtain ⟨y, hyr, hyΛ⟩ := mem_closure_iff.mp hx.1 r (GM11.region_isOpen hr) hxr
      have hrΛ := GM11.region_eq_of_mem hr hΛ hyr hyΛ
      exact hx.2 (hrΛ ▸ hxr)
  have hall_R : ∀ r ∈ H.R, r = Λ := fun r hr => by
    obtain ⟨x, hxr⟩ := GM11.region_nonempty hr
    have hxcl : x ∈ closure Λ := hcl_univ ▸ mem_univ x
    obtain ⟨y, hyr, hyΛ⟩ := mem_closure_iff.mp hxcl r (GM11.region_isOpen hr) hxr
    exact GM11.region_eq_of_mem hr hΛ hyr hyΛ
  obtain ⟨K, hK⟩ := GM11.exists_radialDrawing hS hT.1
  have hpre : GM11.PreRad (PaintingOrDrawing.drawing H) K := ⟨hK.1, hK.2.1⟩
  have hmax : GM11.RadMax (PaintingOrDrawing.drawing H) K := hK.2.2
  obtain ⟨ins, hins⟩ := exists_derivedSlope hT hK.2.1
  have hE : H.E.Nonempty := edges_nonempty_of_tangle hS hT (by omega)
  have hpretangle : GM11.IsPretangle H.toHypergraph θ T :=
    ⟨hT.2.1.one_le, hT.2.1.isSeparation, hT.2.1.order_lt, hT.2.1.axiom1, hT.2.1.axiom2⟩
  have heven : IsEvenSlope K (2 * θ) ins :=
    (GM11.theorem_6_5_proof hS hE hpretangle hT.2.2 hK hins).1 hT.2.1
  obtain ⟨c₀, ⟨hc₀Λ, hc₀V⟩, -⟩ := hK.2.1.2.2.1 Λ hΛ
  have hKV_diff : K.V \ H.V ⊆ {c₀} := by
    rintro w ⟨hwV, hwn⟩
    obtain ⟨r, hr, hwr⟩ := hK.2.1.2.2.2.1 w ⟨hwV, hwn⟩
    rw [hall_R r hr] at hwr
    exact mem_singleton_iff.mpr (GM11.hub_unique hpre hΛ hc₀Λ hc₀V hwr hwV)
  obtain ⟨e₀, he₀⟩ := id hE
  obtain ⟨p₀, hp₀⟩ := he₀.1
  have hp₀K : p₀ ∉ K.U :=
    disjoint_left.mp (GM11.edge_disjoint hpre he₀) hp₀
  obtain ⟨s, hs, hp₀s⟩ := exists_region_of_notMem hp₀K
  have he₀s : e₀ ⊆ s :=
    subset_region hs he₀.2.2.1.isConnected.isPreconnected (GM11.edge_disjoint hpre he₀) hp₀ hp₀s
  have hperim : GM11.perimeterLength K s < 2 * θ :=
    (GM11.perimeterLength_le_four hpre hS hmax hE hs).trans_lt (by omega)
  obtain ⟨C_s, hCs_circ, hCs_sub, hCs_len, hs_sub⟩ := heven s hs hperim
  obtain ⟨hΔ_disc, hΔ_bd, hΔ_mem⟩ := hins C_s hCs_circ hCs_sub hCs_len
  have hbip := GM11.bipartite_of_preRadial hK.2.1
  have hbC : ∀ e x y, C_s.toGraph.IsLink e x y → (x ∈ K.V \ H.V ↔ y ∉ K.V \ H.V) := by
    intro e x y hl
    have hlinkK : K.toGraph.IsLink e x y := by
      refine ⟨hCs_sub.2 hl.1, hCs_sub.1 hl.2.1, hCs_sub.1 hl.2.2.1, ?_⟩
      rw [← hCs_sub.closure_inter_V hl.1]
      exact hl.2.2.2
    have hxy := hbip e x y hlinkK
    have hxK : x ∈ K.V := hCs_sub.1 hl.2.1
    have hyK : y ∈ K.V := hCs_sub.1 hl.2.2.1
    simp only [mem_sdiff, hxK, hyK, true_and]
    tauto
  obtain ⟨u₀, W, ⟨hnd, hed⟩, hpos, hCV, hCE⟩ := id hCs_circ
  have hlenW : C_s.length = W.length := by
    rw [Drawing.length, hCE]
    have h : {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set S)) := by ext; simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hed]
    rfl
  have hcW := GM11.two_mul_count_le (K.V \ H.V) hbC W
  have htail_sub : ((W.support.tail.filter (· ∈ K.V \ H.V)).toFinset : Set S) ⊆ {c₀} := by
    intro x hx
    have hx' : x ∈ W.support.tail ∧ x ∈ K.V \ H.V := by simpa using hx
    exact hKV_diff hx'.2
  have hcount_le : W.support.tail.countP (· ∈ K.V \ H.V) ≤ 1 := by
    have hf : (W.support.tail.filter (· ∈ K.V \ H.V)).Nodup := hnd.filter _
    have hle := ncard_le_ncard htail_sub (finite_singleton c₀)
    rw [ncard_coe_finset, List.toFinset_card_of_nodup hf, ← List.countP_eq_length_filter,
      ncard_singleton] at hle
    exact hle
  obtain ⟨_, _, hcard2⟩ := circuit_props_of_preRadial hK.2.1 hCs_circ hCs_sub
  have hcard_HV : (C_s.U ∩ H.V).ncard ≤ 1 := by omega
  have hinter_eq : C_s.U ∩ subBd Λ = C_s.U ∩ H.V := by
    rw [← hHU_eq]
    ext x
    constructor
    · rintro ⟨hxC, hxH⟩
      have : x ∈ (PaintingOrDrawing.drawing H).U ∩ K.U := ⟨hxH, hCs_sub.U_subset hxC⟩
      rw [hK.2.1.1] at this
      exact ⟨hxC, this⟩
    · rintro ⟨hxC, hxV⟩
      exact ⟨hxC, H.V_subset_U hxV⟩
  have hcard_bd : (C_s.U ∩ subBd Λ).ncard ≤ 1 := by
    rw [hinter_eq]
    exact hcard_HV
  have hfin_bd : (C_s.U ∩ subBd Λ).Finite := by
    rw [hinter_eq]
    exact H.finite_V.subset inter_subset_right
  have hconn_sdiff : IsPreconnected (subBd Λ \ C_s.U) :=
    IsOArc.isPreconnected_sdiff_of_ncard_le_one hOArc hfin_bd hcard_bd
  have hfr_ins : frontier (ins C_s) = C_s.U := by
    rw [← subBd_eq_frontier, hΔ_bd]
  have hdis_fr : Disjoint (subBd Λ \ C_s.U) (frontier (ins C_s)) := by
    rw [hfr_ins]
    exact disjoint_sdiff_left
  have hp₀_sdiff : p₀ ∈ subBd Λ \ C_s.U :=
    ⟨hHU_eq ▸ (he₀.2.1 hp₀).1, fun h => hp₀K (hCs_sub.U_subset h)⟩
  have hp₀_ins : p₀ ∈ ins C_s := hs_sub (he₀s hp₀)
  have hsub_ins : subBd Λ \ C_s.U ⊆ ins C_s :=
    (GM11.subset_or_disjoint_of_frontier hΔ_disc.isCompact.isClosed hconn_sdiff
        hdis_fr).resolve_right
      fun hd => disjoint_left.mp hd hp₀_sdiff hp₀_ins
  have hHU_sub_ins : H.U ⊆ ins C_s := by
    rw [hHU_eq]
    intro x hx
    by_cases hxC : x ∈ C_s.U
    · rw [← hfr_ins] at hxC
      exact hΔ_disc.isCompact.isClosed.frontier_subset hxC
    · exact hsub_ins ⟨hx, hxC⟩
  refine hT.2.1.axiom2 hΔ_mem hΔ_mem hΔ_mem (Hypergraph.ext ?_ ?_ ?_) |>.elim
  · ext v
    exact ⟨by rintro ((h | h) | h) <;> exact h.1,
      fun hv => Or.inl (Or.inl ⟨hv, hHU_sub_ins (H.V_subset_U hv)⟩)⟩
  · ext e
    exact ⟨by rintro ((h | h) | h) <;> exact h.1,
      fun he => Or.inl (Or.inl ⟨he, fun x hx => hHU_sub_ins ((he.2.1 hx).1)⟩)⟩
  · funext e v
    apply propext
    exact ⟨by rintro ((h | h) | h) <;> exact h.1,
      fun hi => Or.inl (Or.inl ⟨hi,
        fun x hx => hHU_sub_ins ((hi.1.2.1 hx).1),
        hHU_sub_ins (H.V_subset_U hi.2.1)⟩)⟩

/-- In a 2-cell drawing `H` in a closed connected surface `S` with a respectful tangle `T` of
order `θ ≥ 3`, the closure `closure Λ` of any region `Λ ∈ H.R` whose boundary `subBd Λ` is an
`O`-arc is a closed disc with boundary `subBd Λ` and interior `Λ`. -/
theorem isClosedDisc_closure_of_region_tangle [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 3 ≤ θ)
    {Λ : Set S} (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) :
    (∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ) ∧
      IsClosedDisc (closure Λ) ∧ discBd (closure Λ) = subBd Λ ∧
      subBd (closure Λ) = subBd Λ ∧ discInt (closure Λ) = Λ := by
  have : T2Space S := hS.2.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hS_surf : IsSurface S := IsClosedSurface.isSurface hS
  have hbd_empty : bd S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS.2.2 x)
  have hΛ_open : IsOpen Λ := GM11.region_isOpen hΛ
  have hΛ_disc : IsOpenDisc Λ := hT.1.2 Λ hΛ
  have hsubBd_eq : closure Λ \ Λ = subBd Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  have hbd_disj : Disjoint (closure Λ) (bd S) := by
    rw [hbd_empty]
    exact disjoint_empty _
  have hcompl := compl_closure_nonempty_of_region_tangle hS hT hθ hΛ hOArc
  obtain ⟨hout, hCD, hdiscBd⟩ :=
    closure_disc_of_compl_nonempty hS_surf hΛ_disc hbd_disj (hsubBd_eq ▸ hOArc) hcompl
  rw [hsubBd_eq] at hdiscBd
  have hsubBd_cl : subBd (closure Λ) = subBd Λ := by
    rw [subBd_eq_frontier, GM11.IsClosedDisc.frontier_eq_discBd hS hCD, hdiscBd]
  have hdiscInt : discInt (closure Λ) = Λ := by
    rw [discInt, hdiscBd, ← hsubBd_eq]
    ext x
    simp only [mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hx, h⟩ => h hx, fun hx => ⟨subset_closure hx, fun _ => hx⟩⟩
  exact ⟨hout, hCD, hdiscBd, hsubBd_cl, hdiscInt⟩

private lemma isManifoldPoint_of_open_nhd {A B U : Set S} (hU : IsOpen U)
    (hUA : A ∩ U = B ∩ U) {x : ↥A} (hxU : x.val ∈ U) (hxB : x.val ∈ B)
    (hm : IsManifoldPoint (⟨x.val, hxB⟩ : ↥B)) : IsManifoldPoint x := by
  have hUA' : IsOpen (Subtype.val ⁻¹' U : Set ↥A) := hU.preimage continuous_subtypeVal
  have hUB' : IsOpen (Subtype.val ⁻¹' U : Set ↥B) := hU.preimage continuous_subtypeVal
  let e : ↥(Subtype.val ⁻¹' U : Set ↥A) ≃ₜ ↥(Subtype.val ⁻¹' U : Set ↥B) :=
    { toFun := fun z => ⟨⟨z.val.val,
        ((Set.ext_iff.mp hUA z.val.val).mp ⟨z.val.property, z.property⟩).1⟩, z.property⟩
      invFun := fun z => ⟨⟨z.val.val,
          ((Set.ext_iff.mp hUA z.val.val).mpr ⟨z.val.property, z.property⟩).1⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) _ }
  have h1 : IsManifoldPoint (⟨⟨x.val, hxB⟩, hxU⟩ : ↥(Subtype.val ⁻¹' U : Set ↥B)) :=
    isManifoldPoint_sub hUB' hm
  have h2 : IsManifoldPoint (⟨x, hxU⟩ : ↥(Subtype.val ⁻¹' U : Set ↥A)) :=
    (isManifoldPoint_iff_of_isOpenEmbedding e.isOpenEmbedding).mp h1
  exact isManifoldPoint_of_isOpenEmbedding hUA'.isOpenEmbedding_subtypeVal h2

/-- Removing an open set `Λ` with `IsOArc (subBd Λ)` and `∀ x ∈ closure Λ \ Λ, x ∈ closure (closure
Λ)ᶜ`
from a closed connected surface `S` gives a connected surface `↥(univ \ Λ)` with boundary
`Subtype.val ⁻¹' subBd Λ`, which is an `O`-arc. -/
theorem compl_open_isSurface [ConnectedSpace S] (hS : IsClosedSurface S)
    {Λ : Set S} (hΛ_open : IsOpen Λ) (hOArc : IsOArc (subBd Λ))
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ) :
    IsSurface ↥(univ \ Λ : Set S) ∧ ConnectedSpace ↥(univ \ Λ : Set S) ∧
      bd ↥(univ \ Λ : Set S) = Subtype.val ⁻¹' subBd Λ ∧
      IsOArc (bd ↥(univ \ Λ : Set S)) := by
  have : T2Space S := hS.2.1
  have : CompactSpace S := hS.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hS_surf : IsSurface S := IsClosedSurface.isSurface hS
  have hbd_empty : bd S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS.2.2 x)
  have hsubBd_eq : closure Λ \ Λ = subBd Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  have hsurf_compl : IsSurface ↥(Λᶜ : Set S) :=
    compl_surface hS_surf hbd_empty hΛ_open (hsubBd_eq.symm ▸ hOArc) hout
  have hset_eq : (Λᶜ : Set S) = univ \ Λ := compl_eq_univ_sdiff Λ
  let e : ↥(Λᶜ : Set S) ≃ₜ ↥(univ \ Λ : Set S) := Homeomorph.setCongr hset_eq
  have hsurf : IsSurface ↥(univ \ Λ : Set S) := isSurface_of_homeo e hsurf_compl
  have hbd : bd ↥(univ \ Λ : Set S) = Subtype.val ⁻¹' subBd Λ := by
    ext x
    have hx := bd_subset_iff hS.2.2 x
    have hcompl_eq : (univ \ Λ : Set S)ᶜ = Λ := by
      ext z; simp
    rw [hx, hcompl_eq, mem_preimage, ← hsubBd_eq]
    exact ⟨fun h => ⟨h, x.property.2⟩, fun h => h.1⟩
  have hval : IsEmbedding (Subtype.val : ↥(univ \ Λ : Set S) → S) := IsEmbedding.subtypeVal
  have himg_bd : Subtype.val '' bd ↥(univ \ Λ : Set S) = subBd Λ := by
    rw [hbd, Subtype.image_preimage_coe]
    refine inter_eq_right.mpr fun x hx => ⟨mem_univ x, ?_⟩
    have hx' : x ∈ closure Λ \ Λ := hsubBd_eq.symm ▸ hx
    exact hx'.2
  have hOArc_bd : IsOArc (bd ↥(univ \ Λ : Set S)) :=
    isOArc_of_image hval (himg_bd ▸ hOArc)
  obtain ⟨φ⟩ := id hOArc
  have hmeet : closure Λ ∩ (univ \ Λ) = subBd Λ := by
    rw [← hsubBd_eq]
    ext z
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, mem_univ z, h2⟩⟩
  have hφ_not_Λ : (φ 1).val ∉ Λ := by
    have hmem : (φ 1).val ∈ closure Λ \ Λ := hsubBd_eq.symm ▸ (φ 1).property
    exact hmem.2
  have hconn : ConnectedSpace ↥(univ \ Λ : Set S) := by
    refine connected_compl (isClosed_univ.sdiff hΛ_open) ⟨(φ 1).val, mem_univ _, hφ_not_Λ⟩
      (𝓖 := {closure Λ}) (by simp) ?_ ?_ ?_ ?_ ?_
    · rintro G rfl
      exact isClosed_closure
    · rintro G rfl
      rw [hmeet]
      exact hOArc.isPreconnected
    · rintro G rfl
      rw [hmeet]
      exact ⟨(φ 1).val, (φ 1).property⟩
    · rintro G rfl G' rfl hne
      exact absurd rfl hne
    · rw [eq_univ_iff_forall]
      intro z
      by_cases hz : z ∈ Λ
      · exact Or.inr ⟨closure Λ, mem_singleton _, subset_closure hz⟩
      · exact Or.inl ⟨mem_univ z, hz⟩
  exact ⟨hsurf, hconn, hbd, hOArc_bd⟩

/-- Removing one region `Λ ∈ H.R` with `IsOArc (subBd Λ)` from `S` gives a connected surface
`↥(univ \ Λ)` with boundary `Subtype.val ⁻¹' subBd Λ`, which is an `O`-arc. -/
theorem compl_region_isSurface [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 3 ≤ θ)
    {Λ : Set S} (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) :
    IsSurface ↥(univ \ Λ : Set S) ∧ ConnectedSpace ↥(univ \ Λ : Set S) ∧
      bd ↥(univ \ Λ : Set S) = Subtype.val ⁻¹' subBd Λ ∧
      IsOArc (bd ↥(univ \ Λ : Set S)) := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hout, _, _, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hT hθ hΛ hOArc
  exact compl_open_isSurface hS (GM11.region_isOpen hΛ) hOArc hout

/-- Removing two open sets `Λ₁, Λ₂` with disjoint closures and `O`-arc boundaries from `S`
gives a connected surface `↥(univ \ (Λ₁ ∪ Λ₂))` with boundary
`Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂)`. -/
theorem compl_two_open_isSurface [ConnectedSpace S] (hS : IsClosedSurface S)
    {Λ₁ Λ₂ : Set S} (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hout₁ : ∀ x ∈ closure Λ₁ \ Λ₁, x ∈ closure (closure Λ₁)ᶜ)
    (hout₂ : ∀ x ∈ closure Λ₂ \ Λ₂, x ∈ closure (closure Λ₂)ᶜ)
    (hdisj_cl : Disjoint (closure Λ₁) (closure Λ₂)) :
    IsSurface ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ∧
      ConnectedSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ∧
      bd ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) = Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂) := by
  have : T2Space S := hS.2.1
  have : CompactSpace S := hS.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hsurf₁, _, _, _⟩ := compl_open_isSurface hS hΛ₁_open hOArc₁ hout₁
  obtain ⟨hsurf₂, _, _, _⟩ := compl_open_isSurface hS hΛ₂_open hOArc₂ hout₂
  have hsubBd₁_eq : closure Λ₁ \ Λ₁ = subBd Λ₁ := by
    rw [subBd_eq_frontier, hΛ₁_open.frontier_eq]
  have hsubBd₂_eq : closure Λ₂ \ Λ₂ = subBd Λ₂ := by
    rw [subBd_eq_frontier, hΛ₂_open.frontier_eq]
  have hcl₁₂ : IsClosed (univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isClosed_univ.sdiff (hΛ₁_open.union hΛ₂_open)
  have hsurf : IsSurface ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) := by
    refine ⟨isCompact_iff_compactSpace.mp hcl₁₂.isCompact, inferInstance, fun x => ?_⟩
    by_cases hx₂ : x.val ∈ closure Λ₂
    · have hx₁ : x.val ∈ (closure Λ₁)ᶜ :=
        fun h1 => disjoint_left.mp hdisj_cl h1 hx₂
      have hxB₂ : x.val ∈ (univ \ Λ₂ : Set S) := ⟨mem_univ _, fun h => x.property.2 (Or.inr h)⟩
      refine isManifoldPoint_of_open_nhd isClosed_closure.isOpen_compl ?_ hx₁ hxB₂ (hsurf₂.2.2 _)
      ext z
      exact ⟨fun ⟨⟨_, hz⟩, hzc⟩ => ⟨⟨mem_univ z, fun h => hz (Or.inr h)⟩, hzc⟩,
        fun ⟨⟨_, hz⟩, hzc⟩ => ⟨⟨mem_univ z, fun h => h.elim (fun h1 => hzc (subset_closure h1)) hz⟩,
            hzc⟩⟩
    · have hxB₁ : x.val ∈ (univ \ Λ₁ : Set S) := ⟨mem_univ _, fun h => x.property.2 (Or.inl h)⟩
      refine isManifoldPoint_of_open_nhd isClosed_closure.isOpen_compl ?_ hx₂ hxB₁ (hsurf₁.2.2 _)
      ext z
      exact ⟨fun ⟨⟨_, hz⟩, hzc⟩ => ⟨⟨mem_univ z, fun h => hz (Or.inl h)⟩, hzc⟩,
        fun ⟨⟨_, hz⟩, hzc⟩ => ⟨⟨mem_univ z, fun h => h.elim hz (fun h2 => hzc (subset_closure h2))⟩,
            hzc⟩⟩
  have hbd : bd ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) = Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂) := by
    ext x
    have hx := bd_subset_iff hS.2.2 x
    have hcompl_eq : (univ \ (Λ₁ ∪ Λ₂) : Set S)ᶜ = Λ₁ ∪ Λ₂ := by
      rw [← compl_eq_univ_sdiff, compl_compl]
    rw [hx, hcompl_eq, closure_union, mem_preimage, mem_union, ← hsubBd₁_eq, ← hsubBd₂_eq]
    exact ⟨fun h => h.imp (fun h1 => ⟨h1, fun h' => x.property.2 (Or.inl h')⟩)
        (fun h2 => ⟨h2, fun h' => x.property.2 (Or.inr h')⟩),
      fun h => h.imp And.left And.left⟩
  obtain ⟨φ₁⟩ := id hOArc₁
  obtain ⟨φ₂⟩ := id hOArc₂
  have hmeet₁ : closure Λ₁ ∩ (univ \ (Λ₁ ∪ Λ₂)) = subBd Λ₁ := by
    rw [← hsubBd₁_eq]
    ext z
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, fun h => h2 (Or.inl h)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, mem_univ z, fun h =>
        h.elim h2 fun h' => disjoint_left.mp hdisj_cl h1 (subset_closure h')⟩⟩
  have hmeet₂ : closure Λ₂ ∩ (univ \ (Λ₁ ∪ Λ₂)) = subBd Λ₂ := by
    rw [← hsubBd₂_eq]
    ext z
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, fun h => h2 (Or.inr h)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, mem_univ z, fun h =>
        h.elim (fun h' => disjoint_left.mp hdisj_cl (subset_closure h') h1) h2⟩⟩
  have hconn : ConnectedSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) := by
    have hmem₁ : (φ₁ 1).val ∈ closure Λ₁ ∩ (univ \ (Λ₁ ∪ Λ₂)) := by
      rw [hmeet₁]
      exact (φ₁ 1).property
    refine connected_compl (isClosed_univ.sdiff (hΛ₁_open.union hΛ₂_open))
      ⟨(φ₁ 1).val, hmem₁.2⟩ (𝓖 := {closure Λ₁, closure Λ₂}) (by simp) ?_ ?_ ?_ ?_ ?_
    · rintro G (rfl | rfl) <;> exact isClosed_closure
    · rintro G (rfl | rfl)
      · rw [hmeet₁]; exact hOArc₁.isPreconnected
      · rw [hmeet₂]; exact hOArc₂.isPreconnected
    · rintro G (rfl | rfl)
      · rw [hmeet₁]; exact ⟨(φ₁ 1).val, (φ₁ 1).property⟩
      · rw [hmeet₂]; exact ⟨(φ₂ 1).val, (φ₂ 1).property⟩
    · rintro G (rfl | rfl) G' (rfl | rfl) hne
      · exact absurd rfl hne
      · exact hdisj_cl
      · exact hdisj_cl.symm
      · exact absurd rfl hne
    · rw [eq_univ_iff_forall]
      intro z
      by_cases h1 : z ∈ Λ₁
      · exact Or.inr ⟨closure Λ₁, Or.inl rfl, subset_closure h1⟩
      · by_cases h2 : z ∈ Λ₂
        · exact Or.inr ⟨closure Λ₂, Or.inr rfl, subset_closure h2⟩
        · exact Or.inl ⟨mem_univ z, fun h => h.elim h1 h2⟩
  exact ⟨hsurf, hconn, hbd⟩

/-- Removing two regions `Λ₁, Λ₂ ∈ H.R` with disjoint closures and `O`-arc boundaries from `S`
gives a connected surface `↥(univ \ (Λ₁ ∪ Λ₂))` with boundary
`Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂)`. -/
theorem compl_two_regions_isSurface [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 3 ≤ θ)
    {Λ₁ Λ₂ : Set S} (hΛ₁ : Λ₁ ∈ H.R) (hΛ₂ : Λ₂ ∈ H.R)
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hdisj_cl : Disjoint (closure Λ₁) (closure Λ₂)) :
    IsSurface ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ∧
      ConnectedSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ∧
      bd ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) = Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂) := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hout₁, _, _, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hT hθ hΛ₁ hOArc₁
  obtain ⟨hout₂, _, _, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hT hθ hΛ₂ hOArc₂
  exact compl_two_open_isSurface hS (GM11.region_isOpen hΛ₁) (GM11.region_isOpen hΛ₂)
    hOArc₁ hOArc₂ hout₁ hout₂ hdisj_cl

/-- For any region `Λ ∈ H.R` whose boundary `subBd Λ` is an `O`-arc, `H.interSet (subBd Λ)` is a
circuit of `H` with `(H.interSet (subBd Λ)).U = subBd Λ` and
`(H.interSet (subBd Λ)).V = H.V ∩ subBd Λ`. -/
theorem interSet_subBd_isCircuit_and_U_eq [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {Λ : Set S}
    (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) :
    (H.interSet (subBd Λ)).IsCircuit ∧
      (H.interSet (subBd Λ)).U = subBd Λ ∧
      (H.interSet (subBd Λ)).V = H.V ∩ subBd Λ := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hSubBd_U : subBd Λ ⊆ H.U := by
    intro z hz
    by_contra hz_not_U
    obtain ⟨r, hr, hzr⟩ := GM11.exists_region_of_notMem hz_not_U
    obtain ⟨w, hwr, hwΛ⟩ := mem_closure_iff.mp hz.1 r (GM11.region_isOpen hr) hzr
    have hrΛ : r = Λ := GM11.region_eq_of_mem hr hΛ hwr hwΛ
    have hzΛ : z ∈ Λ := hrΛ ▸ hzr
    have hz_fr : z ∈ frontier Λ := subBd_eq_frontier Λ ▸ hz
    exact ((GM11.region_isOpen hΛ).interior_eq ▸ hz_fr.2) hzΛ
  have hcl_bd : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
  obtain ⟨C_bd, hC_bd, hCH_bd, hCU_bd⟩ := exists_circuit_of_oArc hOArc hSubBd_U
  have hEq_C : H.interSet (subBd Λ) = C_bd := by
    refine Drawing.ext_of_V_E ?_ ?_
    · rw [interSet_V_of_isClosed H hcl_bd]
      ext x
      simp only [mem_inter_iff]
      refine ⟨fun ⟨hxV, hxbd⟩ => ?_, fun hxC => ⟨hCH_bd.1 hxC, hCU_bd ▸ C_bd.V_subset_U hxC⟩⟩
      by_contra hxnot
      obtain ⟨e, heC, hxe⟩ := C_bd.exists_edge_of_mem (hCU_bd.symm ▸ hxbd) hxnot
      exact ((hCH_bd.2 heC).2.1 hxe).2 hxV
    · rw [interSet_E H]
      ext e
      simp only [mem_ofPred_eq]
      refine ⟨fun ⟨heH, hebd⟩ => ?_,
        fun heC => ⟨hCH_bd.2 heC, hCU_bd ▸ subset_closure.trans (C_bd.closure_subset_U heC)⟩⟩
      obtain ⟨x, hxe⟩ := heH.1
      have hxnotV : x ∉ C_bd.V := fun hxC => (heH.2.1 hxe).2 (hCH_bd.1 hxC)
      obtain ⟨f, hfC, hxf⟩ := C_bd.exists_edge_of_mem (hCU_bd.symm ▸ hebd hxe) hxnotV
      have hef : e = f :=
        atom_eq_of_mem (Or.inl (Or.inr heH)) (Or.inl (Or.inr (hCH_bd.2 hfC))) hxe hxf
      exact hef ▸ hfC
  exact ⟨hEq_C ▸ hC_bd, hEq_C ▸ hCU_bd, interSet_V_of_isClosed H hcl_bd⟩

/-- In Graph Minors XV, (3.5), if `Λ₁, Λ₂ ∈ H.R` are distinct regions with `O`-arc boundaries,
`H.V ∩ subBd Λ₁` is nonempty, and no region of `H` has closure meeting both `H.V ∩ subBd Λ₁` and
`H.V ∩ subBd Λ₂`, then `Disjoint (closure Λ₁) (closure Λ₂)`. -/
theorem disjoint_closure_of_no_common_region [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {Λ₁ Λ₂ : Set S}
    (hΛ₁ : Λ₁ ∈ H.R) (hΛ₂ : Λ₂ ∈ H.R) (hne : Λ₁ ≠ Λ₂)
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hne_V₁ : (H.V ∩ subBd Λ₁).Nonempty)
    (hNo_common_region : ∀ r ∈ H.R, (closure r ∩ (H.V ∩ subBd Λ₁)).Nonempty →
      Disjoint (closure r) (H.V ∩ subBd Λ₂)) :
    Disjoint (closure Λ₁) (closure Λ₂) := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hΛ₁_open : IsOpen Λ₁ := GM11.region_isOpen hΛ₁
  have hΛ₂_open : IsOpen Λ₂ := GM11.region_isOpen hΛ₂
  have hdisj_reg : Disjoint Λ₁ Λ₂ := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra h
    obtain ⟨w, hw₁, hw₂⟩ := ne_empty_iff_nonempty.mp h
    exact hne (GM11.region_eq_of_mem hΛ₁ hΛ₂ hw₁ hw₂)
  obtain ⟨v₁, hv₁V, hv₁_bd⟩ := hne_V₁
  have hdisj_cl₁_V₂ : Disjoint (closure Λ₁) (H.V ∩ subBd Λ₂) :=
    hNo_common_region Λ₁ hΛ₁ ⟨v₁, hv₁_bd.1, hv₁V, hv₁_bd⟩
  obtain ⟨_, hU₁, hV₁⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ₁ hOArc₁
  obtain ⟨hC₂, hU₂, hV₂⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ₂ hOArc₂
  rw [disjoint_left]
  intro z hz₁ hz₂
  have hz_not_Λ₁ : z ∉ Λ₁ :=
    fun h => disjoint_left.mp (hdisj_reg.closure_right hΛ₁_open) h hz₂
  have hz_not_Λ₂ : z ∉ Λ₂ :=
    fun h => disjoint_right.mp (hdisj_reg.closure_left hΛ₂_open) h hz₁
  have hz_bd₁ : z ∈ subBd Λ₁ := by
    rw [subBd_eq_frontier, hΛ₁_open.frontier_eq]
    exact ⟨hz₁, hz_not_Λ₁⟩
  have hz_bd₂ : z ∈ subBd Λ₂ := by
    rw [subBd_eq_frontier, hΛ₂_open.frontier_eq]
    exact ⟨hz₂, hz_not_Λ₂⟩
  by_cases hzV : z ∈ H.V
  · exact disjoint_left.mp hdisj_cl₁_V₂ hz₁ ⟨hzV, hz_bd₂⟩
  · have hz_not_V₁ : z ∉ (H.interSet (subBd Λ₁)).V := fun h => hzV (hV₁ ▸ h).1
    have hz_not_V₂ : z ∉ (H.interSet (subBd Λ₂)).V := fun h => hzV (hV₂ ▸ h).1
    obtain ⟨e₁, he₁, hze₁⟩ := (H.interSet (subBd Λ₁)).exists_edge_of_mem (hU₁.symm ▸ hz_bd₁)
        hz_not_V₁
    obtain ⟨e₂, he₂, hze₂⟩ := (H.interSet (subBd Λ₂)).exists_edge_of_mem (hU₂.symm ▸ hz_bd₂)
        hz_not_V₂
    rw [interSet_E H] at he₁ he₂
    have he_eq : e₁ = e₂ :=
      atom_eq_of_mem (Or.inl (Or.inr he₁.1)) (Or.inl (Or.inr he₂.1)) hze₁ hze₂
    obtain ⟨u, W, _, _, hCV, hCE⟩ := hC₂
    have he₂_W : e₂ ∈ W.edges := by
      have h : e₂ ∈ (H.interSet (subBd Λ₂)).E := (interSet_E H (subBd Λ₂)).symm ▸ he₂
      rwa [hCE] at h
    have hex_end : ∀ {a b : S} (W' : GraphWalk (H.interSet (subBd Λ₂)).toGraph a b),
        e₂ ∈ W'.edges → ∃ w ∈ W'.support, w ∈ closure e₂ := by
      intro a b W' hmem
      induction W' with
      | nil _ => simp [GraphWalk.edges] at hmem
      | @cons a y b e hl r ih =>
        rcases List.mem_cons.mp hmem with rfl | hmem
        · refine ⟨a, (GraphWalk.cons hl r).start_mem_support, ?_⟩
          have ha_mem : a ∈ closure e₂ ∩ (H.interSet (subBd Λ₂)).V := by
            rw [hl.2.2.2]
            exact mem_insert a {y}
          exact ha_mem.1
        · obtain ⟨w, hw1, hw2⟩ := ih hmem
          exact ⟨w, List.mem_cons_of_mem _ hw1, hw2⟩
    obtain ⟨w, hw_supp, hw_cl₂⟩ := hex_end W he₂_W
    have hw_cl : w ∈ closure e₁ := he_eq ▸ hw_cl₂
    have hw_V₂ : w ∈ H.V ∩ subBd Λ₂ := by
      rw [← hV₂, hCV]
      exact hw_supp
    have hw_cl₁ : w ∈ closure Λ₁ :=
      isClosed_closure.closure_subset_iff.mpr (he₁.2.trans inter_subset_left) hw_cl
    exact disjoint_left.mp hdisj_cl₁_V₂ hw_cl₁ hw_V₂

/-- Embed `ClosedCylinder` into `EuclideanPlane` by sending `(r, u)` to `√r · u`. -/
noncomputable def cylToAnnulus (p : ClosedCylinder) : EuclideanPlane :=
  Real.sqrt p.val.1 • complexPlane (p.val.2 : ℂ)

theorem continuous_cylToAnnulus : Continuous cylToAnnulus := by
  unfold cylToAnnulus
  fun_prop

theorem norm_cylToAnnulus (p : ClosedCylinder) :
    ‖cylToAnnulus p‖ = Real.sqrt p.val.1 := by
  have hr : 0 ≤ Real.sqrt p.val.1 := Real.sqrt_nonneg _
  simp [cylToAnnulus, norm_smul, abs_of_nonneg hr]

theorem injective_cylToAnnulus : Function.Injective cylToAnnulus := by
  intro p q hpq
  have hnorm : ‖cylToAnnulus p‖ = ‖cylToAnnulus q‖ := congrArg norm hpq
  rw [norm_cylToAnnulus, norm_cylToAnnulus] at hnorm
  have hp1 : 0 ≤ p.val.1 := by linarith [p.property.1.1]
  have hq1 : 0 ≤ q.val.1 := by linarith [q.property.1.1]
  have hr_eq : p.val.1 = q.val.1 := (Real.sqrt_inj hp1 hq1).mp hnorm
  have hpos : Real.sqrt p.val.1 ≠ 0 := by
    have : 0 < p.val.1 := by linarith [p.property.1.1]
    exact Real.sqrt_ne_zero'.mpr this
  have hsmul : Real.sqrt p.val.1 • complexPlane (p.val.2 : ℂ) =
      Real.sqrt p.val.1 • complexPlane (q.val.2 : ℂ) := by
    simpa [cylToAnnulus, hr_eq] using hpq
  have hcp := smul_right_injective EuclideanPlane hpos hsmul
  have hcircle : p.val.2 = q.val.2 := Subtype.ext (complexPlane.injective hcp)
  exact Subtype.ext (Prod.ext hr_eq hcircle)

theorem norm_sq_euclideanPlane (v : EuclideanPlane) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

theorem range_cylToAnnulus :
    range cylToAnnulus = GM12.ClosedAnnulus := by
  ext v
  simp only [mem_range, GM12.ClosedAnnulus, mem_ofPred_eq, ← norm_sq_euclideanPlane]
  constructor
  · rintro ⟨p, rfl⟩
    rw [norm_cylToAnnulus, Real.sq_sqrt (by linarith [p.property.1.1])]
    exact ⟨p.property.1.1, p.property.1.2⟩
  · rintro ⟨h1, h2⟩
    have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
    have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
    let r : ℝ := ‖v‖ ^ 2
    have hr : r ∈ Icc (1 : ℝ) 2 := ⟨h1, h2⟩
    let z : ℂ := complexPlane.symm v / (‖v‖ : ℂ)
    have hz_norm : ‖z‖ = 1 := by simp [z, div_self hv_ne]
    let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩
    refine ⟨⟨(r, u), hr, trivial⟩, ?_⟩
    dsimp [cylToAnnulus, r, u, z]
    rw [Real.sqrt_sq hv_pos.le]
    apply complexPlane.symm.injective
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hv_ne)

/-- `ClosedCylinder` is homeomorphic to `GM12.ClosedAnnulus`. -/
noncomputable def closedCylinderHomeoAnnulus : ClosedCylinder ≃ₜ GM12.ClosedAnnulus :=
  haveI : CompactSpace ClosedCylinder :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  (continuous_cylToAnnulus.isClosedEmbedding
      injective_cylToAnnulus).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_cylToAnnulus)

/-- The radial pinch factor `1 - (1 / 4) * min 1 (Metric.infDist u S_pts)` on `EuclideanPlane`. -/
noncomputable def pinchScale (S_pts : Set EuclideanPlane) (u : EuclideanPlane) : ℝ :=
  1 - (1 / 4 : ℝ) * min 1 (Metric.infDist u S_pts)

/-- The unit direction vector `‖x‖⁻¹ • x` (equal to `0` at `x = 0`). -/
noncomputable def unitDir (x : EuclideanPlane) : EuclideanPlane :=
  ‖x‖⁻¹ • x

theorem pinchScale_bounds (S_pts : Set EuclideanPlane) (u : EuclideanPlane) :
    3 / 4 ≤ pinchScale S_pts u ∧ pinchScale S_pts u ≤ 1 := by
  have hmin_nonneg : 0 ≤ min 1 (Metric.infDist u S_pts) :=
    le_min zero_le_one Metric.infDist_nonneg
  have hmin_le : min 1 (Metric.infDist u S_pts) ≤ 1 := min_le_left 1 _
  unfold pinchScale
  constructor <;> linarith

theorem pinchScale_pos (S_pts : Set EuclideanPlane) (u : EuclideanPlane) :
    0 < pinchScale S_pts u := by
  linarith [(pinchScale_bounds S_pts u).1]

theorem continuous_pinchScale (S_pts : Set EuclideanPlane) :
    Continuous (pinchScale S_pts) := by
  unfold pinchScale
  exact continuous_const.sub (continuous_const.mul (continuous_const.min
      (Metric.continuous_infDist_pt S_pts)))

theorem unitDir_smul {c : ℝ} (hc : 0 < c) (x : EuclideanPlane) :
    unitDir (c • x) = unitDir x := by
  simp only [unitDir, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, ← mul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem unitDir_of_mem_unitCircle {u : EuclideanPlane} (hu : u ∈ UnitCircle) :
    unitDir u = u := by
  have hnorm : ‖u‖ = 1 := by simpa [UnitCircle] using hu
  simp [unitDir, hnorm]

theorem norm_unitDir {x : EuclideanPlane} (hx : x ≠ 0) :
    ‖unitDir x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp [unitDir, norm_smul, inv_mul_cancel₀ hpos.ne']

theorem unitDir_mem_unitCircle {x : EuclideanPlane} (hx : ‖x‖ ≠ 0) :
    unitDir x ∈ UnitCircle := by
  simpa [UnitCircle] using norm_unitDir (norm_ne_zero_iff.mp hx)

theorem norm_smul_unitDir (x : EuclideanPlane) :
    ‖x‖ • unitDir x = x := by
  by_cases hx : ‖x‖ = 0
  · simp [norm_eq_zero.mp hx]
  · simp [unitDir, smul_smul, mul_inv_cancel₀ hx]

theorem continuousAt_unitDir {x : EuclideanPlane} (hx : x ≠ 0) :
    ContinuousAt unitDir x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

/-- The radial pinch map `x ↦ pinchScale S_pts (unitDir x) • x`. -/
noncomputable def pinchMap (S_pts : Set EuclideanPlane) (x : EuclideanPlane) : EuclideanPlane :=
  pinchScale S_pts (unitDir x) • x

/-- The inverse radial unpinch map `y ↦ (pinchScale S_pts (unitDir y))⁻¹ • y`. -/
noncomputable def unpinchMap (S_pts : Set EuclideanPlane) (y : EuclideanPlane) : EuclideanPlane :=
  (pinchScale S_pts (unitDir y))⁻¹ • y

theorem unpinchMap_pinchMap (S_pts : Set EuclideanPlane) (x : EuclideanPlane) :
    unpinchMap S_pts (pinchMap S_pts x) = x := by
  have hc : 0 < pinchScale S_pts (unitDir x) := pinchScale_pos S_pts (unitDir x)
  simp only [pinchMap, unpinchMap, unitDir_smul hc]
  exact inv_smul_smul₀ hc.ne' x

theorem pinchMap_unpinchMap (S_pts : Set EuclideanPlane) (y : EuclideanPlane) :
    pinchMap S_pts (unpinchMap S_pts y) = y := by
  have hc : 0 < pinchScale S_pts (unitDir y) := pinchScale_pos S_pts (unitDir y)
  have hcinv : 0 < (pinchScale S_pts (unitDir y))⁻¹ := inv_pos.mpr hc
  simp only [pinchMap, unpinchMap, unitDir_smul hcinv]
  exact smul_inv_smul₀ hc.ne' y

theorem norm_pinchMap (S_pts : Set EuclideanPlane) (x : EuclideanPlane) :
    ‖pinchMap S_pts x‖ = pinchScale S_pts (unitDir x) * ‖x‖ := by
  have hc : 0 < pinchScale S_pts (unitDir x) := pinchScale_pos S_pts (unitDir x)
  simp [pinchMap, norm_smul, abs_of_pos hc]

theorem norm_unpinchMap (S_pts : Set EuclideanPlane) (y : EuclideanPlane) :
    ‖unpinchMap S_pts y‖ = (pinchScale S_pts (unitDir y))⁻¹ * ‖y‖ := by
  have hc : 0 < pinchScale S_pts (unitDir y) := pinchScale_pos S_pts (unitDir y)
  simp [unpinchMap, norm_smul, abs_of_pos hc]

theorem continuous_pinchMap (S_pts : Set EuclideanPlane) :
    Continuous (pinchMap S_pts) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : pinchMap S_pts 0 = 0 := by simp [pinchMap]
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (a := fun z : EuclideanPlane => ‖z‖) (fun z => ?_)
      (by simpa using (continuous_norm (E := EuclideanPlane)).tendsto 0)
    rw [norm_pinchMap]
    exact mul_le_of_le_one_left (norm_nonneg z) (pinchScale_bounds S_pts (unitDir z)).2
  · exact ((continuous_pinchScale S_pts).continuousAt.comp (continuousAt_unitDir hx)).smul
      continuousAt_id

theorem continuous_unpinchMap (S_pts : Set EuclideanPlane) :
    Continuous (unpinchMap S_pts) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : unpinchMap S_pts 0 = 0 := by simp [unpinchMap]
    unfold ContinuousAt
    rw [h0]
    have hcont : Continuous (fun z : EuclideanPlane => (4 / 3 : ℝ) * ‖z‖) :=
      continuous_const.mul continuous_norm
    refine squeeze_zero_norm (a := fun z : EuclideanPlane => (4 / 3 : ℝ) * ‖z‖) (fun z => ?_)
      (by simpa using hcont.tendsto 0)
    rw [norm_unpinchMap]
    have hle : (pinchScale S_pts (unitDir z))⁻¹ ≤ 4 / 3 := by
      have h1 := (pinchScale_bounds S_pts (unitDir z)).1
      rw [inv_le_comm₀ (pinchScale_pos S_pts (unitDir z)) (by norm_num)]
      linarith
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg z)
  · exact (((continuous_pinchScale S_pts).continuousAt.comp (continuousAt_unitDir hx)).inv₀
      (pinchScale_pos S_pts (unitDir x)).ne').smul continuousAt_id

/-- The global homeomorphism of `EuclideanPlane` pinching `ClosedUnitDisc` inward away from
`UnitCircle \ S_pts` while fixing `S_pts ⊆ UnitCircle` pointwise. -/
noncomputable def pinchHomeo (S_pts : Set EuclideanPlane) : EuclideanPlane ≃ₜ EuclideanPlane where
  toFun := pinchMap S_pts
  invFun := unpinchMap S_pts
  left_inv := unpinchMap_pinchMap S_pts
  right_inv := pinchMap_unpinchMap S_pts
  continuous_toFun := continuous_pinchMap S_pts
  continuous_invFun := continuous_unpinchMap S_pts

theorem mem_image_pinchHomeo_iff (S_pts : Set EuclideanPlane) (A : Set EuclideanPlane)
    (y : EuclideanPlane) :
    y ∈ pinchHomeo S_pts '' A ↔ unpinchMap S_pts y ∈ A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change unpinchMap S_pts (pinchMap S_pts x) ∈ A
    rwa [unpinchMap_pinchMap]
  · intro hy
    exact ⟨unpinchMap S_pts y, hy, pinchMap_unpinchMap S_pts y⟩

theorem mem_image_closedUnitDisc_pinchHomeo (S_pts : Set EuclideanPlane) (y : EuclideanPlane) :
    y ∈ pinchHomeo S_pts '' ClosedUnitDisc ↔ ‖y‖ ≤ pinchScale S_pts (unitDir y) := by
  rw [mem_image_pinchHomeo_iff]
  simp only [ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right, norm_unpinchMap]
  rw [inv_mul_le_iff₀ (pinchScale_pos S_pts (unitDir y)), mul_one]

theorem mem_image_openUnitDisc_pinchHomeo (S_pts : Set EuclideanPlane) (y : EuclideanPlane) :
    y ∈ pinchHomeo S_pts '' OpenUnitDisc ↔ ‖y‖ < pinchScale S_pts (unitDir y) := by
  rw [mem_image_pinchHomeo_iff]
  simp only [OpenUnitDisc, Metric.mem_ball, dist_zero_right, norm_unpinchMap]
  rw [inv_mul_lt_iff₀ (pinchScale_pos S_pts (unitDir y)), mul_one]

theorem mem_image_unitCircle_pinchHomeo (S_pts : Set EuclideanPlane) (y : EuclideanPlane) :
    y ∈ pinchHomeo S_pts '' UnitCircle ↔ ‖y‖ = pinchScale S_pts (unitDir y) := by
  rw [mem_image_pinchHomeo_iff]
  simp only [UnitCircle, Metric.mem_sphere, dist_zero_right, norm_unpinchMap]
  rw [inv_mul_eq_iff_eq_mul₀ (pinchScale_pos S_pts (unitDir y)).ne', mul_one]

theorem pinchScale_eq_one_iff {S_pts : Set EuclideanPlane}
    (hS_cl : IsClosed S_pts) (hS_ne : S_pts.Nonempty) (u : EuclideanPlane) :
    pinchScale S_pts u = 1 ↔ u ∈ S_pts := by
  unfold pinchScale
  have h1 : 1 - (1 / 4 : ℝ) * min 1 (Metric.infDist u S_pts) = 1 ↔
      min 1 (Metric.infDist u S_pts) = 0 := by
    constructor <;> intro h <;> linarith
  rw [h1]
  have h2 : min 1 (Metric.infDist u S_pts) = 0 ↔ Metric.infDist u S_pts = 0 := by
    constructor
    · intro h
      rcases min_choice 1 (Metric.infDist u S_pts) with hmin | hmin <;> linarith
    · intro h
      rw [h, min_eq_right zero_le_one]
  rw [h2, ← Metric.mem_closure_iff_infDist_zero hS_ne, hS_cl.closure_eq]

theorem pinchHomeo_apply_of_mem {S_pts : Set EuclideanPlane}
    (hS_cl : IsClosed S_pts) (hS_ne : S_pts.Nonempty) (hS_sub : S_pts ⊆ UnitCircle)
    {u : EuclideanPlane} (hu : u ∈ S_pts) :
    pinchHomeo S_pts u = u := by
  change pinchMap S_pts u = u
  unfold pinchMap
  rw [unitDir_of_mem_unitCircle (hS_sub hu), (pinchScale_eq_one_iff hS_cl hS_ne u).mpr hu, one_smul]

theorem image_closedUnitDisc_pinchHomeo_subset (S_pts : Set EuclideanPlane) :
    pinchHomeo S_pts '' ClosedUnitDisc ⊆ ClosedUnitDisc := by
  intro y hy
  rw [mem_image_closedUnitDisc_pinchHomeo] at hy
  simp only [ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right]
  exact hy.trans (pinchScale_bounds S_pts (unitDir y)).2

theorem image_openUnitDisc_pinchHomeo_subset (S_pts : Set EuclideanPlane) :
    pinchHomeo S_pts '' OpenUnitDisc ⊆ OpenUnitDisc := by
  intro y hy
  rw [mem_image_openUnitDisc_pinchHomeo] at hy
  simp only [OpenUnitDisc, Metric.mem_ball, dist_zero_right]
  exact hy.trans_le (pinchScale_bounds S_pts (unitDir y)).2

theorem image_closedUnitDisc_pinchHomeo_inter_unitCircle {S_pts : Set EuclideanPlane}
    (hS_cl : IsClosed S_pts) (hS_ne : S_pts.Nonempty) (hS_sub : S_pts ⊆ UnitCircle) :
    (pinchHomeo S_pts '' ClosedUnitDisc) ∩ UnitCircle = S_pts := by
  ext y
  simp only [mem_inter_iff, mem_image_closedUnitDisc_pinchHomeo]
  constructor
  · rintro ⟨hy_le, hy_circ⟩
    have hy_norm : ‖y‖ = 1 := by simpa [UnitCircle] using hy_circ
    have hscale : pinchScale S_pts (unitDir y) = 1 :=
      le_antisymm (pinchScale_bounds S_pts (unitDir y)).2 (hy_norm ▸ hy_le)
    rw [unitDir_of_mem_unitCircle hy_circ] at hscale
    exact (pinchScale_eq_one_iff hS_cl hS_ne y).mp hscale
  · intro hy
    have hy_circ : y ∈ UnitCircle := hS_sub hy
    have hy_norm : ‖y‖ = 1 := by simpa [UnitCircle] using hy_circ
    rw [hy_norm, unitDir_of_mem_unitCircle hy_circ, (pinchScale_eq_one_iff hS_cl hS_ne y).mpr hy]
    exact ⟨le_rfl, hy_circ⟩

theorem image_unitCircle_pinchHomeo_inter_unitCircle {S_pts : Set EuclideanPlane}
    (hS_cl : IsClosed S_pts) (hS_ne : S_pts.Nonempty) (hS_sub : S_pts ⊆ UnitCircle) :
    (pinchHomeo S_pts '' UnitCircle) ∩ UnitCircle = S_pts := by
  ext y
  simp only [mem_inter_iff, mem_image_unitCircle_pinchHomeo]
  constructor
  · rintro ⟨hy_eq, hy_circ⟩
    have hy_norm : ‖y‖ = 1 := by simpa [UnitCircle] using hy_circ
    have hscale : pinchScale S_pts (unitDir y) = 1 := hy_eq.symm.trans hy_norm
    rw [unitDir_of_mem_unitCircle hy_circ] at hscale
    exact (pinchScale_eq_one_iff hS_cl hS_ne y).mp hscale
  · intro hy
    have hy_circ : y ∈ UnitCircle := hS_sub hy
    have hy_norm : ‖y‖ = 1 := by simpa [UnitCircle] using hy_circ
    rw [hy_norm, unitDir_of_mem_unitCircle hy_circ, (pinchScale_eq_one_iff hS_cl hS_ne y).mpr hy]
    exact ⟨rfl, hy_circ⟩

theorem closure_image_openUnitDisc_pinchHomeo (S_pts : Set EuclideanPlane) :
    closure (pinchHomeo S_pts '' OpenUnitDisc) = pinchHomeo S_pts '' ClosedUnitDisc := by
  rw [← (pinchHomeo S_pts).image_closure]
  congr 1
  exact closure_ball (0 : EuclideanPlane) one_ne_zero

theorem image_closedUnitDisc_sdiff_openUnitDisc_pinchHomeo (S_pts : Set EuclideanPlane) :
    (pinchHomeo S_pts '' ClosedUnitDisc) \ (pinchHomeo S_pts '' OpenUnitDisc) =
      pinchHomeo S_pts '' UnitCircle := by
  rw [← image_sdiff (pinchHomeo S_pts).injective]
  congr 1
  exact Metric.closedBall_sdiff_ball

theorem mem_closure_openUnitDisc_sdiff_pinchHomeo {S_pts : Set EuclideanPlane}
    (hS_cl : IsClosed S_pts) (hS_ne : S_pts.Nonempty) (hS_sub : S_pts ⊆ UnitCircle)
    {y : EuclideanPlane} (hy : y ∈ (pinchHomeo S_pts '' UnitCircle) \ S_pts) :
    y ∈ closure (OpenUnitDisc \ (pinchHomeo S_pts '' ClosedUnitDisc)) := by
  obtain ⟨hy_C, hy_not_S⟩ := hy
  have hy_norm_eq : ‖y‖ = pinchScale S_pts (unitDir y) :=
    (mem_image_unitCircle_pinchHomeo S_pts y).mp hy_C
  have hy_pos : 0 < ‖y‖ := hy_norm_eq.symm ▸ pinchScale_pos S_pts (unitDir y)
  have hy_lt_one : ‖y‖ < 1 := by
    refine lt_of_le_of_ne (hy_norm_eq.symm ▸ (pinchScale_bounds S_pts (unitDir y)).2) ?_
    intro h1
    have hy_unit : y ∈ UnitCircle := by simpa [UnitCircle] using h1
    have hy_in_S : y ∈ S_pts :=
      image_unitCircle_pinchHomeo_inter_unitCircle hS_cl hS_ne hS_sub ▸ ⟨hy_C, hy_unit⟩
    exact hy_not_S hy_in_S
  have hinv_gt_one : 1 < ‖y‖⁻¹ := one_lt_inv₀ hy_pos |>.mpr hy_lt_one
  rw [mem_closure_iff_nhds]
  intro V hV
  have hcont_smul : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
  have hpre : {t : ℝ | t • y ∈ V} ∈ 𝓝 (1 : ℝ) := by
    apply hcont_smul.continuousAt.preimage_mem_nhds
    simpa using hV
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let t : ℝ := 1 + min (ε / 2) ((‖y‖⁻¹ - 1) / 2)
  have ht_gt_one : 1 < t := by
    dsimp [t]
    have : 0 < min (ε / 2) ((‖y‖⁻¹ - 1) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have ht_lt_inv : t < ‖y‖⁻¹ := by
    dsimp [t]
    have : min (ε / 2) ((‖y‖⁻¹ - 1) / 2) ≤ (‖y‖⁻¹ - 1) / 2 := min_le_right _ _
    linarith
  have ht_ball : t ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : min (ε / 2) ((‖y‖⁻¹ - 1) / 2) ≤ ε / 2 := min_le_left _ _
    have hpos : 0 < min (ε / 2) ((‖y‖⁻¹ - 1) / 2) := lt_min (by linarith) (by linarith)
    rw [abs_of_pos (by dsimp [t]; linarith)]
    dsimp [t]
    linarith
  have ht_pos : 0 < t := by linarith
  refine ⟨t • y, hε_sub ht_ball, ?_, ?_⟩
  · simp only [OpenUnitDisc, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y‖ < ‖y‖⁻¹ * ‖y‖ := mul_lt_mul_of_pos_right ht_lt_inv hy_pos
    _ = 1 := inv_mul_cancel₀ hy_pos.ne'
  · rw [mem_image_closedUnitDisc_pinchHomeo, unitDir_smul ht_pos,
      norm_smul, Real.norm_of_nonneg ht_pos.le, ← hy_norm_eq]
    exact not_le.mpr (lt_mul_of_one_lt_left hy_pos ht_gt_one)

/-- Given strictly increasing sequences `a, b : ℕ → ℝ` and `n : ℕ`, there is a continuous
strictly increasing function `τ : ℝ → ℝ` on `[a 0, a (n + 1)]` with `τ (a i) = b i` for all
`i ≤ n + 1`. -/
theorem exists_strictMonoOn_interp (n : ℕ) (a b : ℕ → ℝ)
    (ha : StrictMono a) (hb : StrictMono b) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (a 0) (a (n + 1))) ∧
      StrictMonoOn τ (Icc (a 0) (a (n + 1))) ∧
      ∀ i ≤ n + 1, τ (a i) = b i := by
  induction n with
  | zero =>
    have ha01 : a 0 < a 1 := ha Nat.zero_lt_one
    have hb01 : b 0 < b 1 := hb Nat.zero_lt_one
    have hslope : 0 < (b 1 - b 0) / (a 1 - a 0) := div_pos (by linarith) (by linarith)
    let τ : ℝ → ℝ := fun x => b 0 + (b 1 - b 0) / (a 1 - a 0) * (x - a 0)
    refine ⟨τ, by fun_prop, ?_, ?_⟩
    · intro x _ y _ hxy
      dsimp only [τ]
      nlinarith
    · intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simp [τ]
      · dsimp only [τ]
        have hne : a 1 - a 0 ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hne]
        ring
  | succ n ih =>
    obtain ⟨τ₀, hcont₀, hmono₀, hval₀⟩ := ih
    have ha_step : a (n + 1) < a (n + 2) := ha (Nat.lt_succ_self (n + 1))
    have hb_step : b (n + 1) < b (n + 2) := hb (Nat.lt_succ_self (n + 1))
    have ha0_le : a 0 ≤ a (n + 1) := ha.monotone (Nat.zero_le (n + 1))
    have hslope : 0 < (b (n + 2) - b (n + 1)) / (a (n + 2) - a (n + 1)) :=
      div_pos (by linarith) (by linarith)
    let τ₁ : ℝ → ℝ := fun x =>
      b (n + 1) + (b (n + 2) - b (n + 1)) / (a (n + 2) - a (n + 1)) * (x - a (n + 1))
    let τ : ℝ → ℝ := fun x => if x ≤ a (n + 1) then τ₀ x else τ₁ x
    have hτ_left : ∀ x ≤ a (n + 1), τ x = τ₀ x := fun x hx => by simp [τ, hx]
    have hτ_right : ∀ x, a (n + 1) ≤ x → τ x = τ₁ x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [τ, τ₁, hval₀ (n + 1) le_rfl]
      · have hnot : ¬ x ≤ a (n + 1) := not_le.mpr hlt
        simp [τ, hnot]
    have hcont₁ : ContinuousOn τ (Icc (a (n + 1)) (a (n + 2))) := by
      refine (by fun_prop : ContinuousOn τ₁ (Icc (a (n + 1)) (a (n + 2)))).congr ?_
      intro x hx
      exact hτ_right x hx.1
    have hcont₀' : ContinuousOn τ (Icc (a 0) (a (n + 1))) := by
      refine hcont₀.congr ?_
      intro x hx
      exact hτ_left x hx.2
    have hIcc_union : Icc (a 0) (a (n + 1)) ∪ Icc (a (n + 1)) (a (n + 2)) = Icc (a 0) (a (n + 2)) :=
      Icc_union_Icc_eq_Icc ha0_le ha_step.le
    refine ⟨τ, ?_, ?_, ?_⟩
    · rw [← hIcc_union]
      exact hcont₀'.union_of_isClosed hcont₁ isClosed_Icc isClosed_Icc
    · intro x hx y hy hxy
      by_cases hy_le : y ≤ a (n + 1)
      · have hx_le : x ≤ a (n + 1) := hxy.le.trans hy_le
        rw [hτ_left x hx_le, hτ_left y hy_le]
        exact hmono₀ ⟨hx.1, hx_le⟩ ⟨hy.1, hy_le⟩ hxy
      · have hy_gt : a (n + 1) < y := not_le.mp hy_le
        by_cases hx_le : x ≤ a (n + 1)
        · have h1 : τ x ≤ b (n + 1) := by
            rw [hτ_left x hx_le, ← hval₀ (n + 1) le_rfl]
            exact hmono₀.monotoneOn ⟨hx.1, hx_le⟩ ⟨ha0_le, le_rfl⟩ hx_le
          have h2 : b (n + 1) < τ y := by
            rw [hτ_right y hy_gt.le]
            dsimp only [τ₁]
            nlinarith
          exact h1.trans_lt h2
        · have hx_gt : a (n + 1) < x := not_le.mp hx_le
          rw [hτ_right x hx_gt.le, hτ_right y hy_gt.le]
          dsimp only [τ₁]
          nlinarith
    · intro i hi
      rcases Nat.of_le_succ hi with hi_le | rfl
      · rw [hτ_left (a i) (ha.monotone hi_le)]
        exact hval₀ i hi_le
      · rw [hτ_right (a (n + 2)) ha_step.le]
        dsimp only [τ₁]
        have hne : a (n + 2) - a (n + 1) ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hne]
        ring

/-- Given `m ≥ 1` and strictly increasing sequences `t₁, t₂ : ℕ → ℝ` with
`t₁ i < t₁ 0 + 2π` and `t₂ i < t₂ 0 + 2π` for `i < m`, there is a homeomorphism
`h_circ : Circle ≃ₜ Circle` mapping `Circle.exp (t₁ i)` to `Circle.exp (t₂ i)` for all `i < m`. -/
theorem exists_circle_homeo_matching_angles (m : ℕ) (hm : 1 ≤ m)
    (t₁ t₂ : ℕ → ℝ) (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hbd₁ : ∀ i < m, t₁ i < t₁ 0 + 2 * Real.pi)
    (hbd₂ : ∀ i < m, t₂ i < t₂ 0 + 2 * Real.pi) :
    ∃ h_circ : Circle ≃ₜ Circle,
      ∀ i < m, h_circ (Circle.exp (t₁ i)) = Circle.exp (t₂ i) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let a : ℕ → ℝ := fun i =>
    if i < m then (t₁ i - t₁ 0) / (2 * Real.pi) else 1 + (i - m : ℕ)
  let b : ℕ → ℝ := fun i =>
    if i < m then (t₂ i - t₂ 0) / (2 * Real.pi) else 1 + (i - m : ℕ)
  have ha_mono : StrictMono a := by
    intro i j hij
    dsimp only [a]
    by_cases hj : j < m
    · have hi : i < m := hij.trans hj
      simp only [hi, hj, ↓reduceIte]
      exact div_lt_div_of_pos_right (by linarith [ht₁ hij]) hpi
    · by_cases hi : i < m
      · simp only [hi, hj, ↓reduceIte]
        have hlt : (t₁ i - t₁ 0) / (2 * Real.pi) < 1 := by
          rw [div_lt_one hpi]
          linarith [hbd₁ i hi]
        have hge : (0 : ℝ) ≤ (j - m : ℕ) := Nat.cast_nonneg _
        linarith
      · simp only [hi, hj, ↓reduceIte]
        have hsub : i - m < j - m := by omega
        have hcast : ((i - m : ℕ) : ℝ) < ((j - m : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
        linarith
  have hb_mono : StrictMono b := by
    intro i j hij
    dsimp only [b]
    by_cases hj : j < m
    · have hi : i < m := hij.trans hj
      simp only [hi, hj, ↓reduceIte]
      exact div_lt_div_of_pos_right (by linarith [ht₂ hij]) hpi
    · by_cases hi : i < m
      · simp only [hi, hj, ↓reduceIte]
        have hlt : (t₂ i - t₂ 0) / (2 * Real.pi) < 1 := by
          rw [div_lt_one hpi]
          linarith [hbd₂ i hi]
        have hge : (0 : ℝ) ≤ (j - m : ℕ) := Nat.cast_nonneg _
        linarith
      · simp only [hi, hj, ↓reduceIte]
        have hsub : i - m < j - m := by omega
        have hcast : ((i - m : ℕ) : ℝ) < ((j - m : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
        linarith
  have hm0 : 0 < m := hm
  have ha0 : a 0 = 0 := by simp [a, hm0]
  have hb0 : b 0 = 0 := by simp [b, hm0]
  have ham : a m = 1 := by simp [a]
  have hbm : b m = 1 := by simp [b]
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  obtain ⟨τ, hcont, hmono, hval⟩ := exists_strictMonoOn_interp (m - 1) a b ha_mono hb_mono
  rw [← hm_eq, ha0, ham] at hcont hmono
  rw [← hm_eq] at hval
  have hτ0 : τ 0 = 0 := by
    have h := hval 0 (Nat.zero_le m)
    rwa [ha0, hb0] at h
  have hτ1 : τ 1 = τ 0 + 1 := by
    have h := hval m le_rfl
    rw [ham, hbm] at h
    rw [hτ0, zero_add, h]
  obtain ⟨h₀, _, hh₀⟩ := exists_circle_homeo hcont hmono hτ1
  let rot₁ : Circle ≃ₜ Circle := Homeomorph.mulRight (Circle.exp (-t₁ 0))
  let rot₂ : Circle ≃ₜ Circle := Homeomorph.mulRight (Circle.exp (t₂ 0))
  refine ⟨(rot₁.trans h₀).trans rot₂, fun i hi => ?_⟩
  have hai_mem : a i ∈ Icc (0 : ℝ) 1 := by
    rw [← ha0, ← ham]
    exact ⟨ha_mono.monotone (Nat.zero_le i), ha_mono.monotone (le_of_lt hi)⟩
  have hai_ee : ee (a i) = rot₁ (Circle.exp (t₁ i)) := by
    change Circle.exp (2 * Real.pi * a i) = Circle.exp (t₁ i) * Circle.exp (-t₁ 0)
    dsimp only [a]
    simp only [hi, ↓reduceIte]
    rw [mul_div_cancel₀ _ (ne_of_gt hpi), ← Circle.exp_add, sub_eq_add_neg]
  have hbi_ee : ee (b i) = Circle.exp (t₂ i - t₂ 0) := by
    dsimp only [ee, b]
    simp only [hi, ↓reduceIte]
    rw [mul_div_cancel₀ _ (ne_of_gt hpi)]
  simp only [Homeomorph.trans_apply]
  rw [← hai_ee, hh₀ (a i) hai_mem, hval i (le_of_lt hi), hbi_ee]
  change Circle.exp (t₂ i - t₂ 0) * Circle.exp (t₂ 0) = Circle.exp (t₂ i)
  rw [← Circle.exp_add, sub_add_cancel]

theorem exists_subline_of_closed_cover_Ordered [T2Space S]
    {K₀ S₁ K₁ : Set S} (hK₀ : IsClosed K₀) (hS₁ : IsClosed S₁) (hK₁ : IsClosed K₁)
    (hdisj : Disjoint K₀ K₁)
    {a : unitInterval → S} (ha : IsArcMap a)
    (hsub : range a ⊆ K₀ ∪ S₁ ∪ K₁)
    {t₀ t₁ : unitInterval} (hle : (t₀ : ℝ) ≤ (t₁ : ℝ))
    (ha₀ : a t₀ ∈ K₀) (ha₁ : a t₁ ∈ K₁) :
    ∃ F_sub ⊆ range a, IsLine F_sub ∧ F_sub ⊆ S₁ ∧
      (F_sub ∩ (K₀ ∩ S₁)).Nonempty ∧ (F_sub ∩ (K₁ ∩ S₁)).Nonempty := by
  have ha_cont : Continuous (extI a) := continuous_extI ha.1
  have hmem_range : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 → extI a r ∈ range a := by
    intro r hr
    exact ⟨⟨r, hr⟩, (extI_of_mem a hr).symm⟩
  let A₀ : Set ℝ := Icc (t₀ : ℝ) (t₁ : ℝ) ∩ (extI a) ⁻¹' K₀
  have hA₀_cl : IsClosed A₀ := isClosed_Icc.inter (hK₀.preimage ha_cont)
  have hA₀_ne : A₀.Nonempty := ⟨t₀, ⟨le_rfl, hle⟩, by simpa [extI_coe] using ha₀⟩
  have hA₀_bdd : BddAbove A₀ := ⟨t₁, fun x hx => hx.1.2⟩
  let s₀ : ℝ := sSup A₀
  have hs₀_mem : s₀ ∈ A₀ := hA₀_cl.csSup_mem hA₀_ne hA₀_bdd
  have hs₀_Icc : s₀ ∈ Icc (t₀ : ℝ) (t₁ : ℝ) := hs₀_mem.1
  have has₀_K₀ : extI a s₀ ∈ K₀ := hs₀_mem.2
  have hs₀_lt_t₁ : s₀ < (t₁ : ℝ) := by
    refine lt_of_le_of_ne hs₀_Icc.2 ?_
    intro heq
    have ht₁_K₀ : a t₁ ∈ K₀ := by simpa [heq, extI_coe] using has₀_K₀
    exact disjoint_left.mp hdisj ht₁_K₀ ha₁
  let B₁ : Set ℝ := Icc s₀ (t₁ : ℝ) ∩ (extI a) ⁻¹' K₁
  have hB₁_cl : IsClosed B₁ := isClosed_Icc.inter (hK₁.preimage ha_cont)
  have hB₁_ne : B₁.Nonempty := ⟨t₁, ⟨hs₀_Icc.2, le_rfl⟩, by simpa [extI_coe] using ha₁⟩
  have hB₁_bdd : BddBelow B₁ := ⟨s₀, fun x hx => hx.1.1⟩
  let s₁ : ℝ := sInf B₁
  have hs₁_mem : s₁ ∈ B₁ := hB₁_cl.csInf_mem hB₁_ne hB₁_bdd
  have hs₁_Icc : s₁ ∈ Icc s₀ (t₁ : ℝ) := hs₁_mem.1
  have has₁_K₁ : extI a s₁ ∈ K₁ := hs₁_mem.2
  have hs₀_lt_s₁ : s₀ < s₁ := by
    refine lt_of_le_of_ne hs₁_Icc.1 ?_
    intro heq
    exact disjoint_left.mp hdisj has₀_K₀ (heq ▸ has₁_K₁)
  have hIoo_S₁ : ∀ t ∈ Ioo s₀ s₁, extI a t ∈ S₁ := by
    intro t ht
    have ht_not_A₀ : t ∉ A₀ := fun h => not_le.mpr ht.1 (le_csSup hA₀_bdd h)
    have ht_not_B₁ : t ∉ B₁ := fun h => not_le.mpr ht.2 (csInf_le hB₁_bdd h)
    have ht_Icc₀ : t ∈ Icc (t₀ : ℝ) (t₁ : ℝ) := ⟨hs₀_Icc.1.trans ht.1.le, ht.2.le.trans hs₁_Icc.2⟩
    have ht_Icc₁ : t ∈ Icc s₀ (t₁ : ℝ) := ⟨ht.1.le, ht.2.le.trans hs₁_Icc.2⟩
    have ht_01 : t ∈ Icc (0 : ℝ) 1 := ⟨t₀.property.1.trans ht_Icc₀.1, ht_Icc₀.2.trans t₁.property.2⟩
    have hat_not_K₀ : extI a t ∉ K₀ := fun h => ht_not_A₀ ⟨ht_Icc₀, h⟩
    have hat_not_K₁ : extI a t ∉ K₁ := fun h => ht_not_B₁ ⟨ht_Icc₁, h⟩
    rcases hsub (hmem_range t ht_01) with (h | h) | h
    · exact (hat_not_K₀ h).elim
    · exact h
    · exact (hat_not_K₁ h).elim
  have hIcc_S₁ : extI a '' Icc s₀ s₁ ⊆ S₁ := by
    rw [← closure_Ioo hs₀_lt_s₁.ne]
    exact (image_closure_subset_closure_image ha_cont).trans
      (hS₁.closure_subset_iff.mpr (image_subset_iff.mpr hIoo_S₁))
  let F_sub : Set S := range (pieceA a s₀ s₁)
  have hF_sub_eq : F_sub = extI a '' Icc s₀ s₁ :=
    range_pieceA a (t₀.property.1.trans hs₀_Icc.1) hs₀_lt_s₁.le (hs₁_Icc.2.trans t₁.property.2)
  have hF_sub_line : IsLine F_sub := by
    obtain ⟨f_sub, _, _⟩ :=
      (isArcMap_pieceA ha (t₀.property.1.trans hs₀_Icc.1) hs₀_lt_s₁
          (hs₁_Icc.2.trans t₁.property.2)).isLineWithEnds
    exact ⟨f_sub⟩
  refine ⟨F_sub, ?_, hF_sub_line, hF_sub_eq ▸ hIcc_S₁, ?_, ?_⟩
  · rw [hF_sub_eq]
    rintro x ⟨r, hr, rfl⟩
    exact hmem_range r ⟨(t₀.property.1.trans hs₀_Icc.1).trans hr.1, hr.2.trans
        (hs₁_Icc.2.trans t₁.property.2)⟩
  · refine ⟨extI a s₀, ?_, has₀_K₀, hIcc_S₁ ⟨s₀, ⟨le_rfl, hs₀_lt_s₁.le⟩, rfl⟩⟩
    rw [hF_sub_eq]
    exact ⟨s₀, ⟨le_rfl, hs₀_lt_s₁.le⟩, rfl⟩
  · refine ⟨extI a s₁, ?_, has₁_K₁, hIcc_S₁ ⟨s₁, ⟨hs₀_lt_s₁.le, le_rfl⟩, rfl⟩⟩
    rw [hF_sub_eq]
    exact ⟨s₁, ⟨hs₀_lt_s₁.le, le_rfl⟩, rfl⟩

/-- If `F ⊆ K₀ ∪ S₁ ∪ K₁` is a line meeting the disjoint closed sets `K₀` and `K₁` (with `S₁`
closed),
then `F` contains a subline `F_sub ⊆ S₁` meeting both `K₀ ∩ S₁` and `K₁ ∩ S₁`. -/
theorem exists_subline_of_closed_cover [T2Space S]
    {K₀ S₁ K₁ F : Set S} (hK₀ : IsClosed K₀) (hS₁ : IsClosed S₁) (hK₁ : IsClosed K₁)
    (hdisj : Disjoint K₀ K₁) (hF : IsLine F)
    (hsub : F ⊆ K₀ ∪ S₁ ∪ K₁)
    (hF₀ : (F ∩ K₀).Nonempty) (hF₁ : (F ∩ K₁).Nonempty) :
    ∃ F_sub ⊆ F, IsLine F_sub ∧ F_sub ⊆ S₁ ∧
      (F_sub ∩ (K₀ ∩ S₁)).Nonempty ∧ (F_sub ∩ (K₁ ∩ S₁)).Nonempty := by
  obtain ⟨f⟩ := hF
  have hLuv : IsLineWithEnds F (f 0).val (f 1).val := ⟨f, rfl, rfl⟩
  obtain ⟨a, ha, rfl, -, -⟩ := hLuv.exists_arc
  obtain ⟨_, ⟨t₀, rfl⟩, ha₀⟩ := hF₀
  obtain ⟨_, ⟨t₁, rfl⟩, ha₁⟩ := hF₁
  rcases le_total (t₀ : ℝ) (t₁ : ℝ) with hle | hle
  · exact exists_subline_of_closed_cover_Ordered hK₀ hS₁ hK₁ hdisj ha hsub hle ha₀ ha₁
  · have hsub' : range a ⊆ K₁ ∪ S₁ ∪ K₀ := by
      intro x hx
      rcases hsub hx with (h | h) | h
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
    obtain ⟨F_sub, h1, h2, h3, h4, h5⟩ :=
      exists_subline_of_closed_cover_Ordered hK₁ hS₁ hK₀ hdisj.symm ha hsub' hle ha₁ ha₀
    exact ⟨F_sub, h1, h2, h3, h5, h4⟩

end PaperLib.GraphMinor.GM15
end
