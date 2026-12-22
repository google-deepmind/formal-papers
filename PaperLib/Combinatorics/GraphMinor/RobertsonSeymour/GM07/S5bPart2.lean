/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5bPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11d
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.AlphaExists
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.PushOff
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM19.S6a

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S5bPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Function Topology Filter unitInterval
open PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11
universe u
variable {S : Type u} [TopologicalSpace S]

/-- Every point `a ∈ closure r ∩ (G.U \ G.V)ᶜ` (`r ∈ G.R`) is joined in `r ∪ {a}` to some point
of `r`. -/
theorem joinedIn_region_of_mem_closure (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {r : Set S} (hr : r ∈ G.R)
    {a : S} (har : a ∈ closure r) (ha_norm : a ∈ (G.U \ G.V)ᶜ) :
    ∃ w ∈ r, JoinedIn (r ∪ {a}) a w := by
  classical
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  by_cases haU : a ∈ G.U
  · have haV : a ∈ G.V := by_contra fun haV => ha_norm ⟨haU, haV⟩
    obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, -, -, -, hΓU, hGV, -, hℛ_map⟩ :=
      exists_capped_drawing hS G hG
    have : T2Space T := hT.2.1
    have : LocallyPathConnectedSpace T := IsClosedSurface.locallyPathConnectedSpace hT
    obtain ⟨ℛ_T, hℛ_T, h_cl_eq, hsU⟩ := hℛ_map {r} (singleton_subset_iff.mpr hr)
    rw [sUnion_singleton] at h_cl_eq hsU
    have hja_V : j a ∈ Γ.V := hGV ⟨a, haV, rfl⟩
    have hja_cl : j a ∈ closure (⋃₀ ℛ_T) := h_cl_eq ▸ ⟨a, har, rfl⟩
    have hfinℛ : ℛ_T.Finite := (finite_R hT Γ).subset hℛ_T
    have hja_bi : j a ∈ ⋃ p ∈ ℛ_T, closure p := by
      have heq : closure (⋃₀ ℛ_T) = ⋃ p ∈ ℛ_T, closure p := by
        rw [sUnion_eq_biUnion, hfinℛ.closure_biUnion]
      rwa [← heq]
    obtain ⟨p, hpℛ, hjap⟩ := mem_iUnion₂.mp hja_bi
    have hp : p ∈ Γ.R := hℛ_T hpℛ
    have hp_sub : p ⊆ j '' r :=
      (subset_sUnion_of_mem hpℛ).trans ((le_of_eq hsU).trans (image_mono sdiff_subset))
    obtain ⟨γ, hγ⟩ := exists_edgePar Γ
    rcases isEmpty_or_nonempty (halfEdges Γ γ (j a)) with h0 | ⟨⟨he_pair, hhe_mem⟩⟩
    · have h2 : ¬ 2 ≤ Nat.card (halfEdges Γ γ (j a)) := by
        have : Nat.card (halfEdges Γ γ (j a)) = 0 := Nat.card_eq_zero.mpr (Or.inl h0)
        omega
      obtain ⟨W_p, hW_p, hja_Wp, hWp_sub⟩ := exists_nbhd_of_few hT hγ hja_V h2 hp hjap
      have hno : ∀ g ∈ Γ.E, j a ∉ closure g := by
        intro g hg hjag
        obtain ⟨b, hb⟩ := exists_end_eq hγ hg hja_V hjag
        exact h0.false ⟨(g, b), hg, hb⟩
      let T_cl : Set T := (Γ.V \ {j a}) ∪ ⋃ g ∈ Γ.E, closure g
      have hT_cl : IsClosed T_cl := (Γ.finite_V.subset sdiff_subset).isClosed.union
        (Γ.finite_edges.isClosed_biUnion fun _ _ => isClosed_closure)
      have hja_Tcl : j a ∉ T_cl := by
        rintro (h | h)
        · exact h.2 rfl
        · obtain ⟨g, hg, hjag⟩ := mem_iUnion₂.mp h
          exact hno g hg hjag
      obtain ⟨D, D', hD, hD', hja_D', hD'D, hDT, -⟩ :=
        exists_closedDisc_nbhd hT (hW_p.inter hT_cl.isOpen_compl) ⟨hja_Wp, hja_Tcl⟩
      obtain ⟨y, hyD', hyp⟩ := mem_closure_iff.mp hjap D' hD' hja_D'
      have hD_sub : D ⊆ p ∪ {j a} := by
        intro u huD
        by_cases hu_ja : u = j a
        · exact Or.inr hu_ja
        · left
          have hu_cl : u ∈ closure p := hWp_sub (hDT huD).1
          have hu_notU : u ∉ Γ.U := by
            intro huU
            by_cases huV : u ∈ Γ.V
            · exact (hDT huD).2 (Or.inl ⟨huV, hu_ja⟩)
            · obtain ⟨g, hg, hug⟩ := Γ.exists_edge_of_mem huU huV
              exact (hDT huD).2 (Or.inr (mem_iUnion₂.mpr ⟨g, hg, subset_closure hug⟩))
          obtain ⟨q, hq, huq⟩ := exists_region_of_notMem hu_notU
          obtain ⟨z, hzq, hzp⟩ := mem_closure_iff.mp hu_cl q (region_isOpen hq) huq
          exact region_eq_of_mem hq hp hzq hzp ▸ huq
      obtain ⟨q_T, hq_T⟩ :=
        (hD.isPathConnected.joinedIn (j a) (hD'D hja_D') y (hD'D hyD')).mono hD_sub
      obtain ⟨w, hwr, hjw⟩ := hp_sub hyp
      have hex_q : ∀ t : I, ∃ x ∈ r ∪ {a}, j x = q_T t := by
        intro t
        rcases hq_T t with htp | ht_eq
        · obtain ⟨x, hxr, hjx⟩ := hp_sub htp
          exact ⟨x, Or.inl hxr, hjx⟩
        · exact ⟨a, Or.inr rfl, (mem_singleton_iff.mp ht_eq).symm⟩
      choose q_S hq_S_mem hq_S_eq using hex_q
      have hq_S_cont : Continuous q_S := hj.isEmbedding.continuous_iff.mpr (by
        have : j ∘ q_S = q_T := funext hq_S_eq
        rw [this]
        exact q_T.continuous)
      refine ⟨w, hwr, ⟨⟨q_S, hq_S_cont⟩, ?_, ?_⟩, hq_S_mem⟩
      · exact hj.injective ((hq_S_eq 0).trans q_T.source)
      · exact hj.injective ((hq_S_eq 1).trans (q_T.target.trans hjw.symm))
    · obtain ⟨g, hg_cont, hg0, hgt⟩ := exists_access hT Γ hγ hja_V ⟨he_pair, hhe_mem⟩ hp hjap
      have hg1 : g 1 ∈ p := hgt 1 zero_lt_one
      obtain ⟨w, hwr, hjw⟩ := hp_sub hg1
      have hex_g : ∀ t : I, ∃ x ∈ r ∪ {a}, j x = g t := by
        intro t
        rcases eq_or_lt_of_le (unitInterval.nonneg t) with h0 | ht_pos
        · have ht0 : t = 0 := Subtype.ext h0.symm
          rw [ht0, hg0]
          exact ⟨a, Or.inr rfl, rfl⟩
        · obtain ⟨x, hxr, hjx⟩ := hp_sub (hgt t ht_pos)
          exact ⟨x, Or.inl hxr, hjx⟩
      choose g_S hg_S_mem hg_S_eq using hex_g
      have hg_S_cont : Continuous g_S := hj.isEmbedding.continuous_iff.mpr (by
        have : j ∘ g_S = g := funext hg_S_eq
        rw [this]
        exact hg_cont)
      refine ⟨w, hwr, ⟨⟨g_S, hg_S_cont⟩, ?_, ?_⟩, hg_S_mem⟩
      · exact hj.injective ((hg_S_eq 0).trans hg0)
      · exact hj.injective ((hg_S_eq 1).trans hjw.symm)
  · obtain ⟨r', hr', har'⟩ := exists_region_of_notMem haU
    obtain ⟨z, hzr', hzr⟩ := mem_closure_iff.mp har r' (region_isOpen hr') har'
    have har_mem : a ∈ r := region_eq_of_mem hr' hr hzr' hzr ▸ har'
    exact ⟨a, har_mem, JoinedIn.refl (Or.inl har_mem)⟩

/-- Any two points `a, b ∈ closure r ∩ (G.U \ G.V)ᶜ` (`r ∈ G.R`) are joined in `r ∪ {a, b}`. -/
theorem joinedIn_region_union_pair (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {r : Set S} (hr : r ∈ G.R)
    {a b : S} (har : a ∈ closure r) (ha_norm : a ∈ (G.U \ G.V)ᶜ)
    (hbr : b ∈ closure r) (hb_norm : b ∈ (G.U \ G.V)ᶜ) :
    JoinedIn (r ∪ {a, b}) a b := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  obtain ⟨w_a, hwa, hja⟩ := joinedIn_region_of_mem_closure hS hG hr har ha_norm
  obtain ⟨w_b, hwb, hjb⟩ := joinedIn_region_of_mem_closure hS hG hr hbr hb_norm
  have hr_arc : IsArcConnected r :=
    isArcConnected_of_isOpen_of_isConnected hS (region_isOpen hr)
      ⟨region_nonempty hr, region_isPreconnected hr⟩
  have hj_mid : JoinedIn r w_a w_b :=
    isArcConnected_iff_joinedIn.mp hr_arc w_a hwa w_b hwb
  have h1 : JoinedIn (r ∪ {a, b}) a w_a := hja.mono (union_subset_union_right r
      (by intro x hx; exact Or.inl hx))
  have h2 : JoinedIn (r ∪ {a, b}) w_a w_b := hj_mid.mono subset_union_left
  have h3 : JoinedIn (r ∪ {a, b}) w_b b := hjb.symm.mono
      (union_subset_union_right r (by intro x hx; exact Or.inr hx))
  exact (h1.trans h2).trans h3

/-- Every point `x ∈ S` is joined in `(G.U \ G.V)ᶜ ∪ {x}` to a point of `⋃₀ G.R`. -/
theorem joinedIn_regions_of_any (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) (x : S) :
    ∃ w ∈ ⋃₀ G.R, JoinedIn ((G.U \ G.V)ᶜ ∪ {x}) x w := by
  have : T2Space S := hS.2.1
  by_cases hx : x ∈ (G.U \ G.V)ᶜ
  · have hfinR : G.R.Finite := finite_regions_of_isProper hS hG
    have hx_cl : x ∈ closure (⋃₀ G.R) := (closure_sUnion_regions_eq_univ hS hG).symm ▸ mem_univ x
    have hx_bi : x ∈ ⋃ r ∈ G.R, closure r := by
      have heq : closure (⋃₀ G.R) = ⋃ r ∈ G.R, closure r := by
        rw [sUnion_eq_biUnion, hfinR.closure_biUnion]
      rwa [← heq]
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx_bi
    obtain ⟨w, hwr, hjw⟩ := joinedIn_region_of_mem_closure hS hG hr hxr hx
    refine ⟨w, mem_sUnion.mpr ⟨r, hr, hwr⟩, hjw.mono ?_⟩
    rintro z (hzr | hzx)
    · exact Or.inl (fun h => region_subset hr hzr h.1)
    · exact Or.inr hzx
  · rw [mem_compl_iff, not_not] at hx
    have hx_not_bd : x ∉ bd S := fun hbd => hx.2 (hG ⟨hbd, hx.1⟩)
    obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, hK, hunion, hinter, hΓU, -, hΓV, -⟩ :=
      exists_capped_drawing hS G hG
    have : T2Space T := hT.2.1
    have hjx_U : j x ∈ Γ.U := hΓU ▸ ⟨x, Or.inl hx.1, rfl⟩
    have hjx_notV : j x ∉ Γ.V := by
      intro hjV
      obtain ⟨y, hy, hjy⟩ := hΓV hjV
      rcases hj.injective hjy ▸ hy with h | h
      · exact hx.2 h
      · exact hx_not_bd h
    have hjx_notK : j x ∉ K := by
      intro hjK
      have : j x ∈ range j ∩ K := ⟨⟨x, rfl⟩, hjK⟩
      rw [hinter] at this
      obtain ⟨x', hx'bd, hjx'⟩ := this
      exact hx_not_bd (hj.injective hjx' ▸ hx'bd)
    obtain ⟨e, he, hjxe⟩ := Γ.exists_edge_of_mem hjx_U hjx_notV
    obtain ⟨γ, hγ, hγ0, hγ1, hinj, hγe⟩ := exists_edge_param Γ he
    obtain ⟨t₀, ht₀, hγt₀⟩ : j x ∈ γ '' Ioo 0 1 := hγe.symm ▸ hjxe
    obtain ⟨M, a, b, g₁, g₂, _, g₄, g₅, _, g₇, g₈, g₉, g₁₀, g₁₁⟩ :=
      exists_edge_chart hT Γ he hγ hγ0 hγ1 hinj hγe ht₀ ht₀.1 ht₀.2
    have c : IsEdgeChart Γ γ t₀ M a b := ⟨g₁, g₂, g₄, g₅, g₇, g₈, g₉, g₁₀, g₁₁⟩
    let seg : I → ℂ := fun s => ((s : ℝ) / 2 : ℂ) * Complex.I
    have hseg_ball : ∀ s : I, seg s ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro s
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
        abs_of_nonneg (unitInterval.nonneg s)]
      linarith [unitInterval.le_one s]
    have hseg_cont : Continuous fun s : I => M (seg s) :=
      c.cont.comp_continuous (by fun_prop) hseg_ball
    have hseg_zero : M (seg 0) = j x := by
      change M (((0 : ℝ) / 2 : ℂ) * Complex.I) = j x
      simp [c.zero, hγt₀]
    have hseg_pos : ∀ s : I, (0 : I) < s → M (seg s) ∈ M '' IsEdgeChart.upper := by
      intro s hs
      have hs' : (0 : ℝ) < (s : ℝ) := hs
      refine ⟨seg s, ⟨hseg_ball s, ?_⟩, rfl⟩
      have him : (seg s).im = (s : ℝ) / 2 := by
        simp [seg, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
            Complex.ofReal_re]
      linarith [him, hs']
    obtain ⟨u₀, hu₀_pos, _, hu₀_notK⟩ :=
      exists_pos_le hseg_cont hK.isOpen_compl (hseg_zero.symm ▸ hjx_notK) (zero_lt_one' I)
    let m : I → I := fun t => ⟨(t : ℝ) * (u₀ : ℝ), mul_nonneg t.property.1 u₀.property.1,
      by nlinarith [t.property.1, t.property.2, u₀.property.1, u₀.property.2]⟩
    have hm_cont : Continuous m := Continuous.subtype_mk (by fun_prop) _
    have hm_le : ∀ t : I, m t ≤ u₀ := fun t => by
      change (t : ℝ) * (u₀ : ℝ) ≤ (u₀ : ℝ)
      nlinarith [t.property.2, u₀.property.1]
    have hex_q : ∀ t : I, ∃ z ∈ (G.U \ G.V)ᶜ ∪ {x}, j z = M (seg (m t)) := by
      intro t
      rcases eq_or_lt_of_le (unitInterval.nonneg t) with h0 | ht_pos
      · have ht0 : t = 0 := Subtype.ext h0.symm
        have hm0 : m t = 0 := Subtype.ext (by simp [m, ht0])
        rw [hm0, hseg_zero]
        exact ⟨x, Or.inr rfl, rfl⟩
      · have hmt_pos : (0 : I) < m t := by
          change (0 : ℝ) < (t : ℝ) * (u₀ : ℝ)
          exact mul_pos ht_pos hu₀_pos
        have h_notK : M (seg (m t)) ∈ Kᶜ := hu₀_notK (m t) (hm_le t)
        have h_range : M (seg (m t)) ∈ range j :=
          (hunion.symm ▸ mem_univ _).resolve_right h_notK
        obtain ⟨z, hjz⟩ := h_range
        have hz_notU : z ∉ G.U := fun hzU =>
          disjoint_left.mp c.upper_disjoint (hseg_pos (m t) hmt_pos)
            (hΓU ▸ ⟨z, Or.inl hzU, hjz⟩)
        exact ⟨z, Or.inl (fun h => hz_notU h.1), hjz⟩
    choose q_S hq_S_mem hq_S_eq using hex_q
    have hq_S_cont : Continuous q_S := hj.isEmbedding.continuous_iff.mpr (by
      have : j ∘ q_S = fun t => M (seg (m t)) := funext hq_S_eq
      rw [this]
      exact hseg_cont.comp hm_cont)
    have hq1_notU : q_S 1 ∉ G.U := by
      intro hU
      have hm1 : m 1 = u₀ := Subtype.ext (by simp [m])
      exact disjoint_left.mp c.upper_disjoint
        (hm1 ▸ hseg_pos u₀ hu₀_pos)
        (hΓU ▸ ⟨q_S 1, Or.inl hU, hq_S_eq 1⟩)
    obtain ⟨r, hr, hq1r⟩ := exists_region_of_notMem hq1_notU
    refine ⟨q_S 1, mem_sUnion.mpr ⟨r, hr, hq1r⟩, ⟨⟨q_S, hq_S_cont⟩, ?_, rfl⟩, hq_S_mem⟩
    have hm0 : m 0 = 0 := Subtype.ext (by simp [m])
    exact hj.injective ((hq_S_eq 0).trans (hm0.symm ▸ hseg_zero))

/-- Any two points `w₁, w₂ ∈ ⋃₀ G.R` are joined in `(G.U \ G.V)ᶜ`. -/
theorem joinedIn_normal_of_mem_regions (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {w₁ w₂ : S}
    (hw₁ : w₁ ∈ ⋃₀ G.R) (hw₂ : w₂ ∈ ⋃₀ G.R) :
    JoinedIn (G.U \ G.V)ᶜ w₁ w₂ := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  obtain ⟨r₁, hr₁, hw₁r₁⟩ := mem_sUnion.mp hw₁
  obtain ⟨r₂, hr₂, hw₂r₂⟩ := mem_sUnion.mp hw₂
  obtain ⟨w₁', hw₁'r₁, hw₁'_bd⟩ :=
    mem_closure_iff.mp (mem_closure_compl_bd (hS.2.2 w₁)) r₁ (region_isOpen hr₁) hw₁r₁
  obtain ⟨w₂', hw₂'r₂, hw₂'_bd⟩ :=
    mem_closure_iff.mp (mem_closure_compl_bd (hS.2.2 w₂)) r₂ (region_isOpen hr₂) hw₂r₂
  have hj₁ : JoinedIn (G.U \ G.V)ᶜ w₁ w₁' := by
    have hr₁_arc := isArcConnected_of_isOpen_of_isConnected hS (region_isOpen hr₁)
      ⟨region_nonempty hr₁, region_isPreconnected hr₁⟩
    exact (isArcConnected_iff_joinedIn.mp hr₁_arc w₁ hw₁r₁ w₁' hw₁'r₁).mono
      fun z hz h => region_subset hr₁ hz h.1
  have hj₂ : JoinedIn (G.U \ G.V)ᶜ w₂' w₂ := by
    have hr₂_arc := isArcConnected_of_isOpen_of_isConnected hS (region_isOpen hr₂)
      ⟨region_nonempty hr₂, region_isPreconnected hr₂⟩
    exact (isArcConnected_iff_joinedIn.mp hr₂_arc w₂' hw₂'r₂ w₂ hw₂r₂).mono
      fun z hz h => region_subset hr₂ hz h.1
  obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, -, -, -, hΓU, -, hΓV, hℛ_map⟩ :=
    exists_capped_drawing hS G hG
  have : T2Space T := hT.2.1
  obtain ⟨ℛ_T, hℛ_T, h_cl_eq, hsU⟩ := hℛ_map G.R Subset.rfl
  have hcl_S : closure (⋃₀ G.R) = univ := closure_sUnion_regions_eq_univ hS hG
  have hS_arc : IsArcConnected (univ : Set S) :=
    isArcConnected_of_isOpen_of_isConnected hS isOpen_univ isConnected_univ
  obtain ⟨p_S, _⟩ := isArcConnected_iff_joinedIn.mp hS_arc w₁' (mem_univ _) w₂' (mem_univ _)
  have h_in_cl : ∀ z : S, j z ∈ closure (⋃₀ ℛ_T) := fun z => by
    rw [← h_cl_eq, hcl_S]
    exact ⟨z, mem_univ z, rfl⟩
  let a_T : closure (⋃₀ ℛ_T) := ⟨j w₁', h_in_cl w₁'⟩
  let b_T : closure (⋃₀ ℛ_T) := ⟨j w₂', h_in_cl w₂'⟩
  have ha_T : a_T.val ∈ ⋃₀ ℛ_T := by
    change j w₁' ∈ ⋃₀ ℛ_T
    rw [hsU]
    exact ⟨w₁', ⟨mem_sUnion.mpr ⟨r₁, hr₁, hw₁'r₁⟩, hw₁'_bd⟩, rfl⟩
  have hb_T : b_T.val ∈ ⋃₀ ℛ_T := by
    change j w₂' ∈ ⋃₀ ℛ_T
    rw [hsU]
    exact ⟨w₂', ⟨mem_sUnion.mpr ⟨r₂, hr₂, hw₂'r₂⟩, hw₂'_bd⟩, rfl⟩
  let p_T : Path a_T b_T :=
    { toFun := fun t => ⟨j (p_S t), h_in_cl (p_S t)⟩
      continuous_toFun := Continuous.subtype_mk (hj.continuous.comp p_S.continuous) _
      source' := Subtype.ext (congrArg j p_S.source)
      target' := Subtype.ext (congrArg j p_S.target) }
  obtain ⟨q_T, -, hq_T_norm⟩ := exists_homotopic_normal_path_in_closed hT Γ hℛ_T ha_T hb_T p_T
  have hex_q : ∀ t : I, ∃ z ∈ (G.U \ G.V)ᶜ, j z = (q_T t).val := by
    intro t
    have ht_cl : (q_T t).val ∈ j '' closure (⋃₀ G.R) := h_cl_eq.symm ▸ (q_T t).property
    obtain ⟨z, _, hjz⟩ := ht_cl
    refine ⟨z, ?_, hjz⟩
    rintro ⟨hzU, hzV⟩
    have hz_not_bd : z ∉ bd S := fun hbd => hzV (hG ⟨hbd, hzU⟩)
    have hjz_U : (q_T t).val ∈ Γ.U := hjz ▸ hΓU ▸ ⟨z, Or.inl hzU, rfl⟩
    have hjz_notV : (q_T t).val ∉ Γ.V := by
      intro hjV
      obtain ⟨y, hy, hjy⟩ := hΓV (hjz ▸ hjV)
      rcases hj.injective hjy ▸ hy with h | h
      · exact hzV h
      · exact hz_not_bd h
    exact hq_T_norm t ⟨hjz_U, hjz_notV⟩
  choose q_S hq_S_mem hq_S_eq using hex_q
  have hq_S_cont : Continuous q_S := hj.isEmbedding.continuous_iff.mpr (by
    have : j ∘ q_S = fun t => (q_T t).val := funext hq_S_eq
    rw [this]
    exact continuous_subtypeVal.comp q_T.continuous)
  have hj_mid : JoinedIn (G.U \ G.V)ᶜ w₁' w₂' := by
    refine ⟨⟨⟨q_S, hq_S_cont⟩, ?_, ?_⟩, hq_S_mem⟩
    · exact hj.injective ((hq_S_eq 0).trans (congrArg Subtype.val q_T.source))
    · exact hj.injective ((hq_S_eq 1).trans (congrArg Subtype.val q_T.target))
  exact (hj₁.trans hj_mid).trans hj₂

/-- For any two distinct points `x, y ∈ S` on a connected surface `S` with a proper drawing `G`,
there is a `[0, 1]`-arc `X` with ends `x, y` such that `(G.U ∩ X).Finite` (and in fact
`G.U ∩ X ⊆ G.V ∪ {x, y}`). -/
theorem exists_lineWithEnds_finite_inter_U (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {x y : S} (hxy : x ≠ y) :
    ∃ X : Set S, IsLineWithEnds X x y ∧ G.U ∩ X ⊆ G.V ∪ {x, y} ∧ (G.U ∩ X).Finite := by
  have : T2Space S := hS.2.1
  obtain ⟨w_x, hwx, hjx⟩ := joinedIn_regions_of_any hS hG x
  obtain ⟨w_y, hwy, hjy⟩ := joinedIn_regions_of_any hS hG y
  have hj_mid := joinedIn_normal_of_mem_regions hS hG hwx hwy
  have h1 : JoinedIn ((G.U \ G.V)ᶜ ∪ {x, y}) x w_x :=
    hjx.mono (union_subset_union_right _ (by intro z hz; exact Or.inl hz))
  have h2 : JoinedIn ((G.U \ G.V)ᶜ ∪ {x, y}) w_x w_y := hj_mid.mono subset_union_left
  have h3 : JoinedIn ((G.U \ G.V)ᶜ ∪ {x, y}) w_y y :=
    hjy.symm.mono (union_subset_union_right _ (by intro z hz; exact Or.inr (mem_singleton_iff.mpr
        hz)))
  have hj_xy := (h1.trans h2).trans h3
  obtain ⟨X, hX_sub, hX_line⟩ :=
    ((joinedIn_iff_eq_or_exists_isLineWithEnds (Z := (G.U \ G.V)ᶜ ∪ {x, y})
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).mp hj_xy).resolve_left hxy
  have hUX : G.U ∩ X ⊆ G.V ∪ {x, y} := by
    rintro z ⟨hzU, hzX⟩
    rcases hX_sub hzX with hz_norm | hz_xy
    · exact Or.inl (by_contra fun hzV => hz_norm ⟨hzU, hzV⟩)
    · exact Or.inr hz_xy
  exact ⟨X, hX_line, hUX, (G.finite_V.union ((finite_singleton y).insert x)).subset hUX⟩

/-- Any `[0, 1]`-arc `X` with ends `x, y` and `(G.U ∩ X).Finite` bounds `distPoint G x y`. -/
@[nolint unusedArguments] theorem distPoint_le_of_lineWithEnds [T2Space S] {G : Drawing S}
    {X : Set S} {x y : S}
    (hX : IsLineWithEnds X x y) (hfin : (G.U ∩ X).Finite) :
    distPoint G x y ≤ (G.U ∩ X).ncard := by
  have hxy : x ≠ y := hX.ne'
  simp only [distPoint, hxy, ↓reduceIte]
  exact Nat.sInf_le ⟨X, hX, hfin, rfl⟩

/-- For distinct points `x, y ∈ S`, `distPoint G x y` is attained by a `[0, 1]`-arc `X`. -/
theorem distPoint_exists_arc (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {x y : S} (hxy : x ≠ y) :
    ∃ X : Set S, IsLineWithEnds X x y ∧ (G.U ∩ X).Finite ∧ (G.U ∩ X).ncard = distPoint G x y := by
  obtain ⟨X₀, hX₀, _, hfin₀⟩ := exists_lineWithEnds_finite_inter_U hS hG hxy
  have hne : {n : ℕ | ∃ X : Set S,
      IsLineWithEnds X x y ∧ (G.U ∩ X).Finite ∧ (G.U ∩ X).ncard = n}.Nonempty :=
    ⟨(G.U ∩ X₀).ncard, X₀, hX₀, hfin₀, rfl⟩
  obtain ⟨X, hX, hfin, hcard⟩ := Nat.sInf_mem hne
  refine ⟨X, hX, hfin, ?_⟩
  simp only [distPoint, hxy, ↓reduceIte, hcard]

/-- If a region `r ∈ G.R` meets `nearSet G t A`, then `r ⊆ nearSet G t A`. -/
theorem region_subset_nearSet_of_mem (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {r A : Set S} {t : ℕ}
    (hr : r ∈ G.R) {x : S} (hxr : x ∈ r) (hxA : x ∈ nearSet G t A) :
    r ⊆ nearSet G t A := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  intro x' hx'r
  obtain ⟨y, hyA, hxy_le⟩ := hxA
  refine ⟨y, hyA, ?_⟩
  by_cases hx'y : x' = y
  · subst hx'y
    have hx'_notU : x' ∉ G.U := region_subset hr hx'r
    simp [distPoint, hx'_notU]
  · have hr_arc : IsArcConnected r :=
      isArcConnected_of_isOpen_of_isConnected hS (region_isOpen hr)
        ⟨region_nonempty hr, region_isPreconnected hr⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨L, hLr, hL_line⟩ := hr_arc x' hx'r x hxr hx'y
      have hUL_empty : G.U ∩ L = ∅ := eq_empty_iff_forall_notMem.mpr
        fun z ⟨hzU, hzL⟩ => region_subset hr (hLr hzL) hzU
      have hle := distPoint_le_of_lineWithEnds (G := G) hL_line (by simp [hUL_empty])
      rw [hUL_empty, ncard_empty] at hle
      exact hle.trans (Nat.zero_le t)
    · obtain ⟨X, hX_line, hX_fin, hX_card⟩ := distPoint_exists_arc hS hG hxy
      have hj_r : JoinedIn r x' x := isArcConnected_iff_joinedIn.mp hr_arc x' hx'r x hxr
      have hj_X : JoinedIn X x y :=
        (joinedIn_iff_eq_or_exists_isLineWithEnds (Z := X) hX_line.left_mem hX_line.right_mem).mpr
          (Or.inr ⟨X, Subset.rfl, hX_line⟩)
      have hj_union : JoinedIn (r ∪ X) x' y :=
        (hj_r.mono subset_union_left).trans (hj_X.mono subset_union_right)
      obtain ⟨X', hX'_sub, hX'_line⟩ :=
        ((joinedIn_iff_eq_or_exists_isLineWithEnds (Z := r ∪ X)
          (Or.inl hx'r) (Or.inr hX_line.right_mem)).mp hj_union).resolve_left hx'y
      have hUX'_sub : G.U ∩ X' ⊆ G.U ∩ X := by
        rintro z ⟨hzU, hzX'⟩
        rcases hX'_sub hzX' with hzr | hzX
        · exact False.elim (region_subset hr hzr hzU)
        · exact ⟨hzU, hzX⟩
      have hX'_fin : (G.U ∩ X').Finite := hX_fin.subset hUX'_sub
      calc distPoint G x' y
        _ ≤ (G.U ∩ X').ncard := distPoint_le_of_lineWithEnds hX'_line hX'_fin
        _ ≤ (G.U ∩ X).ncard := ncard_le_ncard hUX'_sub hX_fin
        _ = distPoint G x y := hX_card
        _ ≤ t := hxy_le

/-- For any `G`-normal subset `F₀ ⊆ S`, `closure (nearSet G t F₀)` is the closure of the union of
the regions of `G` contained in `nearSet G t F₀`. -/
theorem closure_nearSet_eq_closure_sUnion_regions (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {F₀ : Set S} (hF₀_norm : G.IsNormal F₀) (t : ℕ) :
    closure (nearSet G t F₀) = closure (⋃₀ {r ∈ G.R | r ⊆ nearSet G t F₀}) := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  apply Subset.antisymm
  · refine closure_minimal (fun x hx => ?_) isClosed_closure
    obtain ⟨y, hyF₀, hxy_le⟩ := hx
    by_cases hxy : x = y
    · subst hxy
      have hfinR : G.R.Finite := finite_regions_of_isProper hS hG
      have hx_cl : x ∈ closure (⋃₀ G.R) := (closure_sUnion_regions_eq_univ hS hG).symm ▸ mem_univ x
      have hx_bi : x ∈ ⋃ r ∈ G.R, closure r := by
        have heq : closure (⋃₀ G.R) = ⋃ r ∈ G.R, closure r := by
          rw [sUnion_eq_biUnion, hfinR.closure_biUnion]
        rwa [← heq]
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx_bi
      have hx_norm : x ∈ (G.U \ G.V)ᶜ := fun ⟨hxU, hxV⟩ => hxV (hF₀_norm ⟨hyF₀, hxU⟩)
      obtain ⟨x₀, hx₀r⟩ := region_nonempty hr
      have hr_sub : r ⊆ nearSet G t F₀ := by
        by_cases hx₀x : x₀ = x
        · subst hx₀x
          exact region_subset_nearSet_of_mem hS hG hr hx₀r ⟨x₀, hyF₀, hxy_le⟩
        · have hj := joinedIn_region_union_pair hS hG hr (subset_closure hx₀r)
            (fun h => region_subset hr hx₀r h.1) hxr hx_norm
          obtain ⟨L, hL_sub, hL_line⟩ :=
            ((joinedIn_iff_eq_or_exists_isLineWithEnds (Z := r ∪ {x₀, x})
              (Or.inl hx₀r) (Or.inr (Or.inr rfl))).mp hj).resolve_left hx₀x
          have hUL_sub : G.U ∩ L ⊆ G.U ∩ {x} := by
            rintro z ⟨hzU, hzL⟩
            rcases hL_sub hzL with hzr | (rfl | hz_x)
            · exact False.elim (region_subset hr hzr hzU)
            · exact False.elim (region_subset hr hx₀r hzU)
            · exact ⟨hzU, hz_x⟩
          have hUL_fin : (G.U ∩ L).Finite := ((finite_singleton x).inter_of_right G.U).subset
              hUL_sub
          have hx₀_near : x₀ ∈ nearSet G t F₀ := by
            refine ⟨x, hyF₀, ?_⟩
            calc distPoint G x₀ x
              _ ≤ (G.U ∩ L).ncard := distPoint_le_of_lineWithEnds hL_line hUL_fin
              _ ≤ (G.U ∩ {x}).ncard := ncard_le_ncard hUL_sub
                  ((finite_singleton x).inter_of_right G.U)
              _ = distPoint G x x := by
                by_cases hxU : x ∈ G.U
                · have heq : G.U ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hxU)
                  simp [distPoint, hxU]
                · have heq : G.U ∩ {x} = ∅ := eq_empty_iff_forall_notMem.mpr
                    fun z ⟨hzU, hzx⟩ => hxU (mem_singleton_iff.mp hzx ▸ hzU)
                  simp [distPoint, hxU, heq]
              _ ≤ t := hxy_le
          exact region_subset_nearSet_of_mem hS hG hr hx₀r hx₀_near
      have hr_mem : r ∈ {r ∈ G.R | r ⊆ nearSet G t F₀} := ⟨hr, hr_sub⟩
      exact closure_mono (subset_sUnion_of_mem hr_mem) hxr
    · obtain ⟨X, hX_line, hX_fin, hX_card⟩ := distPoint_exists_arc hS hG hxy
      obtain ⟨e, he0, he1⟩ := id hX_line
      let g : I → S := fun s => (e s).val
      have hgc : Continuous g := continuous_subtypeVal.comp e.continuous
      have hgi : Function.Injective g := Subtype.val_injective.comp e.injective
      have hg0 : g 0 = x := he0
      have hg1 : g 1 = y := he1
      have hfin_sdiff : ((G.U ∩ X) \ {x}).Finite := hX_fin.subset sdiff_subset
      have h_open : IsOpen (((G.U ∩ X) \ {x})ᶜ) := hfin_sdiff.isClosed.isOpen_compl
      have hx_mem_open : g 0 ∈ ((G.U ∩ X) \ {x})ᶜ := by
        rw [hg0]
        exact fun h => h.2 rfl
      obtain ⟨u₀, hu₀_pos, _, hu₀_mem⟩ :=
        exists_pos_le hgc h_open hx_mem_open (zero_lt_one' I)
      have h_disj_U : ∀ s ∈ Ioc (0 : I) u₀, g s ∉ G.U := by
        intro s ⟨hs_pos, hs_le⟩ hsU
        have hs_ne0 : s ≠ 0 := ne_of_gt hs_pos
        have hgs_ne_x : g s ≠ x := fun h => hs_ne0 (hgi (h.trans hg0.symm))
        exact hu₀_mem s hs_le ⟨⟨hsU, (e s).property⟩, hgs_ne_x⟩
      have hgu₀_notU : g u₀ ∉ G.U := h_disj_U u₀ ⟨hu₀_pos, le_rfl⟩
      obtain ⟨r, hr, hgu₀_r⟩ := exists_region_of_notMem hgu₀_notU
      have hIoc_conn : IsPreconnected (g '' Ioc 0 u₀) :=
        (isPreconnected_Ioc (a := (0 : I)) (b := u₀)).image g hgc.continuousOn
      have hIoc_disj : Disjoint (g '' Ioc 0 u₀) G.U :=
        disjoint_left.mpr (by rintro _ ⟨s, hs, rfl⟩; exact h_disj_U s hs)
      have hIoc_sub_r : g '' Ioc 0 u₀ ⊆ r :=
        subset_region hr hIoc_conn hIoc_disj ⟨u₀, ⟨hu₀_pos, le_rfl⟩, rfl⟩ hgu₀_r
      have hxr : x ∈ closure r := by
        have h0_cl : (0 : I) ∈ closure (Ioc (0 : I) u₀) := by
          rw [closure_Ioc (ne_of_lt hu₀_pos)]
          exact ⟨le_rfl, hu₀_pos.le⟩
        have hgx := image_closure_subset_closure_image hgc ⟨0, h0_cl, hg0⟩
        exact closure_mono hIoc_sub_r hgx
      have hgu₀_near : g u₀ ∈ nearSet G t F₀ := by
        refine ⟨y, hyF₀, ?_⟩
        rcases eq_or_lt_of_le (unitInterval.le_one u₀) with hu₀1 | hu₀_lt1
        · have hu₀_eq1 : u₀ = 1 := Subtype.ext hu₀1
          rw [hu₀_eq1, hg1] at hgu₀_notU ⊢
          simp [distPoint, hgu₀_notU]
        · have hL_sub : g '' Icc u₀ 1 ⊆ X := by
            rintro _ ⟨s, _, rfl⟩
            exact (e s).property
          have hL_line : IsLineWithEnds (g '' Icc u₀ 1) (g u₀) y :=
            hg1 ▸ isLine_piece hgc hgi hu₀_lt1
          have hUL_sub : G.U ∩ (g '' Icc u₀ 1) ⊆ G.U ∩ X := inter_subset_inter_right G.U hL_sub
          have hUL_fin : (G.U ∩ (g '' Icc u₀ 1)).Finite := hX_fin.subset hUL_sub
          calc distPoint G (g u₀) y
            _ ≤ (G.U ∩ (g '' Icc u₀ 1)).ncard := distPoint_le_of_lineWithEnds hL_line hUL_fin
            _ ≤ (G.U ∩ X).ncard := ncard_le_ncard hUL_sub hX_fin
            _ = distPoint G x y := hX_card
            _ ≤ t := hxy_le
      have hr_sub : r ⊆ nearSet G t F₀ :=
        region_subset_nearSet_of_mem hS hG hr hgu₀_r hgu₀_near
      have hr_mem : r ∈ {r ∈ G.R | r ⊆ nearSet G t F₀} := ⟨hr, hr_sub⟩
      exact closure_mono (subset_sUnion_of_mem hr_mem) hxr
  · exact closure_mono (sUnion_subset fun _ hr => hr.2)

/-- For a proper drawing `G` on a connected surface `S`, if an edge `e ∈ G.E` meets `closure r` for
a region `r ∈ G.R`, then `closure e ⊆ closure r`. -/
theorem edge_closure_subset_closure_region (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {e r : Set S} (he : e ∈ G.E) (hr : r ∈ G.R)
    {z : S} (hze : z ∈ e) (hzr : z ∈ closure r) :
    closure e ⊆ closure r := by
  obtain ⟨T, topT, j, K, Γ, hT, hT_conn, hj, -, -, -, hΓU, -, hΓV, hℛ_map⟩ :=
    exists_capped_drawing hS G hG
  have : T2Space T := hT.2.1
  obtain ⟨ℛ_T, hℛ_T, h_cl_eq, -⟩ := hℛ_map {r} (singleton_subset_iff.mpr hr)
  rw [sUnion_singleton] at h_cl_eq
  have hnice := isGammaNice_closure_sUnion_regions hT Γ hℛ_T
  have hjx_UV : ∀ x ∈ e, j x ∈ Γ.U ∧ j x ∉ Γ.V := by
    intro x hxe
    have hxU : x ∈ G.U := (he.2.1 hxe).1
    have hxV : x ∉ G.V := (he.2.1 hxe).2
    have hx_not_bd : x ∉ bd S := fun hbd => hxV (hG ⟨hbd, hxU⟩)
    refine ⟨hΓU ▸ ⟨x, Or.inl hxU, rfl⟩, fun hjV => ?_⟩
    obtain ⟨y, hy, hjy⟩ := hΓV hjV
    rcases hj.injective hjy ▸ hy with h | h
    · exact hxV h
    · exact hx_not_bd h
  obtain ⟨e_T, he_T, hjz_eT⟩ := Γ.exists_edge_of_mem (hjx_UV z hze).1 (hjx_UV z hze).2
  have he_T_sub : e_T ⊆ closure (⋃₀ ℛ_T) :=
    nice_edge hnice he_T ⟨j z, hjz_eT, h_cl_eq ▸ ⟨z, hzr, rfl⟩⟩
  have he_sub : e ⊆ closure r := by
    by_contra hnot
    obtain ⟨w, hwe, hwr⟩ := not_subset.mp hnot
    let O₁ : Set S := j ⁻¹' (Γ.U \ e_T)ᶜ
    have hO₁ : IsOpen O₁ := (isClosed_U_sdiff_edge Γ he_T).isOpen_compl.preimage hj.continuous
    have hO₂' : IsOpen (j ⁻¹' (closure e_T)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage hj.continuous
    have hcov : e ⊆ O₁ ∪ j ⁻¹' (closure e_T)ᶜ := by
      intro x hxe
      by_cases hjx : j x ∈ e_T
      · exact Or.inl fun h => h.2 hjx
      · refine Or.inr fun hjx_cl => ?_
        have hjx_in : j x ∈ closure e_T \ Γ.V := ⟨hjx_cl, (hjx_UV x hxe).2⟩
        rw [Γ.closure_diff_V he_T] at hjx_in
        exact hjx hjx_in
    have hz_O₁ : z ∈ e ∩ O₁ := ⟨hze, fun h => h.2 hjz_eT⟩
    have hw_O₂ : w ∈ e ∩ j ⁻¹' (closure e_T)ᶜ := by
      refine ⟨hwe, fun hjw_cl => hwr ?_⟩
      have hjw_r : j w ∈ j '' closure r :=
        h_cl_eq.symm ▸ closure_minimal he_T_sub isClosed_closure hjw_cl
      obtain ⟨w', hw', hjw'⟩ := hjw_r
      exact hj.injective hjw' ▸ hw'
    obtain ⟨x, hxe, hxO₁, hxO₂⟩ :=
      he.2.2.1.isConnected.isPreconnected O₁ (j ⁻¹' (closure e_T)ᶜ) hO₁ hO₂' hcov ⟨z, hz_O₁⟩
          ⟨w, hw_O₂⟩
    have hjx_eT : j x ∈ e_T := by_contra fun h => hxO₁ ⟨(hjx_UV x hxe).1, h⟩
    exact hxO₂ (subset_closure hjx_eT)
  exact closure_minimal he_sub isClosed_closure

/-- If `z ∈ G.U ∩ closure r₁ ∩ closure r₂` for regions `r₁, r₂ ∈ G.R` of a proper drawing `G`,
then there is a vertex `v ∈ G.V ∩ closure r₁ ∩ closure r₂`. -/
theorem exists_vertex_in_closure_regions (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {r₁ r₂ : Set S} (hr₁ : r₁ ∈ G.R) (hr₂ : r₂ ∈ G.R)
    {z : S} (hzU : z ∈ G.U) (hz₁ : z ∈ closure r₁) (hz₂ : z ∈ closure r₂) :
    ∃ v ∈ G.V, v ∈ closure r₁ ∧ v ∈ closure r₂ := by
  have : T2Space S := hS.2.1
  by_cases hzV : z ∈ G.V
  · exact ⟨z, hzV, hz₁, hz₂⟩
  · obtain ⟨e, he, hze⟩ := G.exists_edge_of_mem hzU hzV
    obtain ⟨γ, hγ, hγ0, -, -, hγe⟩ := exists_edge_param G he
    have he_cl₁ := edge_closure_subset_closure_region hS hG he hr₁ hze hz₁
    have he_cl₂ := edge_closure_subset_closure_region hS hG he hr₂ hze hz₂
    have h0_cl : γ 0 ∈ closure e := by
      rw [← hγe]
      have h0 : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨le_rfl, zero_le_one⟩
      exact image_closure_subset_closure_image hγ ⟨0, h0, rfl⟩
    exact ⟨γ 0, hγ0, he_cl₁ h0_cl, he_cl₂ h0_cl⟩

/-- Auxiliary induction for `exists_normal_arc_of_lineWithEnds`: for any `[0, 1]`-arc `X` with ends
`a, b ∈ (G.U \ G.V)ᶜ` and `(G.U ∩ X).Finite`, there is a finite subset `W ⊆ G.V` of cardinality at
most `(G.U ∩ (X \ {a, b})).ncard` such that `JoinedIn (G.Uᶜ ∪ W ∪ {a, b}) a b`. -/
theorem exists_joinedIn_normal_of_lineWithEnds (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) :
    ∀ m : ℕ, ∀ {a b : S} {X : Set S},
      a ∈ (G.U \ G.V)ᶜ → b ∈ (G.U \ G.V)ᶜ →
      IsLineWithEnds X a b → (G.U ∩ X).Finite → (G.U ∩ (X \ {a, b})).ncard ≤ m →
      ∃ W ⊆ G.V, W.Finite ∧ W.ncard ≤ m ∧ JoinedIn (G.Uᶜ ∪ W ∪ {a, b}) a b := by
  have : T2Space S := hS.2.1
  intro m
  induction m with
  | zero =>
    intro a b X _ _ hX hX_fin hm
    have hfin_int : (G.U ∩ (X \ {a, b})).Finite :=
      hX_fin.subset (inter_subset_inter_right _ sdiff_subset)
    have hempty : G.U ∩ (X \ {a, b}) = ∅ :=
      (ncard_eq_zero hfin_int).mp (Nat.eq_zero_of_le_zero hm)
    refine ⟨∅, empty_subset _, finite_empty, by simp, ?_⟩
    have hjX : JoinedIn X a b :=
      (joinedIn_iff_eq_or_exists_isLineWithEnds (Z := X) hX.left_mem hX.right_mem).mpr
        (Or.inr ⟨X, Subset.rfl, hX⟩)
    refine hjX.mono fun z hzX => ?_
    by_cases hz_ab : z ∈ ({a, b} : Set S)
    · exact Or.inr hz_ab
    · refine Or.inl (Or.inl fun hzU => ?_)
      have : z ∈ G.U ∩ (X \ {a, b}) := ⟨hzU, hzX, hz_ab⟩
      rw [hempty] at this
      exact this
  | succ m ih =>
    intro a b X ha hb hX hX_fin hm
    have hfin_int : (G.U ∩ (X \ {a, b})).Finite :=
      hX_fin.subset (inter_subset_inter_right _ sdiff_subset)
    rcases le_or_gt (G.U ∩ (X \ {a, b})).ncard m with hle | hgt
    · obtain ⟨W, hWV, hWfin, hWcard, hj⟩ := ih ha hb hX hX_fin hle
      exact ⟨W, hWV, hWfin, hWcard.trans (Nat.le_succ m), hj⟩
    · have hm_eq : (G.U ∩ (X \ {a, b})).ncard = m + 1 := le_antisymm hm hgt
      obtain ⟨e, he0, he1⟩ := id hX
      let g : I → S := fun s => (e s).val
      have hgc : Continuous g := continuous_subtypeVal.comp e.continuous
      have hgi : Function.Injective g := Subtype.val_injective.comp e.injective
      have hg0 : g 0 = a := he0
      have hg1 : g 1 = b := he1
      let M : Set I := {s : I | s ∈ Ioo (0 : I) 1 ∧ g s ∈ G.U}
      have hM_image : g '' M = G.U ∩ (X \ {a, b}) := by
        ext z
        constructor
        · rintro ⟨s, ⟨⟨hs0, hs1⟩, hsU⟩, rfl⟩
          refine ⟨hsU, (e s).property, ?_⟩
          rintro (hza | hzb)
          · exact ne_of_gt hs0 (hgi (hza.trans hg0.symm))
          · exact ne_of_lt hs1 (hgi (hzb.trans hg1.symm))
        · rintro ⟨hzU, hzX, hz_ab⟩
          let s : I := e.symm ⟨z, hzX⟩
          have hgs : g s = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzX⟩)
          have hs0 : (0 : I) < s := lt_of_le_of_ne (unitInterval.nonneg s) fun h =>
            hz_ab (Or.inl (hgs.symm.trans (h ▸ hg0)))
          have hs1 : s < 1 := lt_of_le_of_ne (unitInterval.le_one s) fun h =>
            hz_ab (Or.inr (hgs.symm.trans (h ▸ hg1)))
          exact ⟨s, ⟨⟨hs0, hs1⟩, hgs.symm ▸ hzU⟩, hgs⟩
      have hM_fin : M.Finite := hfin_int.preimage hgi.injOn |>.subset fun s hs => by
        rw [mem_preimage, ← hM_image]
        exact ⟨s, hs, rfl⟩
      have h_int_ne : (G.U ∩ (X \ {a, b})).Nonempty :=
        ncard_pos hfin_int |>.mp (by omega)
      have hM_ne : M.Nonempty := by
        obtain ⟨z, hz⟩ := h_int_ne
        rw [← hM_image] at hz
        obtain ⟨s, hs, _⟩ := hz
        exact ⟨s, hs⟩
      let s₁ : I := hM_fin.toFinset.min' (hM_fin.toFinset_nonempty.mpr hM_ne)
      have hs₁_M : s₁ ∈ M := hM_fin.mem_toFinset.mp (Finset.min'_mem _ _)
      have hs₁_min : ∀ s ∈ M, s₁ ≤ s := fun s hs =>
        Finset.min'_le _ _ (hM_fin.mem_toFinset.mpr hs)
      have hs₁_pos : (0 : I) < s₁ := hs₁_M.1.1
      have hs₁_lt1 : s₁ < 1 := hs₁_M.1.2
      have h_disj₁ : ∀ s ∈ Ioo (0 : I) s₁, g s ∉ G.U := by
        intro s ⟨hs0, hss₁⟩ hsU
        have hs_M : s ∈ M := ⟨⟨hs0, hss₁.trans hs₁_lt1⟩, hsU⟩
        exact not_le_of_gt hss₁ (hs₁_min s hs_M)
      let mid₁ : I := ⟨(s₁ : ℝ) / 2, by linarith [s₁.property.1], by linarith [s₁.property.2]⟩
      have hmid₁_mem : mid₁ ∈ Ioo (0 : I) s₁ := by
        have hs₁_r : (0 : ℝ) < (s₁ : ℝ) := hs₁_pos
        exact ⟨by change (0 : ℝ) < (s₁ : ℝ) / 2; linarith,
          by change (s₁ : ℝ) / 2 < (s₁ : ℝ); linarith⟩
      obtain ⟨r₁, hr₁, hmid₁_r₁⟩ := exists_region_of_notMem (h_disj₁ mid₁ hmid₁_mem)
      have hIoo₁_conn : IsPreconnected (g '' Ioo 0 s₁) :=
        (isPreconnected_Ioo (a := (0 : I)) (b := s₁)).image g hgc.continuousOn
      have hIoo₁_disj : Disjoint (g '' Ioo 0 s₁) G.U :=
        disjoint_left.mpr (by rintro _ ⟨s, hs, rfl⟩; exact h_disj₁ s hs)
      have hIoo₁_sub : g '' Ioo 0 s₁ ⊆ r₁ :=
        subset_region hr₁ hIoo₁_conn hIoo₁_disj ⟨mid₁, hmid₁_mem, rfl⟩ hmid₁_r₁
      have ha_cl₁ : a ∈ closure r₁ := by
        have h0 : (0 : I) ∈ closure (Ioo (0 : I) s₁) := by
          rw [closure_Ioo (ne_of_lt hs₁_pos)]
          exact ⟨le_rfl, hs₁_pos.le⟩
        exact closure_mono hIoo₁_sub (image_closure_subset_closure_image hgc ⟨0, h0, hg0⟩)
      have hz₁_cl₁ : g s₁ ∈ closure r₁ := by
        have hs₁_cl : s₁ ∈ closure (Ioo (0 : I) s₁) := by
          rw [closure_Ioo (ne_of_lt hs₁_pos)]
          exact ⟨hs₁_pos.le, le_rfl⟩
        exact closure_mono hIoo₁_sub (image_closure_subset_closure_image hgc ⟨s₁, hs₁_cl, rfl⟩)
      -- Now find s₁' ∈ Ioo s₁ 1 such that g '' Ioc s₁ s₁' ∩ G.U = ∅
      have hex_s₂ : ∃ s₂ : I, s₁ < s₂ ∧ ∀ s ∈ Ioo s₁ s₂, g s ∉ G.U := by
        have hM₂_fin : (M \ {s₁}).Finite := hM_fin.subset sdiff_subset
        rcases (M \ {s₁}).eq_empty_or_nonempty with h_emp | h_ne
        · refine ⟨1, hs₁_lt1, fun s ⟨hss₁, hs1⟩ hsU => ?_⟩
          have hs_M : s ∈ M \ {s₁} := ⟨⟨⟨hs₁_pos.trans hss₁, hs1⟩, hsU⟩, ne_of_gt hss₁⟩
          rw [h_emp] at hs_M
          exact hs_M
        · let s₂ : I := hM₂_fin.toFinset.min' (hM₂_fin.toFinset_nonempty.mpr h_ne)
          have hs₂_mem : s₂ ∈ M \ {s₁} := hM₂_fin.mem_toFinset.mp (Finset.min'_mem _ _)
          have hs₂_min : ∀ s ∈ M \ {s₁}, s₂ ≤ s := fun s hs =>
            Finset.min'_le _ _ (hM₂_fin.mem_toFinset.mpr hs)
          have hs₁_lt_s₂ : s₁ < s₂ :=
            lt_of_le_of_ne (hs₁_min s₂ hs₂_mem.1) (Ne.symm hs₂_mem.2)
          refine ⟨s₂, hs₁_lt_s₂, fun s ⟨hss₁, hss₂⟩ hsU => ?_⟩
          have hs_M₂ : s ∈ M \ {s₁} :=
            ⟨⟨⟨hs₁_pos.trans hss₁, hss₂.trans hs₂_mem.1.1.2⟩, hsU⟩, ne_of_gt hss₁⟩
          exact not_le_of_gt hss₂ (hs₂_min s hs_M₂)
      obtain ⟨s₂, hs₁_lt_s₂, h_disj_s₂⟩ := hex_s₂
      let s₁' : I := ⟨((s₁ : ℝ) + (s₂ : ℝ)) / 2,
        by linarith [s₁.property.1, s₂.property.1], by linarith [s₁.property.2, s₂.property.2]⟩
      have hs₁_r_lt : (s₁ : ℝ) < (s₂ : ℝ) := hs₁_lt_s₂
      have hs₁_lt_s₁' : s₁ < s₁' := by
        change (s₁ : ℝ) < ((s₁ : ℝ) + (s₂ : ℝ)) / 2
        linarith
      have hs₁'_lt_s₂ : s₁' < s₂ := by
        change ((s₁ : ℝ) + (s₂ : ℝ)) / 2 < (s₂ : ℝ)
        linarith
      have hs₁'_lt1 : s₁' < 1 := lt_of_lt_of_le hs₁'_lt_s₂ (unitInterval.le_one s₂)
      have h_disj₂ : ∀ s ∈ Ioc s₁ s₁', g s ∉ G.U := fun s ⟨h1, h2⟩ =>
        h_disj_s₂ s ⟨h1, lt_of_le_of_lt h2 hs₁'_lt_s₂⟩
      have hgs₁'_notU : g s₁' ∉ G.U := h_disj₂ s₁' ⟨hs₁_lt_s₁', le_rfl⟩
      obtain ⟨r₂, hr₂, hgs₁'_r₂⟩ := exists_region_of_notMem hgs₁'_notU
      have hIoc₂_conn : IsPreconnected (g '' Ioc s₁ s₁') :=
        (isPreconnected_Ioc (a := s₁) (b := s₁')).image g hgc.continuousOn
      have hIoc₂_disj : Disjoint (g '' Ioc s₁ s₁') G.U :=
        disjoint_left.mpr (by rintro _ ⟨s, hs, rfl⟩; exact h_disj₂ s hs)
      have hIoc₂_sub : g '' Ioc s₁ s₁' ⊆ r₂ :=
        subset_region hr₂ hIoc₂_conn hIoc₂_disj ⟨s₁', ⟨hs₁_lt_s₁', le_rfl⟩, rfl⟩ hgs₁'_r₂
      have hz₁_cl₂ : g s₁ ∈ closure r₂ := by
        have hs₁_cl : s₁ ∈ closure (Ioc s₁ s₁') := by
          rw [closure_Ioc (ne_of_lt hs₁_lt_s₁')]
          exact ⟨le_rfl, hs₁_lt_s₁'.le⟩
        exact closure_mono hIoc₂_sub (image_closure_subset_closure_image hgc ⟨s₁, hs₁_cl, rfl⟩)
      obtain ⟨v₁, hv₁V, hv₁_cl₁, hv₁_cl₂⟩ :=
        exists_vertex_in_closure_regions hS hG hr₁ hr₂ hs₁_M.2 hz₁_cl₁ hz₁_cl₂
      have hv₁_norm : v₁ ∈ (G.U \ G.V)ᶜ := fun h => h.2 hv₁V
      have hj_av₁ : JoinedIn (r₁ ∪ {a, v₁}) a v₁ :=
        joinedIn_region_union_pair hS hG hr₁ ha_cl₁ ha hv₁_cl₁ hv₁_norm
      have hj_v₁x' : JoinedIn (r₂ ∪ {v₁, g s₁'}) v₁ (g s₁') :=
        joinedIn_region_union_pair hS hG hr₂ hv₁_cl₂ hv₁_norm (subset_closure hgs₁'_r₂)
          (fun h => hgs₁'_notU h.1)
      -- Apply IH to X' = g '' Icc s₁' 1
      let X' : Set S := g '' Icc s₁' 1
      have hX'_line : IsLineWithEnds X' (g s₁') b := hg1 ▸ isLine_piece hgc hgi hs₁'_lt1
      have hX'_sub : X' ⊆ X := by rintro _ ⟨s, _, rfl⟩; exact (e s).property
      have hX'_fin : (G.U ∩ X').Finite := hX_fin.subset (inter_subset_inter_right _ hX'_sub)
      have hX'_int_sub : G.U ∩ (X' \ {g s₁', b}) ⊆ (G.U ∩ (X \ {a, b})) \ {g s₁} := by
        rintro z ⟨hzU, ⟨⟨s, ⟨hss₁', hs1⟩, rfl⟩, hz_end⟩⟩
        have hs_gt : s₁' < s := lt_of_le_of_ne hss₁' fun h => hz_end (Or.inl (congrArg g h.symm))
        have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 fun h => hz_end (Or.inr (h ▸ hg1))
        have hs_gt1 : s₁ < s := hs₁_lt_s₁'.trans hs_gt
        have hs_M : s ∈ M := ⟨⟨hs₁_pos.trans hs_gt1, hs_lt1⟩, hzU⟩
        refine ⟨hM_image ▸ ⟨s, hs_M, rfl⟩, ?_⟩
        intro h_eq
        exact ne_of_gt hs_gt1 (hgi h_eq)
      have hgs₁_mem : g s₁ ∈ G.U ∩ (X \ {a, b}) := hM_image ▸ ⟨s₁, hs₁_M, rfl⟩
      have hX'_card : (G.U ∩ (X' \ {g s₁', b})).ncard ≤ m := by
        calc (G.U ∩ (X' \ {g s₁', b})).ncard
          _ ≤ ((G.U ∩ (X \ {a, b})) \ {g s₁}).ncard :=
            ncard_le_ncard hX'_int_sub (hfin_int.subset sdiff_subset)
          _ = (G.U ∩ (X \ {a, b})).ncard - 1 := ncard_sdiff_singleton_of_mem hgs₁_mem
          _ = m := by omega
      obtain ⟨W', hW'V, hW'fin, hW'card, hj_x'b⟩ :=
        ih (fun h => hgs₁'_notU h.1) hb hX'_line hX'_fin hX'_card
      refine ⟨insert v₁ W', insert_subset hv₁V hW'V, hW'fin.insert v₁, ?_, ?_⟩
      · calc (insert v₁ W').ncard
          _ ≤ W'.ncard + 1 := ncard_insert_le v₁ W'
          _ ≤ m + 1 := Nat.add_le_add_right hW'card 1
      · have hsub₁ : r₁ ∪ {a, v₁} ⊆ G.Uᶜ ∪ insert v₁ W' ∪ {a, b} := by
          rintro z (hzr₁ | (rfl | hzv₁))
          · exact Or.inl (Or.inl (region_subset hr₁ hzr₁))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (mem_singleton_iff.mp hzv₁ ▸ mem_insert v₁ W'))
        have hsub₂ : r₂ ∪ {v₁, g s₁'} ⊆ G.Uᶜ ∪ insert v₁ W' ∪ {a, b} := by
          rintro z (hzr₂ | (rfl | hzx'))
          · exact Or.inl (Or.inl (region_subset hr₂ hzr₂))
          · exact Or.inl (Or.inr (mem_insert z W'))
          · exact Or.inl (Or.inl (mem_singleton_iff.mp hzx' ▸ hgs₁'_notU))
        have hsub₃ : G.Uᶜ ∪ W' ∪ {g s₁', b} ⊆ G.Uᶜ ∪ insert v₁ W' ∪ {a, b} := by
          rintro z ((hzUc | hzW') | (rfl | hzb))
          · exact Or.inl (Or.inl hzUc)
          · exact Or.inl (Or.inr (mem_insert_of_mem v₁ hzW'))
          · exact Or.inl (Or.inl hgs₁'_notU)
          · exact Or.inr (Or.inr (mem_singleton_iff.mp hzb))
        exact ((hj_av₁.mono hsub₁).trans (hj_v₁x'.mono hsub₂)).trans (hj_x'b.mono hsub₃)

/-- For any distinct `a, b ∈ (G.U \ G.V)ᶜ` and any `[0, 1]`-arc `X` with ends `a, b` and
`(G.U ∩ X).Finite`, there is a `G`-normal `[0, 1]`-arc `P` with ends `a, b` such that
`(G.V ∩ P).ncard ≤ (G.U ∩ X).ncard`. -/
theorem exists_normal_arc_of_lineWithEnds (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {a b : S}
    (ha : a ∈ (G.U \ G.V)ᶜ) (hb : b ∈ (G.U \ G.V)ᶜ) {X : Set S}
    (hX : IsLineWithEnds X a b) (hX_fin : (G.U ∩ X).Finite) :
    ∃ P : Set S, IsLineWithEnds P a b ∧ G.IsNormal P ∧ (G.V ∩ P).ncard ≤ (G.U ∩ X).ncard := by
  have : T2Space S := hS.2.1
  obtain ⟨W, hWV, hWfin, hWcard, hj⟩ :=
    exists_joinedIn_normal_of_lineWithEnds hS hG (G.U ∩ (X \ {a, b})).ncard ha hb hX hX_fin le_rfl
  obtain ⟨P, hP_sub, hP_line⟩ :=
    ((joinedIn_iff_eq_or_exists_isLineWithEnds (Z := G.Uᶜ ∪ W ∪ {a, b})
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).mp hj).resolve_left hX.ne'
  have hP_norm : G.IsNormal P := by
    rintro z ⟨hzP, hzU⟩
    rcases hP_sub hzP with (hzUc | hzW) | (rfl | hzb)
    · exact False.elim (hzUc hzU)
    · exact hWV hzW
    · exact by_contra fun hzV => ha ⟨hzU, hzV⟩
    · exact by_contra fun hzV => hb ⟨mem_singleton_iff.mp hzb ▸ hzU, mem_singleton_iff.mp hzb ▸ hzV⟩
  have hVP_sub : G.V ∩ P ⊆ (G.V ∩ (P \ {a, b})) ∪ (G.U ∩ (X ∩ {a, b})) := by
    rintro z ⟨hzV, hzP⟩
    by_cases hz_ab : z ∈ ({a, b} : Set S)
    · refine Or.inr ⟨G.V_subset_U hzV, ?_, hz_ab⟩
      rcases hz_ab with rfl | hzb
      · exact hX.left_mem
      · exact mem_singleton_iff.mp hzb ▸ hX.right_mem
    · exact Or.inl ⟨hzV, hzP, hz_ab⟩
  have hVP_diff_sub : G.V ∩ (P \ {a, b}) ⊆ W := by
    rintro z ⟨hzV, hzP, hz_ab⟩
    rcases hP_sub hzP with (hzUc | hzW) | hz_ab'
    · exact False.elim (hzUc (G.V_subset_U hzV))
    · exact hzW
    · exact False.elim (hz_ab hz_ab')
  have hfin1 : (G.V ∩ (P \ {a, b})).Finite := hWfin.subset hVP_diff_sub
  have hfin2 : (G.U ∩ (X ∩ {a, b})).Finite := hX_fin.subset
      (inter_subset_inter_right _ inter_subset_left)
  have hfin3 : (G.U ∩ (X \ {a, b})).Finite := hX_fin.subset
      (inter_subset_inter_right _ sdiff_subset)
  have hX_split : G.U ∩ X = (G.U ∩ (X \ {a, b})) ∪ (G.U ∩ (X ∩ {a, b})) := by
    ext z
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    by_cases h : z ∈ ({a, b} : Set S) <;> tauto
  have hX_disj : Disjoint (G.U ∩ (X \ {a, b})) (G.U ∩ (X ∩ {a, b})) :=
    disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => h1 h2
  refine ⟨P, hP_line, hP_norm, ?_⟩
  calc (G.V ∩ P).ncard
    _ ≤ ((G.V ∩ (P \ {a, b})) ∪ (G.U ∩ (X ∩ {a, b}))).ncard :=
      ncard_le_ncard hVP_sub (hfin1.union hfin2)
    _ ≤ (G.V ∩ (P \ {a, b})).ncard + (G.U ∩ (X ∩ {a, b})).ncard :=
      ncard_union_le _ _
    _ ≤ W.ncard + (G.U ∩ (X ∩ {a, b})).ncard :=
      Nat.add_le_add_right (ncard_le_ncard hVP_diff_sub hWfin) _
    _ ≤ (G.U ∩ (X \ {a, b})).ncard + (G.U ∩ (X ∩ {a, b})).ncard :=
      Nat.add_le_add_right hWcard _
    _ = (G.U ∩ X).ncard := by
      rw [hX_split, ncard_union_eq hX_disj hfin3 hfin2]

/-- If `C ∈ cuffs S` and `IsPlanar X`, then `IsPlanarInCappedCuff C X`. -/
theorem isPlanarInCappedCuff_of_isPlanar (hS : IsSurface S) {C X : Set S}
    (hC : C ∈ cuffs S) (hX : IsPlanar X) :
    IsPlanarInCappedCuff C X := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  obtain ⟨c₀, hc₀⟩ := isOArc_nonempty (cuff_isOArc hS hC)
  have : Nonempty S := ⟨c₀⟩
  have h_all : ∀ (S' : Type u) [TopologicalSpace S'] (j : S → S') (D : Set S'),
      IsCappedCuff C S' j D → IsPlanar (j '' X) := by
    intro S' _ j D hCap
    have : T2Space S' := hCap.isSurface.2.1
    obtain ⟨Δ, hΔ, hXΔ⟩ := hX
    obtain ⟨d', hd'c, hd'l⟩ := exists_inv_of_compactOn hΔ.isCompact
      hCap.isEmbedding.continuous.continuousOn hCap.isEmbedding.injective.injOn
    exact ⟨j '' Δ, (hΔ.image hCap.isEmbedding.continuous.continuousOn hd'c hd'l).1, image_mono hXΔ⟩
  obtain ⟨S', topS', j, D, hS', hj, hD, hunion, hinter, hbdD⟩ :=
    paste_disc S C hS hC
  have hCap : IsCappedCuff C S' j D := ⟨hC, hS', hj.isEmbedding, hD, hbdD.1, hunion, hinter⟩
  exact ⟨hC, ⟨S', topS', j, D, hCap, h_all S' j D hCap⟩, h_all⟩

/-- If `g : I → S` is continuous, `a < b` in `I`, and `InjOn g (Icc a b)`, then `g '' Icc a b` is a
`[0, 1]`-arc with ends `g a` and `g b`. -/
theorem isLineWithEnds_image_Icc_of_injOn [T2Space S] {g : I → S} (hgc : Continuous g)
    {a b : I} (hab : a < b) (hinj : InjOn g (Icc a b)) :
    IsLineWithEnds (g '' Icc a b) (g a) (g b) := by
  have hab_r : (a : ℝ) < (b : ℝ) := hab
  have hm_mem : ∀ t : I, (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ∈ Icc (a : ℝ) (b : ℝ) := by
    intro t
    exact ⟨by nlinarith [t.property.1, t.property.2, hab_r], by nlinarith [t.property.1,
        t.property.2, hab_r]⟩
  let m : I → I := fun t => ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    a.property.1.trans (hm_mem t).1, (hm_mem t).2.trans b.property.2⟩
  have hm_cont : Continuous m := Continuous.subtype_mk (by fun_prop) _
  have hm_inj : Function.Injective m := by
    intro t₁ t₂ h
    have hr_eq : (1 - (t₁ : ℝ)) * (a : ℝ) + (t₁ : ℝ) * (b : ℝ) =
        (1 - (t₂ : ℝ)) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ) := congrArg Subtype.val h
    exact Subtype.ext (by nlinarith [hab_r, hr_eq])
  have hgm_inj : Function.Injective (g ∘ m) := fun t₁ t₂ h =>
    hm_inj (hinj (hm_mem t₁) (hm_mem t₂) h)
  have hrange : range (g ∘ m) = g '' Icc a b := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨m t, hm_mem t, rfl⟩
    · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
      have hba_pos : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab_r
      have hsa_r : (a : ℝ) ≤ (s : ℝ) := hsa
      have hsb_r : (s : ℝ) ≤ (b : ℝ) := hsb
      let t : I := ⟨((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
        div_nonneg (sub_nonneg.mpr hsa_r) hba_pos.le,
        (div_le_one hba_pos).mpr (sub_le_sub_right hsb_r (a : ℝ))⟩
      refine ⟨t, congrArg g (Subtype.ext ?_)⟩
      change (1 - ((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (a : ℝ) +
        (((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (b : ℝ) = (s : ℝ)
      have hne : (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hba_pos
      calc (1 - ((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (a : ℝ) +
          (((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (b : ℝ)
        _ = (a : ℝ) + (((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) := by ring
        _ = (a : ℝ) + ((s : ℝ) - (a : ℝ)) := by rw [div_mul_cancel₀ _ hne]
        _ = (s : ℝ) := by ring
  have hemb : IsEmbedding (g ∘ m) := ((hgc.comp hm_cont).isClosedEmbedding hgm_inj).isEmbedding
  rw [← hrange]
  refine ⟨hemb.toHomeomorph, ?_, ?_⟩
  · change g (m 0) = g a
    have hm0 : m 0 = a := Subtype.ext (by simp [m])
    rw [hm0]
  · change g (m 1) = g b
    have hm1 : m 1 = b := Subtype.ext (by simp [m])
    rw [hm1]

/-- An embedding `j : S → T` maps components of `X ⊆ S` to components of `j '' X ⊆ T`. -/
theorem image_mem_componentsIn_of_isEmbedding {T : Type*} [TopologicalSpace T]
    {j : S → T} (hj : IsEmbedding j) {X B : Set S} (hB : B ∈ componentsIn X) :
    j '' B ∈ componentsIn (j '' X) := by
  obtain ⟨z, hzX, rfl⟩ := hB
  refine ⟨j z, mem_image_of_mem j hzX, ?_⟩
  apply Subset.antisymm
  · intro y hy
    have hex : ∀ w : connectedComponentIn (j '' X) (j z), ∃ x ∈ X, j x = w.val :=
      fun w => connectedComponentIn_subset (j '' X) (j z) w.property
    choose f hfX hfeq using hex
    have hf_cont : Continuous f := hj.continuous_iff.mpr (by
      have : j ∘ f = Subtype.val := funext hfeq
      rw [this]
      exact continuous_subtypeVal)
    have : PreconnectedSpace (connectedComponentIn (j '' X) (j z)) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have h_range_pre : IsPreconnected (range f) := isPreconnected_range hf_cont
    let w₀ : connectedComponentIn (j '' X) (j z) := ⟨j z,
        mem_connectedComponentIn (mem_image_of_mem j hzX)⟩
    have hfw₀ : f w₀ = z := hj.injective (hfeq w₀)
    have h_sub : range f ⊆ connectedComponentIn X z :=
      h_range_pre.subset_connectedComponentIn ⟨w₀, hfw₀⟩ (by rintro _ ⟨w, rfl⟩; exact hfX w)
    exact ⟨f ⟨y, hy⟩, h_sub ⟨⟨y, hy⟩, rfl⟩, hfeq ⟨y, hy⟩⟩
  · have h_pre : IsPreconnected (j '' connectedComponentIn X z) :=
      isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
    exact h_pre.subset_connectedComponentIn
      (mem_image_of_mem j (mem_connectedComponentIn hzX))
      (image_mono (connectedComponentIn_subset X z))

/-- For any `v ∈ closure (nearSet G t F₀) ∩ (G.U \ G.V)ᶜ` where `F₀` is a `G`-normal `O`-arc, there
is a point `u ∈ F₀` and a `G`-normal `[0, 1]`-arc `P` with ends `v, u` such that
`(G.V ∩ P).ncard ≤ t + 1`. -/
theorem exists_normal_arc_to_F0 (hS : IsSurface S) [ConnectedSpace S]
    {G : Drawing S} (hG : G.IsProper) {F₀ : Set S} (hF₀_oarc : IsOArc F₀)
    (hF₀_norm : G.IsNormal F₀) {t : ℕ} {v : S}
    (hv_cl : v ∈ closure (nearSet G t F₀)) (hv_norm : v ∈ (G.U \ G.V)ᶜ) :
    ∃ (u : S) (P : Set S), u ∈ F₀ ∧ IsLineWithEnds P v u ∧ G.IsNormal P ∧
      (G.V ∩ P).ncard ≤ t + 1 := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := hS.locallyConnected
  rw [closure_nearSet_eq_closure_sUnion_regions hS hG hF₀_norm t] at hv_cl
  let ℛ : Set (Set S) := {r ∈ G.R | r ⊆ nearSet G t F₀}
  have hfinℛ : ℛ.Finite := (finite_regions_of_isProper hS hG).subset (sep_subset _ _)
  have hv_bi : v ∈ ⋃ r ∈ ℛ, closure r := by
    have heq : closure (⋃₀ ℛ) = ⋃ r ∈ ℛ, closure r := by
      rw [sUnion_eq_biUnion, hfinℛ.closure_biUnion]
    rwa [← heq]
  obtain ⟨r, ⟨hr, hr_sub⟩, hvr⟩ := mem_iUnion₂.mp hv_bi
  obtain ⟨x₀, hx₀r⟩ := region_nonempty hr
  obtain ⟨y, hyF₀, hx₀y_le⟩ := hr_sub hx₀r
  have hy_norm : y ∈ (G.U \ G.V)ᶜ := fun ⟨hyU, hyV⟩ => hyV (hF₀_norm ⟨hyF₀, hyU⟩)
  by_cases hvy : v = y
  · subst hvy
    obtain ⟨φ₀⟩ := id hF₀_oarc
    let w₀ : Circle := φ₀.symm ⟨v, hyF₀⟩
    let g₀ : I → S := fun s => (φ₀ (arcParam w₀ s)).val
    have hg₀c : Continuous g₀ :=
      continuous_subtypeVal.comp (φ₀.continuous.comp (arcParam w₀).continuous)
    have hg₀0 : g₀ 0 = v := by
      change (φ₀ (arcParam w₀ 0)).val = v
      rw [arcParam_zero, φ₀.apply_symm_apply]
    have hV_open : IsOpen ((G.V \ {v})ᶜ) := (G.finite_V.subset sdiff_subset).isClosed.isOpen_compl
    have hg₀_mem : g₀ 0 ∈ (G.V \ {v})ᶜ := by rw [hg₀0]; exact fun h => h.2 rfl
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf_pos : (0 : I) < half := by change (0 : ℝ) < 1 / 2; norm_num
    obtain ⟨u₀, hu₀_pos, hu₀_le_half, hu₀_mem⟩ :=
      exists_pos_le hg₀c hV_open hg₀_mem hhalf_pos
    have hu₀_lt1 : u₀ < 1 := by
      change (u₀ : ℝ) < 1
      have : (u₀ : ℝ) ≤ 1 / 2 := hu₀_le_half
      linarith
    let P : Set S := g₀ '' Icc 0 u₀
    have hg₀_inj_Icc : InjOn g₀ (Icc 0 u₀) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hφ_eq : φ₀ (arcParam w₀ s₁) = φ₀ (arcParam w₀ s₂) := Subtype.ext heq
      rcases arcParam_eq_iff w₀ (φ₀.injective hφ_eq) with h | ⟨_, h1⟩ | ⟨h1, _⟩
      · exact h
      · exact False.elim (ne_of_lt (lt_of_le_of_lt hs₂.2 hu₀_lt1) h1)
      · exact False.elim (ne_of_lt (lt_of_le_of_lt hs₁.2 hu₀_lt1) h1)
    have hP_line : IsLineWithEnds P v (g₀ u₀) := by
      have hm_le : ∀ s : I, (s : ℝ) * (u₀ : ℝ) ≤ (u₀ : ℝ) := fun s =>
        mul_le_of_le_one_left u₀.property.1 s.property.2
      let m : I → I := fun s => ⟨(s : ℝ) * (u₀ : ℝ), mul_nonneg s.property.1 u₀.property.1,
        (hm_le s).trans u₀.property.2⟩
      have hm_cont : Continuous m := Continuous.subtype_mk (by fun_prop) _
      have hm_inj : Function.Injective m := by
        intro s₁ s₂ h
        have hr_eq : (s₁ : ℝ) * (u₀ : ℝ) = (s₂ : ℝ) * (u₀ : ℝ) := congrArg Subtype.val h
        have hu₀_r : (0 : ℝ) < (u₀ : ℝ) := hu₀_pos
        exact Subtype.ext (mul_right_cancel₀ (ne_of_gt hu₀_r) hr_eq)
      have hgm_inj : Function.Injective (g₀ ∘ m) := fun s₁ s₂ h =>
        hm_inj (hg₀_inj_Icc ⟨(m s₁).property.1, hm_le s₁⟩ ⟨(m s₂).property.1, hm_le s₂⟩ h)
      have hrange : range (g₀ ∘ m) = P := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨m s, ⟨(m s).property.1, hm_le s⟩, rfl⟩
        · rintro ⟨s, ⟨hs0, hsu₀⟩, rfl⟩
          have hu₀_r : (0 : ℝ) < (u₀ : ℝ) := hu₀_pos
          let t : I := ⟨(s : ℝ) / (u₀ : ℝ), div_nonneg hs0 hu₀_r.le, (div_le_one hu₀_r).mpr hsu₀⟩
          refine ⟨t, congrArg g₀ (Subtype.ext ?_)⟩
          change ((s : ℝ) / (u₀ : ℝ)) * (u₀ : ℝ) = (s : ℝ)
          exact div_mul_cancel₀ (s : ℝ) (ne_of_gt hu₀_r)
      have hemb : IsEmbedding (g₀ ∘ m) := ((hg₀c.comp hm_cont).isClosedEmbedding
          hgm_inj).isEmbedding
      rw [← hrange]
      refine ⟨hemb.toHomeomorph, ?_, ?_⟩
      · change g₀ (m 0) = v
        have hm0 : m 0 = 0 := Subtype.ext (by simp [m])
        rw [hm0, hg₀0]
      · change g₀ (m 1) = g₀ u₀
        have hm1 : m 1 = u₀ := Subtype.ext (by simp [m])
        rw [hm1]
    have hP_sub : P ⊆ F₀ := by rintro _ ⟨s, _, rfl⟩; exact (φ₀ (arcParam w₀ s)).property
    have hVP_sub : G.V ∩ P ⊆ {v} := by
      rintro z ⟨hzV, s, ⟨_, hsu₀⟩, rfl⟩
      by_contra hzv
      exact hu₀_mem s hsu₀ ⟨hzV, hzv⟩
    refine ⟨g₀ u₀, P, (φ₀ (arcParam w₀ u₀)).property, hP_line,
      fun z ⟨hzP, hzU⟩ => hF₀_norm ⟨hP_sub hzP, hzU⟩, ?_⟩
    calc (G.V ∩ P).ncard
      _ ≤ ({v} : Set S).ncard := ncard_le_ncard hVP_sub (finite_singleton v)
      _ = 1 := ncard_singleton v
      _ ≤ t + 1 := Nat.le_add_left 1 t
  · have hdist_vy : distPoint G v y ≤ t + 1 := by
      by_cases hx₀v : x₀ = v
      · subst hx₀v
        exact hx₀y_le.trans (Nat.le_succ t)
      · have hj_vx₀ := joinedIn_region_union_pair hS hG hr hvr hv_norm (subset_closure hx₀r)
          (fun h => region_subset hr hx₀r h.1)
        by_cases hx₀y : x₀ = y
        · subst hx₀y
          obtain ⟨L, hL_sub, hL_line⟩ :=
            ((joinedIn_iff_eq_or_exists_isLineWithEnds (Z := r ∪ {v, x₀})
              (Or.inr (Or.inl rfl)) (Or.inl hx₀r)).mp hj_vx₀).resolve_left hvy
          have hUL_sub : G.U ∩ L ⊆ {v} := by
            rintro z ⟨hzU, hzL⟩
            rcases hL_sub hzL with hzr | (rfl | hzx₀)
            · exact False.elim (region_subset hr hzr hzU)
            · rfl
            · exact False.elim (region_subset hr (mem_singleton_iff.mp hzx₀ ▸ hx₀r) hzU)
          have hUL_fin : (G.U ∩ L).Finite := (finite_singleton v).subset hUL_sub
          calc distPoint G v x₀
            _ ≤ (G.U ∩ L).ncard := distPoint_le_of_lineWithEnds hL_line hUL_fin
            _ ≤ ({v} : Set S).ncard := ncard_le_ncard hUL_sub (finite_singleton v)
            _ = 1 := ncard_singleton v
            _ ≤ t + 1 := Nat.le_add_left 1 t
        · obtain ⟨X, hX_line, hX_fin, hX_card⟩ := distPoint_exists_arc hS hG hx₀y
          have hj_X : JoinedIn X x₀ y :=
            (joinedIn_iff_eq_or_exists_isLineWithEnds (Z := X) hX_line.left_mem
                hX_line.right_mem).mpr
              (Or.inr ⟨X, Subset.rfl, hX_line⟩)
          have hj_vy : JoinedIn ((r ∪ {v, x₀}) ∪ X) v y :=
            (hj_vx₀.mono subset_union_left).trans (hj_X.mono subset_union_right)
          obtain ⟨X', hX'_sub, hX'_line⟩ :=
            ((joinedIn_iff_eq_or_exists_isLineWithEnds (Z := (r ∪ {v, x₀}) ∪ X)
              (Or.inl (Or.inr (Or.inl rfl))) (Or.inr hX_line.right_mem)).mp hj_vy).resolve_left hvy
          have hUX'_sub : G.U ∩ X' ⊆ insert v (G.U ∩ X) := by
            rintro z ⟨hzU, hzX'⟩
            rcases hX'_sub hzX' with (hzr | (rfl | hzx₀)) | hzX
            · exact False.elim (region_subset hr hzr hzU)
            · exact mem_insert z (G.U ∩ X)
            · exact False.elim (region_subset hr (mem_singleton_iff.mp hzx₀ ▸ hx₀r) hzU)
            · exact mem_insert_of_mem v ⟨hzU, hzX⟩
          have hUX'_fin : (G.U ∩ X').Finite := (hX_fin.insert v).subset hUX'_sub
          calc distPoint G v y
            _ ≤ (G.U ∩ X').ncard := distPoint_le_of_lineWithEnds hX'_line hUX'_fin
            _ ≤ (insert v (G.U ∩ X)).ncard := ncard_le_ncard hUX'_sub (hX_fin.insert v)
            _ ≤ (G.U ∩ X).ncard + 1 := ncard_insert_le v (G.U ∩ X)
            _ = distPoint G x₀ y + 1 := by rw [hX_card]
            _ ≤ t + 1 := Nat.add_le_add_right hx₀y_le 1
    obtain ⟨X, hX_line, hX_fin, hX_card⟩ := distPoint_exists_arc hS hG hvy
    obtain ⟨P, hP_line, hP_norm, hP_card⟩ :=
      exists_normal_arc_of_lineWithEnds hS hG hv_norm hy_norm hX_line hX_fin
    exact ⟨y, P, hyF₀, hP_line, hP_norm, hP_card.trans (hX_card ▸ hdist_vy)⟩

/-- Given an `O`-arc `F₀`, distinct points `x, y ∈ F₀`, and a finite set `V : Set S`, there is a
component `B ∈ componentsIn (F₀ \ {x, y})` such that `B ⊆ F₀`, `2 * (V ∩ B).ncard ≤ (V ∩ F₀).ncard`,
and `IsLineWithEnds (B ∪ {x, y}) x y`. -/
theorem exists_short_component_oArc_diff_pair [T2Space S] {F₀ V : Set S} (hF₀ : IsOArc F₀)
    (hV : V.Finite) {x y : S} (hx : x ∈ F₀) (hy : y ∈ F₀) (hxy : x ≠ y) :
    ∃ B ∈ componentsIn (F₀ \ {x, y}), B ⊆ F₀ ∧ 2 * (V ∩ B).ncard ≤ (V ∩ F₀).ncard ∧
      IsLineWithEnds (B ∪ {x, y}) x y := by
  obtain ⟨φ⟩ := id hF₀
  let a : Circle := φ.symm ⟨x, hx⟩
  let b : Circle := φ.symm ⟨y, hy⟩
  have hab : a ≠ b := by
    intro h
    have h' : (⟨x, hx⟩ : F₀) = ⟨y, hy⟩ := by simpa [a, b] using congrArg φ h
    exact hxy (congrArg Subtype.val h')
  let ι : Circle → S := fun w => (φ w).val
  have hι : Continuous ι := continuous_subtypeVal.comp φ.continuous
  have hιinj : Injective ι := fun u w h => φ.injective (Subtype.ext h)
  have hιa : ι a = x := by simp [ι, a]
  have hιb : ι b = y := by simp [ι, b]
  have h_arc_props : ∀ c d : Circle, c ≠ d → (c = a ∧ d = b ∨ c = b ∧ d = a) →
      ι '' circleOpenArc c d ∈ componentsIn (F₀ \ {x, y}) ∧
      ι '' circleOpenArc c d ⊆ F₀ ∧
      IsLineWithEnds (ι '' circleOpenArc c d ∪ {x, y}) x y := by
    intro c d hcd hor
    have hsub_diff : ι '' circleOpenArc c d ⊆ F₀ \ {x, y} := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(φ w).property, ?_⟩
      have h₁ : w ∈ ({a, b}ᶜ : Set Circle) := by
        rw [compl_pair_eq_union_circleOpenArc hab]
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hw
        · exact Or.inr hw
      rintro (h | h)
      · exact h₁ (Or.inl (hιinj (h.trans hιa.symm)))
      · exact h₁ (Or.inr (mem_singleton_iff.mpr (hιinj ((mem_singleton_iff.mp h).trans hιb.symm))))
    have hsub_rev : ι '' circleOpenArc d c ⊆ F₀ \ {x, y} := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(φ w).property, ?_⟩
      have h₁ : w ∈ ({a, b}ᶜ : Set Circle) := by
        rw [compl_pair_eq_union_circleOpenArc hab]
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr hw
        · exact Or.inl hw
      rintro (h | h)
      · exact h₁ (Or.inl (hιinj (h.trans hιa.symm)))
      · exact h₁ (Or.inr (mem_singleton_iff.mpr (hιinj ((mem_singleton_iff.mp h).trans hιb.symm))))
    let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hm_ioo : m ∈ Ioo (0 : I) 1 :=
      ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩
    let w₀ : Circle := Circle.path c d m
    have hw₀ : w₀ ∈ circleOpenArc c d := ⟨m, hm_ioo, rfl⟩
    have hconn : IsPreconnected (ι '' circleOpenArc c d) :=
      (isPathConnected_circleOpenArc c d).isConnected.isPreconnected.image _ hι.continuousOn
    have h_sub_cc : ι '' circleOpenArc c d ⊆ connectedComponentIn (F₀ \ {x, y}) (ι w₀) :=
      hconn.subset_connectedComponentIn ⟨w₀, hw₀, rfl⟩ hsub_diff
    have h_cc_sub : connectedComponentIn (F₀ \ {x, y}) (ι w₀) ⊆ ι '' circleOpenArc c d := by
      intro z hz
      have hz_diff : z ∈ F₀ \ {x, y} := connectedComponentIn_subset _ _ hz
      let K₁ : Set S := range (ι ∘ Circle.path c d)
      let K₂ : Set S := range (ι ∘ Circle.path d c)
      have hK₁_closed : IsClosed K₁ := (isCompact_range (hι.comp
          (Circle.path c d).continuous)).isClosed
      have hK₂_closed : IsClosed K₂ := (isCompact_range (hι.comp
          (Circle.path d c).continuous)).isClosed
      have h_disj_cd : Disjoint (circleOpenArc c d) (circleOpenArc d c) :=
        disjoint_circleOpenArc hcd
      have h_open_in_K₂c : ι '' circleOpenArc c d ⊆ K₂ᶜ := by
        rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
        have hwt : Circle.path d c t = w := hιinj ht
        rw [← compl_range_circlePath hcd.symm] at hw
        exact hw ⟨t, hwt⟩
      have h_rev_in_K₁c : ι '' circleOpenArc d c ⊆ K₁ᶜ := by
        rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
        have hwt : Circle.path c d t = w := hιinj ht
        rw [← compl_range_circlePath hcd] at hw
        exact hw ⟨t, hwt⟩
      have h_diff_union : F₀ \ {x, y} = (ι '' circleOpenArc c d) ∪ (ι '' circleOpenArc d c) := by
        ext p
        constructor
        · rintro ⟨hpF₀, hp_xy⟩
          let w : Circle := φ.symm ⟨p, hpF₀⟩
          have hιw : ι w = p := by simp [ι, w]
          have hw_ab : w ∈ ({a, b}ᶜ : Set Circle) := by
            rintro (h | h)
            · exact hp_xy (Or.inl (by rw [← hιw, h, hιa]))
            · exact hp_xy (Or.inr (mem_singleton_iff.mpr
                  (by rw [← hιw, mem_singleton_iff.mp h, hιb])))
          rw [compl_pair_eq_union_circleOpenArc hab] at hw_ab
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hw_ab with h | h
            · exact Or.inl ⟨w, h, hιw⟩
            · exact Or.inr ⟨w, h, hιw⟩
          · rcases hw_ab with h | h
            · exact Or.inr ⟨w, h, hιw⟩
            · exact Or.inl ⟨w, h, hιw⟩
        · rintro (h | h)
          · exact hsub_diff h
          · exact hsub_rev h
      by_contra hz_not
      have hz_rev : z ∈ ι '' circleOpenArc d c :=
        (h_diff_union ▸ hz_diff).resolve_left hz_not
      have hcov : connectedComponentIn (F₀ \ {x, y}) (ι w₀) ⊆ K₂ᶜ ∪ K₁ᶜ := fun p hp => by
        rcases h_diff_union ▸ connectedComponentIn_subset _ _ hp with h | h
        · exact Or.inl (h_open_in_K₂c h)
        · exact Or.inr (h_rev_in_K₁c h)
      obtain ⟨q, hq_cc, hqK₂, hqK₁⟩ :=
        isPreconnected_connectedComponentIn K₂ᶜ K₁ᶜ hK₂_closed.isOpen_compl hK₁_closed.isOpen_compl
          hcov ⟨ι w₀, mem_connectedComponentIn (hsub_diff ⟨w₀, hw₀, rfl⟩),
              h_open_in_K₂c ⟨w₀, hw₀, rfl⟩⟩
          ⟨z, hz, h_rev_in_K₁c hz_rev⟩
      rcases h_diff_union ▸ connectedComponentIn_subset _ _ hq_cc
          with ⟨w, ⟨t, _, rfl⟩, rfl⟩ | ⟨w, ⟨t, _, rfl⟩, rfl⟩
      · exact hqK₁ ⟨t, rfl⟩
      · exact hqK₂ ⟨t, rfl⟩
    have h_eq_cc : ι '' circleOpenArc c d = connectedComponentIn (F₀ \ {x, y}) (ι w₀) :=
      Subset.antisymm h_sub_cc h_cc_sub
    have h_mem_comp : ι '' circleOpenArc c d ∈ componentsIn (F₀ \ {x, y}) :=
      ⟨ι w₀, hsub_diff ⟨w₀, hw₀, rfl⟩, h_eq_cc.symm⟩
    have h_line_cd : IsLineWithEnds (ι '' circleOpenArc c d ∪ {ι c, ι d}) (ι c) (ι d) := by
      have heq_range : ι '' circleOpenArc c d ∪ {ι c, ι d} = range (ι ∘ Circle.path c d) := by
        ext p
        constructor
        · rintro (⟨w, ⟨t, ht, rfl⟩, rfl⟩ | (rfl | hp))
          · exact ⟨t, rfl⟩
          · exact ⟨0, by simp⟩
          · rw [mem_singleton_iff.mp hp]
            exact ⟨1, by simp⟩
        · rintro ⟨t, rfl⟩
          by_cases ht0 : t = 0
          · subst ht0; exact Or.inr (Or.inl (by simp))
          · by_cases ht1 : t = 1
            · subst ht1; exact Or.inr (Or.inr (by simp))
            · exact Or.inl ⟨Circle.path c d t, ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ht0,
                unitInterval.lt_one_iff_ne_one.mpr ht1⟩, rfl⟩, rfl⟩
      rw [heq_range]
      have h_inj : Function.Injective (ι ∘ Circle.path c d) :=
        hιinj.comp (Circle.path_injective_of_ne hcd)
      have hemb : IsEmbedding (ι ∘ Circle.path c d) :=
        ((hι.comp (Circle.path c d).continuous).isClosedEmbedding h_inj).isEmbedding
      exact ⟨hemb.toHomeomorph, by simp, by simp⟩
    refine ⟨h_mem_comp, hsub_diff.trans sdiff_subset, ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [hιa, hιb] at h_line_cd
    · rw [hιa, hιb, pair_comm y x] at h_line_cd
      exact h_line_cd.symm
  have h₁ := h_arc_props a b hab (Or.inl ⟨rfl, rfl⟩)
  have h₂ := h_arc_props b a hab.symm (Or.inr ⟨rfl, rfl⟩)
  let B₁ := ι '' circleOpenArc a b
  let B₂ := ι '' circleOpenArc b a
  have h_disj : Disjoint (V ∩ B₁) (V ∩ B₂) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨_, w₁, hw₁, rfl⟩ ⟨_, w₂, hw₂, h_eq⟩
    obtain rfl : w₁ = w₂ := hιinj h_eq.symm
    exact disjoint_left.mp (disjoint_circleOpenArc hab) hw₁ hw₂
  have h_sub_F₀ : (V ∩ B₁) ∪ (V ∩ B₂) ⊆ V ∩ F₀ :=
    union_subset (inter_subset_inter_right V h₁.2.1) (inter_subset_inter_right V h₂.2.1)
  have h_sum : (V ∩ B₁).ncard + (V ∩ B₂).ncard ≤ (V ∩ F₀).ncard := by
    rw [← ncard_union_eq h_disj (hV.inter_of_left B₁) (hV.inter_of_left B₂)]
    exact ncard_le_ncard h_sub_F₀ (hV.inter_of_left F₀)
  rcases le_or_gt (2 * (V ∩ B₁).ncard) (V ∩ F₀).ncard with hle | hgt
  · exact ⟨B₁, h₁.1, h₁.2.1, hle, h₁.2.2⟩
  · exact ⟨B₂, h₂.1, h₂.2.1, by omega, h₂.2.2⟩

/-- Every `O`-arc is connected (`IsConnected`). -/
theorem isConnected_of_isOArc {F : Set S} (hF : IsOArc F) : IsConnected F := by
  obtain ⟨φ⟩ := id hF
  have hrange : F = range (fun w : Circle => (φ w).val) := by
    ext x
    exact ⟨fun hx => ⟨φ.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨w, rfl⟩; exact (φ w).property⟩
  rw [hrange]
  exact isConnected_range (continuous_subtypeVal.comp φ.continuous)

/-- Every `O`-arc in a surface `S` is solid (`IsSolid`). -/
theorem isSolid_of_isOArc (hS : IsSurface S) {F : Set S} (hF : IsOArc F) : IsSolid F := by
  have : T2Space S := hS.2.1
  obtain ⟨φ⟩ := id hF
  let g : I → S := fun s => (φ (arcParam 1 s)).val
  have hgc : Continuous g :=
    continuous_subtypeVal.comp (φ.continuous.comp (arcParam 1).continuous)
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0h : (0 : I) < h := Subtype.mk_lt_mk.mpr (by norm_num)
  have hh1 : h < (1 : I) := Subtype.mk_lt_mk.mpr (by norm_num)
  have hinj1 : InjOn g (Icc 0 h) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hφ_eq : φ (arcParam 1 s₁) = φ (arcParam 1 s₂) := Subtype.ext heq
    rcases arcParam_eq_iff 1 (φ.injective hφ_eq) with h_eq | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact h_eq
    · exact False.elim (ne_of_lt (lt_of_le_of_lt hs₂.2 hh1) h1)
    · exact False.elim (ne_of_lt (lt_of_le_of_lt hs₁.2 hh1) h1)
  have hinj2 : InjOn g (Icc h 1) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hφ_eq : φ (arcParam 1 s₁) = φ (arcParam 1 s₂) := Subtype.ext heq
    rcases arcParam_eq_iff 1 (φ.injective hφ_eq) with h_eq | ⟨h0, _⟩ | ⟨_, h0⟩
    · exact h_eq
    · exact False.elim (ne_of_gt (lt_of_lt_of_le h0h hs₁.1) h0)
    · exact False.elim (ne_of_gt (lt_of_lt_of_le h0h hs₂.1) h0)
  have hL1 : IsLineWithEnds (g '' Icc 0 h) (g 0) (g h) :=
    isLineWithEnds_image_Icc_of_injOn hgc h0h hinj1
  have hL2 : IsLineWithEnds (g '' Icc h 1) (g h) (g 1) :=
    isLineWithEnds_image_Icc_of_injOn hgc hh1 hinj2
  have hF_eq : F = g '' Icc 0 h ∪ g '' Icc h 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨τ, hτ⟩ := arcParam_surjective 1 (φ.symm ⟨z, hz⟩)
      have hz_eq : g τ = z := by simp [g, hτ]
      rcases le_total τ h with hle | hge
      · exact Or.inl ⟨τ, ⟨unitInterval.nonneg τ, hle⟩, hz_eq⟩
      · exact Or.inr ⟨τ, ⟨hge, unitInterval.le_one τ⟩, hz_eq⟩
    · rintro (⟨τ, _, rfl⟩ | ⟨τ, _, rfl⟩) <;> exact (φ (arcParam 1 τ)).property
  rw [hF_eq]
  exact theorem_11_6_proof hS (isSolid_of_isLineWithEnds hS hL1) (isSolid_of_isLineWithEnds hS hL2)

/-- Every `[0, 1]`-arc is connected (`IsConnected`). -/
theorem isConnected_of_isLineWithEnds {L : Set S} {a b : S} (hL : IsLineWithEnds L a b) :
    IsConnected L := by
  obtain ⟨e, -, -⟩ := id hL
  have hrange : L = range (fun t : I => (e t).val) := by
    ext x
    exact ⟨fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨t, rfl⟩; exact (e t).property⟩
  rw [hrange]
  exact isConnected_range (continuous_subtypeVal.comp e.continuous)

theorem left_mem_of_isLineWithEnds {L : Set S} {a b : S} (hL : IsLineWithEnds L a b) : a ∈ L := by
  obtain ⟨e, he0, -⟩ := id hL
  exact he0 ▸ (e 0).property

theorem right_mem_of_isLineWithEnds {L : Set S} {a b : S} (hL : IsLineWithEnds L a b) : b ∈ L := by
  obtain ⟨e, -, he1⟩ := id hL
  exact he1 ▸ (e 1).property

/-- Pushforward of `IsLineWithEnds` along an embedding `j : S → T`. -/
theorem image_of_isLineWithEnds {T : Type*} [TopologicalSpace T]
    {j : S → T} (hj : IsEmbedding j) {L : Set S} {a b : S} (hL : IsLineWithEnds L a b) :
    IsLineWithEnds (j '' L) (j a) (j b) := by
  obtain ⟨e, he0, he1⟩ := id hL
  let f : I → T := fun t => j (e t).val
  have hrange : range f = j '' L := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(e t).val, (e t).property, rfl⟩
    · rintro ⟨x, hxL, rfl⟩
      exact ⟨e.symm ⟨x, hxL⟩, by simp [f]⟩
  have hemb : IsEmbedding f := hj.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  rw [← hrange]
  exact ⟨hemb.toHomeomorph, congrArg j he0, congrArg j he1⟩

omit [TopologicalSpace S] in
/-- Given a finite subset `V ⊆ S` and a parameterization `g : I → S` injective on `Ico 0 1`,
there is a strictly increasing partition `0 = s 0 < s 1 < ... < s r = 1` of `[0, 1]` such that
`g '' Ioo (s i) (s (i + 1))` is disjoint from `V` for all `i < r`. -/
theorem exists_partition_of_oArc {V : Set S} (hV : V.Finite) {g : I → S}
    (hg_inj_Ico : InjOn g (Ico 0 1)) :
    ∃ (r : ℕ) (_ : 0 < r) (s : ℕ → I),
      s 0 = 0 ∧ s r = 1 ∧ (∀ i < r, s i < s (i + 1)) ∧
      (∀ i < r, ∀ τ ∈ Ioo (s i) (s (i + 1)), g τ ∉ V) := by
  classical
  let S_V : Set I := (g ⁻¹' V ∩ Ico 0 1) ∪ {0, 1}
  have hSV_fin : S_V.Finite :=
    ((hV.subset (by rintro _ ⟨s, ⟨hsV, _⟩, rfl⟩; exact hsV)).of_finite_image
      (hg_inj_Ico.mono inter_subset_right)).union ((finite_singleton (1 : I)).insert 0)
  let L : Finset I := hSV_fin.toFinset
  have h0_L : (0 : I) ∈ L := hSV_fin.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  have h1_L : (1 : I) ∈ L := hSV_fin.mem_toFinset.mpr (Or.inr (Or.inr rfl))
  have hL_card2 : 2 ≤ L.card := by
    have hsub : ({0, 1} : Finset I) ⊆ L := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0_L
      · exact (Finset.mem_singleton.mp hx1) ▸ h1_L
    have hpair : ({0, 1} : Finset I).card = 2 := Finset.card_pair zero_ne_one
    exact hpair ▸ Finset.card_le_card hsub
  let r : ℕ := L.card - 1
  have hr : 0 < r := by omega
  have hL_card : L.card = r + 1 := by omega
  let emb : Fin (r + 1) ↪o I := L.orderEmbOfFin hL_card
  have hemb0 : emb ⟨0, Nat.succ_pos r⟩ = 0 := by
    have h0_mem : (0 : I) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact h0_L
    obtain ⟨k, hk⟩ := h0_mem
    have hle : emb ⟨0, Nat.succ_pos r⟩ ≤ 0 := hk ▸ emb.monotone (Fin.zero_le k)
    exact le_antisymm hle (Subtype.mk_le_mk.mpr (unitInterval.nonneg _))
  have hembr : emb ⟨r, Nat.lt_succ_self r⟩ = 1 := by
    have h1_mem : (1 : I) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact h1_L
    obtain ⟨k, hk⟩ := h1_mem
    have hge : (1 : I) ≤ emb ⟨r, Nat.lt_succ_self r⟩ := hk ▸ emb.monotone (Fin.le_last k)
    exact le_antisymm (Subtype.mk_le_mk.mpr (unitInterval.le_one _)) hge
  let s : ℕ → I := fun i => if hi : i ≤ r then emb ⟨i, Nat.lt_succ_of_le hi⟩ else 1
  refine ⟨r, hr, s, by simp only [s, Nat.zero_le, ↓reduceDIte]; exact hemb0,
      by simp [s, hembr], ?_, ?_⟩
  · intro i hi
    have hi1 : i + 1 ≤ r := hi
    have hi0 : i ≤ r := Nat.le_of_succ_le hi1
    simp only [s, hi0, hi1, ↓reduceDIte]
    exact emb.strictMono (Nat.lt_succ_self i)
  · intro i hi τ ⟨hτ1, hτ2⟩ hτV
    have hi1 : i + 1 ≤ r := hi
    have hi0 : i ≤ r := Nat.le_of_succ_le hi1
    have hs0_le : (0 : I) ≤ s i := Subtype.mk_le_mk.mpr (unitInterval.nonneg _)
    have hsr_le : s (i + 1) ≤ 1 := Subtype.mk_le_mk.mpr (unitInterval.le_one _)
    have hτ_Ico : τ ∈ Ico (0 : I) 1 := ⟨hs0_le.trans hτ1.le, lt_of_lt_of_le hτ2 hsr_le⟩
    have hτ_L : τ ∈ L := hSV_fin.mem_toFinset.mpr (Or.inl ⟨hτV, hτ_Ico⟩)
    have hτ_range : τ ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, hk⟩ := hτ_range
    simp only [s, hi0, hi1, ↓reduceDIte, ← hk] at hτ1 hτ2
    have hk1 : i < k.val := emb.strictMono.lt_iff_lt.mp hτ1
    have hk2 : k.val < i + 1 := emb.strictMono.lt_iff_lt.mp hτ2
    omega

end PaperLib.GraphMinor.GM07
end
