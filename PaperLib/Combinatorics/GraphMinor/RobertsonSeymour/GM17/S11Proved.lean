/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11ProvedPart3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S7Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bProved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S10Proved
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S10
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CellPartitionMain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.IndentMain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ThreeNodeReplace

/-!
Part 4 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11Proved`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11ProvedPart3`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph
universe u v

/-- **Graph Minors XVII, (11.6)** (page 194):
"$|V(A \cap B) - S| \le |\tilde{c}_0|$, and if equality holds then*
$$|V(A \cap B) \cap S| = |V(\alpha(c_0) \cap \alpha(-c_0)) \cap S|.$$" -/
theorem theorem_11_6_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C)
    {A B : Hypergraph α β} (hAB : (A, B) ∈ 𝒯)
    (hc₀A : π.cellGraph c₀ ≤ A)
    (hle : separationOrder A B ≤ ((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀).ncard) :
    ((A ∩ B).vertexSet \ sys.S).ncard ≤ (tilde c₀).ncard ∧
      (((A ∩ B).vertexSet \ sys.S).ncard = (tilde c₀).ncard →
        ((A ∩ B).vertexSet ∩ sys.S).ncard =
          (((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀) ∩ sys.S).ncard) := by
  classical
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  have hsep : G.IsSeparation A B := h𝒯.isSeparation hAB
  set X := (A ∩ B).vertexSet
  set Y := (π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀
  have hX_fin : X.Finite := (A ∩ B).vertexSet_finite
  have hY_fin : Y.Finite := (π.cellGraph c₀).vertexSet_finite.subset inter_subset_left
  have hX_split : (X ∩ sys.S).ncard + (X \ sys.S).ncard = X.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard X sys.S hX_fin
  have hY_split : (Y ∩ sys.S).ncard + (Y \ sys.S).ncard = Y.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard Y sys.S hY_fin
  have hγ_card : (π.gammaImage (tilde c₀)).ncard = (tilde c₀).ncard := by
    have hsub_dom : tilde c₀ ⊆ π.domγ := hdom ▸ π.Γ.tilde_subset_N hc₀
    have himg : π.gammaImage (tilde c₀) = π.nodeVertex '' tilde c₀ := by
      ext v
      simp only [Portrayal.gammaImage, mem_image]
      exact ⟨fun ⟨n, ⟨hnt, _⟩, hEq⟩ => ⟨n, hnt, hEq⟩,
        fun ⟨n, hnt, hEq⟩ => ⟨n, ⟨hnt, hsub_dom hnt⟩, hEq⟩⟩
    rw [himg, (π.nodeVertex_injOn.mono hsub_dom).ncard_image]
  have hY_diff_card : (Y \ sys.S).ncard = (tilde c₀).ncard := by
    by_cases hbd : (c₀ ∩ bd π.S).Nonempty
    · rcases hbd with ⟨x₀, hxc₀, hxbd⟩
      let Θ := connectedComponentIn (bd π.S) x₀
      have hΘ : Θ ∈ cuffs π.S := ⟨x₀, hxbd, rfl⟩
      have hc₀Θ : (c₀ ∩ Θ).Nonempty := ⟨x₀, hxc₀, mem_connectedComponentIn hxbd⟩
      have hc₀_range : c₀ ∈ Set.range (sys.E Θ hΘ).cell := by
        rw [(sys.E Θ hΘ).range_cell]; exact ⟨hc₀, hc₀Θ⟩
      rcases hc₀_range with ⟨i₀, hi₀_eq⟩
      have hbd_props := sys.border_cell_properties h𝒯 π htrue hred hwarp hθ hΘ i₀
      have hdiff_eq : Y \ sys.S = π.gammaImage (tilde c₀) := by
        dsimp only [Y]
        rw [← hi₀_eq]
        exact hbd_props.2.2.1
      rw [hdiff_eq, hγ_card]
    · have hint_props := sys.internal_cell_properties h𝒯 π htrue hred hwarp hθ hc₀ hbd
      have hdiff_eq : Y \ sys.S = π.gammaImage (tilde c₀) := by
        dsimp only [Y]
        rw [(hint_props.2.mono_left inter_subset_left).sdiff_eq_left, hint_props.1]
      rw [hdiff_eq, hγ_card]
  have hinter_le : (Y ∩ sys.S).ncard ≤ (X ∩ sys.S).ncard := by
    by_cases hbd : (c₀ ∩ bd π.S).Nonempty
    · rcases hbd with ⟨x₀, hxc₀, hxbd⟩
      let Θ := connectedComponentIn (bd π.S) x₀
      have hΘ : Θ ∈ cuffs π.S := ⟨x₀, hxbd, rfl⟩
      have hc₀Θ : (c₀ ∩ Θ).Nonempty := ⟨x₀, hxc₀, mem_connectedComponentIn hxbd⟩
      have hc₀_range : c₀ ∈ Set.range (sys.E Θ hΘ).cell := by
        rw [(sys.E Θ hΘ).range_cell]; exact ⟨hc₀, hc₀Θ⟩
      rcases hc₀_range with ⟨i₀, hi₀_eq⟩
      have hk_pos : 0 < (π.Γ.N ∩ Θ).ncard := by have := (sys.E Θ hΘ).two_le; omega
      let n₁ := (sys.E Θ hΘ).node i₀
      let n₂ := (sys.E Θ hΘ).node (cyclicSucc hk_pos i₀)
      have hbd_props := sys.border_cell_properties h𝒯 π htrue hred hwarp hθ hΘ i₀
      obtain ⟨hcard, hbs₁_sub, _⟩ :=
        sys.borderSet_subset_cellSet h𝒯 π htrue hred hwarp hθ hΘ i₀
      have hY_inter : Y ∩ sys.S = π.borderSet n₁ ∪ π.borderSet n₂ := by
        dsimp only [Y]
        rw [← hi₀_eq]
        exact hbd_props.2.1
      have hΘ_bd : Θ ⊆ bd π.S := connectedComponentIn_subset (bd π.S) x₀
      have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S :=
        ⟨((sys.E Θ hΘ).node_mem i₀).1, hΘ_bd ((sys.E Θ hΘ).node_mem i₀).2⟩
      have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S :=
        ⟨((sys.E Θ hΘ).node_mem (cyclicSucc hk_pos i₀)).1,
          hΘ_bd ((sys.E Θ hΘ).node_mem (cyclicSucc hk_pos i₀)).2⟩
      have hbs₁_fin : (π.borderSet n₁).Finite := π.borderSet_finite hn₁_bd
      have hbs₂_fin : (π.borderSet n₂).Finite := π.borderSet_finite hn₂_bd
      have hc₀_bd : (c₀ ∩ bd π.S).Nonempty := ⟨x₀, hxc₀, hxbd⟩
      have htilde_i₀ : tilde c₀ = {n₁, n₂} := hi₀_eq ▸ (sys.E Θ hΘ).cell_tilde i₀
      have hn₁_t : n₁ ∈ tilde c₀ := htilde_i₀ ▸ mem_insert _ _
      have hbs₁_sub_A : π.borderSet n₁ ⊆ A.vertexSet :=
        (π.p3_subset c₀ hc₀ hc₀_bd n₁ hn₁_t).trans hc₀A.vertexSet_subset
      have hp_pos : 1 ≤ p := π.one_le_warp.trans hwarp
      have hY_le : Y.ncard ≤ 2 * p + 2 :=
        sys.ncard_inter_otherVertices_le h𝒯 π htrue hred hwarp hθ hc₀
      have hord_le : separationOrder A B ≤ 2 * p + 3 := by
        change X.ncard ≤ Y.ncard at hle
        change X.ncard ≤ 2 * p + 3
        omega
      have hne_nil : ∀ w ∈ π.borderSet n₁,
          ((sys.SL Θ hΘ).circWalk i₀ w (π.Γ.N ∩ Θ).ncard).support.tail ≠ [] :=
        fun w hw => (sys.SL Θ hΘ).support_tail_circWalk_ne_nil
          h𝒯 htrue.1 hwarp hred (by omega) (by omega) hcard i₀ hw
      have hex_walk : ∀ u : π.borderSet n₁,
          ∃ (L₁ L₂ : List α) (m a b : α),
            ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard).support.tail = L₁ ++ m :: L₂ ∧
            (∀ x ∈ L₁, x ∈ A.vertexSet) ∧
            m ∉ A.vertexSet ∧
            a ∈ X ∧ ((L₁ = [] ∧ a = u.val) ∨ a ∈ L₁) ∧
            b ∈ X ∧ b ∈ L₂ ∧ (sys.SL Θ hΘ).traceVertex i₀ u.val (π.Γ.N ∩ Θ).ncard ∈ L₂ := by
        intro u
        have hu_A : u.val ∈ A.vertexSet := hbs₁_sub_A u.property
        have hv_bs₁ : (sys.SL Θ hΘ).traceVertex i₀ u.val (π.Γ.N ∩ Θ).ncard ∈ π.borderSet n₁ := by
          have hmem := (sys.SL Θ hΘ).traceVertex_mem_borderSet hcard i₀ u.property (π.Γ.N ∩ Θ).ncard
          rwa [stepIdx_self] at hmem
        have hv_A : (sys.SL Θ hΘ).traceVertex i₀ u.val (π.Γ.N ∩ Θ).ncard ∈ A.vertexSet :=
          hbs₁_sub_A hv_bs₁
        have hnot_sub : ¬ ((sys.SL Θ hΘ).circumnavigationVertices i₀ u.val ⊆ A.vertexSet) :=
          theorem_10_2_proof (sys.SL Θ hΘ) h𝒯 htrue.1 hwarp hred le_rfl
              (by omega) rfl hcard i₀ u.property
            hAB hord_le
        rw [← (sys.SL Θ hΘ).support_circWalk_eq_circumnavigationVertices i₀ u.val,
          Set.not_subset] at hnot_sub
        rcases hnot_sub with ⟨z, hz_sup, hz_notA⟩
        change z ∈ ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard).support at hz_sup
        rw [← ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard).cons_tail_support,
          List.mem_cons] at hz_sup
        have hz_tail : z ∈ ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard).support.tail :=
          hz_sup.resolve_left fun hEq => hz_notA (hEq ▸ hu_A)
        exact walk_first_last_out_of_isSeparation hsep
          ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard) hu_A hv_A ⟨z, hz_tail, hz_notA⟩
      choose L₁_fn L₂_fn m_fn a_fn b_fn hwalk_spec using hex_walk
      by_cases hbs₁_ne : (π.borderSet n₁).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hbs₁_ne
        let a_map : α → α := fun u => if hu : u ∈ π.borderSet n₁
            then a_fn ⟨u, hu⟩ else a_fn ⟨u₀, hu₀⟩
        let b_map : α → α := fun u => if hu : u ∈ π.borderSet n₁
            then b_fn ⟨u, hu⟩ else b_fn ⟨u₀, hu₀⟩
        have ha_mem_XS : ∀ u ∈ π.borderSet n₁, a_map u ∈ X ∩ sys.S := by
          intro u hu
          dsimp only [a_map]
          rw [dite_eq_left hu]
          obtain ⟨hEq, _, _, ha_X, ha_cases, _, _, _⟩ := hwalk_spec ⟨u, hu⟩
          refine ⟨ha_X, ?_⟩
          apply sys.support_circWalk_subset_S h𝒯 π htrue hred hwarp hθ hΘ i₀ hu
          rw [← ((sys.SL Θ hΘ).circWalk i₀ u (π.Γ.N ∩ Θ).ncard).cons_tail_support, List.mem_cons]
          rcases ha_cases with ⟨_, hEq_u⟩ | ha_L₁
          · exact Or.inl hEq_u
          · exact Or.inr (hEq ▸ List.mem_append_left _ ha_L₁)
        have hb_mem_XS : ∀ u ∈ π.borderSet n₁, b_map u ∈ X ∩ sys.S := by
          intro u hu
          dsimp only [b_map]
          rw [dite_eq_left hu]
          obtain ⟨hEq, _, _, _, _, hb_X, hb_L₂, _⟩ := hwalk_spec ⟨u, hu⟩
          refine ⟨hb_X, ?_⟩
          apply sys.support_circWalk_subset_S h𝒯 π htrue hred hwarp hθ hΘ i₀ hu
          rw [← ((sys.SL Θ hΘ).circWalk i₀ u (π.Γ.N ∩ Θ).ncard).cons_tail_support, List.mem_cons]
          exact Or.inr (hEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb_L₂))
        have hb_in_tail : ∀ u : π.borderSet n₁,
            b_fn u ∈ ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard).support.tail := by
          intro u
          obtain ⟨hEq, _, _, _, _, _, hb_L₂, _⟩ := hwalk_spec u
          exact hEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb_L₂)
        have ha_nil_case : ∀ u : π.borderSet n₁, L₁_fn u = [] →
            a_fn u = u.val ∧ u.val ∈ π.borderSet n₁ ∩ π.borderSet n₂ := by
          intro u hnil
          obtain ⟨hEq, _, hm_notA, _, ha_cases, _, _, _⟩ := hwalk_spec u
          have ha_eq : a_fn u = u.val := by
            rcases ha_cases with ⟨_, hEq_u⟩ | ha_L₁
            · exact hEq_u
            · rw [hnil] at ha_L₁; exact (List.not_mem_nil ha_L₁).elim
          refine ⟨ha_eq, u.property, ?_⟩
          obtain ⟨rest, hrest⟩ := sys.exists_support_tail_circWalk_eq_append hΘ i₀ u.val
          rw [hnil, List.nil_append] at hEq
          have hstep_nil : ((sys.SL Θ hΘ).stepWalk i₀ u.val).support.tail = [] := by
            rcases hstep_eq : ((sys.SL Θ hΘ).stepWalk i₀ u.val).support.tail with _ | ⟨hd, tl⟩
            · rfl
            · exfalso
              rw [hstep_eq, List.cons_append] at hrest
              have hhd_eq : hd = m_fn u := List.cons.inj (hrest.symm.trans hEq) |>.1
              have hhd_tail : hd ∈ ((sys.SL Θ hΘ).stepWalk i₀ u.val).support.tail :=
                hstep_eq ▸ List.mem_cons_self
              have hhd_c₀ : hd ∈ (π.cellGraph c₀).vertexSet := by
                rw [← hi₀_eq]
                exact (sys.SL Θ hΘ).mem_support_tail_subset_cellGraph hcard i₀ u.property hhd_tail
              exact hm_notA (hhd_eq ▸ hc₀A.vertexSet_subset hhd_c₀)
          have hu_eq_step : u.val = (sys.SL Θ hΘ).stepVertex i₀ u.val :=
            start_eq_end_of_support_tail_eq_nil _ hstep_nil
          rw [hu_eq_step]
          exact ((sys.SL Θ hΘ).step_spec_of_mem hcard i₀ u.property).choose_spec.2.2.2.2.2
        have ha_nonnil_case : ∀ u : π.borderSet n₁, L₁_fn u ≠ [] →
            a_fn u ∈ ((sys.SL Θ hΘ).circWalk i₀ u.val (π.Γ.N ∩ Θ).ncard).support.tail ∧
            a_fn u ≠ b_fn u ∧
            a_fn u ∉ π.borderSet n₁ := by
          intro u hne
          obtain ⟨hEq, _, _, _, ha_cases, _, hb_L₂, hv_L₂⟩ := hwalk_spec u
          have ha_L₁ : a_fn u ∈ L₁_fn u :=
            ha_cases.resolve_left fun h => hne h.1
          have hnodup : (L₁_fn u ++ m_fn u :: L₂_fn u).Nodup :=
            hEq ▸ (sys.SL Θ hΘ).nodup_support_tail_circWalk hcard i₀ u.property le_rfl
          have hdisj_L₁_L₂ : List.Disjoint (L₁_fn u) (m_fn u :: L₂_fn u) :=
            fun x hx₁ hx₂ => (List.nodup_append.mp hnodup).2.2 x hx₁ x hx₂ rfl
          have ha_tail : a_fn u ∈ ((sys.SL Θ hΘ).circWalk i₀ u.val
              (π.Γ.N ∩ Θ).ncard).support.tail :=
            hEq ▸ List.mem_append_left _ ha_L₁
          have ha_ne_b : a_fn u ≠ b_fn u := fun hEq_ab =>
            hdisj_L₁_L₂ ha_L₁ (hEq_ab ▸ List.mem_cons_of_mem _ hb_L₂)
          have ha_ne_v : a_fn u ≠ (sys.SL Θ hΘ).traceVertex i₀ u.val (π.Γ.N ∩ Θ).ncard :=
              fun hEq_av =>
            hdisj_L₁_L₂ ha_L₁ (hEq_av ▸ List.mem_cons_of_mem _ hv_L₂)
          have ha_not_bs₁ : a_fn u ∉ π.borderSet n₁ := by
            intro ha_bs₁
            have hEq_av := ((sys.SL Θ hΘ).mem_support_tail_circWalk_inter_borderSet_iff
              hcard i₀ hne_nil u.property ha_bs₁).mp ha_tail
            exact ha_ne_v hEq_av
          exact ⟨ha_tail, ha_ne_b, ha_not_bs₁⟩
        have ha_inj : InjOn a_map (π.borderSet n₁) := by
          intro u₁ hu₁ u₂ hu₂ hEq
          dsimp only [a_map] at hEq
          rw [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
          by_contra hne
          by_cases h1 : L₁_fn ⟨u₁, hu₁⟩ = [] <;> by_cases h2 : L₁_fn ⟨u₂, hu₂⟩ = []
          · have h1_eq := (ha_nil_case ⟨u₁, hu₁⟩ h1).1
            have h2_eq := (ha_nil_case ⟨u₂, hu₂⟩ h2).1
            exact hne (h1_eq.symm.trans (hEq.trans h2_eq))
          · have h1_eq := (ha_nil_case ⟨u₁, hu₁⟩ h1).1
            have h2_not := (ha_nonnil_case ⟨u₂, hu₂⟩ h2).2.2
            exact h2_not (hEq ▸ h1_eq ▸ hu₁)
          · have h1_not := (ha_nonnil_case ⟨u₁, hu₁⟩ h1).2.2
            have h2_eq := (ha_nil_case ⟨u₂, hu₂⟩ h2).1
            exact h1_not (hEq.symm ▸ h2_eq ▸ hu₂)
          · have h1_tail := (ha_nonnil_case ⟨u₁, hu₁⟩ h1).1
            have h2_tail := (ha_nonnil_case ⟨u₂, hu₂⟩ h2).1
            exact (sys.SL Θ hΘ).disjoint_support_tail_circWalk hcard i₀ hu₁ hu₂ hne
              h1_tail (hEq ▸ h2_tail)
        have hb_inj : InjOn b_map (π.borderSet n₁) := by
          intro u₁ hu₁ u₂ hu₂ hEq
          dsimp only [b_map] at hEq
          rw [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
          by_contra hne
          exact (sys.SL Θ hΘ).disjoint_support_tail_circWalk hcard i₀ hu₁ hu₂ hne
            (hb_in_tail ⟨u₁, hu₁⟩) (hEq ▸ hb_in_tail ⟨u₂, hu₂⟩)
        have hinter_ab_sub :
            (a_map '' π.borderSet n₁) ∩ (b_map '' π.borderSet n₁) ⊆
              π.borderSet n₁ ∩ π.borderSet n₂ := by
          rintro z ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hEq⟩⟩
          have hEq' : a_fn ⟨u₁, hu₁⟩ = b_fn ⟨u₂, hu₂⟩ := by
            dsimp only [a_map, b_map] at hEq
            rw [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
            exact hEq.symm
          by_cases h1 : L₁_fn ⟨u₁, hu₁⟩ = []
          · obtain ⟨ha_eq, hu₁_mem⟩ := ha_nil_case ⟨u₁, hu₁⟩ h1
            dsimp only [a_map]
            rw [dite_eq_left hu₁, ha_eq]
            exact hu₁_mem
          · exfalso
            obtain ⟨ha₁_tail, ha₁_ne_b₁, _⟩ := ha_nonnil_case ⟨u₁, hu₁⟩ h1
            have hb₂_tail := hb_in_tail ⟨u₂, hu₂⟩
            by_cases hu_eq : u₁ = u₂
            · subst hu_eq
              exact ha₁_ne_b₁ hEq'
            · exact (sys.SL Θ hΘ).disjoint_support_tail_circWalk hcard i₀ hu₁ hu₂ hu_eq
                ha₁_tail (hEq' ▸ hb₂_tail)
        set A_set := a_map '' π.borderSet n₁
        set B_set := b_map '' π.borderSet n₁
        have hA_fin : A_set.Finite := hbs₁_fin.image a_map
        have hB_fin : B_set.Finite := hbs₁_fin.image b_map
        have hA_card : A_set.ncard = π.warpAt Θ := by
          rw [ha_inj.ncard_image, hcard i₀]
        have hB_card : B_set.ncard = π.warpAt Θ := by
          rw [hb_inj.ncard_image, hcard i₀]
        have hbs₁_card : (π.borderSet n₁).ncard = π.warpAt Θ := hcard i₀
        have hbs₂_card : (π.borderSet n₂).ncard = π.warpAt Θ := hcard (cyclicSucc hk_pos i₀)
        have hinter_card_le : (A_set ∩ B_set).ncard ≤ (π.borderSet n₁ ∩ π.borderSet n₂).ncard :=
          ncard_le_ncard hinter_ab_sub (hbs₁_fin.subset inter_subset_left)
        have hunion_bs :
            (π.borderSet n₁ ∪ π.borderSet n₂).ncard + (π.borderSet n₁ ∩ π.borderSet n₂).ncard =
              π.warpAt Θ + π.warpAt Θ := by
          rw [ncard_union_add_ncard_inter _ _ hbs₁_fin hbs₂_fin, hbs₁_card, hbs₂_card]
        have hunion_AB :
            (A_set ∪ B_set).ncard + (A_set ∩ B_set).ncard = π.warpAt Θ + π.warpAt Θ := by
          rw [ncard_union_add_ncard_inter _ _ hA_fin hB_fin, hA_card, hB_card]
        have hbs_le_AB : (π.borderSet n₁ ∪ π.borderSet n₂).ncard ≤ (A_set ∪ B_set).ncard := by
          omega
        have hAB_sub_XS : A_set ∪ B_set ⊆ X ∩ sys.S := by
          rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
          · exact ha_mem_XS u hu
          · exact hb_mem_XS u hu
        rw [hY_inter]
        exact hbs_le_AB.trans (ncard_le_ncard hAB_sub_XS (hX_fin.subset inter_subset_left))
      · have hq0 : π.warpAt Θ = 0 := by
          have h1 := hcard i₀
          rw [not_nonempty_iff_eq_empty.mp hbs₁_ne, ncard_empty] at h1
          exact h1.symm
        have hbs₂_empty : π.borderSet n₂ = ∅ := by
          have hcard2 : (π.borderSet n₂).ncard = 0 := (hcard (cyclicSucc hk_pos i₀)).trans hq0
          exact (ncard_eq_zero hbs₂_fin).mp hcard2
        rw [hY_inter, not_nonempty_iff_eq_empty.mp hbs₁_ne, hbs₂_empty, empty_union, ncard_empty]
        exact Nat.zero_le _
    · have hint_props := sys.internal_cell_properties h𝒯 π htrue hred hwarp hθ hc₀ hbd
      have hY_inter_empty : Y ∩ sys.S = ∅ :=
        (hint_props.2.mono_left inter_subset_left).inter_eq
      rw [hY_inter_empty, ncard_empty]
      exact Nat.zero_le _
  change X.ncard ≤ Y.ncard at hle
  omega

/-- **Graph Minors XVII, (11.7)** (page 195):
"$|V(A \cap B)| = |V(\alpha(c_0) \cap \alpha(-c_0))|.$" -/
theorem theorem_11_7_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 4))
    (hwarp : π.warp ≤ p)
    (hθ : 6 * p + 8 < θ)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C)
    {A B : Hypergraph α β} (hAB : (A, B) ∈ 𝒯)
    (hc₀A : π.cellGraph c₀ ≤ A)
    (hle : separationOrder A B ≤ ((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀).ncard) :
    separationOrder A B = ((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀).ncard := by
  classical
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  have hp_pos : 1 ≤ p := π.one_le_warp.trans hwarp
  have hred23 : π.IsRedundant 𝒯 θ (2 * p + 3) := hred.mono (by omega)
  have hθ45 : 4 * p + 5 < θ := by omega
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred23 hwarp hθ45
  obtain ⟨sys⟩ := exists_systemOfStandardLinkages h𝒯 π htrue hred23 hwarp hθ45
  have hsep : G.IsSeparation A B := h𝒯.isSeparation hAB
  have h116 := theorem_11_6_proof h𝒯 π htrue hred23 hwarp hθ45 sys hc₀ hAB hc₀A hle
  have h115 := theorem_11_5_proof h𝒯 π htrue hred23 hwarp hθ45 sys hsep
  set D := π.crossingCells A B
  have hD_fin : D.Finite := π.Γ.finite_cells.subset fun _ hd => hd.1.1
  have hex_nd : ∀ d : D, ∃ n : π.S,
      n ∈ tilde d.val ∧
      π.nodeVertex n ∉ (A ∩ B).vertexSet ∧
      (π.gammaImage (tilde d.val) ⊆ insert (π.nodeVertex n) A.vertexSet ∨
       π.gammaImage (tilde d.val) ⊆ insert (π.nodeVertex n) B.vertexSet) := by
    intro ⟨d, ⟨hd_star, hnotA, hnotB⟩⟩
    have hdC : d ∈ π.Γ.C := hd_star.1
    let TA := {n ∈ tilde d | π.nodeVertex n ∉ A.vertexSet}
    let TB := {n ∈ tilde d | π.nodeVertex n ∉ B.vertexSet}
    have htd_fin : (tilde d).Finite := π.Γ.finite_tilde_cell hdC
    have hTA_fin : TA.Finite := htd_fin.subset fun _ h => h.1
    have hTB_fin : TB.Finite := htd_fin.subset fun _ h => h.1
    have hTA_ne : TA.Nonempty := by
      rw [Set.not_subset] at hnotA
      rcases hnotA with ⟨_, ⟨n, ⟨hnt, _⟩, rfl⟩, hn_notA⟩
      exact ⟨n, hnt, hn_notA⟩
    have hTB_ne : TB.Nonempty := by
      rw [Set.not_subset] at hnotB
      rcases hnotB with ⟨_, ⟨n, ⟨hnt, _⟩, rfl⟩, hn_notB⟩
      exact ⟨n, hnt, hn_notB⟩
    have hdisj_TAB : Disjoint TA TB := by
      rw [Set.disjoint_left]
      intro n hnA hnB
      have hndom : n ∈ π.domγ := hdom ▸ π.Γ.tilde_subset_N hdC hnA.1
      have hnG : π.nodeVertex n ∈ G.vertexSet := π.nodeVertex_mem n hndom
      rw [← hsep.vertexSet_union] at hnG
      rcases hnG with hA | hB
      · exact hnA.2 hA
      · exact hnB.2 hB
    have hTAB_le : TA.ncard + TB.ncard ≤ 3 := by
      rw [← ncard_union_eq hdisj_TAB hTA_fin hTB_fin]
      exact (ncard_le_ncard (union_subset (fun _ (h : _ ∈ TA) => h.1) (fun _ (h : _ ∈ TB) => h.1))
          htd_fin).trans
        (π.Γ.ncard_tilde_cell_le hdC)
    have hTA_pos : 1 ≤ TA.ncard := hTA_ne.ncard_pos hTA_fin
    have hTB_pos : 1 ≤ TB.ncard := hTB_ne.ncard_pos hTB_fin
    have h1 : TA.ncard = 1 ∨ TB.ncard = 1 := by omega
    rcases h1 with hTA1 | hTB1
    · obtain ⟨n, hn_eq⟩ := ncard_eq_one.mp hTA1
      have hn_TA : n ∈ TA := hn_eq ▸ mem_singleton n
      refine ⟨n, hn_TA.1, fun hAB_mem => hn_TA.2 hAB_mem.1, Or.inl ?_⟩
      rintro _ ⟨m, ⟨hmt, _⟩, rfl⟩
      by_cases hmA : π.nodeVertex m ∈ A.vertexSet
      · exact Or.inr hmA
      · have hm_TA : m ∈ TA := ⟨hmt, hmA⟩
        rw [hn_eq, mem_singleton_iff] at hm_TA
        exact Or.inl (congrArg π.nodeVertex hm_TA)
    · obtain ⟨n, hn_eq⟩ := ncard_eq_one.mp hTB1
      have hn_TB : n ∈ TB := hn_eq ▸ mem_singleton n
      refine ⟨n, hn_TB.1, fun hAB_mem => hn_TB.2 hAB_mem.2, Or.inr ?_⟩
      rintro _ ⟨m, ⟨hmt, _⟩, rfl⟩
      by_cases hmB : π.nodeVertex m ∈ B.vertexSet
      · exact Or.inr hmB
      · have hm_TB : m ∈ TB := ⟨hmt, hmB⟩
        rw [hn_eq, mem_singleton_iff] at hm_TB
        exact Or.inl (congrArg π.nodeVertex hm_TB)
  choose n_fn hn_spec using hex_nd
  let N_D : Set π.S := {n : π.S | ∃ d : D, n_fn d = n}
  have hND_sub_N : N_D ⊆ π.Γ.N := by
    rintro _ ⟨d, rfl⟩
    exact π.Γ.tilde_subset_N d.property.1.1 (hn_spec d).1
  have hND_card_le : N_D.ncard ≤ D.ncard := by
    by_cases hD_ne : D.Nonempty
    · obtain ⟨d₀, hd₀⟩ := hD_ne
      let f : Set π.S → π.S := fun d => if hd : d ∈ D then n_fn ⟨d, hd⟩ else n_fn ⟨d₀, hd₀⟩
      have hND_eq : N_D = f '' D := by
        ext n
        simp only [N_D, mem_ofPred_eq, mem_image, Subtype.exists]
        constructor
        · rintro ⟨d, hd, rfl⟩
          refine ⟨d, hd, ?_⟩
          dsimp only [f]
          rw [dite_eq_left hd]
        · rintro ⟨d, hd, rfl⟩
          dsimp only [f]
          rw [dite_eq_left hd]
          exact ⟨d, hd, rfl⟩
      rw [hND_eq]
      exact ncard_image_le hD_fin
    · have hND_empty : N_D = ∅ := by
        ext n
        simp only [N_D, mem_ofPred_eq, mem_empty_iff_false, iff_false, Subtype.exists]
        rintro ⟨d, hd, _⟩
        exact hD_ne ⟨d, hd⟩
      rw [hND_empty, ncard_empty]
      exact Nat.zero_le _
  let W_D : Set α := π.nodeVertex '' N_D
  have hWD_sub_G : W_D ⊆ G.vertexSet := by
    rintro _ ⟨n, hn, rfl⟩
    exact π.nodeVertex_mem n (hdom ▸ hND_sub_N hn)
  have hWD_card_le : W_D.ncard ≤ D.ncard :=
    (ncard_image_le (π.Γ.finite_N.subset hND_sub_N)).trans hND_card_le
  let E_D : Hypergraph α β := {
    vertexSet := W_D
    edgeSet := ∅
    incSet := Hypergraph.incOf fun _ _ => False
    vertex_mem_of_inc := fun _ _ h => h.elim
    edge_mem_of_inc := fun _ _ h => h.elim
    vertexSet_finite := G.vertexSet_finite.subset hWD_sub_G
    edgeSet_finite := finite_empty
  }
  have hED_le : E_D ≤ G := ⟨hWD_sub_G, empty_subset _, fun _ h => h.elim⟩
  let A' := A ∪ E_D
  let B' := B ∪ E_D
  have hA'_le : A' ≤ G := union_le hsep.left_le hED_le
  have hB'_le : B' ≤ G := union_le hsep.right_le hED_le
  have hA'_V : A'.vertexSet = A.vertexSet ∪ W_D := rfl
  have hB'_V : B'.vertexSet = B.vertexSet ∪ W_D := rfl
  have hA'_E : A'.edgeSet = A.edgeSet := union_empty A.edgeSet
  have hB'_E : B'.edgeSet = B.edgeSet := union_empty B.edgeSet
  have hsep' : G.IsSeparation A' B' := by
    rw [isSeparation_iff_of_le hA'_le hB'_le]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA'_V, hB'_V, ← union_union_distrib_right, hsep.vertexSet_union,
        union_eq_self_of_subset_right hWD_sub_G]
    · rw [hA'_E, hB'_E, hsep.edgeSet_union]
    · rw [hA'_E, hB'_E]; exact hsep.edgeSet_inter_eq
  have hAB'_V : (A' ∩ B').vertexSet = (A ∩ B).vertexSet ∪ W_D := by
    change (A.vertexSet ∪ W_D) ∩ (B.vertexSet ∪ W_D) = A.vertexSet ∩ B.vertexSet ∪ W_D
    ext v; simp only [mem_inter_iff, mem_union]; tauto
  have hord_AB_le : separationOrder A B ≤ 2 * p + 2 :=
    hle.trans (sys.ncard_inter_otherVertices_le h𝒯 π htrue hred23 hwarp hθ45 hc₀)
  have hD_le_3 : D.ncard ≤ 3 := by
    have hsub1 : (A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N) ⊆ (A ∩ B).vertexSet \ sys.S :=
      sdiff_subset_sdiff Subset.rfl subset_union_left
    have hle1 : ((A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N)).ncard ≤
        ((A ∩ B).vertexSet \ sys.S).ncard :=
      ncard_le_ncard hsub1 ((A ∩ B).vertexSet_finite.subset sdiff_subset)
    exact (h115.trans hle1).trans (h116.1.trans (π.Γ.ncard_tilde_cell_le hc₀))
  have hord_A'B'_le : separationOrder A' B' ≤ 2 * p + 5 := by
    change (A' ∩ B').vertexSet.ncard ≤ 2 * p + 5
    rw [hAB'_V]
    have hle_sum := ncard_union_le (A ∩ B).vertexSet W_D
    have : W_D.ncard ≤ 3 := hWD_card_le.trans hD_le_3
    change (A ∩ B).vertexSet.ncard ≤ 2 * p + 2 at hord_AB_le
    omega
  have hA'B'_mem : (A', B') ∈ 𝒯 :=
    GM10.theorem_2_9_case_1 h𝒯 hAB hsep' (by omega) subset_union_left
  have hc₀A' : π.cellGraph c₀ ≤ A' := hc₀A.trans (le_union_left hsep.left_le hED_le)
  have hcell_side : ∀ c ∈ π.Γ.C,
      π.gammaImage (tilde c) ⊆ A'.vertexSet ∨ π.gammaImage (tilde c) ⊆ B'.vertexSet := by
    have hstar_side : ∀ c' ∈ π.Γ.CStar,
        π.gammaImage (tilde c') ⊆ A'.vertexSet ∨ π.gammaImage (tilde c') ⊆ B'.vertexSet := by
      intro c' hc'
      by_cases hc'_D : c' ∈ D
      · rcases (hn_spec ⟨c', hc'_D⟩).2.2 with hsubA | hsubB
        · refine Or.inl (hsubA.trans ?_)
          rw [hA'_V]
          exact insert_subset (Or.inr ⟨n_fn ⟨c', hc'_D⟩, ⟨⟨c', hc'_D⟩, rfl⟩, rfl⟩) subset_union_left
        · refine Or.inr (hsubB.trans ?_)
          rw [hB'_V]
          exact insert_subset (Or.inr ⟨n_fn ⟨c', hc'_D⟩, ⟨⟨c', hc'_D⟩, rfl⟩, rfl⟩) subset_union_left
      · by_cases hA_sub : π.gammaImage (tilde c') ⊆ A.vertexSet
        · exact Or.inl (hA_sub.trans subset_union_left)
        · have hB_sub : π.gammaImage (tilde c') ⊆ B.vertexSet := by
            by_contra hnotB
            exact hc'_D ⟨hc', hA_sub, hnotB⟩
          exact Or.inr (hB_sub.trans subset_union_left)
    intro c hc
    obtain ⟨c', hc'_star, htilde_sub⟩ :=
      exists_mem_CStar_tilde_subset h𝒯 π htrue hred23 hwarp hθ45 hc
    rcases hstar_side c' hc'_star with hA' | hB'
    · exact Or.inl ((π.gammaImage_mono htilde_sub).trans hA')
    · exact Or.inr ((π.gammaImage_mono htilde_sub).trans hB')
  let I : Set (Set π.S) := {c ∈ π.Γ.C | c = c₀ ∨ ¬ (π.gammaImage (tilde c) ⊆ B'.vertexSet)}
  let J : Set (Set π.S) := π.Γ.C \ I
  have hIJ_union : I ∪ J = π.Γ.C := by
    ext c
    simp only [I, J, mem_union, mem_sdiff, mem_ofPred_eq]
    tauto
  have hIJ_disj : Disjoint I J := disjoint_sdiff_self_right
  have hc₀_γA : π.gammaImage (tilde c₀) ⊆ A'.vertexSet := by
    rintro _ ⟨n, ⟨hnt, hndom⟩, rfl⟩
    exact Or.inl (hc₀A.vertexSet_subset (π.p2 c₀ hc₀ n ⟨hnt, hndom⟩))
  have hγI : π.gammaOfCells I ⊆ A'.vertexSet := by
    unfold Portrayal.gammaOfCells
    refine iUnion₂_subset ?_
    rintro c ⟨hcC, rfl | hnotB'⟩
    · exact hc₀_γA
    · exact (hcell_side c hcC).resolve_right hnotB'
  have hγJ : π.gammaOfCells J ⊆ B'.vertexSet := by
    unfold Portrayal.gammaOfCells
    refine iUnion₂_subset ?_
    rintro c ⟨hcC, hnotI⟩
    by_contra hnotB'
    exact hnotI ⟨hcC, Or.inr hnotB'⟩
  have hN_A'B'_eq :
      {n ∈ π.Γ.N | π.nodeVertex n ∈ (A' ∩ B').vertexSet} =
        {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet} ∪ N_D := by
    ext n
    simp only [mem_ofPred_eq, hAB'_V, mem_union]
    constructor
    · rintro ⟨hnN, hnAB | ⟨m, hm_ND, hEq⟩⟩
      · exact Or.inl ⟨hnN, hnAB⟩
      · have hm_eq : m = n :=
          π.nodeVertex_injOn (hdom ▸ hND_sub_N hm_ND) (hdom ▸ hnN) hEq
        exact Or.inr (hm_eq ▸ hm_ND)
    · rintro (⟨hnN, hnAB⟩ | hn_ND)
      · exact ⟨hnN, Or.inl hnAB⟩
      · exact ⟨hND_sub_N hn_ND, Or.inr ⟨n, hn_ND, rfl⟩⟩
  have hN_AB_card_eq :
      {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet}.ncard =
        ((A ∩ B).vertexSet ∩ π.gammaImage π.Γ.N).ncard := by
    have himg : π.nodeVertex '' {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet} =
        (A ∩ B).vertexSet ∩ π.gammaImage π.Γ.N := by
      ext v
      simp only [mem_image, mem_ofPred_eq, mem_inter_iff, Portrayal.gammaImage]
      exact ⟨fun ⟨n, ⟨hnN, hvAB⟩, hEq⟩ => ⟨hEq ▸ hvAB, n, ⟨hnN, hdom ▸ hnN⟩, hEq⟩,
        fun ⟨hvAB, n, ⟨hnN, _⟩, hEq⟩ => ⟨n, ⟨hnN, hEq.symm ▸ hvAB⟩, hEq⟩⟩
    rw [← himg, (π.nodeVertex_injOn.mono fun _ (h : _ ∈
        {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet}) => hdom ▸ h.1).ncard_image]
  have hsplit_AB_diff_S :
      ((A ∩ B).vertexSet ∩ π.gammaImage π.Γ.N).ncard +
        ((A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N)).ncard =
      ((A ∩ B).vertexSet \ sys.S).ncard := by
    have hdisj_γS : Disjoint (π.gammaImage π.Γ.N) sys.S :=
      sys.disjoint_gammaImage_N_S h𝒯 π htrue hred23 hwarp hθ45
    have h1 : (A ∩ B).vertexSet ∩ π.gammaImage π.Γ.N =
        ((A ∩ B).vertexSet \ sys.S) ∩ π.gammaImage π.Γ.N := by
      ext v
      simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hvAB, hvγ⟩ => ⟨⟨hvAB, Set.disjoint_left.mp hdisj_γS hvγ⟩, hvγ⟩,
        fun ⟨⟨hvAB, _⟩, hvγ⟩ => ⟨hvAB, hvγ⟩⟩
    have h2 : (A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N) =
        ((A ∩ B).vertexSet \ sys.S) \ π.gammaImage π.Γ.N := by
      ext v
      simp only [mem_sdiff, mem_union, not_or, and_assoc]
    rw [h1, h2]
    exact ncard_inter_add_ncard_sdiff_eq_ncard
      ((A ∩ B).vertexSet \ sys.S) (π.gammaImage π.Γ.N)
      ((A ∩ B).vertexSet_finite.subset sdiff_subset)
  have hN_A'B'_le_diff :
      {n ∈ π.Γ.N | π.nodeVertex n ∈ (A' ∩ B').vertexSet}.ncard ≤
        ((A ∩ B).vertexSet \ sys.S).ncard := by
    rw [hN_A'B'_eq]
    have hle_u := ncard_union_le {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet} N_D
    rw [hN_AB_card_eq] at hle_u
    omega
  have hN_A'B'_le_tc₀ :
      {n ∈ π.Γ.N | π.nodeVertex n ∈ (A' ∩ B').vertexSet}.ncard ≤ (tilde c₀).ncard :=
    hN_A'B'_le_diff.trans h116.1
  have h112 := (theorem_11_2_proof h𝒯 π htrue hred hwarp hθ
    hA'B'_mem (by omega) hc₀ hc₀A' hIJ_union hIJ_disj ⟨hc₀, Or.inl rfl⟩ hγI hγJ hN_A'B'_le_tc₀).1
  have hdiff_eq_tc₀ : ((A ∩ B).vertexSet \ sys.S).ncard = (tilde c₀).ncard := by omega
  have hinter_eq := h116.2 hdiff_eq_tc₀
  set X := (A ∩ B).vertexSet
  set Y := (π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀
  have hX_split : (X ∩ sys.S).ncard + (X \ sys.S).ncard = X.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard X sys.S (A ∩ B).vertexSet_finite
  have hY_split : (Y ∩ sys.S).ncard + (Y \ sys.S).ncard = Y.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard Y sys.S
      ((π.cellGraph c₀).vertexSet_finite.subset inter_subset_left)
  have hγ_card : (π.gammaImage (tilde c₀)).ncard = (tilde c₀).ncard := by
    have hsub_dom : tilde c₀ ⊆ π.domγ := hdom ▸ π.Γ.tilde_subset_N hc₀
    have himg : π.gammaImage (tilde c₀) = π.nodeVertex '' tilde c₀ := by
      ext v
      simp only [Portrayal.gammaImage, mem_image]
      exact ⟨fun ⟨n, ⟨hnt, _⟩, hEq⟩ => ⟨n, hnt, hEq⟩,
        fun ⟨n, hnt, hEq⟩ => ⟨n, ⟨hnt, hsub_dom hnt⟩, hEq⟩⟩
    rw [himg, (π.nodeVertex_injOn.mono hsub_dom).ncard_image]
  have hY_diff_card : (Y \ sys.S).ncard = (tilde c₀).ncard := by
    by_cases hbd : (c₀ ∩ bd π.S).Nonempty
    · rcases hbd with ⟨x₀, hxc₀, hxbd⟩
      let Θ := connectedComponentIn (bd π.S) x₀
      have hΘ : Θ ∈ cuffs π.S := ⟨x₀, hxbd, rfl⟩
      have hc₀Θ : (c₀ ∩ Θ).Nonempty := ⟨x₀, hxc₀, mem_connectedComponentIn hxbd⟩
      have hc₀_range : c₀ ∈ Set.range (sys.E Θ hΘ).cell := by
        rw [(sys.E Θ hΘ).range_cell]; exact ⟨hc₀, hc₀Θ⟩
      rcases hc₀_range with ⟨i₀, hi₀_eq⟩
      have hbd_props := sys.border_cell_properties h𝒯 π htrue hred23 hwarp hθ45 hΘ i₀
      have hdiff_eq : Y \ sys.S = π.gammaImage (tilde c₀) := by
        dsimp only [Y]
        rw [← hi₀_eq]
        exact hbd_props.2.2.1
      rw [hdiff_eq, hγ_card]
    · have hint_props := sys.internal_cell_properties h𝒯 π htrue hred23 hwarp hθ45 hc₀ hbd
      have hdiff_eq : Y \ sys.S = π.gammaImage (tilde c₀) := by
        dsimp only [Y]
        rw [(hint_props.2.mono_left inter_subset_left).sdiff_eq_left, hint_props.1]
      rw [hdiff_eq, hγ_card]
  change X.ncard = Y.ncard
  omega

end PaperLib.GraphMinor.GM17
