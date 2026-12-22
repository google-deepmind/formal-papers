/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNestsPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S2DiscChordSplit
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6a

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNests`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNestsPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09.PlanarNests
open Set Function Topology Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM11 PaperLib.GraphMinor.GM12
open PaperLib.GraphMinor.GM14
universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- **Move 2 step (Outer detour replacement, GM03 (4.1) paragraph 4, page 60)**:
When `0 < j.1`, `j.1 + 1 < s`, `Drawing.inf H (C ⟨j.1 + 1, _⟩) (P i)` is a path, and `P i`
(oriented from `b_i ∈ C_out.V` to `a_i ∈ C_in.V`) has an outer detour `W_sub` on `C j`
(`¬ (walkDrawing H W_sub).U ⊆ discIns Δ_out (C j)`), replacing `C j` by one of `H.sup P_sub Q₁` or
`H.sup P_sub Q₂` preserves `IsDiscNest` and strictly decreases `totalDrawingEdges`. -/
theorem move2_outer_detour {s r : ℕ} (hS : IsClosedSurface S)
    {H : Drawing S} {Δ_out : Set S} (hΔ_out : IsClosedDisc Δ_out)
    {C_in C_out : Drawing S} (_hbd_out : discBd Δ_out = C_out.U)
    {C : Fin s → Drawing S} {P : Fin r → Drawing S}
    (hs : 0 < s) (hC : IsDiscNest H Δ_out C_in C_out C)
    (hP : IsDiscPaths H Δ_out C_in C_out P)
    {j : Fin s} (hj0 : 0 < j.val) (hj1 : j.val + 1 < s) {i : Fin r}
    (hinf_next : IsDrawingPath (Drawing.inf H (C ⟨j.val + 1, hj1⟩) (P i)))
    {a_i b_i v v' : S} (hb_i : b_i ∈ C_out.V)
    {W : GraphWalk H.toGraph b_i a_i} (hWs : W.IsSimple) (hPi_eq : P i = walkDrawing H W)
    (hvC : v ∈ (C j).V) (hv'C : v' ∈ (C j).V) (hvv' : v ≠ v')
    {W₁ : GraphWalk H.toGraph b_i v} {W_sub : GraphWalk H.toGraph v v'}
    {W₂ : GraphWalk H.toGraph v' a_i} (hW_eq : W = W₁.append (W_sub.append W₂))
    (hVC : (walkDrawing H W_sub).V ∩ (C j).V = {v, v'})
    (hEC : Disjoint (walkDrawing H W_sub).E (C j).E)
    (hnot_in : ¬ (walkDrawing H W_sub).U ⊆ GM14.discIns Δ_out (C j)) :
    ∃ C' : Fin s → Drawing S,
      IsDiscNest H Δ_out C_in C_out C' ∧
      (∀ m : Fin s, GM14.discIns Δ_out (C m) ⊆ GM14.discIns Δ_out (C' m)) ∧
      totalDrawingEdges C' P < totalDrawingEdges C P := by
  let j_prev : Fin s := ⟨j.val - 1, by omega⟩
  let j_next : Fin s := ⟨j.val + 1, hj1⟩
  let m_last : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
  have hj_lt_next : j < j_next := by change j.val < j.val + 1; omega
  have hprev_lt_j : j_prev < j := by change j.val - 1 < j.val; omega
  let P_sub := walkDrawing H W_sub
  have hsp1 := isSimple_of_append (hW_eq ▸ hWs)
  have hsp2 := isSimple_of_append hsp1.2
  have hP_sub_path : P_sub.IsPathBetween v v' := walkDrawing_isPathBetween H hsp2.1
  have hP_sub_Pi : P_sub.IsSubdrawing (P i) := by
    rw [hPi_eq, hW_eq]
    refine ⟨fun x hx => ?_, fun e he => ?_⟩
    · rw [walkDrawing_V, mem_ofPred_eq] at hx ⊢
      rw [GraphWalk.mem_support_append, GraphWalk.mem_support_append]
      exact Or.inr (Or.inl hx)
    · rw [walkDrawing_E, mem_ofPred_eq] at he ⊢
      rw [GraphWalk.edges_append, GraphWalk.edges_append, List.mem_append, List.mem_append]
      exact Or.inr (Or.inl he)
  have hP_sub_H : P_sub.IsSubdrawing H := walkDrawing_isSubdrawing H W_sub
  have hp_j := hC.disc_props hS hΔ_out j
  have hp_next := hC.disc_props hS hΔ_out j_next
  have hsub_j_next := (hC.discIns_subset_diff hS hΔ_out hj_lt_next).2
  have hv_in_next : v ∈ GM14.discIns Δ_out (C j_next) \ (C j_next).U :=
    hsub_j_next (hp_j.2.2.2.2.2 ((C j).V_subset_U hvC))
  have hmeet₁ : ((walkDrawing H W₁).U ∩ (C j_next).U).Nonempty := by
    have hb_W₁ : b_i ∈ (walkDrawing H W₁).U :=
      (walkDrawing H W₁).V_subset_U (by rw [walkDrawing_V]; exact W₁.start_mem_support)
    have hv_W₁ : v ∈ (walkDrawing H W₁).U :=
      (walkDrawing H W₁).V_subset_U (by rw [walkDrawing_V]; exact W₁.end_mem_support)
    have hb_last : b_i ∈ (C m_last).U := (hC.2.2.2 hs).2.symm ▸ C_out.V_subset_U hb_i
    by_cases hnext_last : j_next = m_last
    · exact ⟨b_i, hb_W₁, hnext_last.symm ▸ hb_last⟩
    · have hnext_lt_last : j_next < m_last :=
        lt_of_le_of_ne (by change j.val + 1 ≤ s - 1; omega) hnext_last
      have hdisj_last := (hC.discIns_subset_diff hS hΔ_out hnext_lt_last).1
      have hb_not_next : b_i ∉ GM14.discIns Δ_out (C j_next) :=
        fun hb_in => disjoint_left.mp hdisj_last hb_in hb_last
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
        ← hp_next.2.2.2.1] at h_empty
      have hpre₁ := Drawing.IsPathBetween.isPreconnected_U (walkDrawing_isPathBetween H hsp1.1)
      rcases GM14.subset_or_disjoint_of_frontier hp_next.2.2.2.2.1 hpre₁ h_empty with hsub | hdis
      · exact hb_not_next (hsub hb_W₁)
      · exact disjoint_left.mp hdis hv_W₁ hv_in_next.1
  have hinf_next' :
      IsDrawingPath (Drawing.inf H (C j_next) (walkDrawing H (W₁.append (W_sub.append W₂)))) := by
    rwa [← hW_eq, ← hPi_eq]
  have hdisj_rest_next : Disjoint (walkDrawing H (W_sub.append W₂)).U (C j_next).U :=
    disjoint_tail_of_inf_isPath (hC.1 j_next).1 W₁ (W_sub.append W₂) (hW_eq ▸ hWs)
      hinf_next' hmeet₁ hv_in_next.2
  have hdisj_sub_next : Disjoint P_sub.U (C j_next).U := by
    refine disjoint_of_subset_left ?_ hdisj_rest_next
    rw [walkDrawing_append_U]
    exact subset_union_left
  have hP_sub_in_next : P_sub.U ⊆ GM14.discIns Δ_out (C j_next) \ (C j_next).U := by
    have hdis_fr : Disjoint P_sub.U (frontier (GM14.discIns Δ_out (C j_next))) := by
      rw [hp_next.2.2.2.1]
      exact hdisj_sub_next
    have hv_sub : v ∈ P_sub.U := P_sub.V_subset_U
        (by rw [walkDrawing_V]; exact W_sub.start_mem_support)
    rcases GM14.subset_or_disjoint_of_frontier hp_next.2.2.2.2.1
        (Drawing.IsPathBetween.isPreconnected_U hP_sub_path) hdis_fr with hsub | hdis
    · exact fun x hx => ⟨hsub hx, disjoint_left.mp hdisj_sub_next hx⟩
    · exact (disjoint_left.mp hdis hv_sub hv_in_next.1).elim
  have hP_sub_out_j : Disjoint (P_sub.U \ {v, v'}) (GM14.discIns Δ_out (C j)) := by
    have hU_inter_j : P_sub.U ∩ (C j).U = {v, v'} := by
      rw [GM14.U_inter_of_disjoint hP_sub_H (hC.1 j).1 hEC, hVC]
    have hdis_fr : Disjoint (P_sub.U \ {v, v'}) (frontier (GM14.discIns Δ_out (C j))) := by
      rw [hp_j.2.2.2.1, disjoint_left]
      intro x hx hxC
      have : x ∈ P_sub.U ∩ (C j).U := ⟨hx.1, hxC⟩
      rw [hU_inter_j] at this
      exact hx.2 this
    have hL_sub := GM14.isLine_of_isPathBetween hP_sub_path hvv'
    refine (GM14.subset_or_disjoint_of_frontier hp_j.2.2.2.2.1
      (GM14.IsLineWithEnds.isPreconnected_sdiff_pair hL_sub) hdis_fr).resolve_left ?_
    intro hsub
    refine hnot_in fun x hx => ?_
    by_cases hxvv' : x ∈ ({v, v'} : Set S)
    · rcases hxvv' with rfl | rfl
      · exact hp_j.2.2.2.2.2 ((C j).V_subset_U hvC)
      · exact hp_j.2.2.2.2.2 ((C j).V_subset_U hv'C)
    · exact hsub ⟨hx, hxvv'⟩
  have hdisj_sub_other_C : ∀ m : Fin s, m ≠ j → Disjoint P_sub.V (C m).V := by
    intro m hmj
    rcases lt_or_gt_of_ne hmj with hlt | hgt
    · have hm_in_j := (hC.discIns_subset_diff hS hΔ_out hlt).2
      have hp_m := hC.disc_props hS hΔ_out m
      refine disjoint_left.mpr fun x hx_sub hx_m => ?_
      have hx_in_j : x ∈ GM14.discIns Δ_out (C j) \ (C j).U :=
        hm_in_j (hp_m.2.2.2.2.2 ((C m).V_subset_U hx_m))
      have hx_not_vv' : x ∉ ({v, v'} : Set S) := by
        rintro (rfl | rfl)
        · exact hx_in_j.2 ((C j).V_subset_U hvC)
        · exact hx_in_j.2 ((C j).V_subset_U hv'C)
      exact disjoint_left.mp hP_sub_out_j ⟨P_sub.V_subset_U hx_sub, hx_not_vv'⟩ hx_in_j.1
    · have hnext_le_m : j_next ≤ m := by change j.val + 1 ≤ m.val; exact hgt
      refine disjoint_left.mpr fun x hx_sub hx_m => ?_
      have hx_next := hP_sub_in_next (P_sub.V_subset_U hx_sub)
      have hx_mU : x ∈ (C m).U := (C m).V_subset_U hx_m
      by_cases hnext_m : j_next = m
      · exact hx_next.2 (hnext_m ▸ hx_mU)
      · have hnext_lt_m : j_next < m := lt_of_le_of_ne hnext_le_m hnext_m
        exact disjoint_left.mp (hC.discIns_subset_diff hS hΔ_out hnext_lt_m).1 hx_next.1 hx_mU
  obtain ⟨Q₁, Q₂, hQ₁_path, hQ₂_path, hQ₁s, hQ₂s, _, _, hQ_V, hQ_E, hQ_sup⟩ :=
    (hC.1 j).2.1.exists_two_paths hvC hv'C hvv'
  have hQ₁_H : Q₁.IsSubdrawing H := hQ₁s.trans (hC.1 j).1
  have hQ₂_H : Q₂.IsSubdrawing H := hQ₂s.trans (hC.1 j).1
  have hCj_U_eq : (C j).U = Q₁.U ∪ Q₂.U := by
    rw [← hQ_sup, Drawing.sup_U hQ₁s hQ₂s]
  have hV_20 : Q₂.V ∩ P_sub.V = {v, v'} := by
    apply subset_antisymm
    · intro x ⟨hx₂, hx₀⟩
      have : x ∈ P_sub.V ∩ (C j).V := ⟨hx₀, hQ₂s.1 hx₂⟩
      rwa [hVC] at this
    · rintro x (rfl | rfl)
      · exact ⟨by obtain ⟨W₀, _, hV₀, _⟩ := hQ₂_path; rw [hV₀]; exact W₀.start_mem_support,
          by rw [walkDrawing_V]; exact W_sub.start_mem_support⟩
      · exact ⟨by obtain ⟨W₀, _, hV₀, _⟩ := hQ₂_path; rw [hV₀]; exact W₀.end_mem_support,
          by rw [walkDrawing_V]; exact W_sub.end_mem_support⟩
  have hV_01 : P_sub.V ∩ Q₁.V = {v, v'} := by
    apply subset_antisymm
    · intro x ⟨hx₀, hx₁⟩
      have : x ∈ P_sub.V ∩ (C j).V := ⟨hx₀, hQ₁s.1 hx₁⟩
      rwa [hVC] at this
    · rintro x (rfl | rfl)
      · exact ⟨by rw [walkDrawing_V]; exact W_sub.start_mem_support,
          by obtain ⟨W₀, _, hV₀, _⟩ := hQ₁_path; rw [hV₀]; exact W₀.start_mem_support⟩
      · exact ⟨by rw [walkDrawing_V]; exact W_sub.end_mem_support,
          by obtain ⟨W₀, _, hV₀, _⟩ := hQ₁_path; rw [hV₀]; exact W₀.end_mem_support⟩
  have hE_20 : Disjoint Q₂.E P_sub.E := disjoint_of_subset_left hQ₂s.2 hEC.symm
  have hE_01 : Disjoint P_sub.E Q₁.E := disjoint_of_subset_right hQ₁s.2 hEC
  have hv_Pi : v ∈ (P i).V := hP_sub_Pi.1 (by rw [walkDrawing_V]; exact W_sub.start_mem_support)
  have hcirc₁ : (H.sup P_sub Q₁).IsCircuit :=
    Drawing.isCircuit_sup hP_sub_path hQ₁_path hP_sub_H hQ₁_H hvv' hV_01 hE_01
  have hcirc₂ : (H.sup P_sub Q₂).IsCircuit :=
    Drawing.isCircuit_sup hP_sub_path hQ₂_path hP_sub_H hQ₂_H hvv'
      (by rw [inter_comm, hV_20]) hE_20.symm
  have hU₁_out : (H.sup P_sub Q₁).U ⊆ Δ_out := by
    rw [Drawing.sup_U hP_sub_H hQ₁_H]
    exact union_subset (hP_sub_Pi.U_subset.trans (hP.1 i).2.1) (hQ₁s.U_subset.trans (hC.1 j).2.2)
  have hU₂_out : (H.sup P_sub Q₂).U ⊆ Δ_out := by
    rw [Drawing.sup_U hP_sub_H hQ₂_H]
    exact union_subset (hP_sub_Pi.U_subset.trans (hP.1 i).2.1) (hQ₂s.U_subset.trans (hC.1 j).2.2)
  have hreplace : ∀ (Q_k Q_other : Drawing S),
      Q_k.IsSubdrawing (C j) → Q_other.IsSubdrawing (C j) →
      Q_other.IsPathBetween v v' → Disjoint Q_k.E Q_other.E →
      (H.sup P_sub Q_k).IsCircuit → (H.sup P_sub Q_other).IsCircuit →
      GM14.discIns Δ_out (C j) ⊆ GM14.discIns Δ_out (H.sup P_sub Q_k) →
      IsDiscNest H Δ_out C_in C_out (Function.update C j (H.sup P_sub Q_k)) ∧
        (∀ m : Fin s, GM14.discIns Δ_out (C m) ⊆
          GM14.discIns Δ_out (Function.update C j (H.sup P_sub Q_k) m)) ∧
        totalDrawingEdges (Function.update C j (H.sup P_sub Q_k)) P < totalDrawingEdges C P := by
    intro Q_k Q_other hQk_s hQo_s hQo_path hQ_disjE hcirc_k hcirc_o hsub_j
    let C'_j := H.sup P_sub Q_k
    have hQk_H : Q_k.IsSubdrawing H := hQk_s.trans (hC.1 j).1
    have hQo_H : Q_other.IsSubdrawing H := hQo_s.trans (hC.1 j).1
    have hC'_H : C'_j.IsSubdrawing H := H.sup_isSubdrawing P_sub Q_k
    have hC'_U_next : C'_j.U ⊆ GM14.discIns Δ_out (C j_next) := by
      rw [Drawing.sup_U hP_sub_H hQk_H]
      refine union_subset (fun x hx => (hP_sub_in_next hx).1) ?_
      exact hQk_s.U_subset.trans (hp_j.2.2.2.2.2.trans (hC.2.2.1 hj_lt_next.le))
    have hC'_U_out : C'_j.U ⊆ Δ_out := hC'_U_next.trans hp_next.1
    have hsub_next : GM14.discIns Δ_out C'_j ⊆ GM14.discIns Δ_out (C j_next) :=
      discIns_mono hΔ_out hcirc_k hC'_U_out (hC.1 j_next).2.1 (hC.1 j_next).2.2 hC'_U_next
    obtain ⟨e₀, he₀_Qo, he₀_not_P⟩ :=
      exists_edge_not_in_paths_of_theta (fun m => (hP.1 m).1)
        (fun m => by obtain ⟨a, _, b, _, hp⟩ := (hP.1 m).2.2; exact ⟨a, b, hp⟩)
        hP.2 hvv' hP_sub_Pi hQo_H hQo_path hv_Pi hcirc_o
    have hlt_edges :=
      totalDrawingEdges_lt_of_replace_circuit (fun m => (hC.1 m).1) (fun m => (hP.1 m).1)
        hC.2.1 hP_sub_Pi hQk_s hQo_s hQ_disjE he₀_Qo he₀_not_P
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hlt_edges⟩
    · intro m
      by_cases hmj : m = j
      · subst hmj
        rw [Function.update_self]
        exact ⟨hC'_H, hcirc_k, hC'_U_out⟩
      · rw [Function.update_of_ne hmj]
        exact hC.1 m
    · intro m₁ m₂ hm₁₂
      by_cases hm₁ : m₁ = j
      · subst hm₁
        have hm₂ : m₂ ≠ m₁ := hm₁₂.symm
        rw [Function.update_self, Function.update_of_ne hm₂, H.sup_V hP_sub_H hQk_H]
        exact disjoint_union_left.mpr
          ⟨hdisj_sub_other_C m₂ hm₂, disjoint_of_subset_left hQk_s.1 (hC.2.1 hm₁₂)⟩
      · by_cases hm₂ : m₂ = j
        · subst hm₂
          rw [Function.update_of_ne hm₁, Function.update_self, H.sup_V hP_sub_H hQk_H]
          exact disjoint_union_right.mpr
            ⟨(hdisj_sub_other_C m₁ hm₁).symm, disjoint_of_subset_right hQk_s.1 (hC.2.1 hm₁₂)⟩
        · rw [Function.update_of_ne hm₁, Function.update_of_ne hm₂]
          exact hC.2.1 hm₁₂
    · intro m₁ m₂ hm₁₂
      dsimp only
      by_cases hm₁ : m₁ = j
      · subst hm₁
        rw [Function.update_self]
        by_cases hm₂ : m₂ = m₁
        · subst hm₂; rw [Function.update_self]
        · rw [Function.update_of_ne hm₂]
          have hnext_le_m₂ : j_next ≤ m₂ := by
            change m₁.val + 1 ≤ m₂.val
            have : m₁ < m₂ := lt_of_le_of_ne hm₁₂ (Ne.symm hm₂)
            exact this
          exact hsub_next.trans (hC.2.2.1 hnext_le_m₂)
      · rw [Function.update_of_ne hm₁]
        by_cases hm₂ : m₂ = j
        · subst hm₂
          rw [Function.update_self]
          exact (hC.2.2.1 hm₁₂).trans hsub_j
        · rw [Function.update_of_ne hm₂]
          exact hC.2.2.1 hm₁₂
    · intro hs'
      have h0_ne_j : (⟨0, hs'⟩ : Fin s) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hlast_ne_j : (⟨s - 1, Nat.sub_lt hs' zero_lt_one⟩ : Fin s) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne h0_ne_j, Function.update_of_ne hlast_ne_j]
      exact hC.2.2.2 hs'
    · intro m
      by_cases hmj : m = j
      · subst hmj; rw [Function.update_self]; exact hsub_j
      · rw [Function.update_of_ne hmj]
  obtain ⟨⟨sub_c₂, d_c₂, b_c₂⟩, _⟩ := GM14.discIns_spec hΔ_out hcirc₂ hU₂_out
  obtain ⟨⟨sub_c₁, d_c₁, b_c₁⟩, uniq_c₁⟩ := GM14.discIns_spec hΔ_out hcirc₁ hU₁_out
  have f_c₂ : frontier (GM14.discIns Δ_out (H.sup P_sub Q₂)) = Q₂.U ∪ P_sub.U := by
    rw [GM14.IsClosedDisc.frontier_eq_discBd hS d_c₂, b_c₂, Drawing.sup_U hP_sub_H hQ₂_H,
      union_comm]
  have f_c₁ : frontier (GM14.discIns Δ_out (H.sup P_sub Q₁)) = P_sub.U ∪ Q₁.U := by
    rw [GM14.IsClosedDisc.frontier_eq_discBd hS d_c₁, b_c₁, Drawing.sup_U hP_sub_H hQ₁_H]
  by_cases h₁ : Q₁.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₂)
  · have hCj_sub : (C j).U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₂) := by
      rw [hCj_U_eq]
      refine union_subset h₁ ?_
      have hbd_sub : Q₂.U ∪ P_sub.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₂) :=
        f_c₂ ▸ d_c₂.isCompact.isClosed.frontier_subset
      exact subset_union_left.trans hbd_sub
    have hsub_j := discIns_mono hΔ_out (hC.1 j).2.1 (hC.1 j).2.2 hcirc₂ hU₂_out hCj_sub
    exact ⟨Function.update C j (H.sup P_sub Q₂),
      hreplace Q₂ Q₁ hQ₂s hQ₁s hQ₁_path hQ_E.symm hcirc₂ hcirc₁ hsub_j⟩
  by_cases h₂ : Q₂.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₁)
  · have hCj_sub : (C j).U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₁) := by
      rw [hCj_U_eq]
      refine union_subset ?_ h₂
      have hbd_sub : P_sub.U ∪ Q₁.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₁) :=
        f_c₁ ▸ d_c₁.isCompact.isClosed.frontier_subset
      exact subset_union_right.trans hbd_sub
    have hsub_j := discIns_mono hΔ_out (hC.1 j).2.1 (hC.1 j).2.2 hcirc₁ hU₁_out hCj_sub
    exact ⟨Function.update C j (H.sup P_sub Q₁),
      hreplace Q₁ Q₂ hQ₁s hQ₂s hQ₂_path hQ_E hcirc₁ hcirc₂ hsub_j⟩
  exfalso
  obtain ⟨dU, hbdU, hneU⟩ :=
    GM14.theta_disc_union hS
      (GM14.isLine_of_isPathBetween hP_sub_path hvv')
      (GM14.isLine_of_isPathBetween hQ₁_path hvv')
      (GM14.isLine_of_isPathBetween hQ₂_path hvv')
      (by rw [GM14.U_inter_of_disjoint hP_sub_H hQ₁_H hE_01, hV_01])
      (by rw [GM14.U_inter_of_disjoint hQ₁_H hQ₂_H hQ_E, hQ_V])
      (by rw [GM14.U_inter_of_disjoint hQ₂_H hP_sub_H hE_20, hV_20])
      hp_j.2.1 d_c₂ d_c₁
      (hp_j.2.2.2.1.trans hCj_U_eq) f_c₂ f_c₁
      hnot_in h₁ h₂
  have heq := uniq_c₁ _ (union_subset hp_j.1 sub_c₂) dU (hbdU.trans b_c₁)
  exact hneU heq

/-- Property `(2)` of Graph Minors III, (4.1) (page 60):
When `0 < j.1`, `j.1 + 1 < s`, and `Drawing.inf H (C ⟨j.1 + 1, _⟩) (P i')` is a path for every `i'`,
either Move 2 applies to some `P i'` (strictly decreasing `totalDrawingEdges`), or for every
`i' : Fin r` and every `u ∈ (C j).V ∩ (P i').V`, there is a subdrawing `R ≤ P i'` which is a path
from `u` to some `a' ∈ C_in.V` with `R.U ⊆ discIns Δ_out (C j)`. -/
theorem exists_inner_subpath_or_outer_detour {s r : ℕ}
    (hS : IsClosedSurface S) {H : Drawing S} {Δ_out : Set S} (hΔ_out : IsClosedDisc Δ_out)
    {C_in C_out : Drawing S} (hbd_out : discBd Δ_out = C_out.U)
    {C : Fin s → Drawing S} {P : Fin r → Drawing S}
    (hs : 0 < s) (hC : IsDiscNest H Δ_out C_in C_out C)
    (hP : IsDiscPaths H Δ_out C_in C_out P)
    {j : Fin s} (hj0 : 0 < j.val) (hj1 : j.val + 1 < s)
    (hinf_next : ∀ i' : Fin r, IsDrawingPath (Drawing.inf H (C ⟨j.val + 1, hj1⟩) (P i'))) :
    (∃ C' : Fin s → Drawing S,
      IsDiscNest H Δ_out C_in C_out C' ∧
      (∀ m : Fin s, GM14.discIns Δ_out (C m) ⊆ GM14.discIns Δ_out (C' m)) ∧
      totalDrawingEdges C' P < totalDrawingEdges C P) ∨
    (∀ (i' : Fin r) (u : S), u ∈ (C j).V ∩ (P i').V →
      ∃ a' ∈ C_in.V, ∃ R : Drawing S,
        R.IsSubdrawing (P i') ∧ R.IsPathBetween u a' ∧ R.U ⊆ GM14.discIns Δ_out (C j)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hno_C', i', u, ⟨huC, huP⟩, hno_R⟩ := hnot
  obtain ⟨hPi'_H, _, a', ha', b', hb', hPi'_path⟩ := hP.1 i'
  have hPi'_symm : (P i').IsPathBetween b' a' := Drawing.IsPathBetween.symm hPi'_path
  obtain ⟨W₀, hW₀s, hVP, hEP⟩ := hPi'_symm
  obtain ⟨W, hsW, heW⟩ := hPi'_H.exists_walk_up W₀
  have hWs : W.IsSimple := by change W.support.Nodup; rw [hsW]; exact hW₀s
  have hPi'_eq : P i' = walkDrawing H W := by
    apply Drawing.ext_of_V_E
    · rw [hVP, walkDrawing_V, hsW]
    · rw [hEP, walkDrawing_E, heW]
  have hu_supp : u ∈ W.support := by
    rw [hVP, mem_ofPred_eq, ← hsW] at huP
    exact huP
  obtain ⟨W_pre, W_suf, hW_split⟩ := W.exists_append_of_mem hu_supp
  have hsp := isSimple_of_append (hW_split ▸ hWs)
  have hp_j := hC.disc_props hS hΔ_out j
  have h0_lt_j : (⟨0, hs⟩ : Fin s) < j := hj0
  have hp_0 := hC.disc_props hS hΔ_out ⟨0, hs⟩
  have ha'_0 : a' ∈ (C ⟨0, hs⟩).U := (hC.2.2.2 hs).1.symm ▸ C_in.V_subset_U ha'
  have ha'_in_j : a' ∈ GM14.discIns Δ_out (C j) \ (C j).U :=
    (hC.discIns_subset_diff hS hΔ_out h0_lt_j).2 (hp_0.2.2.2.2.2 ha'_0)
  rcases walk_subset_disc_or_exists_outer_detour (hC.1 j).1 hp_j.2.2.2.2.1 hp_j.2.2.2.1
      W_suf hsp.2 huC ha'_in_j with hsub_in |
    ⟨v, hvC, v', hv'C, hvv', W_pre', W_sub, W_post, hWsuf_eq, hVC, hEC, hnot_in⟩
  · let R := walkDrawing H W_suf
    have hR_sub : R.IsSubdrawing (P i') := by
      rw [hPi'_eq, hW_split]
      refine ⟨fun x hx => ?_, fun e he => ?_⟩
      · rw [walkDrawing_V, mem_ofPred_eq] at hx ⊢
        rw [GraphWalk.mem_support_append]
        exact Or.inr hx
      · rw [walkDrawing_E, mem_ofPred_eq] at he ⊢
        rw [GraphWalk.edges_append, List.mem_append]
        exact Or.inr he
    exact hno_R a' ha' R hR_sub (walkDrawing_isPathBetween H hsp.2) hsub_in
  · have hW_eq : W = (W_pre.append W_pre').append (W_sub.append W_post) := by
      rw [GraphWalk.append_assoc, ← hWsuf_eq, ← hW_split]
    obtain ⟨C', hC', hmono, hlt⟩ :=
      move2_outer_detour hS hΔ_out hbd_out hs hC hP hj0 hj1 (hinf_next i') hb' hWs hPi'_eq
        hvC hv'C hvv' hW_eq hVC hEC hnot_in
    exact not_lt_of_ge (hno_C' C' hC' hmono) hlt

theorem walkDrawing_reverse (H : Drawing S) {a b : S} (W : GraphWalk H.toGraph a b) :
    walkDrawing H W.reverse = walkDrawing H W := by
  apply Drawing.ext_of_V_E
  · rw [walkDrawing_V, walkDrawing_V]; ext x; simp [GraphWalk.support_reverse]
  · rw [walkDrawing_E, walkDrawing_E]; ext e; simp [GraphWalk.edges_reverse]

private theorem walk_append_nil {α β : Type*} {G : Graph α β} {u v : α}
    (W : GraphWalk G u v) (hv : v ∈ V(G)) : W.append (.nil hv) = W := by
  induction W with
  | nil _ => rfl
  | cons h r ih => exact congrArg (GraphWalk.cons h) (ih hv)

private theorem walk_append_assoc {α β : Type*} {G : Graph α β} {u v w z : α}
    (W₁ : GraphWalk G u v) (W₂ : GraphWalk G v w) (W₃ : GraphWalk G w z) :
    (W₁.append W₂).append W₃ = W₁.append (W₂.append W₃) := by
  induction W₁ with
  | nil _ => rfl
  | cons h r ih => exact congrArg (GraphWalk.cons h) (ih W₂)

private theorem walk_reverse_append {α β : Type*} {G : Graph α β} {u v w : α}
    (W₁ : GraphWalk G u v) (W₂ : GraphWalk G v w) :
    (W₁.append W₂).reverse = W₂.reverse.append W₁.reverse := by
  induction W₁ with
  | nil hv => exact (walk_append_nil W₂.reverse hv).symm
  | cons h r ih =>
    change (r.append W₂).reverse.append (.cons h.symm (.nil h.left_mem)) =
      W₂.reverse.append (r.reverse.append (.cons h.symm (.nil h.left_mem)))
    rw [ih, walk_append_assoc]

private theorem not_arc_subset_chord_discIns (hS : IsClosedSurface S)
    {H C Q₁ Q₂ P_sub : Drawing S} {Δ_out : Set S} (hΔ_out : IsClosedDisc Δ_out)
    {v v' : S} (hvv' : v ≠ v')
    (hCH : C.IsSubdrawing H) (hC : C.IsCircuit) (hCU : C.U ⊆ Δ_out)
    (hQ₂_H : Q₂.IsSubdrawing H)
    (hCj_U : C.U = Q₁.U ∪ Q₂.U)
    (hP_sub_H : P_sub.IsSubdrawing H) (hP_sub_path : P_sub.IsPathBetween v v')
    (hVC : P_sub.V ∩ C.V = {v, v'}) (hEC : Disjoint P_sub.E C.E)
    (hcirc₂ : (H.sup P_sub Q₂).IsCircuit)
    (hU₂_in : (H.sup P_sub Q₂).U ⊆ GM14.discIns Δ_out C) :
    ¬ Q₁.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₂) := by
  intro hQ₁_in
  obtain ⟨⟨hD₀_out, hD₀_disc, hD₀_bd⟩, _⟩ := GM14.discIns_spec hΔ_out hC hCU
  have hU₂_out : (H.sup P_sub Q₂).U ⊆ Δ_out := hU₂_in.trans hD₀_out
  obtain ⟨⟨_, hD₁_disc, hD₁_bd⟩, _⟩ := GM14.discIns_spec hΔ_out hcirc₂ hU₂_out
  have hf₀ : frontier (GM14.discIns Δ_out C) = C.U :=
    (GM14.IsClosedDisc.frontier_eq_discBd hS hD₀_disc).trans hD₀_bd
  have hf₁ : frontier (GM14.discIns Δ_out (H.sup P_sub Q₂)) = P_sub.U ∪ Q₂.U := by
    rw [GM14.IsClosedDisc.frontier_eq_discBd hS hD₁_disc, hD₁_bd, Drawing.sup_U hP_sub_H hQ₂_H]
  have hQ₂_in : Q₂.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₂) :=
    subset_union_right.trans (hf₁ ▸ hD₁_disc.isCompact.isClosed.frontier_subset)
  have hCU_in : C.U ⊆ GM14.discIns Δ_out (H.sup P_sub Q₂) :=
    hCj_U ▸ union_subset hQ₁_in hQ₂_in
  have hD₀_le_D₁ := discIns_mono hΔ_out hC hCU hcirc₂ hU₂_out hCU_in
  have hD₁_le_D₀ := discIns_mono hΔ_out hcirc₂ hU₂_out hC hCU hU₂_in
  have hD_eq : GM14.discIns Δ_out (H.sup P_sub Q₂) = GM14.discIns Δ_out C :=
    Subset.antisymm hD₁_le_D₀ hD₀_le_D₁
  have hP_sub_CU : P_sub.U ⊆ C.U := by
    have : P_sub.U ⊆ frontier (GM14.discIns Δ_out (H.sup P_sub Q₂)) :=
      hf₁.symm ▸ subset_union_left
    rwa [hD_eq, hf₀] at this
  have hU_inter : P_sub.U ∩ C.U = {v, v'} := by
    rw [GM14.U_inter_of_disjoint hP_sub_H hCH hEC, hVC]
  obtain ⟨φ, hφ0, hφ1⟩ := GM14.isLine_of_isPathBetween hP_sub_path hvv'
  let t_mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hx_in : (φ t_mid).val ∈ P_sub.U ∩ C.U := ⟨(φ t_mid).property, hP_sub_CU (φ t_mid).property⟩
  rw [hU_inter] at hx_in
  rcases hx_in with h_eq | h_eq
  · have ht : t_mid = 0 := φ.injective (Subtype.ext (h_eq.trans hφ0.symm))
    exact absurd (congrArg Subtype.val ht) (by norm_num [t_mid])
  · have ht : t_mid = 1 := φ.injective (Subtype.ext (h_eq.trans hφ1.symm))
    exact absurd (congrArg Subtype.val ht) (by norm_num [t_mid])

/-- **Combined Move 2 / Move 3 step (GM03 (4.1) paragraphs 4–6, pages 60–61)**:
When `0 < j.1`, `j.1 + 1 < s`, `Drawing.inf H (C 0) (P i')` and `Drawing.inf H (C ⟨j.1 + 1, _⟩) (P
i')`
are paths for all `i'`, and `Drawing.inf H (C j) (P i)` is not a path, either Move 2 replaces `C j`
or Move 3 reroutes `P i`, strictly decreasing `totalDrawingEdges`. -/
theorem move2_or_move3_step {s r : ℕ}
    (hS : IsClosedSurface S) {H : Drawing S} {Δ_out : Set S} (hΔ_out : IsClosedDisc Δ_out)
    {C_in C_out : Drawing S} (hbd_out : discBd Δ_out = C_out.U)
    {C : Fin s → Drawing S} {P : Fin r → Drawing S}
    (hs : 0 < s) (hC : IsDiscNest H Δ_out C_in C_out C)
    (hP : IsDiscPaths H Δ_out C_in C_out P)
    {j : Fin s} (hj0 : 0 < j.val) (hj1 : j.val + 1 < s)
    (hinf_in : ∀ i' : Fin r, IsDrawingPath (Drawing.inf H (C ⟨0, hs⟩) (P i')))
    (hinf_next : ∀ i' : Fin r, IsDrawingPath (Drawing.inf H (C ⟨j.val + 1, hj1⟩) (P i')))
    {i : Fin r} (hnot_path : ¬ IsDrawingPath (Drawing.inf H (C j) (P i))) :
    ∃ (C' : Fin s → Drawing S) (P' : Fin r → Drawing S),
      IsDiscNest H Δ_out C_in C_out C' ∧
      (∀ m : Fin s, GM14.discIns Δ_out (C m) ⊆ GM14.discIns Δ_out (C' m)) ∧
      IsDiscPaths H Δ_out C_in C_out P' ∧
      totalDrawingEdges C' P' < totalDrawingEdges C P := by
  rcases exists_inner_subpath_or_outer_detour hS hΔ_out hbd_out hs hC hP hj0 hj1 hinf_next with
    ⟨C', hC', hmono, hlt⟩ | hno_outer
  · exact ⟨C', P, hC', hmono, hP, hlt⟩
  obtain ⟨hPi_H, hPi_U, a_i, ha_i, b_i, hb_i, hPi_path⟩ := hP.1 i
  have hp_j := hC.disc_props hS hΔ_out j
  have hp_0 := hC.disc_props hS hΔ_out ⟨0, hs⟩
  let m_last : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
  have h0_lt_j : (⟨0, hs⟩ : Fin s) < j := hj0
  have hj_lt_last : j < m_last := by change j.val < s - 1; omega
  have ha_0 : a_i ∈ (C ⟨0, hs⟩).U := (hC.2.2.2 hs).1.symm ▸ C_in.V_subset_U ha_i
  have ha_in_j : a_i ∈ GM14.discIns Δ_out (C j) \ (C j).U :=
    (hC.discIns_subset_diff hS hΔ_out h0_lt_j).2 (hp_0.2.2.2.2.2 ha_0)
  have hb_last : b_i ∈ (C m_last).U := (hC.2.2.2 hs).2.symm ▸ C_out.V_subset_U hb_i
  have hb_not_j : b_i ∉ GM14.discIns Δ_out (C j) :=
    fun hb_in => disjoint_left.mp (hC.discIns_subset_diff hS hΔ_out hj_lt_last).1 hb_in hb_last
  have hne_V : ((C j).V ∩ (P i).V).Nonempty := by
    have ha_Pi : a_i ∈ (P i).U := (P i).V_subset_U
      (by obtain ⟨W₀, _, hV₀, _⟩ := hPi_path; rw [hV₀]; exact W₀.start_mem_support)
    have hb_Pi : b_i ∈ (P i).U := (P i).V_subset_U
      (by obtain ⟨W₀, _, hV₀, _⟩ := hPi_path; rw [hV₀]; exact W₀.end_mem_support)
    have hne_U : ((Drawing.inf H (C j) (P i)).U).Nonempty := by
      rw [Drawing.inf_U (hC.1 j).1 hPi_H, inter_comm]
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
        ← hp_j.2.2.2.1] at h_empty
      rcases GM14.subset_or_disjoint_of_frontier hp_j.2.2.2.2.1
          (Drawing.IsPathBetween.isPreconnected_U hPi_path) h_empty with hsub | hdis
      · exact hb_not_j (hsub hb_Pi)
      · exact disjoint_left.mp hdis ha_Pi ha_in_j.1
    obtain ⟨x, hx⟩ := hne_U
    rcases hx with hxV | ⟨_, ⟨e, rfl⟩, _, ⟨he, rfl⟩, _⟩
    · change x ∈ (Drawing.inf H (C j) (P i)).V at hxV
      rw [Drawing.inf_V (hC.1 j).1 hPi_H] at hxV
      exact ⟨x, hxV⟩
    · obtain ⟨u, w, hlu⟩ := (H.toGraph.edge_mem_iff_exists_isLink e).mp he.2
      exact ⟨u, (((hC.1 j).1.isLink_iff he.1.1).mpr hlu).2.1,
        ((hPi_H.isLink_iff he.1.2).mpr hlu).2.1⟩
  rcases path_inf_isPath_or_exists_detour (hC.1 j).1 hPi_H hPi_path hne_V with
    hpath | ⟨v, ⟨hvC, hvP⟩, v', ⟨hv'C, hv'P⟩, hvv', W₁, W_sub, W₂, hWs, hPi_eq, hVC, hEC,
      e₁, he₁_sub, w₁, hl₁⟩
  · exact (hnot_path hpath).elim
  let P_sub := walkDrawing H W_sub
  by_cases hP_sub_in_j : P_sub.U ⊆ GM14.discIns Δ_out (C j)
  · have hsp1 := isSimple_of_append hWs
    have hsp2 := isSimple_of_append hsp1.2
    have hP_sub_path : P_sub.IsPathBetween v v' := walkDrawing_isPathBetween H hsp2.1
    have hP_sub_H : P_sub.IsSubdrawing H := walkDrawing_isSubdrawing H W_sub
    have hP_sub_Pi : P_sub.IsSubdrawing (P i) := by
      rw [hPi_eq]
      refine ⟨fun x hx => ?_, fun e he => ?_⟩
      · rw [walkDrawing_V, mem_ofPred_eq] at hx ⊢
        rw [GraphWalk.mem_support_append, GraphWalk.mem_support_append]
        exact Or.inr (Or.inl hx)
      · rw [walkDrawing_E, mem_ofPred_eq] at he ⊢
        rw [GraphWalk.edges_append, GraphWalk.edges_append, List.mem_append, List.mem_append]
        exact Or.inr (Or.inl he)
    have hmeet_0 : ((walkDrawing H W₁).U ∩ (C ⟨0, hs⟩).U).Nonempty :=
      ⟨a_i, (walkDrawing H W₁).V_subset_U (by rw [walkDrawing_V]; exact W₁.start_mem_support), ha_0⟩
    have hv_not_0 : v ∉ (C ⟨0, hs⟩).U :=
      disjoint_right.mp (hC.disjoint_U h0_lt_j.ne).2 ((C j).V_subset_U hvC)
    have hdisj_rest_0 : Disjoint (walkDrawing H (W_sub.append W₂)).U (C ⟨0, hs⟩).U :=
      disjoint_tail_of_inf_isPath (hC.1 ⟨0, hs⟩).1 W₁ (W_sub.append W₂) hWs
        (hPi_eq ▸ hinf_in i) hmeet_0 hv_not_0
    have hdisj_sub_Cin : Disjoint P_sub.U C_in.U := by
      rw [← (hC.2.2.2 hs).1]
      refine disjoint_of_subset_left ?_ hdisj_rest_0
      rw [walkDrawing_append_U]
      exact subset_union_left
    obtain ⟨Q₁, Q₂, hQ₁_path, hQ₂_path, hQ₁s, hQ₂s, _, _, hQ_V, hQ_E, hQ_sup⟩ :=
      (hC.1 j).2.1.exists_two_paths hvC hv'C hvv'
    have hQ₁_H : Q₁.IsSubdrawing H := hQ₁s.trans (hC.1 j).1
    have hQ₂_H : Q₂.IsSubdrawing H := hQ₂s.trans (hC.1 j).1
    have hCj_U_eq : (C j).U = Q₁.U ∪ Q₂.U := by
      rw [← hQ_sup, Drawing.sup_U hQ₁s hQ₂s]
    have hV_20 : Q₂.V ∩ P_sub.V = {v, v'} := by
      apply subset_antisymm
      · intro x ⟨hx₂, hx₀⟩
        have : x ∈ P_sub.V ∩ (C j).V := ⟨hx₀, hQ₂s.1 hx₂⟩
        rwa [hVC] at this
      · rintro x (rfl | rfl)
        · exact ⟨by obtain ⟨W₀, _, hV₀, _⟩ := hQ₂_path; rw [hV₀]; exact W₀.start_mem_support,
            by rw [walkDrawing_V]; exact W_sub.start_mem_support⟩
        · exact ⟨by obtain ⟨W₀, _, hV₀, _⟩ := hQ₂_path; rw [hV₀]; exact W₀.end_mem_support,
            by rw [walkDrawing_V]; exact W_sub.end_mem_support⟩
    have hV_01 : P_sub.V ∩ Q₁.V = {v, v'} := by
      apply subset_antisymm
      · intro x ⟨hx₀, hx₁⟩
        have : x ∈ P_sub.V ∩ (C j).V := ⟨hx₀, hQ₁s.1 hx₁⟩
        rwa [hVC] at this
      · rintro x (rfl | rfl)
        · exact ⟨by rw [walkDrawing_V]; exact W_sub.start_mem_support,
            by obtain ⟨W₀, _, hV₀, _⟩ := hQ₁_path; rw [hV₀]; exact W₀.start_mem_support⟩
        · exact ⟨by rw [walkDrawing_V]; exact W_sub.end_mem_support,
            by obtain ⟨W₀, _, hV₀, _⟩ := hQ₁_path; rw [hV₀]; exact W₀.end_mem_support⟩
    have hE_20 : Disjoint Q₂.E P_sub.E := disjoint_of_subset_left hQ₂s.2 hEC.symm
    have hE_01 : Disjoint P_sub.E Q₁.E := disjoint_of_subset_right hQ₁s.2 hEC
    have hcirc₁ : (H.sup P_sub Q₁).IsCircuit :=
      Drawing.isCircuit_sup hP_sub_path hQ₁_path hP_sub_H hQ₁_H hvv' hV_01 hE_01
    have hcirc₂ : (H.sup P_sub Q₂).IsCircuit :=
      Drawing.isCircuit_sup hP_sub_path hQ₂_path hP_sub_H hQ₂_H hvv'
        (by rw [inter_comm, hV_20]) hE_20.symm
    have hU₁_in_j : (H.sup P_sub Q₁).U ⊆ GM14.discIns Δ_out (C j) := by
      rw [Drawing.sup_U hP_sub_H hQ₁_H]
      exact union_subset hP_sub_in_j (hQ₁s.U_subset.trans hp_j.2.2.2.2.2)
    have hU₂_in_j : (H.sup P_sub Q₂).U ⊆ GM14.discIns Δ_out (C j) := by
      rw [Drawing.sup_U hP_sub_H hQ₂_H]
      exact union_subset hP_sub_in_j (hQ₂s.U_subset.trans hp_j.2.2.2.2.2)
    let D₁ := GM14.discIns Δ_out (H.sup P_sub Q₂)
    let D₂ := GM14.discIns Δ_out (H.sup P_sub Q₁)
    let D₀ := GM14.discIns Δ_out (C j)
    have hU₁_out : (H.sup P_sub Q₁).U ⊆ Δ_out := hU₁_in_j.trans hp_j.1
    have hU₂_out : (H.sup P_sub Q₂).U ⊆ Δ_out := hU₂_in_j.trans hp_j.1
    obtain ⟨⟨sub_D₁, d_D₁, b_D₁⟩, _⟩ := GM14.discIns_spec hΔ_out hcirc₂ hU₂_out
    obtain ⟨⟨sub_D₂, d_D₂, b_D₂⟩, _⟩ := GM14.discIns_spec hΔ_out hcirc₁ hU₁_out
    obtain ⟨_, uniq_D₀⟩ := GM14.discIns_spec hΔ_out (hC.1 j).2.1 (hC.1 j).2.2
    have f_D₁ : frontier D₁ = Q₂.U ∪ P_sub.U := by
      rw [GM14.IsClosedDisc.frontier_eq_discBd hS d_D₁, b_D₁, Drawing.sup_U hP_sub_H hQ₂_H,
        union_comm]
    have f_D₂ : frontier D₂ = P_sub.U ∪ Q₁.U := by
      rw [GM14.IsClosedDisc.frontier_eq_discBd hS d_D₂, b_D₂, Drawing.sup_U hP_sub_H hQ₁_H]
    have hnot_Q₁_D₁ : ¬ Q₁.U ⊆ D₁ :=
      not_arc_subset_chord_discIns hS hΔ_out hvv' (hC.1 j).1 (hC.1 j).2.1 (hC.1 j).2.2
        hQ₂_H hCj_U_eq hP_sub_H hP_sub_path hVC hEC hcirc₂ hU₂_in_j
    have hnot_Q₂_D₂ : ¬ Q₂.U ⊆ D₂ :=
      not_arc_subset_chord_discIns hS hΔ_out hvv' (hC.1 j).1 (hC.1 j).2.1 (hC.1 j).2.2
        hQ₁_H (by rw [hCj_U_eq, union_comm]) hP_sub_H hP_sub_path hVC hEC hcirc₁ hU₁_in_j
    obtain ⟨dU, hbdU, hcap_D, out_Q₁, out_Q₂⟩ :=
      theta_inner_chord_split hS
        (GM14.isLine_of_isPathBetween hQ₁_path hvv')
        (GM14.isLine_of_isPathBetween hQ₂_path hvv')
        (GM14.isLine_of_isPathBetween hP_sub_path hvv')
        (by rw [GM14.U_inter_of_disjoint hQ₁_H hQ₂_H hQ_E, hQ_V])
        (by rw [GM14.U_inter_of_disjoint hQ₂_H hP_sub_H hE_20, hV_20])
        (by rw [GM14.U_inter_of_disjoint hP_sub_H hQ₁_H hE_01, hV_01])
        d_D₁ d_D₂ hp_j.2.1
        f_D₁ f_D₂ (hp_j.2.2.2.1.trans hCj_U_eq)
        hnot_Q₁_D₁ hnot_Q₂_D₂
    have hD_union : D₁ ∪ D₂ = D₀ :=
      uniq_D₀ (D₁ ∪ D₂) (union_subset sub_D₁ sub_D₂) dU (hbdU.trans hp_j.2.2.1)
    have hCin_sub_D₀ : C_in.U ⊆ D₁ ∪ D₂ := by
      rw [hD_union, ← (hC.2.2.2 hs).1]
      exact hp_0.2.2.2.2.2.trans (hC.2.2.1 h0_lt_j.le)
    have hCin_pre : IsPreconnected C_in.U := by
      rw [← (hC.2.2.2 hs).1]
      obtain ⟨φ⟩ := GM14.isOArc_of_isCircuit (hC.1 ⟨0, hs⟩).2.1
      have h_eq : (C ⟨0, hs⟩).U = range (Subtype.val ∘ φ) := by
        ext x; constructor
        · intro hx; exact ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩
        · rintro ⟨t, rfl⟩; exact (φ t).property
      rw [h_eq]
      exact isPreconnected_range (continuous_subtypeVal.comp φ.continuous)
    have hCin_side : C_in.U ⊆ D₁ ∨ C_in.U ⊆ D₂ := by
      by_contra hnot_side
      rw [not_or, Set.not_subset, Set.not_subset] at hnot_side
      obtain ⟨⟨x₁, hx₁_in, hx₁_not₁⟩, ⟨x₂, hx₂_in, hx₂_not₂⟩⟩ := hnot_side
      have hx₁_D₂ : x₁ ∈ D₂ := (hCin_sub_D₀ hx₁_in).resolve_left hx₁_not₁
      have hx₂_D₁ : x₂ ∈ D₁ := (hCin_sub_D₀ hx₂_in).resolve_right hx₂_not₂
      obtain ⟨z, hz_in, hz_D₁, hz_D₂⟩ :=
        isPreconnected_closed_iff.mp hCin_pre D₁ D₂ d_D₁.isCompact.isClosed d_D₂.isCompact.isClosed
          hCin_sub_D₀ ⟨x₂, hx₂_in, hx₂_D₁⟩ ⟨x₁, hx₁_in, hx₁_D₂⟩
      have hz_P : z ∈ P_sub.U := by
        rw [← hcap_D]
        exact ⟨hz_D₁, hz_D₂⟩
      exact disjoint_left.mp hdisj_sub_Cin hz_P hz_in
    have hreroute : ∀ (Q_k : Drawing S) (D_in D_other : Set S),
        Q_k.IsSubdrawing (C j) → Q_k.IsPathBetween v v' →
        IsClosed D_in → IsClosed D_other → D_in ∪ D_other = D₀ → D_in ∩ D_other = P_sub.U →
        C_in.U ⊆ D_in → Disjoint (Q_k.U \ {v, v'}) D_in →
        ∃ P' : Fin r → Drawing S,
          IsDiscPaths H Δ_out C_in C_out P' ∧ totalDrawingEdges C P' < totalDrawingEdges C P := by
      intro Q_k D_in D_other hQk_s hQk_path hcl_in hcl_other hU_D hI_D hCin_in hout_Qk
      have hQk_H : Q_k.IsSubdrawing H := hQk_s.trans (hC.1 j).1
      have hQk_disj_other : ∀ i' : Fin r, i' ≠ i → Disjoint Q_k.V (P i').V := by
        intro i' hi'
        refine disjoint_left.mpr fun u hu_Qk hu_Pi' => ?_
        obtain ⟨a', ha', R, hR_sub, hR_path, hR_D₀⟩ :=
          hno_outer i' u ⟨hQk_s.1 hu_Qk, hu_Pi'⟩
        have hR_H : R.IsSubdrawing H := hR_sub.trans (hP.1 i').1
        have hdisj_Pi'_Pi : Disjoint (P i').U (P i).U := by
          have hE_disj := disjoint_E_of_disjoint_V (hP.1 i').1 hPi_H (hP.2 hi')
          rw [Set.disjoint_iff_inter_eq_empty,
            GM14.U_inter_of_disjoint (hP.1 i').1 hPi_H hE_disj, ← Set.disjoint_iff_inter_eq_empty]
          exact hP.2 hi'
        have hdisj_R_sub : Disjoint R.U P_sub.U :=
          disjoint_of_subset hR_sub.U_subset hP_sub_Pi.U_subset hdisj_Pi'_Pi
        have hR_union : R.U ⊆ D_in ∪ D_other := hU_D.symm ▸ hR_D₀
        have ha'_R : a' ∈ R.U := R.V_subset_U
          (by obtain ⟨W₀, _, hV₀, _⟩ := hR_path; rw [hV₀]; exact W₀.end_mem_support)
        have hu_R : u ∈ R.U := R.V_subset_U
          (by obtain ⟨W₀, _, hV₀, _⟩ := hR_path; rw [hV₀]; exact W₀.start_mem_support)
        have ha'_Din : a' ∈ D_in := hCin_in (C_in.V_subset_U ha')
        have hu_Din : u ∈ D_in := by
          by_contra hu_not_in
          have hu_other : u ∈ D_other := (hR_union hu_R).resolve_left hu_not_in
          obtain ⟨z, hz_R, hz_in, hz_other⟩ :=
            isPreconnected_closed_iff.mp (Drawing.IsPathBetween.isPreconnected_U hR_path)
              D_in D_other hcl_in hcl_other hR_union ⟨a', ha'_R, ha'_Din⟩ ⟨u, hu_R, hu_other⟩
          have hz_P : z ∈ P_sub.U := by rw [← hI_D]; exact ⟨hz_in, hz_other⟩
          exact disjoint_left.mp hdisj_R_sub hz_R hz_P
        have hu_not_vv' : u ∉ ({v, v'} : Set S) := by
          rintro (rfl | rfl)
          · exact disjoint_left.mp (hP.2 hi') hu_Pi' hvP
          · exact disjoint_left.mp (hP.2 hi') hu_Pi' hv'P
        exact disjoint_left.mp hout_Qk ⟨Q_k.V_subset_U hu_Qk, hu_not_vv'⟩ hu_Din
      obtain ⟨P'_i, hP'_H, hP'_path, hP'_V, hP'_E⟩ :=
        reroute_drawing_path hWs hPi_eq hQk_H hQk_path
      have he₁_not_C : ∀ m : Fin s, e₁ ∉ (C m).E := by
        intro m hem
        by_cases hmj : m = j
        · exact disjoint_left.mp hEC he₁_sub (hmj ▸ hem)
        · have hlm : (C m).toGraph.IsLink e₁ v w₁ := ((hC.1 m).1.isLink_iff hem).mpr hl₁
          exact disjoint_left.mp (hC.2.1 hmj) hlm.2.1 hvC
      obtain ⟨hdisj_P', hlt_edges⟩ :=
        totalDrawingEdges_lt_of_reroute_path (fun m => (hC.1 m).1) (fun m => (hP.1 m).1)
          hP.2 hP_sub_Pi hQk_s hP'_V hP'_E hQk_disj_other he₁_sub he₁_not_C
      have hP'_U : P'_i.U ⊆ Δ_out := by
        intro x hx
        rw [P'_i.U_eq, mem_union, mem_iUnion₂] at hx
        rcases hx with hxV | ⟨e, he, hxe⟩
        · rcases hP'_V hxV with hx_Pi | hx_Qk
          · exact hPi_U ((P i).V_subset_U hx_Pi)
          · exact (hC.1 j).2.2 ((C j).V_subset_U (hQk_s.1 hx_Qk))
        · rcases hP'_E he with ⟨he_Pi, _⟩ | he_Qk
          · exact hPi_U ((P i).closure_subset_U he_Pi hxe)
          · exact (hC.1 j).2.2 ((C j).closure_subset_U (hQk_s.2 he_Qk) hxe)
      refine ⟨Function.update P i P'_i, ⟨fun k => ?_, hdisj_P'⟩, hlt_edges⟩
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        exact ⟨hP'_H, hP'_U, a_i, ha_i, b_i, hb_i, hP'_path⟩
      · rw [Function.update_of_ne hki]
        exact hP.1 k
    rcases hCin_side with hCin_1 | hCin_2
    · obtain ⟨P', hP', hlt⟩ :=
        hreroute Q₁ D₁ D₂ hQ₁s hQ₁_path d_D₁.isCompact.isClosed d_D₂.isCompact.isClosed
          hD_union hcap_D hCin_1 out_Q₁
      exact ⟨C, P', hC, fun _ => Subset.rfl, hP', hlt⟩
    · obtain ⟨P', hP', hlt⟩ :=
        hreroute Q₂ D₂ D₁ hQ₂s hQ₂_path d_D₂.isCompact.isClosed d_D₁.isCompact.isClosed
          (by rw [union_comm, hD_union]) (by rw [inter_comm, hcap_D]) hCin_2 out_Q₂
      exact ⟨C, P', hC, fun _ => Subset.rfl, hP', hlt⟩
  · let W := W₁.append (W_sub.append W₂)
    let W_rev := W₂.reverse.append (W_sub.reverse.append W₁.reverse)
    have hW_rev_eq : W.reverse = W_rev := by
      simp only [W, W_rev, walk_reverse_append, walk_append_assoc]
    have hW_rev_s : W_rev.IsSimple := hW_rev_eq ▸ hWs.reverse
    have hPi_rev_eq : P i = walkDrawing H W_rev := by
      rw [← hW_rev_eq, walkDrawing_reverse, ← hPi_eq]
    have hVC_rev : (walkDrawing H W_sub.reverse).V ∩ (C j).V = {v', v} := by
      rw [walkDrawing_reverse, hVC, Set.pair_comm]
    have hEC_rev : Disjoint (walkDrawing H W_sub.reverse).E (C j).E := by
      rw [walkDrawing_reverse]
      exact hEC
    have hnot_in_rev : ¬ (walkDrawing H W_sub.reverse).U ⊆ GM14.discIns Δ_out (C j) := by
      rw [walkDrawing_reverse]
      exact hP_sub_in_j
    obtain ⟨C', hC', hmono, hlt⟩ :=
      move2_outer_detour hS hΔ_out hbd_out hs hC hP hj0 hj1 (hinf_next i) hb_i hW_rev_s
        hPi_rev_eq hv'C hvC hvv'.symm rfl hVC_rev hEC_rev hnot_in_rev
    exact ⟨C', P, hC', hmono, hP, hlt⟩

/-- Monotonicity refinement of `planar_nest_uncrossing`: uncrossing only enlarges the closed discs
`discIns Δ_out (C j)` bounded by the circuits of the nest. -/
theorem planar_nest_uncrossing_mono {s r : ℕ} (hS : IsClosedSurface S)
    {H : Drawing S} {Δ_out : Set S} (hΔ_out : IsClosedDisc Δ_out)
    {C_in C_out : Drawing S} (hbd_out : discBd Δ_out = C_out.U)
    (C₀ : Fin s → Drawing S) (hC₀ : IsDiscNest H Δ_out C_in C_out C₀)
    (hex_P : ∃ P₀ : Fin r → Drawing S, IsDiscPaths H Δ_out C_in C_out P₀) :
    ∃ (C : Fin s → Drawing S) (P : Fin r → Drawing S),
      IsDiscNest H Δ_out C_in C_out C ∧
      (∀ j : Fin s, GM14.discIns Δ_out (C₀ j) ⊆ GM14.discIns Δ_out (C j)) ∧
      IsDiscPaths H Δ_out C_in C_out P ∧
      ∀ (j : Fin s) (i : Fin r), IsDrawingPath (Drawing.inf H (C j) (P i)) := by
  classical
  obtain ⟨P₀, hP₀⟩ := hex_P
  obtain ⟨C, P, ⟨hC, hmono, hP⟩, hmin⟩ :=
    exists_min_totalDrawingEdges
      (fun C P => IsDiscNest H Δ_out C_in C_out C ∧
        (∀ j : Fin s, GM14.discIns Δ_out (C₀ j) ⊆ GM14.discIns Δ_out (C j)) ∧
        IsDiscPaths H Δ_out C_in C_out P)
      ⟨C₀, P₀, hC₀, fun _ => Subset.rfl, hP₀⟩
  refine ⟨C, P, hC, hmono, hP, ?_⟩
  by_contra hnot_all
  push Not at hnot_all
  obtain ⟨j_bad, i_bad, hbad⟩ := hnot_all
  have hs : 0 < s := Nat.zero_lt_of_lt j_bad.isLt
  by_cases h_end : ∃ i : Fin r,
      ¬ IsDrawingPath (Drawing.inf H (C ⟨0, hs⟩) (P i)) ∨
      ¬ IsDrawingPath (Drawing.inf H (C ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) (P i))
  · obtain ⟨i, hi⟩ := h_end
    obtain ⟨P', hP', hlt⟩ := move1_step hs hC hP hi
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hmin C P' ⟨hC, hmono, hP'⟩))
  · push Not at h_end
    have hex_k : ∃ k : ℕ, ∃ (hk : k < s) (i : Fin r),
        ¬ IsDrawingPath (Drawing.inf H (C ⟨s - 1 - k, by omega⟩) (P i)) := by
      refine ⟨s - 1 - j_bad.val, by omega, i_bad, ?_⟩
      have hj_eq : (⟨s - 1 - (s - 1 - j_bad.val), by omega⟩ : Fin s) = j_bad :=
        Fin.ext (by dsimp; omega)
      rwa [hj_eq]
    let k₀ := Nat.find hex_k
    obtain ⟨hk₀, i₀, hi₀⟩ := Nat.find_spec hex_k
    let j₀ : Fin s := ⟨s - 1 - k₀, by omega⟩
    have hj₀_val : j₀.val = s - 1 - k₀ := rfl
    have hi₀' : ¬ IsDrawingPath (Drawing.inf H (C j₀) (P i₀)) := hi₀
    have hj₀_0 : 0 < j₀.val := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have hj_eq : j₀ = ⟨0, hs⟩ := Fin.ext h0
      exact (hj_eq ▸ hi₀') (h_end i₀).1
    have hj₀_1 : j₀.val + 1 < s := by
      have hne : j₀.val ≠ s - 1 := fun hlast => by
        have hj_eq : j₀ = ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ := Fin.ext hlast
        exact (hj_eq ▸ hi₀') (h_end i₀).2
      omega
    have hinf_next : ∀ i' : Fin r,
        IsDrawingPath (Drawing.inf H (C ⟨j₀.val + 1, hj₀_1⟩) (P i')) := by
      intro i'
      by_contra hnot_next
      have hk_lt : s - 1 - (j₀.val + 1) < k₀ := by omega
      have hj_eq :
          (⟨s - 1 - (s - 1 - (j₀.val + 1)), by omega⟩ : Fin s) = ⟨j₀.val + 1, hj₀_1⟩ :=
        Fin.ext (by dsimp; omega)
      exact Nat.find_min hex_k hk_lt ⟨by omega, i', hj_eq.symm ▸ hnot_next⟩
    obtain ⟨C', P', hC', hmono', hP', hlt⟩ :=
      move2_or_move3_step hS hΔ_out hbd_out hs hC hP hj₀_0 hj₀_1
        (fun i' => (h_end i').1) hinf_next hi₀
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt
      (hmin C' P' ⟨hC', fun j => (hmono j).trans (hmono' j), hP'⟩))

/-- **Closed-Disc Nest-and-Paths Uncrossing Theorem (Graph Minors III, Theorem (4.1), pages 60–61;
Graph Minors XIV, (9.5) Claim (3), page 46)**:
Given a closed disc `Δ_out` in a closed surface `S` with boundary circuit `C_out`, an inner circuit
`C_in`, an initial `s`-nest `C₀` of circuits of `H` in `Δ_out` from `C_in` to `C_out`, and an
initial family `P₀` of `r` pairwise vertex-disjoint paths of `H` in `Δ_out` between `C_in.V` and
`C_out.V`, there exist an `s`-nest `C` and a family `P` of `r` pairwise vertex-disjoint paths such
that `Drawing.inf H (C j) (P i)` is a path for all `j : Fin s` and `i : Fin r`. -/
theorem planar_nest_uncrossing {s r : ℕ} (hS : IsClosedSurface S)
    {H : Drawing S} {Δ_out : Set S} (hΔ_out : IsClosedDisc Δ_out)
    {C_in C_out : Drawing S} (hbd_out : discBd Δ_out = C_out.U)
    (hex_C : ∃ C₀ : Fin s → Drawing S, IsDiscNest H Δ_out C_in C_out C₀)
    (hex_P : ∃ P₀ : Fin r → Drawing S, IsDiscPaths H Δ_out C_in C_out P₀) :
    ∃ (C : Fin s → Drawing S) (P : Fin r → Drawing S),
      IsDiscNest H Δ_out C_in C_out C ∧
      IsDiscPaths H Δ_out C_in C_out P ∧
      ∀ (j : Fin s) (i : Fin r), IsDrawingPath (Drawing.inf H (C j) (P i)) := by
  obtain ⟨C₀, hC₀⟩ := hex_C
  obtain ⟨C, P, hC, _, hP, hinf⟩ := planar_nest_uncrossing_mono hS hΔ_out hbd_out C₀ hC₀ hex_P
  exact ⟨C, P, hC, hP, hinf⟩

end PaperLib.GraphMinor.GM09.PlanarNests
