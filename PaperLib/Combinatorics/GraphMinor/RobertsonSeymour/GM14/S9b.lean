/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9bPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.Battlefields
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Cited
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S7b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S5
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S3b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNests
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialFacts
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.Theorem63
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Thomas.Separator
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Menger.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9bPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM14
open Set Function Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM09
    PaperLib.GraphMinor.GM09.PlanarNests
  PaperLib.GraphMinor.GM10 PaperLib.GraphMinor.GM11 PaperLib.GraphMinor.GM16
      PaperLib.GraphMinor.Thomas Hypergraph
universe u w
variable {S : Type w} [TopologicalSpace S]

/-- **Graph Minors XIV, (9.5)** (pages 45–47), proving `GM16.GM14Theorem95Statement`:
"Let $H$ be a 2-cell, rigid drawing in $\Sigma$, let $z \in A(H)$, and let $\mathscr{T}$ be a
respectful tangle in $H$ of order $\theta$. Let $\beta \ge 4$ be an even integer with
$\theta \ge 16\beta + 17$. Then there is a battlefield around $z$ of size $\beta$." -/
theorem theorem_9_5_proof :
    GM16.GM14Theorem95Statement.{w} := by
  intro S _ _ H θ beta T d z hS hConn hRig hMetric hz hbeta heven hθ
  have : ConnectedSpace S := hConn
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  -- Step 1: Claim (1) gives `C_in`, `C_out`, `Λ₁`, `Λ₂`, and the initial nest `C₀`.
  obtain ⟨C_in, C_out, Λ₁, Λ₂, C₀, hCinH, hCin, hbd₂, hbd_cl₂, hdiff₂, hZone₂, hsub₂,
    hCoutH, hCout, hbd₁, hbd_cl₁, hdiff₁, hZone₁, hsub₁, hcl₂_sub_Λ₁, hC₀_nest, hdiscIns_0⟩ :=
    lemma_9_5_claim_1 hS hConn hMetric hz hbeta hθ
  -- Step 2: Claim (2) gives `beta` disjoint paths `P₀` between `C_in.V` and `C_out.V` in `closure
  -- Λ₁`.
  obtain ⟨P₀, hP₀⟩ :=
    lemma_9_5_claim_2 hS hConn hMetric hz hbeta hθ hCinH hCin hbd_cl₂ hdiff₂ hZone₂ hsub₂
      hCoutH hCout hbd_cl₁ hdiff₁ hZone₁ hcl₂_sub_Λ₁
  -- Step 3: Claim (3) and choosing `(C, P)` maximizing `Δ_h` (`h = beta / 2 + 1` in 0-indexed `Fin
  -- (beta + 1)`).
  have hbd_disc₁ : discBd (closure Λ₁) = C_out.U := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hZone₁.isClosedDisc_closure, hbd_cl₁]
  let h : Fin (beta + 1) := ⟨beta / 2 + 1, by omega⟩
  let S_cost : Set ℕ := {k : ℕ | ∃ (C : Fin (beta + 1) → Drawing S) (P : Fin beta → Drawing S),
    IsDiscNest H (closure Λ₁) C_in C_out C ∧
    (∀ j : Fin (beta + 1), discIns (closure Λ₁) (C₀ j) ⊆ discIns (closure Λ₁) (C j)) ∧
    IsDiscPaths H (closure Λ₁) C_in C_out P ∧
    (∀ (j : Fin (beta + 1)) (i : Fin beta), IsDrawingPath (Drawing.inf H (C j) (P i))) ∧
    k = H.E.ncard - {e ∈ H.E | e ⊆ discIns (closure Λ₁) (C h) \ (C h).U}.ncard}
  have hScost_ne : S_cost.Nonempty := by
    obtain ⟨C, P, hC, hmono, hP, hinf⟩ :=
      planar_nest_uncrossing_mono hS hZone₁.isClosedDisc_closure hbd_disc₁ C₀ hC₀_nest ⟨P₀, hP₀⟩
    exact ⟨_, C, P, hC, hmono, hP, hinf, rfl⟩
  obtain ⟨C, P, hC, hmono, hP, hinf, hk_eq⟩ := Nat.sInf_mem hScost_ne
  let Δ_h := discIns (closure Λ₁) (C h)
  let Λ_h := Δ_h \ (C h).U
  have hp_h := hC.disc_props hS hZone₁.isClosedDisc_closure h
  have hbd_Δ_h : subBd Δ_h = (C h).U := by
    rw [subBd_eq_frontier, hp_h.2.2.2.1]
  obtain ⟨hOD_h, hcl_Λ_h, hbd_Λ_h⟩ := IsClosedDisc.isOpenDisc_diff_subBd hS hp_h.2.1
  have hOD_h' : IsOpenDisc Λ_h := by
    change IsOpenDisc (Δ_h \ (C h).U)
    rwa [← hbd_Δ_h]
  have hcl_Λ_h' : closure Λ_h = Δ_h := by
    change closure (Δ_h \ (C h).U) = Δ_h
    rwa [← hbd_Δ_h]
  have hbd_Λ_h' : subBd Λ_h = (C h).U := by
    change subBd (Δ_h \ (C h).U) = (C h).U
    rw [← hbd_Δ_h, hbd_Λ_h, hbd_Δ_h]
  -- Step 4: Claim (4) (`IsRigid (clearedSubdrawing H Λ_h)`).
  have hRig_h : IsRigid (clearedSubdrawing H Λ_h) := by
    by_contra hnot_rig
    let h_next : Fin (beta + 1) := ⟨beta / 2 + 2, by omega⟩
    have hh_lt_next : h < h_next := by change beta / 2 + 1 < beta / 2 + 2; omega
    let Δ_next := discIns (closure Λ₁) (C h_next)
    have hp_next := hC.disc_props hS hZone₁.isClosedDisc_closure h_next
    have hbd_Δ_next : subBd Δ_next = (C h_next).U := by
      rw [subBd_eq_frontier, hp_next.2.2.2.1]
    have hcl_h_sub_next : closure Λ_h ⊆ Δ_next \ subBd Δ_next := by
      rw [hcl_Λ_h', hbd_Δ_next]
      exact (hC.discIns_subset_diff hS hZone₁.isClosedDisc_closure hh_lt_next).2
    have hCD_h : IsClosedDisc (closure Λ_h) := hcl_Λ_h' ▸ hp_h.2.1
    have hbd_cl_h : subBd (closure Λ_h) = (C h).U := hcl_Λ_h' ▸ hbd_Δ_h
    have hdiff_h : closure Λ_h \ (C h).U = Λ_h := by rw [hcl_Λ_h']
    obtain ⟨C'_h, Λ'_h, hC'H, hC'circ, _, hOD', hcl'_sub, hCD', hbd', hbd_cl', hdiff',
      hΛ_sub, _, hncard_lt⟩ :=
      enlarge_disc_past_disconnected_region hS hRig hp_next.2.1
        (hbd_Δ_next ▸ (hC.1 h_next).1.U_subset) (hC.1 h).2.1 (hC.1 h).1 hOD_h'
        hCD_h hbd_Λ_h' hbd_cl_h hdiff_h hcl_h_sub_next hnot_rig
    have hcl'_sub_₁ : closure Λ'_h ⊆ closure Λ₁ :=
      (hcl'_sub.trans sdiff_subset).trans hp_next.1
    have hC'_U_sub_cl' : C'_h.U ⊆ closure Λ'_h := by
      rw [← hbd_cl', subBd_eq_frontier]
      exact hCD'.isCompact.isClosed.frontier_subset
    have hC'_U_sub_₁ : C'_h.U ⊆ closure Λ₁ := hC'_U_sub_cl'.trans hcl'_sub_₁
    obtain ⟨_, huniq_C'⟩ := discIns_spec hZone₁.isClosedDisc_closure hC'circ hC'_U_sub_₁
    have hdiscIns_C' : discIns (closure Λ₁) C'_h = closure Λ'_h :=
      (huniq_C' (closure Λ'_h) hcl'_sub_₁ hCD'
        ((IsClosedDisc.subBd_eq_discBd hS hCD').symm.trans hbd_cl')).symm
    let C_new : Fin (beta + 1) → Drawing S := Function.update C h C'_h
    have hC_new_strict : ∀ j₁ j₂ : Fin (beta + 1), j₁ < j₂ →
        discIns (closure Λ₁) (C_new j₁) ⊆ discIns (closure Λ₁) (C_new j₂) \ (C_new j₂).U := by
      intro j₁ j₂ hj12
      by_cases hj₁h : j₁ = h
      · subst hj₁h
        have hj₂_ne_h : j₂ ≠ h := hj12.ne'
        simp only [C_new, Function.update_self, Function.update_of_ne hj₂_ne_h, hdiscIns_C']
        have hnext_le_j₂ : h_next ≤ j₂ :=
            by change beta / 2 + 2 ≤ j₂.val; change beta / 2 + 1 < j₂.val at hj12; omega
        rcases eq_or_lt_of_le hnext_le_j₂ with rfl | hlt_j₂
        · rwa [← hbd_Δ_next]
        · exact (hcl'_sub.trans sdiff_subset).trans
            (hC.discIns_subset_diff hS hZone₁.isClosedDisc_closure hlt_j₂).2
      · by_cases hj₂h : j₂ = h
        · subst hj₂h
          simp only [C_new, Function.update_self, Function.update_of_ne hj₁h, hdiscIns_C', hdiff']
          exact (hC.discIns_subset_diff hS hZone₁.isClosedDisc_closure hj12).2.trans hΛ_sub
        · simp only [C_new, Function.update_of_ne hj₁h, Function.update_of_ne hj₂h]
          exact (hC.discIns_subset_diff hS hZone₁.isClosedDisc_closure hj12).2
    have hC_new_U_sub : ∀ j : Fin (beta + 1), (C_new j).U ⊆ discIns (closure Λ₁) (C_new j) := by
      intro j
      by_cases hjh : j = h
      · subst hjh
        simp only [C_new, Function.update_self, hdiscIns_C']
        exact hC'_U_sub_cl'
      · simp only [C_new, Function.update_of_ne hjh]
        exact (hC.disc_props hS hZone₁.isClosedDisc_closure j).2.2.2.2.2
    have hC_new_nest : IsDiscNest H (closure Λ₁) C_in C_out C_new := by
      refine ⟨fun j => ?_, fun j₁ j₂ hj12 => ?_, fun j₁ j₂ hj12 => ?_, fun hs => ⟨?_, ?_⟩⟩
      · by_cases hjh : j = h
        · subst hjh
          simp only [C_new, Function.update_self]
          exact ⟨hC'H, hC'circ, hC'_U_sub_₁⟩
        · simp only [C_new, Function.update_of_ne hjh]
          exact hC.1 j
      · have key : ∀ a b : Fin (beta + 1), a < b → Disjoint (C_new a).V (C_new b).V := by
          intro a b hab
          refine disjoint_of_subset (C_new a).V_subset_U (C_new b).V_subset_U ?_
          refine disjoint_left.mpr fun x hxa hxb => ?_
          exact (hC_new_strict a b hab (hC_new_U_sub a hxa)).2 hxb
        rcases lt_or_gt_of_ne hj12 with hlt | hgt
        · exact key j₁ j₂ hlt
        · exact (key j₂ j₁ hgt).symm
      · rcases eq_or_lt_of_le hj12 with rfl | hlt
        · exact Subset.rfl
        · exact (hC_new_strict j₁ j₂ hlt).trans sdiff_subset
      · have h0_ne : (⟨0, hs⟩ : Fin (beta + 1)) ≠ h := by
          intro heq
          have : 0 = beta / 2 + 1 := congrArg Fin.val heq
          omega
        simp only [C_new, Function.update_of_ne h0_ne]
        exact (hC.2.2.2 hs).1
      · have hlast_ne : (⟨beta + 1 - 1, Nat.sub_lt hs zero_lt_one⟩ : Fin (beta + 1)) ≠ h := by
          intro heq
          have : beta + 1 - 1 = beta / 2 + 1 := congrArg Fin.val heq
          omega
        simp only [C_new, Function.update_of_ne hlast_ne]
        exact (hC.2.2.2 hs).2
    have hmono_new : ∀ j : Fin (beta + 1),
        discIns (closure Λ₁) (C₀ j) ⊆ discIns (closure Λ₁) (C_new j) := by
      intro j
      by_cases hjh : j = h
      · subst hjh
        simp only [C_new, Function.update_self, hdiscIns_C']
        exact (hmono h).trans
            (by change Δ_h ⊆ closure Λ'_h; rw [← hcl_Λ_h']; exact closure_mono hΛ_sub)
      · simp only [C_new, Function.update_of_ne hjh]
        exact hmono j
    obtain ⟨C'', P'', hC'', hmono'', hP'', hinf''⟩ :=
      planar_nest_uncrossing_mono hS hZone₁.isClosedDisc_closure hbd_disc₁ C_new hC_new_nest ⟨P, hP⟩
    have hcl'_sub_C'' : closure Λ'_h ⊆ discIns (closure Λ₁) (C'' h) := by
      have := hmono'' h
      simpa [C_new, hdiscIns_C'] using this
    have hp''_h := hC''.disc_props hS hZone₁.isClosedDisc_closure h
    have hint_C'' : interior (discIns (closure Λ₁) (C'' h)) =
        discIns (closure Λ₁) (C'' h) \ (C'' h).U := by
      rw [← hp''_h.2.2.2.1]
      ext x
      exact ⟨fun hx => ⟨interior_subset hx, fun hf => hf.2 hx⟩,
        fun ⟨hx, hnf⟩ => by_contra fun hni => hnf ⟨subset_closure hx, hni⟩⟩
    have hΛ'_sub_C'' : Λ'_h ⊆ discIns (closure Λ₁) (C'' h) \ (C'' h).U := by
      rw [← hint_C'', ← hOD'.1.interior_eq]
      exact interior_mono (subset_closure.trans hcl'_sub_C'')
    let E_old := {e ∈ H.E | e ⊆ Λ_h}
    let E_new := {e ∈ H.E | e ⊆ discIns (closure Λ₁) (C'' h) \ (C'' h).U}
    have hcard_lt : E_old.ncard < E_new.ncard :=
      lt_of_lt_of_le hncard_lt (ncard_le_ncard
        (fun e ⟨heH, he_sub⟩ => ⟨heH, he_sub.trans hΛ'_sub_C''⟩)
        (H.finite_edges.subset fun _ h => h.1))
    have hnew_le_H : E_new.ncard ≤ H.E.ncard :=
      ncard_le_ncard (fun _ h => h.1) H.finite_edges
    have hmem_new : H.E.ncard - E_new.ncard ∈ S_cost :=
      ⟨C'', P'', hC'', fun j => (hmono_new j).trans (hmono'' j), hP'', hinf'', rfl⟩
    have hle_sInf : sInf S_cost ≤ H.E.ncard - E_new.ncard := Nat.sInf_le hmem_new
    change sInf S_cost = H.E.ncard - E_old.ncard at hk_eq
    omega
  -- Step 5: Assemble the battlefield `(Λ_h, C 0, range v)`.
  have h0_pos : 0 < beta + 1 := Nat.succ_pos beta
  let i₀ : Fin (beta + 1) := ⟨0, h0_pos⟩
  let i_last : Fin (beta + 1) := ⟨beta, Nat.lt_succ_self beta⟩
  have hC0_eq : C i₀ = C_in := (hC.2.2.2 h0_pos).1
  have hClast_eq : C i_last = C_out := (hC.2.2.2 h0_pos).2
  let Δ₀ := discIns (closure Λ₁) (C i₀)
  let Λ₀ := Δ₀ \ (C i₀).U
  have hp_0 := hC.disc_props hS hZone₁.isClosedDisc_closure i₀
  have hbd_Δ₀ : subBd Δ₀ = (C i₀).U := by rw [subBd_eq_frontier, hp_0.2.2.2.1]
  obtain ⟨hOD_0, _, hbd_Λ₀⟩ := IsClosedDisc.isOpenDisc_diff_subBd hS hp_0.2.1
  have hbd_Λ₀' : subBd Λ₀ = (C i₀).U := by
    change subBd (Δ₀ \ (C i₀).U) = (C i₀).U
    rw [← hbd_Δ₀, hbd_Λ₀, hbd_Δ₀]
  have hcl₂_sub_Δ₀ : closure Λ₂ ⊆ Δ₀ := hdiscIns_0 ▸ hmono i₀
  have hΛ₂_sub_Λ₀ : Λ₂ ⊆ Λ₀ := by
    have hint_0 : interior Δ₀ = Λ₀ := by
      change interior Δ₀ = Δ₀ \ (C i₀).U
      rw [← hp_0.2.2.2.1]
      ext x
      exact ⟨fun hx => ⟨interior_subset hx, fun hf => hf.2 hx⟩,
        fun ⟨hx, hnf⟩ => by_contra fun hni => hnf ⟨subset_closure hx, hni⟩⟩
    rw [← hint_0, ← hZone₂.isOpenDisc.1.interior_eq]
    exact interior_mono (subset_closure.trans hcl₂_sub_Δ₀)
  have hi₀_lt_h : i₀ < h := by change 0 < beta / 2 + 1; omega
  have hΔ₀_sub_Λ_h : Δ₀ ⊆ Λ_h :=
    (hC.discIns_subset_diff hS hZone₁.isClosedDisc_closure hi₀_lt_h).2
  have hC0U_sub_Λ_h : (C i₀).U ⊆ Λ_h := hp_0.2.2.2.2.2.trans hΔ₀_sub_Λ_h
  have hΛ₀_sub_Λ_h : Λ₀ ⊆ Λ_h := sdiff_subset.trans hΔ₀_sub_Λ_h
  have hz_sub_Λ_h : z ⊆ Λ_h := hZone₂.z_subset.trans (hΛ₂_sub_Λ₀.trans hΛ₀_sub_Λ_h)
  have hh_lt_last : h < i_last := by
    obtain ⟨m, rfl⟩ := heven
    change (m + m) / 2 + 1 < m + m
    omega
  have hΔ_h_sub_Λ₁ : Δ_h ⊆ Λ₁ := by
    have hsub := (hC.discIns_subset_diff hS hZone₁.isClosedDisc_closure hh_lt_last).2
    have hlast_eq : discIns (closure Λ₁) (C i_last) = closure Λ₁ := by
      rw [hClast_eq]
      obtain ⟨_, huniq⟩ := discIns_spec hZone₁.isClosedDisc_closure hCout
        (hbd_cl₁ ▸ subBd_eq_frontier (closure Λ₁) ▸
          hZone₁.isClosedDisc_closure.isCompact.isClosed.frontier_subset)
      exact (huniq (closure Λ₁) Subset.rfl hZone₁.isClosedDisc_closure hbd_disc₁).symm
    rwa [hlast_eq, hClast_eq, hdiff₁] at hsub
  have hZone_h : IsLambdaZoneAround H d (3 * beta + 3) z Λ_h :=
    ⟨hZone₁.z_mem, hOD_h', hz_sub_Λ_h, hbd_Λ_h' ▸ isOArc_of_isCircuit (hC.1 h).2.1,
      hcl_Λ_h' ▸ hp_h.2.1, hbd_Λ_h' ▸ (hC.1 h).1.U_subset,
      fun x hx hsub => hZone₁.dist_le x hx ((hcl_Λ_h' ▸ hsub).trans hp_h.1),
      hZone₁.two_le_of_edge⟩
  -- Split each path `P k` at `(C h).V`.
  have hex_split : ∀ k : Fin beta, ∃ a_k ∈ (C i₀).V, ∃ v_k ∈ (C h).V, ∃ b_k ∈ C_out.V,
      ∃ P_in P_out : Drawing S,
        P_in.IsPathBetween a_k v_k ∧ P_in.IsSubdrawing H ∧ P_in.V ⊆ (P k).V ∧
        P_in.U ∩ (H.U ∩ subBd Λ_h) = {v_k} ∧
        P_out.IsPathBetween v_k b_k ∧ P_out.IsSubdrawing H ∧ P_out.V ⊆ (P k).V ∧
        Disjoint P_out.U Λ_h := by
    intro k
    obtain ⟨hPkH, _, a_k, ha_k, b_k, hb_k, hPk_path⟩ := hP.1 k
    have ha_k' : a_k ∈ (C i₀).V := hC0_eq.symm ▸ ha_k
    have hb_k_not_Δ_h : b_k ∉ Δ_h := by
      intro hb_in
      have hb_Λ₁ : b_k ∈ Λ₁ := hΔ_h_sub_Λ₁ hb_in
      exact (hdiff₁ ▸ hb_Λ₁).2 (C_out.V_subset_U hb_k)
    obtain ⟨v_k, hv_kC, P_in, P_out, hPin_p, hPin_H, hPin_V, hPin_inter,
      hPout_p, hPout_H, hPout_V, hPout_disj⟩ :=
      split_uncrossed_path_at_circuit hS (hC.1 h).1 hp_h.2.1 hbd_Δ_h hPkH hPk_path
        hb_k_not_Δ_h (hinf h k)
    rw [← hbd_Λ_h'] at hPin_inter
    exact ⟨a_k, ha_k', v_k, hv_kC, b_k, hb_k, P_in, P_out,
      hPin_p, hPin_H, hPin_V, hPin_inter, hPout_p, hPout_H, hPout_V, hPout_disj⟩
  choose a_v ha_v v_v hv_v b_v hb_v P_in P_out hPin_p hPin_H hPin_V hPin_inter
    hPout_p hPout_H hPout_V hPout_disj using hex_split
  -- Obtain cleared tangle `(T', d')` on `clearedSubdrawing H Λ_h` by `(3.2)` (`theorem_3_2_proof`).
  obtain ⟨T', d', hCleared, _⟩ :=
    theorem_3_2_proof hS hConn (by omega) hMetric hZone_h
  -- Apply `(7.8)` (`theorem_7_8_proof`) to prove `IsFreeSet ... (range v_v)`.
  have hFree_X : IsFreeSet (clearedSubdrawing H Λ_h).toHypergraph T'
      (θ - 4 * (3 * beta + 3) - 2) (range v_v) := by
    let idx_78 : Fin (beta / 2) → Fin (beta + 1) := fun i =>
      ⟨beta / 2 + 1 + i.val, by obtain ⟨m, rfl⟩ := heven; have := i.isLt; omega⟩
    let C_78 : Fin (beta / 2) → Drawing S := fun i => C (idx_78 i)
    let Δ_78 : Fin (beta / 2) → Set S := fun i => discIns (closure Λ₁) (C_78 i)
    have hv_C : ∀ i : Fin (beta / 2),
        (C_78 i).IsCircuit ∧ (C_78 i).IsSubdrawing H ∧ IsClosedDisc (Δ_78 i) ∧
        subBd (Δ_78 i) = (C_78 i).U ∧ Δ_h ⊆ Δ_78 i ∧ Δ_78 i ⊆ closure Λ₁ := by
      intro i
      have hp_i := hC.disc_props hS hZone₁.isClosedDisc_closure (idx_78 i)
      have hh_le_i : h ≤ idx_78 i := by change beta / 2 + 1 ≤ beta / 2 + 1 + i.val; omega
      exact ⟨(hC.1 (idx_78 i)).2.1, (hC.1 (idx_78 i)).1, hp_i.2.1,
        by rw [subBd_eq_frontier, hp_i.2.2.2.1], hC.2.2.1 hh_le_i, hp_i.1⟩
    have hv_dis : Pairwise (fun i₁ i₂ : Fin (beta / 2) => Disjoint (C_78 i₁).V (C_78 i₂).V) := by
      intro i₁ i₂ hne
      have hne' : idx_78 i₁ ≠ idx_78 i₂ := fun heq => hne (Fin.ext (by
        have := congrArg Fin.val heq; dsimp [idx_78] at this; omega))
      exact hC.2.1 hne'
    have hZone₁_mono : IsLambdaZoneAround H d (θ - beta - 4 * (3 * beta + 3) - 2) z
        (closure Λ₁ \ subBd (closure Λ₁)) := by
      rw [hbd_cl₁, hdiff₁]
      obtain ⟨hz_m, hOD₁, hz_s, hOA₁, hCD₁, hbd_s₁, hdist₁, _⟩ := hZone₁
      exact ⟨hz_m, hOD₁, hz_s, hOA₁, hCD₁, hbd_s₁,
        fun x hx hsub => (hdist₁ x hx hsub).trans (by omega),
        fun _ => by omega⟩
    have hCleared' : IsClearedTangle H T d θ (3 * beta + 3) (Δ_h \ subBd Δ_h) T' d' := by
      rwa [hbd_Δ_h]
    have hZone_h' : IsLambdaZoneAround H d (3 * beta + 3) z (Δ_h \ subBd Δ_h) := by
      rwa [hbd_Δ_h]
    have hFree := theorem_7_8_proof hS hConn hbeta heven (by omega) hMetric hCleared'
      hCout hCoutH hZone₁.isClosedDisc_closure hbd_cl₁
      (hC.1 h).2.1 (hC.1 h).1 hp_h.2.1 hbd_Δ_h
      ⟨by rwa [hbd_Δ_h], by rw [hbd_cl₁, hdiff₁]; exact hΔ_h_sub_Λ₁⟩
      hZone₁_mono hZone_h'
      (fun x hx hlt => by rw [hbd_cl₁, hdiff₁]; exact hsub₁ x hx (by omega))
      hv_C hv_dis
      (fun k => ⟨hPout_p k, hPout_H k, hv_v k, hb_v k, by rw [hbd_Δ_h]; exact hPout_disj k⟩)
      (fun k₁ k₂ hne => disjoint_of_subset (hPout_V k₁) (hPout_V k₂) (hP.2 hne))
    rwa [hbd_Δ_h] at hFree
  -- Regional distance bound `(iv)`.
  have hdist_iv : 1 + beta / 2 ≤ regionalDistance H (C i₀).U (subBd Λ_h) := by
    rw [hbd_Λ_h']
    have hle := nest_regionalDistance_ge hS h0_pos hZone₁.isClosedDisc_closure hC h
    change beta / 2 + 1 ≤ regionalDistance H (C i₀).U (C h).U at hle
    omega
  have hOD_0' : IsOpenDisc Λ₀ := by
    change IsOpenDisc (Δ₀ \ (C i₀).U)
    rwa [← hbd_Δ₀]
  refine ⟨Λ_h, C i₀, range v_v, ?_⟩
  refine ⟨⟨hbeta, heven, by omega, hz⟩, hZone_h, hRig_h, ⟨?_, T', d', hCleared, hFree_X⟩,
    ⟨(hC.1 i₀).2.1, (hC.1 i₀).1, hC0U_sub_Λ_h, P_in,
      fun k => ⟨a_v k, ha_v k, v_v k, mem_range_self k, hPin_p k, hPin_H k, hPin_inter k⟩,
      fun k₁ k₂ hne => disjoint_of_subset (hPin_V k₁) (hPin_V k₂) (hP.2 hne)⟩,
    hdist_iv,
    ⟨Λ₀, hOD_0', hΛ₀_sub_Λ_h, hbd_Λ₀', fun x hx hlt => (hsub₂ x hx hlt).trans hΛ₂_sub_Λ₀⟩⟩
  rintro x ⟨k, rfl⟩
  rw [hbd_Λ_h']
  exact ⟨(hC.1 h).1.1 (hv_v k), (C h).V_subset_U (hv_v k)⟩

end PaperLib.GraphMinor.GM14
