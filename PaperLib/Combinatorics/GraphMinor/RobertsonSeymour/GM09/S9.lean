/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9Part3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Crossing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Restriction
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S2Dual
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S3Dual
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.InvarianceOfDomain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SphereDisc
import Mathlib.Data.Set.Card

/-!
Part 4 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9Part3`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06
universe u v w
variable {α : Type u} {β : Type v}

/-- **Graph Minors IX, (9.1)** (pages 62–63):
"If the composition of a society $(G, \Omega)$ with some rural neighborhood has a crooked
transaction of cardinality $\ge p$, then so does $(G, \Omega)$." -/
theorem theorem_9_1_proof
    {S S_comp : Society α β} {N : Neighborhood α β} {p : ℕ}
    (hcomp : S_comp.IsComposition S N) (hrural : N.IsRural)
    {P_set₀ : Set (Graph α β)}
    (hcrooked₀ : S_comp.IsCrookedTransaction P_set₀) (hcard₀ : p ≤ P_set₀.ncard) :
    ∃ P_set : Set (Graph α β), S.IsCrookedTransaction P_set ∧ p ≤ P_set.ncard := by
  classical
  rcases P_set₀.eq_empty_or_nonempty with rfl | ⟨P_init, hP_init⟩
  · refine ⟨∅, ⟨⟨S.Ω.bar, ∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩,
      ⟨Subset.rfl, empty_subset _, disjoint_empty _, union_empty _,
        fun _ _ _ _ _ _ hb => hb.elim⟩,
      fun _ h => h.elim⟩, fun _ h => h.elim⟩, hcard₀⟩
  obtain ⟨A₀, B₀, hfence₀⟩ := hcrooked₀.1
  obtain ⟨s_init, _, _, _, _⟩ := hfence₀.2.2 P_init hP_init
  have hnot_le₀ : ∀ P ∈ P_set₀, ¬ P ≤ N.G :=
    forall_not_le_right_of_isCrookedTransaction hcomp hrural hcrooked₀
  have hex_split : ∀ P : Graph α β,
      ∃ s t u w : α, ∃ L_P M_P R_P : Graph α β, P ∈ P_set₀ →
        S_comp.IsOmegaPathWithEnds P s t ∧
        u ∈ S.Ω.bar ∧ w ∈ S.Ω.bar ∧ u ≠ w ∧
        L_P ≤ P ∧ M_P ≤ P ∧ R_P ≤ P ∧
        IsGraphPathWithEnds N.G L_P s u ∧
        IsGraphPathWithEnds S_comp.G M_P u w ∧
        IsGraphPathWithEnds N.G R_P t w ∧
        V(L_P) ∩ V(M_P) = {u} ∧
        V(R_P) ∩ V(M_P) = {w} ∧
        Disjoint V(L_P) V(R_P) ∧
        (∀ c e, M_P.IsLink e u c → e ∈ E(S.G)) ∧
        (∀ c e, M_P.IsLink e w c → e ∈ E(S.G)) := by
    intro P
    by_cases hP : P ∈ P_set₀
    · obtain ⟨s, _, t, _, hP_ends⟩ := hfence₀.2.2 P hP
      obtain ⟨u, hu, w, hw, huw, L_P, M_P, R_P, hL, hM, hR, hpL, hpM, hpR, hiL, hiR, hdLR, hfu,
          hfw⟩ :=
        exists_middle_subpath_in_composition hcomp hP_ends (hnot_le₀ P hP)
      exact ⟨s, t, u, w, L_P, M_P, R_P, fun _ =>
        ⟨hP_ends, hu, hw, huw, hL, hM, hR, hpL, hpM, hpR, hiL, hiR, hdLR, hfu, hfw⟩⟩
    · exact ⟨s_init, s_init, s_init, s_init, P_init, P_init, P_init, fun h => (hP h).elim⟩
  choose s_fn t_fn u_fn w_fn L_fn M_fn R_fn hsplit using hex_split
  let V_drop : Set α := ⋃ P ∈ P_set₀, (V(L_fn P) ∪ V(R_fn P))
  let E_keep : Set β := {e ∈ E(N.G) | ∀ v ∈ V_drop, ¬ N.G.Inc e v}
  let N_keep : Graph α β := N.G.restrict E_keep
  let G_mid : Graph α β := S_comp.G.restrict (E(S.G) ∪ E_keep)
  have hMid_le : G_mid ≤ S_comp.G := restrict_le
  have hbar_mid : S.Ω.bar ⊆ V(G_mid) := by
    rw [vertexSet_restrict]
    exact S.bar_subset.trans hcomp.1.1.1.vertexSet_mono
  have hfinV_mid : V(G_mid).Finite := by
    rw [vertexSet_restrict]; exact S_comp.finite_V
  have hfinE_mid : E(G_mid).Finite :=
    S_comp.finite_E.subset hMid_le.edgeSet_mono
  let S_mid : Society α β := ⟨G_mid, S.Ω, hfinV_mid, hfinE_mid, hbar_mid⟩
  have hSG_le_mid : S.G ≤ S_mid.G := by
    rw [(Compatible.of_le_le hcomp.1.1.1 hMid_le).le_iff]
    refine ⟨?_, ?_⟩
    · rw [vertexSet_restrict]; exact hcomp.1.1.1.vertexSet_mono
    · rw [edgeSet_restrict]; exact subset_inter hcomp.1.1.1.edgeSet_mono subset_union_left
  have hN_keep_le : N_keep ≤ N.G := restrict_le
  have hN_le_comp : N_keep ≤ S_comp.G := hN_keep_le.trans hcomp.1.1.2.1
  have hN_le_mid : N_keep ≤ S_mid.G := by
    rw [(Compatible.of_le_le hN_le_comp hMid_le).le_iff]
    refine ⟨?_, ?_⟩
    · rw [vertexSet_restrict, vertexSet_restrict]; exact hcomp.1.1.2.1.vertexSet_mono
    · rw [edgeSet_restrict, edgeSet_restrict]
      exact subset_inter (inter_subset_left.trans hcomp.1.1.2.1.edgeSet_mono)
        (inter_subset_right.trans subset_union_right)
  have hE_mid : E(S_mid.G) ⊆ E(S.G) ∪ E(N_keep) := by
    rintro e ⟨_, heS | he_keep⟩
    · exact Or.inl heS
    · exact Or.inr ⟨he_keep.1, he_keep⟩
  have hdisj_SN : Disjoint E(S.G) E(N_keep) :=
    hcomp.1.1.2.2.2.2.mono_right hN_keep_le.edgeSet_mono
  have hV_inter : V(S.G) ∩ V(N_keep) ⊆ S.Ω.bar := by
    rw [vertexSet_restrict, hcomp.2.2.2]
  have hM_ends_mid : ∀ P ∈ P_set₀,
      S_mid.IsOmegaPathWithEnds (M_fn P) (u_fn P) (w_fn P) := by
    intro P hP
    obtain ⟨hP_ends, hu, hw, huw, hL, hM, hR, _, hpM, _, hiL, hiR, _, hfu, hfw⟩ := hsplit P hP
    have hM_le_mid : M_fn P ≤ S_mid.G := by
      rw [(Compatible.of_le_le hpM.le hMid_le).le_iff]
      refine ⟨by rw [vertexSet_restrict]; exact hpM.le.vertexSet_mono, fun e heM => ?_⟩
      have he_comp : e ∈ E(S_comp.G) := hpM.le.edgeSet_mono heM
      refine ⟨he_comp, ?_⟩
      by_cases heS : e ∈ E(S.G)
      · exact Or.inl heS
      · have heN : e ∈ E(N.G) := by
          rw [← hcomp.1.1.2.2.2.1] at he_comp; exact he_comp.resolve_left heS
        refine Or.inr ⟨heN, fun v hv_drop hinc_N => ?_⟩
        obtain ⟨a, b, habM⟩ := (M_fn P).exists_isLink_of_mem_edgeSet heM
        rcases hinc_N with ⟨w₀, hvw₀N⟩
        have hinc_M : (M_fn P).Inc e v := by
          rcases (hvw₀N.mono hcomp.1.1.2.1).left_eq_or_eq (habM.mono hpM.le) with rfl | rfl
          · exact ⟨b, habM⟩
          · exact ⟨a, habM.symm⟩
        rcases hinc_M with ⟨c, hlink_M⟩
        rcases mem_iUnion₂.mp hv_drop with ⟨P₀, hP₀, hv_LR⟩
        have hP₀_eq : P₀ = P := by
          by_contra hne
          have hvP : v ∈ V(P) := hM.vertexSet_mono hlink_M.left_mem
          have hvP₀ : v ∈ V(P₀) := by
            rcases hv_LR with hvL | hvR
            · exact (hsplit P₀ hP₀).2.2.2.2.1.vertexSet_mono hvL
            · exact (hsplit P₀ hP₀).2.2.2.2.2.2.1.vertexSet_mono hvR
          exact disjoint_left.mp (hfence₀.1.2 hP₀ hP hne) hvP₀ hvP
        rw [hP₀_eq] at hv_LR
        rcases hv_LR with hvL | hvR
        · have hv_u : v = u_fn P := by
            have hv_in : v ∈ V(L_fn P) ∩ V(M_fn P) := ⟨hvL, hlink_M.left_mem⟩
            rwa [hiL, mem_singleton_iff] at hv_in
          exact heS (hfu c e (hv_u ▸ hlink_M))
        · have hv_w : v = w_fn P := by
            have hv_in : v ∈ V(R_fn P) ∩ V(M_fn P) := ⟨hvR, hlink_M.left_mem⟩
            rwa [hiR, mem_singleton_iff] at hv_in
          exact heS (hfw c e (hv_w ▸ hlink_M))
    exact ⟨hpM.of_le hM_le_mid, huw, hu, hw⟩
  let W₀ := S_comp.transactionEnds P_set₀
  have hex_end : ∀ v : α,
      ∃ P : Graph α β, ∃ z : α, ∃ T : Graph α β, v ∈ W₀ →
        P ∈ P_set₀ ∧ z ∈ S.Ω.bar ∧
        ((v = s_fn P ∧ z = u_fn P ∧ T = L_fn P) ∨ (v = t_fn P ∧ z = w_fn P ∧ T = R_fn P)) ∧
        IsGraphPathWithEnds N.G T v z ∧
        T ≤ P ∧
        V(T) ⊆ V_drop := by
    intro v
    by_cases hv : v ∈ W₀
    · rcases hv with ⟨P, hP, d, hP_vd⟩
      obtain ⟨hP_ends, hu, hw, _, hL, _, hR, hpL, _, hpR, _⟩ := hsplit P hP
      rcases hP_ends.ends_eq S_comp hP_vd with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · refine ⟨P, u_fn P, L_fn P, fun _ => ⟨hP, hu, Or.inl ⟨rfl, rfl, rfl⟩, hpL, hL, fun x hx =>
            ?_⟩⟩
        exact mem_iUnion₂.mpr ⟨P, hP, Or.inl hx⟩
      · refine ⟨P, w_fn P, R_fn P, fun _ => ⟨hP, hw, Or.inr ⟨rfl, rfl, rfl⟩, hpR, hR, fun x hx =>
            ?_⟩⟩
        exact mem_iUnion₂.mpr ⟨P, hP, Or.inr hx⟩
    · exact ⟨P_init, s_init, P_init, fun h => (hv h).elim⟩
  choose P_v f_v T_v h_end using hex_end
  have hPv_eq : ∀ P ∈ P_set₀, ∀ v ∈ W₀, v ∈ V(P) → P_v v = P := by
    intro P hP v hvW₀ hvP
    obtain ⟨hPv_in, _, _, hpT, hT_le, _⟩ := h_end v hvW₀
    by_contra hne
    exact disjoint_left.mp (hfence₀.1.2 hPv_in hP hne) (hT_le.vertexSet_mono hpT.left_mem) hvP
  have hfv_s : ∀ P ∈ P_set₀, s_fn P ∈ W₀ ∧ f_v (s_fn P) = u_fn P := by
    intro P hP
    obtain ⟨hP_ends, _⟩ := hsplit P hP
    have hs_W₀ : s_fn P ∈ W₀ := ⟨P, hP, t_fn P, hP_ends⟩
    refine ⟨hs_W₀, ?_⟩
    have hP_eq : P_v (s_fn P) = P := hPv_eq P hP (s_fn P) hs_W₀ hP_ends.1.left_mem
    obtain ⟨_, _, hor, _⟩ := h_end (s_fn P) hs_W₀
    rw [hP_eq] at hor
    rcases hor with ⟨_, hfv, _⟩ | ⟨hst, _, _⟩
    · exact hfv
    · exact (hP_ends.2.1 hst).elim
  have hfv_t : ∀ P ∈ P_set₀, t_fn P ∈ W₀ ∧ f_v (t_fn P) = w_fn P := by
    intro P hP
    obtain ⟨hP_ends, _⟩ := hsplit P hP
    have ht_W₀ : t_fn P ∈ W₀ := ⟨P, hP, s_fn P, hP_ends.symm S_comp⟩
    refine ⟨ht_W₀, ?_⟩
    have hP_eq : P_v (t_fn P) = P := hPv_eq P hP (t_fn P) ht_W₀ hP_ends.1.right_mem
    obtain ⟨_, _, hor, _⟩ := h_end (t_fn P) ht_W₀
    rw [hP_eq] at hor
    rcases hor with ⟨hts, _, _⟩ | ⟨_, hfv, _⟩
    · exact (hP_ends.2.1 hts.symm).elim
    · exact hfv
  have hTv_disj : ∀ v₁ ∈ W₀, ∀ v₂ ∈ W₀, v₁ ≠ v₂ → Disjoint V(T_v v₁) V(T_v v₂) := by
    intro v₁ hv₁ v₂ hv₂ hne
    obtain ⟨hP₁, _, hor₁, _, hT₁_le, _⟩ := h_end v₁ hv₁
    obtain ⟨hP₂, _, hor₂, _, hT₂_le, _⟩ := h_end v₂ hv₂
    by_cases hP_eq : P_v v₁ = P_v v₂
    · rw [hP_eq] at hor₁
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdLR, _⟩ := hsplit (P_v v₂) hP₂
      rcases hor₁ with ⟨hv₁_s, _, hT₁_L⟩ | ⟨hv₁_t, _, hT₁_R⟩ <;>
        rcases hor₂ with ⟨hv₂_s, _, hT₂_L⟩ | ⟨hv₂_t, _, hT₂_R⟩
      · exact (hne (hv₁_s.trans hv₂_s.symm)).elim
      · rw [hT₁_L, hT₂_R]; exact hdLR
      · rw [hT₁_R, hT₂_L]; exact hdLR.symm
      · exact (hne (hv₁_t.trans hv₂_t.symm)).elim
    · exact (hfence₀.1.2 hP₁ hP₂ hP_eq).mono hT₁_le.vertexSet_mono hT₂_le.vertexSet_mono
  have hf_ends : ∀ P ∈ P_set₀, ∀ a b : α,
      S_comp.IsOmegaPathWithEnds P a b → S_mid.IsOmegaPathWithEnds (M_fn P) (f_v a) (f_v b) := by
    intro P hP a b hP_ab
    obtain ⟨hP_ends, _⟩ := hsplit P hP
    rcases hP_ends.ends_eq S_comp hP_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(hfv_s P hP).2, (hfv_t P hP).2]
      exact hM_ends_mid P hP
    · rw [(hfv_t P hP).2, (hfv_s P hP).2]
      exact (hM_ends_mid P hP).symm S_mid
  have hf_disj : ∀ P ∈ P_set₀, ∀ Q ∈ P_set₀, P ≠ Q → Disjoint V(M_fn P) V(M_fn Q) := by
    intro P hP Q hQ hne
    exact (hfence₀.1.2 hP hQ hne).mono
      (hsplit P hP).2.2.2.2.2.1.vertexSet_mono (hsplit Q hQ).2.2.2.2.2.1.vertexSet_mono
  have hf_inj : InjOn f_v W₀ := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    have hm₁ : f_v v₁ ∈ V(T_v v₁) := (h_end v₁ hv₁).2.2.2.1.right_mem
    have hm₂ : f_v v₂ ∈ V(T_v v₂) := (h_end v₂ hv₂).2.2.2.1.right_mem
    exact disjoint_left.mp (hTv_disj v₁ hv₁ v₂ hv₂ hne) hm₁ (heq ▸ hm₂)
  have hf_cross : ∀ v₁ ∈ W₀, ∀ v₃ ∈ W₀, ∀ v₂ ∈ W₀, ∀ v₄ ∈ W₀,
      S_comp.Ω.Crosses v₁ v₃ v₂ v₄ ↔ S_mid.Ω.Crosses (f_v v₁) (f_v v₃) (f_v v₂) (f_v v₄) := by
    intro v₁ hv₁ v₃ hv₃ v₂ hv₂ v₄ hv₄
    have hnot_eq : ∀ {Ω : CyclicPerm α} {a b c d : α}, Ω.Crosses a b c d →
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      intro Ω a b c d h
      rcases h with h | h
      · obtain ⟨h12, h13, h14, h23, h24, h34, _⟩ := Ω.isClockwise4_iff.mp h
        exact ⟨h13, h12, h14, h23.symm, h34, h24⟩
      · obtain ⟨h12, h13, h14, h23, h24, h34, _⟩ := Ω.isClockwise4_iff.mp h
        exact ⟨h24.symm, h34.symm, h14.symm, h23, h12.symm, h13.symm⟩
    by_cases hdist : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄
    · rcases hdist with ⟨h12, h13, h14, h23, h24, h34⟩
      have hbar₀ : W₀ ⊆ N.Ω.bar := hcomp.2.1 ▸ S_comp.transactionEnds_subset_bar P_set₀
      have h1 := h_end v₁ hv₁
      have h2 := h_end v₂ hv₂
      have h3 := h_end v₃ hv₃
      have h4 := h_end v₄ hv₄
      have hiff := crosses_outer_iff_crosses_inner_of_disjoint_paths hrural
        h1.2.2.2.1 (hbar₀ hv₁) (hcomp.2.2.1.symm ▸ h1.2.1)
        h2.2.2.2.1 (hbar₀ hv₂) (hcomp.2.2.1.symm ▸ h2.2.1)
        h3.2.2.2.1 (hbar₀ hv₃) (hcomp.2.2.1.symm ▸ h3.2.1)
        h4.2.2.2.1 (hbar₀ hv₄) (hcomp.2.2.1.symm ▸ h4.2.1)
        (hTv_disj v₁ hv₁ v₂ hv₂ h12) (hTv_disj v₁ hv₁ v₃ hv₃ h13) (hTv_disj v₁ hv₁ v₄ hv₄ h14)
        (hTv_disj v₂ hv₂ v₃ hv₃ h23) (hTv_disj v₂ hv₂ v₄ hv₄ h24) (hTv_disj v₃ hv₃ v₄ hv₄ h34)
      change S_comp.Ω.Crosses v₁ v₃ v₂ v₄ ↔ S.Ω.Crosses (f_v v₁) (f_v v₃) (f_v v₂) (f_v v₄)
      rw [← hcomp.2.1, ← hcomp.2.2.1]; exact hiff
    · refine ⟨fun hcr => ?_, fun hcr' => ?_⟩
      · obtain ⟨h13, h12, h14, h23, h34, h24⟩ := hnot_eq hcr
        exact (hdist ⟨h12, h13, h14, h23.symm, h24, h34⟩).elim
      · obtain ⟨h13, h12, h14, h23, h34, h24⟩ := hnot_eq hcr'
        refine (hdist ⟨fun h => h12 (congrArg f_v h), fun h => h13 (congrArg f_v h),
          fun h => h14 (congrArg f_v h), fun h => h23 (congrArg f_v h.symm),
          fun h => h24 (congrArg f_v h), fun h => h34 (congrArg f_v h)⟩).elim
  obtain ⟨hcr₁, hcard₁_eq⟩ :=
    isCrookedTransaction_of_end_map hcrooked₀ hf_ends hf_disj hf_inj hf_cross
  let P_set₁ := M_fn '' P_set₀
  have hvalid₁ : IsValidStepBConfig S S_mid N_keep p P_set₁ := by
    refine ⟨hcr₁, hcard₁_eq ▸ hcard₀, ?_, ?_⟩
    · rintro _ ⟨P, hP, rfl⟩ s t c e hM_st hlink
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfu, hfw⟩ := hsplit P hP
      rcases (hM_ends_mid P hP).ends_eq S_mid hM_st with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hfu c e hlink
      · exact hfw c e hlink
    · rintro _ ⟨P, hP, rfl⟩ P_left Q P_right s t x y hexc
      obtain ⟨hM_st, _, _, _, hQ_N, _, hp_Q, _, hxy, hx_bar, hy_bar, _⟩ := hexc
      have hQ_disj_drop : Disjoint V(Q) V_drop := by
        rw [disjoint_left]
        intro v hvQ hv_drop
        obtain ⟨e, heQ, z, hvzQ⟩ := hp_Q.exists_inc_of_mem_of_ne hxy hvQ
        have he_keep : e ∈ E(N_keep) := hQ_N.edgeSet_mono heQ
        exact he_keep.2.2 v hv_drop ⟨z, hvzQ.mono (hQ_N.trans hN_keep_le)⟩
      have hQ_path_N : IsGraphPathWithEnds N.G Q x y :=
        (hp_Q.mono hM_st.1.le).of_le (hQ_N.trans hN_keep_le)
      have hW₁_sub : S_mid.transactionEnds P_set₁ ⊆ f_v '' W₀ := by
        rintro z ⟨_, ⟨P₀, hP₀, rfl⟩, d, hM₀_zd⟩
        obtain ⟨hP₀_ends, _⟩ := hsplit P₀ hP₀
        rcases (hM_ends_mid P₀ hP₀).ends_eq S_mid hM₀_zd with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨s_fn P₀, (hfv_s P₀ hP₀).1, (hfv_s P₀ hP₀).2⟩
        · exact ⟨t_fn P₀, (hfv_t P₀ hP₀).1, (hfv_t P₀ hP₀).2⟩
      by_contra hnot_or
      push Not at hnot_or
      rw [not_disjoint_iff_nonempty_inter, not_disjoint_iff_nonempty_inter] at hnot_or
      rcases hnot_or with ⟨⟨z₁, hz₁_xy, hz₁_W₁⟩, ⟨z₂, hz₂_yx, hz₂_W₁⟩⟩
      rcases hW₁_sub hz₁_W₁ with ⟨v₁, hv₁_W₀, rfl⟩
      rcases hW₁_sub hz₂_W₁ with ⟨v₂, hv₂_W₀, rfl⟩
      have hbar₀ : W₀ ⊆ N.Ω.bar := hcomp.2.1 ▸ S_comp.transactionEnds_subset_bar P_set₀
      have h1 := h_end v₁ hv₁_W₀
      have h2 := h_end v₂ hv₂_W₀
      have hcr_inner : N.Ω₀.Crosses x y (f_v v₁) (f_v v₂) := by
        rw [hcomp.2.2.1]
        exact S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hz₁_xy, hz₂_yx⟩)
      exact not_crosses_inner_of_disjoint_paths_to_outer hrural
        hQ_path_N (hcomp.2.2.1.symm ▸ hx_bar) (hcomp.2.2.1.symm ▸ hy_bar)
        h1.2.2.2.1 (hbar₀ hv₁_W₀) (hcomp.2.2.1.symm ▸ h1.2.1)
        h2.2.2.2.1 (hbar₀ hv₂_W₀) (hcomp.2.2.1.symm ▸ h2.2.1)
        (hQ_disj_drop.mono_right h1.2.2.2.2.2)
        (hQ_disj_drop.mono_right h2.2.2.2.2.2)
        hcr_inner
  exact stepB_of_theorem_9_1 hrural (rfl : S_mid.Ω = S.Ω) hcomp.2.2.1 hE_mid
    hSG_le_mid hN_le_mid hN_keep_le hdisj_SN hV_inter hvalid₁

end PaperLib.GraphMinor.GM09
