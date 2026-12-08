/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9Part2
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
Part 3 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9Part2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06
universe u v w
variable {α : Type u} {β : Type v}

/-- Given a path `P` from `s` to `t` and a set `Y` meeting `V(P)`, there is a first vertex
`u ∈ V(P) ∩ Y` from `s` along `P`, splitting `P` into `P₁` (`s` to `u`) and `P₂` (`u` to `t`) with
`Disjoint (V(P₁) \ {u}) Y`. -/
theorem IsGraphPathWithEnds.exists_first_split_at_mem {G P : Graph α β} {s t : α} {Y : Set α}
    (hP : IsGraphPathWithEnds G P s t) (hne : (V(P) ∩ Y).Nonempty) :
    ∃ u ∈ V(P) ∩ Y, ∃ P₁ P₂ : Graph α β,
      P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds P P₁ s u ∧
      IsGraphPathWithEnds P P₂ u t ∧
      GM09.subgraphUnion P P₁ P₂ = P ∧
      V(P₁) ∩ V(P₂) = {u} ∧
      Disjoint E(P₁) E(P₂) ∧
      Disjoint (V(P₁) \ {u}) Y := by
  classical
  have hex : ∃ n : ℕ, ∃ u ∈ V(P) ∩ Y, ∃ P₁ P₂ : Graph α β,
      P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds P P₁ s u ∧
      IsGraphPathWithEnds P P₂ u t ∧
      GM09.subgraphUnion P P₁ P₂ = P ∧
      V(P₁) ∩ V(P₂) = {u} ∧
      Disjoint E(P₁) E(P₂) ∧
      V(P₁).ncard = n := by
    rcases hne with ⟨u₀, hu₀P, hu₀Y⟩
    obtain ⟨P₁, P₂, hP₁, hP₂, hp₁, hp₂, hunion, hinter, hdisjE⟩ := hP.exists_split_at hu₀P
    exact ⟨V(P₁).ncard, u₀, ⟨hu₀P, hu₀Y⟩, P₁, P₂, hP₁, hP₂, hp₁, hp₂, hunion, hinter, hdisjE, rfl⟩
  let n_min := Nat.find hex
  obtain ⟨u, hu, P₁, P₂, hP₁, hP₂, hp₁, hp₂, hunion, hinter, hdisjE, hcard⟩ := Nat.find_spec hex
  refine ⟨u, hu, P₁, P₂, hP₁, hP₂, hp₁, hp₂, hunion, hinter, hdisjE, ?_⟩
  rw [disjoint_left]
  intro z ⟨hzP₁, hzu⟩ hzY
  rw [mem_singleton_iff] at hzu
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hq₁, hq₂, hunionQ, hinterQ, hdisjEQ⟩ := hp₁.exists_split_at hzP₁
  have hQ₁_P : Q₁ ≤ P := hQ₁.trans hP₁
  have hQ₂_P : Q₂ ≤ P := hQ₂.trans hP₁
  let P₂' := GM09.subgraphUnion P Q₂ P₂
  have hV_Q₂_P₂ : V(Q₂) ∩ V(P₂) = {u} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hq₂.right_mem, hp₂.left_mem⟩)
    rw [← hinter]
    exact inter_subset_inter_left _ hQ₂.vertexSet_mono
  have hp₂' : IsGraphPathWithEnds P P₂' z t :=
    (hq₂.mono hP₁).subgraphUnion hp₂ hV_Q₂_P₂
  have hV_Q₁_P₂' : V(Q₁) ∩ V(P₂') = {z} := by
    ext w; simp only [P₂', vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    refine ⟨?_, fun h => h ▸ ⟨hq₁.right_mem, Or.inl hq₂.left_mem⟩⟩
    rintro ⟨hwQ₁, hwQ₂ | hwP₂⟩
    · have hw_in : w ∈ V(Q₁) ∩ V(Q₂) := ⟨hwQ₁, hwQ₂⟩
      rwa [hinterQ, mem_singleton_iff] at hw_in
    · have hw_u : w = u := by
        have hw_in : w ∈ V(P₁) ∩ V(P₂) := ⟨hQ₁.vertexSet_mono hwQ₁, hwP₂⟩
        rwa [hinter, mem_singleton_iff] at hw_in
      subst hw_u
      have hu_in : w ∈ V(Q₁) ∩ V(Q₂) := ⟨hwQ₁, hq₂.right_mem⟩
      rwa [hinterQ, mem_singleton_iff] at hu_in
  have hP₂'_P : P₂' ≤ P := subgraphUnion_le hQ₂_P hP₂
  have hunion' : GM09.subgraphUnion P Q₁ P₂' = P := by
    have hQ₁Q₂ : GM09.subgraphUnion P Q₁ Q₂ = P₁ := by
      have h1 : GM09.subgraphUnion P Q₁ Q₂ ≤ P := subgraphUnion_le hQ₁_P hQ₂_P
      refine (Compatible.of_le_le h1 hP₁).ext ?_ ?_
      · rw [vertexSet_subgraphUnion, ← vertexSet_subgraphUnion P₁ Q₁ Q₂, hunionQ]
      · rw [edgeSet_subgraphUnion hQ₁_P hQ₂_P, ← edgeSet_subgraphUnion hQ₁ hQ₂, hunionQ]
    refine (Compatible.of_le_le (subgraphUnion_le hQ₁_P hP₂'_P) le_rfl).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, ← union_assoc,
        ← vertexSet_subgraphUnion P Q₁ Q₂, hQ₁Q₂, ← vertexSet_subgraphUnion P P₁ P₂, hunion]
    · rw [edgeSet_subgraphUnion hQ₁_P hP₂'_P, edgeSet_subgraphUnion hQ₂_P hP₂, ← union_assoc,
        ← edgeSet_subgraphUnion hQ₁_P hQ₂_P, hQ₁Q₂, ← edgeSet_subgraphUnion hP₁ hP₂, hunion]
  have hdisjE' : Disjoint E(Q₁) E(P₂') :=
    disjoint_edgeSet_of_inter_singleton (hq₁.mono hP₁) hP₂'_P hV_Q₁_P₂'.subset
  have hu_not_Q₁ : u ∉ V(Q₁) := fun huQ₁ => by
    have hu_in : u ∈ V(Q₁) ∩ V(Q₂) := ⟨huQ₁, hq₂.right_mem⟩
    rw [hinterQ, mem_singleton_iff] at hu_in
    exact hzu hu_in.symm
  have hlt : V(Q₁).ncard < n_min := by
    change V(Q₁).ncard < Nat.find hex
    rw [← hcard]
    exact ncard_lt_ncard
      ⟨hQ₁.vertexSet_mono, fun hsub => hu_not_Q₁ (hsub hp₁.right_mem)⟩
      hp₁.vertexSet_finite
  exact Nat.find_min hex hlt ⟨z, ⟨hP₁.vertexSet_mono hzP₁, hzY⟩, Q₁, P₂',
    hQ₁_P, hP₂'_P, hq₁.mono hP₁, hp₂', hunion', hV_Q₁_P₂', hdisjE', rfl⟩

/-- **Step A**: If `P` is an `S_comp.Ω`-path in `S_comp` (where `S_comp.IsComposition S N`) with
ends
`s, t` and `¬ P ≤ N.G`, then `P` splits into a prefix `L_P ≤ N.G` from `s` to `u ∈ S.Ω.bar`, a
middle subpath `M_P ≤ P` from `u` to `w ∈ S.Ω.bar` (`u ≠ w`) whose first and last edges are in
`E(S.G)`, and a suffix `R_P ≤ N.G` from `t` to `w`. -/
theorem exists_middle_subpath_in_composition {S S_comp : Society α β} {N : Neighborhood α β}
    {P : Graph α β} {s t : α}
    (hcomp : S_comp.IsComposition S N)
    (hP : S_comp.IsOmegaPathWithEnds P s t) (hnot_le : ¬ P ≤ N.G) :
    ∃ u ∈ S.Ω.bar, ∃ w ∈ S.Ω.bar, u ≠ w ∧
      ∃ L_P M_P R_P : Graph α β,
        L_P ≤ P ∧ M_P ≤ P ∧ R_P ≤ P ∧
        IsGraphPathWithEnds N.G L_P s u ∧
        IsGraphPathWithEnds S_comp.G M_P u w ∧
        IsGraphPathWithEnds N.G R_P t w ∧
        V(L_P) ∩ V(M_P) = {u} ∧
        V(R_P) ∩ V(M_P) = {w} ∧
        Disjoint V(L_P) V(R_P) ∧
        (∀ c e, M_P.IsLink e u c → e ∈ E(S.G)) ∧
        (∀ c e, M_P.IsLink e w c → e ∈ E(S.G)) := by
  let Y : Set α := {v ∈ V(P) | ∃ e ∈ E(P) ∩ E(S.G), P.Inc e v}
  obtain ⟨e₀, he₀P, he₀S⟩ := nonempty_edgeSet_inter_of_not_le_right hcomp hP.1 hP.2.1 hnot_le
  obtain ⟨x₀, y₀, hx₀y₀⟩ := P.exists_isLink_of_mem_edgeSet he₀P
  have hx₀Y : x₀ ∈ V(P) ∩ Y := ⟨hx₀y₀.left_mem, hx₀y₀.left_mem, e₀, ⟨he₀P, he₀S⟩, y₀, hx₀y₀⟩
  obtain ⟨u, ⟨huP, _, e_u, ⟨he_uP, he_uS⟩, z_u, hinc_u⟩, L_P, Q_ut,
    hL_P, hQ_ut, hp_L, hp_Q, hunion₁, hinter₁, hdisjE₁, hdisjY₁⟩ :=
    hP.1.exists_first_split_at_mem ⟨x₀, hx₀Y⟩
  have hE_LP_disj : Disjoint E(L_P) E(S.G) := by
    rw [disjoint_left]
    intro e heL heS
    have heP : e ∈ E(P) := hL_P.edgeSet_mono heL
    obtain ⟨x, y, hxyL⟩ := L_P.exists_isLink_of_mem_edgeSet heL
    have hxyP : P.IsLink e x y := hxyL.mono hL_P
    have hxY : x ∈ Y := ⟨hxyP.left_mem, e, ⟨heP, heS⟩, y, hxyP⟩
    have hyY : y ∈ Y := ⟨hxyP.right_mem, e, ⟨heP, heS⟩, x, hxyP.symm⟩
    have hxu : x = u := by
      by_contra hne; exact disjoint_left.mp hdisjY₁ ⟨hxyL.left_mem, hne⟩ hxY
    have hyu : y = u := by
      by_contra hne; exact disjoint_left.mp hdisjY₁ ⟨hxyL.right_mem, hne⟩ hyY
    rw [hxu, hyu] at hxyP
    exact hP.1.not_isLoopAt heP u (hxyP.mono hP.1.le)
  have hLP_N : L_P ≤ N.G := by
    have hLP_comp : L_P ≤ S_comp.G := hL_P.trans hP.1.le
    rw [(Compatible.of_le_le hLP_comp hcomp.1.1.2.1).le_iff]
    have hEL : E(L_P) ⊆ E(N.G) := fun e heL => by
      have he_comp : e ∈ E(S_comp.G) := hLP_comp.edgeSet_mono heL
      rw [← hcomp.1.1.2.2.2.1] at he_comp
      exact he_comp.resolve_left (disjoint_left.mp hE_LP_disj heL)
    refine ⟨fun v hvL => ?_, hEL⟩
    by_cases hsu : s = u
    · subst hsu
      rcases hp_L with ⟨_, W, hW, hVL, _⟩
      cases W with
      | nil _ =>
        simp only [hVL, GraphWalk.support, List.mem_cons, List.not_mem_nil, or_false,
          mem_ofPred_eq] at hvL
        subst hvL
        exact N.bar_subset (hcomp.2.1 ▸ hP.2.2.1)
      | @cons _ w_c _ f_c _ W' =>
        exact ((List.nodup_cons.mp hW).1 W'.end_mem_support).elim
    · obtain ⟨e, heL, w_e, hvw⟩ := hp_L.exists_inc_of_mem_of_ne hsu hvL
      obtain ⟨a_e, b_e, habN⟩ := N.G.exists_isLink_of_mem_edgeSet (hEL heL)
      rcases (hvw.mono hLP_comp).left_eq_or_eq (habN.mono hcomp.1.1.2.1) with rfl | rfl
      · exact habN.left_mem
      · exact habN.right_mem
  have he_u_Q : e_u ∈ E(Q_ut) := by
    have he_u_union : e_u ∈ E(L_P) ∪ E(Q_ut) := by
      rw [← edgeSet_subgraphUnion hL_P hQ_ut, hunion₁]; exact he_uP
    exact he_u_union.resolve_left fun h => disjoint_left.mp hE_LP_disj h he_uS
  have hu_Q_Y : u ∈ V(Q_ut) ∩ Y := ⟨hp_Q.left_mem, huP, e_u, ⟨he_uP, he_uS⟩, z_u, hinc_u⟩
  obtain ⟨w, ⟨hwQ, hwP, e_w, ⟨he_wP, he_wS⟩, z_w, hinc_w⟩, R_P, M_P',
    hR_Q, hM_Q, hp_R, hp_M', hunion₂, hinter₂, hdisjE₂, hdisjY₂⟩ :=
    hp_Q.symm.exists_first_split_at_mem ⟨u, hu_Q_Y⟩
  have hR_P : R_P ≤ P := hR_Q.trans hQ_ut
  have hM_P : M_P' ≤ P := hM_Q.trans hQ_ut
  have hE_RP_disj : Disjoint E(R_P) E(S.G) := by
    rw [disjoint_left]
    intro e heR heS
    have heP : e ∈ E(P) := hR_P.edgeSet_mono heR
    obtain ⟨x, y, hxyR⟩ := R_P.exists_isLink_of_mem_edgeSet heR
    have hxyP : P.IsLink e x y := hxyR.mono hR_P
    have hxY : x ∈ Y := ⟨hxyP.left_mem, e, ⟨heP, heS⟩, y, hxyP⟩
    have hyY : y ∈ Y := ⟨hxyP.right_mem, e, ⟨heP, heS⟩, x, hxyP.symm⟩
    have hxw : x = w := by
      by_contra hne; exact disjoint_left.mp hdisjY₂ ⟨hxyR.left_mem, hne⟩ hxY
    have hyw : y = w := by
      by_contra hne; exact disjoint_left.mp hdisjY₂ ⟨hxyR.right_mem, hne⟩ hyY
    rw [hxw, hyw] at hxyP
    exact hP.1.not_isLoopAt heP w (hxyP.mono hP.1.le)
  have hRP_N : R_P ≤ N.G := by
    have hRP_comp : R_P ≤ S_comp.G := hR_P.trans hP.1.le
    rw [(Compatible.of_le_le hRP_comp hcomp.1.1.2.1).le_iff]
    have hER : E(R_P) ⊆ E(N.G) := fun e heR => by
      have he_comp : e ∈ E(S_comp.G) := hRP_comp.edgeSet_mono heR
      rw [← hcomp.1.1.2.2.2.1] at he_comp
      exact he_comp.resolve_left (disjoint_left.mp hE_RP_disj heR)
    refine ⟨fun v hvR => ?_, hER⟩
    by_cases htw : t = w
    · subst htw
      rcases hp_R with ⟨_, W, hW, hVR, _⟩
      cases W with
      | nil _ =>
        simp only [hVR, GraphWalk.support, List.mem_cons, List.not_mem_nil, or_false,
          mem_ofPred_eq] at hvR
        subst hvR
        exact N.bar_subset (hcomp.2.1 ▸ hP.2.2.2)
      | @cons _ w_c _ f_c _ W' =>
        exact ((List.nodup_cons.mp hW).1 W'.end_mem_support).elim
    · obtain ⟨e, heR, w_e, hvw⟩ := hp_R.exists_inc_of_mem_of_ne htw hvR
      obtain ⟨a_e, b_e, habN⟩ := N.G.exists_isLink_of_mem_edgeSet (hER heR)
      rcases (hvw.mono hRP_comp).left_eq_or_eq (habN.mono hcomp.1.1.2.1) with rfl | rfl
      · exact habN.left_mem
      · exact habN.right_mem
  have he_u_M : e_u ∈ E(M_P') := by
    have he_u_union : e_u ∈ E(R_P) ∪ E(M_P') := by
      rw [← edgeSet_subgraphUnion hR_Q hM_Q, hunion₂]; exact he_u_Q
    exact he_u_union.resolve_left fun h => disjoint_left.mp hE_RP_disj h he_uS
  have he_w_Q : e_w ∈ E(Q_ut) := by
    have he_w_union : e_w ∈ E(L_P) ∪ E(Q_ut) := by
      rw [← edgeSet_subgraphUnion hL_P hQ_ut, hunion₁]; exact he_wP
    exact he_w_union.resolve_left fun h => disjoint_left.mp hE_LP_disj h he_wS
  have he_w_M : e_w ∈ E(M_P') := by
    have he_w_union : e_w ∈ E(R_P) ∪ E(M_P') := by
      rw [← edgeSet_subgraphUnion hR_Q hM_Q, hunion₂]; exact he_w_Q
    exact he_w_union.resolve_left fun h => disjoint_left.mp hE_RP_disj h he_wS
  have hp_M : IsGraphPathWithEnds P M_P' u w := (hp_M'.mono hQ_ut).symm
  have huw : u ≠ w := by
    rintro rfl
    rcases hp_M with ⟨_, W, hW, _, hEM⟩
    cases W with
    | nil _ =>
      simp only [hEM, GraphWalk.edges, List.not_mem_nil, mem_ofPred_eq] at he_u_M
    | @cons _ w_c _ f_c _ W' =>
      exact (List.nodup_cons.mp hW).1 W'.end_mem_support
  have hu_VS : u ∈ V(S.G) := by
    obtain ⟨a_e, b_e, habS⟩ := S.G.exists_isLink_of_mem_edgeSet he_uS
    rcases (hinc_u.mono hP.1.le).left_eq_or_eq (habS.mono hcomp.1.1.1) with rfl | rfl
    · exact habS.left_mem
    · exact habS.right_mem
  have hw_VS : w ∈ V(S.G) := by
    obtain ⟨a_e, b_e, habS⟩ := S.G.exists_isLink_of_mem_edgeSet he_wS
    rcases (hinc_w.mono hP.1.le).left_eq_or_eq (habS.mono hcomp.1.1.1) with rfl | rfl
    · exact habS.left_mem
    · exact habS.right_mem
  have hu_bar : u ∈ S.Ω.bar := by
    rw [hcomp.2.2.2]; exact ⟨hu_VS, hLP_N.vertexSet_mono hp_L.right_mem⟩
  have hw_bar : w ∈ S.Ω.bar := by
    rw [hcomp.2.2.2]; exact ⟨hw_VS, hRP_N.vertexSet_mono hp_R.right_mem⟩
  have hinter_LM : V(L_P) ∩ V(M_P') = {u} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hp_L.right_mem, hp_M.left_mem⟩)
    rw [← hinter₁]
    exact inter_subset_inter_right _ hM_Q.vertexSet_mono
  have hdisj_LR : Disjoint V(L_P) V(R_P) := by
    rw [disjoint_left]
    intro z hzL hzR
    have hzu : z = u := by
      have hz_in : z ∈ V(L_P) ∩ V(Q_ut) := ⟨hzL, hR_Q.vertexSet_mono hzR⟩
      rwa [hinter₁, mem_singleton_iff] at hz_in
    subst hzu
    have hu_in : z ∈ V(R_P) ∩ V(M_P') := ⟨hzR, hp_M.left_mem⟩
    rw [hinter₂, mem_singleton_iff] at hu_in
    exact huw hu_in
  refine ⟨u, hu_bar, w, hw_bar, huw, L_P, M_P', R_P, hL_P, hM_P, hR_P,
    (hp_L.mono hP.1.le).of_le hLP_N, hp_M.mono hP.1.le, (hp_R.mono (hQ_ut.trans hP.1.le)).of_le
        hRP_N,
    hinter_LM, hinter₂, hdisj_LR, ?_, ?_⟩
  · intro c e hlink_M
    have hinc_u_M : M_P'.Inc e_u u := ⟨z_u, (hM_P.isLink_iff he_u_M).mpr hinc_u⟩
    have he_eq : e = e_u :=
      hp_M.inc_left_unique hlink_M.edge_mem he_u_M ⟨c, hlink_M⟩ hinc_u_M
    exact he_eq ▸ he_uS
  · intro c e hlink_M
    have hinc_w_M : M_P'.Inc e_w w := ⟨z_w, (hM_P.isLink_iff he_w_M).mpr hinc_w⟩
    have he_eq : e = e_w :=
      hp_M.symm.inc_left_unique hlink_M.edge_mem he_w_M ⟨c, hlink_M⟩ hinc_w_M
    exact he_eq ▸ he_wS

/-- If `x, y ∈ Ω.bar \ W` (`x ≠ y`) have `Disjoint (Ω.interval x y) W ∨ Disjoint (Ω.interval y x)
W`,
then `x` and `y` belong to the exact same open intervals between vertices of `W`. -/
theorem mem_interval_iff_of_disjoint_interval {Ω : CyclicPerm α} {W : Set α} {x y : α}
    (hx_bar : x ∈ Ω.bar) (hy_bar : y ∈ Ω.bar) (hxy : x ≠ y)
    (hxW : x ∉ W) (hyW : y ∉ W)
    (hdisj : Disjoint (Ω.interval x y) W ∨ Disjoint (Ω.interval y x) W)
    {u v : α} (huW : u ∈ W) (hvW : v ∈ W) :
    x ∈ Ω.interval u v ↔ y ∈ Ω.interval u v := by
  have haux : ∀ {x₁ y₁ : α}, x₁ ∈ Ω.bar → y₁ ∈ Ω.bar → x₁ ≠ y₁ → x₁ ∉ W → y₁ ∉ W →
      (Disjoint (Ω.interval x₁ y₁) W ∨ Disjoint (Ω.interval y₁ x₁) W) →
      x₁ ∈ Ω.interval u v → y₁ ∈ Ω.interval u v := by
    intro x₁ y₁ hx₁_bar hy₁_bar hx₁y₁ hx₁W hy₁W hdisj₁ hx₁_uv
    by_contra hy₁_not_uv
    obtain ⟨_, h13, _, hu_bar, _, hv_bar, _⟩ := Ω.isClockwise3_iff.mp hx₁_uv.2
    have huv : u ≠ v := h13
    have hy₁u : y₁ ≠ u := fun h => hy₁W (h ▸ huW)
    have hy₁v : y₁ ≠ v := fun h => hy₁W (h ▸ hvW)
    have hy₁_vu : y₁ ∈ Ω.interval v u :=
      (Ω.mem_interval_or_interval_swap hu_bar hv_bar hy₁_bar huv hy₁u hy₁v).resolve_left hy₁_not_uv
    have hcr : Ω.Crosses x₁ y₁ u v :=
      (Ω.crosses_iff_interval.mpr (Or.inl ⟨hx₁_uv, hy₁_vu⟩)).symm
    rcases Ω.crosses_iff_interval.mp hcr with ⟨hu_xy, hv_yx⟩ | ⟨hv_xy, hu_yx⟩
    · rcases hdisj₁ with hd | hd
      · exact disjoint_left.mp hd hu_xy huW
      · exact disjoint_left.mp hd hv_yx hvW
    · rcases hdisj₁ with hd | hd
      · exact disjoint_left.mp hd hv_xy hvW
      · exact disjoint_left.mp hd hu_yx huW
  exact ⟨haux hx_bar hy_bar hxy hxW hyW hdisj,
    haux hy_bar hx_bar hxy.symm hyW hxW hdisj.symm⟩

/-- Under the hypotheses of `mem_interval_iff_of_disjoint_interval`, replacing `x` by `y` on
`W ∪ {x}` preserves and reflects `Ω.Crosses`. -/
theorem crosses_iff_of_disjoint_interval {Ω : CyclicPerm α} {W : Set α} {x y : α}
    (hx_bar : x ∈ Ω.bar) (hy_bar : y ∈ Ω.bar) (hxy : x ≠ y)
    (hxW : x ∉ W) (hyW : y ∉ W)
    (hdisj : Disjoint (Ω.interval x y) W ∨ Disjoint (Ω.interval y x) W)
    {v₁ v₃ v₂ v₄ : α}
    (hv₁ : v₁ ∈ W ∪ {x}) (hv₃ : v₃ ∈ W ∪ {x}) (hv₂ : v₂ ∈ W ∪ {x}) (hv₄ : v₄ ∈ W ∪ {x}) :
    letI := Classical.decEq α
    Ω.Crosses v₁ v₃ v₂ v₄ ↔
      Ω.Crosses (if v₁ = x then y else v₁) (if v₃ = x then y else v₃)
        (if v₂ = x then y else v₂) (if v₄ = x then y else v₄) := by
  classical
  have hsingle : ∀ {a b c : α}, a ∈ W → b ∈ W → c ∈ W →
      (Ω.Crosses a b c x ↔ Ω.Crosses a b c y) := by
    intro a b c ha hb hc
    rw [Ω.crosses_iff_interval, Ω.crosses_iff_interval,
      mem_interval_iff_of_disjoint_interval hx_bar hy_bar hxy hxW hyW hdisj ha hb,
      mem_interval_iff_of_disjoint_interval hx_bar hy_bar hxy hxW hyW hdisj hb ha]
  have hnot_eq : ∀ {a b c d : α}, Ω.Crosses a b c d →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d h
    rcases h with h | h
    · obtain ⟨h12, h13, h14, h23, h24, h34, _⟩ := Ω.isClockwise4_iff.mp h
      exact ⟨h13, h12, h14, h23.symm, h34, h24⟩
    · obtain ⟨h12, h13, h14, h23, h24, h34, _⟩ := Ω.isClockwise4_iff.mp h
      exact ⟨h24.symm, h34.symm, h14.symm, h23, h12.symm, h13.symm⟩
  by_cases h1 : v₁ = x <;> by_cases h3 : v₃ = x <;> by_cases h2 : v₂ = x <;> by_cases h4 : v₄ = x
  · subst h1 h3; exact ⟨fun h => ((hnot_eq h).1 rfl).elim, fun h => ((hnot_eq h).1 rfl).elim⟩
  · subst h1 h3; exact ⟨fun h => ((hnot_eq h).1 rfl).elim, fun h => ((hnot_eq h).1 rfl).elim⟩
  · subst h1 h3; exact ⟨fun h => ((hnot_eq h).1 rfl).elim, fun h => ((hnot_eq h).1 rfl).elim⟩
  · subst h1 h3; exact ⟨fun h => ((hnot_eq h).1 rfl).elim, fun h => ((hnot_eq h).1 rfl).elim⟩
  · subst h1 h2; exact ⟨fun h => ((hnot_eq h).2.1 rfl).elim, fun h => ((hnot_eq h).2.1 rfl).elim⟩
  · subst h1 h2; exact ⟨fun h => ((hnot_eq h).2.1 rfl).elim, fun h => ((hnot_eq h).2.1 rfl).elim⟩
  · subst h1 h4; exact ⟨fun h => ((hnot_eq h).2.2.1 rfl).elim, fun h =>
        ((hnot_eq h).2.2.1 rfl).elim⟩
  · subst h1
    have hv₃W : v₃ ∈ W := hv₃.resolve_right h3
    have hv₂W : v₂ ∈ W := hv₂.resolve_right h2
    have hv₄W : v₄ ∈ W := hv₄.resolve_right h4
    rw [ite_eq_left rfl, ite_eq_right h3, ite_eq_right h2, ite_eq_right h4]
    exact ⟨fun h => ((hsingle hv₂W hv₄W hv₃W).mp h.symm.swap_right).swap_right.symm,
      fun h => ((hsingle hv₂W hv₄W hv₃W).mpr h.symm.swap_right).swap_right.symm⟩
  · subst h3 h2; exact ⟨fun h => ((hnot_eq h).2.2.2.1 rfl).elim, fun h =>
        ((hnot_eq h).2.2.2.1 rfl).elim⟩
  · subst h3 h2; exact ⟨fun h => ((hnot_eq h).2.2.2.1 rfl).elim, fun h =>
        ((hnot_eq h).2.2.2.1 rfl).elim⟩
  · subst h3 h4; exact ⟨fun h => ((hnot_eq h).2.2.2.2.1 rfl).elim, fun h =>
        ((hnot_eq h).2.2.2.2.1 rfl).elim⟩
  · subst h3
    have hv₁W : v₁ ∈ W := hv₁.resolve_right h1
    have hv₂W : v₂ ∈ W := hv₂.resolve_right h2
    have hv₄W : v₄ ∈ W := hv₄.resolve_right h4
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h2, ite_eq_right h4]
    exact ⟨fun h => ((hsingle hv₂W hv₄W hv₁W).mp h.symm).symm,
      fun h => ((hsingle hv₂W hv₄W hv₁W).mpr h.symm).symm⟩
  · subst h2 h4; exact ⟨fun h => ((hnot_eq h).2.2.2.2.2 rfl).elim, fun h =>
        ((hnot_eq h).2.2.2.2.2 rfl).elim⟩
  · subst h2
    have hv₁W : v₁ ∈ W := hv₁.resolve_right h1
    have hv₃W : v₃ ∈ W := hv₃.resolve_right h3
    have hv₄W : v₄ ∈ W := hv₄.resolve_right h4
    rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left rfl, ite_eq_right h4]
    exact ⟨fun h => ((hsingle hv₁W hv₃W hv₄W).mp h.swap_right).swap_right,
      fun h => ((hsingle hv₁W hv₃W hv₄W).mpr h.swap_right).swap_right⟩
  · subst h4
    have hv₁W : v₁ ∈ W := hv₁.resolve_right h1
    have hv₃W : v₃ ∈ W := hv₃.resolve_right h3
    have hv₂W : v₂ ∈ W := hv₂.resolve_right h2
    rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, ite_eq_left rfl]
    exact hsingle hv₁W hv₃W hv₂W
  · rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, ite_eq_right h4]

/-- **Step B reduction step**: If `P ∈ P_set` (with ends `s, t`) in a crooked transaction `P_set` of
`S` splits at two distinct internal boundary vertices `x, y ∈ pathInternalVerts S.G P ∩ S.Ω.bar`
into `P_left` (`s` to `x`), `Q` (`x` to `y`), and `P_right` (`y` to `t`), and one of the open
intervals `S.Ω.interval x y` or `S.Ω.interval y x` is disjoint from `S.transactionEnds P_set`, then
at least one of `(P_set \ {P}) ∪ {P_left}`, `(P_set \ {P}) ∪ {P_right}`, or
`(P_set \ {P}) ∪ {P_left, P_right}` is a crooked transaction of `S` (with cardinality
`≥ P_set.ncard` and strictly fewer edges in `transactionUnion`). -/
theorem exists_crooked_drop_middle_of_empty_interval {S : Society α β}
    {P_set : Set (Graph α β)} {P P_left Q P_right : Graph α β} {s t x y : α}
    (hcrooked : S.IsCrookedTransaction P_set) (hP_in : P ∈ P_set)
    (hP_ends : S.IsOmegaPathWithEnds P s t)
    (hx : x ∈ pathInternalVerts S.G P ∩ S.Ω.bar)
    (hy : y ∈ pathInternalVerts S.G P ∩ S.Ω.bar) (hxy : x ≠ y)
    (hP_left : P_left ≤ P) (hQ : Q ≤ P) (hP_right : P_right ≤ P)
    (hp_left : IsGraphPathWithEnds P P_left s x)
    (hp_Q : IsGraphPathWithEnds P Q x y)
    (hp_right : IsGraphPathWithEnds P P_right y t)
    (hinter_LQ : V(P_left) ∩ V(Q) = {x})
    (hinter_QR : V(Q) ∩ V(P_right) = {y})
    (hdisj_LR : Disjoint V(P_left) V(P_right))
    (hdisj_int : Disjoint (S.Ω.interval x y) (S.transactionEnds P_set) ∨
      Disjoint (S.Ω.interval y x) (S.transactionEnds P_set)) :
    ∃ P_set' : Set (Graph α β),
      (P_set' = (P_set \ {P}) ∪ {P_left} ∨
        P_set' = (P_set \ {P}) ∪ {P_right} ∨
        P_set' = (P_set \ {P}) ∪ {P_left, P_right}) ∧
      S.IsCrookedTransaction P_set' ∧
      P_set.ncard ≤ P_set'.ncard ∧
      E(S.transactionUnion P_set').ncard < E(S.transactionUnion P_set).ncard := by
  classical
  obtain ⟨A, B, hfence⟩ := hcrooked.1
  let W := S.transactionEnds P_set
  have hx_ne_s : x ≠ s := fun h => hx.1.2 (h ▸ ⟨t, hP_ends.1⟩)
  have hx_ne_t : x ≠ t := fun h => hx.1.2 (h ▸ ⟨s, hP_ends.1.symm⟩)
  have hy_ne_s : y ≠ s := fun h => hy.1.2 (h ▸ ⟨t, hP_ends.1⟩)
  have hy_ne_t : y ≠ t := fun h => hy.1.2 (h ▸ ⟨s, hP_ends.1.symm⟩)
  have hP_left_ends : S.IsOmegaPathWithEnds P_left s x :=
    ⟨hp_left.mono hP_ends.1.le, hx_ne_s.symm, hP_ends.2.2.1, hx.2⟩
  have hP_right_ends : S.IsOmegaPathWithEnds P_right y t :=
    ⟨hp_right.mono hP_ends.1.le, hy_ne_t, hy.2, hP_ends.2.2.2⟩
  have hx_not_W : x ∉ W := by
    rintro ⟨R, hR, d, hR_xd⟩
    by_cases hRP : R = P
    · exact hx.1.2 (hRP ▸ ⟨d, hR_xd.1⟩)
    · exact disjoint_left.mp (hfence.1.2 hR hP_in hRP) hR_xd.1.left_mem hx.1.1
  have hy_not_W : y ∉ W := by
    rintro ⟨R, hR, d, hR_yd⟩
    by_cases hRP : R = P
    · exact hy.1.2 (hRP ▸ ⟨d, hR_yd.1⟩)
    · exact disjoint_left.mp (hfence.1.2 hR hP_in hRP) hR_yd.1.left_mem hy.1.1
  have hR_le : ∀ R ∈ P_set, R ≤ S.G := fun R hR => by
    obtain ⟨_, _, h⟩ := hfence.1.1 R hR; exact h.1.le
  have hP_le : P ≤ S.G := hP_ends.1.le
  have hPL_le : P_left ≤ S.G := hP_left.trans hP_le
  have hPR_le : P_right ≤ S.G := hP_right.trans hP_le
  have hPL_not_diff : P_left ∉ P_set \ {P} := fun h =>
    disjoint_left.mp (hfence.1.2 h.1 hP_in h.2) hp_left.left_mem hP_ends.1.left_mem
  have hPR_not_diff : P_right ∉ P_set \ {P} := fun h =>
    disjoint_left.mp (hfence.1.2 h.1 hP_in h.2) hp_right.right_mem hP_ends.1.right_mem
  have hPL_ne_PR : P_left ≠ P_right := fun h =>
    disjoint_left.mp hdisj_LR hp_left.left_mem (h ▸ hp_left.left_mem)
  have hfin_P : P_set.Finite := hfence.1.finite S
  have hfin_diff : (P_set \ {P}).Finite := hfin_P.sdiff
  obtain ⟨e_Q, he_Q, _⟩ := hp_Q.exists_inc_left_of_ne hxy
  have hdisj_EQ_L : Disjoint E(Q) E(P_left) :=
    disjoint_edgeSet_of_inter_singleton hp_Q hP_left (by rw [inter_comm, hinter_LQ])
  have hdisj_EQ_R : Disjoint E(Q) E(P_right) :=
    disjoint_edgeSet_of_inter_singleton hp_Q hP_right hinter_QR.subset
  have hcard_and_lt : ∀ {P_set' : Set (Graph α β)},
      (P_set' = (P_set \ {P}) ∪ {P_left} ∨
        P_set' = (P_set \ {P}) ∪ {P_right} ∨
        P_set' = (P_set \ {P}) ∪ {P_left, P_right}) →
      P_set.ncard ≤ P_set'.ncard ∧
      E(S.transactionUnion P_set').ncard < E(S.transactionUnion P_set).ncard := by
    intro P_set' hor
    have hcard_le : P_set.ncard ≤ P_set'.ncard := by
      rcases hor with rfl | rfl | rfl
      · rw [union_comm, ← insert_eq, ncard_insert_of_notMem hPL_not_diff hfin_diff,
          ncard_sdiff_singleton_add_one hP_in hfin_P]
      · rw [union_comm, ← insert_eq, ncard_insert_of_notMem hPR_not_diff hfin_diff,
          ncard_sdiff_singleton_add_one hP_in hfin_P]
      · have hset_eq : (P_set \ {P}) ∪ {P_left, P_right} =
            insert P_left (insert P_right (P_set \ {P})) := by
          ext R; aesop
        rw [hset_eq,
          ncard_insert_of_notMem (by simp [hPL_ne_PR, hPL_not_diff]) (hfin_diff.insert P_right),
          ncard_insert_of_notMem hPR_not_diff hfin_diff,
          ncard_sdiff_singleton_add_one hP_in hfin_P]
        omega
    have hR'_le : ∀ R ∈ P_set', R ≤ S.G := by
      intro R hR
      rcases hor with rfl | rfl | rfl
      · rcases hR with hR | rfl; exacts [hR_le R hR.1, hPL_le]
      · rcases hR with hR | rfl; exacts [hR_le R hR.1, hPR_le]
      · rcases hR with hR | rfl | rfl; exacts [hR_le R hR.1, hPL_le, hPR_le]
    have hsub_each : ∀ R ∈ P_set', E(R) ⊆ E(S.transactionUnion P_set) ∧ e_Q ∉ E(R) := by
      intro R hR
      have hcases : R ∈ P_set \ {P} ∨ R = P_left ∨ R = P_right := by
        rcases hor with rfl | rfl | rfl
        · rcases hR with h | rfl; exacts [Or.inl h, Or.inr (Or.inl rfl)]
        · rcases hR with h | rfl; exacts [Or.inl h, Or.inr (Or.inr rfl)]
        · exact hR
      rcases hcases with hR_diff | rfl | rfl
      · refine ⟨fun e he => ?_, fun he_QR => ?_⟩
        · rw [Society.transactionUnion, edgeSet_subgraphSUnion hR_le, mem_iUnion₂]
          exact ⟨R, hR_diff.1, he⟩
        · obtain ⟨u₁, v₁, huvQ⟩ := Q.exists_isLink_of_mem_edgeSet he_Q
          obtain ⟨u₂, v₂, huvR⟩ := R.exists_isLink_of_mem_edgeSet he_QR
          have hne_PR : P ≠ R := fun h => hR_diff.2 h.symm
          rcases (huvQ.mono (hQ.trans hP_le)).left_eq_or_eq (huvR.mono (hR_le R hR_diff.1))
            with rfl | rfl
          · exact disjoint_left.mp (hfence.1.2 hP_in hR_diff.1 hne_PR)
              (hQ.vertexSet_mono huvQ.left_mem) huvR.left_mem
          · exact disjoint_left.mp (hfence.1.2 hP_in hR_diff.1 hne_PR)
              (hQ.vertexSet_mono huvQ.left_mem) huvR.right_mem
      · refine ⟨fun e he => ?_, disjoint_left.mp hdisj_EQ_L he_Q⟩
        rw [Society.transactionUnion, edgeSet_subgraphSUnion hR_le, mem_iUnion₂]
        exact ⟨P, hP_in, hP_left.edgeSet_mono he⟩
      · refine ⟨fun e he => ?_, disjoint_left.mp hdisj_EQ_R he_Q⟩
        rw [Society.transactionUnion, edgeSet_subgraphSUnion hR_le, mem_iUnion₂]
        exact ⟨P, hP_in, hP_right.edgeSet_mono he⟩
    have hE_sub : E(S.transactionUnion P_set') ⊆ E(S.transactionUnion P_set) := by
      rw [Society.transactionUnion, edgeSet_subgraphSUnion hR'_le]
      intro e he; rw [mem_iUnion₂] at he
      rcases he with ⟨R, hR, heR⟩
      exact (hsub_each R hR).1 heR
    have heQ_in_U : e_Q ∈ E(S.transactionUnion P_set) := by
      rw [Society.transactionUnion, edgeSet_subgraphSUnion hR_le, mem_iUnion₂]
      exact ⟨P, hP_in, hQ.edgeSet_mono he_Q⟩
    have heQ_not_U' : e_Q ∉ E(S.transactionUnion P_set') := by
      rw [Society.transactionUnion, edgeSet_subgraphSUnion hR'_le, mem_iUnion₂]
      rintro ⟨R, hR, heR⟩
      exact (hsub_each R hR).2 heR
    have hEU_fin : E(S.transactionUnion P_set).Finite :=
      S.finite_E.subset (subgraphSUnion_le hR_le).edgeSet_mono
    exact ⟨hcard_le,
      ncard_lt_ncard ⟨hE_sub, fun hall => heQ_not_U' (hall heQ_in_U)⟩ hEU_fin⟩
  let Q_x := section9SingleVertex S.G x
  have hatt_x : S.IsAttachmentWithEnds P_set Q_x x x :=
    isAttachmentWithEnds_section9SingleVertex S hfence.1 hP_in hx.1 hx.2
  by_cases hexch : S.IsExchangeableAttachment P_set Q_x
  · rcases hexch with ⟨_, L, L', ⟨hL_in, b, u, a₁, b₁, hatt_bu, hbL, hL_ends, Q_sub, hQ_or, rfl⟩,
        hcr'⟩
    have hbx : b = x := by
      have hbQ : b ∈ V(Q_x) := hatt_bu.1.left_mem
      rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at hbQ
    have hux : u = x := by
      have huQ : u ∈ V(Q_x) := hatt_bu.1.right_mem
      rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at huQ
    rcases hbx.symm with rfl; rcases hux.symm with rfl
    have hLP : L = P := by
      by_contra hne; exact disjoint_left.mp (hfence.1.2 hL_in hP_in hne) hbL hx.1.1
    subst hLP
    let L' := subgraphUnion S.G Q_x Q_sub
    let P_set_L := (P_set \ {L}) ∪ {L'}
    have hL'_not_diff : L' ∉ P_set \ {L} :=
      Society.IsAttachmentWithEnds.subgraphUnion_not_mem_sdiff S hfence.1 hatt_bu hL_in hbL
    have hne_L' : ∀ {R : Graph α β}, R ∈ P_set \ {L} → R ≠ L' :=
      fun hR h => hL'_not_diff (h ▸ hR)
    have hex_end : ∃ e_end : α, (e_end = s ∨ e_end = t) ∧ S.IsOmegaPathWithEnds L' x e_end := by
      have hpair := hL_ends.1.pair_ends_eq hP_ends.1
      rcases hQ_or with hQ_xa₁ | hQ_xb₁
      · have ha₁_in : a₁ ∈ ({s, t} : Set α) := by rw [← hpair]; simp
        exact ⟨a₁, by simpa using ha₁_in,
          hatt_bu.isOmegaPathWithEnds_subgraphUnion S hL_in hbL hL_ends hQ_xa₁ (Or.inl rfl)⟩
      · have hb₁_in : b₁ ∈ ({s, t} : Set α) := by rw [← hpair]; simp
        exact ⟨b₁, by simpa using hb₁_in,
          hatt_bu.isOmegaPathWithEnds_subgraphUnion S hL_in hbL hL_ends hQ_xb₁ (Or.inr rfl)⟩
    obtain ⟨e_end, he_end_or, hL'_ends⟩ := hex_end
    rcases he_end_or with rfl | rfl
    · -- Replace `L'` (ends `x, s`) with `P_left` (ends `s, x`) via `f_v = id`.
      let f_P : Graph α β → Graph α β := fun R => if R = L' then P_left else R
      have hfP_diff : ∀ {R : Graph α β}, R ∈ P_set \ {L} → f_P R = R :=
        fun hR => ite_eq_right (hne_L' hR)
      have hfP_L' : f_P L' = P_left := ite_eq_left rfl
      have hcr_PL : S.IsCrookedTransaction (f_P '' P_set_L) := by
        refine (isCrookedTransaction_of_end_map hcr' (f_P := f_P) (f_v := id) ?_ ?_
          (injOn_id _) (fun _ _ _ _ _ _ _ _ => Iff.rfl)).1
        · rintro R (hR | rfl) a b hR_ab
          · rw [hfP_diff hR]; exact hR_ab
          · rw [hfP_L']
            rcases hL'_ends.ends_eq S hR_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hP_left_ends.symm S
            · exact hP_left_ends
        · rintro R₁ (hR₁ | rfl) R₂ (hR₂ | rfl) hne
          · rw [hfP_diff hR₁, hfP_diff hR₂]
            exact hfence.1.2 hR₁.1 hR₂.1 hne
          · rw [hfP_diff hR₁, hfP_L']
            exact (hfence.1.2 hR₁.1 hL_in hR₁.2).mono_right hP_left.vertexSet_mono
          · rw [hfP_L', hfP_diff hR₂]
            exact (hfence.1.2 hL_in hR₂.1 (Ne.symm hR₂.2)).mono_left hP_left.vertexSet_mono
          · exact (hne rfl).elim
      have himg_eq : f_P '' P_set_L = (P_set \ {L}) ∪ {P_left} := by
        ext R; simp only [P_set_L, image_union, image_singleton, hfP_L', mem_union,
          mem_image, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro (⟨R₀, hR₀, rfl⟩ | rfl)
          · rw [hfP_diff hR₀]; exact Or.inl hR₀
          · exact Or.inr rfl
        · rintro (hR | rfl)
          · exact Or.inl ⟨R, hR, hfP_diff hR⟩
          · exact Or.inr rfl
      rw [himg_eq] at hcr_PL
      obtain ⟨hcard, hlt⟩ := hcard_and_lt (Or.inl rfl)
      exact ⟨(P_set \ {L}) ∪ {P_left}, Or.inl rfl, hcr_PL, hcard, hlt⟩
    -- Replace `L'` (ends `x, t`) with `P_right` (ends `y, t`) via `f_v z := if z = x then y else
    -- z`.
    · let f_P : Graph α β → Graph α β := fun R => if R = L' then P_right else R
      let f_v : α → α := fun z => if z = x then y else z
      have hfP_diff : ∀ {R : Graph α β}, R ∈ P_set \ {L} → f_P R = R :=
        fun hR => ite_eq_right (hne_L' hR)
      have hfP_L' : f_P L' = P_right := ite_eq_left rfl
      have hWL_sub : S.transactionEnds P_set_L ⊆ W ∪ {x} := by
        rintro z ⟨R, hR | rfl, d, hR_zd⟩
        · exact Or.inl ⟨R, hR.1, d, hR_zd⟩
        · rcases hL'_ends.ends_eq S hR_zd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨L, hL_in, s, hP_ends.symm S⟩
      have hcr_PR : S.IsCrookedTransaction (f_P '' P_set_L) := by
        refine (isCrookedTransaction_of_end_map hcr' (f_P := f_P) (f_v := f_v) ?_ ?_ ?_ ?_).1
        · rintro R (hR | rfl) a b hR_ab
          · have haW : a ∈ W := ⟨R, hR.1, b, hR_ab⟩
            have hbW : b ∈ W := ⟨R, hR.1, a, hR_ab.symm S⟩
            have hax : a ≠ x := fun h => hx_not_W (h ▸ haW)
            have hbx : b ≠ x := fun h => hx_not_W (h ▸ hbW)
            rw [hfP_diff hR]
            change S.IsOmegaPathWithEnds R (if a = x then y else a) (if b = x then y else b)
            rw [ite_eq_right hax, ite_eq_right hbx]
            exact hR_ab
          · rw [hfP_L']
            change S.IsOmegaPathWithEnds P_right (if a = x then y else a) (if b = x then y else b)
            rcases hL'_ends.ends_eq S hR_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [ite_eq_left rfl, ite_eq_right hx_ne_t.symm]
              exact hP_right_ends
            · rw [ite_eq_right hx_ne_t.symm, ite_eq_left rfl]
              exact hP_right_ends.symm S
        · rintro R₁ (hR₁ | rfl) R₂ (hR₂ | rfl) hne
          · rw [hfP_diff hR₁, hfP_diff hR₂]
            exact hfence.1.2 hR₁.1 hR₂.1 hne
          · rw [hfP_diff hR₁, hfP_L']
            exact (hfence.1.2 hR₁.1 hL_in hR₁.2).mono_right hP_right.vertexSet_mono
          · rw [hfP_L', hfP_diff hR₂]
            exact (hfence.1.2 hL_in hR₂.1 (Ne.symm hR₂.2)).mono_left hP_right.vertexSet_mono
          · exact (hne rfl).elim
        · intro z₁ hz₁ z₂ hz₂ heq
          rcases hWL_sub hz₁ with hz₁W | hz₁_eq <;> rcases hWL_sub hz₂ with hz₂W | hz₂_eq
          · have h1 : z₁ ≠ x := fun h => hx_not_W (h ▸ hz₁W)
            have h2 : z₂ ≠ x := fun h => hx_not_W (h ▸ hz₂W)
            change (if z₁ = x then y else z₁) = (if z₂ = x then y else z₂) at heq
            rw [ite_eq_right h1, ite_eq_right h2] at heq
            exact heq
          · rw [mem_singleton_iff] at hz₂_eq
            have h1 : z₁ ≠ x := fun h => hx_not_W (h ▸ hz₁W)
            change (if z₁ = x then y else z₁) = (if z₂ = x then y else z₂) at heq
            rw [ite_eq_right h1, ite_eq_left hz₂_eq] at heq
            exact (hy_not_W (heq ▸ hz₁W)).elim
          · rw [mem_singleton_iff] at hz₁_eq
            have h2 : z₂ ≠ x := fun h => hx_not_W (h ▸ hz₂W)
            change (if z₁ = x then y else z₁) = (if z₂ = x then y else z₂) at heq
            rw [ite_eq_left hz₁_eq, ite_eq_right h2] at heq
            exact (hy_not_W (heq.symm ▸ hz₂W)).elim
          · rw [mem_singleton_iff] at hz₁_eq hz₂_eq
            exact hz₁_eq.trans hz₂_eq.symm
        · intro v₁ hv₁ v₃ hv₃ v₂ hv₂ v₄ hv₄
          exact crosses_iff_of_disjoint_interval hx.2 hy.2 hxy hx_not_W hy_not_W hdisj_int
            (hWL_sub hv₁) (hWL_sub hv₃) (hWL_sub hv₂) (hWL_sub hv₄)
      have himg_eq : f_P '' P_set_L = (P_set \ {L}) ∪ {P_right} := by
        ext R; simp only [P_set_L, image_union, image_singleton, hfP_L', mem_union,
          mem_image, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro (⟨R₀, hR₀, rfl⟩ | rfl)
          · rw [hfP_diff hR₀]; exact Or.inl hR₀
          · exact Or.inr rfl
        · rintro (hR | rfl)
          · exact Or.inl ⟨R, hR, hfP_diff hR⟩
          · exact Or.inr rfl
      rw [himg_eq] at hcr_PR
      obtain ⟨hcard, hlt⟩ := hcard_and_lt (Or.inr (Or.inl rfl))
      exact ⟨(P_set \ {L}) ∪ {P_right}, Or.inr (Or.inl rfl), hcr_PR, hcard, hlt⟩
  · -- Neither switch of `Q_x` is crooked; replace `P` by both `P_left` and `P_right`.
    obtain ⟨_, P₁, hleg, hover⟩ := S.theorem_3_2_proof hcrooked ⟨x, x, hatt_x⟩ hexch
    have hP₁_eq : P₁ = P := by
      rcases hleg with ⟨hP₁_in, b, ⟨u, hatt_bu⟩, hbP₁⟩
      have hbx : b = x := by
        have hbQ : b ∈ V(Q_x) := hatt_bu.1.left_mem
        rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at hbQ
      subst hbx; by_contra hne; exact disjoint_left.mp (hfence.1.2 hP₁_in hP_in hne) hbP₁ hx.1.1
    subst hP₁_eq
    obtain ⟨a₁_raw, ha₁_raw, b₁_raw, hb₁_raw, hP_ends_raw⟩ := hfence.2.2 P₁ hP_in
    rcases hover with ⟨_, _, R₁, hR₁_in, R₂, hR₂_in, hR12, hper₁, hper₂⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, hR₁_ends⟩ := hfence.2.2 R₁ hR₁_in.1
    obtain ⟨x₂, hx₂, y₂, hy₂, hR₂_ends⟩ := hfence.2.2 R₂ hR₂_in.1
    let W' := S.transactionEnds (P_set \ {P₁})
    have hW'_sub_W : W' ⊆ W := fun z ⟨R, hR, d, hR_zd⟩ => ⟨R, hR.1, d, hR_zd⟩
    have hW'_bar : W' ⊆ S.Ω.bar := S.transactionEnds_subset_bar (P_set \ {P₁})
    have hx₁W' : x₁ ∈ A ∩ W' := ⟨hx₁, hR₁_ends.mem_transactionEnds_left S hR₁_in⟩
    have hy₁W' : y₁ ∈ B ∩ W' := ⟨hy₁, hR₁_ends.mem_transactionEnds_right S hR₁_in⟩
    have hx₂W' : x₂ ∈ A ∩ W' := ⟨hx₂, hR₂_ends.mem_transactionEnds_left S hR₂_in⟩
    have hy₂W' : y₂ ∈ B ∩ W' := ⟨hy₂, hR₂_ends.mem_transactionEnds_right S hR₂_in⟩
    have hper₁' := (hR₁_ends.isPeripheralIn_iff S hR₁_in).mp hper₁
    have hper₂' := (hR₂_ends.isPeripheralIn_iff S hR₂_in).mp hper₂
    have hdisj_R12 : Disjoint V(R₁) V(R₂) := hfence.1.2 hR₁_in.1 hR₂_in.1 hR12
    have hx12 : x₁ ≠ x₂ :=
      fun h => disjoint_left.mp hdisj_R12 hR₁_ends.1.left_mem (h ▸ hR₂_ends.1.left_mem)
    have hy12 : y₁ ≠ y₂ :=
      fun h => disjoint_left.mp hdisj_R12 hR₁_ends.1.right_mem (h ▸ hR₂_ends.1.right_mem)
    have hex_boundary :
        ∃ a_0 ∈ A ∩ W', ∃ a'_0 ∈ A ∩ W', ∃ b_0 ∈ B ∩ W', ∃ b'_0 ∈ B ∩ W',
          Disjoint (S.Ω.interval a'_0 b_0) W' ∧
          Disjoint (S.Ω.interval b'_0 a_0) W' ∧
          (∃ R_ab ∈ P_set \ {P₁}, S.IsOmegaPathWithEnds R_ab a'_0 b_0) ∧
          (∃ R_ba ∈ P_set \ {P₁}, S.IsOmegaPathWithEnds R_ba a_0 b'_0) := by
      rcases hper₁' with hd₁ | hd₁ <;> rcases hper₂' with hd₂ | hd₂
      · exact (hx12 (S.Ω.unique_empty_interval_AB_of_isFence hfence.2.1 hW'_bar
          hx₁W' hy₁W' hx₂W' hy₂W' hd₁ hd₂).1).elim
      · exact ⟨x₂, hx₂W', x₁, hx₁W', y₁, hy₁W', y₂, hy₂W', hd₁, hd₂,
          ⟨R₁, hR₁_in, hR₁_ends⟩, ⟨R₂, hR₂_in, hR₂_ends⟩⟩
      · exact ⟨x₁, hx₁W', x₂, hx₂W', y₂, hy₂W', y₁, hy₁W', hd₂, hd₁,
          ⟨R₂, hR₂_in, hR₂_ends⟩, ⟨R₁, hR₁_in, hR₁_ends⟩⟩
      · exact (hy12 (S.Ω.unique_empty_interval_AB_of_isFence hfence.2.1.symm hW'_bar
          hy₁W' hx₁W' hy₂W' hx₂W' hd₁ hd₂).1).elim
    obtain ⟨a_0, ha_0, a'_0, ha'_0, b_0, hb_0, b'_0, hb'_0, hd_ab, hd_ba,
      ⟨R_ab, hR_ab_in, hR_ab_ends⟩, ⟨R_ba, hR_ba_in, hR_ba_ends⟩⟩ := hex_boundary
    have h_e_G₁ := S.mem_interval_of_peripheral_diff_singleton hfence hcrooked hP_in hR_ab_in
      ha₁_raw hb₁_raw hP_ends_raw ha'_0.1 hb_0.1 hR_ab_ends hd_ab
    have hfence_BA : S.IsFenceFor P_set B A :=
      ⟨hfence.1, hfence.2.1.symm, fun R hR => by
        obtain ⟨a_e, ha_e, b_e, hb_e, hR_e⟩ := hfence.2.2 R hR
        exact ⟨b_e, hb_e, a_e, ha_e, hR_e.symm S⟩⟩
    have h_e_G₂ := S.mem_interval_of_peripheral_diff_singleton hfence_BA hcrooked hP_in hR_ba_in
      hb₁_raw ha₁_raw (hP_ends_raw.symm S) hb'_0.1 ha_0.1 (hR_ba_ends.symm S) hd_ba
    obtain ⟨_, _, hG₂_sub, hG₁_sub, hdisj_P, _⟩ :=
      Society.four_arc_partition hfence.2.1 hW'_bar ha_0 ha'_0 hb_0 hb'_0 hd_ab hd_ba
    have hdisj_G₁G₂ : Disjoint (S.Ω.interval a'_0 b_0) (S.Ω.interval b'_0 a_0) :=
      hdisj_P.symm.mono (hG₁_sub.trans subset_union_right) (hG₂_sub.trans subset_union_right)
    have hex_ends : ∃ e₁ e₂ : α, S.IsOmegaPathWithEnds P₁ e₁ e₂ ∧
        e₁ ∈ S.Ω.interval a'_0 b_0 ∧ e₂ ∈ S.Ω.interval b'_0 a_0 := by
      rcases h_e_G₁ with ⟨ha₁_G₁, _⟩ | ⟨hb₁_G₁, _⟩ <;>
      rcases h_e_G₂ with ⟨hb₁_G₂, _⟩ | ⟨ha₁_G₂, _⟩
      · exact ⟨a₁_raw, b₁_raw, hP_ends_raw, ha₁_G₁, hb₁_G₂⟩
      · exact (disjoint_left.mp hdisj_G₁G₂ ha₁_G₁ ha₁_G₂).elim
      · exact (disjoint_left.mp hdisj_G₁G₂ hb₁_G₁ hb₁_G₂).elim
      · exact ⟨b₁_raw, a₁_raw, hP_ends_raw.symm S, hb₁_G₁, ha₁_G₂⟩
    obtain ⟨e₁, e₂, hP_e12, he₁_G₁, he₂_G₂⟩ := hex_ends
    have hx_gaps := S.end_not_mem_gaps_of_not_exchangeable hcrooked hfence hatt_x
      hexch hP_in hx.1.1 hP_e12 W' rfl ha_0 ha'_0 hb_0 hb'_0 hd_ab hd_ba he₁_G₁ he₂_G₂
    have hy_gaps : y ∉ S.Ω.interval a'_0 b_0 ∧ y ∉ S.Ω.interval b'_0 a_0 := by
      rw [← mem_interval_iff_of_disjoint_interval hx.2 hy.2 hxy hx_not_W hy_not_W hdisj_int
          (hW'_sub_W ha'_0.2) (hW'_sub_W hb_0.2),
        ← mem_interval_iff_of_disjoint_interval hx.2 hy.2 hxy hx_not_W hy_not_W hdisj_int
          (hW'_sub_W hb'_0.2) (hW'_sub_W ha_0.2)]
      exact hx_gaps
    have hx_not_W' : x ∉ W' := fun h => hx_not_W (hW'_sub_W h)
    have hy_not_W' : y ∉ W' := fun h => hy_not_W (hW'_sub_W h)
    have hcr_symm : ∀ {L₁ L₂ : Graph α β} {u₁ u₂ : α},
        Disjoint V(L₁) V(L₂) →
        (∀ R ∈ P_set \ {P₁}, Disjoint V(L₁) V(R) ∧ Disjoint V(L₂) V(R)) →
        S.IsOmegaPathWithEnds L₁ u₁ e₁ →
        S.IsOmegaPathWithEnds L₂ u₂ e₂ →
        u₁ ∈ S.Ω.bar → u₁ ∉ W' → u₁ ∉ S.Ω.interval a'_0 b_0 → u₁ ∉ S.Ω.interval b'_0 a_0 →
        u₂ ∈ S.Ω.bar → u₂ ∉ W' → u₂ ∉ S.Ω.interval a'_0 b_0 → u₂ ∉ S.Ω.interval b'_0 a_0 →
        S.IsCrookedTransaction ((P_set \ {P₁}) ∪ {L₁, L₂}) := by
      intro L₁ L₂ u₁ u₂ hdisj_L12 hdisj_LR hL₁_ends hL₂_ends
        hu₁_bar hu₁_not_W' hu₁_G₁ hu₁_G₂ hu₂_bar hu₂_not_W' hu₂_G₁ hu₂_G₂
      let P_set'' := (P_set \ {P₁}) ∪ {L₁, L₂}
      obtain ⟨A_f, B_f, hff, hAf, hBf, h_u₁e₁, h_u₂e₂⟩ :=
        Society.exists_fence_for_two_switches hfence.2.1 hW'_bar ha_0 ha'_0 hb_0 hb'_0 hd_ab hd_ba
          he₁_G₁ he₂_G₂ hu₁_bar hu₁_not_W' hu₁_G₁ hu₁_G₂ hu₂_bar hu₂_not_W' hu₂_G₁ hu₂_G₂
      have hdisj'' : S.IsDisjointOmegaPathSet P_set'' := by
        refine ⟨?_, ?_⟩
        · rintro R (hR | rfl | rfl)
          · exact hfence.1.1 R hR.1
          · exact ⟨u₁, e₁, hL₁_ends⟩
          · exact ⟨u₂, e₂, hL₂_ends⟩
        · rintro M₁ (hM₁ | rfl | rfl) M₂ (hM₂ | rfl | rfl) hne
          · exact hfence.1.2 hM₁.1 hM₂.1 hne
          · exact (hdisj_LR M₁ hM₁).1.symm
          · exact (hdisj_LR M₁ hM₁).2.symm
          · exact (hdisj_LR M₂ hM₂).1
          · exact (hne rfl).elim
          · exact hdisj_L12
          · exact (hdisj_LR M₂ hM₂).2
          · exact hdisj_L12.symm
          · exact (hne rfl).elim
      have hfence'' : S.IsFenceFor P_set'' A_f B_f := by
        refine ⟨hdisj'', hff, ?_⟩
        rintro R (hR | rfl | rfl)
        · obtain ⟨a_R, ha_R, b_R, hb_R, hR_ends⟩ := hfence.2.2 R hR.1
          have ha_R_W' : a_R ∈ A ∩ W' := ⟨ha_R, hR_ends.mem_transactionEnds_left S hR⟩
          have hb_R_W' : b_R ∈ B ∩ W' := ⟨hb_R, hR_ends.mem_transactionEnds_right S hR⟩
          exact ⟨a_R, hAf ha_R_W', b_R, hBf hb_R_W', hR_ends⟩
        · rcases h_u₁e₁ with ⟨hu₁A, he₁B⟩ | ⟨he₁A, hu₁B⟩
          · exact ⟨u₁, hu₁A, e₁, he₁B, hL₁_ends⟩
          · exact ⟨e₁, he₁A, u₁, hu₁B, hL₁_ends.symm S⟩
        · rcases h_u₂e₂ with ⟨hu₂A, he₂B⟩ | ⟨he₂A, hu₂B⟩
          · exact ⟨u₂, hu₂A, e₂, he₂B, hL₂_ends⟩
          · exact ⟨e₂, he₂A, u₂, hu₂B, hL₂_ends.symm S⟩
      have hW'_sub_ends : W' ⊆ S.transactionEnds P_set'' :=
        fun z ⟨R, hR, y_e, hR_e⟩ => ⟨R, Or.inl hR, y_e, hR_e⟩
      have he₁_mem_ends : e₁ ∈ S.transactionEnds P_set'' :=
        hL₁_ends.mem_transactionEnds_right S (Or.inr (Or.inl rfl))
      have he₂_mem_ends : e₂ ∈ S.transactionEnds P_set'' :=
        hL₂_ends.mem_transactionEnds_right S (Or.inr (Or.inr rfl))
      refine ⟨⟨A_f, B_f, hfence''⟩, ?_⟩
      rintro R (hR | rfl | rfl) hper
      · obtain ⟨a_R, ha_R, b_R, hb_R, hR_ends⟩ := hfence.2.2 R hR.1
        have ha_R_W' : a_R ∈ A ∩ W' := ⟨ha_R, hR_ends.mem_transactionEnds_left S hR⟩
        have hb_R_W' : b_R ∈ B ∩ W' := ⟨hb_R, hR_ends.mem_transactionEnds_right S hR⟩
        have hper' := (hR_ends.isPeripheralIn_iff S (Or.inl hR)).mp hper
        rcases hper' with hd₁ | hd₂
        · have hsub₁ := S.Ω.interval_subset_of_disjoint_AB hfence.2.1 hW'_bar
            ha'_0 hb_0 hd_ab ha_R_W' hb_R_W'
          exact disjoint_left.mp hd₁ (hsub₁ he₁_G₁) he₁_mem_ends
        · have hsub₂ := S.Ω.interval_subset_of_disjoint_AB hfence.2.1.symm hW'_bar
            hb'_0 ha_0 hd_ba hb_R_W' ha_R_W'
          exact disjoint_left.mp hd₂ (hsub₂ he₂_G₂) he₂_mem_ends
      · have hper' := (hL₁_ends.isPeripheralIn_iff S (Or.inr (Or.inl rfl))).mp hper
        have ha'_ne_b : a'_0 ≠ b_0 := fun h =>
          disjoint_left.mp hfence.2.1.2.2.1 ha'_0.1 (h ▸ hb_0.1)
        have hu₁_ne_a' : u₁ ≠ a'_0 := fun h => hu₁_not_W' (h ▸ ha'_0.2)
        have hu₁_ne_b : u₁ ≠ b_0 := fun h => hu₁_not_W' (h ▸ hb_0.2)
        have h_in := Society.mem_interval_of_mem_gap_and_not_mem
          (hW'_bar ha'_0.2) (hW'_bar hb_0.2) ha'_ne_b he₁_G₁ hu₁_bar hu₁_ne_a' hu₁_ne_b hu₁_G₁
        rcases hper' with hd₁ | hd₂
        · exact disjoint_left.mp hd₁ h_in.2 (hW'_sub_ends ha'_0.2)
        · exact disjoint_left.mp hd₂ h_in.1 (hW'_sub_ends hb_0.2)
      · have hper' := (hL₂_ends.isPeripheralIn_iff S (Or.inr (Or.inr rfl))).mp hper
        have hb'_ne_a : b'_0 ≠ a_0 := fun h =>
          disjoint_left.mp hfence.2.1.2.2.1 ha_0.1 (h ▸ hb'_0.1)
        have hu₂_ne_b' : u₂ ≠ b'_0 := fun h => hu₂_not_W' (h ▸ hb'_0.2)
        have hu₂_ne_a : u₂ ≠ a_0 := fun h => hu₂_not_W' (h ▸ ha_0.2)
        have h_in := Society.mem_interval_of_mem_gap_and_not_mem
          (hW'_bar hb'_0.2) (hW'_bar ha_0.2) hb'_ne_a he₂_G₂ hu₂_bar hu₂_ne_b' hu₂_ne_a hu₂_G₂
        rcases hper' with hd₁ | hd₂
        · exact disjoint_left.mp hd₁ h_in.2 (hW'_sub_ends hb'_0.2)
        · exact disjoint_left.mp hd₂ h_in.1 (hW'_sub_ends ha_0.2)
    have hdisj_LR_R : ∀ R ∈ P_set \ {P₁}, Disjoint V(P_left) V(R) ∧ Disjoint V(P_right) V(R) :=
      fun R hR =>
        ⟨(hfence.1.2 hP_in hR.1 (Ne.symm hR.2)).mono_left hP_left.vertexSet_mono,
          (hfence.1.2 hP_in hR.1 (Ne.symm hR.2)).mono_left hP_right.vertexSet_mono⟩
    have hcr_both : S.IsCrookedTransaction ((P_set \ {P₁}) ∪ {P_left, P_right}) := by
      rcases hP_ends.ends_eq S hP_e12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcr_symm hdisj_LR hdisj_LR_R (hP_left_ends.symm S) hP_right_ends
          hx.2 hx_not_W' hx_gaps.1 hx_gaps.2 hy.2 hy_not_W' hy_gaps.1 hy_gaps.2
      · have hpair : ({P_left, P_right} : Set (Graph α β)) = {P_right, P_left} :=
          pair_comm P_left P_right
        rw [hpair]
        exact hcr_symm hdisj_LR.symm (fun R hR => ⟨(hdisj_LR_R R hR).2, (hdisj_LR_R R hR).1⟩)
          hP_right_ends (hP_left_ends.symm S)
          hy.2 hy_not_W' hy_gaps.1 hy_gaps.2 hx.2 hx_not_W' hx_gaps.1 hx_gaps.2
    obtain ⟨hcard, hlt⟩ := hcard_and_lt (Or.inr (Or.inr rfl))
    exact ⟨(P_set \ {P₁}) ∪ {P_left, P_right}, Or.inr (Or.inr rfl), hcr_both, hcard, hlt⟩

/-- A three-way split of `P` into `P_left` (`s` to `x`), `Q ≤ N_keep` (`x` to `y`), and `P_right`
(`y` to `t`), where `x ≠ y ∈ S.Ω.bar` and the edges of `P_left` at `x` and `P_right` at `y` lie in
`E(S.G)`. -/
def IsSplitExcursion (S S_mid : Society α β) (N_keep : Graph α β)
    (P P_left Q P_right : Graph α β) (s t x y : α) : Prop :=
  S_mid.IsOmegaPathWithEnds P s t ∧
  P_left ≤ P ∧ Q ≤ P ∧ P_right ≤ P ∧ Q ≤ N_keep ∧
  IsGraphPathWithEnds P P_left s x ∧
  IsGraphPathWithEnds P Q x y ∧
  IsGraphPathWithEnds P P_right y t ∧
  x ≠ y ∧ x ∈ S.Ω.bar ∧ y ∈ S.Ω.bar ∧
  V(P_left) ∩ V(Q) = {x} ∧
  V(Q) ∩ V(P_right) = {y} ∧
  Disjoint V(P_left) V(P_right) ∧
  (∃ e_x ∈ E(P_left) ∩ E(S.G), P_left.Inc e_x x) ∧
  (∃ e_y ∈ E(P_right) ∩ E(S.G), P_right.Inc e_y y)

theorem IsSplitExcursion.symm {S S_mid : Society α β} {N_keep P P_left Q P_right : Graph α β}
    {s t x y : α} (h : IsSplitExcursion S S_mid N_keep P P_left Q P_right s t x y) :
    IsSplitExcursion S S_mid N_keep P P_right Q P_left t s y x := by
  rcases h with ⟨hP, hPL, hQ, hPR, hQN, hpL, hpQ, hpR, hxy, hx, hy, hiLQ, hiQR, hdLR, hex, hey⟩
  exact ⟨hP.symm S_mid, hPR, hQ, hPL, hQN, hpR.symm, hpQ.symm, hpL.symm, hxy.symm, hy, hx,
    inter_comm V(P_right) V(Q) ▸ hiQR, inter_comm V(Q) V(P_left) ▸ hiLQ, hdLR.symm, hey, hex⟩

theorem IsSplitExcursion.internal_and_links {S S_mid : Society α β}
    {N_keep P P_left Q P_right : Graph α β} {s t x y : α}
    (h : IsSplitExcursion S S_mid N_keep P P_left Q P_right s t x y)
    (hdisj_SN : Disjoint E(S.G) E(N_keep)) :
    x ∈ pathInternalVerts S_mid.G P ∩ S.Ω.bar ∧
    y ∈ pathInternalVerts S_mid.G P ∩ S.Ω.bar ∧
    (∀ c e, P_left.IsLink e x c → e ∈ E(S.G)) ∧
    (∀ c e, P_right.IsLink e y c → e ∈ E(S.G)) := by
  have haux : ∀ {P_l Q_m P_r : Graph α β} {s₀ t₀ x₀ y₀ : α},
      IsSplitExcursion S S_mid N_keep P P_l Q_m P_r s₀ t₀ x₀ y₀ →
      x₀ ∈ pathInternalVerts S_mid.G P ∩ S.Ω.bar ∧
      (∀ c e, P_l.IsLink e x₀ c → e ∈ E(S.G)) := by
    rintro P_l Q_m P_r s₀ t₀ x₀ y₀
      ⟨hP, hPL, hQ, _, hQN, hpL, hpQ, hpR, hxy, hx, _, _, _, hdLR, ⟨e_x, ⟨hex_L, hex_S⟩, hinc_x⟩, _⟩
    have hlink_S : ∀ c e, P_l.IsLink e x₀ c → e ∈ E(S.G) := fun c e hlink => by
      have heq : e = e_x := hpL.symm.inc_left_unique hlink.edge_mem hex_L ⟨c, hlink⟩ hinc_x
      exact heq ▸ hex_S
    obtain ⟨f_x, hfx_Q, hinc_fx⟩ := hpQ.exists_inc_left_of_ne hxy
    have hfx_not_S : f_x ∉ E(S.G) :=
      fun hS => disjoint_left.mp hdisj_SN hS (hQN.edgeSet_mono hfx_Q)
    have hx_ne_s : x₀ ≠ s₀ := by
      rintro rfl
      have heq : f_x = e_x := hP.1.inc_left_unique
        (hQ.edgeSet_mono hfx_Q) (hPL.edgeSet_mono hex_L)
        (hinc_fx.mono hQ) (hinc_x.mono hPL)
      exact hfx_not_S (heq ▸ hex_S)
    have hx_ne_t : x₀ ≠ t₀ := fun h =>
      disjoint_left.mp hdLR hpL.right_mem (h ▸ hpR.right_mem)
    have hx_int : x₀ ∈ pathInternalVerts S_mid.G P := by
      rw [hP.1.pathInternalVerts_eq]
      exact ⟨hPL.vertexSet_mono hpL.right_mem, fun h_or => h_or.elim hx_ne_s hx_ne_t⟩
    exact ⟨⟨hx_int, hx⟩, hlink_S⟩
  obtain ⟨hx_int, hlink_x⟩ := haux h
  obtain ⟨hy_int, hlink_y⟩ := haux h.symm
  exact ⟨hx_int, hy_int, hlink_x, hlink_y⟩

theorem IsSplitExcursion.extend_right {S S_mid : Society α β}
    {N_keep P P_left Q P_right P'_left Q' P'_right : Graph α β} {s t x y x' y' : α}
    (h : IsSplitExcursion S S_mid N_keep P P_left Q P_right s t x y)
    (hdisj_SN : Disjoint E(S.G) E(N_keep))
    (h' : IsSplitExcursion S S_mid N_keep P_left P'_left Q' P'_right s x x' y') :
    IsSplitExcursion S S_mid N_keep P P'_left Q'
      (subgraphUnion P P'_right (subgraphUnion P Q P_right)) s t x' y' ∧
    Disjoint V(Q') V(Q) := by
  obtain ⟨_, hy'_int, _, _⟩ := h'.internal_and_links hdisj_SN
  obtain ⟨_, _, hlink_x, _⟩ := h.internal_and_links hdisj_SN
  rcases h with ⟨hP, hPL, hQ, hPR, _, hpL, hpQ, hpR, _, _, _, hiLQ, hiQR, hdLR, _, hey⟩
  rcases h' with ⟨hPL_ends, hP'L, hQ', hP'R, hQ'N, hp'L, hp'Q, hp'R, hx'y', hx', hy',
    hi'LQ, hi'QR, hd'LR, hex', hey'⟩
  have hy'_ne_x : y' ≠ x := fun h_eq =>
    hy'_int.1.2 (by rw [hPL_ends.1.pathEnds_eq, h_eq]; exact Or.inr rfl)
  have hx_not_Q' : x ∉ V(Q') := fun hxQ' => by
    have hx_in : x ∈ V(Q') ∩ V(P'_right) := ⟨hxQ', hp'R.right_mem⟩
    rw [hi'QR, mem_singleton_iff] at hx_in
    exact hy'_ne_x hx_in.symm
  have hx_not_P'L : x ∉ V(P'_left) := fun hxP'L =>
    disjoint_left.mp hd'LR hxP'L hp'R.right_mem
  have hdisj_Q'Q : Disjoint V(Q') V(Q) := by
    rw [disjoint_left]
    intro z hzQ' hzQ
    have hzx : z = x := by
      have hz_in : z ∈ V(P_left) ∩ V(Q) := ⟨hQ'.vertexSet_mono hzQ', hzQ⟩
      rwa [hiLQ, mem_singleton_iff] at hz_in
    exact hx_not_Q' (hzx ▸ hzQ')
  let QR := subgraphUnion P Q P_right
  have hQR_P : QR ≤ P := subgraphUnion_le hQ hPR
  have hp_QR : IsGraphPathWithEnds P QR x t := hpQ.subgraphUnion hpR hiQR
  have hP'R_P : P'_right ≤ P := hP'R.trans hPL
  have hi_P'R_QR : V(P'_right) ∩ V(QR) = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hp'R.right_mem, Or.inl hpQ.left_mem⟩)
    rintro z ⟨hzP'R, hzQ | hzPR⟩
    · have hz_in : z ∈ V(P_left) ∩ V(Q) := ⟨hP'R.vertexSet_mono hzP'R, hzQ⟩
      rwa [hiLQ] at hz_in
    · exact (disjoint_left.mp hdLR (hP'R.vertexSet_mono hzP'R) hzPR).elim
  let P₀_right := subgraphUnion P P'_right QR
  have hP₀R_P : P₀_right ≤ P := subgraphUnion_le hP'R_P hQR_P
  have hp₀_R : IsGraphPathWithEnds P P₀_right y' t :=
    (hp'R.mono hPL).subgraphUnion hp_QR hi_P'R_QR
  have hi_Q'_P₀R : V(Q') ∩ V(P₀_right) = {y'} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hp'Q.right_mem, Or.inl hp'R.left_mem⟩)
    rintro z ⟨hzQ', hzP'R | hzQ | hzPR⟩
    · have hz_in : z ∈ V(Q') ∩ V(P'_right) := ⟨hzQ', hzP'R⟩
      rwa [hi'QR] at hz_in
    · exact (disjoint_left.mp hdisj_Q'Q hzQ' hzQ).elim
    · exact (disjoint_left.mp hdLR (hQ'.vertexSet_mono hzQ') hzPR).elim
  have hd_P'L_P₀R : Disjoint V(P'_left) V(P₀_right) := by
    rw [disjoint_left]
    rintro z hzP'L (hzP'R | hzQ | hzPR)
    · exact disjoint_left.mp hd'LR hzP'L hzP'R
    · have hzx : z = x := by
        have hz_in : z ∈ V(P_left) ∩ V(Q) := ⟨hP'L.vertexSet_mono hzP'L, hzQ⟩
        rwa [hiLQ, mem_singleton_iff] at hz_in
      exact hx_not_P'L (hzx ▸ hzP'L)
    · exact disjoint_left.mp hdLR (hP'L.vertexSet_mono hzP'L) hzPR
  have hey'₀ : ∃ e_y ∈ E(P₀_right) ∩ E(S.G), P₀_right.Inc e_y y' := by
    rcases hey' with ⟨e_y, ⟨hey_R, hey_S⟩, hinc_y⟩
    have hle : P'_right ≤ P₀_right := le_subgraphUnion_left hP'R_P hQR_P
    exact ⟨e_y, ⟨hle.edgeSet_mono hey_R, hey_S⟩, hinc_y.mono hle⟩
  exact ⟨⟨hP, hP'L.trans hPL, hQ'.trans hPL, hP₀R_P, hQ'N,
    hp'L.mono hPL, hp'Q.mono hPL, hp₀_R, hx'y', hx', hy',
    hi'LQ, hi_Q'_P₀R, hd_P'L_P₀R, hex', hey'₀⟩, hdisj_Q'Q⟩

theorem IsSplitExcursion.lift_of_subpath {S S_mid : Society α β}
    {N_keep P P_left Q P_right P' P'_left Q' P'_right : Graph α β}
    {s t x y s' t' x' y' : α}
    (h : IsSplitExcursion S S_mid N_keep P P_left Q P_right s t x y)
    (hdisj_SN : Disjoint E(S.G) E(N_keep))
    (hP'_or : P' = P_left ∨ P' = P_right)
    (h' : IsSplitExcursion S S_mid N_keep P' P'_left Q' P'_right s' t' x' y') :
    ∃ s₀ t₀ x₀ y₀ : α, ∃ P₀_left P₀_right : Graph α β,
      ({x₀, y₀} : Set α) = {x', y'} ∧
      IsSplitExcursion S S_mid N_keep P P₀_left Q' P₀_right s₀ t₀ x₀ y₀ ∧
      Disjoint V(Q') V(Q) := by
  have hleft_case : ∀ {P_l Q_m P_r : Graph α β} {s₁ t₁ x₁ y₁ : α},
      IsSplitExcursion S S_mid N_keep P P_l Q_m P_r s₁ t₁ x₁ y₁ →
      IsSplitExcursion S S_mid N_keep P_l P'_left Q' P'_right s' t' x' y' →
      ∃ s₀ t₀ x₀ y₀ : α, ∃ P₀_left P₀_right : Graph α β,
        ({x₀, y₀} : Set α) = {x', y'} ∧
        IsSplitExcursion S S_mid N_keep P P₀_left Q' P₀_right s₀ t₀ x₀ y₀ ∧
        Disjoint V(Q') V(Q_m) := by
    intro P_l Q_m P_r s₁ t₁ x₁ y₁ h₁ h₂
    rcases (h₁.2.2.2.2.2.1.mono h₁.1.1.le).ends_eq h₂.1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h_ext, hdisj⟩ := h₁.extend_right hdisj_SN h₂
      exact ⟨s', t₁, x', y', P'_left, _, rfl, h_ext, hdisj⟩
    · obtain ⟨h_ext, hdisj⟩ := h₁.extend_right hdisj_SN h₂.symm
      exact ⟨t', t₁, y', x', P'_right, _, pair_comm y' x', h_ext, hdisj⟩
  rcases hP'_or with rfl | rfl
  · exact hleft_case h h'
  · exact hleft_case h.symm h'

theorem exists_isSplitExcursion_of_not_le {S S_mid : Society α β} {N_keep P : Graph α β} {s t : α}
    (hE_mid : E(S_mid.G) ⊆ E(S.G) ∪ E(N_keep))
    (hSG_le : S.G ≤ S_mid.G) (hN_le : N_keep ≤ S_mid.G)
    (hV_inter : V(S.G) ∩ V(N_keep) ⊆ S.Ω.bar)
    (hP_ends : S_mid.IsOmegaPathWithEnds P s t)
    (hfirst : ∀ c e, P.IsLink e s c → e ∈ E(S.G))
    (hlast : ∀ c e, P.IsLink e t c → e ∈ E(S.G))
    (hnot_le : ¬ P ≤ S.G) :
    ∃ P_left Q P_right : Graph α β, ∃ x y : α,
      IsSplitExcursion S S_mid N_keep P P_left Q P_right s t x y := by
  have hex_edge : ∃ e₀ ∈ E(P), e₀ ∉ E(S.G) := by
    by_contra! hall
    apply hnot_le
    rw [(Compatible.of_le_le hP_ends.1.le hSG_le).le_iff]
    refine ⟨fun v hvP => ?_, hall⟩
    obtain ⟨e, heP, z, hvz⟩ := hP_ends.1.exists_inc_of_mem_of_ne hP_ends.2.1 hvP
    obtain ⟨a_e, b_e, habS⟩ := S.G.exists_isLink_of_mem_edgeSet (hall e heP)
    rcases (hvz.mono hP_ends.1.le).left_eq_or_eq (habS.mono hSG_le) with rfl | rfl
    · exact habS.left_mem
    · exact habS.right_mem
  obtain ⟨e₀, he₀P, he₀_not_S⟩ := hex_edge
  obtain ⟨u₀, v₀, hu₀v₀⟩ := P.exists_isLink_of_mem_edgeSet he₀P
  let Y_N : Set α := {v ∈ V(P) | ∃ e ∈ E(P) \ E(S.G), P.Inc e v}
  have hu₀_YN : u₀ ∈ V(P) ∩ Y_N :=
    ⟨hu₀v₀.left_mem, hu₀v₀.left_mem, e₀, ⟨he₀P, he₀_not_S⟩, v₀, hu₀v₀⟩
  obtain ⟨x, ⟨hxP, _, f_x, ⟨hfx_P, hfx_not_S⟩, z_x, hfx_inc⟩, P_left, P_xt,
    hP_left, hP_xt, hp_left, hp_xt, hunion₁, hinter₁, hdisjE₁, hdisjY₁⟩ :=
    hP_ends.1.exists_first_split_at_mem ⟨u₀, hu₀_YN⟩
  have hEL_sub_S : E(P_left) ⊆ E(S.G) := by
    intro e heL
    by_contra he_not_S
    have heP : e ∈ E(P) := hP_left.edgeSet_mono heL
    obtain ⟨a, b, habL⟩ := P_left.exists_isLink_of_mem_edgeSet heL
    have habP : P.IsLink e a b := habL.mono hP_left
    have haY : a ∈ Y_N := ⟨habP.left_mem, e, ⟨heP, he_not_S⟩, b, habP⟩
    have hbY : b ∈ Y_N := ⟨habP.right_mem, e, ⟨heP, he_not_S⟩, a, habP.symm⟩
    have hax : a = x := by
      by_contra hne; exact disjoint_left.mp hdisjY₁ ⟨habL.left_mem, hne⟩ haY
    have hbx : b = x := by
      by_contra hne; exact disjoint_left.mp hdisjY₁ ⟨habL.right_mem, hne⟩ hbY
    rw [hax, hbx] at habP
    exact hP_ends.1.not_isLoopAt heP x (habP.mono hP_ends.1.le)
  have hfx_xt : f_x ∈ E(P_xt) := by
    have hfx_union : f_x ∈ E(P_left) ∪ E(P_xt) := by
      rw [← edgeSet_subgraphUnion hP_left hP_xt, hunion₁]; exact hfx_P
    exact hfx_union.resolve_left fun hL => hfx_not_S (hEL_sub_S hL)
  have hfx_link_xt : P_xt.IsLink f_x x z_x := by
    obtain ⟨a, b, hab⟩ := P_xt.exists_isLink_of_mem_edgeSet hfx_xt
    rcases (hab.mono hP_xt).left_eq_or_eq hfx_inc with rfl | rfl
    · rcases (hab.symm.mono hP_xt).left_eq_or_eq hfx_inc.symm with rfl | rfl
      · exact hab
      · exact (hP_ends.1.not_isLoopAt hfx_P b (hab.mono (hP_xt.trans hP_ends.1.le))).elim
    · rcases (hab.symm.mono hP_xt).left_eq_or_eq hfx_inc with rfl | rfl
      · exact hab.symm
      · exact (hP_ends.1.not_isLoopAt hfx_P b (hab.mono (hP_xt.trans hP_ends.1.le))).elim
  have hx_ne_s : x ≠ s := by
    rintro rfl
    exact hfx_not_S (hfirst z_x f_x hfx_inc)
  have hx_ne_t : x ≠ t := by
    rintro rfl
    exact hfx_not_S (hlast z_x f_x hfx_inc)
  obtain ⟨e_x, hex_L, c_x, hlink_ex⟩ := hp_left.symm.exists_inc_left_of_ne hx_ne_s
  have hex_S : e_x ∈ E(S.G) := hEL_sub_S hex_L
  obtain ⟨e_t, het_xt, c_t, hlink_et⟩ := hp_xt.symm.exists_inc_left_of_ne hx_ne_t.symm
  have het_S : e_t ∈ E(S.G) := hlast c_t e_t (hlink_et.mono hP_xt)
  let Y_S : Set α := {v ∈ V(P_xt) | ∃ e ∈ E(P_xt) ∩ E(S.G), P_xt.Inc e v}
  have ht_YS : t ∈ V(P_xt) ∩ Y_S :=
    ⟨hp_xt.right_mem, hp_xt.right_mem, e_t, ⟨het_xt, het_S⟩, c_t, hlink_et⟩
  obtain ⟨y, ⟨hy_xt, _, e_y, ⟨hey_xt, hey_S⟩, z_y, hey_inc⟩, Q, P_right,
    hQ_xt, hP_right_xt, hp_Q, hp_right, hunion₂, hinter₂, hdisjE₂, hdisjY₂⟩ :=
    hp_xt.exists_first_split_at_mem ⟨t, ht_YS⟩
  have hx_not_YS : x ∉ Y_S := by
    rintro ⟨_, e, ⟨he_xt, he_S⟩, z, he_inc⟩
    have heq : e = f_x := hp_xt.inc_left_unique he_xt hfx_xt ⟨z, he_inc⟩ ⟨z_x, hfx_link_xt⟩
    exact hfx_not_S (heq ▸ he_S)
  have hxy : x ≠ y := by
    rintro rfl; exact hx_not_YS ⟨hy_xt, e_y, ⟨hey_xt, hey_S⟩, z_y, hey_inc⟩
  have hEQ_disj_S : Disjoint E(Q) E(S.G) := by
    rw [disjoint_left]
    intro e heQ heS
    have he_xt : e ∈ E(P_xt) := hQ_xt.edgeSet_mono heQ
    obtain ⟨a, b, habQ⟩ := Q.exists_isLink_of_mem_edgeSet heQ
    have hab_xt : P_xt.IsLink e a b := habQ.mono hQ_xt
    have haY : a ∈ Y_S := ⟨hab_xt.left_mem, e, ⟨he_xt, heS⟩, b, hab_xt⟩
    have hbY : b ∈ Y_S := ⟨hab_xt.right_mem, e, ⟨he_xt, heS⟩, a, hab_xt.symm⟩
    have hay : a = y := by
      by_contra hne; exact disjoint_left.mp hdisjY₂ ⟨habQ.left_mem, hne⟩ haY
    have hby : b = y := by
      by_contra hne; exact disjoint_left.mp hdisjY₂ ⟨habQ.right_mem, hne⟩ hbY
    rw [hay, hby] at hab_xt
    exact hP_ends.1.not_isLoopAt (hP_xt.edgeSet_mono he_xt) y
        (hab_xt.mono (hP_xt.trans hP_ends.1.le))
  have hQ_P : Q ≤ P := hQ_xt.trans hP_xt
  have hP_right_P : P_right ≤ P := hP_right_xt.trans hP_xt
  have hQ_N : Q ≤ N_keep := by
    have hQ_mid : Q ≤ S_mid.G := hQ_P.trans hP_ends.1.le
    rw [(Compatible.of_le_le hQ_mid hN_le).le_iff]
    have hEQ_N : E(Q) ⊆ E(N_keep) := fun e heQ =>
      (hE_mid (hQ_mid.edgeSet_mono heQ)).resolve_left (disjoint_left.mp hEQ_disj_S heQ)
    refine ⟨fun v hvQ => ?_, hEQ_N⟩
    obtain ⟨e, heQ, z, hvzQ⟩ := hp_Q.exists_inc_of_mem_of_ne hxy hvQ
    obtain ⟨a_e, b_e, habN⟩ := N_keep.exists_isLink_of_mem_edgeSet (hEQ_N heQ)
    rcases (hvzQ.mono hQ_mid).left_eq_or_eq (habN.mono hN_le) with rfl | rfl
    · exact habN.left_mem
    · exact habN.right_mem
  have hey_right : e_y ∈ E(P_right) := by
    have hey_union : e_y ∈ E(Q) ∪ E(P_right) := by
      rw [← edgeSet_subgraphUnion hQ_xt hP_right_xt, hunion₂]; exact hey_xt
    exact hey_union.resolve_left fun hQ => disjoint_left.mp hEQ_disj_S hQ hey_S
  have hey_inc_right : P_right.Inc e_y y := by
    obtain ⟨a, b, hab⟩ := P_right.exists_isLink_of_mem_edgeSet hey_right
    rcases hey_inc.left_eq_or_eq (hab.mono hP_right_xt) with rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨a, hab.symm⟩
  have hx_VS : x ∈ V(S.G) := by
    obtain ⟨a, b, habS⟩ := S.G.exists_isLink_of_mem_edgeSet hex_S
    rcases (hlink_ex.mono (hP_left.trans hP_ends.1.le)).left_eq_or_eq (habS.mono hSG_le)
        with rfl | rfl
    · exact habS.left_mem
    · exact habS.right_mem
  have hy_VS : y ∈ V(S.G) := by
    rcases hey_inc_right with ⟨w, hlink_ey⟩
    obtain ⟨a, b, habS⟩ := S.G.exists_isLink_of_mem_edgeSet hey_S
    rcases (hlink_ey.mono (hP_right_P.trans hP_ends.1.le)).left_eq_or_eq (habS.mono hSG_le)
        with rfl | rfl
    · exact habS.left_mem
    · exact habS.right_mem
  have hx_bar : x ∈ S.Ω.bar := hV_inter ⟨hx_VS, hQ_N.vertexSet_mono hp_Q.left_mem⟩
  have hy_bar : y ∈ S.Ω.bar := hV_inter ⟨hy_VS, hQ_N.vertexSet_mono hp_Q.right_mem⟩
  have hi_LQ : V(P_left) ∩ V(Q) = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hp_left.right_mem, hp_Q.left_mem⟩)
    rw [← hinter₁]
    exact inter_subset_inter_right _ hQ_xt.vertexSet_mono
  have hd_LR : Disjoint V(P_left) V(P_right) := by
    rw [disjoint_left]
    intro z hzL hzR
    have hzx : z = x := by
      have hz_in : z ∈ V(P_left) ∩ V(P_xt) := ⟨hzL, hP_right_xt.vertexSet_mono hzR⟩
      rwa [hinter₁, mem_singleton_iff] at hz_in
    have hzy : z = y := by
      have hz_in : z ∈ V(Q) ∩ V(P_right) := ⟨hzx ▸ hp_Q.left_mem, hzR⟩
      rwa [hinter₂, mem_singleton_iff] at hz_in
    exact hxy (hzx.symm.trans hzy)
  exact ⟨P_left, Q, P_right, x, y, hP_ends, hP_left, hQ_P, hP_right_P, hQ_N,
    hp_left, hp_Q.mono hP_xt, hp_right.mono hP_xt, hxy, hx_bar, hy_bar,
    hi_LQ, hinter₂, hd_LR, ⟨e_x, ⟨hex_L, hex_S⟩, c_x, hlink_ex⟩,
        ⟨e_y, ⟨hey_right, hey_S⟩, hey_inc_right⟩⟩

/-- Invariant maintained during Step B of `(9.1)` while eliminating excursions into `N_keep`. -/
def IsValidStepBConfig (S S_mid : Society α β) (N_keep : Graph α β) (p : ℕ)
    (P_set : Set (Graph α β)) : Prop :=
  S_mid.IsCrookedTransaction P_set ∧
  p ≤ P_set.ncard ∧
  (∀ P ∈ P_set, ∀ s t c e, S_mid.IsOmegaPathWithEnds P s t → P.IsLink e s c → e ∈ E(S.G)) ∧
  (∀ P ∈ P_set, ∀ P_left Q P_right s t x y,
    IsSplitExcursion S S_mid N_keep P P_left Q P_right s t x y →
    Disjoint (S.Ω.interval x y) (S_mid.transactionEnds P_set) ∨
    Disjoint (S.Ω.interval y x) (S_mid.transactionEnds P_set))

theorem stepB_of_theorem_9_1 {S S_mid : Society α β} {N : Neighborhood α β}
    {N_keep : Graph α β} {p : ℕ} {P_set₁ : Set (Graph α β)}
    (hrural : N.IsRural)
    (hΩ_mid : S_mid.Ω = S.Ω)
    (hΩ₀ : N.Ω₀ = S.Ω)
    (hE_mid : E(S_mid.G) ⊆ E(S.G) ∪ E(N_keep))
    (hSG_le : S.G ≤ S_mid.G) (hN_le : N_keep ≤ S_mid.G) (hN_keep_le : N_keep ≤ N.G)
    (hdisj_SN : Disjoint E(S.G) E(N_keep))
    (hV_inter : V(S.G) ∩ V(N_keep) ⊆ S.Ω.bar)
    (hvalid₁ : IsValidStepBConfig S S_mid N_keep p P_set₁) :
    ∃ P_set : Set (Graph α β), S.IsCrookedTransaction P_set ∧ p ≤ P_set.ncard := by
  classical
  have hex_B : ∃ m : ℕ, ∃ P_set : Set (Graph α β),
      IsValidStepBConfig S S_mid N_keep p P_set ∧
      E(S_mid.transactionUnion P_set).ncard = m :=
    ⟨E(S_mid.transactionUnion P_set₁).ncard, P_set₁, hvalid₁, rfl⟩
  let m_min := Nat.find hex_B
  obtain ⟨P_set, hvalid, hcard_m⟩ := Nat.find_spec hex_B
  have hP_le_S : ∀ P ∈ P_set, P ≤ S.G := by
    by_contra! hnot_all
    rcases hnot_all with ⟨P₀, hP₀_in, hP₀_not_le⟩
    obtain ⟨A, B, hfence⟩ := hvalid.1.1
    let W := S_mid.transactionEnds P_set
    have hex_exc : ∃ d : ℕ, ∃ P₁ ∈ P_set, ∃ P_left Q P_right : Graph α β, ∃ s t x y : α,
        IsSplitExcursion S S_mid N_keep P₁ P_left Q P_right s t x y ∧
        Disjoint (S.Ω.interval x y) W ∧
        S.Ω.bar.ncard - (S.Ω.interval x y).ncard = d := by
      obtain ⟨s₀, _, t₀, _, hP₀_ends⟩ := hfence.2.2 P₀ hP₀_in
      obtain ⟨P₀_left, Q₀, P₀_right, x₀, y₀, hexc₀⟩ :=
        exists_isSplitExcursion_of_not_le hE_mid hSG_le hN_le hV_inter hP₀_ends
          (fun c e hl => hvalid.2.2.1 P₀ hP₀_in s₀ t₀ c e hP₀_ends hl)
          (fun c e hl => hvalid.2.2.1 P₀ hP₀_in t₀ s₀ c e (hP₀_ends.symm S_mid) hl)
          hP₀_not_le
      rcases hvalid.2.2.2 P₀ hP₀_in P₀_left Q₀ P₀_right s₀ t₀ x₀ y₀ hexc₀ with hdisj | hdisj
      · exact ⟨_, P₀, hP₀_in, P₀_left, Q₀, P₀_right, s₀, t₀, x₀, y₀, hexc₀, hdisj, rfl⟩
      · exact ⟨_, P₀, hP₀_in, P₀_right, Q₀, P₀_left, t₀, s₀, y₀, x₀, hexc₀.symm, hdisj, rfl⟩
    let d_min := Nat.find hex_exc
    obtain ⟨P₁, hP₁_in, P_left, Q, P_right, s, t, x, y, hexc, hdisj_xy, hd_eq⟩ :=
      Nat.find_spec hex_exc
    have hmax_xy : ∀ P' ∈ P_set, ∀ P'_left Q' P'_right : Graph α β, ∀ s' t' x' y' : α,
        IsSplitExcursion S S_mid N_keep P' P'_left Q' P'_right s' t' x' y' →
        Disjoint (S.Ω.interval x' y') W →
        (S.Ω.interval x' y').ncard ≤ (S.Ω.interval x y).ncard := by
      intro P' hP' P'_left Q' P'_right s' t' x' y' hexc' hdisj'
      have hle_d : d_min ≤ S.Ω.bar.ncard - (S.Ω.interval x' y').ncard :=
        Nat.find_min' hex_exc ⟨P', hP', P'_left, Q', P'_right, s', t', x', y', hexc', hdisj', rfl⟩
      have hsub_bar : (S.Ω.interval x' y').ncard ≤ S.Ω.bar.ncard :=
        ncard_le_ncard (S.Ω.interval_subset_bar x' y') S.Ω.finite_bar
      omega
    obtain ⟨hx_int, hy_int, hlink_x, hlink_y⟩ := hexc.internal_and_links hdisj_SN
    have hP₁_ends := hexc.1
    obtain ⟨hP_left_le, hQ_le, hP_right_le, hQ_N, hp_left, hp_Q, hp_right,
      hxy, hx_bar, hy_bar, hi_LQ, hi_QR, hd_LR, _, _⟩ := hexc.2
    have hpL_mid : IsGraphPathWithEnds S_mid.G P_left s x := hp_left.mono hP₁_ends.1.le
    have hpR_mid : IsGraphPathWithEnds S_mid.G P_right y t := hp_right.mono hP₁_ends.1.le
    have hx_int' : x ∈ pathInternalVerts S_mid.G P₁ ∩ S_mid.Ω.bar := by
      rwa [hΩ_mid]
    have hy_int' : y ∈ pathInternalVerts S_mid.G P₁ ∩ S_mid.Ω.bar := by
      rwa [hΩ_mid]
    have hdisj_xy_mid : Disjoint (S_mid.Ω.interval x y) W ∨ Disjoint (S_mid.Ω.interval y x) W := by
      rw [hΩ_mid]; exact Or.inl hdisj_xy
    obtain ⟨P_set', hP_set'_or, hcr', hcard_le, hlt_E⟩ :=
      exists_crooked_drop_middle_of_empty_interval hvalid.1 hP₁_in hP₁_ends hx_int' hy_int' hxy
        hP_left_le hQ_le hP_right_le hp_left hp_Q hp_right
        hi_LQ hi_QR hd_LR hdisj_xy_mid
    have hR_cases_of_mem : ∀ {R : Graph α β}, R ∈ P_set' →
        R ∈ P_set \ {P₁} ∨ R = P_left ∨ R = P_right := by
      intro R hR_in'
      rcases hP_set'_or with rfl | rfl | rfl
      · rcases hR_in' with h | h
        · exact Or.inl h
        · rw [mem_singleton_iff] at h; exact Or.inr (Or.inl h)
      · rcases hR_in' with h | h
        · exact Or.inl h
        · rw [mem_singleton_iff] at h; exact Or.inr (Or.inr h)
      · rcases hR_in' with h | (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rw [mem_singleton_iff] at h; exact Or.inr (Or.inr h)
    have hW'_sub : S_mid.transactionEnds P_set' ⊆ W ∪ {x, y} := by
      rintro z ⟨R, hR_in', d, hR_ends⟩
      rcases hR_cases_of_mem hR_in' with hR_diff | hR_eq | hR_eq
      · exact Or.inl ⟨R, hR_diff.1, d, hR_ends⟩
      · rw [hR_eq] at hR_ends
        rcases hR_ends.1.ends_eq hpL_mid with ⟨hz, _⟩ | ⟨_, hz⟩
        · rw [← hz]; exact Or.inl ⟨P₁, hP₁_in, t, hP₁_ends⟩
        · rw [← hz]; exact Or.inr (Or.inl rfl)
      · rw [hR_eq] at hR_ends
        rcases hR_ends.1.ends_eq hpR_mid with ⟨hz, _⟩ | ⟨_, hz⟩
        · rw [← hz]; exact Or.inr (Or.inr rfl)
        · rw [← hz]; exact Or.inl ⟨P₁, hP₁_in, s, hP₁_ends.symm S_mid⟩
    have hvalid' : IsValidStepBConfig S S_mid N_keep p P_set' := by
      refine ⟨hcr', hvalid.2.1.trans hcard_le, ?_, ?_⟩
      · intro R hR_in' s' t' c e hR_ends hlink
        rcases hR_cases_of_mem hR_in' with hR_diff | hR_eq | hR_eq
        · exact hvalid.2.2.1 R hR_diff.1 s' t' c e hR_ends hlink
        · rw [hR_eq] at hR_ends hlink
          rcases hR_ends.1.ends_eq hpL_mid with ⟨hs', _⟩ | ⟨_, hs'⟩
          · rw [← hs'] at hlink
            exact hvalid.2.2.1 P₁ hP₁_in s t c e hP₁_ends (hlink.mono hP_left_le)
          · rw [← hs'] at hlink
            exact hlink_x c e hlink
        · rw [hR_eq] at hR_ends hlink
          rcases hR_ends.1.ends_eq hpR_mid with ⟨hs', _⟩ | ⟨_, hs'⟩
          · rw [← hs'] at hlink
            exact hlink_y c e hlink
          · rw [← hs'] at hlink
            exact hvalid.2.2.1 P₁ hP₁_in t s c e (hP₁_ends.symm S_mid) (hlink.mono hP_right_le)
      · intro R hR_in' P'_left Q' P'_right s' t' x' y' hexc'
        have h_lifted : ∃ R₀ ∈ P_set, ∃ s₀ t₀ : α, ∃ P₀_left P₀_right : Graph α β,
            IsSplitExcursion S S_mid N_keep R₀ P₀_left Q' P₀_right s₀ t₀ x' y' ∧
            Disjoint V(Q') V(Q) := by
          rcases hR_cases_of_mem hR_in' with hR_diff | hR_or
          · refine ⟨R, hR_diff.1, s', t', P'_left, P'_right, hexc', ?_⟩
            exact (hfence.1.2 hR_diff.1 hP₁_in hR_diff.2).mono
              hexc'.2.2.1.vertexSet_mono hQ_le.vertexSet_mono
          · obtain ⟨s₀, t₀, x₀, y₀, P₀_left, P₀_right, hpair, hexc₀, hdisj_Q'Q⟩ :=
              hexc.lift_of_subpath hdisj_SN hR_or hexc'
            have hx₀_in : x₀ ∈ ({x', y'} : Set α) := by rw [← hpair]; simp
            have hy₀_in : y₀ ∈ ({x', y'} : Set α) := by rw [← hpair]; simp
            have hx₀y₀ : x₀ ≠ y₀ := by
              obtain ⟨_, _, _, _, _, _, _, _, hne, _⟩ := hexc₀; exact hne
            rcases hx₀_in with h1 | h1 <;> rcases hy₀_in with h2 | h2
            · exact (hx₀y₀ (h1.trans h2.symm)).elim
            · rw [h1, h2] at hexc₀
              exact ⟨P₁, hP₁_in, s₀, t₀, P₀_left, P₀_right, hexc₀, hdisj_Q'Q⟩
            · rw [h1, h2] at hexc₀
              exact ⟨P₁, hP₁_in, t₀, s₀, P₀_right, P₀_left, hexc₀.symm, hdisj_Q'Q⟩
            · exact (hx₀y₀ (h1.trans h2.symm)).elim
        obtain ⟨R₀, hR₀_in, s₀, t₀, P₀_left, P₀_right, hexc₀, hdisj_Q'Q⟩ := h_lifted
        have h_empty_W' : ∀ {P_l P_r : Graph α β} {s₁ t₁ a' b' : α},
            IsSplitExcursion S S_mid N_keep R₀ P_l Q' P_r s₁ t₁ a' b' →
            Disjoint (S.Ω.interval a' b') W →
            Disjoint (S.Ω.interval a' b') (S_mid.transactionEnds P_set') := by
          intro P_l P_r s₁ t₁ a' b' hexc_ab hdisj_ab_W
          have hcard_ab_le : (S.Ω.interval a' b').ncard ≤ (S.Ω.interval x y).ncard :=
            hmax_xy R₀ hR₀_in P_l Q' P_r s₁ t₁ a' b' hexc_ab hdisj_ab_W
          obtain ⟨hR₀_ends, _, _, _, hQ'_N, _, hp_Q', _, ha'b', ha'_bar, hb'_bar, _⟩ := hexc_ab
          have hQ_path_N : IsGraphPathWithEnds N.G Q x y :=
            (hp_Q.mono hP₁_ends.1.le).of_le (hQ_N.trans hN_keep_le)
          have hQ'_path_N : IsGraphPathWithEnds N.G Q' a' b' :=
            (hp_Q'.mono hR₀_ends.1.le).of_le (hQ'_N.trans hN_keep_le)
          have hnot_cr : ¬ S.Ω.Crosses a' b' x y := by
            rw [← hΩ₀]
            exact not_crosses_inner_of_disjoint_paths hrural
              hQ'_path_N (hΩ₀.symm ▸ ha'_bar) (hΩ₀.symm ▸ hb'_bar)
              hQ_path_N (hΩ₀.symm ▸ hx_bar) (hΩ₀.symm ▸ hy_bar) hdisj_Q'Q
          have hx_ne_a' : x ≠ a' := fun h =>
            disjoint_left.mp hdisj_Q'Q hQ'_path_N.left_mem (h ▸ hQ_path_N.left_mem)
          have hx_ne_b' : x ≠ b' := fun h =>
            disjoint_left.mp hdisj_Q'Q hQ'_path_N.right_mem (h ▸ hQ_path_N.left_mem)
          have hy_ne_a' : y ≠ a' := fun h =>
            disjoint_left.mp hdisj_Q'Q hQ'_path_N.left_mem (h ▸ hQ_path_N.right_mem)
          have hy_ne_b' : y ≠ b' := fun h =>
            disjoint_left.mp hdisj_Q'Q hQ'_path_N.right_mem (h ▸ hQ_path_N.right_mem)
          have hboth_not : x ∉ S.Ω.interval a' b' ∧ y ∉ S.Ω.interval a' b' := by
            have hboth_if_one : x ∈ S.Ω.interval a' b' ∨ y ∈ S.Ω.interval a' b' →
                x ∈ S.Ω.interval a' b' ∧ y ∈ S.Ω.interval a' b' := by
              rintro (hx_ab | hy_ab)
              · refine ⟨hx_ab, ?_⟩
                rcases S.Ω.mem_interval_or_interval_swap ha'_bar hb'_bar hy_bar ha'b' hy_ne_a'
                    hy_ne_b'
                  with hy_ab | hy_ba
                · exact hy_ab
                · exact (hnot_cr (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hx_ab, hy_ba⟩))).elim
              · refine ⟨?_, hy_ab⟩
                rcases S.Ω.mem_interval_or_interval_swap ha'_bar hb'_bar hx_bar ha'b' hx_ne_a'
                    hx_ne_b'
                  with hx_ab | hx_ba
                · exact hx_ab
                · exact (hnot_cr (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hy_ab, hx_ba⟩))).elim
            by_contra hnot
            have hor : x ∈ S.Ω.interval a' b' ∨ y ∈ S.Ω.interval a' b' := by tauto
            obtain ⟨hx_ab, hy_ab⟩ := hboth_if_one hor
            rcases S.Ω.interval_subset_interval_or_swap hx_ab hy_ab hxy with hsub_xy | hsub_yx
            · have hfin_ab : (S.Ω.interval a' b').Finite :=
                S.Ω.finite_bar.subset (S.Ω.interval_subset_bar a' b')
              have hlt_card : (S.Ω.interval x y).ncard < (S.Ω.interval a' b').ncard :=
                ncard_lt_ncard ⟨hsub_xy, fun hall => (hall hy_ab).1.2 (Or.inr rfl)⟩ hfin_ab
              omega
            · have hs_W : s ∈ W := ⟨P₁, hP₁_in, t, hP₁_ends⟩
              have hs_bar : s ∈ S.Ω.bar := hΩ_mid ▸ hP₁_ends.2.2.1
              have hs_ne_x : s ≠ x := fun h => hx_int.1.2 (h ▸ ⟨t, hP₁_ends.1⟩)
              have hs_ne_y : s ≠ y := fun h => hy_int.1.2 (h ▸ ⟨t, hP₁_ends.1⟩)
              rcases S.Ω.mem_interval_or_interval_swap hx_bar hy_bar hs_bar hxy hs_ne_x hs_ne_y
                with hs_xy | hs_yx
              · exact disjoint_left.mp hdisj_xy hs_xy hs_W
              · exact disjoint_left.mp hdisj_ab_W (hsub_yx hs_yx) hs_W
          rw [disjoint_left]
          intro z hz_ab hz_W'
          rcases hW'_sub hz_W' with hz_W | (rfl | rfl)
          · exact disjoint_left.mp hdisj_ab_W hz_ab hz_W
          · exact hboth_not.1 hz_ab
          · exact hboth_not.2 hz_ab
        rcases hvalid.2.2.2 R₀ hR₀_in P₀_left Q' P₀_right s₀ t₀ x' y' hexc₀ with hd1 | hd2
        · exact Or.inl (h_empty_W' hexc₀ hd1)
        · exact Or.inr (h_empty_W' hexc₀.symm hd2)
    have hlt_m : E(S_mid.transactionUnion P_set').ncard < m_min := by
      change E(S_mid.transactionUnion P_set').ncard < Nat.find hex_B
      omega
    exact Nat.find_min hex_B hlt_m ⟨P_set', hvalid', rfl⟩
  obtain ⟨A, B, hfence⟩ := hvalid.1.1
  have hP_le_mid : ∀ P ∈ P_set, P ≤ S_mid.G := fun P hP => by
    obtain ⟨_, _, h⟩ := hfence.1.1 P hP; exact h.1.le
  exact ⟨P_set, Society.isCrookedTransaction_of_omega_eq hΩ_mid hP_le_mid hP_le_S hvalid.1,
    hvalid.2.1⟩

end PaperLib.GraphMinor.GM09
end
