/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S6Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5b
import Mathlib.Data.Set.Card

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S6`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S6Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
universe u v
variable {α : Type u} {β : Type v}
namespace Society
variable (S : Society α β)

/-- In the setup of Claim (8), if `H' ≠ H` while `H = deleteVertices S.G V(G₁)`, `H ≤ H' ≤ S.G`, and
`Catches (S.Ω.interval b a) H'`, there exist `v ∈ V(P)`, `u₀ ∈ S.Ω.interval b a`, and a path
`Q ≤ H'` in `S.G` with `IsFromToPathWithEnds S.G Q V(P) (S.Ω.interval b a) v u₀`. -/
theorem exists_fromToPath_from_P_to_ba_of_ne {P G₁ G₂ H H' : Graph α β} {a b : α}
    (hsep : IsGraphSeparation S.G G₁ G₂)
    (hinter : V(G₁) ∩ V(G₂) = V(P))
    (hba_G₂ : S.Ω.interval b a ⊆ V(G₂))
    (hHG : H ≤ S.G)
    (hH_del_G : H = deleteVertices S.G V(G₁))
    (hVH : V(H) = V(S.G) \ V(G₁))
    (hH_le_H' : H ≤ H')
    (hH'_le_G : H' ≤ S.G)
    (hcatch_H' : Catches (S.Ω.interval b a) H')
    (hne : H' ≠ H) :
    ∃ v ∈ V(P), ∃ u₀ ∈ S.Ω.interval b a, ∃ Q : Graph α β,
      Q ≤ H' ∧ IsFromToPathWithEnds S.G Q V(P) (S.Ω.interval b a) v u₀ := by
  have hex_v₀ : ∃ v₀ ∈ V(H'), v₀ ∉ V(H) := by
    by_contra! hall
    have hV_eq : V(H') = V(H) := Subset.antisymm hall hH_le_H'.vertexSet_mono
    have hE_eq : E(H') = E(H) := by
      refine Subset.antisymm (fun e he => ?_) hH_le_H'.edgeSet_mono
      obtain ⟨x, y, hxy⟩ := H'.exists_isLink_of_mem_edgeSet he
      have hxyG : S.G.IsLink e x y := hxy.mono hH'_le_G
      have hxH : x ∈ V(S.G) \ V(G₁) := hVH ▸ hV_eq ▸ hxy.left_mem
      have hyH : y ∈ V(S.G) \ V(G₁) := hVH ▸ hV_eq ▸ hxy.right_mem
      rw [hH_del_G]
      exact ((deleteVertices_isLink S.G V(G₁)).mpr ⟨hxyG, hxH.2, hyH.2⟩).edge_mem
    exact hne ((Compatible.of_le_le hH'_le_G hHG).ext hV_eq hE_eq)
  obtain ⟨v₀, hv₀H', hv₀_not_H⟩ := hex_v₀
  have hv₀G : v₀ ∈ V(S.G) := hH'_le_G.vertexSet_mono hv₀H'
  have hv₀G₁ : v₀ ∈ V(G₁) := by
    by_contra hv₀_not_G₁
    exact hv₀_not_H (hVH.symm ▸ ⟨hv₀G, hv₀_not_G₁⟩)
  let D := reachableComponent H' v₀
  have hD_comp : IsGraphComponent D H' := isGraphComponent_reachableComponent hv₀H'
  have hv₀D : v₀ ∈ V(D) := self_mem_reachableComponent hv₀H'
  obtain ⟨w₀, hw₀_ba, hw₀D⟩ := hcatch_H'.2 D hD_comp
  obtain ⟨W_D⟩ := hD_comp.2.1.2 v₀ hv₀D w₀ hw₀D
  obtain ⟨W_H', _, _⟩ := exists_walk_up_of_le hD_comp.1 W_D
  obtain ⟨Q₀, hQ₀_H', _, _⟩ := exists_isGraphPathWithEnds_of_walk W_H'
  have hQ₀_G : IsGraphPathWithEnds S.G Q₀ v₀ w₀ := hQ₀_H'.mono hH'_le_G
  have hmeet_P : (V(Q₀) ∩ V(P)).Nonempty := by
    by_contra hnot
    have hdisj : Disjoint V(Q₀) (V(G₁) ∩ V(G₂)) :=
      hinter ▸ (not_nonempty_iff_eq_empty.mp hnot |> disjoint_iff_inter_eq_empty.mpr)
    have hVQ₀_sub := connected_subset_right_of_avoids_inter hsep hQ₀_G.le hQ₀_G.isGraphConnected
      hdisj ⟨w₀, hQ₀_G.right_mem, hba_G₂ hw₀_ba⟩
    exact (hVQ₀_sub hQ₀_G.left_mem).2 hv₀G₁
  obtain ⟨x₀, hx₀Q₀, hx₀P⟩ := hmeet_P
  obtain ⟨Q₁, hQ₁_Q₀, _, hQ₁_G⟩ := hQ₀_G.exists_subpath hx₀Q₀ hQ₀_G.right_mem
  obtain ⟨v, hvP, u₀, hu₀_ba, Q, hQ_Q₁, hQ_ft⟩ :=
    hQ₁_G.exists_isFromToPathWithEnds hx₀P hw₀_ba
  exact ⟨v, hvP, u₀, hu₀_ba, Q, (hQ_Q₁.trans hQ₁_Q₀).trans hQ₀_H'.le, hQ_ft⟩

/-- In the setup of Claim (8), if `R` is an `Ω`-path with ends `a, w` (where
`w ∈ {b''} ∪ S.Ω.interval b'' a''`) that is vertex-disjoint from every member of `P_set \ {P, P''}`,
then `R` together with `p - 1` members of `P_set \ {P, P''}` forms a crooked transaction of
cardinality `p`. -/
theorem exists_crooked_of_leap_path {p : ℕ} {P_set : Set (Graph α β)} {A B : Set α}
    {P P'' R : Graph α β} {a b a'' b'' w : α}
    (hp2 : 2 ≤ p)
    (hfence : S.IsFenceFor P_set A B)
    (hcard : P_set.ncard = 3 * p + 8)
    (hP_in : P ∈ P_set)
    (hP''_diff : P'' ∈ P_set \ {P})
    (haA : a ∈ A) (hbB : b ∈ B) (hP_ends : S.IsOmegaPathWithEnds P a b)
    (ha''A : a'' ∈ A) (hb''B : b'' ∈ B) (hP''_ends : S.IsOmegaPathWithEnds P'' a'' b'')
    (hd_ab : Disjoint (S.Ω.interval a b) (S.transactionEnds P_set))
    (hd_b''a'' : Disjoint (S.Ω.interval b'' a'') (S.transactionEnds P_set))
    (hw_in : w ∈ ({b''} : Set α) ∪ S.Ω.interval b'' a'')
    (hR_ends : S.IsOmegaPathWithEnds R a w)
    (hdisj_R : ∀ R₀ ∈ P_set \ {P, P''}, Disjoint V(R) V(R₀)) :
    ∃ P_set_c : Set (Graph α β), S.IsCrookedTransaction P_set_c ∧ P_set_c.ncard = p := by
  classical
  let W := S.transactionEnds P_set
  have hW_bar : W ⊆ S.Ω.bar := S.transactionEnds_subset_bar P_set
  have haW : a ∈ A ∩ W := ⟨haA, hP_ends.mem_transactionEnds_left S hP_in⟩
  have hbW : b ∈ B ∩ W := ⟨hbB, hP_ends.mem_transactionEnds_right S hP_in⟩
  have ha''W : a'' ∈ A ∩ W := ⟨ha''A, hP''_ends.mem_transactionEnds_left S hP''_diff.1⟩
  have hb''W : b'' ∈ B ∩ W := ⟨hb''B, hP''_ends.mem_transactionEnds_right S hP''_diff.1⟩
  have hdisj_PP'' : Disjoint V(P) V(P'') := hfence.1.2 hP_in hP''_diff.1 (Ne.symm hP''_diff.2)
  have ha''_ne_a : a'' ≠ a :=
    fun h => disjoint_left.mp hdisj_PP'' hP_ends.1.left_mem (h ▸ hP''_ends.1.left_mem)
  have hb''_ne_b : b'' ≠ b :=
    fun h => disjoint_left.mp hdisj_PP'' hP_ends.1.right_mem (h ▸ hP''_ends.1.right_mem)
  have hb''_aa'' : b'' ∈ S.Ω.interval a a'' :=
    (S.Ω.mem_interval_of_mem_A_of_disjoint_AB hfence.2.1 hW_bar haW hbW hd_ab ha''W ha''_ne_a
        hb''W).2
  have ha''_b''a : a'' ∈ S.Ω.interval b'' a := S.Ω.mem_interval_rotate_left hb''_aa''
  -- Interval fence `(A_f, B_f) = ({a'', a} ∪ S.Ω.interval a'' a, S.Ω.interval a a'')`.
  let A_f : Set α := {a'', a} ∪ S.Ω.interval a'' a
  let B_f : Set α := S.Ω.interval a a''
  have hfence_f : S.Ω.IsFence A_f B_f :=
    S.Ω.isFence_interval_compl hP''_ends.2.2.1 hP_ends.2.2.1 ha''_ne_a
  have ha_Af : a ∈ A_f := Or.inl (Or.inr rfl)
  have hw_Bf : w ∈ B_f := by
    rcases hw_in with rfl | hw_int
    · exact hb''_aa''
    · exact S.Ω.interval_subset_interval_right hb''_aa'' hw_int
  -- Every `R₀ ∈ P_set \ {P, P''}` has ends `a₀ ∈ A_f`, `b₀ ∈ B_f`, and crosses `R`.
  have hR₀_props : ∀ R₀ ∈ P_set \ {P, P''},
      (∃ a₀ ∈ A_f, ∃ b₀ ∈ B_f, S.IsOmegaPathWithEnds R₀ a₀ b₀) ∧
      S.OmegaPathsCross R R₀ := by
    intro R₀ ⟨hR₀_in, hR₀_not⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hR₀_not
    obtain ⟨a₀, ha₀A, b₀, hb₀B, hR₀_ends⟩ := hfence.2.2 R₀ hR₀_in
    have ha₀W : a₀ ∈ A ∩ W := ⟨ha₀A, hR₀_ends.mem_transactionEnds_left S hR₀_in⟩
    have hb₀W : b₀ ∈ B ∩ W := ⟨hb₀B, hR₀_ends.mem_transactionEnds_right S hR₀_in⟩
    have hdisj_R₀P : Disjoint V(R₀) V(P) := hfence.1.2 hR₀_in hP_in hR₀_not.1
    have hdisj_R₀P'' : Disjoint V(R₀) V(P'') := hfence.1.2 hR₀_in hP''_diff.1 hR₀_not.2
    have ha₀_ne_a : a₀ ≠ a :=
      fun h => disjoint_left.mp hdisj_R₀P hR₀_ends.1.left_mem (h ▸ hP_ends.1.left_mem)
    have ha₀_ne_a'' : a₀ ≠ a'' :=
      fun h => disjoint_left.mp hdisj_R₀P'' hR₀_ends.1.left_mem (h ▸ hP''_ends.1.left_mem)
    have hb₀_ne_b'' : b₀ ≠ b'' :=
      fun h => disjoint_left.mp hdisj_R₀P'' hR₀_ends.1.right_mem (h ▸ hP''_ends.1.right_mem)
    have hb_aa₀ : b ∈ S.Ω.interval a a₀ :=
      (S.Ω.mem_interval_of_mem_A_of_disjoint_AB hfence.2.1 hW_bar haW hbW hd_ab ha₀W ha₀_ne_a hbW).2
    have ha₀_ba : a₀ ∈ S.Ω.interval b a := S.Ω.mem_interval_rotate_left hb_aa₀
    have ha''_ba₀ : a'' ∈ S.Ω.interval b a₀ :=
      (S.Ω.mem_interval_of_mem_B_of_disjoint_AB hfence.2.1.symm hW_bar hb''W ha''W hd_b''a''
        hbW ha₀W ha₀_ne_a'').1
    have ha₀_a''a : a₀ ∈ S.Ω.interval a'' a :=
      S.Ω.mem_interval_right_of_mem_interval_left ha₀_ba ha''_ba₀
    have ha_b''b₀ : a ∈ S.Ω.interval b'' b₀ :=
      (S.Ω.mem_interval_of_mem_A_of_disjoint_AB hfence.2.1.symm hW_bar hb''W ha''W hd_b''a''
        hb₀W hb₀_ne_b'' haW).2
    have hb₀_ab'' : b₀ ∈ S.Ω.interval a b'' := S.Ω.mem_interval_rotate_left ha_b''b₀
    have ha₀_Af : a₀ ∈ A_f := Or.inr ha₀_a''a
    have hb₀_Bf : b₀ ∈ B_f := S.Ω.interval_subset_interval_left hb''_aa'' hb₀_ab''
    have hb₀_aw : b₀ ∈ S.Ω.interval a w := by
      rcases hw_in with rfl | hw_int
      · exact hb₀_ab''
      · have hb''_aw : b'' ∈ S.Ω.interval a w :=
          S.Ω.mem_interval_left_of_mem_interval_right hb''_aa'' hw_int
        exact S.Ω.interval_subset_interval_left hb''_aw hb₀_ab''
    have ha₀_wa : a₀ ∈ S.Ω.interval w a := by
      rcases hw_in with rfl | hw_int
      · exact S.Ω.interval_subset_interval_right ha''_b''a ha₀_a''a
      · have ha''_wa : a'' ∈ S.Ω.interval w a :=
          S.Ω.mem_interval_right_of_mem_interval_left ha''_b''a hw_int
        exact S.Ω.interval_subset_interval_right ha''_wa ha₀_a''a
    have hcr : S.Ω.Crosses a w a₀ b₀ :=
      S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hb₀_aw, ha₀_wa⟩)
    have hdisj_RR₀ : Disjoint V(R) V(R₀) :=
      hdisj_R R₀ ⟨hR₀_in, by simp [hR₀_not.1, hR₀_not.2]⟩
    exact ⟨⟨a₀, ha₀_Af, b₀, hb₀_Bf, hR₀_ends⟩,
      ⟨hdisj_RR₀, a, w, a₀, b₀, hR_ends, hR₀_ends, hcr⟩⟩
  -- Choose a subset `M ⊆ P_set \ {P, P''}` of cardinality `p - 1`.
  have hfin_P : P_set.Finite := hfence.1.finite S
  have hfin_diff : (P_set \ {P, P''}).Finite := hfin_P.sdiff
  have hcard_diff : p - 1 ≤ (P_set \ {P, P''}).ncard := by
    have h_eq : P_set \ {P, P''} = (P_set \ {P}) \ {P''} := by
      ext Q
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    rw [h_eq, ncard_sdiff_singleton_of_mem hP''_diff, ncard_sdiff_singleton_of_mem hP_in]
    omega
  have hex_sub : ∀ k ≤ (P_set \ {P, P''}).ncard, ∃ M ⊆ P_set \ {P, P''}, M.ncard = k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨∅, empty_subset _, ncard_empty _⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, hM_sub, hM_card⟩ := ih (Nat.le_of_succ_le hk)
      have hM_fin : M.Finite := hfin_diff.subset hM_sub
      have h_diff_pos : 0 < ((P_set \ {P, P''}) \ M).ncard := by
        rw [ncard_sdiff hM_sub hM_fin]
        omega
      obtain ⟨Q₀, hQ₀_in, hQ₀_not_M⟩ := (ncard_pos hfin_diff.sdiff).mp h_diff_pos
      refine ⟨insert Q₀ M, insert_subset hQ₀_in hM_sub, ?_⟩
      rw [ncard_insert_of_notMem hQ₀_not_M hM_fin, hM_card]
  obtain ⟨M, hM_sub, hM_card⟩ := hex_sub (p - 1) hcard_diff
  have hfin_M : M.Finite := hfin_diff.subset hM_sub
  have hR_not_M : R ∉ M := by
    intro hRM
    exact disjoint_left.mp (hdisj_R R (hM_sub hRM)) hR_ends.1.left_mem hR_ends.1.left_mem
  let P_set_c := insert R M
  have hcard_c : P_set_c.ncard = p := by
    rw [ncard_insert_of_notMem hR_not_M hfin_M, hM_card]
    omega
  have htrans_c : S.IsTransaction P_set_c := by
    refine ⟨A_f, B_f, ⟨?_, ?_⟩, hfence_f, ?_⟩
    · rintro Q (rfl | hQM)
      · exact ⟨a, w, hR_ends⟩
      · exact hfence.1.1 Q (hM_sub hQM).1
    · rintro Q₁ (rfl | hQ₁M) Q₂ (rfl | hQ₂M) hne
      · exact (hne rfl).elim
      · exact hdisj_R Q₂ (hM_sub hQ₂M)
      · exact (hdisj_R Q₁ (hM_sub hQ₁M)).symm
      · exact hfence.1.2 (hM_sub hQ₁M).1 (hM_sub hQ₂M).1 hne
    · rintro Q (rfl | hQM)
      · exact ⟨a, ha_Af, w, hw_Bf, hR_ends⟩
      · exact (hR₀_props Q (hM_sub hQM)).1
  have hM_ne : M.Nonempty := (ncard_pos hfin_M).mp (by omega)
  obtain ⟨R₀_wit, hR₀_wit⟩ := hM_ne
  refine ⟨P_set_c, ⟨htrans_c, ?_⟩, hcard_c⟩
  rintro Q (rfl | hQM) hperQ
  · rcases (hR₀_props R₀_wit (hM_sub hR₀_wit)).2 with ⟨hd, s₁, t₁, s₂, t₂, h1, h2, hcr⟩
    exact S.not_omegaPathsCross_of_isPeripheralIn hperQ (Or.inr hR₀_wit)
      ⟨hd.symm, s₂, t₂, s₁, t₁, h2, h1, hcr.symm⟩
  · exact S.not_omegaPathsCross_of_isPeripheralIn hperQ (Or.inl rfl)
      (hR₀_props Q (hM_sub hQM)).2

/-- **Graph Minors IX, (6.1), Claim (8)** (page 57):
"If $H'$ is a subgraph of $G$ such that $H \subseteq H'$, $\Omega(b, a)$ catches $H'$, and
there is a path of $G$ between $a$ and $b$ avoiding $V(H')$, then $H' = H$." -/
theorem lemma_6_1_claim_8 {p : ℕ} {P_set : Set (Graph α β)} {P G₁ G₂ H H' : Graph α β} {a b : α}
    (hp2 : 2 ≤ p)
    (_hp3 : p ≠ 3)
    (_hconn3 : S.IsKConnected 3)
    (_hconn4 : S.IsInternallyKConnected 4)
    (_hsimple : IsSimpleGraph S.G)
    (htrans : S.IsTransaction P_set)
    (hcard : P_set.ncard = 3 * p + 8)
    (hno_int : ∀ R ∈ P_set, Disjoint (pathInternalVerts S.G R) S.Ω.bar)
    (hmax : ∀ P_set' : Set (Graph α β),
      S.IsTransaction P_set' →
      P_set'.ncard = 3 * p + 8 →
      (∀ R ∈ P_set', Disjoint (pathInternalVerts S.G R) S.Ω.bar) →
      S.coveredComponentUnion P_set ⊆ S.coveredComponentUnion P_set' →
      S.coveredComponentUnion P_set = S.coveredComponentUnion P_set')
    (hno_crooked : ∀ P_set_c : Set (Graph α β), S.IsCrookedTransaction P_set_c → P_set_c.ncard ≠ p)
    (hP_in : P ∈ P_set)
    (hP_ends : S.IsOmegaPathWithEnds P a b)
    (hd_ab : Disjoint (S.Ω.interval a b) (S.transactionEnds P_set))
    (hsep : IsGraphSeparation S.G G₁ G₂)
    (hinter : V(G₁) ∩ V(G₂) = V(P))
    (_hP_G₁ : P ≤ G₁)
    (hab_empty : S.Ω.interval a b = ∅)
    (hba_G₂ : S.Ω.interval b a ⊆ V(G₂))
    (hHG : H ≤ S.G)
    (_hH_del_G₂ : H = deleteVertices G₂ V(G₁))
    (hH_del_G : H = deleteVertices S.G V(G₁))
    (hVH : V(H) = V(S.G) \ V(G₁))
    (hG₁_eq : G₁ = deleteVertices S.G V(H))
    (hcatch_H : Catches (S.Ω.interval b a) H)
    (hH_le_H' : H ≤ H')
    (hH'_le_G : H' ≤ S.G)
    (hcatch_H' : Catches (S.Ω.interval b a) H')
    (hex_path : ∃ P' : Graph α β, IsGraphPathWithEnds S.G P' a b ∧ Avoids P' V(H')) :
    H' = H := by
  by_contra hne
  obtain ⟨P', hP', hav'⟩ := hex_path
  have hdisj_P'_H : Disjoint V(P') V(H) := Disjoint.mono_right hH_le_H'.vertexSet_mono hav'.symm
  have hP'_le : P' ≤ G₁ := hG₁_eq ▸ le_deleteVertices hP'.le hdisj_P'_H
  have hP'_ends : S.IsOmegaPathWithEnds P' a b :=
    ⟨hP', hP_ends.2.1, hP_ends.2.2.1, hP_ends.2.2.2⟩
  have hno_int_P' : Disjoint (pathInternalVerts S.G P') S.Ω.bar := by
    rw [disjoint_left]
    rintro z ⟨hzP', hz_not_ends⟩ hz_bar
    rw [hP'.pathEnds_eq, mem_insert_iff, mem_singleton_iff, not_or] at hz_not_ends
    rcases S.Ω.mem_interval_or_interval_swap hP_ends.2.2.1 hP_ends.2.2.2 hz_bar
      hP_ends.2.1 hz_not_ends.1 hz_not_ends.2 with hz_ab | hz_ba
    · exact (hab_empty ▸ hz_ab).elim
    · exact disjoint_left.mp hav' (hH_le_H'.vertexSet_mono (hcatch_H.1 hz_ba)) hzP'
  have hab_G₁ : S.Ω.interval a b ⊆ V(G₁) := hab_empty ▸ empty_subset _
  let P_set' := (P_set \ {P}) ∪ {P'}
  obtain ⟨hP'_not_in, htrans', hcard', hno_int', hW_eq, hper_P', hper_iff, hU_eq, hC_eq⟩ :=
    S.replacement_same_ends_properties htrans hcard hno_int hmax hP_in hP_ends hd_ab hsep hinter
      hab_G₁ hba_G₂ hP'_ends hP'_le hno_int_P'
  -- By `H' ≠ H`, obtain `v ∈ V(P)`, `u₀ ∈ S.Ω.interval b a`, and `Q ≤ H'` from `v` to `u₀`.
  obtain ⟨v, hvP, u₀, hu₀_ba, Q, hQ_H', hQ_ft⟩ :=
    S.exists_fromToPath_from_P_to_ba_of_ne hsep hinter hba_G₂ hHG hH_del_G hVH hH_le_H'
      hH'_le_G hcatch_H' hne
  have hper_P : S.IsPeripheralIn P_set P := ⟨hP_in, a, b, hP_ends, Or.inl hd_ab⟩
  have hv_not_C' : v ∉ S.coveredComponentUnion P_set' := by
    rw [← hC_eq]
    exact fun hvC => disjoint_left.mp (S.disjoint_coveredComponentUnion_of_isPeripheralIn hP_in
        hper_P)
      hvC hvP
  have hdisj_Q_P' : Disjoint V(Q) V(P') := Disjoint.mono_left hQ_H'.vertexSet_mono hav'
  have hcard_ge2 : 2 ≤ P_set.ncard := by omega
  have hcard'_ge2 : 2 ≤ P_set'.ncard := by
    change 2 ≤ (P_set \ {P} ∪ {P'}).ncard
    omega
  obtain ⟨_, hU_P'⟩ :=
    S.peripheralIntervalSet_eq_interval htrans' hcard'_ge2 (Or.inr rfl) hP'_ends (hW_eq ▸ hd_ab)
  -- `P_set'` must have a second peripheral member `P'' ∈ P_set \ {P}`.
  have hex_P'' : ∃ P'' ∈ P_set \ {P}, S.IsPeripheralIn P_set' P'' := by
    by_contra! hno_P''
    have hper_only_P' : ∀ R ∈ P_set', S.IsPeripheralIn P_set' R → R = P' := by
      rintro R (hR | rfl) hperR
      · exact (hno_P'' R hR hperR).elim
      · rfl
    have hu₀_U' : u₀ ∈ S.transactionPeripheralUnion P_set' := by
      refine ⟨hu₀_ba.1.1, mem_iInter₂.mpr fun R ⟨hR_in, hperR⟩ => ?_⟩
      rcases hper_only_P' R hR_in hperR with rfl
      exact hU_P' ▸ hu₀_ba
    have hv_in_C' : v ∈ S.coveredComponentUnion P_set' := by
      refine ⟨hP_ends.1.le.vertexSet_mono hvP, u₀, hu₀_U', Q, hQ_ft.1, fun R hR_in hperR => ?_⟩
      rcases hper_only_P' R hR_in hperR with rfl
      exact hdisj_Q_P'.symm
    exact hv_not_C' hv_in_C'
  obtain ⟨P'', hP''_diff, hper_P''_in'⟩ := hex_P''
  have hper_P'' : S.IsPeripheralIn P_set P'' := (hper_iff P'' hP''_diff).mp hper_P''_in'
  -- Every peripheral member of `P_set'` is either `P'` or `P''`.
  obtain ⟨_, _, hfence'⟩ := htrans'
  have hper'_eq : ∀ R ∈ P_set', S.IsPeripheralIn P_set' R → R = P' ∨ R = P'' := by
    intro R hR_in hperR
    by_contra! hne_both
    exact hfence'.not_three_peripheral S hper_P' hper_P''_in' hperR
      (Ne.symm ( fun h => hP'_not_in (h ▸ hP''_diff) ))
      hne_both.1.symm hne_both.2.symm
  -- Orient the fence `(A, B)` of `P_set` so `a ∈ A` and `b ∈ B`.
  obtain ⟨A₀, B₀, hfence₀⟩ := htrans
  have hex_fence_AB : ∃ A B : Set α, S.IsFenceFor P_set A B ∧ a ∈ A ∧ b ∈ B := by
    obtain ⟨a₀, ha₀A, b₀, hb₀B, hP₀⟩ := hfence₀.2.2 P hP_in
    rcases hP_ends.ends_eq S hP₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨A₀, B₀, hfence₀, ha₀A, hb₀B⟩
    · refine ⟨B₀, A₀, ⟨hfence₀.1, hfence₀.2.1.symm, fun R hR => ?_⟩, hb₀B, ha₀A⟩
      obtain ⟨x, hx, y, hy, hR_xy⟩ := hfence₀.2.2 R hR
      exact ⟨y, hy, x, hx, hR_xy.symm S⟩
  obtain ⟨A, B, hfence, haA, hbB⟩ := hex_fence_AB
  obtain ⟨a'', ha''A, b'', hb''B, hP''_ends⟩ := hfence.2.2 P'' hP''_diff.1
  let W := S.transactionEnds P_set
  have hW_bar : W ⊆ S.Ω.bar := S.transactionEnds_subset_bar P_set
  have haW : a ∈ A ∩ W := ⟨haA, hP_ends.mem_transactionEnds_left S hP_in⟩
  have hbW : b ∈ B ∩ W := ⟨hbB, hP_ends.mem_transactionEnds_right S hP_in⟩
  have ha''W : a'' ∈ A ∩ W := ⟨ha''A, hP''_ends.mem_transactionEnds_left S hP''_diff.1⟩
  have hb''W : b'' ∈ B ∩ W := ⟨hb''B, hP''_ends.mem_transactionEnds_right S hP''_diff.1⟩
  have hdisj_PP'' : Disjoint V(P) V(P'') := hfence.1.2 hP_in hP''_diff.1 (Ne.symm hP''_diff.2)
  have ha''_ne_a : a'' ≠ a :=
    fun h => disjoint_left.mp hdisj_PP'' hP_ends.1.left_mem (h ▸ hP''_ends.1.left_mem)
  have ha_in_a''b'' : a ∈ S.Ω.interval a'' b'' :=
    (S.Ω.mem_interval_of_mem_A_of_disjoint_AB hfence.2.1 hW_bar haW hbW hd_ab ha''W ha''_ne_a
        hb''W).1
  have hd_b''a'' : Disjoint (S.Ω.interval b'' a'') W := by
    rcases (hP''_ends.isPeripheralIn_iff S hP''_diff.1).mp hper_P'' with hd₁ | hd₂
    · exact (disjoint_left.mp hd₁ ha_in_a''b'' haW.2).elim
    · exact hd₂
  obtain ⟨_, hU_P''⟩ := S.peripheralIntervalSet_eq_interval ⟨A, B, hfence⟩ hcard_ge2
    hP''_diff.1 (hP''_ends.symm S) hd_b''a''
  have hU_P''_in' : S.peripheralIntervalSet P_set' P'' = S.Ω.interval a'' b'' := by
    unfold P_set' peripheralIntervalSet
    rw [hW_eq]
    exact hU_P''
  have hU'_eq_inter : S.transactionPeripheralUnion P_set' =
      S.Ω.interval b a ∩ S.Ω.interval a'' b'' := by
    ext x
    simp only [transactionPeripheralUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro ⟨_, hx⟩
      exact ⟨hU_P' ▸ hx P' ⟨Or.inr rfl, hper_P'⟩, hU_P''_in' ▸
          hx P'' ⟨Or.inl hP''_diff, hper_P''_in'⟩⟩
    · rintro ⟨hx_ba, hx_a''b''⟩
      refine ⟨hx_ba.1.1, fun R ⟨hR_in, hperR⟩ => ?_⟩
      rcases hper'_eq R hR_in hperR with rfl | rfl
      · exact hU_P'.symm ▸ hx_ba
      · exact hU_P''_in'.symm ▸ hx_a''b''
  -- Take the minimal subpath `Q' ≤ Q` from `{v}` to `V(P'') ∪ S.Ω.interval b a`.
  obtain ⟨v', hv'_eq, u, hu_in, Q', hQ'_Q, hQ'_ft_raw⟩ :=
    hQ_ft.1.exists_isFromToPathWithEnds (X := {v}) (Y := V(P'') ∪ S.Ω.interval b a)
      (mem_singleton v) (Or.inr hu₀_ba)
  have hQ'_ft : IsFromToPathWithEnds S.G Q' {v} (V(P'') ∪ S.Ω.interval b a) v u :=
    mem_singleton_iff.mp hv'_eq ▸ hQ'_ft_raw
  have hdisj_Q'_P' : Disjoint V(Q') V(P') := hdisj_Q_P'.mono_left hQ'_Q.vertexSet_mono
  have hVQ'_inter_P : V(Q') ∩ V(P) = {v} := by
    refine Subset.antisymm (fun z ⟨hzQ', hzP⟩ => ?_)
      (singleton_subset_iff.mpr ⟨hQ'_ft.1.left_mem, hvP⟩)
    have : z ∈ V(Q) ∩ V(P) := ⟨hQ'_Q.vertexSet_mono hzQ', hzP⟩
    rwa [hQ_ft.2.1] at this
  -- Any path in `S.G` from `v` to `U(P_set')` avoiding `V(P')` and `V(P'')` contradicts `v ∉
  -- C(P_set')`.
  have hno_path_to_U' : ∀ {w : α} {M : Graph α β},
      w ∈ S.transactionPeripheralUnion P_set' →
      IsGraphPathWithEnds S.G M v w →
      Disjoint V(M) V(P') → Disjoint V(M) V(P'') → False := by
    intro w M hw_U' hM hd_P' hd_P''
    refine hv_not_C' ⟨hP_ends.1.le.vertexSet_mono hvP, w, hw_U', M, hM, fun R hR_in hperR => ?_⟩
    rcases hper'_eq R hR_in hperR with rfl | rfl
    · exact hd_P'.symm
    · exact hd_P''.symm
  -- Deduce `u ∈ V(P'') ∨ u ∈ S.Ω.interval b'' a''`.
  have hu_P''_or_b''a'' : u ∈ V(P'') ∨ u ∈ S.Ω.interval b'' a'' := by
    by_cases huP'' : u ∈ V(P'')
    · exact Or.inl huP''
    · have hu_ba : u ∈ S.Ω.interval b a := hu_in.resolve_left huP''
      have hdisj_Q'_P'' : Disjoint V(Q') V(P'') := by
        rw [disjoint_left]
        intro z hzQ' hzP''
        have hzu : z = u := by
          have : z ∈ V(Q') ∩ (V(P'') ∪ S.Ω.interval b a) := ⟨hzQ', Or.inl hzP''⟩
          rwa [hQ'_ft.2.2, mem_singleton_iff] at this
        exact huP'' (hzu ▸ hzP'')
      have hu_not_U' : u ∉ S.transactionPeripheralUnion P_set' :=
        fun hu_U' => hno_path_to_U' hu_U' hQ'_ft.1 hdisj_Q'_P' hdisj_Q'_P''
      have hu_not_a''b'' : u ∉ S.Ω.interval a'' b'' :=
        fun hu_a''b'' => hu_not_U' (hU'_eq_inter.symm ▸ ⟨hu_ba, hu_a''b''⟩)
      have hu_ne_a'' : u ≠ a'' := fun h => huP'' (h ▸ hP''_ends.1.left_mem)
      have hu_ne_b'' : u ≠ b'' := fun h => huP'' (h ▸ hP''_ends.1.right_mem)
      exact Or.inr ((S.Ω.mem_interval_or_interval_swap hP''_ends.2.2.1 hP''_ends.2.2.2 hu_ba.1.1
        hP''_ends.2.1 hu_ne_a'' hu_ne_b'').resolve_left hu_not_a''b'')
  -- Deduce `Disjoint V(Q') V(R₀)` for every `R₀ ∈ P_set \ {P, P''}`.
  have hdisj_Q'_R₀ : ∀ R₀ ∈ P_set \ {P, P''}, Disjoint V(Q') V(R₀) := by
    intro R₀ ⟨hR₀_in, hR₀_not⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hR₀_not
    rw [disjoint_left]
    intro z hzQ' hzR₀
    obtain ⟨a₀, ha₀A, b₀, hb₀B, hR₀_ends⟩ := hfence.2.2 R₀ hR₀_in
    have ha₀W : a₀ ∈ A ∩ W := ⟨ha₀A, hR₀_ends.mem_transactionEnds_left S hR₀_in⟩
    have hdisj_R₀P : Disjoint V(R₀) V(P) := hfence.1.2 hR₀_in hP_in hR₀_not.1
    have hdisj_R₀P'' : Disjoint V(R₀) V(P'') := hfence.1.2 hR₀_in hP''_diff.1 hR₀_not.2
    have hdisj_R₀P' : Disjoint V(R₀) V(P') := hfence'.1.2 (Or.inl ⟨hR₀_in, hR₀_not.1⟩) (Or.inr rfl)
      (fun h => hP'_not_in (h ▸ ⟨hR₀_in, hR₀_not.1⟩))
    have ha₀_ne_a : a₀ ≠ a :=
      fun h => disjoint_left.mp hdisj_R₀P hR₀_ends.1.left_mem (h ▸ hP_ends.1.left_mem)
    have ha₀_ne_a'' : a₀ ≠ a'' :=
      fun h => disjoint_left.mp hdisj_R₀P'' hR₀_ends.1.left_mem (h ▸ hP''_ends.1.left_mem)
    have hb_aa₀ : b ∈ S.Ω.interval a a₀ :=
      (S.Ω.mem_interval_of_mem_A_of_disjoint_AB hfence.2.1 hW_bar haW hbW hd_ab ha₀W ha₀_ne_a hbW).2
    have ha₀_ba : a₀ ∈ S.Ω.interval b a := S.Ω.mem_interval_rotate_left hb_aa₀
    have hb''_a₀a'' : b'' ∈ S.Ω.interval a₀ a'' :=
      (S.Ω.mem_interval_of_mem_B_of_disjoint_AB hfence.2.1.symm hW_bar hb''W ha''W hd_b''a''
        hb''W ha₀W ha₀_ne_a'').2
    have ha₀_a''b'' : a₀ ∈ S.Ω.interval a'' b'' := S.Ω.mem_interval_rotate_right hb''_a₀a''
    have ha₀_U' : a₀ ∈ S.transactionPeripheralUnion P_set' :=
      hU'_eq_inter.symm ▸ ⟨ha₀_ba, ha₀_a''b''⟩
    obtain ⟨Q'_vz, Q'_zu, hQ'_vz_le, _, _, hQ'_zu_path, _, hinter_Q', _⟩ :=
      hQ'_ft.1.exists_split_at hzQ'
    obtain ⟨Q'_vz_G, _, _, hQ'_vz_path_G⟩ :=
      hQ'_ft.1.exists_subpath hQ'_ft.1.left_mem hzQ'
    obtain ⟨R₀_za, hR₀_za_le, _, hR₀_za_path_G⟩ :=
      hR₀_ends.1.exists_subpath hzR₀ hR₀_ends.1.left_mem
    have hQ'_vz_eq : Q'_vz_G = Q'_vz :=
      hQ'_ft.1.subpath_unique_of_left (hQ'_vz_path_G.of_le ‹Q'_vz_G ≤ Q'›) ‹IsGraphPathWithEnds Q'
          Q'_vz v z›
    have hdisj_vz_P'' : Disjoint V(Q'_vz_G) V(P'') := by
      rw [hQ'_vz_eq, disjoint_left]
      intro y hy_vz hyP''
      have hyu : y = u := by
        have : y ∈ V(Q') ∩ (V(P'') ∪ S.Ω.interval b a) :=
          ⟨hQ'_vz_le.vertexSet_mono hy_vz, Or.inl hyP''⟩
        rwa [hQ'_ft.2.2, mem_singleton_iff] at this
      subst hyu
      have hyz : y = z := by
        have : y ∈ V(Q'_vz) ∩ V(Q'_zu) := ⟨hy_vz, hQ'_zu_path.right_mem⟩
        rwa [hinter_Q', mem_singleton_iff] at this
      exact disjoint_left.mp hdisj_R₀P'' (hyz ▸ hzR₀) hyP''
    obtain ⟨M, hM_path, hVM_sub⟩ :=
      exists_path_subset_union_of_paths hQ'_vz_path_G hR₀_za_path_G
    have hdisj_M_P' : Disjoint V(M) V(P') :=
      (disjoint_union_left.mpr ⟨hdisj_Q'_P'.mono_left ‹Q'_vz_G ≤ Q'›.vertexSet_mono,
        hdisj_R₀P'.mono_left hR₀_za_le.vertexSet_mono⟩).mono_left hVM_sub
    have hdisj_M_P'' : Disjoint V(M) V(P'') :=
      (disjoint_union_left.mpr ⟨hdisj_vz_P'',
        hdisj_R₀P''.mono_left hR₀_za_le.vertexSet_mono⟩).mono_left hVM_sub
    exact hno_path_to_U' ha₀_U' hM_path hdisj_M_P' hdisj_M_P''
  -- Construct `(R, w)` with `w ∈ {b''} ∪ S.Ω.interval b'' a''` and `S.IsOmegaPathWithEnds R a w`.
  obtain ⟨P_av, hP_av_le, _, hP_av_G⟩ := hP_ends.1.exists_subpath hP_ends.1.left_mem hvP
  have hinter_av_Q' : V(P_av) ∩ V(Q') = {v} := by
    refine Subset.antisymm (fun z ⟨hz_av, hzQ'⟩ => ?_)
      (singleton_subset_iff.mpr ⟨hP_av_G.right_mem, hQ'_ft.1.left_mem⟩)
    have : z ∈ V(Q') ∩ V(P) := ⟨hzQ', hP_av_le.vertexSet_mono hz_av⟩
    rwa [hVQ'_inter_P] at this
  let R₁ := subgraphUnion S.G P_av Q'
  have hR₁_G : IsGraphPathWithEnds S.G R₁ a u := hP_av_G.subgraphUnion hQ'_ft.1 hinter_av_Q'
  have hex_R : ∃ R : Graph α β, ∃ w ∈ ({b''} : Set α) ∪ S.Ω.interval b'' a'',
      S.IsOmegaPathWithEnds R a w ∧
      ∀ R₀ ∈ P_set \ {P, P''}, Disjoint V(R) V(R₀) := by
    rcases hu_P''_or_b''a'' with huP'' | hu_b''a''
    · obtain ⟨P''_ub'', hP''_ub''_le, _, hP''_ub''_G⟩ :=
        hP''_ends.1.exists_subpath huP'' hP''_ends.1.right_mem
      have hinter_R₁_ub'' : V(R₁) ∩ V(P''_ub'') = {u} := by
        refine Subset.antisymm (fun z ⟨hzR₁, hz_ub''⟩ => ?_)
          (singleton_subset_iff.mpr ⟨hR₁_G.right_mem, hP''_ub''_G.left_mem⟩)
        have hzP'' : z ∈ V(P'') := hP''_ub''_le.vertexSet_mono hz_ub''
        rcases (vertexSet_subgraphUnion S.G P_av Q' ▸ hzR₁ : z ∈ V(P_av) ∪ V(Q')) with hz_av | hzQ'
        · exact (disjoint_left.mp hdisj_PP'' (hP_av_le.vertexSet_mono hz_av) hzP'').elim
        · have : z ∈ V(Q') ∩ (V(P'') ∪ S.Ω.interval b a) := ⟨hzQ', Or.inl hzP''⟩
          rwa [hQ'_ft.2.2] at this
      let R := subgraphUnion S.G R₁ P''_ub''
      have hR_G : IsGraphPathWithEnds S.G R a b'' := hR₁_G.subgraphUnion hP''_ub''_G hinter_R₁_ub''
      have ha_ne_b'' : a ≠ b'' :=
        fun h => disjoint_left.mp hdisj_PP'' hP_ends.1.left_mem (h ▸ hP''_ends.1.right_mem)
      refine ⟨R, b'', Or.inl rfl, ⟨hR_G, ha_ne_b'', hP_ends.2.2.1, hP''_ends.2.2.2⟩,
        fun R₀ hR₀ => ?_⟩
      have hR₀_not := hR₀.2
      rw [mem_insert_iff, mem_singleton_iff, not_or] at hR₀_not
      rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, disjoint_union_left,
          disjoint_union_left]
      exact ⟨⟨(hfence.1.2 hP_in hR₀.1 (Ne.symm hR₀_not.1)).mono_left hP_av_le.vertexSet_mono,
        hdisj_Q'_R₀ R₀ hR₀⟩,
        (hfence.1.2 hP''_diff.1 hR₀.1 (Ne.symm hR₀_not.2)).mono_left hP''_ub''_le.vertexSet_mono⟩
    · have ha_ne_u : a ≠ u :=
        fun h => disjoint_left.mp hd_b''a'' (h ▸ hu_b''a'') haW.2
      refine ⟨R₁, u, Or.inr hu_b''a'', ⟨hR₁_G, ha_ne_u, hP_ends.2.2.1, hu_b''a''.1.1⟩,
        fun R₀ hR₀ => ?_⟩
      have hR₀_not := hR₀.2
      rw [mem_insert_iff, mem_singleton_iff, not_or] at hR₀_not
      rw [vertexSet_subgraphUnion, disjoint_union_left]
      exact ⟨(hfence.1.2 hP_in hR₀.1 (Ne.symm hR₀_not.1)).mono_left hP_av_le.vertexSet_mono,
        hdisj_Q'_R₀ R₀ hR₀⟩
  obtain ⟨R, w, hw_in, hR_ends, hdisj_R⟩ := hex_R
  obtain ⟨P_set_c, hcr_c, hcard_c⟩ :=
    S.exists_crooked_of_leap_path hp2 hfence hcard hP_in hP''_diff haA hbB hP_ends ha''A hb''B
      hP''_ends hd_ab hd_b''a'' hw_in hR_ends hdisj_R
  exact hno_crooked P_set_c hcr_c hcard_c

/-- Deduction of `G₁ = P` from `(7)`, `(8)`, and `(2.1)` (`theorem_2_1_proof`, Graph Minors IX,
Section 6,
page 57:
"As $H = G_2 \setminus V(G_1)$ and $G_1$ is induced, it follows that $G_1 = G \setminus
V(H)$. Hence, if $G_1 \ne P$, then by (2.1) there would be a separation $(J_1, J_2)$ of $G$
with $\{a, b\} \subseteq V(J_1)$, $|V(J_1 \cap J_2)| = 2$, $H \subseteq J_1$ and $V(J_1) \ne
V(G)$. But then $(J_2, J_1)$ would by (7) be a separation of $(G, \Omega)$, contradicting
the 3-connectedness of $(G, \Omega)$. It follows that $G_1 = P$."). -/
theorem eq_path_of_claim_7_and_8 {P G₁ H : Graph α β} {a b : α}
    (hconn3 : S.IsKConnected 3)
    (hsimple : IsSimpleGraph S.G)
    (hP_ends : S.IsOmegaPathWithEnds P a b)
    (hHG : H ≤ S.G)
    (hG₁_eq : G₁ = deleteVertices S.G V(H))
    (hPG₁ : IsGraphPathWithEnds G₁ P a b)
    (hab_empty : S.Ω.interval a b = ∅)
    (hcatch_H : Catches (S.Ω.interval b a) H)
    (hclaim8 : ∀ H' : Graph α β, H ≤ H' → H' ≤ S.G → Catches (S.Ω.interval b a) H' →
      (∃ Q : Graph α β, IsGraphPathWithEnds S.G Q a b ∧ Avoids Q V(H')) → H' = H) :
    P = G₁ := by
  have hPG_del : IsGraphPathWithEnds (deleteVertices S.G V(H)) P a b := hG₁_eq ▸ hPG₁
  have hloopless : ∀ x : α, ¬ S.G.Adj x x := fun x ⟨e, he⟩ => hsimple.1 e he.edge_mem x he
  have hsimple' : ∀ e₁ e₂ x y, S.G.IsLink e₁ x y → S.G.IsLink e₂ x y → e₁ = e₂ :=
    fun e₁ e₂ x y h1 h2 => hsimple.2 e₁ h1.edge_mem e₂ h2.edge_mem x y h1 h2
  rcases theorem_2_1_proof hloopless hsimple' hP_ends.2.1 hHG hcatch_H hclaim8 hPG_del with
    h_eq | ⟨J₁, J₂, hsep_J, hab_J₁, hcard_J, _, _, hH_J₁, hVJ₁_ne⟩
  · exact hG₁_eq ▸ h_eq
  · exfalso
    have hbar_J₁ : S.Ω.bar ⊆ V(J₁) := by
      intro z hz_bar
      by_cases hza : z = a
      · exact hab_J₁ (Or.inl hza)
      · by_cases hzb : z = b
        · exact hab_J₁ (Or.inr hzb)
        · rcases S.Ω.mem_interval_or_interval_swap hP_ends.2.2.1 hP_ends.2.2.2 hz_bar
            hP_ends.2.1 hza hzb with hz_ab | hz_ba
          · rw [hab_empty] at hz_ab
            exact hz_ab.elim
          · exact hH_J₁.vertexSet_mono (hcatch_H.1 hz_ba)
    have hsep_soc : S.IsSocietySeparation J₂ J₁ := ⟨IsGraphSeparation.symm hsep_J, hbar_J₁⟩
    have hcard_J' : (V(J₂) ∩ V(J₁)).ncard ≤ 2 := by
      rw [inter_comm, hcard_J]
    exact hconn3 2 (by decide) J₂ J₁ ⟨hsep_soc, hcard_J', hVJ₁_ne⟩

/-- **Graph Minors IX, (6.1), Claim (9)** (page 57):
"If $P \in \mathcal{P}$ is peripheral and separating, with ends $a, b$ where $\Omega(a, b)
\cap V(\mathcal{P}) = \emptyset$, then $\Omega(a, b) = \emptyset$, $P$ is induced, and
$\Omega(b, a)$ catches $G \setminus V(P)$." -/
theorem lemma_6_1_claim_9 {p : ℕ} {P_set : Set (Graph α β)} {P : Graph α β} {a b : α}
    (hp2 : 2 ≤ p) (hp3 : p ≠ 3)
    (hconn3 : S.IsKConnected 3)
    (hconn4 : S.IsInternallyKConnected 4)
    (hno_crooked : ∀ P_set_c : Set (Graph α β), S.IsCrookedTransaction P_set_c → P_set_c.ncard ≠ p)
    (hsimple : IsSimpleGraph S.G)
    (hno_iso : ∀ v ∈ S.Ω.bar, ∃ u : α, S.G.Adj v u)
    (htrans : S.IsTransaction P_set)
    (hcard : P_set.ncard = 3 * p + 8)
    (hno_int : ∀ R ∈ P_set, Disjoint (pathInternalVerts S.G R) S.Ω.bar)
    (hmax : ∀ P_set' : Set (Graph α β),
      S.IsTransaction P_set' →
      P_set'.ncard = 3 * p + 8 →
      (∀ R ∈ P_set', Disjoint (pathInternalVerts S.G R) S.Ω.bar) →
      S.coveredComponentUnion P_set ⊆ S.coveredComponentUnion P_set' →
      S.coveredComponentUnion P_set = S.coveredComponentUnion P_set')
    (hP_in : P ∈ P_set)
    (hP_sep : S.IsSeparatingOmegaPath P)
    (hP_ends : S.IsOmegaPathWithEnds P a b)
    (hd_ab : Disjoint (S.Ω.interval a b) (S.transactionEnds P_set)) :
    S.Ω.interval a b = ∅ ∧
      P = S.G.induce V(P) ∧
      Catches (S.Ω.interval b a) (deleteVertices S.G V(P)) := by
  have hno_intP : Disjoint (pathInternalVerts S.G P) S.Ω.bar := hno_int P hP_in
  obtain ⟨G₁, G₂, H, hsep, hinter, hP_G₁, hab_G₁, hba_G₂, hHG, hH_del_G₂, hH_del_G,
    hVH, hG₁_eq, hcatch_H⟩ :=
    S.exists_minimal_separation_of_separating hP_ends hP_sep hno_intP
  have hloopless : ∀ x : α, ¬ S.G.Adj x x := fun x ⟨e, he⟩ => hsimple.1 e he.edge_mem x he
  have hclaim6 : ∀ P' : Graph α β, S.IsOmegaPath P' → P' ≤ G₁ → S.IsOmegaPathWithEnds P' a b :=
    fun P' hP'_omega hP'_le =>
      S.lemma_6_1_claim_6 htrans hcard hno_int hmax hP_in hP_ends hd_ab hsep hinter
        hab_G₁ hba_G₂ hP'_omega hP'_le
  have hab_empty : S.Ω.interval a b = ∅ :=
    S.lemma_6_1_claim_7 hconn3 hloopless hno_iso hP_ends hno_intP hsep hinter hP_G₁
      hab_G₁ hba_G₂ hclaim6
  have hclaim8 : ∀ H' : Graph α β, H ≤ H' → H' ≤ S.G → Catches (S.Ω.interval b a) H' →
      (∃ Q : Graph α β, IsGraphPathWithEnds S.G Q a b ∧ Avoids Q V(H')) → H' = H :=
    fun H' hH_le_H' hH'_le_G hcatch_H' hex_path =>
      S.lemma_6_1_claim_8 hp2 hp3 hconn3 hconn4 hsimple htrans hcard hno_int hmax hno_crooked
        hP_in hP_ends hd_ab hsep hinter hP_G₁ hab_empty hba_G₂ hHG hH_del_G₂ hH_del_G hVH
        hG₁_eq hcatch_H hH_le_H' hH'_le_G hcatch_H' hex_path
  have hPG₁ : IsGraphPathWithEnds G₁ P a b := hP_ends.1.of_le hP_G₁
  have hP_eq_G₁ : P = G₁ :=
    S.eq_path_of_claim_7_and_8 hconn3 hsimple hP_ends hHG hG₁_eq hPG₁ hab_empty hcatch_H hclaim8
  have hVP_eq : V(P) = V(G₁) := congrArg vertexSet hP_eq_G₁
  have hP_ind : P = S.G.induce V(P) := by
    have hV_diff : V(S.G) \ V(H) = V(P) := by
      rw [hVH, hVP_eq, sdiff_sdiff_right_self,
        inter_eq_right.mpr (hG₁_eq ▸ deleteVertices_le S.G V(H)).vertexSet_mono]
    calc
      P = G₁ := hP_eq_G₁
      _ = S.G.induce (V(S.G) \ V(H)) := hG₁_eq
      _ = S.G.induce V(P) := by rw [hV_diff]
  have hH_eq_delP : deleteVertices S.G V(P) = H := by
    rw [hH_del_G, hVP_eq]
  exact ⟨hab_empty, hP_ind, hH_eq_delP ▸ hcatch_H⟩

/-! ## Statement `S_t` and the inductive proof of (6.1) (page 58) -/

/-- **Graph Minors IX, Section 6, Statement `S_t`** (page 58):
"For an integer $t$ with $0 \le t \le 2$, let $\mathbf{S}_t$ be the following statement.
*Statement* $\mathbf{S}_t$. *The society $(G, \Omega)$ has a transaction $\mathcal{P}_t$
with $|\mathcal{P}_t| \ge 3p + 8 - t(p + 4)$ and with at most $2 - t$ peripheral separating
members. Moreover, every separating member of $\mathcal{P}_t$ is in $\mathcal{P}$, and every
peripheral separating member of $\mathcal{P}_t$ is peripheral in $\mathcal{P}$." -/
def StatementSt (p : ℕ) (P_set : Set (Graph α β)) (t : ℕ) : Prop :=
  ∃ P_set_t : Set (Graph α β),
    S.IsTransaction P_set_t ∧
    3 * p + 8 - t * (p + 4) ≤ P_set_t.ncard ∧
    {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P}.ncard ≤ 2 - t ∧
    (∀ P ∈ P_set_t, S.IsSeparatingOmegaPath P → P ∈ P_set) ∧
    (∀ P ∈ P_set_t, S.IsPeripheralIn P_set_t P → S.IsSeparatingOmegaPath P →
      S.IsPeripheralIn P_set P)

/-- Any transaction `P_set` in `S` has at most 2 peripheral members. -/
theorem ncard_peripheral_le_two {P_set : Set (Graph α β)} (htrans : S.IsTransaction P_set) :
    {P ∈ P_set | S.IsPeripheralIn P_set P}.ncard ≤ 2 := by
  classical
  obtain ⟨A, B, hfence⟩ := htrans
  have hfin : {P ∈ P_set | S.IsPeripheralIn P_set P}.Finite :=
    (hfence.1.finite S).subset fun _ h => h.1
  by_contra hgt
  have hge3 : 3 ≤ {P ∈ P_set | S.IsPeripheralIn P_set P}.ncard := by omega
  obtain ⟨P₁, hP₁⟩ : {P ∈ P_set | S.IsPeripheralIn P_set P}.Nonempty :=
    (ncard_pos hfin).mp (by omega)
  have hfin₁ : ({P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁}).Finite := hfin.sdiff
  have hcard₁ : 2 ≤ ({P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁}).ncard := by
    have := ncard_sdiff_singleton_of_mem hP₁
    omega
  obtain ⟨P₂, hP₂_mem⟩ : ({P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁}).Nonempty :=
    (ncard_pos hfin₁).mp (by omega)
  rcases hP₂_mem with ⟨hP₂, hP₂_ne₁⟩
  have hfin₂ : (({P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁}) \ {P₂}).Finite := hfin₁.sdiff
  have hcard₂ : 1 ≤ (({P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁}) \ {P₂}).ncard := by
    have := ncard_sdiff_singleton_of_mem (s := {P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁})
      ⟨hP₂, hP₂_ne₁⟩
    omega
  obtain ⟨P₃, hP₃_mem⟩ :
      (({P ∈ P_set | S.IsPeripheralIn P_set P} \ {P₁}) \ {P₂}).Nonempty :=
    (ncard_pos hfin₂).mp (by omega)
  rcases hP₃_mem with ⟨⟨hP₃, hP₃_ne₁⟩, hP₃_ne₂⟩
  exact hfence.not_three_peripheral S hP₁.2 hP₂.2 hP₃.2
    (Ne.symm (mem_singleton_iff.not.mp hP₂_ne₁))
    (Ne.symm (mem_singleton_iff.not.mp hP₃_ne₁))
    (Ne.symm (mem_singleton_iff.not.mp hP₃_ne₂))

/-- Base case `t = 0` of Statement `S_t` (Graph Minors IX, Section 6, page 58:
"Now $\mathbf{S}_0$ is true, with $\mathcal{P}_0 = \mathcal{P}$."). -/
theorem statementSt_zero {p : ℕ} {P_set : Set (Graph α β)}
    (htrans : S.IsTransaction P_set)
    (hcard : P_set.ncard = 3 * p + 8) :
    S.StatementSt p P_set 0 := by
  have htrans' : S.IsTransaction P_set := htrans
  obtain ⟨A, B, hfence⟩ := htrans
  have hfin_per : {P ∈ P_set | S.IsPeripheralIn P_set P}.Finite :=
    (hfence.1.finite S).subset fun _ h => h.1
  have hsub_per :
      {P ∈ P_set | S.IsPeripheralIn P_set P ∧ S.IsSeparatingOmegaPath P} ⊆
        {P ∈ P_set | S.IsPeripheralIn P_set P} :=
    fun _ hP => ⟨hP.1, hP.2.1⟩
  have hle2 : {P ∈ P_set | S.IsPeripheralIn P_set P ∧ S.IsSeparatingOmegaPath P}.ncard ≤ 2 :=
    (ncard_le_ncard hsub_per hfin_per).trans (S.ncard_peripheral_le_two htrans')
  refine ⟨P_set, htrans', by omega, hle2, fun _ hP _ => hP, fun _ _ hper _ => hper⟩

/-- Inductive step `S_t → S_{t+1}` for `t < 2` (Graph Minors IX, Section 6, page 58:
"We shall show that for $t = 0$ or $t = 1$, if $\mathbf{S}_t$ is true then $\mathbf{S}_{t+1}$
is true."). -/
theorem statementSt_succ {p t : ℕ} {P_set : Set (Graph α β)}
    (_ht : t < 2)
    (hSt : S.StatementSt p P_set t)
    (hstep_of_peripheral_sep : ∀ P_set_t : Set (Graph α β),
      S.IsTransaction P_set_t →
      3 * p + 8 - t * (p + 4) ≤ P_set_t.ncard →
      {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P}.ncard ≤ 2 - t →
      (∀ P ∈ P_set_t, S.IsSeparatingOmegaPath P → P ∈ P_set) →
      (∀ P ∈ P_set_t, S.IsPeripheralIn P_set_t P → S.IsSeparatingOmegaPath P →
        S.IsPeripheralIn P_set P) →
      (∃ P₁ ∈ P_set_t, S.IsPeripheralIn P_set_t P₁ ∧ S.IsSeparatingOmegaPath P₁) →
      S.StatementSt p P_set (t + 1)) :
    S.StatementSt p P_set (t + 1) := by
  obtain ⟨P_set_t, htrans_t, hcard_t, hper_card_t, hsep_mem_t, hper_sep_t⟩ := hSt
  by_cases hex_per_sep : ∃ P₁ ∈ P_set_t, S.IsPeripheralIn P_set_t P₁ ∧ S.IsSeparatingOmegaPath P₁
  · -- `P_set_t` has a peripheral separating member `P₁`.
    exact hstep_of_peripheral_sep P_set_t htrans_t hcard_t hper_card_t hsep_mem_t hper_sep_t
      hex_per_sep
  · -- `P_set_t` has no peripheral separating members; set `P_set_{t+1} = P_set_t`.
    push Not at hex_per_sep
    have hempty : {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P} = ∅ := by
      ext P
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hP hper => hex_per_sep P hP hper
    have hcard_next : 3 * p + 8 - (t + 1) * (p + 4) ≤ P_set_t.ncard :=
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right (p + 4) (Nat.le_succ t)) (3 * p + 8)).trans hcard_t
    refine ⟨P_set_t, htrans_t, hcard_next, ?_, hsep_mem_t, hper_sep_t⟩
    rw [hempty, ncard_empty]
    omega

/-- In the inductive step `S_t → S_{t+1}`, if `P_set_t = {P₁, …, P_n}` is enumerated in order with
`P₁` peripheral and separating, and some `P_j` (`2 ≤ j ≤ p + 5`) is non-separating, then
`P_set_{t+1} = {P_j, P_{p+6}, …, P_n}` satisfies `S_{t+1}` (Graph Minors IX, Section 6, page 58:
"If one of $P_2, \dots, P_{p+5}$ is non-separating (say $P_j$), then we may set
$\mathcal{P}_{t+1}$ to be $\{P_j, P_{p+6}, P_{p+7}, \dots, P_n\}$."). -/
theorem statementSt_succ_of_nonSeparating_member {p t : ℕ}
    {P_set P_set_t P_set_next : Set (Graph α β)}
    {P₁ P_j : Graph α β}
    (ht : t < 2)
    (htrans_t : S.IsTransaction P_set_t)
    (hP₁_in : P₁ ∈ P_set_t)
    (hP₁_per : S.IsPeripheralIn P_set_t P₁)
    (hP₁_sep : S.IsSeparatingOmegaPath P₁)
    (hper_card_t :
      {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P}.ncard ≤ 2 - t)
    (hsep_mem_t : ∀ P ∈ P_set_t, S.IsSeparatingOmegaPath P → P ∈ P_set)
    (hper_sep_t : ∀ P ∈ P_set_t, S.IsPeripheralIn P_set_t P → S.IsSeparatingOmegaPath P →
      S.IsPeripheralIn P_set P)
    (hsub_next : P_set_next ⊆ P_set_t)
    (hP₁_not_next : P₁ ∉ P_set_next)
    (_hPj_in_next : P_j ∈ P_set_next)
    (hPj_nonsep : S.IsNonSeparatingOmegaPath P_j)
    (htrans_next : S.IsTransaction P_set_next)
    (hcard_next : 3 * p + 8 - (t + 1) * (p + 4) ≤ P_set_next.ncard)
    (hper_next_sub : ∀ R ∈ P_set_next, S.IsPeripheralIn P_set_next R →
      S.IsSeparatingOmegaPath R → R = P_j ∨ S.IsPeripheralIn P_set_t R) :
    S.StatementSt p P_set (t + 1) := by
  have _ := ht
  obtain ⟨_, _, hfence_t⟩ := htrans_t
  have hfin_t : P_set_t.Finite := hfence_t.1.finite S
  have hfin_per_t : {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P}.Finite :=
    hfin_t.subset fun _ h => h.1
  have hsub_per_sep :
      {P ∈ P_set_next | S.IsPeripheralIn P_set_next P ∧ S.IsSeparatingOmegaPath P} ⊆
        {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P} \ {P₁} := by
    rintro R ⟨hR_next, hR_per_next, hR_sep⟩
    refine ⟨⟨hsub_next hR_next, ?_, hR_sep⟩, fun h_eq =>
        hP₁_not_next (mem_singleton_iff.mp h_eq ▸ hR_next)⟩
    rcases hper_next_sub R hR_next hR_per_next hR_sep with rfl | hR_per_t
    · exact (hR_sep.2 hPj_nonsep.2).elim
    · exact hR_per_t
  have hP₁_mem_per_t :
      P₁ ∈ {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P} :=
    ⟨hP₁_in, hP₁_per, hP₁_sep⟩
  have hcard_per_next :
      {P ∈ P_set_next | S.IsPeripheralIn P_set_next P ∧ S.IsSeparatingOmegaPath P}.ncard ≤
        2 - (t + 1) := by
    have hle := ncard_le_ncard hsub_per_sep hfin_per_t.sdiff
    have hdiff := ncard_sdiff_singleton_of_mem hP₁_mem_per_t
    omega
  refine ⟨P_set_next, htrans_next, hcard_next, hcard_per_next,
    fun R hR hsep => hsep_mem_t R (hsub_next hR) hsep,
    fun R hR hperR hsepR => ?_⟩
  rcases hper_next_sub R hR hperR hsepR with rfl | hperR_t
  · exact (hsepR.2 hPj_nonsep.2).elim
  · exact hper_sep_t R (hsub_next hR) hperR_t hsepR

/-- In the inductive step `S_t → S_{t+1}`, when `P₁, …, P_{p+5}` are all separating, applying `(9)`
and `(5.5)` produces a non-separating `Ω`-path `P' ≤ G₁` disjoint from `P_{p+6}, …, P_n` such that
`P_set_{t+1} = {P', P_{p+6}, …, P_n}` satisfies `S_{t+1}` (Graph Minors IX, Section 6, page 58:
"By applying (5.5) to the transaction $\{P_1, \dots, P_{p+5}\}$ in $(G, \Omega)$ (which is
possible by (9)) we deduce that there is a non-separating path $P'$ of $(G, \Omega)$ with
$P' \subseteq G_1$. Thus we may set $\mathcal{P}_{t+1} = \{P', P_{p+6}, \dots, P_n\}$ and
$\mathbf{S}_{t+1}$ is true."). -/
theorem statementSt_succ_of_replacement_nonSeparating {p t : ℕ}
    {P_set P_set_t P_rest : Set (Graph α β)} {P₁ P' : Graph α β}
    (_ht : t < 2)
    (htrans_t : S.IsTransaction P_set_t)
    (hP₁_in : P₁ ∈ P_set_t)
    (hP₁_per : S.IsPeripheralIn P_set_t P₁)
    (hP₁_sep : S.IsSeparatingOmegaPath P₁)
    (hper_card_t :
      {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P}.ncard ≤ 2 - t)
    (hsep_mem_t : ∀ P ∈ P_set_t, S.IsSeparatingOmegaPath P → P ∈ P_set)
    (hper_sep_t : ∀ P ∈ P_set_t, S.IsPeripheralIn P_set_t P → S.IsSeparatingOmegaPath P →
      S.IsPeripheralIn P_set P)
    (hrest_sub : P_rest ⊆ P_set_t \ {P₁})
    (hP'_nonsep : S.IsNonSeparatingOmegaPath P')
    (htrans_next : S.IsTransaction (insert P' P_rest))
    (hcard_next : 3 * p + 8 - (t + 1) * (p + 4) ≤ (insert P' P_rest).ncard)
    (hper_next_sub : ∀ R ∈ insert P' P_rest, S.IsPeripheralIn (insert P' P_rest) R →
      S.IsSeparatingOmegaPath R → R = P' ∨ S.IsPeripheralIn P_set_t R) :
    S.StatementSt p P_set (t + 1) := by
  obtain ⟨_, _, hfence_t⟩ := htrans_t
  have hfin_t : P_set_t.Finite := hfence_t.1.finite S
  have hfin_per_t : {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P}.Finite :=
    hfin_t.subset fun _ h => h.1
  have hsub_per_sep :
      {P ∈ insert P' P_rest | S.IsPeripheralIn (insert P' P_rest) P ∧ S.IsSeparatingOmegaPath P} ⊆
        {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P} \ {P₁} := by
    rintro R ⟨hR_in, hR_per_next, hR_sep⟩
    rcases mem_insert_iff.mp hR_in with rfl | hR_rest
    · exact (hR_sep.2 hP'_nonsep.2).elim
    · have hR_diff := hrest_sub hR_rest
      refine ⟨⟨hR_diff.1, ?_, hR_sep⟩, hR_diff.2⟩
      rcases hper_next_sub R hR_in hR_per_next hR_sep with rfl | hR_per_t
      · exact (hR_sep.2 hP'_nonsep.2).elim
      · exact hR_per_t
  have hP₁_mem_per_t :
      P₁ ∈ {P ∈ P_set_t | S.IsPeripheralIn P_set_t P ∧ S.IsSeparatingOmegaPath P} :=
    ⟨hP₁_in, hP₁_per, hP₁_sep⟩
  have hcard_per_next :
      {P ∈ insert P' P_rest |
        S.IsPeripheralIn (insert P' P_rest) P ∧ S.IsSeparatingOmegaPath P}.ncard ≤
        2 - (t + 1) := by
    have hle := ncard_le_ncard hsub_per_sep hfin_per_t.sdiff
    have hdiff := ncard_sdiff_singleton_of_mem hP₁_mem_per_t
    omega
  refine ⟨insert P' P_rest, htrans_next, hcard_next, hcard_per_next,
    fun R hR hsepR => ?_, fun R hR hperR hsepR => ?_⟩
  · rcases mem_insert_iff.mp hR with rfl | hR_rest
    · exact (hsepR.2 hP'_nonsep.2).elim
    · exact hsep_mem_t R (hrest_sub hR_rest).1 hsepR
  · rcases hper_next_sub R hR hperR hsepR with rfl | hperR_t
    · exact (hsepR.2 hP'_nonsep.2).elim
    · rcases mem_insert_iff.mp hR with rfl | hR_rest
      · exact (hsepR.2 hP'_nonsep.2).elim
      · exact hper_sep_t R (hrest_sub hR_rest).1 hperR_t hsepR

/-- Applying `statementSt_succ` twice from `statementSt_zero` yields `S₂`
(Graph Minors IX, Section 6, page 58: "We deduce that `S₂` is true."). -/
theorem statementSt_two {p : ℕ} {P_set : Set (Graph α β)}
    (htrans : S.IsTransaction P_set)
    (hcard : P_set.ncard = 3 * p + 8)
    (hstep : ∀ t < 2, S.StatementSt p P_set t → S.StatementSt p P_set (t + 1)) :
    S.StatementSt p P_set 2 := by
  have h0 : S.StatementSt p P_set 0 := S.statementSt_zero htrans hcard
  have h1 : S.StatementSt p P_set 1 := hstep 0 (by decide) h0
  exact hstep 1 (by decide) h1

/-- From `S₂`, `(4.1)` (`theorem_4_1_proof`), and `(3.4)` (`theorem_3_4_proof`), `(G, Ω)` has a
crooked
transaction of cardinality `p` (Graph Minors IX, Section 6, page 58:
"We deduce that $\mathbf{S}_2$ is true. But every peripheral member of $\mathcal{P}_2$ is
non-separating and $|\mathcal{P}_2| \ge p$, and so $(G, \Omega)$ has a crooked transaction
with cardinality $p$, by (4.1) and (3.4)."). -/
theorem exists_crooked_of_statementSt_two {p : ℕ} {P_set : Set (Graph α β)}
    (hp2 : 2 ≤ p) (hp3 : p ≠ 3)
    (hS₂ : S.StatementSt p P_set 2) :
    ∃ P_set' : Set (Graph α β), S.IsCrookedTransaction P_set' ∧ P_set'.ncard = p := by
  obtain ⟨P_set₂, htrans₂, hcard₂, hper_card₂, _, _⟩ := hS₂
  have hcard₂_ge_p : p ≤ P_set₂.ncard := by omega
  obtain ⟨A, B, hfence₂⟩ := htrans₂
  have hfin₂ : P_set₂.Finite := hfence₂.1.finite S
  have hfin_per_sep :
      {P ∈ P_set₂ | S.IsPeripheralIn P_set₂ P ∧ S.IsSeparatingOmegaPath P}.Finite :=
    hfin₂.subset fun _ h => h.1
  have hper_nonsep : ∀ P ∈ P_set₂, S.IsPeripheralIn P_set₂ P → S.IsNonSeparatingOmegaPath P := by
    intro P hP_in hperP
    have hP_omega : S.IsOmegaPath P := hfence₂.1.1 P hP_in
    by_cases hcross : ∃ P' : Graph α β, S.OmegaPathsCross P' P
    · exact ⟨hP_omega, hcross⟩
    · exfalso
      have hsepP : S.IsSeparatingOmegaPath P := ⟨hP_omega, hcross⟩
      have hpos : 0 < {Q ∈ P_set₂ | S.IsPeripheralIn P_set₂ Q ∧ S.IsSeparatingOmegaPath Q}.ncard :=
        (ncard_pos hfin_per_sep).mpr ⟨P, hP_in, hperP, hsepP⟩
      omega
  obtain ⟨P_set_cr, hcr, hcard_cr⟩ := S.theorem_4_1_proof ⟨A, B, hfence₂⟩ hper_nonsep
  obtain ⟨P_set', _, hcard', hcr'⟩ := S.theorem_3_4_proof hp2 hp3 hcr (hcard₂_ge_p.trans hcard_cr)
  exact ⟨P_set', hcr', hcard'⟩

end Society

end PaperLib.GraphMinor.GM09
