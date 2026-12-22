/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9Part1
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
Part 2 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S9Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06
universe u v w
variable {α : Type u} {β : Type v}

/-- First part of Claim (4) (page 62): in a minimum-weight Section 9 configuration, each `P ∈ P_set`
has at most one internal vertex in `S_comp.Ω.bar`, and for such a vertex `c`, `P` is an overpass of
`P_set` and both subpaths `Q₁, Q₂` of `P` from `c` to the ends of `P` are non-separating `Ω`-paths
in `S_comp`. -/
theorem lemma_9_1_claim_4_nonSeparating {S : Society α β} {p : ℕ}
    {N : Neighborhood α β} {S_comp : Society α β} {P_set : Set (Graph α β)}
    (hmin : IsMinSection9Config S p N S_comp P_set) {P : Graph α β} (hP_in : P ∈ P_set) :
    (pathInternalVerts S_comp.G P ∩ S_comp.Ω.bar).Subsingleton ∧
      ∀ c ∈ pathInternalVerts S_comp.G P ∩ S_comp.Ω.bar, S_comp.IsOverpass P_set P ∧
        ∀ {a b : α} {Q : Graph α β}, S_comp.IsOmegaPathWithEnds P a b → Q ≤ P →
          (IsGraphPathWithEnds P Q c a ∨ IsGraphPathWithEnds P Q c b) →
          S_comp.IsNonSeparatingOmegaPath Q := by
  rcases hmin with ⟨⟨hcomp, hrural, hcrooked, hcard⟩, hle_weight⟩
  obtain ⟨A, B, hfence⟩ := hcrooked.1
  have hR_le : ∀ R ∈ P_set, R ≤ S_comp.G := fun R hR => by
    obtain ⟨_, _, h⟩ := hfence.1.1 R hR; exact h.1.le
  have hnot_exch : ∀ c ∈ pathInternalVerts S_comp.G P ∩ S_comp.Ω.bar,
      ¬ S_comp.IsExchangeableAttachment P_set (section9SingleVertex S_comp.G c) := by
    intro c ⟨hc_int, hc_bar⟩ hexch
    obtain ⟨P_set', hcr', hcard', hlt_E⟩ :=
      exists_lt_edges_of_isExchangeable_singleVertex S_comp hcrooked hP_in hc_int hc_bar hexch
    have hw_le := hle_weight N S_comp P_set' ⟨hcomp, hrural, hcr', hcard' ▸ hcard⟩
    unfold section9Weight at hw_le; omega
  have hsub : (pathInternalVerts S_comp.G P ∩ S_comp.Ω.bar).Subsingleton := by
    intro c₁ hc₁ c₂ hc₂; by_contra hc12
    let Q₁ := section9SingleVertex S_comp.G c₁
    let Q₂ := section9SingleVertex S_comp.G c₂
    have hatt₁ : S_comp.IsAttachment P_set Q₁ :=
      ⟨c₁, c₁, isAttachmentWithEnds_section9SingleVertex S_comp hfence.1 hP_in hc₁.1 hc₁.2⟩
    have hatt₂ : S_comp.IsAttachment P_set Q₂ :=
      ⟨c₂, c₂, isAttachmentWithEnds_section9SingleVertex S_comp hfence.1 hP_in hc₂.1 hc₂.2⟩
    have hdisj_12 : Disjoint V(Q₁) V(Q₂) := by simp [Q₁, Q₂, hc12]
    obtain ⟨P₁, hP₁_in, _, _, _, b, b', hb_foot, hbP₁, hb'_foot, hb'P₁,
        M, hMP₁, hM_path, P_set', hcr', hcard', hunion_le, hdisj_EM⟩ :=
      S_comp.theorem_3_3_proof hcrooked hatt₁ (hnot_exch c₁ hc₁) hatt₂ (hnot_exch c₂ hc₂) hdisj_12
    have hbc₁ : b = c₁ := by
      rcases hb_foot with ⟨u, hatt_bu⟩; have hbQ₁ : b ∈ V(Q₁) := hatt_bu.1.left_mem
      rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at hbQ₁
    have hb'c₂ : b' = c₂ := by
      rcases hb'_foot with ⟨u', hatt'_b'u'⟩; have hb'Q₂ : b' ∈ V(Q₂) := hatt'_b'u'.1.left_mem
      rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at hb'Q₂
    obtain ⟨e_M, he_M, _⟩ := hM_path.exists_inc_left_of_ne (hbc₁.symm ▸ hb'c₂.symm ▸ hc12)
    have hU_le : S_comp.transactionUnion P_set ≤ S_comp.G := subgraphSUnion_le hR_le
    have hQ₁_le : Q₁ ≤ S_comp.G :=
      section9SingleVertex_le ((hR_le P hP_in).vertexSet_mono hc₁.1.1)
    have hQ₂_le : Q₂ ≤ S_comp.G :=
      section9SingleVertex_le ((hR_le P hP_in).vertexSet_mono hc₂.1.1)
    have hQ12_le : subgraphUnion S_comp.G Q₁ Q₂ ≤ S_comp.G := subgraphUnion_le hQ₁_le hQ₂_le
    have hE_sub : E(S_comp.transactionUnion P_set') ⊆ E(S_comp.transactionUnion P_set) := by
      intro e he; have he' := hunion_le.edgeSet_mono he
      rw [edgeSet_subgraphUnion hU_le hQ12_le, edgeSet_subgraphUnion hQ₁_le hQ₂_le,
        edgeSet_section9SingleVertex, edgeSet_section9SingleVertex, union_self, union_empty] at he'
      exact he'
    have heM_in_U : e_M ∈ E(S_comp.transactionUnion P_set) := by
      rw [Society.transactionUnion, edgeSet_subgraphSUnion hR_le, mem_iUnion₂]
      exact ⟨P₁, hP₁_in, hMP₁.edgeSet_mono he_M⟩
    have heM_not_U' : e_M ∉ E(S_comp.transactionUnion P_set') := disjoint_left.mp hdisj_EM he_M
    have hlt_E : E(S_comp.transactionUnion P_set').ncard <
        E(S_comp.transactionUnion P_set).ncard :=
      ncard_lt_ncard ⟨hE_sub, fun h_all => heM_not_U' (h_all heM_in_U)⟩
        (S_comp.finite_E.subset hU_le.edgeSet_mono)
    have hw_le := hle_weight N S_comp P_set' ⟨hcomp, hrural, hcr', by omega⟩
    unfold section9Weight at hw_le; omega
  refine ⟨hsub, fun c hc => ?_⟩
  let Q_c := section9SingleVertex S_comp.G c
  have hatt_cc : S_comp.IsAttachmentWithEnds P_set Q_c c c :=
    isAttachmentWithEnds_section9SingleVertex S_comp hfence.1 hP_in hc.1 hc.2
  obtain ⟨_, P₁, hleg, hover⟩ :=
    S_comp.theorem_3_2_proof hcrooked ⟨c, c, hatt_cc⟩ (hnot_exch c hc)
  have hP₁_eq : P₁ = P := by
    rcases hleg with ⟨hP₁_in, b, ⟨u, hatt_bu⟩, hbP₁⟩
    have hbc : b = c := by
      have hbQ : b ∈ V(Q_c) := hatt_bu.1.left_mem
      rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at hbQ
    subst hbc; by_contra hne; exact disjoint_left.mp (hfence.1.2 hP₁_in hP_in hne) hbP₁ hc.1.1
  subst hP₁_eq
  refine ⟨hover, fun {a b Q} hP_ends hQP hQ_or => ?_⟩
  obtain ⟨a₁_raw, ha₁_raw, b₁_raw, hb₁_raw, hP_ends_raw⟩ := hfence.2.2 P₁ hP_in
  rcases hover with ⟨_, _, R₁, hR₁_in, R₂, hR₂_in, hR12, hper₁, hper₂⟩
  obtain ⟨x₁, hx₁, y₁, hy₁, hR₁_ends⟩ := hfence.2.2 R₁ hR₁_in.1
  obtain ⟨x₂, hx₂, y₂, hy₂, hR₂_ends⟩ := hfence.2.2 R₂ hR₂_in.1
  let W' := S_comp.transactionEnds (P_set \ {P₁})
  have hW'_bar : W' ⊆ S_comp.Ω.bar := S_comp.transactionEnds_subset_bar (P_set \ {P₁})
  have hx₁W' : x₁ ∈ A ∩ W' := ⟨hx₁, hR₁_ends.mem_transactionEnds_left S_comp hR₁_in⟩
  have hy₁W' : y₁ ∈ B ∩ W' := ⟨hy₁, hR₁_ends.mem_transactionEnds_right S_comp hR₁_in⟩
  have hx₂W' : x₂ ∈ A ∩ W' := ⟨hx₂, hR₂_ends.mem_transactionEnds_left S_comp hR₂_in⟩
  have hy₂W' : y₂ ∈ B ∩ W' := ⟨hy₂, hR₂_ends.mem_transactionEnds_right S_comp hR₂_in⟩
  have hper₁' := (hR₁_ends.isPeripheralIn_iff S_comp hR₁_in).mp hper₁
  have hper₂' := (hR₂_ends.isPeripheralIn_iff S_comp hR₂_in).mp hper₂
  have hdisj_R12 : Disjoint V(R₁) V(R₂) := hfence.1.2 hR₁_in.1 hR₂_in.1 hR12
  have hx12 : x₁ ≠ x₂ :=
    fun h => disjoint_left.mp hdisj_R12 hR₁_ends.1.left_mem (h ▸ hR₂_ends.1.left_mem)
  have hy12 : y₁ ≠ y₂ :=
    fun h => disjoint_left.mp hdisj_R12 hR₁_ends.1.right_mem (h ▸ hR₂_ends.1.right_mem)
  have hex_boundary :
      ∃ a_0 ∈ A ∩ W', ∃ a'_0 ∈ A ∩ W', ∃ b_0 ∈ B ∩ W', ∃ b'_0 ∈ B ∩ W',
        Disjoint (S_comp.Ω.interval a'_0 b_0) W' ∧
        Disjoint (S_comp.Ω.interval b'_0 a_0) W' ∧
        (∃ R_ab ∈ P_set \ {P₁}, S_comp.IsOmegaPathWithEnds R_ab a'_0 b_0) ∧
        (∃ R_ba ∈ P_set \ {P₁}, S_comp.IsOmegaPathWithEnds R_ba a_0 b'_0) := by
    rcases hper₁' with hd₁ | hd₁ <;> rcases hper₂' with hd₂ | hd₂
    · exact (hx12 (S_comp.Ω.unique_empty_interval_AB_of_isFence hfence.2.1 hW'_bar
        hx₁W' hy₁W' hx₂W' hy₂W' hd₁ hd₂).1).elim
    · exact ⟨x₂, hx₂W', x₁, hx₁W', y₁, hy₁W', y₂, hy₂W', hd₁, hd₂,
        ⟨R₁, hR₁_in, hR₁_ends⟩, ⟨R₂, hR₂_in, hR₂_ends⟩⟩
    · exact ⟨x₁, hx₁W', x₂, hx₂W', y₂, hy₂W', y₁, hy₁W', hd₂, hd₁,
        ⟨R₂, hR₂_in, hR₂_ends⟩, ⟨R₁, hR₁_in, hR₁_ends⟩⟩
    · exact (hy12 (S_comp.Ω.unique_empty_interval_AB_of_isFence hfence.2.1.symm hW'_bar
        hy₁W' hx₁W' hy₂W' hx₂W' hd₁ hd₂).1).elim
  obtain ⟨a_0, ha_0, a'_0, ha'_0, b_0, hb_0, b'_0, hb'_0, hd_ab, hd_ba,
    ⟨R_ab, hR_ab_in, hR_ab_ends⟩, ⟨R_ba, hR_ba_in, hR_ba_ends⟩⟩ := hex_boundary
  have h_e_G₁ := S_comp.mem_interval_of_peripheral_diff_singleton hfence hcrooked hP_in hR_ab_in
    ha₁_raw hb₁_raw hP_ends_raw ha'_0.1 hb_0.1 hR_ab_ends hd_ab
  have hfence_BA : S_comp.IsFenceFor P_set B A :=
    ⟨hfence.1, hfence.2.1.symm, fun R hR => by
      obtain ⟨a_e, ha_e, b_e, hb_e, hR_e⟩ := hfence.2.2 R hR
      exact ⟨b_e, hb_e, a_e, ha_e, hR_e.symm S_comp⟩⟩
  have h_e_G₂ := S_comp.mem_interval_of_peripheral_diff_singleton hfence_BA hcrooked hP_in hR_ba_in
    hb₁_raw ha₁_raw (hP_ends_raw.symm S_comp) hb'_0.1 ha_0.1 (hR_ba_ends.symm S_comp) hd_ba
  obtain ⟨_, _, hG₂_sub, hG₁_sub, hdisj_P, _⟩ :=
    Society.four_arc_partition hfence.2.1 hW'_bar ha_0 ha'_0 hb_0 hb'_0 hd_ab hd_ba
  have hdisj_G₁G₂ : Disjoint (S_comp.Ω.interval a'_0 b_0) (S_comp.Ω.interval b'_0 a_0) :=
    hdisj_P.symm.mono (hG₁_sub.trans subset_union_right) (hG₂_sub.trans subset_union_right)
  have hex_ends : ∃ e₁ e₂ : α, S_comp.IsOmegaPathWithEnds P₁ e₁ e₂ ∧
      e₁ ∈ S_comp.Ω.interval a'_0 b_0 ∧ e₂ ∈ S_comp.Ω.interval b'_0 a_0 := by
    rcases h_e_G₁ with ⟨ha₁_G₁, _⟩ | ⟨hb₁_G₁, _⟩ <;>
    rcases h_e_G₂ with ⟨hb₁_G₂, _⟩ | ⟨ha₁_G₂, _⟩
    · exact ⟨a₁_raw, b₁_raw, hP_ends_raw, ha₁_G₁, hb₁_G₂⟩
    · exact (disjoint_left.mp hdisj_G₁G₂ ha₁_G₁ ha₁_G₂).elim
    · exact (disjoint_left.mp hdisj_G₁G₂ hb₁_G₁ hb₁_G₂).elim
    · exact ⟨b₁_raw, a₁_raw, hP_ends_raw.symm S_comp, hb₁_G₁, ha₁_G₂⟩
  obtain ⟨e₁, e₂, hP_e12, he₁_G₁, he₂_G₂⟩ := hex_ends
  have hc_gaps := S_comp.end_not_mem_gaps_of_not_exchangeable hcrooked hfence hatt_cc
    (hnot_exch c hc) hP_in hc.1.1 hP_e12 W' rfl ha_0 ha'_0 hb_0 hb'_0 hd_ab hd_ba he₁_G₁ he₂_G₂
  have hc_not_W' : c ∉ W' := fun hcW' =>
    hatt_cc.end_not_mem_transactionEnds S_comp
      (by rcases hcW' with ⟨R, hR, d, hR_e⟩; exact ⟨R, hR.1, d, hR_e⟩)
  have hc_b0a'0 : c ∈ S_comp.Ω.interval b_0 a'_0 := by
    have ha'_ne_b0 : a'_0 ≠ b_0 := fun h => disjoint_left.mp hfence.2.1.2.2.1 ha'_0.1 (h ▸ hb_0.1)
    exact (S_comp.Ω.mem_interval_or_interval_swap (hW'_bar ha'_0.2) (hW'_bar hb_0.2) hc.2
      ha'_ne_b0 (fun h => hc_not_W' (h ▸ ha'_0.2)) (fun h => hc_not_W' (h ▸ hb_0.2))).resolve_left
          hc_gaps.1
  have hc_a0b'0 : c ∈ S_comp.Ω.interval a_0 b'_0 := by
    have hb'_ne_a0 : b'_0 ≠ a_0 := fun h => disjoint_left.mp hfence.2.1.2.2.1 ha_0.1 (h ▸ hb'_0.1)
    exact (S_comp.Ω.mem_interval_or_interval_swap (hW'_bar hb'_0.2) (hW'_bar ha_0.2) hc.2
      hb'_ne_a0 (fun h => hc_not_W' (h ▸ hb'_0.2)) (fun h => hc_not_W' (h ▸ ha_0.2))).resolve_left
          hc_gaps.2
  have hce₁ : c ≠ e₁ := fun h => hc.1.2 (h ▸ ⟨e₂, hP_e12.1⟩)
  have hce₂ : c ≠ e₂ := fun h => hc.1.2 (h ▸ ⟨e₁, hP_e12.1.symm⟩)
  have hQ_ends_e : IsGraphPathWithEnds P₁ Q c e₁ ∨ IsGraphPathWithEnds P₁ Q c e₂ := by
    rcases hP_ends.ends_eq S_comp hP_e12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hQ_or, hQ_or.symm]
  rcases hQ_ends_e with hQ_ce₁ | hQ_ce₂
  · have hQ_omega : S_comp.IsOmegaPathWithEnds Q c e₁ :=
      ⟨hQ_ce₁.mono hP_e12.1.le, hce₁, hc.2, hP_e12.2.2.1⟩
    exact ⟨⟨c, e₁, hQ_omega⟩, R_ab,
      (hfence.1.2 hR_ab_in.1 hP_in hR_ab_in.2).mono_right hQP.vertexSet_mono,
      a'_0, b_0, c, e₁, hR_ab_ends, hQ_omega,
      S_comp.Ω.crosses_iff_interval.mpr (Or.inr ⟨he₁_G₁, hc_b0a'0⟩)⟩
  · have hQ_omega : S_comp.IsOmegaPathWithEnds Q c e₂ :=
      ⟨hQ_ce₂.mono hP_e12.1.le, hce₂, hc.2, hP_e12.2.2.2⟩
    exact ⟨⟨c, e₂, hQ_omega⟩, R_ba,
      (hfence.1.2 hR_ba_in.1 hP_in hR_ba_in.2).mono_right hQP.vertexSet_mono,
      a_0, b'_0, c, e₂, hR_ba_ends, hQ_omega,
      S_comp.Ω.crosses_iff_interval.mpr (Or.inl ⟨hc_a0b'0, he₂_G₂⟩)⟩

/-- If `Q ≤ S_comp.G` is a path of positive length (has ends `x ≠ y`) in a composition
`S_comp.IsComposition S N` and `¬ Q ≤ N.G`, then `Q` has an edge in `E(S.G)`. -/
theorem nonempty_edgeSet_inter_of_not_le_right {S S_comp : Society α β} {N : Neighborhood α β}
    {Q : Graph α β} {x y : α} (hcomp : S_comp.IsComposition S N)
    (hQ : IsGraphPathWithEnds S_comp.G Q x y) (hxy : x ≠ y) (hnot_le : ¬ Q ≤ N.G) :
    (E(Q) ∩ E(S.G)).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_empty
  apply hnot_le; rw [(Compatible.of_le_le hQ.le hcomp.1.1.2.1).le_iff]
  have hEQ : E(Q) ⊆ E(N.G) := fun e heQ => by
    have he_comp : e ∈ E(S_comp.G) := hQ.le.edgeSet_mono heQ
    rw [← hcomp.1.1.2.2.2.1] at he_comp
    exact he_comp.resolve_left (fun heS => disjoint_left.mp h_empty heQ heS)
  refine ⟨fun v hvQ => ?_, hEQ⟩
  obtain ⟨e, heQ, z, hvzQ⟩ := hQ.exists_inc_of_mem_of_ne hxy hvQ
  obtain ⟨u, w, huwN⟩ := N.G.exists_isLink_of_mem_edgeSet (hEQ heQ)
  rcases (hvzQ.mono hQ.le).left_eq_or_eq (huwN.mono hcomp.1.1.2.1) with rfl | rfl
  · exact huwN.left_mem
  · exact huwN.right_mem

/-- Any two points `p₁, p₂` in a closed disc `Δ₀ ⊆ EuclideanPlane` are joined by a compact
connected subset `K₀ ⊆ Δ₀` that meets `subBd Δ₀` only in `{p₁, p₂}`. -/
theorem exists_compact_connected_in_disc_avoiding_bd {Δ₀ : Set EuclideanPlane}
    (hΔ₀ : IsClosedDisc Δ₀) {p₁ p₂ : EuclideanPlane} (hp₁ : p₁ ∈ Δ₀) (hp₂ : p₂ ∈ Δ₀) :
    ∃ K₀ : Set EuclideanPlane, IsCompact K₀ ∧ IsConnected K₀ ∧
      p₁ ∈ K₀ ∧ p₂ ∈ K₀ ∧ K₀ ⊆ Δ₀ ∧ K₀ ⊆ {p₁, p₂} ∪ interior Δ₀ := by
  obtain ⟨ψ₀⟩ := hΔ₀
  let z₁ : ClosedUnitDisc := ψ₀.symm ⟨p₁, hp₁⟩
  let z₂ : ClosedUnitDisc := ψ₀.symm ⟨p₂, hp₂⟩
  let clamp (t : ℝ) : ℝ := max 0 (min 1 t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ (z : ClosedUnitDisc) (t : ℝ),
      clamp t • z.val ∈ ClosedUnitDisc := by
    intro z t
    change clamp t • z.val ∈ Metric.closedBall (0 : EuclideanPlane) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h0 : 0 ≤ clamp t := le_max_left 0 _
    have h1 : clamp t ≤ 1 := max_le (by norm_num) (min_le_left 1 t)
    have hz1 : ‖z.val‖ ≤ 1 := by
      have hz : z.val ∈ Metric.closedBall (0 : EuclideanPlane) 1 := z.property
      rwa [Metric.mem_closedBall, dist_zero_right] at hz
    rw [abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz1
  let seg (z : ClosedUnitDisc) (t : ℝ) : ClosedUnitDisc := ⟨clamp t • z.val, hclamp_mem z t⟩
  have hseg_cont : ∀ z : ClosedUnitDisc, Continuous (seg z) := fun z =>
    Continuous.subtype_mk (hclamp_cont.smul continuous_const) _
  have hclamp_Icc : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → clamp t = t := by
    intro t ht
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let R : Set ClosedUnitDisc := seg z₁ '' Icc 0 1 ∪ seg z₂ '' Icc 0 1
  have hR_comp : IsCompact R :=
    (isCompact_Icc.image (hseg_cont z₁)).union (isCompact_Icc.image (hseg_cont z₂))
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h0_mem : (0 : EuclideanPlane) ∈ ClosedUnitDisc := by
    rw [ClosedUnitDisc, Metric.mem_closedBall, dist_self]
    norm_num
  have hseg0 : ∀ z : ClosedUnitDisc, seg z 0 = ⟨0, h0_mem⟩ := by
    intro z; ext; simp [seg, clamp]
  have hseg1 : ∀ z : ClosedUnitDisc, seg z 1 = z := by
    intro z; ext; simp [seg, clamp]
  have hR_conn : IsConnected R := by
    refine IsConnected.union ?_
      ((isConnected_Icc (by norm_num)).image (seg z₁) (hseg_cont z₁).continuousOn)
      ((isConnected_Icc (by norm_num)).image (seg z₂) (hseg_cont z₂).continuousOn)
    refine ⟨seg z₁ 0, mem_image_of_mem (seg z₁) h0_Icc, ?_⟩
    rw [hseg0 z₁, ← hseg0 z₂]
    exact mem_image_of_mem (seg z₂) h0_Icc
  let ι : ClosedUnitDisc → EuclideanPlane := fun w => (ψ₀ w).val
  have hι_cont : Continuous ι := continuous_subtypeVal.comp ψ₀.continuous
  refine ⟨ι '' R, hR_comp.image hι_cont, hR_conn.image ι hι_cont.continuousOn, ?_, ?_, ?_, ?_⟩
  · refine ⟨z₁, Or.inl ⟨1, h1_Icc, hseg1 z₁⟩, ?_⟩
    simp [ι, z₁]
  · refine ⟨z₂, Or.inr ⟨1, h1_Icc, hseg1 z₂⟩, ?_⟩
    simp [ι, z₂]
  · rintro _ ⟨w, _, rfl⟩; exact (ψ₀ w).property
  · have hbd_eq : subBd Δ₀ = discBd Δ₀ := subBd_eq_discBd_plane ⟨ψ₀⟩
    have hΔ₀_closed : IsClosed Δ₀ := (isCompact_of_isClosedDisc ⟨ψ₀⟩).isClosed
    have hint_eq : interior Δ₀ = Δ₀ \ subBd Δ₀ := by
      rw [subBd_eq_diff_interior_of_isClosed hΔ₀_closed]
      exact (sdiff_sdiff_right_self.trans (inf_eq_right.mpr interior_subset)).symm
    have hseg_int : ∀ (z : ClosedUnitDisc) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        ι (seg z t) = ι z ∨ ι (seg z t) ∈ interior Δ₀ := by
      intro z t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · left; rw [hseg1 z]
      · right
        rw [hint_eq, hbd_eq]
        refine ⟨(ψ₀ (seg z t)).property, ?_⟩
        intro hbd
        rw [disc_boundary Δ₀ ψ₀] at hbd
        obtain ⟨u, hu_bd, hu_eq⟩ := hbd
        have h_eq : seg z t = u := ψ₀.injective (Subtype.ext hu_eq.symm)
        have hu_norm : ‖u.val‖ = 1 := by
          change u.val ∈ UnitCircle at hu_bd
          rwa [UnitCircle, Metric.mem_sphere, dist_zero_right] at hu_bd
        have hnorm1 : ‖(seg z t).val‖ = 1 := h_eq ▸ hu_norm
        change ‖clamp t • z.val‖ = 1 at hnorm1
        rw [hclamp_Icc ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hnorm1
        have hz_le : ‖z.val‖ ≤ 1 := by
          have hz : z.val ∈ Metric.closedBall (0 : EuclideanPlane) 1 := z.property
          rwa [Metric.mem_closedBall, dist_zero_right] at hz
        have h_lt1 : t * ‖z.val‖ < 1 := by
          rcases eq_or_lt_of_le ht.1 with rfl | hpos
          · norm_num
          · exact lt_of_le_of_lt (mul_le_of_le_one_right hpos.le hz_le) hlt
        linarith
    rintro _ ⟨w, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
    · rcases hseg_int z₁ ht with h_eq | h_int
      · left; left; exact h_eq.trans (by simp [ι, z₁])
      · right; exact h_int
    · rcases hseg_int z₂ ht with h_eq | h_int
      · left; right; exact h_eq.trans (by simp [ι, z₂])
      · right; exact h_int

/-- If `R` is a path in `S_comp.G` with distinct ends `v₂ ≠ v₄` and `¬ R ≤ N.G`, then if
`v₂ ∈ N.Ω.bar` there is a subpath `R₁ ≤ R` with `R₁ ≤ N.G` from `v₂` to some `w₁ ∈ N.Ω₀.bar`. -/
theorem exists_subpath_to_left_of_not_le_right {S S_comp : Society α β} {N : Neighborhood α β}
    {R : Graph α β} {v₂ v₄ : α} (hcomp : S_comp.IsComposition S N)
    (hR : IsGraphPathWithEnds S_comp.G R v₂ v₄) (hv24 : v₂ ≠ v₄) (hnot_le : ¬ R ≤ N.G)
    (hv_bar : v₂ ∈ N.Ω.bar) :
    ∃ R₁ : Graph α β, ∃ w₁ ∈ N.Ω₀.bar,
      R₁ ≤ R ∧ R₁ ≤ N.G ∧ IsGraphPathWithEnds N.G R₁ v₂ w₁ := by
  obtain ⟨e₀, he₀R, he₀S⟩ := nonempty_edgeSet_inter_of_not_le_right hcomp hR hv24 hnot_le
  obtain ⟨x₀, y₀, hxy₀S⟩ := S.G.exists_isLink_of_mem_edgeSet he₀S
  obtain ⟨a₀, b₀, hab₀R⟩ := R.exists_isLink_of_mem_edgeSet he₀R
  have ha₀S : a₀ ∈ V(S.G) := by
    rcases (hab₀R.mono hR.le).left_eq_or_eq (hxy₀S.mono hcomp.1.1.1) with rfl | rfl
    · exact hxy₀S.left_mem
    · exact hxy₀S.right_mem
  obtain ⟨Q_va, _, hRa₀_le, _, hQ_va_comp, _, _, _, _⟩ := hR.exists_split_at hab₀R.left_mem
  obtain ⟨u₁, hu₁, w₁, hw₁S, R₁, hR₁_Qva, hft⟩ :=
    hQ_va_comp.exists_isFromToPathWithEnds (X := {v₂}) (Y := V(S.G))
      (mem_singleton v₂) ha₀S
  rw [mem_singleton_iff] at hu₁
  subst u₁
  have hR₁_R : R₁ ≤ R := hR₁_Qva.trans hRa₀_le
  have hR₁_comp : IsGraphPathWithEnds S_comp.G R₁ v₂ w₁ := hft.1.mono hR.le
  have hER₁_N : E(R₁) ⊆ E(N.G) := by
    intro f hf
    have hf_comp : f ∈ E(S_comp.G) := hR₁_comp.le.edgeSet_mono hf
    rw [← hcomp.1.1.2.2.2.1] at hf_comp
    rcases hf_comp with hfS | hfN
    · exfalso
      obtain ⟨x, y, hxyS⟩ := S.G.exists_isLink_of_mem_edgeSet hfS
      obtain ⟨x', y', hxyR₁⟩ := R₁.exists_isLink_of_mem_edgeSet hf
      have hx'S : x' ∈ V(S.G) := by
        rcases (hxyR₁.mono hR₁_comp.le).left_eq_or_eq (hxyS.mono hcomp.1.1.1) with rfl | rfl
        · exact hxyS.left_mem
        · exact hxyS.right_mem
      have hy'S : y' ∈ V(S.G) := by
        rcases (hxyR₁.symm.mono hR₁_comp.le).left_eq_or_eq (hxyS.mono hcomp.1.1.1) with rfl | rfl
        · exact hxyS.left_mem
        · exact hxyS.right_mem
      have hx'w₁ : x' = w₁ := by
        have hx'_in : x' ∈ V(R₁) ∩ V(S.G) := ⟨hxyR₁.left_mem, hx'S⟩
        rwa [hft.2.2, mem_singleton_iff] at hx'_in
      have hy'w₁ : y' = w₁ := by
        have hy'_in : y' ∈ V(R₁) ∩ V(S.G) := ⟨hxyR₁.right_mem, hy'S⟩
        rwa [hft.2.2, mem_singleton_iff] at hy'_in
      subst x'; subst y'
      exact hR₁_comp.not_isLoopAt hf w₁ (hxyR₁.mono hR₁_comp.le)
    · exact hfN
  have hVR₁_N : V(R₁) ⊆ V(N.G) := by
    intro z hz
    by_cases hzv : z = v₂
    · exact hzv ▸ N.bar_subset hv_bar
    · obtain ⟨Q₁, _, hQ₁, _, hp₁, _, _, _, _⟩ := hR₁_comp.exists_split_at hz
      obtain ⟨f, hf, w, hinc⟩ := hp₁.symm.exists_inc_left_of_ne hzv
      have hfN : f ∈ E(N.G) := hER₁_N (hQ₁.edgeSet_mono hf)
      obtain ⟨x, y, hxyN⟩ := N.G.exists_isLink_of_mem_edgeSet hfN
      rcases (hinc.mono (hQ₁.trans hR₁_comp.le)).left_eq_or_eq (hxyN.mono hcomp.1.1.2.1)
        with rfl | rfl
      · exact hxyN.left_mem
      · exact hxyN.right_mem
  have hR₁_N : R₁ ≤ N.G :=
    (Compatible.of_le_le hR₁_comp.le hcomp.1.1.2.1).le_iff.mpr ⟨hVR₁_N, hER₁_N⟩
  have hw₁_Ω₀ : w₁ ∈ N.Ω₀.bar := by
    rw [hcomp.2.2.1, hcomp.2.2.2]
    exact ⟨hw₁S, hVR₁_N hR₁_comp.right_mem⟩
  exact ⟨R₁, w₁, hw₁_Ω₀, hR₁_R, hR₁_N, hR₁_comp.of_le hR₁_N⟩

/-- Given a closed disc `Δ₀ ⊆ EuclideanPlane` and a boundary homeomorphism `φ₀ : Circle ≃ₜ subBd
Δ₀`,
the complement of `interior Δ₀` in the one-point compactification `OnePoint EuclideanPlane` is
contained in a closed disc `D_ext` with `discBd D_ext = OnePoint.some '' subBd Δ₀`. -/
theorem exists_exterior_disc_in_onePoint {Δ₀ : Set EuclideanPlane}
    (hΔ₀ : IsClosedDisc Δ₀) (φ₀ : Circle ≃ₜ subBd Δ₀) :
    ∃ D_ext : Set (OnePoint EuclideanPlane),
      IsClosedDisc D_ext ∧
      discBd D_ext = OnePoint.some '' subBd Δ₀ ∧
      ∀ x : EuclideanPlane, x ∉ interior Δ₀ → (x : OnePoint EuclideanPlane) ∈ D_ext := by
  let ι : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
  have hι_emb : Topology.IsOpenEmbedding ι := OnePoint.isOpenEmbedding_coe
  have hι_cont : Continuous ι := OnePoint.continuous_coe
  have hι_inj : Function.Injective ι := OnePoint.coe_injective
  let F : Set (OnePoint EuclideanPlane) := ι '' subBd Δ₀
  let eF : subBd Δ₀ ≃ₜ F := hι_emb.isEmbedding.homeomorphImage (subBd Δ₀)
  have hF_oArc : IsOArc F := ⟨φ₀.trans eF⟩
  obtain ⟨Δ₁, Δ₂, _, hΔ₁, hΔ₂, hbd₁, hbd₂, huniv, hinter, _, huniq⟩ :=
    sphere_disc (OnePoint EuclideanPlane) ⟨Homeomorph.refl _⟩ F hF_oArc
  let D₀ : Set (OnePoint EuclideanPlane) := ι '' Δ₀
  have hΔ₀_comp : IsCompact Δ₀ := isCompact_of_isClosedDisc hΔ₀
  obtain ⟨ι', hι'_cont, hι'_left⟩ :=
    exists_inv_of_compactOn hΔ₀_comp hι_cont.continuousOn hι_inj.injOn
  obtain ⟨hD₀_disc, hD₀_bd⟩ := hΔ₀.image hι_cont.continuousOn hι'_cont hι'_left
  rw [← subBd_eq_discBd_plane hΔ₀] at hD₀_bd
  have hsub_compl : ∀ (D_ext : Set (OnePoint EuclideanPlane)),
      D₀ ∪ D_ext = univ → F ⊆ D_ext →
      ∀ x : EuclideanPlane, x ∉ interior Δ₀ → ι x ∈ D_ext := by
    intro D_ext huniv' hF_sub x hx_not_int
    have hmem : ι x ∈ D₀ ∪ D_ext := huniv' ▸ mem_univ (ι x)
    rcases hmem with ⟨y, hyΔ₀, hyx⟩ | hx_ext
    · have hxy : y = x := hι_inj hyx
      subst hxy
      have hx_bd : y ∈ subBd Δ₀ := by
        rw [subBd_eq_diff_interior_of_isClosed (isClosed_of_isClosedDisc hΔ₀)]
        exact ⟨hyΔ₀, hx_not_int⟩
      exact hF_sub (mem_image_of_mem ι hx_bd)
    · exact hx_ext
  rcases huniq D₀ hD₀_disc hD₀_bd with hD₀_eq | hD₀_eq
  · refine ⟨Δ₂, hΔ₂, hbd₂, hsub_compl Δ₂ (hD₀_eq.symm ▸ huniv) ?_⟩
    rw [← hinter]; exact inter_subset_right
  · refine ⟨Δ₁, hΔ₁, hbd₁, hsub_compl Δ₁ (hD₀_eq.symm ▸ union_comm Δ₁ Δ₂ ▸ huniv) ?_⟩
    rw [← hinter]; exact inter_subset_left

/-- Two compact connected subsets `V₁, V₂ ⊆ (interior Δ₀)ᶜ` whose endpoints on `subBd Δ₀` cross
with respect to `Ω₀` must intersect. -/
theorem nonempty_inter_of_crosses_on_inner_bd {G : Graph α β}
    {Γ : GraphDrawing G EuclideanPlane} {Ω₀ : CyclicPerm α} {Δ₀ : Set EuclideanPlane}
    (hΔ₀ : IsClosedDisc Δ₀) {φ₀ : Circle ≃ₜ subBd Δ₀}
    (hagrees₀ : DrawingAgreesWithOArcHomeo Γ Ω₀ (subBd Δ₀) φ₀)
    {v₁ v₃ v₂ v₄ : α} (hcr : Ω₀.Crosses v₁ v₃ v₂ v₄)
    {p₁ p₃ p₂ p₄ : EuclideanPlane}
    (hp₁ : p₁ ∈ graphDrawingVertexSet Γ v₁)
    (hp₃ : p₃ ∈ graphDrawingVertexSet Γ v₃)
    (hp₂ : p₂ ∈ graphDrawingVertexSet Γ v₂)
    (hp₄ : p₄ ∈ graphDrawingVertexSet Γ v₄)
    {V₁ V₂ : Set EuclideanPlane}
    (hV₁_comp : IsCompact V₁) (hV₂_comp : IsCompact V₂)
    (hV₁_conn : IsConnected V₁) (hV₂_conn : IsConnected V₂)
    (hV₁_sub : V₁ ⊆ (interior Δ₀)ᶜ) (hV₂_sub : V₂ ⊆ (interior Δ₀)ᶜ)
    (hp₁_V₁ : p₁ ∈ V₁) (hp₃_V₁ : p₃ ∈ V₁) (hp₂_V₂ : p₂ ∈ V₂) (hp₄_V₂ : p₄ ∈ V₂) :
    (V₁ ∩ V₂).Nonempty := by
  obtain ⟨D_ext, hD_ext, hbd_ext, hsub_ext⟩ := exists_exterior_disc_in_onePoint hΔ₀ φ₀
  let ι : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
  have hι_cont : Continuous ι := OnePoint.continuous_coe
  have hι_inj : Function.Injective ι := OnePoint.coe_injective
  let eF : subBd Δ₀ ≃ₜ ι '' subBd Δ₀ :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (subBd Δ₀)
  let φ₀' : Circle ≃ₜ discBd D_ext := (φ₀.trans eF).trans (Homeomorph.setCongr hbd_ext.symm)
  have hcr_bd₀ : PairsCrossOn (subBd Δ₀) p₁ p₃ p₂ p₄ :=
    pairsCrossOn_of_crosses hagrees₀ hcr hp₁ hp₃ hp₂ hp₄
  have hp₁_bd : p₁ ∈ subBd Δ₀ := hcr_bd₀.1
  have hp₂_bd : p₂ ∈ subBd Δ₀ := hcr_bd₀.2.1
  have hp₃_bd : p₃ ∈ subBd Δ₀ := hcr_bd₀.2.2.1
  have hp₄_bd : p₄ ∈ subBd Δ₀ := hcr_bd₀.2.2.2.1
  let z₁ : Circle := φ₀.symm ⟨p₁, hp₁_bd⟩
  let z₃ : Circle := φ₀.symm ⟨p₃, hp₃_bd⟩
  let z₂ : Circle := φ₀.symm ⟨p₂, hp₂_bd⟩
  let z₄ : Circle := φ₀.symm ⟨p₄, hp₄_bd⟩
  have ho_eq : ∀ (p : EuclideanPlane) (hp : p ∈ subBd Δ₀),
      oArcMap φ₀ (φ₀.symm ⟨p, hp⟩) = p := fun p hp => by simp [oArcMap]
  have ho'_eq : ∀ (p : EuclideanPlane) (hp : p ∈ subBd Δ₀),
      oArcMap φ₀' (φ₀.symm ⟨p, hp⟩) = ι p := fun p hp => by
    change ((Homeomorph.setCongr hbd_ext.symm) (eF (φ₀ (φ₀.symm ⟨p, hp⟩)))).val = ι p
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hcr_circle : CrossesOn (Set.univ : Set Circle) z₁ z₃ z₂ z₄ := by
    apply (crossesOn_oArcMap_iff φ₀).mp
    change PairsCrossOn (subBd Δ₀) (oArcMap φ₀ z₁) (oArcMap φ₀ z₃) (oArcMap φ₀ z₂) (oArcMap φ₀ z₄)
    rwa [ho_eq p₁ hp₁_bd, ho_eq p₃ hp₃_bd, ho_eq p₂ hp₂_bd, ho_eq p₄ hp₄_bd]
  have hcr_ext : PairsCrossOn (discBd D_ext) (ι p₁) (ι p₃) (ι p₂) (ι p₄) := by
    rw [← ho'_eq p₁ hp₁_bd, ← ho'_eq p₃ hp₃_bd, ← ho'_eq p₂ hp₂_bd, ← ho'_eq p₄ hp₄_bd]
    exact (crossesOn_oArcMap_iff φ₀').mpr hcr_circle
  have hV₁_ext : ι '' V₁ ⊆ D_ext := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub_ext x (hV₁_sub hx)
  have hV₂_ext : ι '' V₂ ⊆ D_ext := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub_ext x (hV₂_sub hx)
  obtain ⟨y, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx12⟩⟩ :=
    disc_crossing D_ext (ι '' V₁) (ι '' V₂) (ι p₁) (ι p₃) (ι p₂) (ι p₄) hD_ext
      hV₁_ext hV₂_ext (hV₁_comp.image hι_cont) (hV₂_comp.image hι_cont)
      (hV₁_conn.image ι hι_cont.continuousOn) (hV₂_conn.image ι hι_cont.continuousOn)
      (mem_image_of_mem ι hp₁_V₁) (mem_image_of_mem ι hp₃_V₁)
      (mem_image_of_mem ι hp₂_V₂) (mem_image_of_mem ι hp₄_V₂) hcr_ext
  exact ⟨x₁, hx₁, hι_inj hx12.symm ▸ hx₂⟩

/-- Transferring a crooked transaction `P_set₀` in `S₀` to `f_P '' P_set₀` in `S₁` along an end map
`f_v` that is injective on `S₀.transactionEnds P_set₀` and preserves `Crosses`. -/
theorem isCrookedTransaction_of_end_map {S₀ S₁ : Society α β}
    {P_set₀ : Set (Graph α β)} (hcrooked₀ : S₀.IsCrookedTransaction P_set₀)
    {f_P : Graph α β → Graph α β} {f_v : α → α}
    (hf_ends : ∀ P ∈ P_set₀, ∀ a b : α,
      S₀.IsOmegaPathWithEnds P a b → S₁.IsOmegaPathWithEnds (f_P P) (f_v a) (f_v b))
    (hf_disj : ∀ P ∈ P_set₀, ∀ Q ∈ P_set₀, P ≠ Q → Disjoint V(f_P P) V(f_P Q))
    (hf_inj : InjOn f_v (S₀.transactionEnds P_set₀))
    (hf_cross : ∀ v₁ ∈ S₀.transactionEnds P_set₀, ∀ v₃ ∈ S₀.transactionEnds P_set₀,
      ∀ v₂ ∈ S₀.transactionEnds P_set₀, ∀ v₄ ∈ S₀.transactionEnds P_set₀,
      S₀.Ω.Crosses v₁ v₃ v₂ v₄ ↔ S₁.Ω.Crosses (f_v v₁) (f_v v₃) (f_v v₂) (f_v v₄)) :
    S₁.IsCrookedTransaction (f_P '' P_set₀) ∧ (f_P '' P_set₀).ncard = P_set₀.ncard := by
  let W₀ := S₀.transactionEnds P_set₀
  let P_set₁ := f_P '' P_set₀
  let W₁ := S₁.transactionEnds P_set₁
  obtain ⟨A₀, B₀, hfence₀⟩ := hcrooked₀.1
  have hf_P_inj : InjOn f_P P_set₀ := by
    intro P hP Q hQ hPQ_eq
    by_contra hne
    obtain ⟨a, _, b, _, hP_ab⟩ := hfence₀.2.2 P hP
    have hP'_ab := hf_ends P hP a b hP_ab
    have hmem : f_v a ∈ V(f_P P) := hP'_ab.1.left_mem
    exact disjoint_left.mp (hf_disj P hP Q hQ hne) hmem (hPQ_eq ▸ hmem)
  have hcard : P_set₁.ncard = P_set₀.ncard := Set.InjOn.ncard_image hf_P_inj
  have hW₁_eq : W₁ = f_v '' W₀ := by
    ext z; constructor
    · rintro ⟨P', ⟨P, hP, rfl⟩, d, hP'_zd⟩
      obtain ⟨a, _, b, _, hP_ab⟩ := hfence₀.2.2 P hP
      have hP'_ab := hf_ends P hP a b hP_ab
      rcases hP'_ab.ends_eq S₁ hP'_zd with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨a, ⟨P, hP, b, hP_ab⟩, rfl⟩
      · exact ⟨b, ⟨P, hP, a, hP_ab.symm S₀⟩, rfl⟩
    · rintro ⟨a, ⟨P, hP, b, hP_ab⟩, rfl⟩
      exact ⟨f_P P, mem_image_of_mem f_P hP, f_v b, hf_ends P hP a b hP_ab⟩
  have hW₀_bar : W₀ ⊆ S₀.Ω.bar := S₀.transactionEnds_subset_bar P_set₀
  have hW₁_bar : W₁ ⊆ S₁.Ω.bar := S₁.transactionEnds_subset_bar P_set₁
  have hcr₀_W₀ : (S₀.restrictOmega W₀ hW₀_bar).IsCrookedTransaction P_set₀ :=
    ((S₀.isCrookedTransaction_restrictOmega_iff hW₀_bar).mpr ⟨hcrooked₀, Subset.rfl⟩)
  obtain ⟨A₀', B₀', hfence₀'⟩ := hcr₀_W₀.1
  have hbar₀' : (S₀.restrictOmega W₀ hW₀_bar).Ω.bar = W₀ := S₀.Ω.restrict_bar hW₀_bar
  have hbar₁' : (S₁.restrictOmega W₁ hW₁_bar).Ω.bar = W₁ := S₁.Ω.restrict_bar hW₁_bar
  have hA₀'_W₀ : A₀' ⊆ W₀ := hbar₀' ▸ hfence₀'.2.1.1
  have hB₀'_W₀ : B₀' ⊆ W₀ := hbar₀' ▸ hfence₀'.2.1.2.1
  let A₁' := f_v '' A₀'
  let B₁' := f_v '' B₀'
  have hA₁'_W₁ : A₁' ⊆ (S₁.restrictOmega W₁ hW₁_bar).Ω.bar := by
    rw [hbar₁', hW₁_eq]; exact image_mono hA₀'_W₀
  have hB₁'_W₁ : B₁' ⊆ (S₁.restrictOmega W₁ hW₁_bar).Ω.bar := by
    rw [hbar₁', hW₁_eq]; exact image_mono hB₀'_W₀
  have hdisj_AB₁' : Disjoint A₁' B₁' := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hab : a = b := hf_inj (hA₀'_W₀ ha) (hB₀'_W₀ hb) hba.symm
    exact disjoint_left.mp hfence₀'.2.1.2.2.1 ha (hab ▸ hb)
  have hunion_AB₁' : A₁' ∪ B₁' = (S₁.restrictOmega W₁ hW₁_bar).Ω.bar := by
    rw [hbar₁', hW₁_eq, ← image_union, hfence₀'.2.1.2.2.2.1, hbar₀']
  have hfence₁' : (S₁.restrictOmega W₁ hW₁_bar).Ω.IsFence A₁' B₁' := by
    refine ⟨hA₁'_W₁, hB₁'_W₁, hdisj_AB₁', hunion_AB₁', ?_⟩
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ ha12 _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hb12 hcr'
    have ha12₀ : a₁ ≠ a₂ := fun h => ha12 (congrArg f_v h)
    have hb12₀ : b₁ ≠ b₂ := fun h => hb12 (congrArg f_v h)
    have hcr₁ : S₁.Ω.Crosses (f_v a₁) (f_v a₂) (f_v b₁) (f_v b₂) :=
      ((S₁.Ω.crosses_restrict_iff hW₁_bar).mp hcr').2.2.2.2
    have hcr₀ : S₀.Ω.Crosses a₁ a₂ b₁ b₂ :=
      (hf_cross a₁ (hA₀'_W₀ ha₁) a₂ (hA₀'_W₀ ha₂) b₁ (hB₀'_W₀ hb₁) b₂ (hB₀'_W₀ hb₂)).mpr hcr₁
    have hcr₀' : (S₀.restrictOmega W₀ hW₀_bar).Ω.Crosses a₁ a₂ b₁ b₂ :=
      (S₀.Ω.crosses_restrict_iff hW₀_bar).mpr
        ⟨hA₀'_W₀ ha₁, hA₀'_W₀ ha₂, hB₀'_W₀ hb₁, hB₀'_W₀ hb₂, hcr₀⟩
    exact hfence₀'.2.1.2.2.2.2 a₁ ha₁ a₂ ha₂ ha12₀ b₁ hb₁ b₂ hb₂ hb12₀ hcr₀'
  obtain ⟨A₁, B₁, hfence₁, hA₁'A₁, hB₁'B₁⟩ := S₁.Ω.exists_isFence_of_restrict hW₁_bar hfence₁'
  have htx₁ : S₁.IsTransaction P_set₁ := by
    refine ⟨A₁, B₁, ⟨?_, ?_⟩, hfence₁, ?_⟩
    · rintro _ ⟨P, hP, rfl⟩
      obtain ⟨a, _, b, _, hP_ab⟩ := hfence₀.2.2 P hP
      exact ⟨f_v a, f_v b, hf_ends P hP a b hP_ab⟩
    · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
      exact hf_disj P hP Q hQ (fun h => hne (congrArg f_P h))
    · rintro _ ⟨P, hP, rfl⟩
      obtain ⟨a, ha, b, hb, hP_ab⟩ := hfence₀'.2.2 P hP
      have hP_ab₀ : S₀.IsOmegaPathWithEnds P a b :=
        ⟨hP_ab.1, hP_ab.2.1, hW₀_bar (hbar₀' ▸ hP_ab.2.2.1), hW₀_bar (hbar₀' ▸ hP_ab.2.2.2)⟩
      exact ⟨f_v a, hA₁'A₁ (mem_image_of_mem f_v ha), f_v b, hB₁'B₁ (mem_image_of_mem f_v hb),
        hf_ends P hP a b hP_ab₀⟩
  refine ⟨⟨htx₁, ?_⟩, hcard⟩
  rintro _ ⟨P, hP, rfl⟩ ⟨_, a', b', hP'_ab', hdisj_or⟩
  obtain ⟨a, haA, b, hbB, hP_ab⟩ := hfence₀.2.2 P hP
  have haW₀ : a ∈ W₀ := ⟨P, hP, b, hP_ab⟩
  have hbW₀ : b ∈ W₀ := ⟨P, hP, a, hP_ab.symm S₀⟩
  have hnot_periph₀ : ¬ S₀.IsPeripheralIn P_set₀ P := hcrooked₀.2 P hP
  have hne_ab : (S₀.Ω.interval a b ∩ W₀).Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_emp
    exact hnot_periph₀ ⟨hP, a, b, hP_ab, Or.inl h_emp⟩
  have hne_ba : (S₀.Ω.interval b a ∩ W₀).Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_emp
    exact hnot_periph₀ ⟨hP, a, b, hP_ab, Or.inr h_emp⟩
  rcases hne_ab with ⟨x, hx_ab, hxW₀⟩
  rcases hne_ba with ⟨y, hy_ba, hyW₀⟩
  have hP'_ab₁ := hf_ends P hP a b hP_ab
  have hcr₁' : S₁.Ω.Crosses a' b' (f_v x) (f_v y) := by
    rcases hP'_ab'.ends_eq S₁ hP'_ab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hf_cross a haW₀ b hbW₀ x hxW₀ y hyW₀).mp
        (S₀.Ω.crosses_iff_interval.mpr (Or.inl ⟨hx_ab, hy_ba⟩))
    · exact (hf_cross b hbW₀ a haW₀ x hxW₀ y hyW₀).mp
        (S₀.Ω.crosses_iff_interval.mpr (Or.inr ⟨hy_ba, hx_ab⟩))
  have hfx_W₁ : f_v x ∈ W₁ := hW₁_eq ▸ mem_image_of_mem f_v hxW₀
  have hfy_W₁ : f_v y ∈ W₁ := hW₁_eq ▸ mem_image_of_mem f_v hyW₀
  rcases S₁.Ω.crosses_iff_interval.mp hcr₁' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hdisj_or with hdisj₁ | hdisj₂
    · exact disjoint_left.mp hdisj₁ h1 hfx_W₁
    · exact disjoint_left.mp hdisj₂ h2 hfy_W₁
  · rcases hdisj_or with hdisj₁ | hdisj₂
    · exact disjoint_left.mp hdisj₁ h1 hfy_W₁
    · exact disjoint_left.mp hdisj₂ h2 hfx_W₁

/-- Generalization of `isSeparatingOmegaPath_of_isRural`: if `Q ≤ N.G` is an `S_comp.Ω`-path with
ends `v₁, v₃` and `R₁, R₂` are paths in `S_comp.G` disjoint from `Q` with initial ends
`v₂, v₄ ∈ S_comp.Ω.bar` such that `S_comp.Ω.Crosses v₁ v₃ v₂ v₄`, then `R₁` and `R₂` cannot both
fail to be subgraphs of `N.G`. -/
theorem not_both_not_le_right_of_crosses_in_rural {S S_comp : Society α β} {N : Neighborhood α β}
    {Q R₁ R₂ : Graph α β} {v₁ v₃ v₂ a v₄ b : α}
    (hcomp : S_comp.IsComposition S N) (hrural : N.IsRural)
    (hQN : Q ≤ N.G) (hQ_ends : S_comp.IsOmegaPathWithEnds Q v₁ v₃)
    (hR₁_path : IsGraphPathWithEnds S_comp.G R₁ v₂ a) (hv₂a : v₂ ≠ a) (hv₂ : v₂ ∈ S_comp.Ω.bar)
    (hR₂_path : IsGraphPathWithEnds S_comp.G R₂ v₄ b) (hv₄b : v₄ ≠ b) (hv₄ : v₄ ∈ S_comp.Ω.bar)
    (hdisj₁ : Disjoint V(Q) V(R₁)) (hdisj₂ : Disjoint V(Q) V(R₂))
    (hcr : S_comp.Ω.Crosses v₁ v₃ v₂ v₄)
    (hnot₁ : ¬ R₁ ≤ N.G) (hnot₂ : ¬ R₂ ≤ N.G) : False := by
  have hv₁_bar : v₁ ∈ N.Ω.bar := hcomp.2.1 ▸ hQ_ends.2.2.1
  have hv₃_bar : v₃ ∈ N.Ω.bar := hcomp.2.1 ▸ hQ_ends.2.2.2
  have hv₂_bar : v₂ ∈ N.Ω.bar := hcomp.2.1 ▸ hv₂
  have hv₄_bar : v₄ ∈ N.Ω.bar := hcomp.2.1 ▸ hv₄
  have hcr_N : N.Ω.Crosses v₁ v₃ v₂ v₄ := hcomp.2.1 ▸ hcr
  obtain ⟨R₁', w₁, hw₁_bar₀, hR₁'_R₁, hR₁'_N, hR₁'_path⟩ :=
    exists_subpath_to_left_of_not_le_right hcomp hR₁_path hv₂a hnot₁ hv₂_bar
  obtain ⟨R₂', w₂, hw₂_bar₀, hR₂'_R₂, hR₂'_N, hR₂'_path⟩ :=
    exists_subpath_to_left_of_not_le_right hcomp hR₂_path hv₄b hnot₂ hv₄_bar
  obtain ⟨Γ, Δ, Δ₀, hΔ, hΔ₀_sub, hU_sub, hbd, hbd₀, ⟨φ, _, hφ⟩, hinner⟩ := hrural
  rcases hinner with ⟨_, hΩ₀_emp⟩ | ⟨hΔ₀_disc, _⟩
  · exact (notMem_empty w₁ (hΩ₀_emp ▸ hw₁_bar₀)).elim
  · have hv₁G : v₁ ∈ V(N.G) := N.bar_subset hv₁_bar
    have hv₃G : v₃ ∈ V(N.G) := N.bar_subset hv₃_bar
    have hv₂G : v₂ ∈ V(N.G) := N.bar_subset hv₂_bar
    have hv₄G : v₄ ∈ V(N.G) := N.bar_subset hv₄_bar
    have hw₁G : w₁ ∈ V(N.G) := N.bar₀_subset hw₁_bar₀
    have hw₂G : w₂ ∈ V(N.G) := N.bar₀_subset hw₂_bar₀
    let p₁ := (Γ.iso.vertexEquiv ⟨v₁, hv₁G⟩).val
    let p₃ := (Γ.iso.vertexEquiv ⟨v₃, hv₃G⟩).val
    let p₂ := (Γ.iso.vertexEquiv ⟨v₂, hv₂G⟩).val
    let p₄ := (Γ.iso.vertexEquiv ⟨v₄, hv₄G⟩).val
    let q₁ := (Γ.iso.vertexEquiv ⟨w₁, hw₁G⟩).val
    let q₂ := (Γ.iso.vertexEquiv ⟨w₂, hw₂G⟩).val
    have hq₁_bd₀ : q₁ ∈ subBd Δ₀ := (hbd₀ w₁ hw₁G).mpr hw₁_bar₀ ⟨hw₁G, rfl⟩
    have hq₂_bd₀ : q₂ ∈ subBd Δ₀ := (hbd₀ w₂ hw₂G).mpr hw₂_bar₀ ⟨hw₂G, rfl⟩
    have hbd₀_sub : subBd Δ₀ ⊆ Δ₀ :=
      subBd_eq_discBd_plane hΔ₀_disc ▸ Surface.discBd_subset Δ₀
    obtain ⟨K₀, hK₀_comp, hK₀_conn, hq₁_K₀, hq₂_K₀, hK₀_Δ₀, hK₀_int⟩ :=
      exists_compact_connected_in_disc_avoiding_bd hΔ₀_disc (hbd₀_sub hq₁_bd₀) (hbd₀_sub hq₂_bd₀)
    have hQ_path : IsGraphPathWithEnds N.G Q v₁ v₃ := hQ_ends.1.of_le hQN
    have hV₁_Δ : graphDrawingSubgraphU Γ Q ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ Q).trans (hU_sub.trans sdiff_subset)
    have hUR₁_Δ : graphDrawingSubgraphU Γ R₁' ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ R₁').trans (hU_sub.trans sdiff_subset)
    have hUR₂_Δ : graphDrawingSubgraphU Γ R₂' ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ R₂').trans (hU_sub.trans sdiff_subset)
    obtain ⟨hUQ_comp, hUQ_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hQ_path hV₁_Δ
    obtain ⟨hUR₁_comp, hUR₁_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hR₁'_path hUR₁_Δ
    obtain ⟨hUR₂_comp, hUR₂_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hR₂'_path hUR₂_Δ
    have hq₁_UR₁ : q₁ ∈ graphDrawingSubgraphU Γ R₁' :=
      Or.inl (mem_iUnion₂.mpr ⟨w₁, hR₁'_path.right_mem, hw₁G, rfl⟩)
    have hq₂_UR₂ : q₂ ∈ graphDrawingSubgraphU Γ R₂' :=
      Or.inl (mem_iUnion₂.mpr ⟨w₂, hR₂'_path.right_mem, hw₂G, rfl⟩)
    let V₁ := graphDrawingSubgraphU Γ Q
    let V₂ := (graphDrawingSubgraphU Γ R₁' ∪ K₀) ∪ graphDrawingSubgraphU Γ R₂'
    have hV₂_comp : IsCompact V₂ := (hUR₁_comp.union hK₀_comp).union hUR₂_comp
    have hV₂_conn : IsConnected V₂ :=
      IsConnected.union ⟨q₂, Or.inr hq₂_K₀, hq₂_UR₂⟩
        (IsConnected.union ⟨q₁, hq₁_UR₁, hq₁_K₀⟩ hUR₁_conn hK₀_conn) hUR₂_conn
    have hV₂_Δ : V₂ ⊆ Δ :=
      union_subset (union_subset hUR₁_Δ (hK₀_Δ₀.trans hΔ₀_sub)) hUR₂_Δ
    have hp₁_V₁ : p₁ ∈ V₁ := Or.inl (mem_iUnion₂.mpr ⟨v₁, hQ_path.left_mem, hv₁G, rfl⟩)
    have hp₃_V₁ : p₃ ∈ V₁ := Or.inl (mem_iUnion₂.mpr ⟨v₃, hQ_path.right_mem, hv₃G, rfl⟩)
    have hp₂_V₂ : p₂ ∈ V₂ :=
      Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨v₂, hR₁'_path.left_mem, hv₂G, rfl⟩)))
    have hp₄_V₂ : p₄ ∈ V₂ :=
      Or.inr (Or.inl (mem_iUnion₂.mpr ⟨v₄, hR₂'_path.left_mem, hv₄G, rfl⟩))
    have hcross_bd : PairsCrossOn (discBd Δ) p₁ p₃ p₂ p₄ := by
      rw [discBd_eq_subBd hΔ]
      exact pairsCrossOn_of_crosses hφ hcr_N ⟨hv₁G, rfl⟩ ⟨hv₃G, rfl⟩ ⟨hv₂G, rfl⟩ ⟨hv₄G, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := disc_crossing Δ V₁ V₂ p₁ p₃ p₂ p₄ hΔ hV₁_Δ hV₂_Δ
      hUQ_comp hV₂_comp hUQ_conn hV₂_conn hp₁_V₁ hp₃_V₁ hp₂_V₂ hp₄_V₂ hcross_bd
    have hdisj₁' : Disjoint V(Q) V(R₁') := hdisj₁.mono_right hR₁'_R₁.vertexSet_mono
    have hdisj₂' : Disjoint V(Q) V(R₂') := hdisj₂.mono_right hR₂'_R₂.vertexSet_mono
    rcases hx₂ with (hxR₁ | hxK₀) | hxR₂
    · obtain ⟨u, huQ, huR₁⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hQN hR₁'_N ⟨x, hx₁, hxR₁⟩
      exact disjoint_left.mp hdisj₁' huQ huR₁
    · rcases hK₀_int hxK₀ with (rfl | rfl) | hx_int₀
      · obtain ⟨u, huQ, huR₁⟩ :=
          nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hQN hR₁'_N ⟨q₁, hx₁, hq₁_UR₁⟩
        exact disjoint_left.mp hdisj₁' huQ huR₁
      · obtain ⟨u, huQ, huR₂⟩ :=
          nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hQN hR₂'_N ⟨q₂, hx₁, hq₂_UR₂⟩
        exact disjoint_left.mp hdisj₂' huQ huR₂
      · exact (hU_sub (graphDrawingSubgraphU_subset_U' Γ Q hx₁)).2 hx_int₀
    · obtain ⟨u, huQ, huR₂⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hQN hR₂'_N ⟨x, hx₁, hxR₂⟩
      exact disjoint_left.mp hdisj₂' huQ huR₂

/-- In a rural composition `S_comp.IsComposition S N`, every `S_comp.Ω`-path `Q` that is a subgraph
of `N.G` is separating in `S_comp` (Graph Minors IX, Section 9, Claim (4), page 62). -/
theorem isSeparatingOmegaPath_of_isRural {S S_comp : Society α β} {N : Neighborhood α β}
    {Q : Graph α β} (hcomp : S_comp.IsComposition S N) (hrural : N.IsRural)
    (hQN : Q ≤ N.G) (hQ : S_comp.IsOmegaPath Q) :
    S_comp.IsSeparatingOmegaPath Q := by
  refine ⟨hQ, ?_⟩
  rintro ⟨R, hdisj_RQ, v₂, v₄, v₁, v₃, hR_ends, hQ_ends, hcr_RQ⟩
  by_cases hRN : R ≤ N.G
  · have hv₁_bar : v₁ ∈ N.Ω.bar := hcomp.2.1 ▸ hQ_ends.2.2.1
    have hv₃_bar : v₃ ∈ N.Ω.bar := hcomp.2.1 ▸ hQ_ends.2.2.2
    have hv₂_bar : v₂ ∈ N.Ω.bar := hcomp.2.1 ▸ hR_ends.2.2.1
    have hv₄_bar : v₄ ∈ N.Ω.bar := hcomp.2.1 ▸ hR_ends.2.2.2
    have hcr_N : N.Ω.Crosses v₁ v₃ v₂ v₄ := hcomp.2.1 ▸ hcr_RQ.symm
    exact not_omegaPathsCross_of_isRural hrural
      ⟨hdisj_RQ.symm, v₁, v₃, v₂, v₄,
        ⟨hQ_ends.1.of_le hQN, hQ_ends.2.1, hv₁_bar, hv₃_bar⟩,
        ⟨hR_ends.1.of_le hRN, hR_ends.2.1, hv₂_bar, hv₄_bar⟩,
        hcr_N⟩
  · exact not_both_not_le_right_of_crosses_in_rural hcomp hrural hQN hQ_ends
      hR_ends.1 hR_ends.2.1 hR_ends.2.2.1
      hR_ends.1.symm hR_ends.2.1.symm hR_ends.2.2.2
      hdisj_RQ.symm hdisj_RQ.symm hcr_RQ.symm hRN hRN

/-- Variation of `Society.theorem_5_1_proof` when the separating path `Q` belongs to `P_set` itself:
if `Q ∈ P_set`
has ends `a, b` and is separating in `S`, then there is a crossing pair in `P_set` with all ends in
`S.Ω.interval a b`. -/
theorem exists_cross_in_interval_of_mem_separating {S : Society α β}
    {P_set : Set (Graph α β)} {Q : Graph α β} {a b : α}
    (hQ_in : Q ∈ P_set) (hQ_ends : S.IsOmegaPathWithEnds Q a b)
    (hQ_sep : S.IsSeparatingOmegaPath Q) (hcrooked : S.IsCrookedTransaction P_set) :
    ∃ P₁ ∈ P_set, ∃ P₂ ∈ P_set,
      S.OmegaPathsCross P₁ P₂ ∧
      pathEnds S.G P₁ ⊆ S.Ω.interval a b ∧
      pathEnds S.G P₂ ⊆ S.Ω.interval a b := by
  obtain ⟨A, B, hfence⟩ := hcrooked.1
  have hnot_periph_Q : ¬ S.IsPeripheralIn P_set Q := hcrooked.2 Q hQ_in
  have hne : (S.Ω.interval a b ∩ S.transactionEnds P_set).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_empty
    exact hnot_periph_Q ⟨hQ_in, a, b, hQ_ends, Or.inl h_empty⟩
  have hex_good : ∀ R ∈ P_set, (pathEnds S.G R ∩ S.Ω.interval a b).Nonempty →
      ∃ s t : α, S.IsOmegaPathWithEnds R s t ∧
        s ∈ S.Ω.interval a b ∧ t ∈ S.Ω.interval a b ∧
        S.Ω.interval s t ⊆ S.Ω.interval a b ∧ Disjoint V(R) V(Q) := by
    intro R hR ⟨x, hx_end, hx_ab⟩
    obtain ⟨u, huA, v, hvB, hR_uv⟩ := hfence.2.2 R hR
    have huv_ne : u ≠ v := fun h => disjoint_left.mp hfence.2.1.2.2.1 huA (h ▸ hvB)
    have hRQ : R ≠ Q := by
      rintro rfl
      rw [hQ_ends.1.pathEnds_eq, mem_insert_iff, mem_singleton_iff] at hx_end
      exact hx_ab.1.2 hx_end
    have hdisj_RQ : Disjoint V(R) V(Q) := hfence.1.2 hR hQ_in hRQ
    rw [hR_uv.1.pathEnds_eq, mem_insert_iff, mem_singleton_iff] at hx_end
    have hu_ab : u ∈ S.Ω.interval a b := by
      rcases hx_end with rfl | rfl
      · exact hx_ab
      · exact S.both_ends_mem_interval_of_separating hQ_ends hQ_sep (hR_uv.symm S) hdisj_RQ hx_ab
    have hv_ab : v ∈ S.Ω.interval a b :=
      S.both_ends_mem_interval_of_separating hQ_ends hQ_sep hR_uv hdisj_RQ hu_ab
    rcases S.Ω.interval_subset_interval_or_swap hu_ab hv_ab huv_ne with hsub_uv | hsub_vu
    · exact ⟨u, v, hR_uv, hu_ab, hv_ab, hsub_uv, hdisj_RQ⟩
    · exact ⟨v, u, hR_uv.symm S, hv_ab, hu_ab, hsub_vu, hdisj_RQ⟩
  have hex_cand : ∃ n : ℕ, ∃ P ∈ P_set, ∃ s t : α,
      S.IsOmegaPathWithEnds P s t ∧
      s ∈ S.Ω.interval a b ∧ t ∈ S.Ω.interval a b ∧
      S.Ω.interval s t ⊆ S.Ω.interval a b ∧
      (S.Ω.interval s t).ncard = n := by
    rcases hne with ⟨x, hx_ab, P₀, hP₀, y₀, hP₀_xy⟩
    have hx_end : x ∈ pathEnds S.G P₀ := by
      rw [hP₀_xy.1.pathEnds_eq]; exact Or.inl rfl
    obtain ⟨s₀, t₀, hP₀_st, hs₀, ht₀, hsub₀, _⟩ := hex_good P₀ hP₀ ⟨x, hx_end, hx_ab⟩
    exact ⟨(S.Ω.interval s₀ t₀).ncard, P₀, hP₀, s₀, t₀, hP₀_st, hs₀, ht₀, hsub₀, rfl⟩
  classical
  let n_min := Nat.find hex_cand
  obtain ⟨P, hP_in, s, t, hP_ends, hs_ab, ht_ab, hsub_st, hcard_st⟩ := Nat.find_spec hex_cand
  have hmin_st : ∀ P' ∈ P_set, ∀ s' t' : α,
      S.IsOmegaPathWithEnds P' s' t' →
      s' ∈ S.Ω.interval a b → t' ∈ S.Ω.interval a b →
      S.Ω.interval s' t' ⊆ S.Ω.interval a b →
      n_min ≤ (S.Ω.interval s' t').ncard :=
    fun P' hP' s' t' hP'_st hs' ht' hsub' =>
      Nat.find_min' hex_cand ⟨P', hP', s', t', hP'_st, hs', ht', hsub', rfl⟩
  have hnot_periph : ¬ S.IsPeripheralIn P_set P := hcrooked.2 P hP_in
  have hhit_st : (S.Ω.interval s t ∩ S.transactionEnds P_set).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_empty
    exact hnot_periph ⟨hP_in, s, t, hP_ends, Or.inl h_empty⟩
  rcases hhit_st with ⟨x', hx'_st, P', hP'_in, y', hP'_ends⟩
  have hP'_ne_P : P' ≠ P := by
    rintro rfl
    rcases hP_ends.ends_eq S hP'_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx'_st.1.2 (Or.inl rfl)
    · exact hx'_st.1.2 (Or.inr rfl)
  have hdisj_PP' : Disjoint V(P) V(P') := hfence.1.2 hP_in hP'_in hP'_ne_P.symm
  have hx'_ab : x' ∈ S.Ω.interval a b := hsub_st hx'_st
  have hx'_end : x' ∈ pathEnds S.G P' := by rw [hP'_ends.1.pathEnds_eq]; exact Or.inl rfl
  obtain ⟨_, _, _, _, _, _, hdisj_P'Q⟩ := hex_good P' hP'_in ⟨x', hx'_end, hx'_ab⟩
  have hy'_ab : y' ∈ S.Ω.interval a b :=
    S.both_ends_mem_interval_of_separating hQ_ends hQ_sep hP'_ends hdisj_P'Q hx'_ab
  have hx'y'_ne : x' ≠ y' := hP'_ends.2.1
  have hy'_not_st : y' ∉ S.Ω.interval s t := by
    intro hy'_st
    have hfin_st : (S.Ω.interval s t).Finite := S.Ω.finite_bar.subset (S.Ω.interval_subset_bar s t)
    rcases S.Ω.interval_subset_interval_or_swap hx'_st hy'_st hx'y'_ne with hsub' | hsub'
    · have hlt : (S.Ω.interval x' y').ncard < (S.Ω.interval s t).ncard :=
        ncard_lt_ncard ⟨hsub', fun h_all => (h_all hy'_st).1.2 (Or.inr rfl)⟩ hfin_st
      have hge := hmin_st P' hP'_in x' y' hP'_ends hx'_ab hy'_ab (hsub'.trans hsub_st)
      omega
    · have hlt : (S.Ω.interval y' x').ncard < (S.Ω.interval s t).ncard :=
        ncard_lt_ncard ⟨hsub', fun h_all => (h_all hx'_st).1.2 (Or.inr rfl)⟩ hfin_st
      have hge := hmin_st P' hP'_in y' x' (hP'_ends.symm S) hy'_ab hx'_ab (hsub'.trans hsub_st)
      omega
  have hy'_ne_s : y' ≠ s := fun h =>
    disjoint_left.mp hdisj_PP' (h ▸ hP_ends.1.left_mem) hP'_ends.1.right_mem
  have hy'_ne_t : y' ≠ t := fun h =>
    disjoint_left.mp hdisj_PP' (h ▸ hP_ends.1.right_mem) hP'_ends.1.right_mem
  have hy'_ts : y' ∈ S.Ω.interval t s := by
    rcases S.Ω.mem_interval_or_interval_swap hP_ends.2.2.1 hP_ends.2.2.2
      hP'_ends.2.2.2 hP_ends.2.1 hy'_ne_s hy'_ne_t with h_st | h_ts
    · exact (hy'_not_st h_st).elim
    · exact h_ts
  refine ⟨P, hP_in, P', hP'_in, ⟨hdisj_PP', s, t, x', y', hP_ends, hP'_ends,
    S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hx'_st, hy'_ts⟩)⟩, ?_, ?_⟩
  · rw [hP_ends.1.pathEnds_eq]; rintro z (rfl | rfl) <;> assumption
  · rw [hP'_ends.1.pathEnds_eq]; rintro z (rfl | rfl) <;> assumption

/-- In a rural composition `S_comp.IsComposition S N`, no member `Q` of a crooked transaction
`P_set`
in `S_comp` is a subgraph of `N.G`. -/
theorem forall_not_le_right_of_isCrookedTransaction {S S_comp : Society α β} {N : Neighborhood α β}
    {P_set : Set (Graph α β)} (hcomp : S_comp.IsComposition S N) (hrural : N.IsRural)
    (hcrooked : S_comp.IsCrookedTransaction P_set) :
    ∀ Q ∈ P_set, ¬ Q ≤ N.G := by
  intro Q hQ_in hQN
  obtain ⟨A, B, hfence⟩ := hcrooked.1
  obtain ⟨v₁, _, v₃, _, hQ_ends⟩ := hfence.2.2 Q hQ_in
  have hQ_sep : S_comp.IsSeparatingOmegaPath Q :=
    isSeparatingOmegaPath_of_isRural hcomp hrural hQN ⟨v₁, v₃, hQ_ends⟩
  have h_side : ∀ {x y : α}, S_comp.IsOmegaPathWithEnds Q x y →
      ∃ R ∈ P_set, ¬ R ≤ N.G ∧ Disjoint V(Q) V(R) ∧
        ∃ u w : α, S_comp.IsOmegaPathWithEnds R u w ∧ u ∈ S_comp.Ω.interval x y := by
    intro x y hQ_xy
    obtain ⟨P₁, hP₁_in, P₂, hP₂_in, hcr12, hends₁, hends₂⟩ :=
      exists_cross_in_interval_of_mem_separating hQ_in hQ_xy hQ_sep hcrooked
    rcases hcr12 with ⟨hdisj12, u₁, w₁, u₂, w₂, hP₁_ends, hP₂_ends, hcr_ends⟩
    have hu₁_xy : u₁ ∈ S_comp.Ω.interval x y := by
      apply hends₁; rw [hP₁_ends.1.pathEnds_eq]; exact Or.inl rfl
    have hu₂_xy : u₂ ∈ S_comp.Ω.interval x y := by
      apply hends₂; rw [hP₂_ends.1.pathEnds_eq]; exact Or.inl rfl
    have hP₁_ne_Q : P₁ ≠ Q := by
      intro h_eq; subst P₁
      have : u₁ ∈ pathEnds S_comp.G Q := by rw [hP₁_ends.1.pathEnds_eq]; exact Or.inl rfl
      rw [hQ_xy.1.pathEnds_eq, mem_insert_iff, mem_singleton_iff] at this
      exact hu₁_xy.1.2 this
    have hP₂_ne_Q : P₂ ≠ Q := by
      intro h_eq; subst P₂
      have : u₂ ∈ pathEnds S_comp.G Q := by rw [hP₂_ends.1.pathEnds_eq]; exact Or.inl rfl
      rw [hQ_xy.1.pathEnds_eq, mem_insert_iff, mem_singleton_iff] at this
      exact hu₂_xy.1.2 this
    by_cases hP₁_N : P₁ ≤ N.G
    · have hP₂_not_N : ¬ P₂ ≤ N.G := fun hP₂_N => by
        have hu₁_bar : u₁ ∈ N.Ω.bar := hcomp.2.1 ▸ hP₁_ends.2.2.1
        have hw₁_bar : w₁ ∈ N.Ω.bar := hcomp.2.1 ▸ hP₁_ends.2.2.2
        have hu₂_bar : u₂ ∈ N.Ω.bar := hcomp.2.1 ▸ hP₂_ends.2.2.1
        have hw₂_bar : w₂ ∈ N.Ω.bar := hcomp.2.1 ▸ hP₂_ends.2.2.2
        have hcr_N : N.Ω.Crosses u₁ w₁ u₂ w₂ := hcomp.2.1 ▸ hcr_ends
        exact not_omegaPathsCross_of_isRural hrural
          ⟨hdisj12, u₁, w₁, u₂, w₂,
            ⟨hP₁_ends.1.of_le hP₁_N, hP₁_ends.2.1, hu₁_bar, hw₁_bar⟩,
            ⟨hP₂_ends.1.of_le hP₂_N, hP₂_ends.2.1, hu₂_bar, hw₂_bar⟩,
            hcr_N⟩
      exact ⟨P₂, hP₂_in, hP₂_not_N, hfence.1.2 hQ_in hP₂_in hP₂_ne_Q.symm,
        u₂, w₂, hP₂_ends, hu₂_xy⟩
    · exact ⟨P₁, hP₁_in, hP₁_N, hfence.1.2 hQ_in hP₁_in hP₁_ne_Q.symm,
        u₁, w₁, hP₁_ends, hu₁_xy⟩
  obtain ⟨R₁, _, hR₁_not_N, hdisj₁, v₂, a, hR₁_ends, hv₂_int⟩ := h_side hQ_ends
  obtain ⟨R₂, _, hR₂_not_N, hdisj₂, v₄, b, hR₂_ends, hv₄_int⟩ := h_side (hQ_ends.symm S_comp)
  have hcr : S_comp.Ω.Crosses v₁ v₃ v₂ v₄ :=
    S_comp.Ω.crosses_iff_interval.mpr (Or.inl ⟨hv₂_int, hv₄_int⟩)
  exact not_both_not_le_right_of_crosses_in_rural hcomp hrural hQN hQ_ends
    hR₁_ends.1 hR₁_ends.2.1 hR₁_ends.2.2.1
    hR₂_ends.1 hR₂_ends.2.1 hR₂_ends.2.2.1
    hdisj₁ hdisj₂ hcr hR₁_not_N hR₂_not_N

/-- Two vertex-disjoint paths `Q₁, Q₂ ≤ N.G` in a rural neighborhood `N` with ends in `N.Ω₀.bar`
cannot have crossing ends in `N.Ω₀`. -/
theorem not_crosses_inner_of_disjoint_paths {N : Neighborhood α β} (hrural : N.IsRural)
    {Q₁ Q₂ : Graph α β} {x₁ y₁ x₂ y₂ : α}
    (hQ₁ : IsGraphPathWithEnds N.G Q₁ x₁ y₁) (hx₁ : x₁ ∈ N.Ω₀.bar) (hy₁ : y₁ ∈ N.Ω₀.bar)
    (hQ₂ : IsGraphPathWithEnds N.G Q₂ x₂ y₂) (hx₂ : x₂ ∈ N.Ω₀.bar) (hy₂ : y₂ ∈ N.Ω₀.bar)
    (hdisj : Disjoint V(Q₁) V(Q₂)) :
    ¬ N.Ω₀.Crosses x₁ y₁ x₂ y₂ := by
  intro hcr
  obtain ⟨Γ, Δ, Δ₀, hΔ, _, hU_sub, _, _, _, hinner⟩ := hrural
  rcases hinner with ⟨_, hΩ₀_emp⟩ | ⟨hΔ₀, φ₀, _, hφ₀⟩
  · exact notMem_empty x₁ (hΩ₀_emp ▸ hx₁)
  · have hx₁G : x₁ ∈ V(N.G) := N.bar₀_subset hx₁
    have hy₁G : y₁ ∈ V(N.G) := N.bar₀_subset hy₁
    have hx₂G : x₂ ∈ V(N.G) := N.bar₀_subset hx₂
    have hy₂G : y₂ ∈ V(N.G) := N.bar₀_subset hy₂
    have hV₁_Δ : graphDrawingSubgraphU Γ Q₁ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ Q₁).trans (hU_sub.trans sdiff_subset)
    have hV₂_Δ : graphDrawingSubgraphU Γ Q₂ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ Q₂).trans (hU_sub.trans sdiff_subset)
    obtain ⟨hV₁_comp, hV₁_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hQ₁ hV₁_Δ
    obtain ⟨hV₂_comp, hV₂_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hQ₂ hV₂_Δ
    have hV₁_sub : graphDrawingSubgraphU Γ Q₁ ⊆ (interior Δ₀)ᶜ :=
      fun p hp => (hU_sub (graphDrawingSubgraphU_subset_U' Γ Q₁ hp)).2
    have hV₂_sub : graphDrawingSubgraphU Γ Q₂ ⊆ (interior Δ₀)ᶜ :=
      fun p hp => (hU_sub (graphDrawingSubgraphU_subset_U' Γ Q₂ hp)).2
    have hne := nonempty_inter_of_crosses_on_inner_bd hΔ₀ hφ₀ hcr
      ⟨hx₁G, rfl⟩ ⟨hy₁G, rfl⟩ ⟨hx₂G, rfl⟩ ⟨hy₂G, rfl⟩
      hV₁_comp hV₂_comp hV₁_conn hV₂_conn hV₁_sub hV₂_sub
      (Or.inl (mem_iUnion₂.mpr ⟨x₁, hQ₁.left_mem, hx₁G, rfl⟩))
      (Or.inl (mem_iUnion₂.mpr ⟨y₁, hQ₁.right_mem, hy₁G, rfl⟩))
      (Or.inl (mem_iUnion₂.mpr ⟨x₂, hQ₂.left_mem, hx₂G, rfl⟩))
      (Or.inl (mem_iUnion₂.mpr ⟨y₂, hQ₂.right_mem, hy₂G, rfl⟩))
    obtain ⟨u, hu₁, hu₂⟩ := nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hQ₁.le hQ₂.le
        hne
    exact disjoint_left.mp hdisj hu₁ hu₂

/-- If `Q ≤ N.G` is a path with ends `x, y ∈ N.Ω₀.bar` and `T₁, T₂ ≤ N.G` are paths from
`a₁, a₂ ∈ N.Ω.bar` to `z₁, z₂ ∈ N.Ω₀.bar` both vertex-disjoint from `Q`, then `x, y` cannot cross
`z₁, z₂` in `N.Ω₀`. -/
theorem not_crosses_inner_of_disjoint_paths_to_outer {N : Neighborhood α β} (hrural : N.IsRural)
    {Q T₁ T₂ : Graph α β} {x y a₁ z₁ a₂ z₂ : α}
    (hQ : IsGraphPathWithEnds N.G Q x y) (hx : x ∈ N.Ω₀.bar) (hy : y ∈ N.Ω₀.bar)
    (hT₁ : IsGraphPathWithEnds N.G T₁ a₁ z₁) (ha₁ : a₁ ∈ N.Ω.bar) (hz₁ : z₁ ∈ N.Ω₀.bar)
    (hT₂ : IsGraphPathWithEnds N.G T₂ a₂ z₂) (ha₂ : a₂ ∈ N.Ω.bar) (hz₂ : z₂ ∈ N.Ω₀.bar)
    (hdisj₁ : Disjoint V(Q) V(T₁)) (hdisj₂ : Disjoint V(Q) V(T₂)) :
    ¬ N.Ω₀.Crosses x y z₁ z₂ := by
  intro hcr
  obtain ⟨Γ, Δ, Δ₀, hΔ, hΔ₀_sub, hU_sub, hbd, hbd₀, ⟨φ, _, hφ⟩, hinner⟩ := hrural
  let Y : Set α := {a₁, a₂}
  have hY_bar : Y ⊆ N.Ω.bar := by rintro v (rfl | rfl) <;> assumption
  let Ω' := N.Ω.restrict Y hY_bar
  have hbar'G : Ω'.bar ⊆ V(N.G) := by
    rw [N.Ω.restrict_bar hY_bar]; exact hY_bar.trans N.bar_subset
  have hbar' : Ω'.bar ⊆ N.Ω.bar := by
    rw [N.Ω.restrict_bar hY_bar]; exact hY_bar
  have hcw' : ∀ v₁ v₂ v₃ : α, Ω'.IsClockwise3 v₁ v₂ v₃ → N.Ω.IsClockwise3 v₁ v₂ v₃ :=
    fun v₁ v₂ v₃ h => ((N.Ω.isClockwise3_restrict_iff hY_bar).mp h).2.2.2
  obtain ⟨Ψ, Ψ', Γ', Δ₀', _, _, _, _, _, _, hΔ₀'_sub, _, hU'_sub, _, _, _,
      hU'_inter_bd, _, hbd', _, _, hinner'⟩ :=
    exists_clean_presentation_of_restrict_outer hbar'G hbar' hcw' Γ Δ Δ₀ hΔ hΔ₀_sub hU_sub
      hbd hbd₀ φ hφ hinner
  rcases hinner' with ⟨_, hΩ₀_emp⟩ | ⟨hΔ₀'_disc, φ₀', _, hφ₀'⟩
  · exact notMem_empty x (hΩ₀_emp ▸ hx)
  · have hxG : x ∈ V(N.G) := N.bar₀_subset hx
    have hyG : y ∈ V(N.G) := N.bar₀_subset hy
    have ha₁G : a₁ ∈ V(N.G) := N.bar_subset ha₁
    have ha₂G : a₂ ∈ V(N.G) := N.bar_subset ha₂
    have hz₁G : z₁ ∈ V(N.G) := N.bar₀_subset hz₁
    have hz₂G : z₂ ∈ V(N.G) := N.bar₀_subset hz₂
    have hUQ_Δ : graphDrawingSubgraphU Γ' Q ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ' Q).trans (hU'_sub.trans sdiff_subset)
    have hUT₁_Δ : graphDrawingSubgraphU Γ' T₁ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ' T₁).trans (hU'_sub.trans sdiff_subset)
    have hUT₂_Δ : graphDrawingSubgraphU Γ' T₂ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ' T₂).trans (hU'_sub.trans sdiff_subset)
    obtain ⟨hUQ_comp, hUQ_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hQ hUQ_Δ
    obtain ⟨hUT₁_comp, hUT₁_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hT₁ hUT₁_Δ
    obtain ⟨hUT₂_comp, hUT₂_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hT₂ hUT₂_Δ
    have hbd_eq_range : subBd Δ = range (Subtype.val ∘ φ) := by
      ext p; simp only [mem_range, Function.comp_apply]
      exact ⟨fun hp => ⟨φ.symm ⟨p, hp⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ z).property⟩
    have hbd_comp : IsCompact (subBd Δ) := by
      rw [hbd_eq_range]; exact isCompact_range (continuous_subtypeVal.comp φ.continuous)
    have hbd_conn : IsConnected (subBd Δ) := by
      rw [hbd_eq_range]; exact isConnected_range (continuous_subtypeVal.comp φ.continuous)
    let p_a₁ := (Γ'.iso.vertexEquiv ⟨a₁, ha₁G⟩).val
    let p_a₂ := (Γ'.iso.vertexEquiv ⟨a₂, ha₂G⟩).val
    have ha₁_Ω' : a₁ ∈ Ω'.bar := by rw [N.Ω.restrict_bar hY_bar]; exact Or.inl rfl
    have ha₂_Ω' : a₂ ∈ Ω'.bar := by rw [N.Ω.restrict_bar hY_bar]; exact Or.inr rfl
    have hp_a₁_bd : p_a₁ ∈ subBd Δ := (hbd' a₁ ha₁G).mpr ha₁_Ω' ⟨ha₁G, rfl⟩
    have hp_a₂_bd : p_a₂ ∈ subBd Δ := (hbd' a₂ ha₂G).mpr ha₂_Ω' ⟨ha₂G, rfl⟩
    have hp_a₁_T₁ : p_a₁ ∈ graphDrawingSubgraphU Γ' T₁ :=
      Or.inl (mem_iUnion₂.mpr ⟨a₁, hT₁.left_mem, ha₁G, rfl⟩)
    have hp_a₂_T₂ : p_a₂ ∈ graphDrawingSubgraphU Γ' T₂ :=
      Or.inl (mem_iUnion₂.mpr ⟨a₂, hT₂.left_mem, ha₂G, rfl⟩)
    let V₁ := graphDrawingSubgraphU Γ' Q
    let V₂ := (graphDrawingSubgraphU Γ' T₁ ∪ subBd Δ) ∪ graphDrawingSubgraphU Γ' T₂
    have hV₂_comp : IsCompact V₂ := (hUT₁_comp.union hbd_comp).union hUT₂_comp
    have hV₂_conn : IsConnected V₂ :=
      IsConnected.union ⟨p_a₂, Or.inr hp_a₂_bd, hp_a₂_T₂⟩
        (IsConnected.union ⟨p_a₁, hp_a₁_T₁, hp_a₁_bd⟩ hUT₁_conn hbd_conn) hUT₂_conn
    have hV₁_sub : V₁ ⊆ (interior Δ₀')ᶜ :=
      fun p hp => (hU'_sub (graphDrawingSubgraphU_subset_U' Γ' Q hp)).2
    have hbd_sub_compl : subBd Δ ⊆ (interior Δ₀')ᶜ := by
      intro p hp hp_int₀
      have hp_int_Δ : p ∈ interior Δ := interior_mono hΔ₀'_sub hp_int₀
      rw [subBd_eq_diff_interior_of_isClosed (isClosed_of_isClosedDisc hΔ)] at hp
      exact hp.2 hp_int_Δ
    have hV₂_sub : V₂ ⊆ (interior Δ₀')ᶜ :=
      union_subset (union_subset
        (fun p hp => (hU'_sub (graphDrawingSubgraphU_subset_U' Γ' T₁ hp)).2)
        hbd_sub_compl)
        (fun p hp => (hU'_sub (graphDrawingSubgraphU_subset_U' Γ' T₂ hp)).2)
    obtain ⟨p, hp₁, hp₂⟩ := nonempty_inter_of_crosses_on_inner_bd hΔ₀'_disc hφ₀' hcr
      ⟨hxG, rfl⟩ ⟨hyG, rfl⟩ ⟨hz₁G, rfl⟩ ⟨hz₂G, rfl⟩
      hUQ_comp hV₂_comp hUQ_conn hV₂_conn hV₁_sub hV₂_sub
      (Or.inl (mem_iUnion₂.mpr ⟨x, hQ.left_mem, hxG, rfl⟩))
      (Or.inl (mem_iUnion₂.mpr ⟨y, hQ.right_mem, hyG, rfl⟩))
      (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨z₁, hT₁.right_mem, hz₁G, rfl⟩))))
      (Or.inr (Or.inl (mem_iUnion₂.mpr ⟨z₂, hT₂.right_mem, hz₂G, rfl⟩)))
    rcases hp₂ with (hpT₁ | hp_bd) | hpT₂
    · obtain ⟨u, huQ, huT₁⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ' hQ.le hT₁.le ⟨p, hp₁, hpT₁⟩
      exact disjoint_left.mp hdisj₁ huQ huT₁
    · have hp_U : p ∈ Γ'.drawing.U := graphDrawingSubgraphU_subset_U' Γ' Q hp₁
      have hp_inter : p ∈ Γ'.drawing.U ∩ subBd Δ := ⟨hp_U, hp_bd⟩
      rw [hU'_inter_bd, mem_iUnion₂] at hp_inter
      rcases hp_inter with ⟨v, hv_Ω', hp_v⟩
      rw [N.Ω.restrict_bar hY_bar] at hv_Ω'
      have hv_V : p ∈ graphDrawingSubgraphU Γ' (section9SingleVertex N.G v) := by
        left; rw [mem_iUnion₂]; exact ⟨v, by simp [section9SingleVertex], hp_v⟩
      obtain ⟨u, huQ, huv⟩ := nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ'
        hQ.le (section9SingleVertex_le (hbar'G (by rw [N.Ω.restrict_bar hY_bar]; exact hv_Ω')))
        ⟨p, hp₁, hv_V⟩
      rw [vertexSet_section9SingleVertex, mem_singleton_iff] at huv
      subst u
      rcases hv_Ω' with rfl | rfl
      · exact disjoint_left.mp hdisj₁ huQ hT₁.left_mem
      · exact disjoint_left.mp hdisj₂ huQ hT₂.left_mem
    · obtain ⟨u, huQ, huT₂⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ' hQ.le hT₂.le ⟨p, hp₁, hpT₂⟩
      exact disjoint_left.mp hdisj₂ huQ huT₂

/-- If `Ω₀.IsClockwise3 z₁ z₃ z₂` and `Ω₀.IsClockwise3 z₁ z₃ z₄`, there is a compact connected arc
`K₁ ⊆ subBd Δ₀` containing `q₁` and `q₃` and avoiding `q₂` and `q₄`. -/
theorem exists_arc_in_subBd_avoiding_pair {G : Graph α β}
    {Γ : GraphDrawing G EuclideanPlane} {Ω₀ : CyclicPerm α} {Δ₀ : Set EuclideanPlane}
    {φ₀ : Circle ≃ₜ subBd Δ₀} (hagrees₀ : DrawingAgreesWithOArcHomeo Γ Ω₀ (subBd Δ₀) φ₀)
    {z₁ z₃ z₂ z₄ : α}
    (hclw₂ : Ω₀.IsClockwise3 z₁ z₃ z₂) (hclw₄ : Ω₀.IsClockwise3 z₁ z₃ z₄)
    {q₁ q₃ q₂ q₄ : EuclideanPlane}
    (hq₁ : q₁ ∈ graphDrawingVertexSet Γ z₁)
    (hq₃ : q₃ ∈ graphDrawingVertexSet Γ z₃)
    (hq₂ : q₂ ∈ graphDrawingVertexSet Γ z₂)
    (hq₄ : q₄ ∈ graphDrawingVertexSet Γ z₄) :
    ∃ K₁ : Set EuclideanPlane,
      IsCompact K₁ ∧ IsConnected K₁ ∧ q₁ ∈ K₁ ∧ q₃ ∈ K₁ ∧ K₁ ⊆ subBd Δ₀ ∧
      q₂ ∉ K₁ ∧ q₄ ∉ K₁ := by
  obtain ⟨t₁, t₃, t₂, ht13, ht32, ht21, hφ₁, hφ₃, _⟩ := hagrees₀.2 z₁ z₃ z₂ hclw₂
  let f : ℝ → EuclideanPlane := fun t => (φ₀ (Circle.exp t)).val
  have hf_cont : Continuous f :=
    continuous_subtypeVal.comp (φ₀.continuous.comp Circle.exp.continuous)
  let K₁ : Set EuclideanPlane := f '' Icc t₁ t₃
  have h_not_mem : ∀ {u : α} {q_u : EuclideanPlane},
      Ω₀.IsClockwise3 z₁ z₃ u → q_u ∈ graphDrawingVertexSet Γ u → q_u ∉ K₁ := by
    rintro u q_u hclw_u hq_u ⟨t, ⟨ht₁, ht₃⟩, ht_eq⟩
    have hφ_t : (φ₀ (Circle.exp t)).val ∈ graphDrawingVertexSet Γ u := by
      change f t ∈ _; rw [ht_eq]; exact hq_u
    by_cases h_eq : t = t₁
    · subst h_eq
      have hzu : z₁ = u := graphDrawingVertexSet_inj Γ hφ₁ hφ_t
      exact (Ω₀.isClockwise3_iff.mp hclw_u).2.1 hzu
    · have ht1_lt : t₁ < t := lt_of_le_of_ne ht₁ (Ne.symm h_eq)
      have ht_2pi : t < t₁ + 2 * Real.pi := lt_of_le_of_lt ht₃ (ht32.trans ht21)
      have ht3_2pi : t₃ < t₁ + 2 * Real.pi := ht32.trans ht21
      have hlt_ang := angleDiff_lt_of_isClockwise3 hagrees₀ hclw_u hφ₁ hφ₃ hφ_t
      rw [angleDiff_exp_of_lt ht13 ht3_2pi, angleDiff_exp_of_lt ht1_lt ht_2pi] at hlt_ang
      linarith
  refine ⟨K₁, isCompact_Icc.image hf_cont,
    (isConnected_Icc ht13.le).image f hf_cont.continuousOn,
    ⟨t₁, left_mem_Icc.mpr ht13.le, hφ₁.2.symm.trans hq₁.2⟩,
    ⟨t₃, right_mem_Icc.mpr ht13.le, hφ₃.2.symm.trans hq₃.2⟩,
    by rintro _ ⟨t, _, rfl⟩; exact (φ₀ (Circle.exp t)).property,
    h_not_mem hclw₂ hq₂, h_not_mem hclw₄ hq₄⟩

/-- If `T₁, T₂, T₃, T₄ ≤ N.G` are pairwise vertex-disjoint paths from `a₁, a₂, a₃, a₄ ∈ N.Ω.bar`
to `z₁, z₂, z₃, z₄ ∈ N.Ω₀.bar`, then `N.Ω₀.Crosses z₁ z₂ z₃ z₄` implies
`¬ N.Ω.Crosses a₁ a₃ a₂ a₄`. -/
theorem not_crosses_outer_of_crosses_inner_swap {N : Neighborhood α β} (hrural : N.IsRural)
    {T₁ T₂ T₃ T₄ : Graph α β} {a₁ a₂ a₃ a₄ z₁ z₂ z₃ z₄ : α}
    (hT₁ : IsGraphPathWithEnds N.G T₁ a₁ z₁) (ha₁ : a₁ ∈ N.Ω.bar) (hz₁ : z₁ ∈ N.Ω₀.bar)
    (hT₂ : IsGraphPathWithEnds N.G T₂ a₂ z₂) (ha₂ : a₂ ∈ N.Ω.bar) (hz₂ : z₂ ∈ N.Ω₀.bar)
    (hT₃ : IsGraphPathWithEnds N.G T₃ a₃ z₃) (ha₃ : a₃ ∈ N.Ω.bar) (hz₃ : z₃ ∈ N.Ω₀.bar)
    (hT₄ : IsGraphPathWithEnds N.G T₄ a₄ z₄) (ha₄ : a₄ ∈ N.Ω.bar) (hz₄ : z₄ ∈ N.Ω₀.bar)
    (hd12 : Disjoint V(T₁) V(T₂)) (hd14 : Disjoint V(T₁) V(T₄))
    (hd32 : Disjoint V(T₃) V(T₂)) (hd34 : Disjoint V(T₃) V(T₄))
    (hcr₀ : N.Ω₀.Crosses z₁ z₂ z₃ z₄) :
    ¬ N.Ω.Crosses a₁ a₃ a₂ a₄ := by
  intro hcr
  obtain ⟨Γ, Δ, Δ₀, hΔ, hΔ₀_sub, hU_sub, hbd, hbd₀, ⟨φ, _, hφ⟩, hinner⟩ := hrural
  rcases hinner with ⟨_, hΩ₀_emp⟩ | ⟨hΔ₀_disc, φ₀, _, hφ₀⟩
  · exact notMem_empty z₁ (hΩ₀_emp ▸ hz₁)
  · have ha₁G : a₁ ∈ V(N.G) := N.bar_subset ha₁
    have ha₂G : a₂ ∈ V(N.G) := N.bar_subset ha₂
    have ha₃G : a₃ ∈ V(N.G) := N.bar_subset ha₃
    have ha₄G : a₄ ∈ V(N.G) := N.bar_subset ha₄
    have hz₁G : z₁ ∈ V(N.G) := N.bar₀_subset hz₁
    have hz₂G : z₂ ∈ V(N.G) := N.bar₀_subset hz₂
    have hz₃G : z₃ ∈ V(N.G) := N.bar₀_subset hz₃
    have hz₄G : z₄ ∈ V(N.G) := N.bar₀_subset hz₄
    let p₁ := (Γ.iso.vertexEquiv ⟨a₁, ha₁G⟩).val
    let p₂ := (Γ.iso.vertexEquiv ⟨a₂, ha₂G⟩).val
    let p₃ := (Γ.iso.vertexEquiv ⟨a₃, ha₃G⟩).val
    let p₄ := (Γ.iso.vertexEquiv ⟨a₄, ha₄G⟩).val
    let q₁ := (Γ.iso.vertexEquiv ⟨z₁, hz₁G⟩).val
    let q₂ := (Γ.iso.vertexEquiv ⟨z₂, hz₂G⟩).val
    let q₃ := (Γ.iso.vertexEquiv ⟨z₃, hz₃G⟩).val
    let q₄ := (Γ.iso.vertexEquiv ⟨z₄, hz₄G⟩).val
    have hq₁_v : q₁ ∈ graphDrawingVertexSet Γ z₁ := ⟨hz₁G, rfl⟩
    have hq₂_v : q₂ ∈ graphDrawingVertexSet Γ z₂ := ⟨hz₂G, rfl⟩
    have hq₃_v : q₃ ∈ graphDrawingVertexSet Γ z₃ := ⟨hz₃G, rfl⟩
    have hq₄_v : q₄ ∈ graphDrawingVertexSet Γ z₄ := ⟨hz₄G, rfl⟩
    have hex_K₁ : ∃ K₁ : Set EuclideanPlane,
        IsCompact K₁ ∧ IsConnected K₁ ∧ q₁ ∈ K₁ ∧ q₃ ∈ K₁ ∧ K₁ ⊆ subBd Δ₀ ∧
        q₂ ∉ K₁ ∧ q₄ ∉ K₁ := by
      rcases N.Ω₀.crosses_iff_interval.mp hcr₀ with ⟨h132, h241⟩ | ⟨h142, h231⟩
      · have hc4 := N.Ω₀.isClockwise4_iff_interval.mpr ⟨h132, h241⟩
        have h134 : N.Ω₀.IsClockwise3 z₁ z₃ z₄ :=
          N.Ω₀.isClockwise3_rotate
            (N.Ω₀.isClockwise4_iff_interval.mp
              (N.Ω₀.isClockwise4_rotate (N.Ω₀.isClockwise4_rotate
                  (N.Ω₀.isClockwise4_rotate hc4)))).1.2
        exact exists_arc_in_subBd_avoiding_pair hφ₀ h132.2 h134 hq₁_v hq₃_v hq₂_v hq₄_v
      · have hc4 := N.Ω₀.isClockwise4_iff_interval.mpr ⟨h142, h231⟩
        have h312 : N.Ω₀.IsClockwise3 z₃ z₁ z₂ := N.Ω₀.isClockwise3_rotate h231.2
        have h314 : N.Ω₀.IsClockwise3 z₃ z₁ z₄ :=
          (N.Ω₀.isClockwise4_iff_interval.mp (N.Ω₀.isClockwise4_rotate hc4)).2.2
        obtain ⟨K₁, hcomp, hconn, hq₃_K₁, hq₁_K₁, hsub, hq₂_not, hq₄_not⟩ :=
          exists_arc_in_subBd_avoiding_pair hφ₀ h312 h314 hq₃_v hq₁_v hq₂_v hq₄_v
        exact ⟨K₁, hcomp, hconn, hq₁_K₁, hq₃_K₁, hsub, hq₂_not, hq₄_not⟩
    obtain ⟨R₁, hR₁_comp, hR₁_conn, hq₁_R₁, hq₃_R₁, hR₁_bd₀, hq₂_not_R₁, hq₄_not_R₁⟩ := hex_K₁
    have hbd₀_eq : subBd Δ₀ = discBd Δ₀ := subBd_eq_discBd_plane hΔ₀_disc
    have hbd₀_sub : subBd Δ₀ ⊆ Δ₀ := hbd₀_eq ▸ Surface.discBd_subset Δ₀
    have hq₁_bd₀ : q₁ ∈ subBd Δ₀ := (hbd₀ z₁ hz₁G).mpr hz₁ hq₁_v
    have hq₂_bd₀ : q₂ ∈ subBd Δ₀ := (hbd₀ z₂ hz₂G).mpr hz₂ hq₂_v
    have hq₃_bd₀ : q₃ ∈ subBd Δ₀ := (hbd₀ z₃ hz₃G).mpr hz₃ hq₃_v
    have hq₄_bd₀ : q₄ ∈ subBd Δ₀ := (hbd₀ z₄ hz₄G).mpr hz₄ hq₄_v
    obtain ⟨R₀, hR₀_comp, hR₀_conn, hq₂_R₀, hq₄_R₀, hR₀_Δ₀, hR₀_int⟩ :=
      exists_compact_connected_in_disc_avoiding_bd hΔ₀_disc (hbd₀_sub hq₂_bd₀) (hbd₀_sub hq₄_bd₀)
    let F : Set EuclideanPlane := {q₁, q₃, q₂, q₄}
    have hF_closed : IsClosed F :=
      (Finite.insert _ (Finite.insert _ (Finite.insert _ (finite_singleton _)))).isClosed
    have hF_sub : F ⊆ discBd Δ₀ := by
      rw [← hbd₀_eq]; rintro x (rfl | rfl | rfl | rfl) <;> assumption
    obtain ⟨Ψ, _, hΨ_cont, _, _, hΨ_inj, hΨ_sub, hΨ_fix, hΨ_int⟩ :=
      exists_disc_shrink_map hΔ₀_disc hF_closed hF_sub
    have hR₁_Δ₀ : R₁ ⊆ Δ₀ := hR₁_bd₀.trans hbd₀_sub
    let K₁ := Ψ '' R₁
    let K₀ := Ψ '' R₀
    have hK₁_comp : IsCompact K₁ := hR₁_comp.image_of_continuousOn (hΨ_cont.mono hR₁_Δ₀)
    have hK₀_comp : IsCompact K₀ := hR₀_comp.image_of_continuousOn (hΨ_cont.mono hR₀_Δ₀)
    have hK₁_conn : IsConnected K₁ := hR₁_conn.image Ψ (hΨ_cont.mono hR₁_Δ₀)
    have hK₀_conn : IsConnected K₀ := hR₀_conn.image Ψ (hΨ_cont.mono hR₀_Δ₀)
    have hq₁_K₁ : q₁ ∈ K₁ := ⟨q₁, hq₁_R₁, hΨ_fix q₁ (by simp [F])⟩
    have hq₃_K₁ : q₃ ∈ K₁ := ⟨q₃, hq₃_R₁, hΨ_fix q₃ (by simp [F])⟩
    have hq₂_K₀ : q₂ ∈ K₀ := ⟨q₂, hq₂_R₀, hΨ_fix q₂ (by simp [F])⟩
    have hq₄_K₀ : q₄ ∈ K₀ := ⟨q₄, hq₄_R₀, hΨ_fix q₄ (by simp [F])⟩
    have hK₁_Δ₀ : K₁ ⊆ Δ₀ := (image_mono hR₁_Δ₀).trans hΨ_sub
    have hK₀_Δ₀ : K₀ ⊆ Δ₀ := (image_mono hR₀_Δ₀).trans hΨ_sub
    have hΔ₀_diff_bd : Δ₀ \ discBd Δ₀ = interior Δ₀ := by
      rw [← hbd₀_eq, subBd_eq_diff_interior_of_isClosed (isClosed_of_isClosedDisc hΔ₀_disc)]
      ext x; simp only [mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨hx, h⟩ => h hx, fun hx => ⟨interior_subset hx, fun _ => hx⟩⟩
    have hK₁_int : K₁ ⊆ {q₁, q₃} ∪ interior Δ₀ := by
      rintro _ ⟨y, hyR₁, rfl⟩
      by_cases hyF : y ∈ F
      · rcases hyF with rfl | rfl | rfl | rfl
        · left; left; exact hΨ_fix q₁ (by simp [F])
        · left; right; exact hΨ_fix q₃ (by simp [F])
        · exact (hq₂_not_R₁ hyR₁).elim
        · exact (hq₄_not_R₁ hyR₁).elim
      · right; rw [← hΔ₀_diff_bd]; exact hΨ_int y ⟨hR₁_Δ₀ hyR₁, hyF⟩
    have hK₀_int : K₀ ⊆ {q₂, q₄} ∪ interior Δ₀ := by
      rintro _ ⟨y, hyR₀, rfl⟩
      by_cases hyF : y ∈ F
      · rcases hyF with rfl | rfl | rfl | rfl
        · rcases hR₀_int hyR₀ with (h_eq | h_eq) | hy_int
          · rw [h_eq]; left; left; exact hΨ_fix q₂ (by simp [F])
          · rw [h_eq]; left; right; exact hΨ_fix q₄ (by simp [F])
          · exact ((subBd_eq_diff_interior_of_isClosed
              (isClosed_of_isClosedDisc hΔ₀_disc) ▸ hq₁_bd₀).2 hy_int).elim
        · rcases hR₀_int hyR₀ with (h_eq | h_eq) | hy_int
          · rw [h_eq]; left; left; exact hΨ_fix q₂ (by simp [F])
          · rw [h_eq]; left; right; exact hΨ_fix q₄ (by simp [F])
          · exact ((subBd_eq_diff_interior_of_isClosed
              (isClosed_of_isClosedDisc hΔ₀_disc) ▸ hq₃_bd₀).2 hy_int).elim
        · left; left; exact hΨ_fix q₂ (by simp [F])
        · left; right; exact hΨ_fix q₄ (by simp [F])
      · right; rw [← hΔ₀_diff_bd]; exact hΨ_int y ⟨hR₀_Δ₀ hyR₀, hyF⟩
    have hdisj_K₁K₀ : Disjoint K₁ K₀ := by
      rw [disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hy_eq⟩
      have hy12 : y₁ = y₂ := hΨ_inj (hR₁_Δ₀ hy₁) (hR₀_Δ₀ hy₂) hy_eq.symm
      subst hy12
      rcases hR₀_int hy₂ with (rfl | rfl) | hy_int
      · exact hq₂_not_R₁ hy₁
      · exact hq₄_not_R₁ hy₁
      · exact (subBd_eq_diff_interior_of_isClosed
          (isClosed_of_isClosedDisc hΔ₀_disc) ▸ hR₁_bd₀ hy₁).2 hy_int
    have hUT₁_Δ : graphDrawingSubgraphU Γ T₁ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ T₁).trans (hU_sub.trans sdiff_subset)
    have hUT₂_Δ : graphDrawingSubgraphU Γ T₂ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ T₂).trans (hU_sub.trans sdiff_subset)
    have hUT₃_Δ : graphDrawingSubgraphU Γ T₃ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ T₃).trans (hU_sub.trans sdiff_subset)
    have hUT₄_Δ : graphDrawingSubgraphU Γ T₄ ⊆ Δ :=
      (graphDrawingSubgraphU_subset_U' Γ T₄).trans (hU_sub.trans sdiff_subset)
    obtain ⟨hUT₁_comp, hUT₁_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hT₁ hUT₁_Δ
    obtain ⟨hUT₂_comp, hUT₂_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hT₂ hUT₂_Δ
    obtain ⟨hUT₃_comp, hUT₃_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hT₃ hUT₃_Δ
    obtain ⟨hUT₄_comp, hUT₄_conn, _, _⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hΔ hT₄ hUT₄_Δ
    have hq₁_T₁ : q₁ ∈ graphDrawingSubgraphU Γ T₁ :=
      Or.inl (mem_iUnion₂.mpr ⟨z₁, hT₁.right_mem, hz₁G, rfl⟩)
    have hq₂_T₂ : q₂ ∈ graphDrawingSubgraphU Γ T₂ :=
      Or.inl (mem_iUnion₂.mpr ⟨z₂, hT₂.right_mem, hz₂G, rfl⟩)
    have hq₃_T₃ : q₃ ∈ graphDrawingSubgraphU Γ T₃ :=
      Or.inl (mem_iUnion₂.mpr ⟨z₃, hT₃.right_mem, hz₃G, rfl⟩)
    have hq₄_T₄ : q₄ ∈ graphDrawingSubgraphU Γ T₄ :=
      Or.inl (mem_iUnion₂.mpr ⟨z₄, hT₄.right_mem, hz₄G, rfl⟩)
    let V₁ := (graphDrawingSubgraphU Γ T₁ ∪ K₁) ∪ graphDrawingSubgraphU Γ T₃
    let V₂ := (graphDrawingSubgraphU Γ T₂ ∪ K₀) ∪ graphDrawingSubgraphU Γ T₄
    have hV₁_comp : IsCompact V₁ := (hUT₁_comp.union hK₁_comp).union hUT₃_comp
    have hV₂_comp : IsCompact V₂ := (hUT₂_comp.union hK₀_comp).union hUT₄_comp
    have hV₁_conn : IsConnected V₁ :=
      IsConnected.union ⟨q₃, Or.inr hq₃_K₁, hq₃_T₃⟩
        (IsConnected.union ⟨q₁, hq₁_T₁, hq₁_K₁⟩ hUT₁_conn hK₁_conn) hUT₃_conn
    have hV₂_conn : IsConnected V₂ :=
      IsConnected.union ⟨q₄, Or.inr hq₄_K₀, hq₄_T₄⟩
        (IsConnected.union ⟨q₂, hq₂_T₂, hq₂_K₀⟩ hUT₂_conn hK₀_conn) hUT₄_conn
    have hV₁_Δ : V₁ ⊆ Δ :=
      union_subset (union_subset hUT₁_Δ (hK₁_Δ₀.trans hΔ₀_sub)) hUT₃_Δ
    have hV₂_Δ : V₂ ⊆ Δ :=
      union_subset (union_subset hUT₂_Δ (hK₀_Δ₀.trans hΔ₀_sub)) hUT₄_Δ
    have hp₁_V₁ : p₁ ∈ V₁ :=
      Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨a₁, hT₁.left_mem, ha₁G, rfl⟩)))
    have hp₃_V₁ : p₃ ∈ V₁ :=
      Or.inr (Or.inl (mem_iUnion₂.mpr ⟨a₃, hT₃.left_mem, ha₃G, rfl⟩))
    have hp₂_V₂ : p₂ ∈ V₂ :=
      Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨a₂, hT₂.left_mem, ha₂G, rfl⟩)))
    have hp₄_V₂ : p₄ ∈ V₂ :=
      Or.inr (Or.inl (mem_iUnion₂.mpr ⟨a₄, hT₄.left_mem, ha₄G, rfl⟩))
    have hcross_bd : PairsCrossOn (discBd Δ) p₁ p₃ p₂ p₄ := by
      rw [discBd_eq_subBd hΔ]
      exact pairsCrossOn_of_crosses hφ hcr ⟨ha₁G, rfl⟩ ⟨ha₃G, rfl⟩ ⟨ha₂G, rfl⟩ ⟨ha₄G, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := disc_crossing Δ V₁ V₂ p₁ p₃ p₂ p₄ hΔ hV₁_Δ hV₂_Δ
      hV₁_comp hV₂_comp hV₁_conn hV₂_conn hp₁_V₁ hp₃_V₁ hp₂_V₂ hp₄_V₂ hcross_bd
    have h_not_T_K₀ : ∀ {T : Graph α β}, T ≤ N.G →
        Disjoint V(T) V(T₂) → Disjoint V(T) V(T₄) →
        x ∈ graphDrawingSubgraphU Γ T → x ∈ K₀ → False := by
      intro T hTG hd2 hd4 hxT hxK₀
      rcases hK₀_int hxK₀ with (rfl | rfl) | hx_int₀
      · obtain ⟨u, huT, huT₂⟩ :=
          nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hTG hT₂.le ⟨q₂, hxT, hq₂_T₂⟩
        exact disjoint_left.mp hd2 huT huT₂
      · obtain ⟨u, huT, huT₄⟩ :=
          nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hTG hT₄.le ⟨q₄, hxT, hq₄_T₄⟩
        exact disjoint_left.mp hd4 huT huT₄
      · exact (hU_sub (graphDrawingSubgraphU_subset_U' Γ T hxT)).2 hx_int₀
    have h_not_K₁_T : ∀ {T : Graph α β}, T ≤ N.G →
        Disjoint V(T₁) V(T) → Disjoint V(T₃) V(T) →
        x ∈ K₁ → x ∈ graphDrawingSubgraphU Γ T → False := by
      intro T hTG hd1 hd3 hxK₁ hxT
      rcases hK₁_int hxK₁ with (rfl | rfl) | hx_int₀
      · obtain ⟨u, huT₁, huT⟩ :=
          nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hT₁.le hTG ⟨q₁, hq₁_T₁, hxT⟩
        exact disjoint_left.mp hd1 huT₁ huT
      · obtain ⟨u, huT₃, huT⟩ :=
          nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hT₃.le hTG ⟨q₃, hq₃_T₃, hxT⟩
        exact disjoint_left.mp hd3 huT₃ huT
      · exact (hU_sub (graphDrawingSubgraphU_subset_U' Γ T hxT)).2 hx_int₀
    rcases hx₁ with (hxT₁ | hxK₁) | hxT₃ <;> rcases hx₂ with (hxT₂ | hxK₀) | hxT₄
    · obtain ⟨u, hu₁, hu₂⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hT₁.le hT₂.le ⟨x, hxT₁, hxT₂⟩
      exact disjoint_left.mp hd12 hu₁ hu₂
    · exact h_not_T_K₀ hT₁.le hd12 hd14 hxT₁ hxK₀
    · obtain ⟨u, hu₁, hu₄⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hT₁.le hT₄.le ⟨x, hxT₁, hxT₄⟩
      exact disjoint_left.mp hd14 hu₁ hu₄
    · exact h_not_K₁_T hT₂.le hd12 hd32 hxK₁ hxT₂
    · exact disjoint_left.mp hdisj_K₁K₀ hxK₁ hxK₀
    · exact h_not_K₁_T hT₄.le hd14 hd34 hxK₁ hxT₄
    · obtain ⟨u, hu₃, hu₂⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hT₃.le hT₂.le ⟨x, hxT₃, hxT₂⟩
      exact disjoint_left.mp hd32 hu₃ hu₂
    · exact h_not_T_K₀ hT₃.le hd32 hd34 hxT₃ hxK₀
    · obtain ⟨u, hu₃, hu₄⟩ :=
        nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hT₃.le hT₄.le ⟨x, hxT₃, hxT₄⟩
      exact disjoint_left.mp hd34 hu₃ hu₄

/-- Four pairwise vertex-disjoint paths `T₁, T₂, T₃, T₄ ≤ N.G` from `a₁, a₂, a₃, a₄ ∈ N.Ω.bar` to
`z₁, z₂, z₃, z₄ ∈ N.Ω₀.bar` preserve and reflect crossing of opposite pairs:
`N.Ω.Crosses a₁ a₃ a₂ a₄ ↔ N.Ω₀.Crosses z₁ z₃ z₂ z₄`. -/
theorem crosses_outer_iff_crosses_inner_of_disjoint_paths {N : Neighborhood α β}
    (hrural : N.IsRural)
    {T₁ T₂ T₃ T₄ : Graph α β} {a₁ a₂ a₃ a₄ z₁ z₂ z₃ z₄ : α}
    (hT₁ : IsGraphPathWithEnds N.G T₁ a₁ z₁) (ha₁ : a₁ ∈ N.Ω.bar) (hz₁ : z₁ ∈ N.Ω₀.bar)
    (hT₂ : IsGraphPathWithEnds N.G T₂ a₂ z₂) (ha₂ : a₂ ∈ N.Ω.bar) (hz₂ : z₂ ∈ N.Ω₀.bar)
    (hT₃ : IsGraphPathWithEnds N.G T₃ a₃ z₃) (ha₃ : a₃ ∈ N.Ω.bar) (hz₃ : z₃ ∈ N.Ω₀.bar)
    (hT₄ : IsGraphPathWithEnds N.G T₄ a₄ z₄) (ha₄ : a₄ ∈ N.Ω.bar) (hz₄ : z₄ ∈ N.Ω₀.bar)
    (hd12 : Disjoint V(T₁) V(T₂)) (hd13 : Disjoint V(T₁) V(T₃)) (hd14 : Disjoint V(T₁) V(T₄))
    (hd23 : Disjoint V(T₂) V(T₃)) (hd24 : Disjoint V(T₂) V(T₄)) (hd34 : Disjoint V(T₃) V(T₄)) :
    N.Ω.Crosses a₁ a₃ a₂ a₄ ↔ N.Ω₀.Crosses z₁ z₃ z₂ z₄ := by
  have ha12 : a₁ ≠ a₂ := fun h => disjoint_left.mp hd12 hT₁.left_mem (h ▸ hT₂.left_mem)
  have ha13 : a₁ ≠ a₃ := fun h => disjoint_left.mp hd13 hT₁.left_mem (h ▸ hT₃.left_mem)
  have ha14 : a₁ ≠ a₄ := fun h => disjoint_left.mp hd14 hT₁.left_mem (h ▸ hT₄.left_mem)
  have ha23 : a₂ ≠ a₃ := fun h => disjoint_left.mp hd23 hT₂.left_mem (h ▸ hT₃.left_mem)
  have ha24 : a₂ ≠ a₄ := fun h => disjoint_left.mp hd24 hT₂.left_mem (h ▸ hT₄.left_mem)
  have ha34 : a₃ ≠ a₄ := fun h => disjoint_left.mp hd34 hT₃.left_mem (h ▸ hT₄.left_mem)
  have hz12 : z₁ ≠ z₂ := fun h => disjoint_left.mp hd12 hT₁.right_mem (h ▸ hT₂.right_mem)
  have hz13 : z₁ ≠ z₃ := fun h => disjoint_left.mp hd13 hT₁.right_mem (h ▸ hT₃.right_mem)
  have hz14 : z₁ ≠ z₄ := fun h => disjoint_left.mp hd14 hT₁.right_mem (h ▸ hT₄.right_mem)
  have hz23 : z₂ ≠ z₃ := fun h => disjoint_left.mp hd23 hT₂.right_mem (h ▸ hT₃.right_mem)
  have hz24 : z₂ ≠ z₄ := fun h => disjoint_left.mp hd24 hT₂.right_mem (h ▸ hT₄.right_mem)
  have hz34 : z₃ ≠ z₄ := fun h => disjoint_left.mp hd34 hT₃.right_mem (h ▸ hT₄.right_mem)
  refine ⟨fun hcr => ?_, fun hcr₀ => ?_⟩
  · rcases N.Ω₀.crosses_of_four_distinct hz₁ hz₂ hz₃ hz₄ hz12 hz13 hz14 hz23 hz24 hz34 with
      h14 | h12 | h13
    · exfalso
      exact not_crosses_outer_of_crosses_inner_swap hrural
        hT₁ ha₁ hz₁ hT₄ ha₄ hz₄ hT₃ ha₃ hz₃ hT₂ ha₂ hz₂
        hd14 hd12 hd34 hd23.symm h14.swap_right hcr.swap_right
    · exfalso
      exact not_crosses_outer_of_crosses_inner_swap hrural
        hT₁ ha₁ hz₁ hT₂ ha₂ hz₂ hT₃ ha₃ hz₃ hT₄ ha₄ hz₄
        hd12 hd14 hd23.symm hd34 h12 hcr
    · exact h13
  · rcases N.Ω.crosses_of_four_distinct ha₁ ha₂ ha₃ ha₄ ha12 ha13 ha14 ha23 ha24 ha34 with
      h14 | h12 | h13
    · exfalso
      exact not_crosses_outer_of_crosses_inner_swap hrural
        hT₁ ha₁ hz₁ hT₃ ha₃ hz₃ hT₄ ha₄ hz₄ hT₂ ha₂ hz₂
        hd13 hd12 hd34.symm hd24.symm hcr₀.swap_right h14.swap_right
    · exfalso
      exact not_crosses_outer_of_crosses_inner_swap hrural
        hT₁ ha₁ hz₁ hT₃ ha₃ hz₃ hT₂ ha₂ hz₂ hT₄ ha₄ hz₄
        hd13 hd14 hd23 hd24 hcr₀ h12
    · exact h13

/-- **Graph Minors IX, (9.1), Claim (4)** (page 62):
"For any $P \in \mathscr{P}$, at most one internal vertex of $P$ is in $\bar{\Omega}_1$, and the
subpaths of $P$ from such a vertex to the ends of $P$ both have an edge in $E(G)$." -/
theorem lemma_9_1_claim_4
    {S : Society α β} {p : ℕ}
    {N : Neighborhood α β} {S_comp : Society α β} {P_set : Set (Graph α β)}
    (hmin : IsMinSection9Config S p N S_comp P_set) {P : Graph α β} (hP_in : P ∈ P_set) :
    (pathInternalVerts S_comp.G P ∩ N.Ω.bar).Subsingleton ∧
      ∀ c ∈ pathInternalVerts S_comp.G P ∩ N.Ω.bar,
        ∀ {a b : α} {Q : Graph α β}, S_comp.IsOmegaPathWithEnds P a b → Q ≤ P →
          (IsGraphPathWithEnds P Q c a ∨ IsGraphPathWithEnds P Q c b) →
          (E(Q) ∩ E(S.G)).Nonempty := by
  have hbar_eq : N.Ω.bar = S_comp.Ω.bar := by rw [hmin.1.1.2.1]
  rw [hbar_eq]
  obtain ⟨hsub, hnonsep⟩ := lemma_9_1_claim_4_nonSeparating hmin hP_in
  refine ⟨hsub, fun c hc {a b Q} hP_ends hQP hQ_or => ?_⟩
  have hQ_ns : S_comp.IsNonSeparatingOmegaPath Q := (hnonsep c hc).2 hP_ends hQP hQ_or
  have hQ_not_le : ¬ Q ≤ N.G :=
    fun hQ_N => (isSeparatingOmegaPath_of_isRural hmin.1.1 hmin.1.2.1 hQ_N hQ_ns.1).2 hQ_ns.2
  rcases hQ_or with hQ_ca | hQ_cb
  · exact nonempty_edgeSet_inter_of_not_le_right hmin.1.1 (hQ_ca.mono hP_ends.1.le)
      (fun h => hc.1.2 (h ▸ ⟨b, hP_ends.1⟩)) hQ_not_le
  · exact nonempty_edgeSet_inter_of_not_le_right hmin.1.1 (hQ_cb.mono hP_ends.1.le)
      (fun h => hc.1.2 (h ▸ ⟨a, hP_ends.1.symm⟩)) hQ_not_le

/-! ## Proof of Claim (5) and (9.1) (pages 62–63) -/

theorem IsGraphPathWithEnds.inc_left_unique {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) {e₁ e₂ : β}
    (he₁ : e₁ ∈ E(P)) (he₂ : e₂ ∈ E(P)) (hinc₁ : P.Inc e₁ a) (hinc₂ : P.Inc e₂ a) :
    e₁ = e₂ := by
  rcases hP with ⟨_, W, hW, _, hEP⟩
  rw [hEP, mem_ofPred_eq] at he₁ he₂
  exact unique_inc_first hW he₁ he₂ hinc₁ hinc₂

end PaperLib.GraphMinor.GM09
end
