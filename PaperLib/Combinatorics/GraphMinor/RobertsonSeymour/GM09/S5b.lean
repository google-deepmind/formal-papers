/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5bPart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Restriction
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S7
import Mathlib.Data.Set.Card

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5bPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
universe u v
variable {α : Type u} {β : Type v}
namespace Society
variable (S : Society α β)

/-- **Graph Minors IX, (5.5), Claim (3)** (page 55):
"Let $K$ be the maximal subgraph of $G_1 \setminus V(Q_{p+5})$ caught by $\bar{\Omega} - V(G_2)$...
(3) *$\bar{\Omega} \cap V(K \setminus V(Q_1))$ catches $K \setminus V(Q_1)$.*" -/
theorem lemma_5_5_claim_3 {p : ℕ} (hp2 : 2 ≤ p)
    {Q : Fin (p + 5) → Graph α β} {a b : Fin (p + 5) → α}
    (hinj_Q : Function.Injective Q)
    (htr_Q : S.IsTransaction (range Q))
    (hsep_Q : ∀ i : Fin (p + 5), S.IsSeparatingOmegaPath (Q i))
    (hno_int : ∀ i : Fin (p + 5), Disjoint (pathInternalVerts S.G (Q i)) S.Ω.bar)
    (hends_Q : ∀ i : Fin (p + 5), S.IsOmegaPathWithEnds (Q i) (a i) (b i))
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b))
    (hcatches : Catches (S.Ω.bar \ {a 0, b 0}) (deleteVertices S.G V(Q 0)))
    {G₁ G₂ : Graph α β} (hsep_G : IsGraphSeparation S.G G₁ G₂)
    (hinter_G : V(G₁) ∩ V(G₂) = V(Q ⟨p + 4, by omega⟩))
    (hint_G₁ : S.Ω.interval (a ⟨p + 4, by omega⟩) (b ⟨p + 4, by omega⟩) ⊆ V(G₁)) :
    Catches ((S.Ω.bar \ V(G₂)) \ {a 0, b 0})
      (deleteVertices (S.reachFromBarMinusGraph G₂) V(Q 0)) := by
  let K := S.reachFromBarMinusGraph G₂
  let K_del := deleteVertices K V(Q 0)
  let j₁ : Fin (p + 5) := ⟨1, by omega⟩
  let m_last : Fin (p + 5) := ⟨p + 4, by omega⟩
  have hj₁_pos : (0 : Fin (p + 5)) < j₁ := by change (0 : ℕ) < 1; omega
  have hj₁_lt_m : j₁ < m_last := by change 1 < p + 4; omega
  have h0_lt_m : (0 : Fin (p + 5)) < m_last := by change 0 < p + 4; omega
  have hdisj_Q : Pairwise (fun i j : Fin (p + 5) => Disjoint V(Q i) V(Q j)) := by
    rcases htr_Q with ⟨_, _, hfence_Q⟩
    intro i j hij
    exact hfence_Q.1.2 (mem_range_self i) (mem_range_self j) (fun h => hij (hinj_Q h))
  have hdisj_01 : Disjoint V(Q 0) V(Q j₁) := hdisj_Q (ne_of_lt hj₁_pos)
  have hdisj_1m : Disjoint V(Q j₁) V(Q m_last) := hdisj_Q (ne_of_lt hj₁_lt_m)
  obtain ⟨ha0_j1, hb0_j1, hsub_01, _, _⟩ := S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw hj₁_pos
  obtain ⟨ha1_m, hb1_m, hsub_1m, ham_b1a1, hbm_b1a1⟩ :=
    S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw hj₁_lt_m
  -- `Q j₁` is disjoint from `V(G₂)` and lies in `K_del`.
  have hdisj_Q1_G₂ : Disjoint V(Q j₁) V(G₂) :=
    S.disjoint_right_of_ends_in_interval_of_separating
      (hends_Q m_last) (hsep_Q m_last) (hends_Q m_last) (hno_int m_last)
      Subset.rfl (Or.inl rfl) hsep_G hinter_G hint_G₁
      (hends_Q j₁) hdisj_1m ha1_m hb1_m
  have ha1_not_G₂ : a j₁ ∉ V(G₂) :=
    disjoint_left.mp hdisj_Q1_G₂ (hends_Q j₁).1.left_mem
  have ha1_K : a j₁ ∈ S.reachFromBarMinusSet G₂ :=
    S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨(hends_Q j₁).2.2.1, ha1_not_G₂⟩
  have hQ1_K : Q j₁ ≤ K :=
    S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds (hends_Q j₁).1 hdisj_Q1_G₂ ha1_K
  have hQ1_Kdel : Q j₁ ≤ K_del := le_deleteVertices hQ1_K hdisj_01.symm
  have ha1_not_ab0 : a j₁ ∉ ({a 0, b 0} : Set α) := by
    rintro (h | h)
    · exact disjoint_left.mp hdisj_01 (h ▸ (hends_Q 0).1.left_mem) (hends_Q j₁).1.left_mem
    · exact disjoint_left.mp hdisj_01 (h ▸ (hends_Q 0).1.right_mem) (hends_Q j₁).1.left_mem
  have ha1_target : a j₁ ∈ (S.Ω.bar \ V(G₂)) \ {a 0, b 0} :=
    ⟨⟨(hends_Q j₁).2.2.1, ha1_not_G₂⟩, ha1_not_ab0⟩
  have ha1_Kdel : a j₁ ∈ V(K_del) := hQ1_Kdel.vertexSet_mono (hends_Q j₁).1.left_mem
  refine ⟨fun z hz => ⟨S.bar_diff_subset_reachFromBarMinusSet G₂ hz.1,
    (hcatches.1 ⟨hz.1.1, hz.2⟩).2⟩, fun C hC => ?_⟩
  obtain ⟨v₀, hv₀_C⟩ := hC.2.1.1
  have hC_eq : C = reachableComponent K_del v₀ := isGraphComponent_eq_reachableComponent hC hv₀_C
  have hv₀_Kdel : v₀ ∈ V(K_del) := hC.1.vertexSet_mono hv₀_C
  have hv₀_K : v₀ ∈ S.reachFromBarMinusSet G₂ := hv₀_Kdel.1
  have hv₀_not_Q0 : v₀ ∉ V(Q 0) := hv₀_Kdel.2
  have hv₀_G' : v₀ ∈ V(deleteVertices S.G V(G₂)) := hv₀_K.1
  have hv₀_G : v₀ ∈ V(S.G) := hv₀_G'.1
  have hv₀_not_G₂ : v₀ ∉ V(G₂) := hv₀_G'.2
  have hv₀_G₁ : v₀ ∈ V(G₁) := (hsep_G.2.2.1.symm ▸ hv₀_G).resolve_right hv₀_not_G₂
  -- Helper: if `v₀` has a path `P_v` in `K_del` to some `u ∈ V(Q j₁)`, then `C` meets the target.
  have hreach_of_Q1 : ∀ {P_v : Graph α β} {u : α},
      IsGraphPathWithEnds K_del P_v v₀ u → u ∈ V(Q j₁) →
      (((S.Ω.bar \ V(G₂)) \ {a 0, b 0}) ∩ V(C)).Nonempty := by
    intro P_v u hPv hu_Q1
    rcases hPv with ⟨hPv_Kdel, W_vu, _, _, _⟩
    obtain ⟨W_vu', _, _⟩ := exists_walk_up_of_le hPv_Kdel W_vu
    obtain ⟨Q1_ua, hQ1_ua_le, hQ1_ua, _⟩ :=
      (hends_Q j₁).1.exists_subpath hu_Q1 (hends_Q j₁).1.left_mem
    rcases hQ1_ua with ⟨_, W_ua, _, _, _⟩
    obtain ⟨W_ua', _, _⟩ := exists_walk_up_of_le (hQ1_ua_le.trans hQ1_Kdel) W_ua
    refine ⟨a j₁, ha1_target, ?_⟩
    rw [hC_eq, vertexSet_reachableComponent]
    exact ⟨ha1_Kdel, ⟨W_vu'.append W_ua'⟩⟩
  -- Step 1: Extract a path `R` in `K` from `v₀` to `z₁ ∈ S.Ω.bar \ V(G₂)`.
  rcases hv₀_K with ⟨_, z₁, hz₁, ⟨W₁⟩⟩
  obtain ⟨R, hR_G', _, _⟩ := exists_isGraphPathWithEnds_of_walk W₁
  have hz₁_K : z₁ ∈ S.reachFromBarMinusSet G₂ := S.bar_diff_subset_reachFromBarMinusSet G₂ hz₁
  have hdisj_R_G₂ : Disjoint V(R) V(G₂) :=
    disjoint_left.mpr fun _ hx => (hR_G'.1.vertexSet_mono hx).2
  have hR_K : R ≤ K :=
    S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds
      (hR_G'.mono (deleteVertices_le S.G V(G₂))).symm hdisj_R_G₂ hz₁_K
  have hR_path_K : IsGraphPathWithEnds K R v₀ z₁ := hR_G'.of_le hR_K
  by_cases hdisj_R_Q0 : Disjoint V(R) V(Q 0)
  · have hR_Kdel : R ≤ K_del := le_deleteVertices hR_K hdisj_R_Q0
    rcases hR_path_K with ⟨_, W_R, _, _, _⟩
    obtain ⟨W_R', _, _⟩ := exists_walk_up_of_le hR_Kdel W_R
    have hz₁_not_Q0 : z₁ ∉ V(Q 0) := disjoint_left.mp hdisj_R_Q0 hR_G'.right_mem
    have hz₁_not_ab0 : z₁ ∉ ({a 0, b 0} : Set α) := by
      rintro (rfl | rfl)
      · exact hz₁_not_Q0 (hends_Q 0).1.left_mem
      · exact hz₁_not_Q0 (hends_Q 0).1.right_mem
    refine ⟨z₁, ⟨hz₁, hz₁_not_ab0⟩, ?_⟩
    rw [hC_eq, vertexSet_reachableComponent]
    exact ⟨⟨hz₁_K, hz₁_not_Q0⟩, ⟨W_R'⟩⟩
  · rw [not_disjoint_iff_nonempty_inter] at hdisj_R_Q0
    rcases hdisj_R_Q0 with ⟨x₀, hx₀_R, hx₀_Q0⟩
    obtain ⟨R₀, hR₀_R, _, hR₀_K⟩ := hR_path_K.exists_subpath hR_path_K.left_mem hx₀_R
    obtain ⟨v₀', hv₀'_eq, x₁, hx₁_01, R₁, hR₁_R₀, hR₁_ft⟩ :=
      hR₀_K.exists_isFromToPathWithEnds (X := {v₀}) (Y := V(Q 0) ∪ V(Q j₁)) rfl (Or.inl hx₀_Q0)
    rw [mem_singleton_iff] at hv₀'_eq
    subst v₀'
    by_cases hx₁_Q1 : x₁ ∈ V(Q j₁)
    · have hx₁_not_Q0 : x₁ ∉ V(Q 0) := disjoint_right.mp hdisj_01 hx₁_Q1
      have hdisj_R₁_Q0 : Disjoint V(R₁) V(Q 0) := by
        rw [disjoint_left]
        intro u hu_R₁ hu_Q0
        have hu_in : u ∈ V(R₁) ∩ (V(Q 0) ∪ V(Q j₁)) := ⟨hu_R₁, Or.inl hu_Q0⟩
        rw [hR₁_ft.2.2, mem_singleton_iff] at hu_in
        exact hx₁_not_Q0 (hu_in ▸ hu_Q0)
      have hR₁_Kdel : IsGraphPathWithEnds K_del R₁ v₀ x₁ :=
        hR₁_ft.1.of_le (le_deleteVertices hR₁_ft.1.1 hdisj_R₁_Q0)
      exact hreach_of_Q1 hR₁_Kdel hx₁_Q1
    · have hx₁_Q0 : x₁ ∈ V(Q 0) := hx₁_01.resolve_right hx₁_Q1
      have hdisj_R₁_Q1 : Disjoint V(R₁) V(Q j₁) := by
        rw [disjoint_left]
        intro u hu_R₁ hu_Q1
        have hu_in : u ∈ V(R₁) ∩ (V(Q 0) ∪ V(Q j₁)) := ⟨hu_R₁, Or.inr hu_Q1⟩
        rw [hR₁_ft.2.2, mem_singleton_iff] at hu_in
        exact hx₁_Q1 (hu_in ▸ hu_Q1)
      -- Step 2: Use `hcatches` on `deleteVertices S.G V(Q 0)` at `v₀`.
      have hv₀_G_no_Q0 : v₀ ∈ V(deleteVertices S.G V(Q 0)) := ⟨hv₀_G, hv₀_not_Q0⟩
      obtain ⟨C_G, hC_G, hv₀_CG⟩ := exists_graphComponent_of_mem hv₀_G_no_Q0
      obtain ⟨z₂, hz₂_bar_diff, hz₂_CG⟩ := hcatches.2 C_G hC_G
      rw [isGraphComponent_eq_reachableComponent hC_G hv₀_CG,
        vertexSet_reachableComponent] at hz₂_CG
      rcases hz₂_CG with ⟨_, ⟨W₂⟩⟩
      obtain ⟨M, hM_no_Q0, _, _⟩ := exists_isGraphPathWithEnds_of_walk W₂
      have hdisj_M_Q0 : Disjoint V(M) V(Q 0) :=
        disjoint_left.mpr fun _ hx => (hM_no_Q0.1.vertexSet_mono hx).2
      have hM_G : IsGraphPathWithEnds S.G M v₀ z₂ :=
        hM_no_Q0.mono (deleteVertices_le S.G V(Q 0))
      by_cases hdisj_M_G₂ : Disjoint V(M) V(G₂)
      · have hM_K : M ≤ K :=
          S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds hM_G hdisj_M_G₂ ⟨hv₀_G', z₁, hz₁, ⟨W₁⟩⟩
        have hM_Kdel : M ≤ K_del := le_deleteVertices hM_K hdisj_M_Q0
        rcases hM_G with ⟨_, W_M, _, _, _⟩
        obtain ⟨W_M', _, _⟩ := exists_walk_up_of_le hM_Kdel W_M
        have hz₂_not_G₂ : z₂ ∉ V(G₂) := disjoint_left.mp hdisj_M_G₂ hM_no_Q0.right_mem
        have hz₂_not_Q0 : z₂ ∉ V(Q 0) := disjoint_left.mp hdisj_M_Q0 hM_no_Q0.right_mem
        have hz₂_K : z₂ ∈ S.reachFromBarMinusSet G₂ :=
          S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨hz₂_bar_diff.1, hz₂_not_G₂⟩
        refine ⟨z₂, ⟨⟨hz₂_bar_diff.1, hz₂_not_G₂⟩, hz₂_bar_diff.2⟩, ?_⟩
        rw [hC_eq, vertexSet_reachableComponent]
        exact ⟨⟨hz₂_K, hz₂_not_Q0⟩, ⟨W_M'⟩⟩
      · rw [not_disjoint_iff_nonempty_inter] at hdisj_M_G₂
        rcases hdisj_M_G₂ with ⟨y₀, hy₀_M, hy₀_G₂⟩
        obtain ⟨M₀, hM₀_M, _, hM₀_G⟩ := hM_G.exists_subpath hM_G.left_mem hy₀_M
        obtain ⟨v₀'', hv₀''_eq, y₁, hy₁_G₂1, M₁, hM₁_M₀, hM₁_ft⟩ :=
          hM₀_G.exists_isFromToPathWithEnds (X := {v₀}) (Y := V(G₂) ∪ V(Q j₁)) rfl (Or.inl hy₀_G₂)
        rw [mem_singleton_iff] at hv₀''_eq
        subst v₀''
        have hM₁_M : M₁ ≤ M := hM₁_M₀.trans hM₀_M
        by_cases hy₁_Q1 : y₁ ∈ V(Q j₁)
        · have hy₁_not_G₂ : y₁ ∉ V(G₂) := disjoint_left.mp hdisj_Q1_G₂ hy₁_Q1
          have hdisj_M₁_G₂ : Disjoint V(M₁) V(G₂) := by
            rw [disjoint_left]
            intro u hu_M₁ hu_G₂
            have hu_in : u ∈ V(M₁) ∩ (V(G₂) ∪ V(Q j₁)) := ⟨hu_M₁, Or.inl hu_G₂⟩
            rw [hM₁_ft.2.2, mem_singleton_iff] at hu_in
            exact hy₁_not_G₂ (hu_in ▸ hu_G₂)
          have hM₁_K : M₁ ≤ K :=
            S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds hM₁_ft.1 hdisj_M₁_G₂
              ⟨hv₀_G', z₁, hz₁, ⟨W₁⟩⟩
          have hdisj_M₁_Q0 : Disjoint V(M₁) V(Q 0) :=
            hdisj_M_Q0.mono_left hM₁_M.vertexSet_mono
          have hM₁_Kdel : IsGraphPathWithEnds K_del M₁ v₀ y₁ :=
            hM₁_ft.1.of_le (le_deleteVertices hM₁_K hdisj_M₁_Q0)
          exact hreach_of_Q1 hM₁_Kdel hy₁_Q1
        · exfalso
          have hy₁_G₂ : y₁ ∈ V(G₂) := hy₁_G₂1.resolve_right hy₁_Q1
          have hdisj_M₁_Q1 : Disjoint V(M₁) V(Q j₁) := by
            rw [disjoint_left]
            intro u hu_M₁ hu_Q1
            have hu_in : u ∈ V(M₁) ∩ (V(G₂) ∪ V(Q j₁)) := ⟨hu_M₁, Or.inr hu_Q1⟩
            rw [hM₁_ft.2.2, mem_singleton_iff] at hu_in
            exact hy₁_Q1 (hu_in ▸ hu_Q1)
          obtain ⟨w, hw_M₁, hw_inter⟩ :=
            exists_mem_inter_of_isGraphPathWithEnds hsep_G hM₁_ft.1 hv₀_G₁ hy₁_G₂
          have hw_eq_y₁ : w = y₁ := by
            have hw_in : w ∈ V(M₁) ∩ (V(G₂) ∪ V(Q j₁)) := ⟨hw_M₁, Or.inl hw_inter.2⟩
            rwa [hM₁_ft.2.2, mem_singleton_iff] at hw_in
          have hy₁_Qm : y₁ ∈ V(Q m_last) := by
            rw [← hinter_G, ← hw_eq_y₁]; exact hw_inter
          -- Build a walk in `G_no_Q1 := deleteVertices S.G V(Q j₁)` from `a 0` to `a m_last`.
          let G_no_Q1 := deleteVertices S.G V(Q j₁)
          obtain ⟨Q0_ax, hQ0_ax_le, _, hQ0_ax_G⟩ :=
            (hends_Q 0).1.exists_subpath (hends_Q 0).1.left_mem hx₁_Q0
          have hQ0_ax_no : Q0_ax ≤ G_no_Q1 :=
            le_deleteVertices hQ0_ax_G.1 (hdisj_01.mono_left hQ0_ax_le.vertexSet_mono)
          rcases hQ0_ax_G with ⟨_, W_ax, _, _, _⟩
          obtain ⟨W_ax', _, _⟩ := exists_walk_up_of_le hQ0_ax_no W_ax
          have hR₁_no : R₁ ≤ G_no_Q1 :=
            le_deleteVertices (hR₁_ft.1.1.trans (S.reachFromBarMinusGraph_le G₂)) hdisj_R₁_Q1
          rcases (hR₁_ft.1.mono (S.reachFromBarMinusGraph_le G₂)).symm with ⟨_, W_xv, _, _, _⟩
          obtain ⟨W_xv', _, _⟩ := exists_walk_up_of_le hR₁_no W_xv
          have hM₁_no : M₁ ≤ G_no_Q1 := le_deleteVertices hM₁_ft.1.1 hdisj_M₁_Q1
          rcases hM₁_ft.1 with ⟨_, W_vy, _, _, _⟩
          obtain ⟨W_vy', _, _⟩ := exists_walk_up_of_le hM₁_no W_vy
          obtain ⟨Qm_ya, hQm_ya_le, _, hQm_ya_G⟩ :=
            (hends_Q m_last).1.exists_subpath hy₁_Qm (hends_Q m_last).1.left_mem
          have hQm_ya_no : Qm_ya ≤ G_no_Q1 :=
            le_deleteVertices hQm_ya_G.1 (hdisj_1m.symm.mono_left hQm_ya_le.vertexSet_mono)
          rcases hQm_ya_G with ⟨_, W_ya, _, _, _⟩
          obtain ⟨W_ya', _, _⟩ := exists_walk_up_of_le hQm_ya_no W_ya
          let W_cross := (W_ax'.append W_xv').append (W_vy'.append W_ya')
          obtain ⟨P_cross, hP_cross_no, _, _⟩ := exists_isGraphPathWithEnds_of_walk W_cross
          have hdisj_P_Q1 : Disjoint V(P_cross) V(Q j₁) :=
            disjoint_left.mpr fun _ hx => (hP_cross_no.1.vertexSet_mono hx).2
          have ha0_ne_am : a 0 ≠ a m_last := fun h =>
            disjoint_left.mp (S.Ω.disjoint_interval_swap (a j₁) (b j₁)) ha0_j1 (h ▸ ham_b1a1)
          have hP_cross_omega : S.IsOmegaPathWithEnds P_cross (a 0) (a m_last) :=
            ⟨hP_cross_no.mono (deleteVertices_le S.G V(Q j₁)), ha0_ne_am,
              (hends_Q 0).2.2.1, (hends_Q m_last).2.2.1⟩
          have hcr_PQ1 : S.Ω.Crosses (a 0) (a m_last) (a j₁) (b j₁) :=
            (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨ha0_j1, ham_b1a1⟩)).symm
          exact (hsep_Q j₁).2
            ⟨P_cross, hdisj_P_Q1, a 0, a m_last, a j₁, b j₁, hP_cross_omega, hends_Q j₁, hcr_PQ1⟩

/-- If `S₀.Ω` is a one-point extension of `S.Ω` by `r` in `(a₀, b₀)`, `S_K.Ω` is a restriction of
`S.Ω` to `X` containing `a₀, b₀`, and `S₀_K.Ω` is a one-point extension of `S_K.Ω` by `r` in
`(a₀, b₀)`, then any four vertices in `S₀_K.Ω.bar` that cross in `S₀.Ω` also cross in `S₀_K.Ω`. -/
private theorem crosses_of_extension_restriction {S₀ S_K S₀_K : Society α β} {X : Set α}
    {a₀ b₀ r s₁ t₁ s₂ t₂ : α}
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval a₀ b₀ = ∅)
    (hcw_arb : S₀.Ω.IsClockwise3 a₀ r b₀)
    (hrest_K : S.Ω.IsRestriction X S_K.Ω)
    (ha₀_K : a₀ ∈ S_K.Ω.bar) (hb₀_K : b₀ ∈ S_K.Ω.bar)
    (hbar₀_K : S₀_K.Ω.bar = S_K.Ω.bar ∪ {r})
    (hrest₀_K : S₀_K.Ω.IsRestriction S_K.Ω.bar S_K.Ω)
    (hab_empty_K : S_K.Ω.interval a₀ b₀ = ∅)
    (hcw_arb_K : S₀_K.Ω.IsClockwise3 a₀ r b₀)
    (hs₁ : s₁ ∈ S₀_K.Ω.bar) (ht₁ : t₁ ∈ S₀_K.Ω.bar)
    (hs₂ : s₂ ∈ S₀_K.Ω.bar) (ht₂ : t₂ ∈ S₀_K.Ω.bar)
    (hcr₀ : S₀.Ω.Crosses s₁ t₁ s₂ t₂) :
    S₀_K.Ω.Crosses s₁ t₁ s₂ t₂ := by
  obtain ⟨h₀_ab, h_a0r_empty, h_rb0_empty, _, _⟩ :=
    S.Ω.extension_intervals hbar₀ hrest₀ hab_empty hcw_arb
  obtain ⟨h₀K_ab, _, _, _, _⟩ :=
    S_K.Ω.extension_intervals hbar₀_K hrest₀_K hab_empty_K hcw_arb_K
  have hr_a0b0 : r ∈ S₀.Ω.interval a₀ b₀ := by rw [h₀_ab]; rfl
  have hr_a0b0_K : r ∈ S₀_K.Ω.interval a₀ b₀ := by rw [h₀K_ab]; rfl
  have hK_sub_S : S_K.Ω.bar ⊆ S.Ω.bar := hrest_K.1 ▸ inter_subset_left
  have hr_not_S : r ∉ S.Ω.bar := by
    intro hrS
    have hr_in : r ∈ S.Ω.interval a₀ b₀ := by
      rw [hrest₀.interval_eq (hK_sub_S ha₀_K) (hK_sub_S hb₀_K)]
      exact ⟨hr_a0b0, hrS⟩
    rw [hab_empty] at hr_in
    exact hr_in
  have hr_not_K : r ∉ S_K.Ω.bar := fun h => hr_not_S (hK_sub_S h)
  have h_bar_trans : ∀ {x y z : α},
      x ∈ S_K.Ω.bar → y ∈ S_K.Ω.bar → z ∈ S_K.Ω.bar →
      z ∈ S₀.Ω.interval x y → z ∈ S₀_K.Ω.interval x y := by
    intro x y z hx hy hz hz₀
    have hz_S : z ∈ S.Ω.interval x y := by
      rw [hrest₀.interval_eq (hK_sub_S hx) (hK_sub_S hy)]
      exact ⟨hz₀, hK_sub_S hz⟩
    have hz_K : z ∈ S_K.Ω.interval x y := by
      rw [hrest_K.interval_eq hx hy]
      exact ⟨hz_S, hz⟩
    have h_eq := hrest₀_K.interval_eq hx hy
    rw [h_eq] at hz_K
    exact hz_K.1
  have hr_a0v : ∀ {v : α}, v ∈ S_K.Ω.bar →
      r ∈ S₀.Ω.interval a₀ v → r ∈ S₀_K.Ω.interval a₀ v := by
    intro v hv hrv
    by_cases hvb : v = b₀
    · subst v; exact hr_a0b0_K
    · have hv_ne_r : v ≠ r := fun h => hr_not_K (h ▸ hv)
      have hr_ne_b0 : r ≠ b₀ := (S₀.Ω.isClockwise3_iff.mp hcw_arb).2.2.1
      have hv_0 : v ∈ S₀.Ω.bar := hbar₀ ▸ Or.inl (hK_sub_S hv)
      have hb0_0 : b₀ ∈ S₀.Ω.bar := hbar₀ ▸ Or.inl (hK_sub_S hb₀_K)
      have hr_0 : r ∈ S₀.Ω.bar := hbar₀ ▸ Or.inr rfl
      have hv_b0r : v ∈ S₀.Ω.interval b₀ r := by
        rcases S₀.Ω.mem_interval_or_interval_swap hr_0 hb0_0 hv_0 hr_ne_b0 hv_ne_r hvb with
          h1 | h2
        · rw [h_rb0_empty] at h1; exact h1.elim
        · exact h2
      have hb0_rv : b₀ ∈ S₀.Ω.interval r v := S₀.Ω.mem_interval_rotate_right hv_b0r
      have hb0_a0v : b₀ ∈ S₀.Ω.interval a₀ v :=
        S₀.Ω.interval_subset_interval_right hrv hb0_rv
      have hb0_a0v_K : b₀ ∈ S₀_K.Ω.interval a₀ v := h_bar_trans ha₀_K hv hb₀_K hb0_a0v
      exact S₀_K.Ω.interval_subset_interval_left hb0_a0v_K hr_a0b0_K
  have hr_uv : ∀ {u v : α}, u ∈ S_K.Ω.bar → v ∈ S_K.Ω.bar →
      r ∈ S₀.Ω.interval u v → r ∈ S₀_K.Ω.interval u v := by
    intro u v hu hv hruv
    by_cases hua : u = a₀
    · subst u; exact hr_a0v hv hruv
    · have hu_ne_r : u ≠ r := fun h => hr_not_K (h ▸ hu)
      have ha0_ne_r : a₀ ≠ r := (S₀.Ω.isClockwise3_iff.mp hcw_arb).1
      have hu_0 : u ∈ S₀.Ω.bar := hbar₀ ▸ Or.inl (hK_sub_S hu)
      have ha0_0 : a₀ ∈ S₀.Ω.bar := hbar₀ ▸ Or.inl (hK_sub_S ha₀_K)
      have hr_0 : r ∈ S₀.Ω.bar := hbar₀ ▸ Or.inr rfl
      have hu_ra0 : u ∈ S₀.Ω.interval r a₀ := by
        rcases S₀.Ω.mem_interval_or_interval_swap ha0_0 hr_0 hu_0 ha0_ne_r hua hu_ne_r with
          h1 | h2
        · rw [h_a0r_empty] at h1; exact h1.elim
        · exact h2
      have ha0_ur : a₀ ∈ S₀.Ω.interval u r := S₀.Ω.mem_interval_rotate_left hu_ra0
      have ha0_uv : a₀ ∈ S₀.Ω.interval u v := S₀.Ω.interval_subset_interval_left hruv ha0_ur
      have hr_a0u : r ∈ S₀.Ω.interval a₀ u := S₀.Ω.mem_interval_rotate_right hu_ra0
      have hr_not_ua0 : r ∉ S₀.Ω.interval u a₀ :=
        disjoint_left.mp (S₀.Ω.disjoint_interval_swap a₀ u) hr_a0u
      have hunion := S₀.Ω.interval_eq_union_of_mem ha0_uv
      have hr_a0v₀ : r ∈ S₀.Ω.interval a₀ v := by
        have hruv' : r ∈ S₀.Ω.interval u a₀ ∪ {a₀} ∪ S₀.Ω.interval a₀ v := hunion ▸ hruv
        rcases hruv' with (h1 | h2) | h3
        · exact (hr_not_ua0 h1).elim
        · exact (ha0_ne_r (mem_singleton_iff.mp h2).symm).elim
        · exact h3
      have ha0_uv_K : a₀ ∈ S₀_K.Ω.interval u v := h_bar_trans hu hv ha₀_K ha0_uv
      have hr_a0v_K : r ∈ S₀_K.Ω.interval a₀ v := hr_a0v hv hr_a0v₀
      exact S₀_K.Ω.interval_subset_interval_right ha0_uv_K hr_a0v_K
  have hz_uv : ∀ {u v z : α},
      u ∈ S₀_K.Ω.bar → v ∈ S₀_K.Ω.bar → z ∈ S₀_K.Ω.bar →
      z ∈ S₀.Ω.interval u v → z ∈ S₀_K.Ω.interval u v := by
    intro u v z hu hv hz hz₀
    have hc_iff := S₀.Ω.isClockwise3_iff.mp hz₀.2
    have huz : u ≠ z := hc_iff.1
    have huv : u ≠ v := hc_iff.2.1
    have hzv : z ≠ v := hc_iff.2.2.1
    rcases hbar₀_K ▸ hz with hzK | hzr
    · rcases hbar₀_K ▸ hu with huK | hur
      · rcases hbar₀_K ▸ hv with hvK | hvr
        · exact h_bar_trans huK hvK hzK hz₀
        · rw [mem_singleton_iff] at hvr; subst v
          exact S₀_K.Ω.mem_interval_rotate_right
            (hr_uv hzK huK (S₀.Ω.mem_interval_rotate_left hz₀))
      · rw [mem_singleton_iff] at hur; subst u
        have hvK : v ∈ S_K.Ω.bar := (hbar₀_K ▸ hv).resolve_right
            (fun h => huv (mem_singleton_iff.mp h).symm)
        exact S₀_K.Ω.mem_interval_rotate_left
          (hr_uv hvK hzK (S₀.Ω.mem_interval_rotate_right hz₀))
    · rw [mem_singleton_iff] at hzr; subst z
      have huK : u ∈ S_K.Ω.bar := (hbar₀_K ▸ hu).resolve_right
          (fun h => huz (mem_singleton_iff.mp h))
      have hvK : v ∈ S_K.Ω.bar := (hbar₀_K ▸ hv).resolve_right
          (fun h => hzv (mem_singleton_iff.mp h).symm)
      exact hr_uv huK hvK hz₀
  rcases S₀.Ω.crosses_iff_interval.mp hcr₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact S₀_K.Ω.crosses_iff_interval.mpr
      (Or.inl ⟨hz_uv hs₁ ht₁ hs₂ h1, hz_uv ht₁ hs₁ ht₂ h2⟩)
  · exact S₀_K.Ω.crosses_iff_interval.mpr
      (Or.inr ⟨hz_uv hs₁ ht₁ ht₂ h1, hz_uv ht₁ hs₁ hs₂ h2⟩)

/-- **Graph Minors IX, (5.5), Claim (2)** (pages 54–55):
"(2) *There is a cross in $(K, \Omega_0 \mid V(K))$.*" -/
theorem lemma_5_5_claim_2 {S₀ S_K S₀_K : Society α β} {p : ℕ}
    (hp2 : 2 ≤ p) (hp3 : p ≠ 3)
    {Q : Fin (p + 5) → Graph α β} {a b : Fin (p + 5) → α} {r : α}
    (hinj_Q : Function.Injective Q)
    (htr_Q : S.IsTransaction (range Q))
    (hsep_Q : ∀ i : Fin (p + 5), S.IsSeparatingOmegaPath (Q i))
    (hno_int : ∀ i : Fin (p + 5), Disjoint (pathInternalVerts S.G (Q i)) S.Ω.bar)
    (hends_Q : ∀ i : Fin (p + 5), S.IsOmegaPathWithEnds (Q i) (a i) (b i))
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b))
    (hab_empty : S.Ω.interval (a 0) (b 0) = ∅)
    (hr_Q0 : r ∈ V(Q 0) \ {a 0, b 0})
    {G₁ G₂ : Graph α β} (hsep_G : IsGraphSeparation S.G G₁ G₂)
    (hinter_G : V(G₁) ∩ V(G₂) = V(Q ⟨p + 4, by omega⟩))
    (hint_G₁ : S.Ω.interval (a ⟨p + 4, by omega⟩) (b ⟨p + 4, by omega⟩) ⊆ V(G₁))
    (hint_G₂ : S.Ω.interval (b ⟨p + 4, by omega⟩) (a ⟨p + 4, by omega⟩) ⊆ V(G₂))
    (hG₀ : S₀.G = S.G)
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hcw_arb : S₀.Ω.IsClockwise3 (a 0) r (b 0))
    (hex_cr₀ : ∃ P₀ : Set (Graph α β), S₀.IsCrookedTransaction P₀ ∧ p ≤ P₀.ncard)
    (hno_cr : ∀ P_set : Set (Graph α β), S.IsCrookedTransaction P_set → P_set.ncard ≠ p)
    (hGK : S_K.G = S.reachFromBarMinusGraph G₂)
    (hrest_K : S.Ω.IsRestriction V(S_K.G) S_K.Ω)
    (hG₀_K : S₀_K.G = S_K.G)
    (hbar₀_K : S₀_K.Ω.bar = S_K.Ω.bar ∪ {r})
    (hrest₀_K : S₀_K.Ω.IsRestriction S_K.Ω.bar S_K.Ω)
    (hcw_arb_K : S₀_K.Ω.IsClockwise3 (a 0) r (b 0)) :
    ∃ P₁ P₂ : Graph α β, S₀_K.IsCross P₁ P₂ := by
  have : Finite V(S.G) := S.finite_V
  have : Finite E(S.G) := S.finite_E
  obtain ⟨P₁, P₂, hcr₁₂₀, hd₁, hd₂⟩ :
      ∃ P₁ P₂ : Graph α β, S₀.OmegaPathsCross P₁ P₂ ∧
        Disjoint V(P₁) V(G₂) ∧ Disjoint V(P₂) V(G₂) := by
    rcases S.lemma_5_5_claim_2_disjoint hp2 hp3 hex_cr₀ hG₀ hbar₀ hrest₀ hab_empty hcw_arb hr_Q0
        hinj_Q htr_Q hsep_Q hno_int hends_Q hcw hsep_G hinter_G hint_G₁ hint_G₂ with
      h1 | ⟨P_set, hcr_P, hcard_P, _⟩
    · exact h1
    · exact (hno_cr P_set hcr_P hcard_P).elim
  let m_last : Fin (p + 5) := ⟨p + 4, by omega⟩
  have hdisj_Q : Pairwise (fun i j : Fin (p + 5) => Disjoint V(Q i) V(Q j)) := by
    rcases htr_Q with ⟨_, _, hfence_Q⟩
    intro i j hij
    exact hfence_Q.1.2 (mem_range_self i) (mem_range_self j) (fun h => hij (hinj_Q h))
  have h0_lt_m : (0 : Fin (p + 5)) < m_last := by change (0 : ℕ) < p + 4; omega
  obtain ⟨ha0_mlast, hb0_mlast, _, _, _⟩ :=
    S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw h0_lt_m
  have hdisj_Q0_G₂ : Disjoint V(Q 0) V(G₂) :=
    S.disjoint_right_of_ends_in_interval_of_separating
      (hends_Q m_last) (hsep_Q m_last) (hends_Q m_last) (hno_int m_last)
      Subset.rfl (Or.inl rfl) hsep_G hinter_G hint_G₁ (hends_Q 0)
      (hdisj_Q (ne_of_lt h0_lt_m)) ha0_mlast hb0_mlast
  have ha0_not_G₂ : a 0 ∉ V(G₂) := disjoint_left.mp hdisj_Q0_G₂ (hends_Q 0).1.left_mem
  have hb0_not_G₂ : b 0 ∉ V(G₂) := disjoint_left.mp hdisj_Q0_G₂ (hends_Q 0).1.right_mem
  have ha0_K_set : a 0 ∈ S.reachFromBarMinusSet G₂ :=
    S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨(hends_Q 0).2.2.1, ha0_not_G₂⟩
  have hb0_K_set : b 0 ∈ S.reachFromBarMinusSet G₂ :=
    S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨(hends_Q 0).2.2.2, hb0_not_G₂⟩
  have hQ0_K : Q 0 ≤ S_K.G :=
    hGK ▸ S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds (hends_Q 0).1 hdisj_Q0_G₂ ha0_K_set
  have ha0_bar_K : a 0 ∈ S_K.Ω.bar := by
    rw [hrest_K.1, hGK]
    exact ⟨(hends_Q 0).2.2.1, ha0_K_set⟩
  have hb0_bar_K : b 0 ∈ S_K.Ω.bar := by
    rw [hrest_K.1, hGK]
    exact ⟨(hends_Q 0).2.2.2, hb0_K_set⟩
  have hab_empty_K : S_K.Ω.interval (a 0) (b 0) = ∅ := by
    rw [hrest_K.interval_eq ha0_bar_K hb0_bar_K, hab_empty, empty_inter]
  have hr_K : r ∈ V(S.reachFromBarMinusGraph G₂) :=
    (hGK ▸ hQ0_K).vertexSet_mono hr_Q0.1
  have hP_in_0K : ∀ {P : Graph α β} {s t : α},
      S₀.IsOmegaPathWithEnds P s t → Disjoint V(P) V(G₂) →
      S₀_K.IsOmegaPathWithEnds P s t := by
    intro P s t hP₀ hdP
    have hP_G : IsGraphPathWithEnds S.G P s t := hG₀ ▸ hP₀.1
    have h_end_0K : ∀ {u : α}, u ∈ S₀.Ω.bar → u ∈ V(P) →
        u ∈ S₀_K.Ω.bar ∧ u ∈ S.reachFromBarMinusSet G₂ := by
      intro u hu₀ huP
      have hu_not_G₂ : u ∉ V(G₂) := disjoint_left.mp hdP huP
      rcases hbar₀ ▸ hu₀ with huS | hur
      · have huK : u ∈ S.reachFromBarMinusSet G₂ :=
          S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨huS, hu_not_G₂⟩
        have hu_bar_K : u ∈ S_K.Ω.bar := by
          rw [hrest_K.1, hGK]; exact ⟨huS, huK⟩
        exact ⟨hbar₀_K ▸ Or.inl hu_bar_K, huK⟩
      · rw [mem_singleton_iff] at hur; subst u
        exact ⟨hbar₀_K ▸ Or.inr rfl, hr_K⟩
    have hs_0K := h_end_0K hP₀.2.2.1 hP_G.left_mem
    have ht_0K := h_end_0K hP₀.2.2.2 hP_G.right_mem
    have hP_K : P ≤ S_K.G :=
      hGK ▸ S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds hP_G hdP hs_0K.2
    exact ⟨hG₀_K ▸ hP_G.of_le hP_K, hP₀.2.1, hs_0K.1, ht_0K.1⟩
  rcases hcr₁₂₀ with ⟨hdisj_12, s₁, t₁, s₂, t₂, hP₁₀, hP₂₀, hcr_st₀⟩
  have hP₁_0K := hP_in_0K hP₁₀ hd₁
  have hP₂_0K := hP_in_0K hP₂₀ hd₂
  have hcr_st_0K : S₀_K.Ω.Crosses s₁ t₁ s₂ t₂ :=
    S.crosses_of_extension_restriction hbar₀ hrest₀ hab_empty hcw_arb
      hrest_K ha0_bar_K hb0_bar_K hbar₀_K hrest₀_K hab_empty_K hcw_arb_K
      hP₁_0K.2.2.1 hP₁_0K.2.2.2 hP₂_0K.2.2.1 hP₂_0K.2.2.2 hcr_st₀
  exact ⟨P₁, P₂, hdisj_12, s₁, t₁, s₂, t₂, hP₁_0K, hP₂_0K, hcr_st_0K⟩

/-- **Graph Minors IX, (5.5)** (pages 54–55):
"Let $(G, \Omega)$ be internally 4-connected and let $p \ge 2$ with $p \ne 3$. Let $\{Q_1,
\dots, Q_{p+5}\}$ be a transaction such that for $1 \le i \le p+5$, $Q_i$ is separating, has
no internal vertex in $\bar{\Omega}$, and has ends $a_i, b_i$, where $(a_{p+5}, a_{p+4},
\dots, a_1, b_1, b_2, \dots, b_{p+5})$ is clockwise. Let $\Omega(a_1, b_1) = \emptyset$, and
let $r \in V(Q_1) - \{a_1, b_1\}$. Let $(G_1, G_2)$ be a separation of $G$ with $V(G_1 \cap
G_2) = V(Q_{p+5})$, $\Omega(a_{p+5}, b_{p+5}) \subseteq V(G_1)$, and $\Omega(b_{p+5},
a_{p+5}) \subseteq V(G_2)$. Let $\Omega_0$ be the cyclic permutation with $\bar{\Omega}_0 =
\bar{\Omega} \cup \{r\}$ and $\Omega_0 \mid \bar{\Omega} = \Omega$, such that $(a_1, r,
b_1)$ is $\Omega_0$-clockwise. Suppose that $Q_1$ is induced, that $\bar{\Omega} - \{a_1,
b_1\}$ catches $G \setminus V(Q_1)$, that $(G, \Omega_0)$ has a crooked transaction of
cardinality $p$ and that $(G, \Omega)$ has no crooked transaction of cardinality $p$. Then
there is a non-separating $\Omega$-path $P$ of $(G, \Omega)$ with $P \subseteq G_1$." -/
theorem theorem_5_5_proof {S₀ : Society α β} {p : ℕ}
    (hconn : S.IsInternallyKConnected 4)
    (hp2 : 2 ≤ p) (hp3 : p ≠ 3)
    {Q : Fin (p + 5) → Graph α β} {a b : Fin (p + 5) → α} {r : α}
    (hinj_Q : Function.Injective Q)
    (htr_Q : S.IsTransaction (range Q))
    (hsep_Q : ∀ i : Fin (p + 5), S.IsSeparatingOmegaPath (Q i))
    (hno_int : ∀ i : Fin (p + 5), Disjoint (pathInternalVerts S.G (Q i)) S.Ω.bar)
    (hends_Q : ∀ i : Fin (p + 5), S.IsOmegaPathWithEnds (Q i) (a i) (b i))
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b))
    (hab_empty : S.Ω.interval (a 0) (b 0) = ∅)
    (hr_Q0 : r ∈ V(Q 0) \ {a 0, b 0})
    {G₁ G₂ : Graph α β} (hsep_G : IsGraphSeparation S.G G₁ G₂)
    (hinter_G : V(G₁) ∩ V(G₂) = V(Q ⟨p + 4, by omega⟩))
    (hQm_G₁ : Q ⟨p + 4, by omega⟩ ≤ G₁)
    (hint_G₁ : S.Ω.interval (a ⟨p + 4, by omega⟩) (b ⟨p + 4, by omega⟩) ⊆ V(G₁))
    (hint_G₂ : S.Ω.interval (b ⟨p + 4, by omega⟩) (a ⟨p + 4, by omega⟩) ⊆ V(G₂))
    (hG₀ : S₀.G = S.G)
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hcw_arb : S₀.Ω.IsClockwise3 (a 0) r (b 0))
    (hQ0_ind : S.G.induce V(Q 0) = Q 0)
    (hcatches : Catches (S.Ω.bar \ {a 0, b 0}) (deleteVertices S.G V(Q 0)))
    (hex_cr₀ : ∃ P₀ : Set (Graph α β), S₀.IsCrookedTransaction P₀ ∧ p ≤ P₀.ncard)
    (hno_cr : ∀ P_set : Set (Graph α β), S.IsCrookedTransaction P_set → P_set.ncard ≠ p) :
    (∃ P₁ P₂ : Graph α β, P₁ ≤ G₁ ∧ P₂ ≤ G₁ ∧ S.IsCross P₁ P₂) ∧
    (∃ P : Graph α β, S.IsNonSeparatingOmegaPath P ∧ P ≤ G₁) := by
  have : Finite V(S.G) := S.finite_V
  have : Finite E(S.G) := S.finite_E
  -- Suffices to find a cross `M₁, M₂ ≤ G₁` in `S`.
  suffices h_cross_G₁ : ∃ M₁ M₂ : Graph α β, M₁ ≤ G₁ ∧ M₂ ≤ G₁ ∧ S.IsCross M₁ M₂ by
    refine ⟨h_cross_G₁, ?_⟩
    rcases h_cross_G₁ with ⟨M₁, M₂, _, hM₂_G₁, hcr_M⟩
    rcases hcr_M.2 with ⟨_, _, s₂, t₂, _, hM₂_ends, _⟩
    exact ⟨M₂, ⟨⟨s₂, t₂, hM₂_ends⟩, M₁, hcr_M⟩, hM₂_G₁⟩
  -- Define `G'`, `K`, `S'`, `S_K`, and `S₁`.
  let m_last : Fin (p + 5) := ⟨p + 4, by omega⟩
  let G' := deleteVertices S.G V(G₂)
  let K := S.reachFromBarMinusGraph G₂
  obtain ⟨Ω', hrest'⟩ := S.Ω.exists_isRestriction V(G')
  have hrest_K : S.Ω.IsRestriction V(K) Ω' :=
    ⟨hrest'.1.trans (S.bar_inter_reachFromBarMinusGraph G₂).symm, hrest'.2⟩
  let S' : Society α β :=
    { G := G'
      Ω := Ω'
      finite_V := S.finite_V.subset (deleteVertices_le S.G V(G₂)).vertexSet_mono
      finite_E := S.finite_E.subset (deleteVertices_le S.G V(G₂)).edgeSet_mono
      bar_subset := hrest'.1 ▸ inter_subset_right }
  let S_K : Society α β :=
    { G := K
      Ω := Ω'
      finite_V := S.finite_V.subset (S.reachFromBarMinusGraph_le G₂).vertexSet_mono
      finite_E := S.finite_E.subset (S.reachFromBarMinusGraph_le G₂).edgeSet_mono
      bar_subset := hrest_K.1 ▸ inter_subset_right }
  obtain ⟨Ω₁, hrest₁⟩ := S.Ω.exists_isRestriction V(G₁)
  let S₁ : Society α β :=
    { G := G₁
      Ω := Ω₁
      finite_V := S.finite_V.subset hsep_G.1.vertexSet_mono
      finite_E := S.finite_E.subset hsep_G.1.edgeSet_mono
      bar_subset := hrest₁.1 ▸ inter_subset_right }
  have hdisj_Q : Pairwise (fun i j : Fin (p + 5) => Disjoint V(Q i) V(Q j)) := by
    rcases htr_Q with ⟨_, _, hfence_Q⟩
    intro i j hij
    exact hfence_Q.1.2 (mem_range_self i) (mem_range_self j) (fun h => hij (hinj_Q h))
  -- Show `Q 0 ≤ K` and `a 0, b 0 ∈ S_K.Ω.bar`.
  have h0_lt_m : (0 : Fin (p + 5)) < m_last := by change (0 : ℕ) < p + 4; omega
  obtain ⟨ha0_mlast, hb0_mlast, _, _, _⟩ :=
    S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw h0_lt_m
  have hdisj_Q0_G₂ : Disjoint V(Q 0) V(G₂) :=
    S.disjoint_right_of_ends_in_interval_of_separating
      (hends_Q m_last) (hsep_Q m_last) (hends_Q m_last) (hno_int m_last)
      Subset.rfl (Or.inl rfl) hsep_G hinter_G hint_G₁ (hends_Q 0)
      (hdisj_Q (ne_of_lt h0_lt_m)) ha0_mlast hb0_mlast
  have ha0_not_G₂ : a 0 ∉ V(G₂) := disjoint_left.mp hdisj_Q0_G₂ (hends_Q 0).1.left_mem
  have hb0_not_G₂ : b 0 ∉ V(G₂) := disjoint_left.mp hdisj_Q0_G₂ (hends_Q 0).1.right_mem
  have ha0_K_set : a 0 ∈ S.reachFromBarMinusSet G₂ :=
    S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨(hends_Q 0).2.2.1, ha0_not_G₂⟩
  have hb0_K_set : b 0 ∈ S.reachFromBarMinusSet G₂ :=
    S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨(hends_Q 0).2.2.2, hb0_not_G₂⟩
  have hQ0_K : Q 0 ≤ K :=
    S.le_reachFromBarMinusGraph_of_isGraphPathWithEnds (hends_Q 0).1 hdisj_Q0_G₂ ha0_K_set
  have ha0_bar_K : a 0 ∈ S_K.Ω.bar := by
    change a 0 ∈ Ω'.bar
    rw [hrest_K.1]
    exact ⟨(hends_Q 0).2.2.1, ha0_K_set⟩
  have hb0_bar_K : b 0 ∈ S_K.Ω.bar := by
    change b 0 ∈ Ω'.bar
    rw [hrest_K.1]
    exact ⟨(hends_Q 0).2.2.2, hb0_K_set⟩
  have hab_empty_K : S_K.Ω.interval (a 0) (b 0) = ∅ := by
    rw [hrest_K.interval_eq ha0_bar_K hb0_bar_K, hab_empty, empty_inter]
  have hr_K : r ∈ V(K) := hQ0_K.vertexSet_mono hr_Q0.1
  have hr_not_S : r ∉ S.Ω.bar := by
    have hr_int : r ∈ pathInternalVerts S.G (Q 0) := by
      rw [(hends_Q 0).1.pathInternalVerts_eq]
      exact hr_Q0
    exact disjoint_left.mp (hno_int 0) hr_int
  have hr_not_bar_K : r ∉ S_K.Ω.bar := by
    intro hrK
    have hrS : r ∈ S.Ω.bar := (hrest_K.1 ▸ hrK).1
    exact hr_not_S hrS
  -- Construct `S₀_K` extending `S_K` by `r` in `(a 0, b 0)`.
  obtain ⟨S₀_K, hG₀_K, hbar₀_K, hrest₀_K, hcw_arb_K⟩ :=
    S_K.exists_society_extension ha0_bar_K hb0_bar_K (hends_Q 0).2.1 hab_empty_K hr_K hr_not_bar_K
  -- By Claim (2), there is a cross in `S₀_K`.
  have hcross_0K : ∃ P₁ P₂ : Graph α β, S₀_K.IsCross P₁ P₂ :=
    S.lemma_5_5_claim_2 hp2 hp3 hinj_Q htr_Q hsep_Q hno_int hends_Q hcw hab_empty hr_Q0
      hsep_G hinter_G hint_G₁ hint_G₂ hG₀ hbar₀ hrest₀ hcw_arb hex_cr₀ hno_cr
      rfl hrest_K hG₀_K hbar₀_K hrest₀_K hcw_arb_K
  -- Check remaining hypotheses of `S_K.theorem_5_3_proof`.
  have hQ0_ends_K : S_K.IsOmegaPathWithEnds (Q 0) (a 0) (b 0) :=
    ⟨(hends_Q 0).1.of_le hQ0_K, (hends_Q 0).2.1, ha0_bar_K, hb0_bar_K⟩
  have hQ0_ind_K : S_K.G.induce V(Q 0) = Q 0 := by
    have hK_le_G : S_K.G ≤ S.G := S.reachFromBarMinusGraph_le G₂
    refine (Compatible.of_le_le (S_K.G.induce_le hQ0_K.vertexSet_mono) hQ0_K).ext rfl ?_
    ext e
    simp only [edgeSet_induce, mem_ofPred_eq]
    refine ⟨fun ⟨x, y, hxy, hx, hy⟩ => ?_, fun he => ?_⟩
    · have hxy_G : (S.G.induce V(Q 0)).IsLink e x y := by
        rw [S.G.induce_isLink V(Q 0)]
        exact ⟨hxy.mono hK_le_G, hx, hy⟩
      rw [hQ0_ind] at hxy_G
      exact hxy_G.edge_mem
    · obtain ⟨x, y, hxy⟩ := (Q 0).exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, hxy.mono hQ0_K, hxy.left_mem, hxy.right_mem⟩
  have hcatches_K : Catches (S_K.Ω.bar \ {a 0, b 0}) (deleteVertices S_K.G V(Q 0)) := by
    have hbar_K_eq : S_K.Ω.bar = S.Ω.bar \ V(G₂) := by
      change Ω'.bar = S.Ω.bar \ V(G₂)
      rw [hrest'.1]
      ext z
      simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hz₁, _, hz₂⟩ => ⟨hz₁, hz₂⟩,
        fun ⟨hz₁, hz₂⟩ => ⟨hz₁, S.bar_subset hz₁, hz₂⟩⟩
    rw [hbar_K_eq]
    exact S.lemma_5_5_claim_3 hp2 hinj_Q htr_Q hsep_Q hno_int hends_Q hcw
      hcatches hsep_G hinter_G hint_G₁
  have hno_int_K : Disjoint (pathInternalVerts S_K.G (Q 0)) S_K.Ω.bar := by
    rw [hQ0_ends_K.1.pathInternalVerts_eq, ← (hends_Q 0).1.pathInternalVerts_eq]
    exact (hno_int 0).mono_right (hrest_K.1 ▸ inter_subset_left)
  -- Apply `S_K.theorem_5_3_proof`.
  have hG'_eq : deleteVertices S.G V(G₂) = deleteVertices G₁ V(Q m_last) :=
    deleteVertices_eq_of_isGraphSeparation hsep_G hinter_G
  have hK_le_G₁ : K ≤ G₁ :=
    (S.reachFromBarMinusGraph_le_deleteVertices G₂).trans
      (hG'_eq ▸ deleteVertices_le G₁ V(Q m_last))
  have : Finite V(S_K.G) := S_K.finite_V
  have : Finite E(S_K.G) := S_K.finite_E
  rcases S_K.theorem_5_3_proof hG₀_K hQ0_ends_K hQ0_ind_K hab_empty_K hcatches_K hno_int_K
      hr_Q0 hbar₀_K hrest₀_K hcw_arb_K hcross_0K with
    ⟨M₁, M₂, hdisj_M, u₁, v₁, u₂, v₂, hM₁_K, hM₂_K, hcr_M_K⟩ | ⟨N₁, N₂, N₃, htri_K⟩
  · -- `S_K` has a cross `{M₁, M₂}`.
    have hM₁_G₁ : M₁ ≤ G₁ := hM₁_K.1.1.trans hK_le_G₁
    have hM₂_G₁ : M₂ ≤ G₁ := hM₂_K.1.1.trans hK_le_G₁
    have hM₁_S : S.IsOmegaPathWithEnds M₁ u₁ v₁ :=
      ⟨hM₁_K.1.mono (S.reachFromBarMinusGraph_le G₂), hM₁_K.2.1,
        (hrest_K.1 ▸ hM₁_K.2.2.1).1, (hrest_K.1 ▸ hM₁_K.2.2.2).1⟩
    have hM₂_S : S.IsOmegaPathWithEnds M₂ u₂ v₂ :=
      ⟨hM₂_K.1.mono (S.reachFromBarMinusGraph_le G₂), hM₂_K.2.1,
        (hrest_K.1 ▸ hM₂_K.2.2.1).1, (hrest_K.1 ▸ hM₂_K.2.2.2).1⟩
    have hcr_M_S : S.Ω.Crosses u₁ v₁ u₂ v₂ :=
      (hrest_K.crosses_iff.mp hcr_M_K).2.2.2.2
    exact ⟨M₁, M₂, hM₁_G₁, hM₂_G₁, hdisj_M, u₁, v₁, u₂, v₂, hM₁_S, hM₂_S, hcr_M_S⟩
  · -- `S_K` has a tripod `{N₁, N₂, N₃}`; lift it to `S'` and apply `S.theorem_5_4_proof`.
    have hK_le_G' : K ≤ G' := S.reachFromBarMinusGraph_le_deleteVertices G₂
    have htri' : S'.IsTripod N₁ N₂ N₃ := by
      rcases htri_K with ⟨u, v, huv, hN₁, hN₂, hN₃, h12, h13, h23,
        s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, ht₁, t₂, ht₂, t₃, ht₃,
        hX_sub, hY_sub, hcard_XY, P_r, hdisj_Pr, hPr_ft⟩
      refine ⟨u, v, huv, hN₁.mono hK_le_G', hN₂.mono hK_le_G', hN₃.mono hK_le_G',
        h12, h13, h23, s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, ht₁, t₂, ht₂, t₃, ht₃,
        hX_sub, hY_sub, hcard_XY, P_r, hdisj_Pr, fun i => ?_⟩
      obtain ⟨x, hx, y, hy, hft⟩ := hPr_ft i
      exact ⟨x, hx, y, hy, hft.1.mono hK_le_G', hft.2.1, hft.2.2⟩
    obtain ⟨M₁, M₂, hdisj_M, u₁, v₁, u₂, v₂, hM₁_1, hM₂_1, hcr_M_1⟩ :=
      S.theorem_5_4_proof hconn (hends_Q m_last) (hsep_Q m_last) (hno_int m_last)
        hsep_G hinter_G hQm_G₁ hint_G₁ hint_G₂
        (rfl : S'.G = _) hrest' (rfl : S₁.G = _) hrest₁ ⟨N₁, N₂, N₃, htri'⟩
    have hM₁_S : S.IsOmegaPathWithEnds M₁ u₁ v₁ :=
      ⟨hM₁_1.1.mono hsep_G.1, hM₁_1.2.1,
        (hrest₁.1 ▸ hM₁_1.2.2.1).1, (hrest₁.1 ▸ hM₁_1.2.2.2).1⟩
    have hM₂_S : S.IsOmegaPathWithEnds M₂ u₂ v₂ :=
      ⟨hM₂_1.1.mono hsep_G.1, hM₂_1.2.1,
        (hrest₁.1 ▸ hM₂_1.2.2.1).1, (hrest₁.1 ▸ hM₂_1.2.2.2).1⟩
    have hcr_M_S : S.Ω.Crosses u₁ v₁ u₂ v₂ :=
      (hrest₁.crosses_iff.mp hcr_M_1).2.2.2.2
    exact ⟨M₁, M₂, hM₁_1.1.1, hM₂_1.1.1, hdisj_M, u₁, v₁, u₂, v₂, hM₁_S, hM₂_S, hcr_M_S⟩

end Society

export Society (theorem_5_3_proof theorem_5_4_proof theorem_5_5_proof)

end PaperLib.GraphMinor.GM09
