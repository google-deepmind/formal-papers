/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11ProvedPart1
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
Part 2 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11Proved`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11ProvedPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph
universe u v

/-- Graph Minors XVII, (7.3) without the hypothesis $F \cap N(\Gamma) = \{n_1, n_2\}$ (using
`normalIArcDiscRegion_no_FN`). Used in the proof of (11.3) on page 193. -/
theorem theorem_7_3_no_FN
    {α : Type u} {β : Type v} {G : Hypergraph α β} (π : Portrayal G)
    {Θ F Δ : Set π.S} {n₁ n₂ : π.S} {p : ℕ}
    (hΘ : Θ ∈ cuffs π.S) (hn₁ : n₁ ∈ π.Γ.N ∩ Θ) (hn₂ : n₂ ∈ π.Γ.N ∩ Θ) (hne : n₁ ≠ n₂)
    (hnorm : π.Γ.IsNormal F) (hF : IsLineWithEnds F n₁ n₂)
    (hFbd : F ∩ bd π.S = {n₁, n₂})
    (hΔ : IsClosedDisc Δ) (hF_bd : F ⊆ discBd Δ) (hbd_sub : discBd Δ ⊆ F ∪ Θ)
    (hinter_sub : ∀ n ∈ π.Γ.N ∩ (Θ ∩ discBd Δ),
      π.borderPlus n₁ ∩ π.borderPlus n₂ ⊆ π.borderPlus n)
    (hwarp : π.warpAt Θ ≤ p)
    (hcard₁ : (π.borderPlus n₁).ncard = p + 1)
    (hcard₂ : (π.borderPlus n₂).ncard = p + 1) :
    Portrayal.LinkagePairs (π.areaGraph Δ).skeleton
      (π.borderPlus n₁) (π.borderPlus n₂) (p + 1)
      (π.nodeVertex n₁) (π.nodeVertex n₂) := by
  classical
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁.1, hΘ_bd hn₁.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂.1, hΘ_bd hn₂.2⟩
  have hbs_le_warpAt : ∀ {n : π.S}, n ∈ π.Γ.N ∩ Θ → (π.borderSet n).ncard ≤ π.warpAt Θ := by
    intro n hn
    obtain ⟨E⟩ := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
    have hn_range : n ∈ Set.range E.node := by rw [E.range_node]; exact hn
    rcases hn_range with ⟨i, rfl⟩
    have hc_range : E.cell i ∈ {d ∈ π.Γ.C | (d ∩ Θ).Nonempty} := by
      rw [← E.range_cell]; exact mem_range_self i
    have hbd_c : (E.cell i ∩ bd π.S).Nonempty :=
      hc_range.2.mono (inter_subset_inter_right _ hΘ_bd)
    have hn_t : E.node i ∈ tilde (E.cell i) := by
      rw [E.cell_tilde i]; exact mem_insert _ _
    exact (π.ncard_borderSet_le_cellWarp hc_range.1 hbd_c hn_t).trans
      (π.cellWarp_le_warpAt hc_range.1 hc_range.2)
  have hbs₁_le : (π.borderSet n₁).ncard ≤ p := (hbs_le_warpAt hn₁).trans hwarp
  have hbs₂_le : (π.borderSet n₂).ncard ≤ p := (hbs_le_warpAt hn₂).trans hwarp
  have hn₁_dom : n₁ ∈ π.domγ := by
    by_contra hn₁_not
    have hbp_eq : π.borderPlus n₁ = π.borderSet n₁ := by
      ext v; simp [Portrayal.borderPlus, hn₁_not]
    rw [hbp_eq] at hcard₁
    omega
  have hn₂_dom : n₂ ∈ π.domγ := by
    by_contra hn₂_not
    have hbp_eq : π.borderPlus n₂ = π.borderSet n₂ := by
      ext v; simp [Portrayal.borderPlus, hn₂_not]
    rw [hbp_eq] at hcard₂
    omega
  intro P hP_disj
  have hinj_first : Function.Injective (fun j => (P j).first) := by
    intro i j hij
    change (P i).first = (P j).first at hij
    by_contra hne_ij
    have hi_mem : (P j).first ∈ {z | z ∈ (P i).walk.support} :=
      hij ▸ SimpleGraph.Walk.start_mem_support (P i).walk
    exact Set.disjoint_left.mp (hP_disj hne_ij) hi_mem
      (SimpleGraph.Walk.start_mem_support (P j).walk)
  have hinj_last : Function.Injective (fun j => (P j).last) := by
    intro i j hij
    change (P i).last = (P j).last at hij
    by_contra hne_ij
    have hi_mem : (P j).last ∈ {z | z ∈ (P i).walk.support} :=
      hij ▸ SimpleGraph.Walk.end_mem_support (P i).walk
    exact Set.disjoint_left.mp (hP_disj hne_ij) hi_mem
      (SimpleGraph.Walk.end_mem_support (P j).walk)
  have hmem_range : ∀ {X : Set α}, X.Finite → X.ncard = p + 1 →
      ∀ {f : Fin (p + 1) → α}, (∀ i, f i ∈ X) → Function.Injective f →
      ∀ {x : α}, x ∈ X → ∃ i, f i = x := by
    intro X hfin hcard f hmem hinj x hx
    have hsub : Set.range f ⊆ X := by rintro _ ⟨i, rfl⟩; exact hmem i
    have hrange_card : (Set.range f).ncard = p + 1 := by
      rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hEq : Set.range f = X :=
      eq_of_subset_of_ncard_le hsub (by rw [hrange_card, hcard]) hfin
    rw [← hEq] at hx
    exact hx
  obtain ⟨j₀, hj₀_first⟩ := hmem_range
    (π.borderPlus_finite hn₁_bd) hcard₁ (fun j => (P j).first_mem) hinj_first
    (Or.inr ⟨hn₁_dom, rfl⟩)
  refine ⟨j₀, hj₀_first, ?_⟩
  by_contra hj₀_last_ne
  obtain ⟨j₂, hj₂_last⟩ := hmem_range
    (π.borderPlus_finite hn₂_bd) hcard₂ (fun j => (P j).last_mem) hinj_last
    (Or.inr ⟨hn₂_dom, rfl⟩)
  have hj₀_ne_j₂ : j₀ ≠ j₂ := fun h => hj₀_last_ne (h ▸ hj₂_last)
  have hn₂_not_P₀ : π.nodeVertex n₂ ∉ (P j₀).walk.support := fun hmem =>
    Set.disjoint_left.mp (hP_disj hj₀_ne_j₂) hmem
      (hj₂_last ▸ SimpleGraph.Walk.end_mem_support (P j₂).walk)
  let activeFor (d : Set π.S) (l : Fin (p + 1)) : Prop :=
    2 ≤ ({z ∈ (P l).walk.support | z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}).ncard
  let e : Set π.S → Set π.S := fun d =>
    {n ∈ tilde d ∩ π.domγ | ∃ l : Fin (p + 1),
      activeFor d l ∧ π.nodeVertex n ∈ (P l).walk.support}
  let P_mark : π.S → Prop := fun m =>
    m ∈ π.domγ ∧ π.nodeVertex m ∈ (P j₀).walk.support
  have hact_unique : ∀ {d : Set π.S}, d ∈ π.Γ.C → ∀ {l₁ l₂ : Fin (p + 1)},
      activeFor d l₁ → activeFor d l₂ → l₁ = l₂ := by
    intro d hd l₁ l₂ h₁ h₂
    by_contra hne_l
    let S₁ := {z ∈ (P l₁).walk.support | z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}
    let S₂ := {z ∈ (P l₂).walk.support | z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}
    have hdisj_S : Disjoint S₁ S₂ :=
      (hP_disj hne_l).mono (fun _ hz => hz.1) (fun _ hz => hz.1)
    have hfin_img : (π.nodeVertex '' (tilde d ∩ π.domγ)).Finite :=
      ((π.Γ.finite_tilde_cell hd).inter_of_left _).image _
    have hsub_S : S₁ ∪ S₂ ⊆ π.nodeVertex '' (tilde d ∩ π.domγ) := by
      rintro z (hz | hz) <;> exact hz.2
    have h1 : (S₁ ∪ S₂).ncard = S₁.ncard + S₂.ncard :=
      ncard_union_eq hdisj_S (hfin_img.subset fun _ hz => hz.2) (hfin_img.subset fun _ hz => hz.2)
    have h2 : (S₁ ∪ S₂).ncard ≤ (π.nodeVertex '' (tilde d ∩ π.domγ)).ncard :=
      ncard_le_ncard hsub_S hfin_img
    have h3 : (π.nodeVertex '' (tilde d ∩ π.domγ)).ncard ≤ (tilde d ∩ π.domγ).ncard :=
      ncard_image_le ((π.Γ.finite_tilde_cell hd).inter_of_left _)
    have h4 : (tilde d ∩ π.domγ).ncard ≤ (tilde d).ncard :=
      ncard_le_ncard inter_subset_left (π.Γ.finite_tilde_cell hd)
    have h5 : (tilde d).ncard ≤ 3 := π.Γ.ncard_tilde_cell_le hd
    change 2 ≤ S₁.ncard at h₁
    change 2 ≤ S₂.ncard at h₂
    omega
  have he_props : ∀ d ∈ π.Γ.C, d ⊆ Δ → ¬ (d ∩ bd π.S).Nonempty →
      e d ⊆ tilde d ∧ (e d = ∅ ∨ 2 ≤ (e d).ncard) ∧
      ∀ x ∈ e d, ∀ y ∈ e d, P_mark x → P_mark y := by
    intro d hd _ _
    refine ⟨fun _ hn => hn.1.1, ?_, ?_⟩
    · by_cases hne_e : (e d).Nonempty
      · right
        rcases hne_e with ⟨n₀, _, l, hact_l, _⟩
        have hsub_img : {z ∈ (P l).walk.support | z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)} ⊆
            π.nodeVertex '' e d := by
          rintro z ⟨hz_sup, n, hn_td, rfl⟩
          exact ⟨n, ⟨hn_td, l, hact_l, hz_sup⟩, rfl⟩
        have hfin_ed : (e d).Finite := (π.Γ.finite_tilde_cell hd).subset fun _ hn => hn.1.1
        have hle₁ := ncard_le_ncard hsub_img (hfin_ed.image _)
        have hle₂ := ncard_image_le (f := π.nodeVertex) hfin_ed
        change 2 ≤ ({z ∈ (P l).walk.support | z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}).ncard
            at hact_l
        omega
      · exact Or.inl (not_nonempty_iff_eq_empty.mp hne_e)
    · rintro x ⟨_, l₁, hact₁, hx_l₁⟩ y ⟨⟨_, hy_dom⟩, l₂, hact₂, hy_l₂⟩ ⟨_, hx_j₀⟩
      have hl₁_eq : l₁ = l₂ := hact_unique hd hact₁ hact₂
      have hl₁_j₀ : l₁ = j₀ := by
        by_contra hne_l
        exact Set.disjoint_left.mp (hP_disj hne_l) hx_l₁ hx_j₀
      exact ⟨hy_dom, hl₁_j₀ ▸ hl₁_eq ▸ hy_l₂⟩
  have hP_n₁ : P_mark n₁ :=
    ⟨hn₁_dom, hj₀_first ▸ SimpleGraph.Walk.start_mem_support (P j₀).walk⟩
  have hP_n₂ : ¬ P_mark n₂ := fun h => hn₂_not_P₀ h.2
  obtain ⟨m₁, m₂, c, I₁, I₂, N₁, N₂,
      hm₁_mem, hm₂_mem, hm_ne, hP_m₁, hP_m₂,
      hc_C, hc_Δ, hc_Θ, htilde_c,
      hI₁_sub, hI₂_sub, hdisj_I,
      hn₁_I₁, hm₁_I₁, hm₂_I₂, hn₂_I₂,
      hN₁_sub, hN₂_sub, hdisj_N,
      hord_I, hborder_split, hint_split,
      ⟨c₁_end, hc₁_C, hc₁_Δ, hc₁_bd, hn₁_c₁⟩,
      ⟨c₂_end, hc₂_C, hc₂_Δ, hc₂_bd, hn₂_c₂⟩⟩ :=
    normalIArcDiscRegion_no_FN π.S π.isSurface π.Γ Θ n₁ n₂ F Δ e P_mark
      hΘ hn₁ hn₂ hne hnorm hF hFbd hΔ hF_bd hbd_sub he_props hP_n₁ hP_n₂
  have hc_bd : (c ∩ bd π.S).Nonempty := hc_Θ.mono (inter_subset_inter_right _ hΘ_bd)
  let B₁ : Set α := ⋃ n ∈ I₁ ∩ π.Γ.N, π.borderPlus n
  let B₂ : Set α := ⋃ n ∈ I₂ ∩ π.Γ.N, π.borderPlus n
  have hbp₁_sub_B₁ : π.borderPlus n₁ ⊆ B₁ :=
    subset_biUnion_of_mem (x := n₁) ⟨hn₁_I₁, hn₁.1⟩
  have hbp₂_sub_B₂ : π.borderPlus n₂ ⊆ B₂ :=
    subset_biUnion_of_mem (x := n₂) ⟨hn₂_I₂, hn₂.1⟩
  have hbp_m₁_sub_B₁ : π.borderPlus m₁ ⊆ B₁ :=
    subset_biUnion_of_mem (x := m₁) ⟨hm₁_I₁, hm₁_mem.1⟩
  have hbp_m₂_sub_B₂ : π.borderPlus m₂ ⊆ B₂ :=
    subset_biUnion_of_mem (x := m₂) ⟨hm₂_I₂, hm₂_mem.1⟩
  have hex_border_cell : ∀ {n : π.S}, n ∈ π.Γ.N ∩ bd π.S →
      ∃ d ∈ π.Γ.C, (d ∩ bd π.S).Nonempty ∧ n ∈ tilde d := by
    intro n hn
    let Θ' := connectedComponentIn (bd π.S) n
    have hΘ' : Θ' ∈ cuffs π.S := ⟨n, hn.2, rfl⟩
    have hΘ'_bd : Θ' ⊆ bd π.S := connectedComponentIn_subset (bd π.S) n
    have hΘ'_arc : IsOArc Θ' := (cuff_statement.{0} π.S π.isSurface).2.2 Θ' hΘ'
    obtain ⟨E⟩ := π.Γ.exists_cuffEnumeration hΘ' hΘ'_arc
    have hn_range : n ∈ Set.range E.node := by
      rw [E.range_node]; exact ⟨hn.1, mem_connectedComponentIn hn.2⟩
    rcases hn_range with ⟨i, hi⟩
    have hc_range : E.cell i ∈ {d ∈ π.Γ.C | (d ∩ Θ').Nonempty} := by
      rw [← E.range_cell]; exact mem_range_self i
    exact ⟨E.cell i, hc_range.1, hc_range.2.mono (inter_subset_inter_right _ hΘ'_bd),
      hi ▸ (E.cell_tilde i) ▸ mem_insert _ _⟩
  have htilde_bd_sub : ∀ {d : Set π.S}, d ∈ π.Γ.C → (d ∩ bd π.S).Nonempty →
      tilde d ⊆ π.Γ.N ∩ bd π.S := by
    intro d hd hbd
    obtain ⟨u, v, _, htilde, _, _, hu, hv⟩ := π.Γ.border_cell_exists_ends hd hbd
    rw [htilde]
    rintro x (rfl | rfl) <;> assumption
  have hnot_bp_of_not_bd : ∀ {n m : π.S}, n ∉ bd π.S → n ∈ π.domγ →
      m ∈ π.Γ.N ∩ bd π.S → π.nodeVertex n ∉ π.borderPlus m := by
    intro n m hn_not_bd hn_dom hm_bd
    let Θ' := connectedComponentIn (bd π.S) m
    have hΘ' : Θ' ∈ cuffs π.S := ⟨m, hm_bd.2, rfl⟩
    have hΘ'_bd : Θ' ⊆ bd π.S := connectedComponentIn_subset (bd π.S) m
    have hm_Θ' : m ∈ π.Γ.N ∩ Θ' := ⟨hm_bd.1, mem_connectedComponentIn hm_bd.2⟩
    have hn_not_Θ' : n ∉ Θ' := fun h => hn_not_bd (hΘ'_bd h)
    rintro (hmem_bs | ⟨hm_dom, hEq⟩)
    · exact π.p4_notMem Θ' hΘ' m hm_Θ' n hn_dom hn_not_Θ' hmem_bs
    · have hnm : n = m := π.nodeVertex_injOn hn_dom hm_dom hEq
      exact hn_not_bd (hnm ▸ hm_bd.2)
  have hclaim : ∀ j : Fin (p + 1),
      ∃ Q' : PathFromTo (π.cellGraph c).skeleton (π.borderPlus m₁) (π.borderPlus m₂),
        {z | z ∈ Q'.walk.support} ⊆ {z | z ∈ (P j).walk.support} ∧
        Q'.first ∈ B₁ ∧ Q'.last ∈ B₂ := by
    intro j
    let Pj_B : PathFromTo (π.areaGraph Δ).skeleton B₁ B₂ :=
      ⟨(P j).first, (P j).last, (P j).walk, (P j).isPath,
       hbp₁_sub_B₁ (P j).first_mem, hbp₂_sub_B₂ (P j).last_mem⟩
    obtain ⟨Q, hQ_sub, hQ_int, hQ_inter⟩ := exists_minimal_subpath_from_to Pj_B
    by_cases hst : Q.first = Q.last
    · let s := Q.first
      have hs_B₁₀ : s ∈ B₁ := Q.first_mem
      have hs_B₂₀ : s ∈ B₂ := by
        change Q.first ∈ B₂
        rw [hst]
        exact Q.last_mem
      have hs_B₁ : s ∈ B₁ := hs_B₁₀
      have hs_B₂ : s ∈ B₂ := hs_B₂₀
      rw [mem_iUnion₂] at hs_B₁ hs_B₂
      rcases hs_B₁ with ⟨n, hn_I₁, hsn⟩
      rcases hs_B₂ with ⟨n', hn'_I₂, hsn'⟩
      have hn_Θ : n ∈ π.Γ.N ∩ Θ := ⟨hn_I₁.2, (hI₁_sub hn_I₁.1).1⟩
      have hn'_Θ : n' ∈ π.Γ.N ∩ Θ := ⟨hn'_I₂.2, (hI₂_sub hn'_I₂.1).1⟩
      have hm₁_Θ : m₁ ∈ π.Γ.N ∩ Θ := ⟨hm₁_mem.1, hm₁_mem.2.1⟩
      have hm₂_Θ : m₂ ∈ π.Γ.N ∩ Θ := ⟨hm₂_mem.1, hm₂_mem.2.1⟩
      obtain ⟨hord₁, hord₂, hord₃, hord₄⟩ := hord_I n hn_I₁ n' hn'_I₂
      have hs_m₁ : s ∈ π.borderPlus m₁ := by
        by_contra hnot_m₁
        have hs_n₁ : s ∈ π.borderPlus n₁ := by
          by_cases hnn₁ : n = n₁
          · exact hnn₁ ▸ hsn
          · have hnm₁ : n ≠ m₁ := fun h => hnot_m₁ (h ▸ hsn)
            have hord := inOrderOn_cyclic (hord₁ hnn₁ hnm₁)
            exact (π.p7 Θ hΘ n hn_Θ m₁ hm₁_Θ n' hn'_Θ n₁ hn₁ hord s hsn hsn').resolve_left hnot_m₁
        have hm₁_ne_n₁ : m₁ ≠ n₁ := fun h => hnot_m₁ (h ▸ hs_n₁)
        have hs_n₂ : s ∈ π.borderPlus n₂ := by
          by_cases hn'n₂ : n' = n₂
          · exact hn'n₂ ▸ hsn'
          · have hord := hord₂ hm₁_ne_n₁ hn'n₂
            exact (π.p7 Θ hΘ n₁ hn₁ m₁ hm₁_Θ n' hn'_Θ n₂ hn₂ hord s hs_n₁ hsn').resolve_left hnot_m₁
        exact hnot_m₁ (hinter_sub m₁ hm₁_mem ⟨hs_n₁, hs_n₂⟩)
      have hs_m₂ : s ∈ π.borderPlus m₂ := by
        by_contra hnot_m₂
        have hs_n₂ : s ∈ π.borderPlus n₂ := by
          by_cases hn'n₂ : n' = n₂
          · exact hn'n₂ ▸ hsn'
          · have hn'm₂ : n' ≠ m₂ := fun h => hnot_m₂ (h ▸ hsn')
            have hord := hord₃ hn'm₂ hn'n₂
            exact (π.p7 Θ hΘ n hn_Θ m₂ hm₂_Θ n' hn'_Θ n₂ hn₂ hord s hsn hsn').resolve_left hnot_m₂
        have hm₂_ne_n₂ : m₂ ≠ n₂ := fun h => hnot_m₂ (h ▸ hs_n₂)
        have hs_n₁ : s ∈ π.borderPlus n₁ := by
          by_cases hnn₁ : n = n₁
          · exact hnn₁ ▸ hsn
          · have hord := inOrderOn_cyclic (hord₄ hnn₁ hm₂_ne_n₂)
            exact (π.p7 Θ hΘ n hn_Θ m₂ hm₂_Θ n₂ hn₂ n₁ hn₁ hord s hsn hs_n₂).resolve_left hnot_m₂
        exact hnot_m₂ (hinter_sub m₂ hm₂_mem ⟨hs_n₁, hs_n₂⟩)
      refine ⟨⟨s, s, .nil, SimpleGraph.Walk.IsPath.nil, hs_m₁, hs_m₂⟩, ?_, hs_B₁₀, hs_B₂₀⟩
      intro z hz
      exact hQ_sub ((List.mem_singleton.mp hz) ▸ SimpleGraph.Walk.start_mem_support Q.walk)
    · have hQ_no_inter : ∀ z ∈ Q.walk.support, z ∉ B₁ ∩ B₂ := hQ_inter hst
      let I_Δ : Set (Set π.S) := {d ∈ π.Γ.C | d ⊆ Δ}
      have hcell_active : ∀ {d : Set π.S}, d ∈ I_Δ → ¬ (d ∩ bd π.S).Nonempty →
          ∀ {x y : α}, x ∈ (P j).walk.support → y ∈ (P j).walk.support → x ≠ y →
          ∀ {e₀ : β}, (π.cellGraph d).Inc e₀ x → (π.cellGraph d).Inc e₀ y →
          activeFor d j := by
        intro d hd hd_int x y hx_sup hy_sup hxy e₀ hincx hincy
        by_contra hnot_act
        have hle_one : ({z ∈ (P j).walk.support |
            z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}).ncard ≤ 1 := by
          change ¬ 2 ≤ _ at hnot_act
          omega
        let H₁ := π.cellsUnion (I_Δ \ {d})
        let H₂ := π.cellGraph d
        have hH₁_le : H₁ ≤ G := π.cellsUnion_le _
        have hH₂_le : H₂ ≤ G := π.cellGraph_le d hd.1
        have h_union : H₁ ∪ H₂ = π.areaGraph Δ := by
          apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (union_le hH₁_le hH₂_le)
              (π.cellsUnion_le I_Δ)
          · ext v
            simp only [H₁, H₂, Portrayal.cellsUnion, union_vertexSet, mem_union, mem_iUnion]
            exact ⟨by rintro (⟨d', ⟨⟨hd'₁, _⟩, _⟩, hv⟩ | hv)
                      · exact ⟨d', ⟨hd'₁, hd'₁.1⟩, hv⟩
                      · exact ⟨d, ⟨hd, hd.1⟩, hv⟩,
                   by rintro ⟨d', ⟨hd'₁, _⟩, hv⟩
                      by_cases hEq : d' = d
                      · exact Or.inr (hEq ▸ hv)
                      · exact Or.inl ⟨d', ⟨⟨hd'₁, hEq⟩, hd'₁.1⟩, hv⟩⟩
          · ext e'
            simp only [H₁, H₂, Portrayal.cellsUnion, union_edgeSet, mem_union, mem_iUnion]
            exact ⟨by rintro (⟨d', ⟨⟨hd'₁, _⟩, _⟩, he'⟩ | he')
                      · exact ⟨d', ⟨hd'₁, hd'₁.1⟩, he'⟩
                      · exact ⟨d, ⟨hd, hd.1⟩, he'⟩,
                   by rintro ⟨d', ⟨hd'₁, _⟩, he'⟩
                      by_cases hEq : d' = d
                      · exact Or.inr (hEq ▸ he')
                      · exact Or.inl ⟨d', ⟨⟨hd'₁, hEq⟩, hd'₁.1⟩, he'⟩⟩
        have hu_H₁ : (P j).first ∈ H₁.vertexSet := by
          have hc₁_ne : c₁_end ≠ d := fun h => hd_int (h ▸ hc₁_bd)
          have hvc₁ : (P j).first ∈ (π.cellGraph c₁_end).vertexSet :=
            π.borderPlus_subset_cellGraph hc₁_C hc₁_bd hn₁_c₁ (P j).first_mem
          exact mem_biUnion ⟨⟨⟨hc₁_C, hc₁_Δ⟩, hc₁_ne⟩, hc₁_C⟩ hvc₁
        have hv_H₁ : (P j).last ∈ H₁.vertexSet := by
          have hc₂_ne : c₂_end ≠ d := fun h => hd_int (h ▸ hc₂_bd)
          have hvc₂ : (P j).last ∈ (π.cellGraph c₂_end).vertexSet :=
            π.borderPlus_subset_cellGraph hc₂_C hc₂_bd hn₂_c₂ (P j).last_mem
          exact mem_biUnion ⟨⟨⟨hc₂_C, hc₂_Δ⟩, hc₂_ne⟩, hc₂_C⟩ hvc₂
        have hsub_inter : {z ∈ (P j).walk.support | z ∈ H₁.vertexSet ∩ H₂.vertexSet} ⊆
            {z ∈ (P j).walk.support | z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)} := by
          rintro z ⟨hz_sup, hz₁, hz₂⟩
          change z ∈ ⋃ d' ∈ _, _ at hz₁
          rw [mem_iUnion₂] at hz₁
          rcases hz₁ with ⟨d', ⟨⟨hd'_I, hd'_ne⟩, _⟩, hzd'⟩
          exact ⟨hz_sup, π.p5 d hd.1 hd_int z hz₂ ⟨d', hd'_I.1, hd'_ne, hzd'⟩⟩
        have hcard_inter : ({z ∈ (P j).walk.support | z ∈ H₁.vertexSet ∩ H₂.vertexSet}).ncard ≤ 1 :=
            by
          have hfin : ({z ∈ (P j).walk.support |
              z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}).Finite :=
            (((π.Γ.finite_tilde_cell hd.1).inter_of_left _).image _).subset fun _ hz => hz.2
          exact (ncard_le_ncard hsub_inter hfin).trans hle_one
        have hlift_w : ∀ {a b : α} (w : (π.areaGraph Δ).skeleton.Walk a b),
            ∃ w' : (H₁ ∪ H₂).skeleton.Walk a b, w'.support = w.support := by
          intro a b w
          induction w with
          | nil => exact ⟨.nil, rfl⟩
          | @cons a u b hadj tail ih =>
            obtain ⟨tail', hsup⟩ := ih
            have hadj' : (H₁ ∪ H₂).skeleton.Adj a u := by
              rw [h_union]; exact hadj
            refine ⟨.cons hadj' tail', ?_⟩
            dsimp [SimpleGraph.Walk.support]
            rw [hsup]
        obtain ⟨w', hw'_sup⟩ := hlift_w (P j).walk
        have hw'_path : w'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, hw'_sup]
          exact (P j).isPath.support_nodup
        have hcard_w' : ({z ∈ w'.support | z ∈ H₁.vertexSet ∩ H₂.vertexSet}).ncard ≤ 1 := by
          simpa only [hw'_sup] using hcard_inter
        have hall_H₁ := walk_in_left_of_ncard_support_inter_le_one hH₁_le hH₂_le
          hu_H₁ hv_H₁ w' hw'_path hcard_w'
        have hx_H₁ : x ∈ H₁.vertexSet := hall_H₁ x (hw'_sup ▸ hx_sup)
        have hy_H₁ : y ∈ H₁.vertexSet := hall_H₁ y (hw'_sup ▸ hy_sup)
        have hx_H₂ : x ∈ H₂.vertexSet := H₂.vertex_mem_of_inc hincx
        have hy_H₂ : y ∈ H₂.vertexSet := H₂.vertex_mem_of_inc hincy
        have hpair : ({x, y} : Set α) ⊆
            {z ∈ (P j).walk.support | z ∈ H₁.vertexSet ∩ H₂.vertexSet} := by
          rintro z (rfl | rfl)
          · exact ⟨hx_sup, hx_H₁, hx_H₂⟩
          · exact ⟨hy_sup, hy_H₁, hy_H₂⟩
        have hfin₂ : ({z ∈ (P j).walk.support | z ∈ H₁.vertexSet ∩ H₂.vertexSet}).Finite :=
          H₁.vertexSet_finite.subset fun _ hz => hz.2.1
        have h2 : 2 ≤ ({z ∈ (P j).walk.support | z ∈ H₁.vertexSet ∩ H₂.vertexSet}).ncard := by
          rw [← ncard_pair hxy]
          exact ncard_le_ncard hpair hfin₂
        omega
      let D₁ : Set (Set π.S) :=
        {d ∈ I_Δ | ((d ∩ bd π.S).Nonempty ∧ d ≠ c ∧ tilde d ⊆ I₁) ∨
          (¬ (d ∩ bd π.S).Nonempty ∧ activeFor d j ∧ e d ⊆ N₁ ∪ I₁)}
      let D₂ : Set (Set π.S) :=
        {d ∈ I_Δ | ((d ∩ bd π.S).Nonempty ∧ d ≠ c ∧ tilde d ⊆ I₂) ∨
          (¬ (d ∩ bd π.S).Nonempty ∧ activeFor d j ∧ e d ⊆ N₂ ∪ I₂)}
      let H₁ := π.cellsUnion D₁
      let H₂ := π.cellsUnion D₂
      let Hc := π.cellGraph c
      have hdisj_D₁_D₂ : Disjoint D₁ D₂ := by
        rw [Set.disjoint_left]
        rintro d ⟨hd_I, h₁⟩ ⟨_, h₂⟩
        rcases h₁ with ⟨hbd, _, ht₁⟩ | ⟨hint, hact, he₁⟩
        · rcases h₂ with ⟨_, _, ht₂⟩ | ⟨hint₂, _, _⟩
          · obtain ⟨u₀, _, _, htilde_d, _, _, _⟩ := π.Γ.border_cell_exists_ends hd_I.1 hbd
            have hu₀ : u₀ ∈ tilde d := htilde_d ▸ mem_insert _ _
            exact Set.disjoint_left.mp hdisj_I (ht₁ hu₀) (ht₂ hu₀)
          · exact hint₂ hbd
        · rcases h₂ with ⟨hbd, _, _⟩ | ⟨_, _, he₂⟩
          · exact hint hbd
          · have hsub_ed : {z ∈ (P j).walk.support |
                z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)} ⊆ π.nodeVertex '' e d := by
              rintro z ⟨hz_sup, n, hn_td, rfl⟩
              exact ⟨n, ⟨hn_td, j, hact, hz_sup⟩, rfl⟩
            have hfin_ed : (e d).Finite := (π.Γ.finite_tilde_cell hd_I.1).subset fun _ hn => hn.1.1
            have hcard_ed : 2 ≤ (e d).ncard := by
              have hle₁ := ncard_le_ncard hsub_ed (hfin_ed.image _)
              have hle₂ := ncard_image_le (f := π.nodeVertex) hfin_ed
              change 2 ≤ ({z ∈ (P j).walk.support |
                z ∈ π.nodeVertex '' (tilde d ∩ π.domγ)}).ncard at hact
              omega
            obtain ⟨n₀, hn₀⟩ : (e d).Nonempty := (ncard_pos hfin_ed).mp (by omega)
            have hdisj_NI : Disjoint (N₁ ∪ I₁) (N₂ ∪ I₂) := by
              refine Disjoint.union_left (Disjoint.union_right hdisj_N ?_)
                (Disjoint.union_right ?_ hdisj_I)
              · rw [Set.disjoint_left]
                exact fun x hx₁ hx₂ => (hN₁_sub hx₁).2 (hΘ_bd (hI₂_sub hx₂).1)
              · rw [Set.disjoint_left]
                exact fun x hx₁ hx₂ => (hN₂_sub hx₂).2 (hΘ_bd (hI₁_sub hx₁).1)
            exact Set.disjoint_left.mp hdisj_NI (he₁ hn₀) (he₂ hn₀)
      have hc_not_D₁ : c ∉ D₁ := by
        rintro ⟨_, ⟨_, hne_c, _⟩ | ⟨hint, _, _⟩⟩
        · exact hne_c rfl
        · exact hint hc_bd
      have hc_not_D₂ : c ∉ D₂ := by
        rintro ⟨_, ⟨_, hne_c, _⟩ | ⟨hint, _, _⟩⟩
        · exact hne_c rfl
        · exact hint hc_bd
      have hdisjE_1_2c : Disjoint H₁.edgeSet (H₂ ∪ Hc).edgeSet := by
        rw [union_edgeSet]
        refine Disjoint.union_right ?_ ?_
        · rw [Set.disjoint_left]
          intro e₀ he₁ he₂
          change e₀ ∈ ⋃ d ∈ _, _ at he₁ he₂
          rw [mem_iUnion₂] at he₁ he₂
          rcases he₁ with ⟨d₁, ⟨hd₁, hd₁_C⟩, he₁⟩
          rcases he₂ with ⟨d₂, ⟨hd₂, hd₂_C⟩, he₂⟩
          exact Set.disjoint_left.mp
            (π.p1_disjoint d₁ hd₁_C d₂ hd₂_C (fun h => Set.disjoint_left.mp hdisj_D₁_D₂ hd₁
                (h ▸ hd₂)))
            he₁ he₂
        · rw [Set.disjoint_left]
          intro e₀ he₁ hec
          change e₀ ∈ ⋃ d ∈ _, _ at he₁
          rw [mem_iUnion₂] at he₁
          rcases he₁ with ⟨d₁, ⟨hd₁, hd₁_C⟩, he₁⟩
          exact Set.disjoint_left.mp
            (π.p1_disjoint d₁ hd₁_C c hc_C (fun h => hc_not_D₁ (h ▸ hd₁))) he₁ hec
      have hdisjE_2_c : Disjoint H₂.edgeSet Hc.edgeSet := by
        rw [Set.disjoint_left]
        intro e₀ he₂ hec
        change e₀ ∈ ⋃ d ∈ _, _ at he₂
        rw [mem_iUnion₂] at he₂
        rcases he₂ with ⟨d₂, ⟨hd₂, hd₂_C⟩, he₂⟩
        exact Set.disjoint_left.mp
          (π.p1_disjoint d₂ hd₂_C c hc_C (fun h => hc_not_D₂ (h ▸ hd₂))) he₂ hec
      have hQ_lift_all : ∃ w₀ : (H₁ ∪ (H₂ ∪ Hc)).skeleton.Walk Q.first Q.last,
          w₀.support = Q.walk.support := by
        have hstep_all : ∀ {x y : α}, x ∈ (P j).walk.support → y ∈ (P j).walk.support →
            (π.areaGraph Δ).skeleton.Adj x y → (H₁ ∪ (H₂ ∪ Hc)).skeleton.Adj x y := by
          rintro x y hx hy ⟨hxy, e₀, hincx, hincy⟩
          have he₀_mem : e₀ ∈ (π.areaGraph Δ).edgeSet :=
            (π.areaGraph Δ).edge_mem_of_inc hincx
          change e₀ ∈ ⋃ d ∈ _, _ at he₀_mem
          rw [mem_iUnion₂] at he₀_mem
          rcases he₀_mem with ⟨d, ⟨hd_I, hd_C⟩, hed⟩
          have hincx_G : G.Inc e₀ x :=
            (inc_iff_of_le (π.cellsUnion_le I_Δ) ((π.areaGraph Δ).edge_mem_of_inc hincx)).mp hincx
          have hincy_G : G.Inc e₀ y :=
            (inc_iff_of_le (π.cellsUnion_le I_Δ) ((π.areaGraph Δ).edge_mem_of_inc hincy)).mp hincy
          have hincx_d : (π.cellGraph d).Inc e₀ x :=
            (inc_iff_of_le (π.cellGraph_le d hd_C) hed).mpr hincx_G
          have hincy_d : (π.cellGraph d).Inc e₀ y :=
            (inc_iff_of_le (π.cellGraph_le d hd_C) hed).mpr hincy_G
          by_cases hdc : d = c
          · subst hdc
            exact ⟨hxy, e₀, Or.inr (Or.inr hincx_d), Or.inr (Or.inr hincy_d)⟩
          · by_cases hbd_d : (d ∩ bd π.S).Nonempty
            · rcases hborder_split d hd_I.1 hd_I.2 hbd_d hdc with ht₁ | ht₂
              · have hd_D₁ : d ∈ D₁ := ⟨hd_I, Or.inl ⟨hbd_d, hdc, ht₁⟩⟩
                refine ⟨hxy, e₀,
                  Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₁ hd_C) hed).mp hincx_d),
                  Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₁ hd_C) hed).mp hincy_d)⟩
              · have hd_D₂ : d ∈ D₂ := ⟨hd_I, Or.inl ⟨hbd_d, hdc, ht₂⟩⟩
                refine ⟨hxy, e₀,
                  Or.inr (Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₂ hd_C) hed).mp
                      hincx_d)),
                  Or.inr (Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₂ hd_C) hed).mp
                      hincy_d))⟩
            · have hact_d : activeFor d j :=
                hcell_active hd_I hbd_d hx hy hxy hincx_d hincy_d
              rcases hint_split d hd_I.1 hd_I.2 hbd_d with he₁ | he₂
              · have hd_D₁ : d ∈ D₁ := ⟨hd_I, Or.inr ⟨hbd_d, hact_d, he₁⟩⟩
                refine ⟨hxy, e₀,
                  Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₁ hd_C) hed).mp hincx_d),
                  Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₁ hd_C) hed).mp hincy_d)⟩
              · have hd_D₂ : d ∈ D₂ := ⟨hd_I, Or.inr ⟨hbd_d, hact_d, he₂⟩⟩
                refine ⟨hxy, e₀,
                  Or.inr (Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₂ hd_C) hed).mp
                      hincx_d)),
                  Or.inr (Or.inl ((inc_iff_of_le (π.cellGraph_le_cellsUnion hd_D₂ hd_C) hed).mp
                      hincy_d))⟩
        have hlift_walk : ∀ {a b : α} (w : (π.areaGraph Δ).skeleton.Walk a b),
            {z | z ∈ w.support} ⊆ {z | z ∈ (P j).walk.support} →
            ∃ w₀ : (H₁ ∪ (H₂ ∪ Hc)).skeleton.Walk a b, w₀.support = w.support := by
          intro a b w hw_sub
          induction w with
          | nil => exact ⟨.nil, rfl⟩
          | @cons a x b hadj tail ih =>
            have ha_P : a ∈ (P j).walk.support := hw_sub (SimpleGraph.Walk.start_mem_support _)
            have hx_P : x ∈ (P j).walk.support :=
              hw_sub (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support tail))
            obtain ⟨tail₀, hsup⟩ := ih (fun z hz => hw_sub (List.mem_cons_of_mem a hz))
            refine ⟨.cons (hstep_all ha_P hx_P hadj) tail₀, ?_⟩
            dsimp [SimpleGraph.Walk.support]
            rw [hsup]
        exact hlift_walk Q.walk hQ_sub
      obtain ⟨w₀, hw₀_sup⟩ := hQ_lift_all
      have hw₀_path : w₀.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hw₀_sup]
        exact Q.isPath.support_nodup
      have hH₁_boundary : ∀ z ∈ Q.walk.support, z ∈ H₁.vertexSet →
          (z ∈ (H₂ ∪ Hc).vertexSet ∨ z ∈ B₂) → z ∈ B₁ := by
        intro z hz_Q hz_H₁ hz_other
        have hz_P : z ∈ (P j).walk.support := hQ_sub hz_Q
        change z ∈ ⋃ d ∈ _, _ at hz_H₁
        rw [mem_iUnion₂] at hz_H₁
        rcases hz_H₁ with ⟨d₁, ⟨hd₁, hd₁_C⟩, hzd₁⟩
        have hex_d₂ : ∃ d₂ ∈ π.Γ.C, d₂ ≠ d₁ ∧ z ∈ (π.cellGraph d₂).vertexSet ∧
            (d₂ ∈ D₂ ∨ (d₂ ∩ bd π.S).Nonempty) := by
          rcases hz_other with (hz_H₂ | hz_Hc) | hz_B₂
          · change z ∈ ⋃ d ∈ _, _ at hz_H₂
            rw [mem_iUnion₂] at hz_H₂
            rcases hz_H₂ with ⟨d₂, ⟨hd₂, hd₂_C⟩, hzd₂⟩
            exact ⟨d₂, hd₂_C, fun h => Set.disjoint_left.mp hdisj_D₁_D₂ hd₁ (h ▸ hd₂),
              hzd₂, Or.inl hd₂⟩
          · exact ⟨c, hc_C, fun h => hc_not_D₁ (h ▸ hd₁), hz_Hc, Or.inr hc_bd⟩
          · rw [mem_iUnion₂] at hz_B₂
            rcases hz_B₂ with ⟨m', hm'_I₂, hzm'⟩
            have hm'_bd : m' ∈ π.Γ.N ∩ bd π.S := ⟨hm'_I₂.2, hΘ_bd (hI₂_sub hm'_I₂.1).1⟩
            obtain ⟨d₂, hd₂_C, hd₂_bd, hm'_d₂⟩ := hex_border_cell hm'_bd
            have hzd₂ : z ∈ (π.cellGraph d₂).vertexSet :=
              π.borderPlus_subset_cellGraph hd₂_C hd₂_bd hm'_d₂ hzm'
            have hd₂_ne : d₂ ≠ d₁ := by
              intro hEq
              rcases hd₁.2 with ⟨_, _, ht₁⟩ | ⟨hint, _, _⟩
              · exact Set.disjoint_left.mp hdisj_I (ht₁ (hEq ▸ hm'_d₂)) hm'_I₂.1
              · exact hint (hEq ▸ hd₂_bd)
            exact ⟨d₂, hd₂_C, hd₂_ne, hzd₂, Or.inr hd₂_bd⟩
        obtain ⟨d₂, hd₂_C, hd₂_ne, hzd₂, hd₂_kind⟩ := hex_d₂
        rcases hd₁.2 with ⟨hbd₁, _, ht₁⟩ | ⟨hint₁, hact₁, he₁⟩
        · obtain ⟨n, hn_t₁, hzn⟩ := π.p6_borderPlus hd₁_C hbd₁ hzd₁ ⟨d₂, hd₂_C, hd₂_ne, hzd₂⟩
          exact mem_biUnion ⟨ht₁ hn_t₁, π.Γ.tilde_subset_N hd₁_C hn_t₁⟩ hzn
        · obtain ⟨n, ⟨hn_t₁, hn_dom⟩, rfl⟩ :=
            π.p5 d₁ hd₁_C hint₁ z hzd₁ ⟨d₂, hd₂_C, hd₂_ne, hzd₂⟩
          have hn_ed₁ : n ∈ e d₁ := ⟨⟨hn_t₁, hn_dom⟩, j, hact₁, hz_P⟩
          rcases he₁ hn_ed₁ with hn_N₁ | hn_I₁
          · exfalso
            have hn_not_bd : n ∉ bd π.S := (hN₁_sub hn_N₁).2
            rcases hd₂_kind with hd₂_D₂ | hd₂_bd
            · rcases hd₂_D₂.2 with ⟨hbd₂, _, _⟩ | ⟨hint₂, hact₂, he₂⟩
              · obtain ⟨m', hm'_t₂, hnm'⟩ :=
                  π.p6_borderPlus hd₂_C hbd₂ hzd₂ ⟨d₁, hd₁_C, hd₂_ne.symm, hzd₁⟩
                exact hnot_bp_of_not_bd hn_not_bd hn_dom
                  (htilde_bd_sub hd₂_C hbd₂ hm'_t₂) hnm'
              · obtain ⟨n', ⟨hn'_t₂, hn'_dom⟩, hEq_nv⟩ :=
                  π.p5 d₂ hd₂_C hint₂ (π.nodeVertex n) hzd₂ ⟨d₁, hd₁_C, hd₂_ne.symm, hzd₁⟩
                have hn_eq : n' = n := π.nodeVertex_injOn hn'_dom hn_dom hEq_nv
                have hn_ed₂ : n ∈ e d₂ := ⟨⟨hn_eq ▸ hn'_t₂, hn_dom⟩, j, hact₂, hz_P⟩
                rcases he₂ hn_ed₂ with hn_N₂ | hn_I₂
                · exact Set.disjoint_left.mp hdisj_N hn_N₁ hn_N₂
                · exact hn_not_bd (hΘ_bd (hI₂_sub hn_I₂).1)
            · obtain ⟨m', hm'_t₂, hnm'⟩ :=
                π.p6_borderPlus hd₂_C hd₂_bd hzd₂ ⟨d₁, hd₁_C, hd₂_ne.symm, hzd₁⟩
              exact hnot_bp_of_not_bd hn_not_bd hn_dom
                (htilde_bd_sub hd₂_C hd₂_bd hm'_t₂) hnm'
          · exact mem_biUnion ⟨hn_I₁, π.Γ.tilde_subset_N hd₁_C hn_t₁⟩ (Or.inr ⟨hn_dom, rfl⟩)
      have hH₂_boundary : ∀ z ∈ Q.walk.support, z ∈ H₂.vertexSet →
          (z ∈ Hc.vertexSet ∨ z ∈ B₁) → z ∈ B₂ := by
        intro z hz_Q hz_H₂ hz_other
        have hz_P : z ∈ (P j).walk.support := hQ_sub hz_Q
        change z ∈ ⋃ d ∈ _, _ at hz_H₂
        rw [mem_iUnion₂] at hz_H₂
        rcases hz_H₂ with ⟨d₂, ⟨hd₂, hd₂_C⟩, hzd₂⟩
        have hex_d₁ : ∃ d₁ ∈ π.Γ.C, d₁ ≠ d₂ ∧ z ∈ (π.cellGraph d₁).vertexSet ∧
            (d₁ ∩ bd π.S).Nonempty := by
          rcases hz_other with hz_Hc | hz_B₁
          · exact ⟨c, hc_C, fun h => hc_not_D₂ (h ▸ hd₂), hz_Hc, hc_bd⟩
          · rw [mem_iUnion₂] at hz_B₁
            rcases hz_B₁ with ⟨m', hm'_I₁, hzm'⟩
            have hm'_bd : m' ∈ π.Γ.N ∩ bd π.S := ⟨hm'_I₁.2, hΘ_bd (hI₁_sub hm'_I₁.1).1⟩
            obtain ⟨d₁, hd₁_C, hd₁_bd, hm'_d₁⟩ := hex_border_cell hm'_bd
            have hzd₁ : z ∈ (π.cellGraph d₁).vertexSet :=
              π.borderPlus_subset_cellGraph hd₁_C hd₁_bd hm'_d₁ hzm'
            have hd₁_ne : d₁ ≠ d₂ := by
              intro hEq
              rcases hd₂.2 with ⟨_, _, ht₂⟩ | ⟨hint, _, _⟩
              · exact Set.disjoint_left.mp hdisj_I hm'_I₁.1 (ht₂ (hEq ▸ hm'_d₁))
              · exact hint (hEq ▸ hd₁_bd)
            exact ⟨d₁, hd₁_C, hd₁_ne, hzd₁, hd₁_bd⟩
        obtain ⟨d₁, hd₁_C, hd₁_ne, hzd₁, hd₁_bd⟩ := hex_d₁
        rcases hd₂.2 with ⟨hbd₂, _, ht₂⟩ | ⟨hint₂, hact₂, he₂⟩
        · obtain ⟨n, hn_t₂, hzn⟩ := π.p6_borderPlus hd₂_C hbd₂ hzd₂ ⟨d₁, hd₁_C, hd₁_ne, hzd₁⟩
          exact mem_biUnion ⟨ht₂ hn_t₂, π.Γ.tilde_subset_N hd₂_C hn_t₂⟩ hzn
        · obtain ⟨n, ⟨hn_t₂, hn_dom⟩, rfl⟩ :=
            π.p5 d₂ hd₂_C hint₂ z hzd₂ ⟨d₁, hd₁_C, hd₁_ne, hzd₁⟩
          have hn_ed₂ : n ∈ e d₂ := ⟨⟨hn_t₂, hn_dom⟩, j, hact₂, hz_P⟩
          rcases he₂ hn_ed₂ with hn_N₂ | hn_I₂
          · exfalso
            have hn_not_bd : n ∉ bd π.S := (hN₂_sub hn_N₂).2
            obtain ⟨m', hm'_t₁, hnm'⟩ :=
              π.p6_borderPlus hd₁_C hd₁_bd hzd₁ ⟨d₂, hd₂_C, hd₁_ne.symm, hzd₂⟩
            exact hnot_bp_of_not_bd hn_not_bd hn_dom
              (htilde_bd_sub hd₁_C hd₁_bd hm'_t₁) hnm'
          · exact mem_biUnion ⟨hn_I₂, π.Γ.tilde_subset_N hd₂_C hn_t₂⟩ (Or.inr ⟨hn_dom, rfl⟩)
      have hint_w₀ : ∀ z ∈ w₀.support, z ≠ Q.first → z ≠ Q.last →
          z ∉ H₁.vertexSet ∩ (H₂ ∪ Hc).vertexSet := by
        intro z hz hzf hzl ⟨hz₁, hz₂⟩
        exact hQ_int z (hw₀_sup ▸ hz) hzf hzl
          (Or.inl (hH₁_boundary z (hw₀_sup ▸ hz) hz₁ (Or.inl hz₂)))
      have hw_2c : ∃ w₂c : (H₂ ∪ Hc).skeleton.Walk Q.first Q.last,
          w₂c.support = Q.walk.support := by
        rcases walk_in_left_or_right_of_internal_disjoint hdisjE_1_2c w₀ hw₀_path hint_w₀ with
          ⟨w₁, _⟩ | ⟨w₂c, hw₂c_sup⟩
        · exfalso
          have ht_H₁ : Q.last ∈ H₁.vertexSet :=
            (walk_endpoints_mem_vertexSet_of_ne w₁ hst).2
          have ht_B₁ : Q.last ∈ B₁ :=
            hH₁_boundary Q.last (SimpleGraph.Walk.end_mem_support Q.walk) ht_H₁
              (Or.inr Q.last_mem)
          exact hQ_no_inter Q.last (SimpleGraph.Walk.end_mem_support Q.walk) ⟨ht_B₁, Q.last_mem⟩
        · exact ⟨w₂c, hw₂c_sup.trans hw₀_sup⟩
      obtain ⟨w₂c, hw₂c_sup⟩ := hw_2c
      have hw₂c_path : w₂c.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hw₂c_sup]
        exact Q.isPath.support_nodup
      have hint_w₂c : ∀ z ∈ w₂c.support, z ≠ Q.first → z ≠ Q.last →
          z ∉ H₂.vertexSet ∩ Hc.vertexSet := by
        intro z hz hzf hzl ⟨hz₂, hzc⟩
        exact hQ_int z (hw₂c_sup ▸ hz) hzf hzl
          (Or.inr (hH₂_boundary z (hw₂c_sup ▸ hz) hz₂ (Or.inl hzc)))
      have hwc : ∃ wc : Hc.skeleton.Walk Q.first Q.last, wc.support = Q.walk.support := by
        rcases walk_in_left_or_right_of_internal_disjoint hdisjE_2_c w₂c hw₂c_path hint_w₂c with
          ⟨w₂, _⟩ | ⟨wc, hwc_sup⟩
        · exfalso
          have hs_H₂ : Q.first ∈ H₂.vertexSet :=
            (walk_endpoints_mem_vertexSet_of_ne w₂ hst).1
          have hs_B₂ : Q.first ∈ B₂ :=
            hH₂_boundary Q.first (SimpleGraph.Walk.start_mem_support Q.walk) hs_H₂
              (Or.inr Q.first_mem)
          exact hQ_no_inter Q.first (SimpleGraph.Walk.start_mem_support Q.walk) ⟨Q.first_mem, hs_B₂⟩
        · exact ⟨wc, hwc_sup.trans hw₂c_sup⟩
      obtain ⟨wc, hwc_sup⟩ := hwc
      have hwc_path : wc.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hwc_sup]
        exact Q.isPath.support_nodup
      obtain ⟨hs_Hc, ht_Hc⟩ := walk_endpoints_mem_vertexSet_of_ne wc hst
      have hs_m₁ : Q.first ∈ π.borderPlus m₁ := by
        have hs_B₁ := Q.first_mem
        rw [mem_iUnion₂] at hs_B₁
        rcases hs_B₁ with ⟨n, hn_I₁, hsn⟩
        by_cases hnm₁ : n = m₁
        · exact hnm₁ ▸ hsn
        · have hn_bd : n ∈ π.Γ.N ∩ bd π.S := ⟨hn_I₁.2, hΘ_bd (hI₁_sub hn_I₁.1).1⟩
          obtain ⟨d₁, hd₁_C, hd₁_bd, hn_d₁⟩ := hex_border_cell hn_bd
          have hsd₁ : Q.first ∈ (π.cellGraph d₁).vertexSet :=
            π.borderPlus_subset_cellGraph hd₁_C hd₁_bd hn_d₁ hsn
          have hd₁_ne_c : d₁ ≠ c := by
            intro hEq
            have hn_tc : n ∈ ({m₁, m₂} : Set π.S) := htilde_c ▸ hEq ▸ hn_d₁
            rcases hn_tc with rfl | rfl
            · exact hnm₁ rfl
            · exact Set.disjoint_left.mp hdisj_I hn_I₁.1 hm₂_I₂
          obtain ⟨m', hm'_tc, hsm'⟩ :=
            π.p6_borderPlus hc_C hc_bd hs_Hc ⟨d₁, hd₁_C, hd₁_ne_c, hsd₁⟩
          rw [htilde_c] at hm'_tc
          rcases hm'_tc with rfl | rfl
          · exact hsm'
          · exfalso
            exact hQ_no_inter Q.first (SimpleGraph.Walk.start_mem_support Q.walk)
              ⟨Q.first_mem, hbp_m₂_sub_B₂ hsm'⟩
      have ht_m₂ : Q.last ∈ π.borderPlus m₂ := by
        have ht_B₂ := Q.last_mem
        rw [mem_iUnion₂] at ht_B₂
        rcases ht_B₂ with ⟨n', hn'_I₂, htn'⟩
        by_cases hn'm₂ : n' = m₂
        · exact hn'm₂ ▸ htn'
        · have hn'_bd : n' ∈ π.Γ.N ∩ bd π.S := ⟨hn'_I₂.2, hΘ_bd (hI₂_sub hn'_I₂.1).1⟩
          obtain ⟨d₂, hd₂_C, hd₂_bd, hn'_d₂⟩ := hex_border_cell hn'_bd
          have htd₂ : Q.last ∈ (π.cellGraph d₂).vertexSet :=
            π.borderPlus_subset_cellGraph hd₂_C hd₂_bd hn'_d₂ htn'
          have hd₂_ne_c : d₂ ≠ c := by
            intro hEq
            have hn'_tc : n' ∈ ({m₁, m₂} : Set π.S) := htilde_c ▸ hEq ▸ hn'_d₂
            rcases hn'_tc with rfl | rfl
            · exact Set.disjoint_left.mp hdisj_I hm₁_I₁ hn'_I₂.1
            · exact hn'm₂ rfl
          obtain ⟨m', hm'_tc, htm'⟩ :=
            π.p6_borderPlus hc_C hc_bd ht_Hc ⟨d₂, hd₂_C, hd₂_ne_c, htd₂⟩
          rw [htilde_c] at hm'_tc
          rcases hm'_tc with rfl | rfl
          · exfalso
            exact hQ_no_inter Q.last (SimpleGraph.Walk.end_mem_support Q.walk)
              ⟨hbp_m₁_sub_B₁ htm', Q.last_mem⟩
          · exact htm'
      refine ⟨⟨Q.first, Q.last, wc, hwc_path, hs_m₁, ht_m₂⟩, ?_, Q.first_mem, Q.last_mem⟩
      intro z hz
      exact hQ_sub (hwc_sup ▸ hz)
  let Q' : Fin (p + 1) → PathFromTo (π.cellGraph c).skeleton (π.borderPlus m₁) (π.borderPlus m₂) :=
    fun j => Classical.choose (hclaim j)
  have hQ'_sub : ∀ j, {z | z ∈ (Q' j).walk.support} ⊆ {z | z ∈ (P j).walk.support} :=
    fun j => (Classical.choose_spec (hclaim j)).1
  have hQ'_disj : Pairwise fun i j =>
      Disjoint {z | z ∈ (Q' i).walk.support} {z | z ∈ (Q' j).walk.support} :=
    fun _ _ hij => (hP_disj hij).mono (hQ'_sub _) (hQ'_sub _)
  have hinj_Q'_first : Function.Injective (fun j => (Q' j).first) := by
    intro i j hij
    change (Q' i).first = (Q' j).first at hij
    by_contra hne_ij
    have hi_mem : (Q' j).first ∈ {z | z ∈ (Q' i).walk.support} :=
      hij ▸ SimpleGraph.Walk.start_mem_support (Q' i).walk
    exact Set.disjoint_left.mp (hQ'_disj hne_ij) hi_mem
      (SimpleGraph.Walk.start_mem_support (Q' j).walk)
  have hinj_Q'_last : Function.Injective (fun j => (Q' j).last) := by
    intro i j hij
    change (Q' i).last = (Q' j).last at hij
    by_contra hne_ij
    have hi_mem : (Q' j).last ∈ {z | z ∈ (Q' i).walk.support} :=
      hij ▸ SimpleGraph.Walk.end_mem_support (Q' i).walk
    exact Set.disjoint_left.mp (hQ'_disj hne_ij) hi_mem
      (SimpleGraph.Walk.end_mem_support (Q' j).walk)
  have hm₁_bd : m₁ ∈ π.Γ.N ∩ bd π.S := ⟨hm₁_mem.1, hΘ_bd hm₁_mem.2.1⟩
  have hm₂_bd : m₂ ∈ π.Γ.N ∩ bd π.S := ⟨hm₂_mem.1, hΘ_bd hm₂_mem.2.1⟩
  have hm₁_tc : m₁ ∈ tilde c := htilde_c ▸ mem_insert _ _
  have hm₂_tc : m₂ ∈ tilde c := htilde_c ▸ mem_insert_of_mem _ (mem_singleton _)
  have hcw_le : π.cellWarp c ≤ p := (π.cellWarp_le_warpAt hc_C hc_Θ).trans hwarp
  have hspec_c := π.cellWarp_spec hc_C hc_bd m₁ hm₁_tc m₂ hm₂_tc hm_ne
  have hbp_m₁_le : (π.borderPlus m₁).ncard ≤ π.cellWarp c + 1 :=
    (π.ncard_borderPlus_le hm₁_bd).trans (Nat.add_le_add_right hspec_c.1 1)
  have hbp_m₂_le : (π.borderPlus m₂).ncard ≤ π.cellWarp c + 1 :=
    (π.ncard_borderPlus_le hm₂_bd).trans (Nat.add_le_add_right hspec_c.2.1 1)
  have hbp_m₁_ge : p + 1 ≤ (π.borderPlus m₁).ncard := by
    have hsub : Set.range (fun j => (Q' j).first) ⊆ π.borderPlus m₁ := by
      rintro _ ⟨j, rfl⟩; exact (Q' j).first_mem
    have hcard_r : (Set.range (fun j => (Q' j).first)).ncard = p + 1 := by
      rw [ncard_range_of_injective hinj_Q'_first, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard_r ▸ ncard_le_ncard hsub (π.borderPlus_finite hm₁_bd)
  have hbp_m₂_ge : p + 1 ≤ (π.borderPlus m₂).ncard := by
    have hsub : Set.range (fun j => (Q' j).last) ⊆ π.borderPlus m₂ := by
      rintro _ ⟨j, rfl⟩; exact (Q' j).last_mem
    have hcard_r : (Set.range (fun j => (Q' j).last)).ncard = p + 1 := by
      rw [ncard_range_of_injective hinj_Q'_last, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard_r ▸ ncard_le_ncard hsub (π.borderPlus_finite hm₂_bd)
  have hcw_eq : π.cellWarp c = p := by omega
  have hlink_c : Portrayal.LinkagePairs (π.cellGraph c).skeleton
      (π.borderPlus m₁) (π.borderPlus m₂) (p + 1) (π.nodeVertex m₁) (π.nodeVertex m₂) := by
    have h1 : (π.borderPlus m₁).ncard = π.cellWarp c + 1 := by omega
    have h2 : (π.borderPlus m₂).ncard = π.cellWarp c + 1 := by omega
    have h0 := hspec_c.2.2 h1 h2
    rwa [hcw_eq] at h0
  have hm₂_dom : m₂ ∈ π.domγ := by
    by_contra hm₂_not
    have hbp_eq : π.borderPlus m₂ = π.borderSet m₂ := by
      ext v; simp [Portrayal.borderPlus, hm₂_not]
    rw [hbp_eq] at hbp_m₂_ge
    have := hspec_c.2.1
    omega
  obtain ⟨j₁, hj₁_first, hj₁_last⟩ := hlink_c Q' hQ'_disj
  have hj₁_eq_j₀ : j₁ = j₀ := by
    by_contra hne_j
    exact Set.disjoint_left.mp (hP_disj hne_j)
      (hQ'_sub j₁ (hj₁_first ▸ SimpleGraph.Walk.start_mem_support (Q' j₁).walk))
      hP_m₁.2
  have hm₂_in_P₀ : π.nodeVertex m₂ ∈ (P j₀).walk.support :=
    hj₁_eq_j₀ ▸ hQ'_sub j₁ (hj₁_last ▸ SimpleGraph.Walk.end_mem_support (Q' j₁).walk)
  exact hP_m₂ ⟨hm₂_dom, hm₂_in_P₀⟩

end PaperLib.GraphMinor.GM17
end
