/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S12Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.IndentMain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CliqueDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bProved

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S12`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S12Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.GM19
open PaperLib.GraphMinor.Hypergraph
universe u v

/-- The heart of (12.3): adding `e` to the cell `c` does not raise the warp of `c`. The paper's step
"Consequently `c` borders `Θ`" (page 199) uses that `β(n)` misses the image of `γ` for each border
node `n`, which is (9.7) when `π` is true. We take this as a condition, since (12.4) also uses this
result for a portrayal made by (7.2), which need not be true. -/
theorem addEdgePortrayal_cellWarp {α : Type u} {β : Type v} {G : Hypergraph α β} {e : β}
    (he : e ∈ G.edgeSet) (hK : IsClique (G.deleteEdges {e}) (G.ends e))
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle (G.deleteEdges {e}) θ 𝒯) (hθ : 2 * p + 8 < θ)
    (π : Portrayal (G.deleteEdges {e})) (hcentral : π.IsCentral 𝒯)
    (hred6 : π.IsRedundant 𝒯 θ 6) (hwarp : π.warp ≤ p)
    (hdisj : ∀ n ∈ π.Γ.N ∩ bd π.S, Disjoint (π.borderSet n) (π.nodeVertex '' π.domγ))
    {c : Set π.S} (hc : c ∈ π.Γ.C) (hends : G.ends e ⊆ (π.cellGraph c).vertexSet)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hcΘ : (c ∩ Θ).Nonempty) :
    (addEdgePortrayal π hc he hends).cellWarp c = π.cellWarp c := by
  classical
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbd_c : (c ∩ bd π.S).Nonempty := hcΘ.mono (inter_subset_inter_right _ hΘ_bd)
  have hsk_le : (π.cellGraph c).skeleton ≤ ((addEdgePortrayal π hc he hends).cellGraph
      c).skeleton := by
    intro u v ⟨hne, f, hfu, hfv⟩
    refine ⟨hne, f, ?_, ?_⟩ <;>
    · dsimp only [addEdgePortrayal, addEdgeCell]
      rw [ite_eq_left rfl]
      exact Or.inl ‹_›
  have hform : ∀ r, (addEdgePortrayal π hc he hends).CellWarpLE c r ↔ ∀ n₁ ∈ tilde c, ∀ n₂ ∈
      tilde c, n₁ ≠ n₂ →
      (π.borderSet n₁).ncard ≤ r ∧ (π.borderSet n₂).ncard ≤ r ∧
      ((π.borderPlus n₁).ncard = r + 1 → (π.borderPlus n₂).ncard = r + 1 →
        Portrayal.LinkagePairs ((addEdgePortrayal π hc he hends).cellGraph c).skeleton
            (π.borderPlus n₁)
          (π.borderPlus n₂) (r + 1) (π.nodeVertex n₁) (π.nodeVertex n₂)) := fun _ => Iff.rfl
  have hle_iff : ∀ r : ℕ, (addEdgePortrayal π hc he hends).CellWarpLE c r → π.CellWarpLE c r := by
    intro r h
    rw [hform] at h
    intro n₁ hn₁ n₂ hn₂ hne
    obtain ⟨h1, h2, h3⟩ := h n₁ hn₁ n₂ hn₂ hne
    refine ⟨h1, h2, fun hb₁ hb₂ P hP => ?_⟩
    let P' : Fin (r + 1) →
        PathFromTo ((addEdgePortrayal π hc he hends).cellGraph c).skeleton
            ((addEdgePortrayal π hc he hends).borderPlus n₁)
            ((addEdgePortrayal π hc he hends).borderPlus n₂) := fun i =>
      { first := (P i).first
        last := (P i).last
        walk := (P i).walk.map (SimpleGraph.Hom.ofLE hsk_le)
        isPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact (P i).isPath.support_nodup.map (fun _ _ h => h)
        first_mem := (P i).first_mem
        last_mem := (P i).last_mem }
    have hP' : Pairwise fun i j =>
        Disjoint {z | z ∈ (P' i).walk.support} {z | z ∈ (P' j).walk.support} := by
      intro i j hij
      dsimp [P']
      rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map,
        show (⇑(SimpleGraph.Hom.ofLE hsk_le) : α → α) = id from rfl]
      simp only [List.map_id]
      exact hP hij
    exact h3 hb₁ hb₂ P' hP'
  set q₀ := π.cellWarp c
  set q := π.warpAt Θ
  have hq₀_le_q : q₀ ≤ q := π.cellWarp_le_warpAt hc hcΘ
  obtain ⟨u₀, v₀, hne_uv₀, htilde_c, _, _, hu₀_mem, hv₀_mem⟩ :=
    π.Γ.border_cell_exists_ends hc hbd_c
  have hex_le : ∃ r, (addEdgePortrayal π hc he hends).CellWarpLE c r := by
    refine ⟨(π.borderSet u₀).ncard + (π.borderSet v₀).ncard + 1,
      (hform _).2 fun n₁ hn₁ n₂ hn₂ _ => ?_⟩
    have hn₁' : n₁ ∈ ({u₀, v₀} : Set π.S) := htilde_c ▸ hn₁
    have hn₂' : n₂ ∈ ({u₀, v₀} : Set π.S) := htilde_c ▸ hn₂
    have hb₁_le : (π.borderSet n₁).ncard ≤ (π.borderSet u₀).ncard + (π.borderSet v₀).ncard := by
      rcases hn₁' with rfl | rfl <;> omega
    have hb₂_le : (π.borderSet n₂).ncard ≤ (π.borderSet u₀).ncard + (π.borderSet v₀).ncard := by
      rcases hn₂' with rfl | rfl <;> omega
    refine ⟨by omega, by omega, fun hcard₁ _ => ?_⟩
    exfalso
    have hn₁_mem : n₁ ∈ π.Γ.N ∩ bd π.S := by rcases hn₁' with rfl | rfl <;> assumption
    have hbp_le := π.ncard_borderPlus_le hn₁_mem
    change (π.borderPlus n₁).ncard = _ at hcard₁
    omega
  have hge : q₀ ≤ (addEdgePortrayal π hc he hends).cellWarp c :=
    Nat.sInf_le (hle_iff ((addEdgePortrayal π hc he hends).cellWarp c)
        (Nat.sInf_mem (s := {r | (addEdgePortrayal π hc he hends).CellWarpLE c r}) hex_le))
  suffices hle_q₀ : (addEdgePortrayal π hc he hends).CellWarpLE c q₀ from
    le_antisymm (Nat.sInf_le hle_q₀) hge
  refine (hform _).2 ?_
  intro n₁ hn₁ n₂ hn₂ hne12
  have hspec := π.cellWarp_spec hc hbd_c n₁ hn₁ n₂ hn₂ hne12
  refine ⟨hspec.1, hspec.2.1, fun hb₁ hb₂ P hP => ?_⟩
  by_contra hnot_pair
  have hn₁' : n₁ ∈ ({u₀, v₀} : Set π.S) := htilde_c ▸ hn₁
  have hn₂' : n₂ ∈ ({u₀, v₀} : Set π.S) := htilde_c ▸ hn₂
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := by rcases hn₁' with rfl | rfl <;> assumption
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := by rcases hn₂' with rfl | rfl <;> assumption
  -- Since `π.CellWarpLE c q₀` holds, some path `P i₀` is not a walk in `(π.cellGraph c).skeleton`
  have hex_not_walk : ∃ i₀ : Fin (q₀ + 1),
      ¬ ∃ w₀ : (π.cellGraph c).skeleton.Walk (P i₀).first (P i₀).last,
        w₀.support = (P i₀).walk.support := by
    by_contra! hall_walk
    choose w₀ hw₀_sup using hall_walk
    let P₀ : Fin (q₀ + 1) →
        PathFromTo (π.cellGraph c).skeleton (π.borderPlus n₁) (π.borderPlus n₂) := fun i =>
      { first := (P i).first
        last := (P i).last
        walk := w₀ i
        isPath := by
          rw [SimpleGraph.Walk.isPath_def, hw₀_sup i]
          exact (P i).isPath.support_nodup
        first_mem := (P i).first_mem
        last_mem := (P i).last_mem }
    have hP₀_disj : Pairwise fun i j =>
        Disjoint {z | z ∈ (P₀ i).walk.support} {z | z ∈ (P₀ j).walk.support} := by
      intro i j hij
      dsimp [P₀]
      rw [hw₀_sup i, hw₀_sup j]
      exact hP hij
    exact hnot_pair (hspec.2.2 hb₁ hb₂ P₀ hP₀_disj)
  obtain ⟨i₀, hi₀_not⟩ := hex_not_walk
  obtain ⟨v₁, hv₁_sup, v₂, hv₂_sup, hadj', hnot_adj⟩ :=
    exists_adj_not_adj_of_not_walk (P i₀).walk hi₀_not
  have hv_ends : v₁ ≠ v₂ ∧ v₁ ∈ G.ends e ∧ v₂ ∈ G.ends e := by
    rcases hadj' with ⟨hne_v, f, hfv₁, hfv₂⟩
    have hno : ∀ {g : β} {v : α}, (π.cellGraph c).Inc g v → g ≠ e := fun h hg =>
      ((π.cellGraph_le c hc).edgeSet_subset ((π.cellGraph c).edge_mem_of_inc h)).2
        (mem_singleton_iff.2 hg)
    dsimp only [addEdgePortrayal, addEdgeCell] at hfv₁ hfv₂
    rw [ite_eq_left rfl] at hfv₁ hfv₂
    rcases hfv₁ with hfv₁ | ⟨hfe, hfv₁⟩
    · rcases hfv₂ with hfv₂ | ⟨hfe, _⟩
      · exact False.elim (hnot_adj ⟨hne_v, f, hfv₁, hfv₂⟩)
      · exact False.elim (hno hfv₁ hfe)
    · rcases hfv₂ with hfv₂ | ⟨_, hfv₂⟩
      · exact False.elim (hno hfv₂ hfe)
      · exact ⟨hne_v, hfe ▸ hfv₁, hfe ▸ hfv₂⟩
  obtain ⟨hne_v, hv₁_e, hv₂_e⟩ := hv_ends
  have hv₁_c : v₁ ∈ (π.cellGraph c).vertexSet := hends hv₁_e
  have hv₂_c : v₂ ∈ (π.cellGraph c).vertexSet := hends hv₂_e
  obtain ⟨_, f', hf'₁, hf'₂⟩ := hK.2 v₁ hv₁_e v₂ hv₂_e hne_v
  obtain ⟨c', hc', hf'c'⟩ := π.p1_edge f' ((G.deleteEdges {e}).edge_mem_of_inc hf'₁)
  have hv₁_c' : v₁ ∈ (π.cellGraph c').vertexSet :=
    (π.cellGraph c').vertex_mem_of_inc ((inc_iff_of_le (π.cellGraph_le c' hc') hf'c').mpr hf'₁)
  have hv₂_c' : v₂ ∈ (π.cellGraph c').vertexSet :=
    (π.cellGraph c').vertex_mem_of_inc ((inc_iff_of_le (π.cellGraph_le c' hc') hf'c').mpr hf'₂)
  have hne_c' : c' ≠ c := by
    intro h
    rw [h] at hf'c'
    exact hnot_adj ⟨hne_v, f',
      (inc_iff_of_le (π.cellGraph_le c hc) hf'c').mpr hf'₁,
      (inc_iff_of_le (π.cellGraph_le c hc) hf'c').mpr hf'₂⟩
  have htilde_pair : tilde c = {n₁, n₂} := by
    have hsub_pair : ({n₁, n₂} : Set π.S) ⊆ tilde c := by
      rintro x (rfl | rfl) <;> assumption
    exact (eq_of_subset_of_ncard_le hsub_pair
      (by rw [ncard_pair hne12, (π.Γ.border_cell c hc hbd_c).1])
      (π.Γ.finite_tilde_cell hc)).symm
  have hv₁_bp12 : v₁ ∈ π.borderPlus n₁ ∪ π.borderPlus n₂ := by
    obtain ⟨n, hnt, hbp⟩ := π.p6 c hc hbd_c v₁ hv₁_c ⟨c', hc', hne_c', hv₁_c'⟩
    rcases (htilde_pair ▸ hnt : n ∈ ({n₁, n₂} : Set π.S)) with rfl | rfl
    · exact Or.inl hbp
    · exact Or.inr hbp
  have hv₂_bp12 : v₂ ∈ π.borderPlus n₁ ∪ π.borderPlus n₂ := by
    obtain ⟨n, hnt, hbp⟩ := π.p6 c hc hbd_c v₂ hv₂_c ⟨c', hc', hne_c', hv₂_c'⟩
    rcases (htilde_pair ▸ hnt : n ∈ ({n₁, n₂} : Set π.S)) with rfl | rfl
    · exact Or.inl hbp
    · exact Or.inr hbp
  have hbp₁_fin : (π.borderPlus n₁).Finite := π.borderPlus_finite hn₁_bd
  have hbp₂_fin : (π.borderPlus n₂).Finite := π.borderPlus_finite hn₂_bd
  have hv₁_end : v₁ = (P i₀).first ∨ v₁ = (P i₀).last := by
    rcases hv₁_bp12 with h1 | h2
    · exact Or.inl (eq_first_of_mem_support_of_linkage hbp₁_fin hb₁ P hP hv₁_sup h1)
    · exact Or.inr (eq_last_of_mem_support_of_linkage hbp₂_fin hb₂ P hP hv₁_sup h2)
  have hv₂_end : v₂ = (P i₀).first ∨ v₂ = (P i₀).last := by
    rcases hv₂_bp12 with h1 | h2
    · exact Or.inl (eq_first_of_mem_support_of_linkage hbp₁_fin hb₁ P hP hv₂_sup h1)
    · exact Or.inr (eq_last_of_mem_support_of_linkage hbp₂_fin hb₂ P hP hv₂_sup h2)
  set u₁ := (P i₀).first
  set u₂ := (P i₀).last
  have hu₁_ne_u₂ : u₁ ≠ u₂ := by
    rcases hv₁_end with h1 | h1 <;> rcases hv₂_end with h2 | h2
    · exact False.elim (hne_v (h1.trans h2.symm))
    · exact h1 ▸ h2 ▸ hne_v
    · exact h1 ▸ h2 ▸ hne_v.symm
    · exact False.elim (hne_v (h1.trans h2.symm))
  have hu_pair : ({u₁, u₂} : Set α) = {v₁, v₂} := by
    rcases hv₁_end with h1 | h1 <;> rcases hv₂_end with h2 | h2
    · exact False.elim (hne_v (h1.trans h2.symm))
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
    · exact False.elim (hne_v (h1.trans h2.symm))
  have hu₁_bp₁ : u₁ ∈ π.borderPlus n₁ := (P i₀).first_mem
  have hu₂_bp₂ : u₂ ∈ π.borderPlus n₂ := (P i₀).last_mem
  have hu₁_not_bp₂ : u₁ ∉ π.borderPlus n₂ := fun h =>
    hu₁_ne_u₂ (eq_last_of_mem_support_of_linkage hbp₂_fin hb₂ P hP
      (SimpleGraph.Walk.start_mem_support _) h)
  have hu₂_not_bp₁ : u₂ ∉ π.borderPlus n₁ := fun h =>
    hu₁_ne_u₂.symm (eq_first_of_mem_support_of_linkage hbp₁_fin hb₁ P hP
      (SimpleGraph.Walk.end_mem_support _) h)
  have hu₁_c : u₁ ∈ (π.cellGraph c).vertexSet := by
    have : u₁ ∈ ({v₁, v₂} : Set α) := hu_pair ▸ mem_insert _ _
    rcases this with rfl | rfl <;> assumption
  have hu₂_c : u₂ ∈ (π.cellGraph c).vertexSet := by
    have : u₂ ∈ ({v₁, v₂} : Set α) := hu_pair ▸ mem_insert_of_mem _ (mem_singleton _)
    rcases this with rfl | rfl <;> assumption
  have hu₁_c' : u₁ ∈ (π.cellGraph c').vertexSet := by
    have : u₁ ∈ ({v₁, v₂} : Set α) := hu_pair ▸ mem_insert _ _
    rcases this with rfl | rfl <;> assumption
  have hu₂_c' : u₂ ∈ (π.cellGraph c').vertexSet := by
    have : u₂ ∈ ({v₁, v₂} : Set α) := hu_pair ▸ mem_insert_of_mem _ (mem_singleton _)
    rcases this with rfl | rfl <;> assumption
  -- At least one of `u₁ ∈ π.borderSet n₁` or `u₂ ∈ π.borderSet n₂` holds
  have hex_bs : u₁ ∈ π.borderSet n₁ ∨ u₂ ∈ π.borderSet n₂ := by
    rcases hu₁_bp₁ with h1 | ⟨_, hEq1⟩
    · exact Or.inl h1
    · rcases hu₂_bp₂ with h2 | ⟨_, hEq2⟩
      · exact Or.inr h2
      · exact False.elim (hnot_pair ⟨i₀, hEq1, hEq2⟩)
  -- Deduce `c'` is a border cell bordering `Θ`
  have hbd_c' : (c' ∩ bd π.S).Nonempty := by
    by_contra hint_c'
    rcases hex_bs with hu₁_bs | hu₂_bs
    · obtain ⟨m, ⟨_, hm_dom⟩, hm_eq⟩ :=
        π.p5 c' hc' hint_c' u₁ hu₁_c' ⟨c, hc, hne_c'.symm, hu₁_c⟩
      exact Set.disjoint_left.mp (hdisj n₁ hn₁_bd) hu₁_bs ⟨m, hm_dom, hm_eq⟩
    · obtain ⟨m, ⟨_, hm_dom⟩, hm_eq⟩ :=
        π.p5 c' hc' hint_c' u₂ hu₂_c' ⟨c, hc, hne_c'.symm, hu₂_c⟩
      exact Set.disjoint_left.mp (hdisj n₂ hn₂_bd) hu₂_bs ⟨m, hm_dom, hm_eq⟩
  obtain ⟨Θ', hΘ', hc'Θ', htilde_c'_Θ'⟩ := π.Γ.exists_cuff_of_border_cell hc' hbd_c'
  have hΘ'_bd : Θ' ⊆ bd π.S := by
    rcases hΘ' with ⟨y₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) y₀
  have htilde_c_Θ : tilde c ⊆ π.Γ.N ∩ Θ := (π.Γ.border_cell_subset_cuff hc hΘ hcΘ).2.2.2.1
  have hΘ'_eq_Θ : Θ' = Θ := by
    obtain ⟨n', hn'_t, hu₁_bp'⟩ := π.p6 c' hc' hbd_c' u₁ hu₁_c' ⟨c, hc, hne_c'.symm, hu₁_c⟩
    have hn'_Θ' : n' ∈ π.Γ.N ∩ Θ' := htilde_c'_Θ' hn'_t
    obtain ⟨Θ₀, hΘ₀, hn₁Θ₀, hn'Θ₀⟩ := π.cuff_eq_of_borderPlus_inter_nonempty
      hn₁_bd ⟨hn'_Θ'.1, hΘ'_bd hn'_Θ'.2⟩ hu₁_bp₁ hu₁_bp'
    have h1 : Θ₀ = Θ := cuffs_eq_of_nonempty_inter hΘ₀ hΘ ⟨n₁, hn₁Θ₀, (htilde_c_Θ hn₁).2⟩
    have h2 : Θ₀ = Θ' := cuffs_eq_of_nonempty_inter hΘ₀ hΘ' ⟨n', hn'Θ₀, hn'_Θ'.2⟩
    exact h2.symm.trans h1
  have hc'Θ : (c' ∩ Θ).Nonempty := hΘ'_eq_Θ ▸ hc'Θ'
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  obtain ⟨E⟩ := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
  have hc_range : c ∈ Set.range E.cell := by rw [E.range_cell]; exact ⟨hc, hcΘ⟩
  have hc'_range : c' ∈ Set.range E.cell := by rw [E.range_cell]; exact ⟨hc', hc'Θ⟩
  obtain ⟨j₀, hj₀⟩ := hc_range
  obtain ⟨j, hj⟩ := hc'_range
  subst hj₀ hj
  have hne_j : j ≠ j₀ := fun h => hne_c' (congrArg E.cell h)
  have hk0 : 0 < (π.Γ.N ∩ Θ).ncard := Nat.lt_of_lt_of_le (by decide) E.two_le
  have hn₁_ends : n₁ = E.node j₀ ∨ n₁ = E.node (cyclicSucc hk0 j₀) := by
    have h := hn₁
    rw [E.cell_tilde j₀] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton_iff.mp h)
  have hn₂_ends : n₂ = E.node j₀ ∨ n₂ = E.node (cyclicSucc hk0 j₀) := by
    have h := hn₂
    rw [E.cell_tilde j₀] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton_iff.mp h)
  have hclaim1 : ∀ n ∈ π.Γ.N ∩ Θ, (({u₁, u₂} : Set α) ∩ π.borderPlus n).Nonempty := by
    intro n hn
    have hn_range : n ∈ Set.range E.node := by rw [E.range_node]; exact hn
    rcases hn_range with ⟨i, rfl⟩
    rcases hn₁_ends with hn₁_eq | hn₁_eq <;> rcases hn₂_ends with hn₂_eq | hn₂_eq
    · exact False.elim (hne12 (hn₁_eq.trans hn₂_eq.symm))
    · rw [hn₁_eq] at hu₁_bp₁ hu₂_not_bp₁
      rw [hn₂_eq] at hu₂_bp₂ hu₁_not_bp₂
      exact borderPlus_nonempty_of_two_ends_in_other_cell π E hne_j
        hu₁_bp₁ hu₁_not_bp₂ hu₂_bp₂ hu₂_not_bp₁ hu₁_c hu₂_c hu₁_c' hu₂_c' i
    · rw [hn₁_eq] at hu₁_bp₁ hu₂_not_bp₁
      rw [hn₂_eq] at hu₂_bp₂ hu₁_not_bp₂
      rw [Set.pair_comm]
      exact borderPlus_nonempty_of_two_ends_in_other_cell π E hne_j
        hu₂_bp₂ hu₂_not_bp₁ hu₁_bp₁ hu₁_not_bp₂ hu₂_c hu₁_c hu₂_c' hu₁_c' i
    · exact False.elim (hne12 (hn₁_eq.trans hn₂_eq.symm))
  have hX_sub : ({u₁, u₂} : Set α) ⊆ (G.deleteEdges {e}).vertexSet := by
    rintro x (rfl | rfl)
    · exact (π.cellGraph_le (E.cell j₀) hc).vertexSet_subset hu₁_c
    · exact (π.cellGraph_le (E.cell j₀) hc).vertexSet_subset hu₂_c
  have hX_card : 3 * ({u₁, u₂} : Set α).ncard ≤ 6 := by
    rw [ncard_pair hu₁_ne_u₂]
  have hp_pos : 1 ≤ p :=
    (theorem_5_1_proof π hcentral (hred6.isZeroRedundant h𝒯) hΘ).trans
      ((π.warpAt_le_warp hΘ).trans hwarp)
  exact theorem_6_6_proof h𝒯 π hcentral hwarp hred6 (by omega) hΘ
    hX_sub hX_card hclaim1

theorem addEdgePortrayal_central_resembles
    {α : Type u} {β : Type v} {G : Hypergraph α β} {e : β} (he : e ∈ G.edgeSet)
    (hK : IsClique (G.deleteEdges {e}) (G.ends e))
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle (G.deleteEdges {e}) θ 𝒯) (hθ : 2 * p + 8 < θ)
    (π : Portrayal (G.deleteEdges {e})) (hcentral : π.IsCentral 𝒯)
    (hred : π.IsRedundant 𝒯 θ 6) (hwarp : π.warp ≤ p)
    (hdisj : ∀ n ∈ π.Γ.N ∩ bd π.S, Disjoint (π.borderSet n) (π.nodeVertex '' π.domγ))
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hends : G.ends e ⊆ (π.cellGraph c₀).vertexSet) :
    (addEdgePortrayal π hc₀ he hends).IsCentral (inducedSubhypergraphTangle G (G.deleteEdges {e}) 𝒯
        θ) ∧
      (addEdgePortrayal π hc₀ he hends).Resembles π := by
  classical
  refine ⟨addEdgePortrayal_central he h𝒯 (by omega) π hcentral hwarp hc₀ hends,
    Homeomorph.refl π.S, fun Θ hΘ => ?_⟩
  refine Eq.trans ?_ (congrArg π.warpAt (image_id Θ).symm)
  have hcellWarp_eq : ∀ c ∈ π.Γ.C, (c ∩ Θ).Nonempty →
      (addEdgePortrayal π hc₀ he hends).cellWarp c = π.cellWarp c := by
    intro c hc hcΘ
    by_cases hcc₀ : c = c₀
    · subst hcc₀
      exact addEdgePortrayal_cellWarp he hK h𝒯 hθ π hcentral hred hwarp hdisj hc hends hΘ hcΘ
    · have hcellG_c : (addEdgePortrayal π hc₀ he hends).cellGraph c = π.cellGraph c :=
          ite_eq_right hcc₀
      unfold Portrayal.cellWarp Portrayal.CellWarpLE
      rw [hcellG_c]
      rfl
  change sSup
      {r : ℕ | ∃ c ∈ π.Γ.C, (c ∩ Θ).Nonempty ∧ r = (addEdgePortrayal π hc₀ he hends).cellWarp c} =
    sSup {r : ℕ | ∃ c ∈ π.Γ.C, (c ∩ Θ).Nonempty ∧ r = π.cellWarp c}
  congr 1
  ext r
  exact ⟨fun ⟨c, hc, hcΘ, hr⟩ => ⟨c, hc, hcΘ, hr.trans (hcellWarp_eq c hc hcΘ)⟩,
    fun ⟨c, hc, hcΘ, hr⟩ => ⟨c, hc, hcΘ, hr.trans (hcellWarp_eq c hc hcΘ).symm⟩⟩

/-- **Graph Minors XVII, (12.3)** (page 199): "Let $e$ be an edge of a hypergraph $G$, and let $K$
be the set of ends of $e$. Let $K$ be a clique of $G \setminus e$. Let $\mathscr{T}$ be a tangle in
$G \setminus e$ of order $> 2p+8$, inducing a tangle $\mathscr{T}'$ in $G$. Let $\pi = (\Sigma,
\Gamma, \alpha, \beta, \gamma)$ be a 6-redundant, $\mathscr{T}$-central portrayal of $G \setminus
e$ with warp $\le p$. Let $c_0 \in C(\Gamma)$ with $K \subseteq V(\alpha(c_0))$. Define $\alpha'$
by $$\begin{aligned} \alpha'(c_0) &= (V(\alpha(c_0)), E(\alpha(c_0)) \cup \{e\}) \\ \alpha'(c) &=
\alpha(c) \qquad (c \in C(\Gamma) - \{c_0\}). \end{aligned}$$ Then $\pi' = (\Sigma, \Gamma,
\alpha', \beta, \gamma)$ is a $\mathscr{T}'$-central portrayal of $G$, resembling $\pi$." Here `π'`
is `addEdgePortrayal`.

The step "Consequently $c$ borders $\Theta$" of the paper's proof needs the conclusion of (9.7) (no
vertex of $\beta(n)$ is $\gamma$ of a node), which the paper does not cite there; (9.7) is proved
for true, $(2p+3)$-redundant portrayals with $\operatorname{ord}(\mathscr{T}) > 4p+5$. So here $\pi$
is assumed true and $\max(6, 2p+3)$-redundant with $\theta > \max(2p+8, 4p+5)$.
`addEdgePortrayal_central_resembles` has the printed hypotheses plus the conclusion of (9.7). -/
theorem theorem_12_3_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β} {e : β} (he : e ∈ G.edgeSet)
    (hK : IsClique (G.deleteEdges {e}) (G.ends e))
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle (G.deleteEdges {e}) θ 𝒯) (hθ : max (2 * p + 8) (4 * p + 5) < θ)
    (π : Portrayal (G.deleteEdges {e})) (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (max 6 (2 * p + 3))) (hwarp : π.warp ≤ p)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hends : G.ends e ⊆ (π.cellGraph c₀).vertexSet) :
    (addEdgePortrayal π hc₀ he hends).IsCentral (inducedSubhypergraphTangle G (G.deleteEdges {e}) 𝒯
        θ) ∧
      (addEdgePortrayal π hc₀ he hends).Resembles π :=
  addEdgePortrayal_central_resembles he hK h𝒯 (by omega) π htrue.1 (hred.mono (by omega)) hwarp
    (fun n hn => (theorem_9_7_proof h𝒯 π htrue
      (hred.mono (by omega)) hwarp (by omega) hn).mono_right (image_mono π.domγ_subset)) hc₀ hends

end PaperLib.GraphMinor.GM17
