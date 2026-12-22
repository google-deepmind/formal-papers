/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bPart1`.
-/

public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph
universe u v
local notation "𝕀" => unitInterval

theorem injective_first_of_disjoint_paths {α : Type u} {K : SimpleGraph α} {X Y : Set α} {k : ℕ}
    (P : Fin k → PathFromTo K X Y)
    (hdisj : Pairwise fun i j ↦ Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
        :
    Function.Injective (fun i : Fin k ↦ (P i).first) := by
  intro i j hEq
  by_contra hij
  have hi : (P i).first ∈ (P i).walk.support := (P i).walk.start_mem_support
  have hj : (P i).first ∈ (P j).walk.support := by
    change (fun m => (P m).first) i ∈ (P j).walk.support
    rw [hEq]
    exact (P j).walk.start_mem_support
  exact Set.disjoint_left.mp (hdisj hij) hi hj

theorem injective_last_of_disjoint_paths {α : Type u} {K : SimpleGraph α} {X Y : Set α} {k : ℕ}
    (P : Fin k → PathFromTo K X Y)
    (hdisj : Pairwise fun i j ↦ Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
        :
    Function.Injective (fun i : Fin k ↦ (P i).last) := by
  intro i j hEq
  by_contra hij
  have hi : (P i).last ∈ (P i).walk.support := (P i).walk.end_mem_support
  have hj : (P i).last ∈ (P j).walk.support := by
    change (fun m => (P m).last) i ∈ (P j).walk.support
    rw [hEq]
    exact (P j).walk.end_mem_support
  exact Set.disjoint_left.mp (hdisj hij) hi hj

theorem le_ncard_of_disjoint_paths_first {α : Type u} {K : SimpleGraph α} {X Y : Set α} {k : ℕ}
    (hX_fin : X.Finite) (P : Fin k → PathFromTo K X Y)
    (hdisj : Pairwise fun i j ↦ Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
        :
    k ≤ X.ncard := by
  have hsub : range (fun i : Fin k ↦ (P i).first) ⊆ X := by
    rintro _ ⟨i, rfl⟩; exact (P i).first_mem
  have hcard : (range (fun i : Fin k ↦ (P i).first)).ncard = k := by
    rw [ncard_range_of_injective (injective_first_of_disjoint_paths P hdisj),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hcard]
  exact ncard_le_ncard hsub hX_fin

theorem le_ncard_of_disjoint_paths_last {α : Type u} {K : SimpleGraph α} {X Y : Set α} {k : ℕ}
    (hY_fin : Y.Finite) (P : Fin k → PathFromTo K X Y)
    (hdisj : Pairwise fun i j ↦ Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
        :
    k ≤ Y.ncard := by
  have hsub : range (fun i : Fin k ↦ (P i).last) ⊆ Y := by
    rintro _ ⟨i, rfl⟩; exact (P i).last_mem
  have hcard : (range (fun i : Fin k ↦ (P i).last)).ncard = k := by
    rw [ncard_range_of_injective (injective_last_of_disjoint_paths P hdisj),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hcard]
  exact ncard_le_ncard hsub hY_fin

theorem exists_first_eq_of_ncard_le {α : Type u} {K : SimpleGraph α} {X Y : Set α} {k : ℕ}
    (hX_fin : X.Finite) (hcard : X.ncard ≤ k)
    (P : Fin k → PathFromTo K X Y)
    (hdisj : Pairwise fun i j ↦ Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
    {x : α} (hx : x ∈ X) :
    ∃ i : Fin k, (P i).first = x := by
  have hsub : range (fun i : Fin k ↦ (P i).first) ⊆ X := by
    rintro _ ⟨i, rfl⟩; exact (P i).first_mem
  have hr_card : (range (fun i : Fin k ↦ (P i).first)).ncard = k := by
    rw [ncard_range_of_injective (injective_first_of_disjoint_paths P hdisj),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEq : range (fun i : Fin k ↦ (P i).first) = X :=
    eq_of_subset_of_ncard_le hsub (by omega) hX_fin
  have hx' : x ∈ range (fun i : Fin k ↦ (P i).first) := by rwa [hEq]
  exact hx'

theorem exists_last_eq_of_ncard_le {α : Type u} {K : SimpleGraph α} {X Y : Set α} {k : ℕ}
    (hY_fin : Y.Finite) (hcard : Y.ncard ≤ k)
    (P : Fin k → PathFromTo K X Y)
    (hdisj : Pairwise fun i j ↦ Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
    {y : α} (hy : y ∈ Y) :
    ∃ i : Fin k, (P i).last = y := by
  have hsub : range (fun i : Fin k ↦ (P i).last) ⊆ Y := by
    rintro _ ⟨i, rfl⟩; exact (P i).last_mem
  have hr_card : (range (fun i : Fin k ↦ (P i).last)).ncard = k := by
    rw [ncard_range_of_injective (injective_last_of_disjoint_paths P hdisj),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEq : range (fun i : Fin k ↦ (P i).last) = Y :=
    eq_of_subset_of_ncard_le hsub (by omega) hY_fin
  have hy' : y ∈ range (fun i : Fin k ↦ (P i).last) := by rwa [hEq]
  exact hy'

theorem ncard_borderPlus_le_warpAt_succ
    {α : Type u} {β : Type v} {G : Hypergraph α β} (π : Portrayal G)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) {n : π.S} (hn : n ∈ π.Γ.N ∩ Θ) :
    (π.borderPlus n).ncard ≤ π.warpAt Θ + 1 := by
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbs_le : (π.borderSet n).ncard ≤ π.warpAt Θ := π.ncard_borderSet_le_warpAt hΘ hΘ_arc hn
  have hbp_le : (π.borderPlus n).ncard ≤ (π.borderSet n).ncard + 1 :=
    π.ncard_borderPlus_le ⟨hn.1, hΘ_bd hn.2⟩
  omega

theorem cyclicDist_succ_pred_le {k : ℕ} (hk : 2 ≤ k) {i m : Fin k} (hm : m ≠ i) :
    let hk_pos : 0 < k := by omega
    let i_next : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
    let i_prev : Fin k := cyclicPred hk_pos i
    cyclicDist i i_next + cyclicDist i_next m + cyclicDist m i_prev ≤ k := by
  intro hk_pos i_next i_prev
  have hm_val : m.val ≠ i.val := fun h => hm (Fin.ext h)
  have hi_lt : i.val < k := i.isLt
  have hm_lt : m.val < k := m.isLt
  have hnext_val : i_next.val = if i.val + 1 < k then i.val + 1 else 0 := by
    dsimp [i_next]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self]
  have hprev_val : i_prev.val = if i.val = 0 then k - 1 else i.val - 1 := by
    dsimp [i_prev, cyclicPred]
    split_ifs with h
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [cyclicDist_eq_ite, cyclicDist_eq_ite, cyclicDist_eq_ite]
  revert hnext_val hprev_val
  split_ifs <;> intro hnext_val hprev_val <;> omega

theorem exists_other_border_cell_of_mem_tilde
    {α : Type u} {β : Type v} {G : Hypergraph α β} (π : Portrayal G)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hne₁₂ : n₁ ≠ n₂) (htc₀ : tilde c₀ = {n₁, n₂}) :
    ∃ c₁ ∈ π.Γ.C, (c₁ ∩ Θ).Nonempty ∧ c₁ ≠ c₀ ∧
      ∃ n₃ : π.S, n₁ ≠ n₃ ∧ tilde c₁ = {n₁, n₃} ∧
        (∀ d ∈ π.Γ.C, (d ∩ bd π.S).Nonempty → (n₁ ∈ tilde d ↔ d = c₀ ∨ d = c₁)) ∧
        (∀ m ∈ π.Γ.N ∩ Θ, m ≠ n₁ →
          ∀ v ∈ π.borderPlus n₁, v ∈ π.borderPlus m →
            v ∈ π.borderPlus n₂ ∨ v ∈ π.borderPlus n₃) := by
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  have hsub_cuff₀ := π.Γ.border_cell_subset_cuff hc₀ hΘ hc₀_Θ
  have hn₁_Θ : n₁ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 (htc₀ ▸ Or.inl rfl)
  set k := (π.Γ.N ∩ Θ).ncard
  obtain ⟨E⟩ : Nonempty (π.Γ.CuffEnumeration Θ k) := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
  have hk_ge2 : 2 ≤ k := E.two_le
  have hk_pos : 0 < k := by omega
  have hn₁_range : n₁ ∈ range E.node := E.range_node ▸ hn₁_Θ
  rcases hn₁_range with ⟨i, hi_eq⟩
  let i_next : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  let i_prev : Fin k := cyclicPred hk_pos i
  have hi_ne_next : i ≠ i_next := by
    intro hEq
    have hval : i.val = (i.val + 1) % k := congrArg Fin.val hEq
    have hi_lt : i.val < k := i.isLt
    by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hi_ne_prev : i ≠ i_prev := by
    intro hEq
    have hval : i.val = (i.val + k - 1) % k := congrArg Fin.val hEq
    have hi_lt : i.val < k := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have hmod : (i.val + k - 1) % k = i.val - 1 := by
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  have hprev_succ : (⟨(i_prev.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i := by
    apply Fin.ext
    dsimp [i_prev, cyclicPred]
    have hi_lt : i.val < k := i.isLt
    by_cases hi0 : i.val = 0
    · simp [hi0, Nat.sub_add_cancel hk_pos]
    · have hmod : (i.val + k - 1) % k = i.val - 1 := by
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi_lt]
  have hcell_tilde_i : tilde (E.cell i) = {n₁, E.node i_next} := by
    rw [E.cell_tilde i, hi_eq]
  have hcell_tilde_prev : tilde (E.cell i_prev) = {n₁, E.node i_prev} := by
    rw [E.cell_tilde i_prev, hprev_succ, hi_eq, Set.pair_comm]
  have hmem_tilde_iff : ∀ j : Fin k, n₁ ∈ tilde (E.cell j) ↔ j = i ∨ j = i_prev := by
    intro j
    rw [E.cell_tilde j, ← hi_eq]
    simp only [mem_insert_iff, mem_singleton_iff, E.injective_node.eq_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with rfl | hEq
      · exact Or.inl rfl
      · right
        apply Fin.ext
        dsimp [i_prev, cyclicPred]
        have hi_lt : i.val < k := i.isLt
        have hj_lt : j.val < k := j.isLt
        have hval : (j.val + 1) % k = i.val := congrArg Fin.val hEq.symm
        by_cases hj_last : j.val + 1 = k
        · rw [hj_last, Nat.mod_self] at hval
          rw [← hval, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval
          have h1 : i.val + k - 1 = j.val + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hprev_succ.symm
  have hd_iff : ∀ d ∈ π.Γ.C, (d ∩ bd π.S).Nonempty →
      (n₁ ∈ tilde d ↔ d = E.cell i ∨ d = E.cell i_prev) := by
    intro d hd hbd_d
    constructor
    · intro hn₁_td
      rcases hbd_d with ⟨x, hxd, hxbd⟩
      let Θ' := connectedComponentIn (bd π.S) x
      have hΘ' : Θ' ∈ cuffs π.S := ⟨x, hxbd, rfl⟩
      have hd_Θ' : (d ∩ Θ').Nonempty := ⟨x, hxd, mem_connectedComponentIn hxbd⟩
      have hn₁_Θ' : n₁ ∈ π.Γ.N ∩ Θ' :=
        (π.Γ.border_cell_subset_cuff hd hΘ' hd_Θ').2.2.2.1 hn₁_td
      have hΘ'_eq : Θ' = Θ := by
        rcases hΘ with ⟨x₀, _, rfl⟩
        exact (connectedComponentIn_eq hn₁_Θ'.2).trans (connectedComponentIn_eq hn₁_Θ.2).symm
      have hd_mem : d ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := ⟨hd, hΘ'_eq ▸ hd_Θ'⟩
      rw [← E.range_cell] at hd_mem
      rcases hd_mem with ⟨j, rfl⟩
      rcases (hmem_tilde_iff j).mp hn₁_td with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · rw [hcell_tilde_i]; exact Or.inl rfl
      · rw [hcell_tilde_prev]; exact Or.inl rfl
  have hneighbors : ∀ m ∈ π.Γ.N ∩ Θ, m ≠ n₁ →
      ∀ v ∈ π.borderPlus n₁, v ∈ π.borderPlus m →
        v ∈ π.borderPlus (E.node i_next) ∨ v ∈ π.borderPlus (E.node i_prev) := by
    intro m hm hm_ne v hv₁ hvm
    have hm_range : m ∈ range E.node := E.range_node ▸ hm
    rcases hm_range with ⟨jm, rfl⟩
    have hjm_ne : jm ≠ i := fun h => hm_ne (h ▸ hi_eq)
    rw [← hi_eq] at hv₁
    exact π.p7_of_cyclicDist E (cyclicDist_succ_pred_le hk_ge2 hjm_ne) hv₁ hvm
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hsub_cuff₀.2.1 ▸ hc₀_Θ
  have hn₁_tc₀ : n₁ ∈ tilde c₀ := htc₀ ▸ Or.inl rfl
  rcases (hd_iff c₀ hc₀ hbd₀).mp hn₁_tc₀ with hc₀_eq | hc₀_eq
  · have hn₂_eq : n₂ = E.node i_next := by
      have hpair : ({n₁, n₂} : Set π.S) = {n₁, E.node i_next} :=
        htc₀.symm.trans (hc₀_eq ▸ hcell_tilde_i)
      have hmem : n₂ ∈ ({n₁, E.node i_next} : Set π.S) := hpair ▸ Or.inr rfl
      exact hmem.resolve_left hne₁₂.symm
    have hc₁_mem : E.cell i_prev ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} :=
      E.range_cell ▸ ⟨i_prev, rfl⟩
    refine ⟨E.cell i_prev, hc₁_mem.1, hc₁_mem.2, ?_, E.node i_prev, ?_, hcell_tilde_prev, ?_, ?_⟩
    · rw [hc₀_eq]
      exact E.injective_cell.ne hi_ne_prev.symm
    · rw [← hi_eq]
      exact E.injective_node.ne hi_ne_prev
    · intro d hd hbd_d
      rw [hd_iff d hd hbd_d, hc₀_eq]
    · intro m hm hm_ne v hv₁ hvm
      rw [hn₂_eq]
      exact hneighbors m hm hm_ne v hv₁ hvm
  · have hn₂_eq : n₂ = E.node i_prev := by
      have hpair : ({n₁, n₂} : Set π.S) = {n₁, E.node i_prev} :=
        htc₀.symm.trans (hc₀_eq ▸ hcell_tilde_prev)
      have hmem : n₂ ∈ ({n₁, E.node i_prev} : Set π.S) := hpair ▸ Or.inr rfl
      exact hmem.resolve_left hne₁₂.symm
    have hc₁_mem : E.cell i ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} :=
      E.range_cell ▸ ⟨i, rfl⟩
    refine ⟨E.cell i, hc₁_mem.1, hc₁_mem.2, ?_, E.node i_next, ?_, hcell_tilde_i, ?_, ?_⟩
    · rw [hc₀_eq]
      exact E.injective_cell.ne hi_ne_prev
    · rw [← hi_eq]
      exact E.injective_node.ne hi_ne_next
    · intro d hd hbd_d
      rw [hd_iff d hd hbd_d, hc₀_eq, or_comm]
    · intro m hm hm_ne v hv₁ hvm
      rw [hn₂_eq, or_comm]
      exact hneighbors m hm hm_ne v hv₁ hvm

theorem extract_linkage_from_plus_linkage
    {α : Type u} {β : Type v} {G : Hypergraph α β} (π : Portrayal G)
    (hdom : π.domγ = π.Γ.N)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hn₁_tc : n₁ ∈ tilde c₀) (hn₂_tc : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂)
    (hbs₁_eq : (π.borderSet n₁).ncard = π.warpAt Θ)
    (hbs₂_eq : (π.borderSet n₂).ncard = π.warpAt Θ)
    (hpaths : HasDisjointPaths (π.cellGraph c₀).skeleton (π.borderPlus n₁) (π.borderPlus n₂)
      (π.warpAt Θ + 1)) :
    ∃ L : Fin (π.warpAt Θ) →
        PathFromTo (π.cellGraph c₀).skeleton (π.borderSet n₁) (π.borderSet n₂),
      (Pairwise fun i j ↦ Disjoint {z | z ∈ (L i).walk.support} {z | z ∈ (L j).walk.support}) ∧
      (∀ i, π.nodeVertex n₁ ∉ (L i).walk.support ∧ π.nodeVertex n₂ ∉ (L i).walk.support) ∧
      ∃ L₀ : PathFromTo (π.cellGraph c₀).skeleton {π.nodeVertex n₁} {π.nodeVertex n₂},
        ∀ i, Disjoint {z | z ∈ L₀.walk.support} {z | z ∈ (L i).walk.support} := by
  have hsub_cuff₀ := π.Γ.border_cell_subset_cuff hc₀ hΘ hc₀_Θ
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hsub_cuff₀.2.1 ▸ hc₀_Θ
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hn₁_Θ : n₁ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₁_tc
  have hn₂_Θ : n₂ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₂_tc
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁_Θ.1, hΘ_bd hn₁_Θ.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
  have hbp₁_eq : π.borderPlus n₁ = insert (π.nodeVertex n₁) (π.borderSet n₁) := by
    ext x
    simp [Portrayal.borderPlus, hdom ▸ hn₁_Θ.1, or_comm]
  have hbp₂_eq : π.borderPlus n₂ = insert (π.nodeVertex n₂) (π.borderSet n₂) := by
    ext x
    simp [Portrayal.borderPlus, hdom ▸ hn₂_Θ.1, or_comm]
  have hbs₁_fin : (π.borderSet n₁).Finite :=
    (π.cellGraph c₀).vertexSet_finite.subset (π.p3_subset c₀ hc₀ hbd₀ n₁ hn₁_tc)
  have hbs₂_fin : (π.borderSet n₂).Finite :=
    (π.cellGraph c₀).vertexSet_finite.subset (π.p3_subset c₀ hc₀ hbd₀ n₂ hn₂_tc)
  have hbp₁_card : (π.borderPlus n₁).ncard = π.warpAt Θ + 1 := by
    rw [hbp₁_eq, ncard_insert_of_notMem (π.p3_notMem n₁ ⟨hdom ▸ hn₁_bd.1, hn₁_bd.2⟩) hbs₁_fin,
      hbs₁_eq]
  have hbp₂_card : (π.borderPlus n₂).ncard = π.warpAt Θ + 1 := by
    rw [hbp₂_eq, ncard_insert_of_notMem (π.p3_notMem n₂ ⟨hdom ▸ hn₂_bd.1, hn₂_bd.2⟩) hbs₂_fin,
      hbs₂_eq]
  have hcw₀ : π.CellWarpLE c₀ (π.warpAt Θ) :=
    (π.cellWarp_le_iff hc₀ hbd₀).mp (π.cellWarp_le_warpAt hc₀ hc₀_Θ)
  have hlp := (hcw₀ n₁ hn₁_tc n₂ hn₂_tc hne).2.2 hbp₁_card hbp₂_card
  rcases hpaths with ⟨P, hdisj⟩
  obtain ⟨i₀, hi₀_first, hi₀_last⟩ := hlp P hdisj
  let L₀ : PathFromTo (π.cellGraph c₀).skeleton {π.nodeVertex n₁} {π.nodeVertex n₂} :=
    { first := (P i₀).first
      last := (P i₀).last
      walk := (P i₀).walk
      isPath := (P i₀).isPath
      first_mem := hi₀_first
      last_mem := hi₀_last }
  let emb : Fin (π.warpAt Θ) ↪ Fin (π.warpAt Θ + 1) := i₀.succAboveEmb
  have hemb_ne : ∀ j : Fin (π.warpAt Θ), emb j ≠ i₀ := fun j => Fin.succAbove_ne i₀ j
  have hfirst_bs₁ : ∀ j : Fin (π.warpAt Θ), (P (emb j)).first ∈ π.borderSet n₁ := by
    intro j
    rcases (P (emb j)).first_mem with hbs | ⟨_, hEq⟩
    · exact hbs
    · exfalso
      exact hemb_ne j (injective_first_of_disjoint_paths P hdisj (hEq.trans hi₀_first.symm))
  have hlast_bs₂ : ∀ j : Fin (π.warpAt Θ), (P (emb j)).last ∈ π.borderSet n₂ := by
    intro j
    rcases (P (emb j)).last_mem with hbs | ⟨_, hEq⟩
    · exact hbs
    · exfalso
      exact hemb_ne j (injective_last_of_disjoint_paths P hdisj (hEq.trans hi₀_last.symm))
  let L : Fin (π.warpAt Θ) →
      PathFromTo (π.cellGraph c₀).skeleton (π.borderSet n₁) (π.borderSet n₂) := fun j =>
    { first := (P (emb j)).first
      last := (P (emb j)).last
      walk := (P (emb j)).walk
      isPath := (P (emb j)).isPath
      first_mem := hfirst_bs₁ j
      last_mem := hlast_bs₂ j }
  have hL_disj : Pairwise fun i j ↦ Disjoint {z | z ∈ (L i).walk.support}
      {z | z ∈ (L j).walk.support} := by
    intro i j hij
    exact hdisj (emb.injective.ne hij)
  have hL₀_disj : ∀ j : Fin (π.warpAt Θ),
      Disjoint {z | z ∈ L₀.walk.support} {z | z ∈ (L j).walk.support} :=
    fun j => hdisj (hemb_ne j).symm
  have hL_avoid : ∀ j : Fin (π.warpAt Θ),
      π.nodeVertex n₁ ∉ (L j).walk.support ∧ π.nodeVertex n₂ ∉ (L j).walk.support := by
    intro j
    have hn₁_L₀ : π.nodeVertex n₁ ∈ L₀.walk.support := by
      change π.nodeVertex n₁ ∈ (P i₀).walk.support
      rw [← hi₀_first]
      exact (P i₀).walk.start_mem_support
    have hn₂_L₀ : π.nodeVertex n₂ ∈ L₀.walk.support := by
      change π.nodeVertex n₂ ∈ (P i₀).walk.support
      rw [← hi₀_last]
      exact (P i₀).walk.end_mem_support
    exact ⟨Set.disjoint_left.mp (hL₀_disj j) hn₁_L₀, Set.disjoint_left.mp (hL₀_disj j) hn₂_L₀⟩
  exact ⟨L, hL_disj, hL_avoid, L₀, hL₀_disj⟩

theorem hasDisjointPathsAvoiding_symm {α : Type u} {β : Type v} (H : Hypergraph α β)
    (X Y W : Set α) (q : ℕ) (h : HasDisjointPathsAvoiding H X Y W q) :
    HasDisjointPathsAvoiding H Y X W q := by
  rcases h with ⟨L, hdisj, havoid⟩
  let L' : Fin q → PathFromTo H.skeleton Y X := fun i =>
    { first := (L i).last
      last := (L i).first
      walk := (L i).walk.reverse
      isPath := (L i).isPath.reverse
      first_mem := (L i).last_mem
      last_mem := (L i).first_mem }
  have hsup : ∀ i, {z | z ∈ (L' i).walk.support} = {z | z ∈ (L i).walk.support} := by
    intro i; ext z
    change z ∈ (L i).walk.reverse.support ↔ z ∈ (L i).walk.support
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
  refine ⟨L', fun i j hij => ?_, fun i => ?_⟩
  · dsimp only; rw [hsup i, hsup j]; exact hdisj hij
  · rw [hsup i]; exact havoid i

end PaperLib.GraphMinor.GM17
