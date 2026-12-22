/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bProvedPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S7Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9Proved
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.IndentMain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bProved`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bProvedPart1`.
-/

public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph
universe u v
local notation "𝕀" => unitInterval

theorem claim_9_6
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hn₁_tc : n₁ ∈ tilde c₀) (hn₂_tc : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂) :
    HasDisjointPathsAvoiding (π.cellGraph c₀) (π.borderSet n₁) (π.borderPlus n₂)
      {π.nodeVertex n₁} (π.warpAt Θ) := by
  classical
  have : T2Space π.S := π.isSurface.2.1
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  obtain ⟨_, _, hnode_cell⟩ :=
    theorem_8_2_proof
      h𝒯 π htrue hred hwarp hθ
  have hsub_cuff₀ := π.Γ.border_cell_subset_cuff hc₀ hΘ hc₀_Θ
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hsub_cuff₀.2.1 ▸ hc₀_Θ
  obtain ⟨u₀, v₀, huv_ne, htc₀_uv, _, _, _, _⟩ := π.Γ.border_cell_exists_ends hc₀ hbd₀
  have htc₀ : tilde c₀ = {n₁, n₂} := by
    refine (eq_of_subset_of_ncard_le ?_ ?_ (π.Γ.finite_tilde_cell hc₀)).symm
    · rintro x (rfl | rfl) <;> assumption
    · rw [htc₀_uv, ncard_pair huv_ne, ncard_pair hne]
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hn₁_Θ : n₁ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₁_tc
  have hn₂_Θ : n₂ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₂_tc
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁_Θ.1, hΘ_bd hn₁_Θ.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
  have hbs₁_sub : π.borderSet n₁ ⊆ (π.cellGraph c₀).vertexSet :=
    π.p3_subset c₀ hc₀ hbd₀ n₁ hn₁_tc
  have hbp₂_sub : π.borderPlus n₂ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₂_tc
  have hn₁_in_c₀ : π.nodeVertex n₁ ∈ (π.cellGraph c₀).vertexSet :=
    π.p2 c₀ hc₀ n₁ ⟨hn₁_tc, hdom ▸ hn₁_Θ.1⟩
  rw [hasDisjointPathsAvoiding_iff_forall_isSeparation (π.cellGraph c₀)
    hbs₁_sub hbp₂_sub (singleton_subset_iff.mpr hn₁_in_c₀) (π.warpAt Θ)]
  intro A₁ A₂ hsep hA₁_sub hA₂_sub
  by_contra hlt_q
  push Not at hlt_q
  have hbp₁_A₁ : π.borderPlus n₁ ⊆ A₁.vertexSet := by
    rintro x (hx | ⟨_, rfl⟩)
    · exact hA₁_sub (Or.inl hx)
    · exact hA₁_sub (Or.inr rfl)
  have hbp₂_A₂ : π.borderPlus n₂ ⊆ A₂.vertexSet :=
    fun x hx => hA₂_sub (Or.inl hx)
  have hn₁_mem_inter : π.nodeVertex n₁ ∈ A₁.vertexSet ∩ A₂.vertexSet :=
    ⟨hA₁_sub (Or.inr rfl), hA₂_sub (Or.inr rfl)⟩
  obtain ⟨c₁, hc₁, hc₁_Θ, hc₁_ne_c₀, n₃, hne₁₃, htc₁, hd_iff, hneighbors⟩ :=
    exists_other_border_cell_of_mem_tilde π hΘ hc₀ hc₀_Θ hne htc₀
  have hsub_cuff₁ := π.Γ.border_cell_subset_cuff hc₁ hΘ hc₁_Θ
  have hbd₁ : (c₁ ∩ bd π.S).Nonempty := hsub_cuff₁.2.1 ▸ hc₁_Θ
  have hn₁_tc₁ : n₁ ∈ tilde c₁ := htc₁ ▸ Or.inl rfl
  have hn₃_tc₁ : n₃ ∈ tilde c₁ := htc₁ ▸ Or.inr rfl
  have hn₃_Θ : n₃ ∈ π.Γ.N ∩ Θ := hsub_cuff₁.2.2.2.1 hn₃_tc₁
  have hn₃_bd : n₃ ∈ π.Γ.N ∩ bd π.S := ⟨hn₃_Θ.1, hΘ_bd hn₃_Θ.2⟩
  let cellG' : Set π.S → Hypergraph α β := fun c =>
    if c = c₀ then A₂ else if c = c₁ then A₁ ∪ π.cellGraph c₁ else π.cellGraph c
  let bs' : π.S → Set α := fun n =>
    if n = n₁ then (A₁.vertexSet ∩ A₂.vertexSet) \ {π.nodeVertex n₁} else π.borderSet n
  let bp' : π.S → Set α := fun n =>
    {v | v ∈ bs' n ∨ (n ∈ π.domγ ∧ v = π.nodeVertex n)}
  have hcellG'_c₀ : cellG' c₀ = A₂ := by simp [cellG']
  have hcellG'_c₁ : cellG' c₁ = A₁ ∪ π.cellGraph c₁ := by simp [cellG', hc₁_ne_c₀]
  have hcellG'_other : ∀ c ∈ π.Γ.C \ {c₀, c₁}, cellG' c = π.cellGraph c := by
    rintro c ⟨_, hc_not⟩
    have hc₀' : c ≠ c₀ := fun h => hc_not (Or.inl h)
    have hc₁' : c ≠ c₁ := fun h => hc_not (Or.inr h)
    simp [cellG', hc₀', hc₁']
  have hbs'_n₁ : bs' n₁ = (A₁.vertexSet ∩ A₂.vertexSet) \ {π.nodeVertex n₁} := by simp [bs']
  have hbs'_other : ∀ n ≠ n₁, bs' n = π.borderSet n := fun n hn => by simp [bs', hn]
  have hbp'_n₁ : bp' n₁ = A₁.vertexSet ∩ A₂.vertexSet := by
    ext x
    simp only [bp', hbs'_n₁, mem_ofPred_eq, mem_sdiff, mem_inter_iff, mem_singleton_iff,
      hdom ▸ hn₁_Θ.1, true_and]
    constructor
    · rintro (⟨hx, _⟩ | rfl)
      · exact hx
      · exact hn₁_mem_inter
    · intro hx
      by_cases hEq : x = π.nodeVertex n₁
      · exact Or.inr hEq
      · exact Or.inl ⟨hx, hEq⟩
  have hbp'_other : ∀ n ≠ n₁, bp' n = π.borderPlus n := by
    intro n hn
    ext x
    simp [bp', Portrayal.borderPlus, hbs'_other n hn]
  have hA₁_le_G : A₁ ≤ G := hsep.left_le.trans (π.cellGraph_le c₀ hc₀)
  have hA₂_le_G : A₂ ≤ G := hsep.right_le.trans (π.cellGraph_le c₀ hc₀)
  have hcellG'_le : ∀ c ∈ π.Γ.C, cellG' c ≤ G := by
    intro c hc
    by_cases hc_c₀ : c = c₀
    · rw [hc_c₀, hcellG'_c₀]; exact hA₂_le_G
    · by_cases hc_c₁ : c = c₁
      · rw [hc_c₁, hcellG'_c₁]; exact union_le hA₁_le_G (π.cellGraph_le c₁ hc₁)
      · rw [hcellG'_other c ⟨hc, by rintro (rfl | rfl) <;> contradiction⟩]
        exact π.cellGraph_le c hc
  have hw_c₀_other : ∀ w ∈ (π.cellGraph c₀).vertexSet,
      ∀ d ∈ π.Γ.C \ {c₀, c₁}, w ∈ (π.cellGraph d).vertexSet →
      w ∈ bp' n₁ ∨ w ∈ π.borderPlus n₂ ∨ w ∈ π.borderPlus n₃ := by
    rintro w hw₀ d ⟨hd, hd_not⟩ hwd
    have hd_ne_c₀ : d ≠ c₀ := fun h => hd_not (Or.inl h)
    have hd_ne_c₁ : d ≠ c₁ := fun h => hd_not (Or.inr h)
    rcases border_cell_vertex_mem_borderPlus_of_mem_other π hc₀ hbd₀ htc₀ hw₀ hd hd_ne_c₀ hwd with
      hw_n₁ | hw_n₂
    · by_cases hbd_d : (d ∩ bd π.S).Nonempty
      · obtain ⟨m, hm_td, hwm⟩ := π.p6 d hd hbd_d w hwd ⟨c₀, hc₀, hd_ne_c₀.symm, hw₀⟩
        have hm_ne_n₁ : m ≠ n₁ := fun h =>
          hd_not ((hd_iff d hd hbd_d).mp (h ▸ hm_td))
        have hmN : m ∈ π.Γ.N := π.Γ.tilde_subset_N hd hm_td
        have hmbd : m ∈ bd π.S := tilde_border_cell_subset_bd π.Γ hd hbd_d hm_td
        let Θ' := connectedComponentIn (bd π.S) m
        have hΘ' : Θ' ∈ cuffs π.S := ⟨m, hmbd, rfl⟩
        have hm_Θ' : m ∈ π.Γ.N ∩ Θ' := ⟨hmN, mem_connectedComponentIn hmbd⟩
        have hΘ'_eq : Θ' = Θ := by
          by_contra hne_Θ
          rcases hw_n₁ with hbs₁ | ⟨_, rfl⟩
          · rcases hwm with hbs_m | ⟨_, rfl⟩
            · exact Set.disjoint_left.mp
                (π.p4_disjoint Θ hΘ Θ' hΘ' (Ne.symm hne_Θ) n₁ hn₁_Θ m hm_Θ') hbs₁ hbs_m
            · have hm_not_Θ : m ∉ Θ := by
                intro hm_in_Θ
                rcases hΘ with ⟨x₀, _, rfl⟩
                exact hne_Θ ((connectedComponentIn_eq hm_Θ'.2).trans
                  (connectedComponentIn_eq hm_in_Θ).symm)
              exact π.p4_notMem Θ hΘ n₁ hn₁_Θ m (hdom ▸ hmN) hm_not_Θ hbs₁
          · rcases hwm with hbs_m | ⟨_, hEq⟩
            · have hn₁_not_Θ' : n₁ ∉ Θ' := by
                intro hn₁_in_Θ'
                rcases hΘ with ⟨x₀, _, rfl⟩
                exact hne_Θ ((connectedComponentIn_eq hn₁_in_Θ').trans
                  (connectedComponentIn_eq hn₁_Θ.2).symm)
              exact π.p4_notMem Θ' hΘ' m hm_Θ' n₁ (hdom ▸ hn₁_Θ.1) hn₁_not_Θ' hbs_m
            · exact hm_ne_n₁ (π.nodeVertex_injOn (hdom ▸ hmN) (hdom ▸ hn₁_Θ.1) hEq.symm)
        have hm_Θ : m ∈ π.Γ.N ∩ Θ := hΘ'_eq ▸ hm_Θ'
        rcases hneighbors m hm_Θ hm_ne_n₁ w hw_n₁ hwm with hw_n₂ | hw_n₃
        · exact Or.inr (Or.inl hw_n₂)
        · exact Or.inr (Or.inr hw_n₃)
      · obtain ⟨m, ⟨hm_td, hm_dom⟩, rfl⟩ :=
          π.p5 d hd hbd_d w hwd ⟨c₀, hc₀, hd_ne_c₀.symm, hw₀⟩
        by_cases hm_n₁ : m = n₁
        · subst hm_n₁
          exact Or.inl (hbp'_n₁ ▸ hn₁_mem_inter)
        · have hm_Θ_mem : m ∈ Θ := by
            by_contra hm_not_Θ
            rcases hw_n₁ with hbs₁ | ⟨_, hEq⟩
            · exact π.p4_notMem Θ hΘ n₁ hn₁_Θ m hm_dom hm_not_Θ hbs₁
            · exact hm_n₁ (π.nodeVertex_injOn hm_dom (hdom ▸ hn₁_Θ.1) hEq)
          have hm_Θ : m ∈ π.Γ.N ∩ Θ := ⟨hdom ▸ hm_dom, hm_Θ_mem⟩
          have hwm : π.nodeVertex m ∈ π.borderPlus m := Or.inr ⟨hm_dom, rfl⟩
          rcases hneighbors m hm_Θ hm_n₁ (π.nodeVertex m) hw_n₁ hwm with hw_n₂ | hw_n₃
          · exact Or.inr (Or.inl hw_n₂)
          · exact Or.inr (Or.inr hw_n₃)
    · exact Or.inr (Or.inl hw_n₂)
  have h_inOrder_eq : ∀ {Θ₁ : Set π.S} {a b d_n : π.S},
      a ≠ b → d_n ≠ a → GM19.InOrderOn Θ₁ a b a d_n → False := by
    intro Θ₁ a b d_n hab hda hord
    obtain ⟨f, t₁, t₂, t₃, t₄, ht12, ht23, ht34, ht41, h1, h2, h3, h4⟩ := hord
    have hlt12 : t₁ < t₂ := lt_of_le_of_ne ht12 fun h => hab (h1.symm.trans (h ▸ h2))
    have hlt41 : t₄ < t₁ + 2 * Real.pi := lt_of_le_of_ne ht41 fun h =>
      hda (h4.symm.trans ((h ▸ cuffPoint_add_two_pi f t₁).trans h1))
    have h13 : GM19.cuffPoint f t₁ = GM19.cuffPoint f t₃ := h1.trans h3.symm
    have hEq := cuffPoint_injOn_Ico f t₁ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ h13
    linarith
  let π' : Portrayal G :=
    { S := π.S
      top := π.top
      isSurface := π.isSurface
      connected := π.connected
      Γ := π.Γ
      cellGraph := cellG'
      cellGraph_le := hcellG'_le
      borderSet := bs'
      borderSet_subset := fun n hn => by
        by_cases hn_n₁ : n = n₁
        · rw [hn_n₁, hbs'_n₁]
          exact sdiff_subset.trans (inter_subset_left.trans hA₁_le_G.vertexSet_subset)
        · rw [hbs'_other n hn_n₁]
          exact π.borderSet_subset n hn
      domγ := π.domγ
      domγ_subset := π.domγ_subset
      nodeVertex := π.nodeVertex
      nodeVertex_mem := π.nodeVertex_mem
      nodeVertex_injOn := π.nodeVertex_injOn
      p1_vertex := fun v hv => by
        obtain ⟨c, hc, hvc⟩ := π.p1_vertex v hv
        by_cases hc_c₀ : c = c₀
        · rw [hc_c₀, ← hsep.vertexSet_union] at hvc
          rcases hvc with hv₁ | hv₂
          · exact ⟨c₁, hc₁, hcellG'_c₁ ▸ Or.inl hv₁⟩
          · exact ⟨c₀, hc₀, hcellG'_c₀ ▸ hv₂⟩
        · by_cases hc_c₁ : c = c₁
          · exact ⟨c₁, hc₁, hcellG'_c₁ ▸ Or.inr (hc_c₁ ▸ hvc)⟩
          · refine ⟨c, hc, ?_⟩
            rw [hcellG'_other c ⟨hc, by rintro (rfl | rfl) <;> contradiction⟩]
            exact hvc
      p1_edge := fun e he => by
        obtain ⟨c, hc, hec⟩ := π.p1_edge e he
        by_cases hc_c₀ : c = c₀
        · rw [hc_c₀, ← hsep.edgeSet_union] at hec
          rcases hec with he₁ | he₂
          · exact ⟨c₁, hc₁, hcellG'_c₁ ▸ Or.inl he₁⟩
          · exact ⟨c₀, hc₀, hcellG'_c₀ ▸ he₂⟩
        · by_cases hc_c₁ : c = c₁
          · exact ⟨c₁, hc₁, hcellG'_c₁ ▸ Or.inr (hc_c₁ ▸ hec)⟩
          · refine ⟨c, hc, ?_⟩
            rw [hcellG'_other c ⟨hc, by rintro (rfl | rfl) <;> contradiction⟩]
            exact hec
      p1_disjoint := fun d₁ hd₁ d₂ hd₂ hne_d => by
        have hsub_E : ∀ d ∈ π.Γ.C, (cellG' d).edgeSet ⊆
            if d = c₀ then A₂.edgeSet else if d = c₁ then A₁.edgeSet ∪ (π.cellGraph c₁).edgeSet
            else (π.cellGraph d).edgeSet := by
          intro d hd
          by_cases hd₀ : d = c₀
          · simp [hd₀, hcellG'_c₀]
          · by_cases hd₁' : d = c₁
            · simp [hd₁', hc₁_ne_c₀, hcellG'_c₁]
            · simp [hd₀, hd₁', hcellG'_other d ⟨hd, by rintro (rfl | rfl) <;> contradiction⟩]
        refine Set.disjoint_left.mpr fun e he₁ he₂ => ?_
        have h1 := hsub_E d₁ hd₁ he₁
        have h2 := hsub_E d₂ hd₂ he₂
        revert h1 h2
        split_ifs <;> intro h1 h2
        · exact hne_d (by subst_vars; rfl)
        · rcases h2 with h2A₁ | h2c₁
          · exact Set.disjoint_left.mp
              (Set.disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq) h2A₁ h1
          · exact Set.disjoint_left.mp
              (π.p1_disjoint c₀ hc₀ c₁ hc₁ hc₁_ne_c₀.symm) (hsep.right_le.edgeSet_subset h1) h2c₁
        · exact Set.disjoint_left.mp
            (π.p1_disjoint c₀ hc₀ d₂ hd₂ (by subst_vars; exact Ne.symm ‹_›))
            (hsep.right_le.edgeSet_subset h1) h2
        · rcases h1 with h1A₁ | h1c₁
          · exact Set.disjoint_left.mp
              (Set.disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq) h1A₁ h2
          · exact Set.disjoint_left.mp
              (π.p1_disjoint c₁ hc₁ c₀ hc₀ hc₁_ne_c₀) h1c₁ (hsep.right_le.edgeSet_subset h2)
        · exact hne_d (by subst_vars; rfl)
        · rcases h1 with h1A₁ | h1c₁
          · exact Set.disjoint_left.mp
              (π.p1_disjoint c₀ hc₀ d₂ hd₂ (by subst_vars; exact Ne.symm ‹_›))
              (hsep.left_le.edgeSet_subset h1A₁) h2
          · exact Set.disjoint_left.mp
              (π.p1_disjoint c₁ hc₁ d₂ hd₂ (by subst_vars; exact Ne.symm ‹_›))
              h1c₁ h2
        · exact Set.disjoint_left.mp
            (π.p1_disjoint d₁ hd₁ c₀ hc₀ (by subst_vars; assumption))
            h1 (hsep.right_le.edgeSet_subset h2)
        · rcases h2 with h2A₁ | h2c₁
          · exact Set.disjoint_left.mp
              (π.p1_disjoint d₁ hd₁ c₀ hc₀ (by subst_vars; assumption))
              h1 (hsep.left_le.edgeSet_subset h2A₁)
          · exact Set.disjoint_left.mp
              (π.p1_disjoint d₁ hd₁ c₁ hc₁ (by subst_vars; assumption))
              h1 h2c₁
        · exact Set.disjoint_left.mp (π.p1_disjoint d₁ hd₁ d₂ hd₂ hne_d) h1 h2
      p2 := fun c hc n hn => by
        by_cases hc_c₀ : c = c₀
        · rw [hc_c₀] at hn ⊢
          rw [hcellG'_c₀]
          have hntc₀ : n ∈ ({n₁, n₂} : Set π.S) := htc₀ ▸ hn.1
          rcases hntc₀ with hEq | hEq
          · rw [hEq]; exact hn₁_mem_inter.2
          · rw [hEq]; exact hbp₂_A₂ (Or.inr ⟨hEq ▸ hn.2, rfl⟩)
        · by_cases hc_c₁ : c = c₁
          · rw [hc_c₁] at hn ⊢
            rw [hcellG'_c₁]
            exact Or.inr (π.p2 c₁ hc₁ n hn)
          · rw [hcellG'_other c ⟨hc, by rintro (h | h) <;> [exact hc_c₀ h; exact hc_c₁ h]⟩]
            exact π.p2 c hc n hn
      p3_notMem := fun n hn => by
        by_cases hn_n₁ : n = n₁
        · rw [hn_n₁, hbs'_n₁]
          exact fun h => h.2 rfl
        · rw [hbs'_other n hn_n₁]
          exact π.p3_notMem n hn
      p3_subset := fun c hc hbd_c n hn_tc => by
        by_cases hc_c₀ : c = c₀
        · rw [hc_c₀] at hn_tc ⊢
          rw [hcellG'_c₀]
          have hntc₀ : n ∈ ({n₁, n₂} : Set π.S) := htc₀ ▸ hn_tc
          rcases hntc₀ with hEq | hEq
          · rw [hEq, hbs'_n₁]; exact sdiff_subset.trans inter_subset_right
          · rw [hEq, hbs'_other n₂ hne.symm]
            exact fun x hx => hbp₂_A₂ (Or.inl hx)
        · by_cases hc_c₁ : c = c₁
          · rw [hc_c₁] at hn_tc ⊢
            rw [hcellG'_c₁]
            by_cases hn_n₁ : n = n₁
            · rw [hn_n₁, hbs'_n₁]
              exact (sdiff_subset.trans inter_subset_left).trans subset_union_left
            · rw [hbs'_other n hn_n₁]
              exact (π.p3_subset c₁ hc₁ hbd₁ n hn_tc).trans subset_union_right
          · have hc_diff : c ∈ π.Γ.C \ {c₀, c₁} :=
              ⟨hc, by rintro (h | h) <;> [exact hc_c₀ h; exact hc_c₁ h]⟩
            have hn_ne_n₁ : n ≠ n₁ := fun h =>
              hc_diff.2 ((hd_iff c hc hbd_c).mp (h ▸ hn_tc))
            rw [hcellG'_other c hc_diff, hbs'_other n hn_ne_n₁]
            exact π.p3_subset c hc hbd_c n hn_tc
      p4_disjoint := fun Θ₁ hΘ₁ Θ₂ hΘ₂ hne_Θ m₁ hm₁ m₂ hm₂ => by
        have hsub_bs : ∀ m ∈ π.Γ.N ∩ bd π.S,
            bs' m ⊆ if m = n₁ then (π.cellGraph c₀).vertexSet else π.borderSet m := by
          intro m _
          by_cases hm_n₁ : m = n₁
          · simp only [hm_n₁, ↓reduceIte, hbs'_n₁]
            exact sdiff_subset.trans (inter_subset_left.trans hsep.left_le.vertexSet_subset)
          · simp [hm_n₁, hbs'_other m hm_n₁]
        refine Set.disjoint_left.mpr fun w hw₁ hw₂ => ?_
        by_cases hm₁_n₁ : m₁ = n₁
        · have hΘ₁_eq : Θ₁ = Θ := by
            rcases hΘ₁ with ⟨x₁, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
            exact (connectedComponentIn_eq (hm₁_n₁ ▸ hm₁.2)).trans
              (connectedComponentIn_eq hn₁_Θ.2).symm
          have hm₂_ne_n₁ : m₂ ≠ n₁ := fun h =>
            hne_Θ (hΘ₁_eq.trans (by
              rcases hΘ₂ with ⟨x₂, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
              exact (connectedComponentIn_eq hn₁_Θ.2).trans
                (connectedComponentIn_eq (h ▸ hm₂.2)).symm))
          rw [hm₁_n₁, hbs'_n₁] at hw₁
          rw [hbs'_other m₂ hm₂_ne_n₁] at hw₂
          have hw_c₀ : w ∈ (π.cellGraph c₀).vertexSet := hsep.left_le.vertexSet_subset hw₁.1.1
          have hΘ₂_bd : Θ₂ ⊆ bd π.S := by
            rcases hΘ₂ with ⟨x₂, _, rfl⟩; exact connectedComponentIn_subset _ x₂
          have hbp := border_cell_vertex_inter_borderPlus_subset π hc₀ hbd₀ htc₀
            ⟨hm₂.1, hΘ₂_bd hm₂.2⟩ hw_c₀ (Or.inl hw₂)
          rcases hbp with (hbs₁ | ⟨_, hEq⟩) | (hbs₂ | ⟨_, hEq⟩)
          · exact Set.disjoint_left.mp
              (π.p4_disjoint Θ hΘ Θ₂ hΘ₂ (hΘ₁_eq ▸ hne_Θ) n₁ hn₁_Θ m₂ hm₂) hbs₁ hw₂
          · have hn₁_not_Θ₂ : n₁ ∉ Θ₂ := fun h =>
              hne_Θ (hΘ₁_eq.trans (by
                rcases hΘ₂ with ⟨x₂, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
                exact (connectedComponentIn_eq hn₁_Θ.2).trans
                  (connectedComponentIn_eq h).symm))
            exact π.p4_notMem Θ₂ hΘ₂ m₂ hm₂ n₁ (hdom ▸ hn₁_Θ.1) hn₁_not_Θ₂ (hEq ▸ hw₂)
          · exact Set.disjoint_left.mp
              (π.p4_disjoint Θ hΘ Θ₂ hΘ₂ (hΘ₁_eq ▸ hne_Θ) n₂ hn₂_Θ m₂ hm₂) hbs₂ hw₂
          · have hn₂_not_Θ₂ : n₂ ∉ Θ₂ := fun h =>
              hne_Θ (hΘ₁_eq.trans (by
                rcases hΘ₂ with ⟨x₂, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
                exact (connectedComponentIn_eq hn₂_Θ.2).trans
                  (connectedComponentIn_eq h).symm))
            exact π.p4_notMem Θ₂ hΘ₂ m₂ hm₂ n₂ (hdom ▸ hn₂_Θ.1) hn₂_not_Θ₂ (hEq ▸ hw₂)
        · by_cases hm₂_n₁ : m₂ = n₁
          · have hΘ₂_eq : Θ₂ = Θ := by
              rcases hΘ₂ with ⟨x₂, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
              exact (connectedComponentIn_eq (hm₂_n₁ ▸ hm₂.2)).trans
                (connectedComponentIn_eq hn₁_Θ.2).symm
            rw [hbs'_other m₁ hm₁_n₁] at hw₁
            rw [hm₂_n₁, hbs'_n₁] at hw₂
            have hw_c₀ : w ∈ (π.cellGraph c₀).vertexSet := hsep.left_le.vertexSet_subset hw₂.1.1
            have hΘ₁_bd : Θ₁ ⊆ bd π.S := by
              rcases hΘ₁ with ⟨x₁, _, rfl⟩; exact connectedComponentIn_subset _ x₁
            have hbp := border_cell_vertex_inter_borderPlus_subset π hc₀ hbd₀ htc₀
              ⟨hm₁.1, hΘ₁_bd hm₁.2⟩ hw_c₀ (Or.inl hw₁)
            rcases hbp with (hbs₁ | ⟨_, hEq⟩) | (hbs₂ | ⟨_, hEq⟩)
            · exact Set.disjoint_left.mp
                (π.p4_disjoint Θ₁ hΘ₁ Θ hΘ (hΘ₂_eq ▸ hne_Θ) m₁ hm₁ n₁ hn₁_Θ) hw₁ hbs₁
            · have hn₁_not_Θ₁ : n₁ ∉ Θ₁ := fun h =>
                hne_Θ (by
                  rcases hΘ₁ with ⟨x₁, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
                  exact ((connectedComponentIn_eq h).trans
                    (connectedComponentIn_eq hn₁_Θ.2).symm).trans hΘ₂_eq.symm)
              exact π.p4_notMem Θ₁ hΘ₁ m₁ hm₁ n₁ (hdom ▸ hn₁_Θ.1) hn₁_not_Θ₁ (hEq ▸ hw₁)
            · exact Set.disjoint_left.mp
                (π.p4_disjoint Θ₁ hΘ₁ Θ hΘ (hΘ₂_eq ▸ hne_Θ) m₁ hm₁ n₂ hn₂_Θ) hw₁ hbs₂
            · have hn₂_not_Θ₁ : n₂ ∉ Θ₁ := fun h =>
                hne_Θ (by
                  rcases hΘ₁ with ⟨x₁, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
                  exact ((connectedComponentIn_eq h).trans
                    (connectedComponentIn_eq hn₂_Θ.2).symm).trans hΘ₂_eq.symm)
              exact π.p4_notMem Θ₁ hΘ₁ m₁ hm₁ n₂ (hdom ▸ hn₂_Θ.1) hn₂_not_Θ₁ (hEq ▸ hw₁)
          · rw [hbs'_other m₁ hm₁_n₁] at hw₁
            rw [hbs'_other m₂ hm₂_n₁] at hw₂
            exact Set.disjoint_left.mp (π.p4_disjoint Θ₁ hΘ₁ Θ₂ hΘ₂ hne_Θ m₁ hm₁ m₂ hm₂) hw₁ hw₂
      p4_notMem := fun Θ₁ hΘ₁ m₁ hm₁ m₂ hm₂ hnot => by
        by_cases hm₁_n₁ : m₁ = n₁
        · have hΘ₁_eq : Θ₁ = Θ := by
            rcases hΘ₁ with ⟨x₁, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
            exact (connectedComponentIn_eq (hm₁_n₁ ▸ hm₁.2)).trans
              (connectedComponentIn_eq hn₁_Θ.2).symm
          rw [hm₁_n₁, hbs'_n₁]
          intro hmem
          exact nodeVertex_notMem_border_cellGraph_of_notMem_cuff π hdom hnode_cell
            hΘ hc₀ hc₀_Θ htc₀ (hdom ▸ hm₂) (hΘ₁_eq ▸ hnot) (hsep.left_le.vertexSet_subset hmem.1.1)
        · rw [hbs'_other m₁ hm₁_n₁]
          exact π.p4_notMem Θ₁ hΘ₁ m₁ hm₁ m₂ hm₂ hnot
      p5 := fun d hd hint_d w hwd ⟨d', hd', hne_d, hwd'⟩ => by
        have hd_diff : d ∈ π.Γ.C \ {c₀, c₁} :=
          ⟨hd, by rintro (rfl | rfl) <;> [exact hint_d hbd₀; exact hint_d hbd₁]⟩
        rw [hcellG'_other d hd_diff] at hwd
        have hex_c' : ∃ c' ∈ π.Γ.C, c' ≠ d ∧ w ∈ (π.cellGraph c').vertexSet := by
          by_cases hd'_c₀ : d' = c₀
          · rw [hd'_c₀, hcellG'_c₀] at hwd'
            exact ⟨c₀, hc₀, Ne.symm ( fun h => hd_diff.2
                (Or.inl h) ), hsep.right_le.vertexSet_subset hwd'⟩
          · by_cases hd'_c₁ : d' = c₁
            · rw [hd'_c₁, hcellG'_c₁] at hwd'
              rcases hwd' with hwA₁ | hwc₁
              · exact ⟨c₀, hc₀, Ne.symm (fun h => hd_diff.2
                  (Or.inl h)), hsep.left_le.vertexSet_subset hwA₁⟩
              · exact ⟨c₁, hc₁, Ne.symm (fun h => hd_diff.2 (Or.inr h)), hwc₁⟩
            · have hd'_diff : d' ∈ π.Γ.C \ {c₀, c₁} :=
                ⟨hd', by rintro (rfl | rfl) <;> contradiction⟩
              rw [hcellG'_other d' hd'_diff] at hwd'
              exact ⟨d', hd', hne_d, hwd'⟩
        exact π.p5 d hd hint_d w hwd hex_c'
      p6 := fun d hd hbd_d w hwd ⟨d', hd', hne_d, hwd'⟩ => by
        change ∃ n ∈ tilde d, w ∈ bp' n
        by_cases hd_c₀ : d = c₀
        · rw [hd_c₀] at hwd hne_d ⊢
          rw [hcellG'_c₀] at hwd
          have hw_c₀ : w ∈ (π.cellGraph c₀).vertexSet := hsep.right_le.vertexSet_subset hwd
          have hw_cases : w ∈ bp' n₁ ∨ w ∈ π.borderPlus n₂ := by
            by_cases hd'_c₁ : d' = c₁
            · rw [hd'_c₁, hcellG'_c₁] at hwd'
              rcases hwd' with hwA₁ | hwc₁
              · exact Or.inl (hbp'_n₁ ▸ ⟨hwA₁, hwd⟩)
              · rcases border_cell_vertex_mem_borderPlus_of_mem_other π hc₀ hbd₀ htc₀
                  hw_c₀ hc₁ hc₁_ne_c₀ hwc₁ with hw_n₁ | hw_n₂
                · exact Or.inl (hbp'_n₁ ▸ ⟨hbp₁_A₁ hw_n₁, hwd⟩)
                · exact Or.inr hw_n₂
            · have hd'_diff : d' ∈ π.Γ.C \ {c₀, c₁} :=
                ⟨hd', by rintro (h | h) <;> [exact hne_d h; exact hd'_c₁ h]⟩
              rw [hcellG'_other d' hd'_diff] at hwd'
              rcases border_cell_vertex_mem_borderPlus_of_mem_other π hc₀ hbd₀ htc₀
                hw_c₀ hd' hne_d hwd' with hw_n₁ | hw_n₂
              · exact Or.inl (hbp'_n₁ ▸ ⟨hbp₁_A₁ hw_n₁, hwd⟩)
              · exact Or.inr hw_n₂
          rcases hw_cases with hw₁ | hw₂
          · exact ⟨n₁, htc₀ ▸ Or.inl rfl, hw₁⟩
          · exact ⟨n₂, htc₀ ▸ Or.inr rfl, (hbp'_other n₂ hne.symm) ▸ hw₂⟩
        · by_cases hd_c₁ : d = c₁
          · rw [hd_c₁] at hwd hne_d ⊢
            rw [hcellG'_c₁] at hwd
            have hw_cases : w ∈ bp' n₁ ∨ w ∈ π.borderPlus n₃ := by
              by_cases hd'_c₀ : d' = c₀
              · rw [hd'_c₀, hcellG'_c₀] at hwd'
                rcases hwd with hwA₁ | hwc₁
                · exact Or.inl (hbp'_n₁ ▸ ⟨hwA₁, hwd'⟩)
                · rcases border_cell_vertex_mem_borderPlus_of_mem_other π hc₁ hbd₁ htc₁
                    hwc₁ hc₀ hc₁_ne_c₀.symm (hsep.right_le.vertexSet_subset hwd') with hw_n₁ | hw_n₃
                  · exact Or.inl (hbp'_n₁ ▸ ⟨hbp₁_A₁ hw_n₁, hwd'⟩)
                  · exact Or.inr hw_n₃
              · have hd'_diff : d' ∈ π.Γ.C \ {c₀, c₁} :=
                  ⟨hd', by rintro (h | h) <;> [exact hd'_c₀ h; exact hne_d h]⟩
                rw [hcellG'_other d' hd'_diff] at hwd'
                rcases hwd with hwA₁ | hwc₁
                · rcases hw_c₀_other w (hsep.left_le.vertexSet_subset hwA₁) d' hd'_diff hwd' with
                    hw₁ | hw_n₂ | hw_n₃
                  · exact Or.inl hw₁
                  · exact Or.inl (hbp'_n₁ ▸ ⟨hwA₁, hbp₂_A₂ hw_n₂⟩)
                  · exact Or.inr hw_n₃
                · rcases border_cell_vertex_mem_borderPlus_of_mem_other π hc₁ hbd₁ htc₁
                    hwc₁ hd' hne_d hwd' with hw_n₁ | hw_n₃
                  · rcases hw_c₀_other w (hsep.left_le.vertexSet_subset
                      (hbp₁_A₁ hw_n₁)) d' hd'_diff hwd' with
                      hw₁ | hw_n₂ | hw_n₃
                    · exact Or.inl hw₁
                    · exact Or.inl (hbp'_n₁ ▸ ⟨hbp₁_A₁ hw_n₁, hbp₂_A₂ hw_n₂⟩)
                    · exact Or.inr hw_n₃
                  · exact Or.inr hw_n₃
            rcases hw_cases with hw₁ | hw₃
            · exact ⟨n₁, htc₁ ▸ Or.inl rfl, hw₁⟩
            · exact ⟨n₃, htc₁ ▸ Or.inr rfl, (hbp'_other n₃ hne₁₃.symm) ▸ hw₃⟩
          · have hd_diff : d ∈ π.Γ.C \ {c₀, c₁} :=
              ⟨hd, by rintro (rfl | rfl) <;> contradiction⟩
            rw [hcellG'_other d hd_diff] at hwd
            have hex_c' : ∃ c' ∈ π.Γ.C, c' ≠ d ∧ w ∈ (π.cellGraph c').vertexSet := by
              by_cases hd'_c₀ : d' = c₀
              · rw [hd'_c₀, hcellG'_c₀] at hwd'
                exact ⟨c₀, hc₀, Ne.symm hd_c₀, hsep.right_le.vertexSet_subset hwd'⟩
              · by_cases hd'_c₁ : d' = c₁
                · rw [hd'_c₁, hcellG'_c₁] at hwd'
                  rcases hwd' with hwA₁ | hwc₁
                  · exact ⟨c₀, hc₀, Ne.symm hd_c₀, hsep.left_le.vertexSet_subset hwA₁⟩
                  · exact ⟨c₁, hc₁, Ne.symm hd_c₁, hwc₁⟩
                · have hd'_diff : d' ∈ π.Γ.C \ {c₀, c₁} :=
                    ⟨hd', by rintro (rfl | rfl) <;> contradiction⟩
                  rw [hcellG'_other d' hd'_diff] at hwd'
                  exact ⟨d', hd', hne_d, hwd'⟩
            obtain ⟨m, hm_td, hwm⟩ := π.p6 d hd hbd_d w hwd hex_c'
            have hm_ne_n₁ : m ≠ n₁ := fun h =>
              hd_diff.2 ((hd_iff d hd hbd_d).mp (h ▸ hm_td))
            exact ⟨m, hm_td, (hbp'_other m hm_ne_n₁) ▸ hwm⟩
      p7 := by
        intro Θ₁ hΘ₁ m₁ hm₁ m₂ hm₂ m₃ hm₃ m₄ hm₄ hord w hw₁ hw₃
        change w ∈ bp' m₂ ∨ w ∈ bp' m₄
        have hp7_aux : ∀ a b c d_n : π.S,
            a ∈ π.Γ.N ∩ Θ₁ → b ∈ π.Γ.N ∩ Θ₁ → c ∈ π.Γ.N ∩ Θ₁ → d_n ∈ π.Γ.N ∩ Θ₁ →
            a ≠ b → b ≠ c → c ≠ d_n → d_n ≠ a →
            GM19.InOrderOn Θ₁ a b c d_n →
            (a = n₁ ∨ b = n₁ ∨ (a ≠ n₁ ∧ b ≠ n₁ ∧ c ≠ n₁ ∧ d_n ≠ n₁)) →
            w ∈ bp' a → w ∈ bp' c →
            w ∈ bp' b ∨ w ∈ bp' d_n := by
          intro a b c d_n ha hb hc hd_n hab hbc hcd hda hord' hcases hwa hwc
          rcases hcases with ha_eq | hb_eq | ⟨ha_ne, hb_ne, hc_ne, hd_ne⟩
          · have hΘ₁_eq : Θ₁ = Θ := by
              rcases hΘ₁ with ⟨x₁, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
              exact (connectedComponentIn_eq (ha_eq ▸ ha.2)).trans
                (connectedComponentIn_eq hn₁_Θ.2).symm
            rw [ha_eq] at hab hda hord' hwa
            rw [hΘ₁_eq] at hb hc hd_n hord'
            have hb_ne : b ≠ n₁ := Ne.symm hab
            have hd_ne : d_n ≠ n₁ := hda
            have hc_ne : c ≠ n₁ := fun h => h_inOrder_eq hab hda (h ▸ hord')
            rw [hbp'_other b hb_ne, hbp'_other d_n hd_ne]
            rw [hbp'_other c hc_ne] at hwc
            rw [hbp'_n₁] at hwa
            have hw_c₀ : w ∈ (π.cellGraph c₀).vertexSet := hsep.left_le.vertexSet_subset hwa.1
            have hbp_u := border_cell_vertex_inter_borderPlus_subset π hc₀ hbd₀ htc₀
              ⟨hc.1, hΘ_bd hc.2⟩ hw_c₀ hwc
            have hn₁_cl : n₁ ∈ closure c₀ := (htc₀ ▸ Or.inl rfl : n₁ ∈ tilde c₀).1
            rcases hbp_u with hw_n₁ | hw_n₂
            · exact π.p7 Θ hΘ n₁ hn₁_Θ b hb c hc d_n hd_n hord' w hw_n₁ hwc
            · have hn₂_cl : n₂ ∈ closure c₀ ∩ Θ := ⟨(htc₀ ▸ Or.inr rfl : n₂ ∈ tilde c₀).1, hn₂_Θ.2⟩
              have hord₂ := inOrderOn_of_mem_closure_border_cell_left π.Γ hΘ hc₀ hc₀_Θ
                hab hbc hcd hda hb.1 hd_n.1 hn₁_cl hord' hn₂_cl
              exact π.p7 Θ hΘ n₂ hn₂_Θ b hb c hc d_n hd_n hord₂ w hw_n₂ hwc
          · have hΘ₁_eq : Θ₁ = Θ := by
              rcases hΘ₁ with ⟨x₁, _, rfl⟩; rcases hΘ with ⟨x₀, _, rfl⟩
              exact (connectedComponentIn_eq (hb_eq ▸ hb.2)).trans
                (connectedComponentIn_eq hn₁_Θ.2).symm
            rw [hb_eq] at hab hbc hord' ⊢
            rw [hΘ₁_eq] at ha hc hd_n hord'
            have ha_ne : a ≠ n₁ := hab
            have hc_ne : c ≠ n₁ := Ne.symm hbc
            have hd_ne : d_n ≠ n₁ := fun h =>
              h_inOrder_eq hbc ha_ne (h ▸ inOrderOn_cyclic hord')
            rw [hbp'_n₁, hbp'_other d_n hd_ne]
            rw [hbp'_other a ha_ne] at hwa
            rw [hbp'_other c hc_ne] at hwc
            have hn₁_cl : n₁ ∈ closure c₀ := (htc₀ ▸ Or.inl rfl : n₁ ∈ tilde c₀).1
            have hn₂_cl : n₂ ∈ closure c₀ ∩ Θ := ⟨(htc₀ ▸ Or.inr rfl : n₂ ∈ tilde c₀).1, hn₂_Θ.2⟩
            have hord₂ := inOrderOn_of_mem_closure_border_cell_mid π.Γ hΘ hc₀ hc₀_Θ
              hab hbc hcd hda ha.1 hc.1 hn₁_cl hord' hn₂_cl
            have hp₁ := π.p7 Θ hΘ a ha n₁ hn₁_Θ c hc d_n hd_n hord' w hwa hwc
            have hp₂ := π.p7 Θ hΘ a ha n₂ hn₂_Θ c hc d_n hd_n hord₂ w hwa hwc
            rcases hp₁ with hw_n₁ | hw_d
            · rcases hp₂ with hw_n₂ | hw_d
              · exact Or.inl ⟨hbp₁_A₁ hw_n₁, hbp₂_A₂ hw_n₂⟩
              · exact Or.inr hw_d
            · exact Or.inr hw_d
          · rw [hbp'_other b hb_ne, hbp'_other d_n hd_ne]
            rw [hbp'_other a ha_ne] at hwa
            rw [hbp'_other c hc_ne] at hwc
            exact π.p7 Θ₁ hΘ₁ a ha b hb c hc d_n hd_n hord' w hwa hwc
        by_cases h12 : m₁ = m₂
        · exact Or.inl (h12 ▸ hw₁)
        by_cases h23 : m₂ = m₃
        · exact Or.inl (h23.symm ▸ hw₃)
        by_cases h34 : m₃ = m₄
        · exact Or.inr (h34 ▸ hw₃)
        by_cases h41 : m₄ = m₁
        · exact Or.inr (h41.symm ▸ hw₁)
        by_cases hm₁_n₁ : m₁ = n₁
        · exact hp7_aux m₁ m₂ m₃ m₄ hm₁ hm₂ hm₃ hm₄ h12 h23 h34 h41 hord (Or.inl hm₁_n₁) hw₁ hw₃
        by_cases hm₂_n₁ : m₂ = n₁
        · exact hp7_aux m₁ m₂ m₃ m₄ hm₁ hm₂ hm₃ hm₄ h12 h23 h34 h41 hord
            (Or.inr (Or.inl hm₂_n₁)) hw₁ hw₃
        by_cases hm₃_n₁ : m₃ = n₁
        · exact (hp7_aux m₃ m₄ m₁ m₂ hm₃ hm₄ hm₁ hm₂ h34 h41 h12 h23
            (inOrderOn_cyclic2 hord) (Or.inl hm₃_n₁) hw₃ hw₁).symm
        by_cases hm₄_n₁ : m₄ = n₁
        · exact (hp7_aux m₃ m₄ m₁ m₂ hm₃ hm₄ hm₁ hm₂ h34 h41 h12 h23
            (inOrderOn_cyclic2 hord) (Or.inr (Or.inl hm₄_n₁)) hw₃ hw₁).symm
        exact hp7_aux m₁ m₂ m₃ m₄ hm₁ hm₂ hm₃ hm₄ h12 h23 h34 h41 hord
          (Or.inr (Or.inr ⟨hm₁_n₁, hm₂_n₁, hm₃_n₁, hm₄_n₁⟩)) hw₁ hw₃ }
  have hbp₁_fin : (π.borderPlus n₁).Finite :=
    (π.cellGraph c₀).vertexSet_finite.subset (π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₁_tc)
  have hbp₂_fin : (π.borderPlus n₂).Finite :=
    (π.cellGraph c₀).vertexSet_finite.subset hbp₂_sub
  have hbp₃_fin : (π.borderPlus n₃).Finite :=
    (π.cellGraph c₁).vertexSet_finite.subset (π.borderPlus_subset_cellGraph hc₁ hbd₁ hn₃_tc₁)
  have hinter_fin : (A₁.vertexSet ∩ A₂.vertexSet).Finite :=
    A₁.vertexSet_finite.subset inter_subset_left
  have hinter_le_q : (A₁.vertexSet ∩ A₂.vertexSet).ncard ≤ π.warpAt Θ := by
    have hsub : A₁.vertexSet ∩ A₂.vertexSet ⊆
        insert (π.nodeVertex n₁) ((A₁ ∩ A₂).vertexSet \ {π.nodeVertex n₁}) := by
      intro x hx
      by_cases hEq : x = π.nodeVertex n₁
      · exact Or.inl hEq
      · exact Or.inr ⟨hx, hEq⟩
    have hfin_diff : ((A₁ ∩ A₂).vertexSet \ {π.nodeVertex n₁}).Finite :=
      hinter_fin.subset sdiff_subset
    have h1 := ncard_le_ncard hsub (hfin_diff.insert _)
    have h2 := ncard_insert_le (π.nodeVertex n₁) ((A₁ ∩ A₂).vertexSet \ {π.nodeVertex n₁})
    omega
  have hw_le : π.warpAt Θ ≤ p := (π.warpAt_le_warp hΘ).trans hwarp
  have hπ'_central : π'.IsCentral 𝒯 := by
    intro c hc
    by_cases hc_c₀ : c = c₀
    · rw [hc_c₀]
      change ∃ B, (cellG' c₀, B) ∈ 𝒯
      rw [hcellG'_c₀]
      have hatt_sub : attachments G A₂ ⊆
          (π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ (A₁.vertexSet ∩ A₂.vertexSet) := by
        rintro x ⟨hx₂, e, ⟨heG, he_not₂⟩, hinc⟩
        by_cases he₀ : e ∈ (π.cellGraph c₀).edgeSet
        · have he₁ : e ∈ A₁.edgeSet := (hsep.edgeSet_union ▸ he₀).resolve_right he_not₂
          have hinc₀ : (π.cellGraph c₀).Inc e x :=
            (inc_iff_of_le (π.cellGraph_le c₀ hc₀) he₀).2 hinc
          have hinc₁ : A₁.Inc e x := (inc_iff_of_le hsep.left_le he₁).2 hinc₀
          exact Or.inr ⟨A₁.vertex_mem_of_inc hinc₁, hx₂⟩
        · have hx_att₀ : x ∈ attachments G (π.cellGraph c₀) :=
            ⟨hsep.right_le.vertexSet_subset hx₂, e, ⟨heG, he₀⟩, hinc⟩
          have hx_ov := π.attachments_cellGraph_subset_otherVertices hc₀ hx_att₀
          rcases hx_ov.2 with ⟨d, hd, hdc₀, hxd⟩
          exact Or.inl (border_cell_vertex_mem_borderPlus_of_mem_other π hc₀ hbd₀ htc₀
            hx_ov.1 hd hdc₀ hxd)
      have hfin_rhs : ((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪
          (A₁.vertexSet ∩ A₂.vertexSet)).Finite :=
        (hbp₁_fin.union hbp₂_fin).union hinter_fin
      have hatt_lt : (attachments G A₂).ncard < θ := by
        have h1 := ncard_le_ncard hatt_sub hfin_rhs
        have h2 := ncard_union_le (π.borderPlus n₁ ∪ π.borderPlus n₂) (A₁.vertexSet ∩ A₂.vertexSet)
        have h3 := ncard_union_le (π.borderPlus n₁) (π.borderPlus n₂)
        have hbp₁_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₁_Θ
        have hbp₂_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₂_Θ
        omega
      exact IsSmallWrt.mono h𝒯 (htrue.1 c₀ hc₀) hsep.right_le hatt_lt
    · by_cases hc_c₁ : c = c₁
      · rw [hc_c₁]
        change ∃ B, (cellG' c₁, B) ∈ 𝒯
        rw [hcellG'_c₁]
        have hatt_sub : attachments G (A₁ ∪ π.cellGraph c₁) ⊆
            ((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ π.borderPlus n₃) ∪
              (A₁.vertexSet ∩ A₂.vertexSet) := by
          refine attachments_union_subset.trans ?_
          rintro x (hxA₁ | hxc₁)
          · rcases hxA₁ with ⟨hx₁, e, ⟨heG, he_not₁⟩, hinc⟩
            by_cases he₀ : e ∈ (π.cellGraph c₀).edgeSet
            · have he₂ : e ∈ A₂.edgeSet := (hsep.edgeSet_union ▸ he₀).resolve_left he_not₁
              have hinc₀ : (π.cellGraph c₀).Inc e x :=
                (inc_iff_of_le (π.cellGraph_le c₀ hc₀) he₀).2 hinc
              have hinc₂ : A₂.Inc e x := (inc_iff_of_le hsep.right_le he₂).2 hinc₀
              exact Or.inr ⟨hx₁, A₂.vertex_mem_of_inc hinc₂⟩
            · have hx_att₀ : x ∈ attachments G (π.cellGraph c₀) :=
                ⟨hsep.left_le.vertexSet_subset hx₁, e, ⟨heG, he₀⟩, hinc⟩
              have hx_ov := π.attachments_cellGraph_subset_otherVertices hc₀ hx_att₀
              rcases hx_ov.2 with ⟨d, hd, hdc₀, hxd⟩
              exact Or.inl (Or.inl (border_cell_vertex_mem_borderPlus_of_mem_other π hc₀ hbd₀ htc₀
                hx_ov.1 hd hdc₀ hxd))
          · have hx_ov := π.attachments_cellGraph_subset_otherVertices hc₁ hxc₁
            rcases hx_ov.2 with ⟨d, hd, hdc₁, hxd⟩
            rcases border_cell_vertex_mem_borderPlus_of_mem_other π hc₁ hbd₁ htc₁
              hx_ov.1 hd hdc₁ hxd with hx_n₁ | hx_n₃
            · exact Or.inl (Or.inl (Or.inl hx_n₁))
            · exact Or.inl (Or.inr hx_n₃)
        have hfin_rhs : (((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ π.borderPlus n₃) ∪
            (A₁.vertexSet ∩ A₂.vertexSet)).Finite :=
          ((hbp₁_fin.union hbp₂_fin).union hbp₃_fin).union hinter_fin
        have hatt_lt : (attachments G (A₁ ∪ π.cellGraph c₁)).ncard < θ := by
          have h1 := ncard_le_ncard hatt_sub hfin_rhs
          have h2 := ncard_union_le ((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ π.borderPlus n₃)
            (A₁.vertexSet ∩ A₂.vertexSet)
          have h3 := ncard_union_le (π.borderPlus n₁ ∪ π.borderPlus n₂) (π.borderPlus n₃)
          have h4 := ncard_union_le (π.borderPlus n₁) (π.borderPlus n₂)
          have hbp₁_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₁_Θ
          have hbp₂_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₂_Θ
          have hbp₃_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₃_Θ
          omega
        have hle_union : A₁ ∪ π.cellGraph c₁ ≤ π.cellGraph c₀ ∪ π.cellGraph c₁ :=
          (le_iff_of_le (union_le hA₁_le_G (π.cellGraph_le c₁ hc₁))
            (union_le (π.cellGraph_le c₀ hc₀) (π.cellGraph_le c₁ hc₁))).mpr
            ⟨union_subset_union_left _ hsep.left_le.vertexSet_subset, union_subset_union_left _
                hsep.left_le.edgeSet_subset⟩
        exact theorem_4_1_ii h𝒯 (htrue.1 c₀ hc₀) (htrue.1 c₁ hc₁) hle_union hatt_lt
      · change ∃ B, (cellG' c, B) ∈ 𝒯
        rw [hcellG'_other c ⟨hc, by rintro (h | h) <;> [exact hc_c₀ h; exact hc_c₁ h]⟩]
        exact htrue.1 c hc
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  have hbs₂_le : (π.borderSet n₂).ncard ≤ π.warpAt Θ :=
    π.ncard_borderSet_le_warpAt hΘ hΘ_arc hn₂_Θ
  have hbs₃_le : (π.borderSet n₃).ncard ≤ π.warpAt Θ :=
    π.ncard_borderSet_le_warpAt hΘ hΘ_arc hn₃_Θ
  have hbs'₁_le : (bs' n₁).ncard ≤ π.warpAt Θ := by
    rw [hbs'_n₁]
    change ((A₁.vertexSet ∩ A₂.vertexSet) \ {π.nodeVertex n₁}).ncard < π.warpAt Θ at hlt_q
    omega
  have hbp'₁_le : (bp' n₁).ncard ≤ π.warpAt Θ := by
    rw [hbp'_n₁]; exact hinter_le_q
  have hcw'_c₀ : π'.cellWarp c₀ ≤ π.warpAt Θ := by
    refine csInf_le (OrderBot.bddBelow _) ?_
    intro u₁ hu₁ u₂ hu₂ hu_ne
    change (bs' u₁).ncard ≤ π.warpAt Θ ∧ (bs' u₂).ncard ≤ π.warpAt Θ ∧
      ((bp' u₁).ncard = π.warpAt Θ + 1 → (bp' u₂).ncard = π.warpAt Θ + 1 → _)
    rw [htc₀] at hu₁ hu₂
    rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
    · exact (hu_ne (h1.trans h2.symm)).elim
    · rw [h1, h2, hbs'_other n₂ hne.symm]
      refine ⟨hbs'₁_le, hbs₂_le, fun hbp1 _ => by omega⟩
    · rw [h1, h2, hbs'_other n₂ hne.symm]
      refine ⟨hbs₂_le, hbs'₁_le, fun _ hbp2 => by omega⟩
    · exact (hu_ne (h1.trans h2.symm)).elim
  have hcw'_c₁ : π'.cellWarp c₁ ≤ π.warpAt Θ := by
    refine csInf_le (OrderBot.bddBelow _) ?_
    intro u₁ hu₁ u₂ hu₂ hu_ne
    change (bs' u₁).ncard ≤ π.warpAt Θ ∧ (bs' u₂).ncard ≤ π.warpAt Θ ∧
      ((bp' u₁).ncard = π.warpAt Θ + 1 → (bp' u₂).ncard = π.warpAt Θ + 1 → _)
    rw [htc₁] at hu₁ hu₂
    rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
    · exact (hu_ne (h1.trans h2.symm)).elim
    · rw [h1, h2, hbs'_other n₃ hne₁₃.symm]
      refine ⟨hbs'₁_le, hbs₃_le, fun hbp1 _ => by omega⟩
    · rw [h1, h2, hbs'_other n₃ hne₁₃.symm]
      refine ⟨hbs₃_le, hbs'₁_le, fun _ hbp2 => by omega⟩
    · exact (hu_ne (h1.trans h2.symm)).elim
  have hcw'_other : ∀ d ∈ π.Γ.C \ {c₀, c₁}, (d ∩ bd π.S).Nonempty →
      π'.cellWarp d = π.cellWarp d := by
    rintro d ⟨hd, hd_not⟩ hbd_d
    change sInf {p | π'.CellWarpLE d p} = sInf {p | π.CellWarpLE d p}
    congr 1; ext q
    change (∀ u₁ ∈ tilde d, ∀ u₂ ∈ tilde d, u₁ ≠ u₂ → _) ↔
      (∀ u₁ ∈ tilde d, ∀ u₂ ∈ tilde d, u₁ ≠ u₂ → _)
    refine forall₂_congr fun u₁ hu₁ => forall₂_congr fun u₂ hu₂ => imp_congr_right fun _ => ?_
    have hu₁_ne : u₁ ≠ n₁ := fun h => hd_not ((hd_iff d hd hbd_d).mp (h ▸ hu₁))
    have hu₂_ne : u₂ ≠ n₁ := fun h => hd_not ((hd_iff d hd hbd_d).mp (h ▸ hu₂))
    change ((bs' u₁).ncard ≤ q ∧ (bs' u₂).ncard ≤ q ∧
      ((bp' u₁).ncard = q + 1 → (bp' u₂).ncard = q + 1 →
        Portrayal.LinkagePairs (cellG' d).skeleton (bp' u₁) (bp' u₂) (q + 1)
          (π.nodeVertex u₁) (π.nodeVertex u₂))) ↔ _
    rw [hbs'_other u₁ hu₁_ne, hbs'_other u₂ hu₂_ne, hbp'_other u₁ hu₁_ne, hbp'_other u₂ hu₂_ne,
      hcellG'_other d ⟨hd, hd_not⟩]
  have hwarpAt_le : ∀ Θ' ∈ cuffs π.S, π'.warpAt Θ' ≤ π.warpAt Θ' := by
    intro Θ' hΘ'
    have hΘ'_bd : Θ' ⊆ bd π.S := by
      rcases hΘ' with ⟨x', _, rfl⟩; exact connectedComponentIn_subset _ x'
    rw [π'.warpAt_le_iff]
    intro d hd hd_Θ'
    by_cases hd_c₀ : d = c₀
    · rw [hd_c₀] at hd_Θ' ⊢
      have hΘ'_eq : Θ' = Θ := hsub_cuff₀.2.2.2.2 Θ' hΘ' hd_Θ'
      rw [hΘ'_eq]; exact hcw'_c₀
    · by_cases hd_c₁ : d = c₁
      · rw [hd_c₁] at hd_Θ' ⊢
        have hΘ'_eq : Θ' = Θ := hsub_cuff₁.2.2.2.2 Θ' hΘ' hd_Θ'
        rw [hΘ'_eq]; exact hcw'_c₁
      · have hd_diff : d ∈ π.Γ.C \ {c₀, c₁} :=
          ⟨hd, by rintro (h | h) <;> [exact hd_c₀ h; exact hd_c₁ h]⟩
        have hbd_d : (d ∩ bd π.S).Nonempty := hd_Θ'.mono (inter_subset_inter_right _ hΘ'_bd)
        rw [hcw'_other d hd_diff hbd_d]
        exact π.cellWarp_le_warpAt hd hd_Θ'
  have hwarpAt_eq : ∀ Θ' ∈ cuffs π.S, π'.warpAt Θ' = π.warpAt Θ' := by
    intro Θ' hΘ'
    refine le_antisymm (hwarpAt_le Θ' hΘ') ?_
    by_contra hlt
    have hsimpler : π'.IsSimpler π := by
      right
      refine ⟨Homeomorph.refl π.S, ?_, Θ', hΘ', ?_⟩
      · intro Θ'' hΘ''
        rw [Homeomorph.refl_apply, image_id]
        exact hwarpAt_le Θ'' hΘ''
      · rw [Homeomorph.refl_apply, image_id]
        exact lt_of_not_ge hlt
    exact htrue.2.1 π' hπ'_central hsimpler
  have hwarp'_eq : π'.warp = π.warp := by
    change (if (cuffs π.S).Nonempty
        then max 1 (sSup {p | ∃ Θ' ∈ cuffs π.S, p = π'.warpAt Θ'}) else 1) =
      (if (cuffs π.S).Nonempty then max 1 (sSup {p | ∃ Θ' ∈ cuffs π.S, p = π.warpAt Θ'}) else 1)
    congr 2; congr 1; ext q
    exact exists_congr fun Θ' => and_congr_right fun hΘ' => by rw [hwarpAt_eq Θ' hΘ']
  have hsimpler_iff : ∀ {G' : Hypergraph α β} (π'' : Portrayal G'),
      π''.IsSimpler π' ↔ π''.IsSimpler π := by
    intro G' π''
    change ((IsSimplerThan π''.S π.S ∧ π''.warp ≤ π'.warp) ∨
      ∃ ψ : π''.S ≃ₜ π.S, (∀ Θ' ∈ cuffs π''.S, π''.warpAt Θ' ≤ π'.warpAt (ψ '' Θ')) ∧
        ∃ Θ' ∈ cuffs π''.S, π''.warpAt Θ' < π'.warpAt (ψ '' Θ')) ↔
      ((IsSimplerThan π''.S π.S ∧ π''.warp ≤ π.warp) ∨
      ∃ ψ : π''.S ≃ₜ π.S, (∀ Θ' ∈ cuffs π''.S, π''.warpAt Θ' ≤ π.warpAt (ψ '' Θ')) ∧
        ∃ Θ' ∈ cuffs π''.S, π''.warpAt Θ' < π.warpAt (ψ '' Θ'))
    rw [hwarp'_eq]
    refine or_congr Iff.rfl (exists_congr fun ψ => ?_)
    have hψ_cuff : ∀ Θ' ∈ cuffs π''.S, ψ '' Θ' ∈ cuffs π.S :=
      fun Θ' hΘ' => image_cuff_mem_cuffs ψ hΘ'
    refine and_congr (forall₂_congr fun Θ' hΘ' => ?_)
      (exists_congr fun Θ' => and_congr_right fun hΘ' => ?_)
    · rw [hwarpAt_eq (ψ '' Θ') (hψ_cuff Θ' hΘ')]
    · rw [hwarpAt_eq (ψ '' Θ') (hψ_cuff Θ' hΘ')]
  have htruer_iff : ∀ π'' : Portrayal G, π''.IsTruer π' ↔ π''.IsTruer π := fun _ => Iff.rfl
  have hres_iff : ∀ π'' : Portrayal G, π''.Resembles π' ↔ π''.Resembles π := by
    intro π''
    refine exists_congr fun ψ => forall₂_congr fun Θ' hΘ' => ?_
    rw [hwarpAt_eq (ψ '' Θ') (image_cuff_mem_cuffs ψ hΘ')]
  have hπ'_true : π'.IsTrue 𝒯 :=
    ⟨hπ'_central,
      fun π'' hcent hsimp => htrue.2.1 π'' hcent ((hsimpler_iff π'').mp hsimp),
      fun π'' hcent htr hres =>
        htrue.2.2 π'' hcent ((htruer_iff π'').mp htr) ((hres_iff π'').mp hres)⟩
  have hπ'_red : π'.IsRedundant 𝒯 θ (2 * p + 3) :=
    ⟨hred.1, fun Z hZ hZ_le π'' hcent hsimp =>
      hred.2 Z hZ hZ_le π'' hcent ((hsimpler_iff π'').mp hsimp)⟩
  have hπ'_warp : π'.warp ≤ p := hwarp'_eq ▸ hwarp
  have h94 := theorem_9_4_proof h𝒯 π' hπ'_true hπ'_red hπ'_warp hθ hΘ hn₁_Θ
  change (bs' n₁).ncard = π'.warpAt Θ at h94
  rw [hbs'_n₁, hwarpAt_eq Θ hΘ] at h94
  exact hlt_q.ne h94

/-- **Graph Minors XVII, (9.6)** (page 186):
"Let $c_0$ be a cell bordering a cuff $\Theta$ with $\tilde{c}_0 = \{n_1, n_2\}$, and let $\pi$
have warp $q$ at $\Theta$. Then there are $q$ mutually vertex-disjoint paths of $\alpha(c_0)^*$
from $\beta(n_1)$ to $\beta(n_2)$, each containing neither $\gamma(n_1)$ nor $\gamma(n_2)$." -/
theorem theorem_9_6_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hn₁_tc : n₁ ∈ tilde c₀) (hn₂_tc : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂) :
    ∃ L : Fin (π.warpAt Θ) →
        PathFromTo (π.cellGraph c₀).skeleton (π.borderSet n₁) (π.borderSet n₂),
      (Pairwise fun i j ↦ Disjoint {z | z ∈ (L i).walk.support} {z | z ∈ (L j).walk.support}) ∧
      ∀ i, π.nodeVertex n₁ ∉ (L i).walk.support ∧ π.nodeVertex n₂ ∉ (L i).walk.support := by
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  have hsub_cuff₀ := π.Γ.border_cell_subset_cuff hc₀ hΘ hc₀_Θ
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hsub_cuff₀.2.1 ▸ hc₀_Θ
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hn₁_Θ : n₁ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₁_tc
  have hn₂_Θ : n₂ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₂_tc
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁_Θ.1, hΘ_bd hn₁_Θ.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
  have hbs₁_eq : (π.borderSet n₁).ncard = π.warpAt Θ :=
    theorem_9_4_proof h𝒯 π htrue hred hwarp hθ hΘ hn₁_Θ
  have hbs₂_eq : (π.borderSet n₂).ncard = π.warpAt Θ :=
    theorem_9_4_proof h𝒯 π htrue hred hwarp hθ hΘ hn₂_Θ
  have hbp₁_sub : π.borderPlus n₁ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₁_tc
  have hbp₂_sub : π.borderPlus n₂ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₂_tc
  have hbs₁_sub_bp₁ : π.borderSet n₁ ⊆ π.borderPlus n₁ := fun _ h => Or.inl h
  have hbs₂_sub_bp₂ : π.borderSet n₂ ⊆ π.borderPlus n₂ := fun _ h => Or.inl h
  have hdiff₁ : π.borderPlus n₁ \ π.borderSet n₁ = {π.nodeVertex n₁} := by
    ext x
    simp only [Portrayal.borderPlus, mem_sdiff, mem_ofPred_eq, mem_singleton_iff,
      hdom ▸ hn₁_Θ.1, true_and]
    exact ⟨fun ⟨hx, hnot⟩ => hx.elim (fun h => (hnot h).elim) id,
      fun hEq => ⟨Or.inr hEq, hEq ▸ π.p3_notMem n₁ ⟨hdom ▸ hn₁_bd.1, hn₁_bd.2⟩⟩⟩
  have hdiff₂ : π.borderPlus n₂ \ π.borderSet n₂ = {π.nodeVertex n₂} := by
    ext x
    simp only [Portrayal.borderPlus, mem_sdiff, mem_ofPred_eq, mem_singleton_iff,
      hdom ▸ hn₂_Θ.1, true_and]
    exact ⟨fun ⟨hx, hnot⟩ => hx.elim (fun h => (hnot h).elim) id,
      fun hEq => ⟨Or.inr hEq, hEq ▸ π.p3_notMem n₂ ⟨hdom ▸ hn₂_bd.1, hn₂_bd.2⟩⟩⟩
  have hc₁ : HasDisjointPathsAvoiding (π.cellGraph c₀) (π.borderSet n₁) (π.borderPlus n₂)
      (π.borderPlus n₁ \ π.borderSet n₁) (π.warpAt Θ) := by
    rw [hdiff₁]
    exact claim_9_6 h𝒯 π htrue hred hwarp hθ hΘ hc₀ hc₀_Θ hn₁_tc hn₂_tc hne
  have hc₂ : HasDisjointPathsAvoiding (π.cellGraph c₀) (π.borderPlus n₁) (π.borderSet n₂)
      (π.borderPlus n₂ \ π.borderSet n₂) (π.warpAt Θ) := by
    rw [hdiff₂]
    exact hasDisjointPathsAvoiding_symm (π.cellGraph c₀) (π.borderSet n₂) (π.borderPlus n₁)
      {π.nodeVertex n₂} (π.warpAt Θ)
      (claim_9_6 h𝒯 π htrue hred hwarp hθ hΘ hc₀ hc₀_Θ hn₂_tc hn₁_tc hne.symm)
  rcases theorem_9_5_proof (π.cellGraph c₀) hbp₁_sub hbp₂_sub hbs₁_sub_bp₁ hbs₂_sub_bp₂
    hc₁ hc₂ with ⟨L, hdisj, havoid⟩ | hpaths
  · rw [hdiff₁, hdiff₂] at havoid
    refine ⟨L, hdisj, fun i => ?_⟩
    exact ⟨fun h1 => Set.disjoint_left.mp (havoid i) h1 (Or.inl rfl),
      fun h2 => Set.disjoint_left.mp (havoid i) h2 (Or.inr rfl)⟩
  · obtain ⟨L, hL_disj, hL_avoid, _⟩ :=
      extract_linkage_from_plus_linkage π hdom hΘ hc₀ hc₀_Θ hn₁_tc hn₂_tc hne
        hbs₁_eq hbs₂_eq hpaths
    exact ⟨L, hL_disj, hL_avoid⟩

/-- **Graph Minors XVII, (9.7)** (page 187):
"For every border node $n$, $\beta(n) \cap \gamma(N(\Gamma)) = \emptyset$." -/
theorem theorem_9_7_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {n : π.S} (hn : n ∈ π.Γ.N ∩ bd π.S) :
    Disjoint (π.borderSet n) (π.nodeVertex '' π.Γ.N) := by
  have : T2Space π.S := π.isSurface.2.1
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  refine Set.disjoint_left.mpr ?_
  rintro v hvn ⟨n', hn'_N, rfl⟩
  let Θ := connectedComponentIn (bd π.S) n
  have hΘ : Θ ∈ cuffs π.S := ⟨n, hn.2, rfl⟩
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  have hΘ_bd : Θ ⊆ bd π.S := connectedComponentIn_subset (bd π.S) n
  have hn_Θ : n ∈ π.Γ.N ∩ Θ := ⟨hn.1, mem_connectedComponentIn hn.2⟩
  have hn'_in_Θ : n' ∈ Θ := by
    by_contra hn'_not_Θ
    exact π.p4_notMem Θ hΘ n hn_Θ n' (hdom ▸ hn'_N) hn'_not_Θ hvn
  have hn'_Θ : n' ∈ π.Γ.N ∩ Θ := ⟨hn'_N, hn'_in_Θ⟩
  have hn'_bd : n' ∈ π.Γ.N ∩ bd π.S := ⟨hn'_N, hΘ_bd hn'_in_Θ⟩
  have hn_ne_n' : n ≠ n' := by
    rintro rfl
    exact π.p3_notMem n ⟨hdom ▸ hn.1, hn.2⟩ hvn
  set k := (π.Γ.N ∩ Θ).ncard
  obtain ⟨E⟩ : Nonempty (π.Γ.CuffEnumeration Θ k) := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
  have hk_ge2 : 2 ≤ k := E.two_le
  have hk_pos : 0 < k := by omega
  have hn'_range : n' ∈ range E.node := E.range_node ▸ hn'_Θ
  rcases hn'_range with ⟨idx, hidx_eq⟩
  let idx' : Fin k := ⟨(idx.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hidx_ne : idx ≠ idx' := by
    intro hEq
    have hval : idx.val = (idx.val + 1) % k := congrArg Fin.val hEq
    have hi_lt : idx.val < k := idx.isLt
    by_cases hlast : idx.val + 1 = k
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  let c₀ := E.cell idx
  let n₂ := E.node idx'
  have hc₀_mem : c₀ ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := E.range_cell ▸ ⟨idx, rfl⟩
  have hc₀ : c₀ ∈ π.Γ.C := hc₀_mem.1
  have hc₀_Θ : (c₀ ∩ Θ).Nonempty := hc₀_mem.2
  have htc₀ : tilde c₀ = {n', n₂} := by
    change tilde (E.cell idx) = {n', E.node idx'}
    rw [E.cell_tilde idx, hidx_eq]
  have hne_n'₂ : n' ≠ n₂ := by
    rw [← hidx_eq]
    exact E.injective_node.ne hidx_ne
  obtain ⟨c₁, hc₁, hc₁_Θ, _, n₃, hne_n'₃, htc₁, _, hneighbors⟩ :=
    exists_other_border_cell_of_mem_tilde π hΘ hc₀ hc₀_Θ hne_n'₂ htc₀
  have hv_bp_n' : π.nodeVertex n' ∈ π.borderPlus n' := Or.inr ⟨hdom ▸ hn'_N, rfl⟩
  have hv_bp_n : π.nodeVertex n' ∈ π.borderPlus n := Or.inl hvn
  have hcell_contra : ∀ (d : Set π.S) (u : π.S),
      d ∈ π.Γ.C → (d ∩ Θ).Nonempty → n' ≠ u → tilde d = {n', u} →
      π.nodeVertex n' ∈ π.borderPlus u → False := by
    intro d u hd hd_Θ hne_u htd hv_u
    have hu_Θ : u ∈ π.Γ.N ∩ Θ :=
      (π.Γ.border_cell_subset_cuff hd hΘ hd_Θ).2.2.2.1 (htd ▸ Or.inr rfl)
    have hbd_d : (d ∩ bd π.S).Nonempty := hd_Θ.mono (inter_subset_inter_right _ hΘ_bd)
    have hv_bs_u : π.nodeVertex n' ∈ π.borderSet u := by
      rcases hv_u with hbs | ⟨_, hEq⟩
      · exact hbs
      · exfalso
        exact hne_u (π.nodeVertex_injOn (hdom ▸ hn'_N) (hdom ▸ hu_Θ.1) hEq)
    have hbs_u_eq : (π.borderSet u).ncard = π.warpAt Θ :=
      theorem_9_4_proof h𝒯 π htrue hred hwarp hθ hΘ hu_Θ
    have hbs_u_fin : (π.borderSet u).Finite :=
      (π.cellGraph d).vertexSet_finite.subset (π.p3_subset d hd hbd_d u (htd ▸ Or.inr rfl))
    obtain ⟨L, hL_disj, hL_avoid⟩ :=
      theorem_9_6_proof h𝒯 π htrue hred hwarp hθ hΘ hd hd_Θ
        (htd ▸ Or.inl rfl) (htd ▸ Or.inr rfl) hne_u
    obtain ⟨j, hj_last⟩ := exists_last_eq_of_ncard_le hbs_u_fin hbs_u_eq.le L hL_disj hv_bs_u
    have hv_sup : π.nodeVertex n' ∈ (L j).walk.support := by
      rw [← hj_last]
      exact (L j).walk.end_mem_support
    exact (hL_avoid j).1 hv_sup
  rcases hneighbors n hn_Θ hn_ne_n' (π.nodeVertex n') hv_bp_n' hv_bp_n with hv₂ | hv₃
  · exact hcell_contra c₀ n₂ hc₀ hc₀_Θ hne_n'₂ htc₀ hv₂
  · exact hcell_contra c₁ n₃ hc₁ hc₁_Θ hne_n'₃ htc₁ hv₃

/-- **Graph Minors XVII, (9.8)** (pages 187–188):
"Let $c_0$ be a border cell with $c_0 = \{n_1, n_2\}$. Then
(i) $|\beta(n_1)| = |\beta(n_2)| = q$ and
$\beta(n_1) \cap \gamma(N(\Gamma)), \beta(n_2) \cap \gamma(N(\Gamma)) = \emptyset$; ...
(ii) there is a linkage $\{P_1, \dots, P_q\}$ in $\alpha(c_0) \setminus \{\gamma(n_1),
\gamma(n_2)\}$
from $\beta(n_1)$ to $\beta(n_2)$ such that either there is a path $P_0$ such that
$\{P_0, P_1, \dots, P_q\}$ is a linkage in $\alpha(c_0)$ from $\beta(n_1 +)$ to $\beta(n_2 +)$,
or there is an internal cell $c$ with $|\tilde{c}| = 3$ and $\tilde{c}_0 \subseteq \tilde{c}$."
(The paper writes $c_0 = \{n_1, n_2\}$ for $\tilde{c}_0 = \{n_1, n_2\}$.) -/
theorem theorem_9_8_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hn₁_tc : n₁ ∈ tilde c₀) (hn₂_tc : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂) :
    (π.borderSet n₁).ncard = π.warpAt Θ ∧
    (π.borderSet n₂).ncard = π.warpAt Θ ∧
    Disjoint (π.borderSet n₁) (π.nodeVertex '' π.Γ.N) ∧
    Disjoint (π.borderSet n₂) (π.nodeVertex '' π.Γ.N) ∧
    ∃ L : Fin (π.warpAt Θ) →
        PathFromTo (π.cellGraph c₀).skeleton (π.borderSet n₁) (π.borderSet n₂),
      (Pairwise fun i j ↦ Disjoint {z | z ∈ (L i).walk.support} {z | z ∈ (L j).walk.support}) ∧
      (∀ i, π.nodeVertex n₁ ∉ (L i).walk.support ∧ π.nodeVertex n₂ ∉ (L i).walk.support) ∧
      ((∃ L₀ : PathFromTo (π.cellGraph c₀).skeleton {π.nodeVertex n₁} {π.nodeVertex n₂},
          ∀ i, Disjoint {z | z ∈ L₀.walk.support} {z | z ∈ (L i).walk.support}) ∨
        ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 ∧ tilde c₀ ⊆ tilde c) := by
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  have hsub_cuff₀ := π.Γ.border_cell_subset_cuff hc₀ hΘ hc₀_Θ
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hsub_cuff₀.2.1 ▸ hc₀_Θ
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hn₁_Θ : n₁ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₁_tc
  have hn₂_Θ : n₂ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₂_tc
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁_Θ.1, hΘ_bd hn₁_Θ.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
  have hbs₁_eq : (π.borderSet n₁).ncard = π.warpAt Θ :=
    theorem_9_4_proof h𝒯 π htrue hred hwarp hθ hΘ hn₁_Θ
  have hbs₂_eq : (π.borderSet n₂).ncard = π.warpAt Θ :=
    theorem_9_4_proof h𝒯 π htrue hred hwarp hθ hΘ hn₂_Θ
  have hdisj₁ : Disjoint (π.borderSet n₁) (π.nodeVertex '' π.Γ.N) :=
    theorem_9_7_proof h𝒯 π htrue hred hwarp hθ hn₁_bd
  have hdisj₂ : Disjoint (π.borderSet n₂) (π.nodeVertex '' π.Γ.N) :=
    theorem_9_7_proof h𝒯 π htrue hred hwarp hθ hn₂_bd
  refine ⟨hbs₁_eq, hbs₂_eq, hdisj₁, hdisj₂, ?_⟩
  by_cases hex : ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ tilde c₀ ⊆ tilde c
  · rcases hex with ⟨c, hc, hint_c, hsub⟩
    have hc₀_ne_c : c₀ ≠ c := fun h => hint_c (h ▸ hbd₀)
    have hcard3 : (tilde c).ncard = 3 :=
      (theorem_8_8_proof
        h𝒯 π htrue hred hwarp hθ hc₀ hc hc₀_ne_c hsub).2
    obtain ⟨L, hL_disj, hL_avoid⟩ :=
      theorem_9_6_proof h𝒯 π htrue hred hwarp hθ hΘ hc₀ hc₀_Θ hn₁_tc hn₂_tc hne
    exact ⟨L, hL_disj, hL_avoid, Or.inr ⟨c, hc, hint_c, hcard3, hsub⟩⟩
  · obtain ⟨hpaths, _, _⟩ :=
      theorem_9_3_proof h𝒯 π htrue hred hwarp hθ hΘ hc₀ hc₀_Θ hn₁_tc hn₂_tc hne hex
    obtain ⟨L, hL_disj, hL_avoid, L₀, hL₀_disj⟩ :=
      extract_linkage_from_plus_linkage π hdom hΘ hc₀ hc₀_Θ hn₁_tc hn₂_tc hne
        hbs₁_eq hbs₂_eq hpaths
    exact ⟨L, hL_disj, hL_avoid, Or.inl ⟨L₀, hL₀_disj⟩⟩

end PaperLib.GraphMinor.GM17
