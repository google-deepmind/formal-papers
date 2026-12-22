/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11ProvedPart2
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
Part 3 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11Proved`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11ProvedPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph
universe u v

/-- **Graph Minors XVII, (11.3)** (pages 192–193):
"Let $F \subseteq \Sigma$ be a $\Gamma$-normal $I$-arc with $F \cap N(\Gamma) = \{n_1, n_2, n_3\}$,
where $F$ has ends $n_1, n_2$, and let $\Delta \subseteq \Sigma$ be the disc with $\alpha(\Delta)$
small and $F \subseteq \operatorname{bd}(\Delta) \subseteq F \cup \operatorname{bd}(\Sigma)$.
Suppose that there is a cell $c_0 \subseteq \Delta$ with $|\tilde{c}_0| = 3$. Then either
(i) $\tilde{c}_0 = \Delta \cap N(\Gamma)$ or
(ii) there is no separation $(A_1, A_2)$ of $\alpha(\Delta)$ with
$V(A_1 \cap A_2) = \{\gamma(n_1), \gamma(n_2)\}$, $\gamma(n_3) \in V(A_1)$, and
$\beta(n_1) \cup \beta(n_2) \subseteq V(A_2)$." -/
theorem theorem_11_3_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 4))
    (hwarp : π.warp ≤ p)
    (hθ : 6 * p + 8 < θ)
    {F Δ c₀ : Set π.S} {n₁ n₂ n₃ : π.S}
    (hnorm : π.Γ.IsNormal F) (hF : IsLineWithEnds F n₁ n₂)
    (hFbd : F ∩ bd π.S = {n₁, n₂})
    (hFN : F ∩ π.Γ.N = {n₁, n₂, n₃}) (hFN_card : (F ∩ π.Γ.N).ncard = 3)
    (hΔ : IsClosedDisc Δ) (hsmall : IsSmallWrt 𝒯 (π.areaGraph Δ))
    (hF_bd : F ⊆ discBd Δ) (hbd_sub : discBd Δ ⊆ F ∪ bd π.S)
    (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Δ : c₀ ⊆ Δ) (hc₀_card : (tilde c₀).ncard = 3) :
    tilde c₀ = Δ ∩ π.Γ.N ∨
    ¬ ∃ A₁ A₂ : Hypergraph α β,
        (π.areaGraph Δ).IsSeparation A₁ A₂ ∧
        (A₁ ∩ A₂).vertexSet = {π.nodeVertex n₁, π.nodeVertex n₂} ∧
        π.nodeVertex n₃ ∈ A₁.vertexSet ∧
        π.borderSet n₁ ∪ π.borderSet n₂ ⊆ A₂.vertexSet := by
  classical
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  by_cases hex_sep : ∃ A₁ A₂ : Hypergraph α β,
      (π.areaGraph Δ).IsSeparation A₁ A₂ ∧
      (A₁ ∩ A₂).vertexSet = {π.nodeVertex n₁, π.nodeVertex n₂} ∧
      π.nodeVertex n₃ ∈ A₁.vertexSet ∧
      π.borderSet n₁ ∪ π.borderSet n₂ ⊆ A₂.vertexSet
  · left
    rcases hex_sep with ⟨A₁, A₂, hsep, hinter_V, hn₃_A₁, hbs_A₂⟩
    have hred3 : π.IsRedundant 𝒯 θ (2 * p + 3) := hred.mono (by omega)
    have hθ3 : 4 * p + 5 < θ := by omega
    have hdom : π.domγ = π.Γ.N :=
      theorem_8_4_proof
        h𝒯 π htrue hred3 hwarp hθ3
    obtain ⟨Γ', Θ, c₁, c₂,
        hN'_eq, hN'_sub, hΘ, hn₁_Θ, hn₂_Θ, hbd_Θ, hdich, htilde_I₂,
        hc₁_mem, hc₁_int, htilde_c₁,
        hc₂_mem, hc₂_Θ, htilde_c₂,
        hc₁_ne_c₂, hc₁_not_I₂, hc₂_not_I₂, hC'⟩ :=
      PaperLib.GraphMinor.GM17.threeNodeIArcReplaceDisc π.S π.isSurface π.Γ n₁ n₂ n₃ F Δ hnorm hF
          hFbd hFN hFN_card hΔ hF_bd hbd_sub
    let I₁ : Set (Set π.S) := {c ∈ π.Γ.C | c ⊆ Δ}
    let I₂ : Set (Set π.S) := {c ∈ π.Γ.C | c ⊆ Δᶜ}
    have hΘ_bd : Θ ⊆ bd π.S := by
      rcases hΘ with ⟨x₀, _, rfl⟩
      exact connectedComponentIn_subset (bd π.S) x₀
    have hc₂_bd : (c₂ ∩ bd π.S).Nonempty := hc₂_Θ.mono (inter_subset_inter_right _ hΘ_bd)
    have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁_Θ.1, hΘ_bd hn₁_Θ.2⟩
    have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
    have hn₃_FN : n₃ ∈ F ∩ π.Γ.N := hFN ▸ Or.inr (Or.inr rfl)
    have hn₁_dom : n₁ ∈ π.domγ := hdom ▸ hn₁_Θ.1
    have hn₂_dom : n₂ ∈ π.domγ := hdom ▸ hn₂_Θ.1
    have hn₃_dom : n₃ ∈ π.domγ := hdom ▸ hn₃_FN.2
    have hne₁₂ : n₁ ≠ n₂ := ne_of_isLineWithEnds hF
    have hne₃₁ : n₃ ≠ n₁ := by
      rintro rfl
      have hsub : F ∩ π.Γ.N ⊆ {n₃, n₂} := by
        rw [hFN]
        rintro x (rfl | rfl | rfl) <;> simp
      have hle : (F ∩ π.Γ.N).ncard ≤ 2 :=
        (ncard_le_ncard hsub ((finite_singleton n₂).insert n₃)).trans (ncard_pair hne₁₂).le
      omega
    have hne₃₂ : n₃ ≠ n₂ := by
      rintro rfl
      have hsub : F ∩ π.Γ.N ⊆ {n₁, n₃} := by
        rw [hFN]
        rintro x (rfl | rfl | rfl) <;> simp
      have hle : (F ∩ π.Γ.N).ncard ≤ 2 :=
        (ncard_le_ncard hsub ((finite_singleton n₃).insert n₁)).trans (ncard_pair hne₁₂).le
      omega
    have hn₁_A₁A₂ : π.nodeVertex n₁ ∈ (A₁ ∩ A₂).vertexSet :=
      hinter_V ▸ mem_insert _ _
    have hn₂_A₁A₂ : π.nodeVertex n₂ ∈ (A₁ ∩ A₂).vertexSet :=
      hinter_V ▸ mem_insert_of_mem _ rfl
    have hn₃_not_A₂ : π.nodeVertex n₃ ∉ A₂.vertexSet := by
      intro hn₃_A₂
      have hmem : π.nodeVertex n₃ ∈ ({π.nodeVertex n₁, π.nodeVertex n₂} : Set α) :=
        hinter_V ▸ ⟨hn₃_A₁, hn₃_A₂⟩
      rcases hmem with hEq | hEq
      · exact hne₃₁ (π.nodeVertex_injOn hn₃_dom hn₁_dom hEq)
      · exact hne₃₂ (π.nodeVertex_injOn hn₃_dom hn₂_dom hEq)
    have hbp_c₂_sub_A₂ : ∀ {n : π.S}, n ∈ tilde c₂ → π.borderPlus n ⊆ A₂.vertexSet := by
      intro n hn
      rw [htilde_c₂] at hn
      rcases hn with rfl | rfl
      · rintro v (hv | ⟨_, rfl⟩)
        · exact hbs_A₂ (Or.inl hv)
        · exact hn₁_A₁A₂.2
      · rintro v (hv | ⟨_, rfl⟩)
        · exact hbs_A₂ (Or.inr hv)
        · exact hn₂_A₁A₂.2
    have htilde_c₂_N' : tilde c₂ ⊆ Γ'.N ∩ bd π.S := by
      intro x hx
      rw [htilde_c₂] at hx
      rcases hx with rfl | rfl
      · exact ⟨hN'_eq ▸ Or.inr (Or.inl rfl), hn₁_bd.2⟩
      · exact ⟨hN'_eq ▸ Or.inr (Or.inr (Or.inl rfl)), hn₂_bd.2⟩
    have htilde_c₁_N' : tilde c₁ ⊆ Γ'.N := by
      intro x hx
      rw [htilde_c₁] at hx
      exact hN'_eq ▸ Or.inr hx
    have hpart : I₁ ∪ I₂ = π.Γ.C := by
      refine Subset.antisymm (union_subset (fun _ h => h.1) (fun _ h => h.1)) fun c hc => ?_
      rcases hdich c hc with hc_in | hc_out
      · exact Or.inl ⟨hc, hc_in⟩
      · exact Or.inr ⟨hc, hc_out⟩
    have hdisj_I : Disjoint I₁ I₂ := by
      rw [Set.disjoint_left]
      intro c hc₁ hc₂
      obtain ⟨x, hx⟩ := π.Γ.cell_nonempty hc₁.1
      exact hc₂.2 hx (hc₁.2 hx)
    have hinter_I₁_I₂ : (π.areaGraph Δ).vertexSet ∩ (π.cellsUnion I₂).vertexSet ⊆
        π.borderSet n₁ ∪ π.borderSet n₂ ∪
          {π.nodeVertex n₁, π.nodeVertex n₂, π.nodeVertex n₃} := by
      have hv_inter := theorem_2_1_claim_3 π hpart hdisj_I
      have hX_inter : (⋃ c ∈ I₁, tilde c) ∩ (⋃ c ∈ I₂, tilde c) ⊆ {n₁, n₂, n₃} := by
        rintro n ⟨hX₁, hX₂⟩
        rw [mem_iUnion₂] at hX₁ hX₂
        rcases hX₁ with ⟨d₁, hd₁, hnd₁⟩
        rcases hX₂ with ⟨d₂, hd₂, hnd₂⟩
        have hnΔ : n ∈ Δ := closure_minimal hd₁.2 hΔ.isClosed hnd₁.1
        have hnN' : n ∈ Γ'.N := htilde_I₂ d₂ hd₂.1 hd₂.2 hnd₂
        rw [hN'_eq] at hnN'
        rcases hnN' with ⟨_, hn_notΔ⟩ | hn_triple
        · exact False.elim (hn_notΔ hnΔ)
        · exact hn_triple
      intro v hv
      rcases hv_inter hv with ⟨n, ⟨hX, _⟩, rfl⟩ | hY
      · right
        rcases hX_inter hX with rfl | rfl | rfl <;> simp
      · rw [mem_iUnion₂] at hY
        rcases hY with ⟨n, ⟨hY₁, hY₂⟩, hvn⟩
        rw [mem_iUnion₂] at hY₁ hY₂
        rcases hY₁ with ⟨d₁, ⟨hd₁, hbd₁⟩, hnd₁⟩
        rcases hY₂ with ⟨d₂, ⟨hd₂, _⟩, hnd₂⟩
        have hn_triple : n ∈ ({n₁, n₂, n₃} : Set π.S) :=
          hX_inter ⟨mem_biUnion hd₁ hnd₁, mem_biUnion hd₂ hnd₂⟩
        obtain ⟨u₁, v₁, _, htilde₁, _, _, hu₁, hv₁⟩ := π.Γ.border_cell_exists_ends hd₁.1 hbd₁
        have hnbd : n ∈ bd π.S := by
          rcases (htilde₁ ▸ hnd₁ : n ∈ ({u₁, v₁} : Set π.S)) with rfl | rfl <;>
            [exact hu₁.2; exact hv₁.2]
        have hn_pair : n ∈ ({n₁, n₂} : Set π.S) := by
          rcases hn_triple with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact hFbd ▸ ⟨hn₃_FN.1, hnbd⟩
        rcases hn_pair with rfl | rfl
        · exact Or.inl (Or.inl hvn)
        · exact Or.inl (Or.inr hvn)
    let cellG : Set π.S → Hypergraph α β := fun c =>
      if c = c₁ then A₁ else if c = c₂ then A₂ else π.cellGraph c
    have hcellG_c₁ : cellG c₁ = A₁ := by dsimp [cellG]; rw [ite_eq_left rfl]
    have hcellG_c₂ : cellG c₂ = A₂ := by
      dsimp [cellG]; rw [ite_eq_right hc₁_ne_c₂.symm, ite_eq_left rfl]
    have hcellG_I₂ : ∀ {c : Set π.S}, c ∈ I₂ → cellG c = π.cellGraph c := by
      intro c hc
      have h1 : c ≠ c₁ := by rintro rfl; exact hc₁_not_I₂ hc
      have h2 : c ≠ c₂ := by rintro rfl; exact hc₂_not_I₂ hc
      dsimp [cellG]; rw [ite_eq_right h1, ite_eq_right h2]
    have hA₁_le_G : A₁ ≤ G := hsep.left_le.trans (π.cellsUnion_le I₁)
    have hA₂_le_G : A₂ ≤ G := hsep.right_le.trans (π.cellsUnion_le I₁)
    let π' : Portrayal G :=
      { S := π.S
        top := π.top
        isSurface := π.isSurface
        connected := π.connected
        Γ := Γ'
        cellGraph := cellG
        borderSet := π.borderSet
        domγ := π.domγ ∩ Γ'.N
        nodeVertex := π.nodeVertex
        cellGraph_le := fun c hc => by
          rcases hC' ▸ hc with rfl | rfl | hc_I₂
          · rw [hcellG_c₁]; exact hA₁_le_G
          · rw [hcellG_c₂]; exact hA₂_le_G
          · rw [hcellG_I₂ hc_I₂]; exact π.cellGraph_le c hc_I₂.1
        borderSet_subset := fun n hn => π.borderSet_subset n ⟨hN'_sub hn.1, hn.2⟩
        domγ_subset := inter_subset_right
        nodeVertex_mem := fun n hn => π.nodeVertex_mem n hn.1
        nodeVertex_injOn := π.nodeVertex_injOn.mono inter_subset_left
        p1_vertex := fun v hv => by
          rcases π.p1_vertex v hv with ⟨c, hc, hvc⟩
          rcases hdich c hc with hc_in | hc_out
          · have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet :=
              mem_biUnion ⟨⟨hc, hc_in⟩, hc⟩ hvc
            rw [← hsep.vertexSet_union] at hv_Δ
            rcases hv_Δ with hv₁ | hv₂
            · exact ⟨c₁, hc₁_mem, hcellG_c₁ ▸ hv₁⟩
            · exact ⟨c₂, hc₂_mem, hcellG_c₂ ▸ hv₂⟩
          · refine ⟨c, hC'.symm ▸ Or.inr (Or.inr ⟨hc, hc_out⟩), ?_⟩
            rw [hcellG_I₂ ⟨hc, hc_out⟩]; exact hvc
        p1_edge := fun e he => by
          rcases π.p1_edge e he with ⟨c, hc, hec⟩
          rcases hdich c hc with hc_in | hc_out
          · have he_Δ : e ∈ (π.areaGraph Δ).edgeSet :=
              mem_biUnion ⟨⟨hc, hc_in⟩, hc⟩ hec
            rw [← hsep.edgeSet_union] at he_Δ
            rcases he_Δ with he₁ | he₂
            · exact ⟨c₁, hc₁_mem, hcellG_c₁ ▸ he₁⟩
            · exact ⟨c₂, hc₂_mem, hcellG_c₂ ▸ he₂⟩
          · refine ⟨c, hC'.symm ▸ Or.inr (Or.inr ⟨hc, hc_out⟩), ?_⟩
            rw [hcellG_I₂ ⟨hc, hc_out⟩]; exact hec
        p1_disjoint := fun d₁ hd₁ d₂ hd₂ hne_d => by
          have hdisj_Δ_I₂ : ∀ {d : Set π.S}, d ∈ I₂ →
              Disjoint (π.areaGraph Δ).edgeSet (π.cellGraph d).edgeSet := by
            intro d hd
            rw [Set.disjoint_left]
            intro e heΔ hed
            change e ∈ ⋃ c₀ ∈ _, _ at heΔ
            rw [mem_iUnion₂] at heΔ
            rcases heΔ with ⟨c₀, hc₀, hec₀⟩
            have hc₀_ne : c₀ ≠ d := fun h => Set.disjoint_left.mp hdisj_I hc₀.1 (h ▸ hd)
            exact Set.disjoint_left.mp (π.p1_disjoint c₀ hc₀.2 d hd.1 hc₀_ne) hec₀ hed
          rcases hC' ▸ hd₁ with rfl | rfl | hd₁_I₂ <;>
            rcases hC' ▸ hd₂ with rfl | rfl | hd₂_I₂
          · exact False.elim (hne_d rfl)
          · rw [hcellG_c₁, hcellG_c₂]; exact hsep.disjoint_edgeSet
          · rw [hcellG_c₁, hcellG_I₂ hd₂_I₂]
            exact (hdisj_Δ_I₂ hd₂_I₂).mono_left hsep.left_le.edgeSet_subset
          · rw [hcellG_c₂, hcellG_c₁]; exact hsep.disjoint_edgeSet.symm
          · exact False.elim (hne_d rfl)
          · rw [hcellG_c₂, hcellG_I₂ hd₂_I₂]
            exact (hdisj_Δ_I₂ hd₂_I₂).mono_left hsep.right_le.edgeSet_subset
          · rw [hcellG_I₂ hd₁_I₂, hcellG_c₁]
            exact ((hdisj_Δ_I₂ hd₁_I₂).mono_left hsep.left_le.edgeSet_subset).symm
          · rw [hcellG_I₂ hd₁_I₂, hcellG_c₂]
            exact ((hdisj_Δ_I₂ hd₁_I₂).mono_left hsep.right_le.edgeSet_subset).symm
          · rw [hcellG_I₂ hd₁_I₂, hcellG_I₂ hd₂_I₂]
            exact π.p1_disjoint d₁ hd₁_I₂.1 d₂ hd₂_I₂.1 hne_d
        p2 := fun c hc n hn => by
          rcases hC' ▸ hc with rfl | rfl | hc_I₂
          · rw [hcellG_c₁]
            rcases (htilde_c₁ ▸ hn.1 : n ∈ ({n₁, n₂, n₃} : Set π.S)) with rfl | rfl | rfl
            · exact hn₁_A₁A₂.1
            · exact hn₂_A₁A₂.1
            · exact hn₃_A₁
          · rw [hcellG_c₂]
            exact hbp_c₂_sub_A₂ hn.1 (Or.inr ⟨hn.2.1, rfl⟩)
          · rw [hcellG_I₂ hc_I₂]
            exact π.p2 c hc_I₂.1 n ⟨hn.1, hn.2.1⟩
        p3_notMem := fun n hn => π.p3_notMem n ⟨hn.1.1, hn.2⟩
        p3_subset := fun c hc hbd n hnt v hv => by
          rcases hC' ▸ hc with rfl | rfl | hc_I₂
          · exact False.elim (hc₁_int hbd)
          · rw [hcellG_c₂]
            exact hbp_c₂_sub_A₂ hnt (Or.inl hv)
          · rw [hcellG_I₂ hc_I₂]
            exact π.p3_subset c hc_I₂.1 hbd n hnt hv
        p4_disjoint := fun Θ₁ hΘ₁ Θ₂ hΘ₂ hne_Θ u₁ hu₁ u₂ hu₂ =>
          π.p4_disjoint Θ₁ hΘ₁ Θ₂ hΘ₂ hne_Θ u₁ ⟨hN'_sub hu₁.1, hu₁.2⟩ u₂ ⟨hN'_sub hu₂.1, hu₂.2⟩
        p4_notMem := fun Θ' hΘ' u₁ hu₁ u₂ hu₂ hnot =>
          π.p4_notMem Θ' hΘ' u₁ ⟨hN'_sub hu₁.1, hu₁.2⟩ u₂ hu₂.1 hnot
        p5 := fun c hc hint v hvc hex => by
          rcases hex with ⟨d', hd', hd'_ne, hvd'⟩
          rcases hC' ▸ hc with h1 | h2 | hc_I₂
          · rw [h1, hcellG_c₁] at hvc
            have hv_triple : v ∈ ({π.nodeVertex n₁, π.nodeVertex n₂, π.nodeVertex n₃} : Set α) := by
              rcases hC' ▸ hd' with hd'₁ | hd'₂ | hd'_I₂
              · exact False.elim (hd'_ne (hd'₁.trans h1.symm))
              · rw [hd'₂, hcellG_c₂] at hvd'
                have hv_inter : v ∈ (A₁ ∩ A₂).vertexSet := ⟨hvc, hvd'⟩
                rw [hinter_V] at hv_inter
                rcases hv_inter with rfl | rfl <;> simp
              · rw [hcellG_I₂ hd'_I₂] at hvd'
                have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet := hsep.left_le.vertexSet_subset hvc
                have hv_I₂ : v ∈ (π.cellsUnion I₂).vertexSet :=
                  mem_biUnion ⟨hd'_I₂, hd'_I₂.1⟩ hvd'
                rcases hinter_I₁_I₂ ⟨hv_Δ, hv_I₂⟩ with hv_bs | hv_tr
                · have hv_A₂ : v ∈ A₂.vertexSet := hbs_A₂ hv_bs
                  have hv_inter : v ∈ (A₁ ∩ A₂).vertexSet := ⟨hvc, hv_A₂⟩
                  rw [hinter_V] at hv_inter
                  rcases hv_inter with rfl | rfl <;> simp
                · exact hv_tr
            rw [h1]
            rcases hv_triple with rfl | rfl | rfl
            · have hn₁_t : n₁ ∈ tilde c₁ := htilde_c₁ ▸ Or.inl rfl
              exact ⟨n₁, ⟨hn₁_t, hn₁_dom, htilde_c₁_N' hn₁_t⟩, rfl⟩
            · have hn₂_t : n₂ ∈ tilde c₁ := htilde_c₁ ▸ Or.inr (Or.inl rfl)
              exact ⟨n₂, ⟨hn₂_t, hn₂_dom, htilde_c₁_N' hn₂_t⟩, rfl⟩
            · have hn₃_t : n₃ ∈ tilde c₁ := htilde_c₁ ▸ Or.inr (Or.inr rfl)
              exact ⟨n₃, ⟨hn₃_t, hn₃_dom, htilde_c₁_N' hn₃_t⟩, rfl⟩
          · exact False.elim (hint (h2 ▸ hc₂_bd))
          · rw [hcellG_I₂ hc_I₂] at hvc
            have hex_π : ∃ d₀ ∈ π.Γ.C, d₀ ≠ c ∧ v ∈ (π.cellGraph d₀).vertexSet := by
              rcases hC' ▸ hd' with hd'₁ | hd'₂ | hd'_I₂
              · rw [hd'₁, hcellG_c₁] at hvd'
                have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet := hsep.left_le.vertexSet_subset hvd'
                change v ∈ ⋃ d₀ ∈ _, _ at hv_Δ
                rw [mem_iUnion₂] at hv_Δ
                rcases hv_Δ with ⟨d₀, hd₀, hvd₀⟩
                exact ⟨d₀, hd₀.2, fun h => Set.disjoint_left.mp hdisj_I hd₀.1 (h ▸ hc_I₂), hvd₀⟩
              · rw [hd'₂, hcellG_c₂] at hvd'
                have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet := hsep.right_le.vertexSet_subset hvd'
                change v ∈ ⋃ d₀ ∈ _, _ at hv_Δ
                rw [mem_iUnion₂] at hv_Δ
                rcases hv_Δ with ⟨d₀, hd₀, hvd₀⟩
                exact ⟨d₀, hd₀.2, fun h => Set.disjoint_left.mp hdisj_I hd₀.1 (h ▸ hc_I₂), hvd₀⟩
              · rw [hcellG_I₂ hd'_I₂] at hvd'
                exact ⟨d', hd'_I₂.1, hd'_ne, hvd'⟩
            obtain ⟨n, ⟨hnt, hndom⟩, hnv⟩ := π.p5 c hc_I₂.1 hint v hvc hex_π
            exact ⟨n, ⟨hnt, hndom, htilde_I₂ c hc_I₂.1 hc_I₂.2 hnt⟩, hnv⟩
        p6 := fun c hc hbd v hvc hex => by
          rcases hex with ⟨d', hd', hd'_ne, hvd'⟩
          rcases hC' ▸ hc with h1 | h2 | hc_I₂
          · exact False.elim (hc₁_int (h1 ▸ hbd))
          · rw [h2, hcellG_c₂] at hvc
            have hv_bp : v ∈ π.borderSet n₁ ∪ π.borderSet n₂ ∪
                {π.nodeVertex n₁, π.nodeVertex n₂} := by
              rcases hC' ▸ hd' with hd'₁ | hd'₂ | hd'_I₂
              · rw [hd'₁, hcellG_c₁] at hvd'
                have hv_inter : v ∈ (A₁ ∩ A₂).vertexSet := ⟨hvd', hvc⟩
                rw [hinter_V] at hv_inter
                exact Or.inr hv_inter
              · exact False.elim (hd'_ne (hd'₂.trans h2.symm))
              · rw [hcellG_I₂ hd'_I₂] at hvd'
                have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet := hsep.right_le.vertexSet_subset hvc
                have hv_I₂ : v ∈ (π.cellsUnion I₂).vertexSet :=
                  mem_biUnion ⟨hd'_I₂, hd'_I₂.1⟩ hvd'
                rcases hinter_I₁_I₂ ⟨hv_Δ, hv_I₂⟩ with hv_bs | (rfl | rfl | rfl)
                · exact Or.inl hv_bs
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact False.elim (hn₃_not_A₂ hvc)
            rw [h2]
            have hn₁_t : n₁ ∈ tilde c₂ := htilde_c₂ ▸ Or.inl rfl
            have hn₂_t : n₂ ∈ tilde c₂ := htilde_c₂ ▸ Or.inr rfl
            rcases hv_bp with (hv_bs₁ | hv_bs₂) | (rfl | rfl)
            · exact ⟨n₁, hn₁_t, Or.inl hv_bs₁⟩
            · exact ⟨n₂, hn₂_t, Or.inl hv_bs₂⟩
            · exact ⟨n₁, hn₁_t, Or.inr ⟨⟨hn₁_dom, (htilde_c₂_N' hn₁_t).1⟩, rfl⟩⟩
            · exact ⟨n₂, hn₂_t, Or.inr ⟨⟨hn₂_dom, (htilde_c₂_N' hn₂_t).1⟩, rfl⟩⟩
          · rw [hcellG_I₂ hc_I₂] at hvc
            have hex_π : ∃ d₀ ∈ π.Γ.C, d₀ ≠ c ∧ v ∈ (π.cellGraph d₀).vertexSet := by
              rcases hC' ▸ hd' with hd'₁ | hd'₂ | hd'_I₂
              · rw [hd'₁, hcellG_c₁] at hvd'
                have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet := hsep.left_le.vertexSet_subset hvd'
                change v ∈ ⋃ d₀ ∈ _, _ at hv_Δ
                rw [mem_iUnion₂] at hv_Δ
                rcases hv_Δ with ⟨d₀, hd₀, hvd₀⟩
                exact ⟨d₀, hd₀.2, fun h => Set.disjoint_left.mp hdisj_I hd₀.1 (h ▸ hc_I₂), hvd₀⟩
              · rw [hd'₂, hcellG_c₂] at hvd'
                have hv_Δ : v ∈ (π.areaGraph Δ).vertexSet := hsep.right_le.vertexSet_subset hvd'
                change v ∈ ⋃ d₀ ∈ _, _ at hv_Δ
                rw [mem_iUnion₂] at hv_Δ
                rcases hv_Δ with ⟨d₀, hd₀, hvd₀⟩
                exact ⟨d₀, hd₀.2, fun h => Set.disjoint_left.mp hdisj_I hd₀.1 (h ▸ hc_I₂), hvd₀⟩
              · rw [hcellG_I₂ hd'_I₂] at hvd'
                exact ⟨d', hd'_I₂.1, hd'_ne, hvd'⟩
            obtain ⟨n, hnt, hvn⟩ := π.p6 c hc_I₂.1 hbd v hvc hex_π
            have hn_N' : n ∈ Γ'.N := htilde_I₂ c hc_I₂.1 hc_I₂.2 hnt
            refine ⟨n, hnt, ?_⟩
            rcases hvn with hv_bs | ⟨hn_dom, hnv⟩
            · exact Or.inl hv_bs
            · exact Or.inr ⟨⟨hn_dom, hn_N'⟩, hnv⟩
        p7 := fun Θ' hΘ' u₁ hu₁ u₂ hu₂ u₃ hu₃ u₄ hu₄ hord v hv₁ hv₃ => by
          have hv₁' : v ∈ π.borderPlus u₁ := hv₁.imp id (fun ⟨h, hv⟩ => ⟨h.1, hv⟩)
          have hv₃' : v ∈ π.borderPlus u₃ := hv₃.imp id (fun ⟨h, hv⟩ => ⟨h.1, hv⟩)
          rcases π.p7 Θ' hΘ' u₁ ⟨hN'_sub hu₁.1, hu₁.2⟩ u₂ ⟨hN'_sub hu₂.1, hu₂.2⟩
            u₃ ⟨hN'_sub hu₃.1, hu₃.2⟩ u₄ ⟨hN'_sub hu₄.1, hu₄.2⟩ hord v hv₁' hv₃' with h₂ | h₄
          · exact Or.inl (h₂.imp id (fun ⟨h, hv⟩ => ⟨⟨h, hu₂.1⟩, hv⟩))
          · exact Or.inr (h₄.imp id (fun ⟨h, hv⟩ => ⟨⟨h, hu₄.1⟩, hv⟩)) }
    have hbp'_eq : ∀ {n : π.S}, n ∈ Γ'.N → π'.borderPlus n = π.borderPlus n := by
      intro n hn
      ext v
      simp only [Portrayal.borderPlus, mem_ofPred_eq]
      exact or_congr_right ⟨fun ⟨h, hv⟩ => ⟨h.1, hv⟩, fun ⟨h, hv⟩ => ⟨⟨h, hn⟩, hv⟩⟩
    have hcw_I₂ : ∀ {c : Set π.S}, c ∈ I₂ → (c ∩ bd π.S).Nonempty →
        π'.cellWarp c = π.cellWarp c := by
      intro c hc_I₂ _
      have hcg : π'.cellGraph c = π.cellGraph c := hcellG_I₂ hc_I₂
      have hnt_N' : ∀ {n : π.S}, n ∈ tilde c → n ∈ Γ'.N :=
        fun hn => htilde_I₂ c hc_I₂.1 hc_I₂.2 hn
      have hiff : ∀ q : ℕ, π'.CellWarpLE c q ↔ π.CellWarpLE c q := by
        intro q
        simp only [Portrayal.CellWarpLE, hcg]
        refine forall₂_congr fun u₁ hu₁ => forall₂_congr fun u₂ hu₂ =>
          forall_congr' fun _ => ?_
        rw [hbp'_eq (hnt_N' hu₁), hbp'_eq (hnt_N' hu₂)]
      change sInf {p | π'.CellWarpLE c p} = sInf {p | π.CellWarpLE c p}
      congr 1; ext p; exact hiff p
    let q := π.warpAt Θ
    have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
    have hbs_le_q : ∀ {n : π.S}, n ∈ π.Γ.N ∩ Θ → (π.borderSet n).ncard ≤ q := by
      intro n hn_Θ
      obtain ⟨E⟩ := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
      have hn_range : n ∈ Set.range E.node := by rw [E.range_node]; exact hn_Θ
      rcases hn_range with ⟨i, rfl⟩
      have hc_range : E.cell i ∈ {d ∈ π.Γ.C | (d ∩ Θ).Nonempty} := by
        rw [← E.range_cell]; exact mem_range_self i
      have hbd_c : (E.cell i ∩ bd π.S).Nonempty :=
        hc_range.2.mono (inter_subset_inter_right _ hΘ_bd)
      have hn_t : E.node i ∈ tilde (E.cell i) := by
        rw [E.cell_tilde i]; exact mem_insert _ _
      exact (π.ncard_borderSet_le_cellWarp hc_range.1 hbd_c hn_t).trans
        (π.cellWarp_le_warpAt hc_range.1 hc_range.2)
    have hcw_c₂ : π'.cellWarp c₂ ≤ q := by
      apply csInf_le (OrderBot.bddBelow _)
      intro u₁ hu₁ u₂ hu₂ hu_ne
      have hu₁_pair : u₁ = n₁ ∨ u₁ = n₂ := by
        have h : u₁ ∈ ({n₁, n₂} : Set π.S) := htilde_c₂ ▸ hu₁
        exact h
      have hu₂_pair : u₂ = n₁ ∨ u₂ = n₂ := by
        have h : u₂ ∈ ({n₁, n₂} : Set π.S) := htilde_c₂ ▸ hu₂
        exact h
      have hu₁_N' : u₁ ∈ Γ'.N := (htilde_c₂_N' hu₁).1
      have hu₂_N' : u₂ ∈ Γ'.N := (htilde_c₂_N' hu₂).1
      have hcg_c₂ : π'.cellGraph c₂ = A₂ := hcellG_c₂
      rw [hbp'_eq hu₁_N', hbp'_eq hu₂_N', hcg_c₂]
      clear hu₁ hu₂ hu₁_N' hu₂_N'
      have hu₁_Θ : u₁ ∈ π.Γ.N ∩ Θ := by
        rcases hu₁_pair with h | h <;> rw [h] <;> assumption
      have hu₂_Θ : u₂ ∈ π.Γ.N ∩ Θ := by
        rcases hu₂_pair with h | h <;> rw [h] <;> assumption
      have hu₁_bd : u₁ ∈ π.Γ.N ∩ bd π.S := ⟨hu₁_Θ.1, hΘ_bd hu₁_Θ.2⟩
      have hu₂_bd : u₂ ∈ π.Γ.N ∩ bd π.S := ⟨hu₂_Θ.1, hΘ_bd hu₂_Θ.2⟩
      refine ⟨hbs_le_q hu₁_Θ, hbs_le_q hu₂_Θ, fun hcard₁ hcard₂ => ?_⟩
      by_cases hq0 : q = 0
      · have hbs₁_le : (π.borderSet u₁).ncard ≤ 0 := hq0 ▸ hbs_le_q hu₁_Θ
        have hbs₂_le : (π.borderSet u₂).ncard ≤ 0 := hq0 ▸ hbs_le_q hu₂_Θ
        have hbs₁_emp : π.borderSet u₁ = ∅ :=
          (ncard_eq_zero (hs := π.borderSet_finite hu₁_bd)).mp (Nat.eq_zero_of_le_zero hbs₁_le)
        have hbs₂_emp : π.borderSet u₂ = ∅ :=
          (ncard_eq_zero (hs := π.borderSet_finite hu₂_bd)).mp (Nat.eq_zero_of_le_zero hbs₂_le)
        have hu₁_dom : u₁ ∈ π.domγ := hdom ▸ hu₁_Θ.1
        have hu₂_dom : u₂ ∈ π.domγ := hdom ▸ hu₂_Θ.1
        have hbp₁_eq : π.borderPlus u₁ = {π.nodeVertex u₁} := by
          ext v; simp [Portrayal.borderPlus, hbs₁_emp, hu₁_dom]
        have hbp₂_eq : π.borderPlus u₂ = {π.nodeVertex u₂} := by
          ext v; simp [Portrayal.borderPlus, hbs₂_emp, hu₂_dom]
        intro L _
        exact ⟨0, mem_singleton_iff.mp (hbp₁_eq ▸ (L 0).first_mem),
          mem_singleton_iff.mp (hbp₂_eq ▸ (L 0).last_mem)⟩
      · have hq_le_p : q ≤ p := (π.warpAt_le_warp hΘ).trans hwarp
        have hθ_67 : (2 * p + 4) + max 3 (2 * p + 2) < θ := by omega
        have hpair_eq : ({u₁, u₂} : Set π.S) = {n₁, n₂} := by
          rcases hu₁_pair with h1 | h1 <;> rcases hu₂_pair with h2 | h2
          · exact False.elim (hu_ne (h1.trans h2.symm))
          · rw [h1, h2]
          · rw [h1, h2]; exact pair_comm n₂ n₁
          · exact False.elim (hu_ne (h1.trans h2.symm))
        have hF_u : IsLineWithEnds F u₁ u₂ := by
          rcases hu₁_pair with h1 | h1 <;> rcases hu₂_pair with h2 | h2
          · exact False.elim (hu_ne (h1.trans h2.symm))
          · rw [h1, h2]; exact hF
          · rw [h1, h2]; exact isLineWithEnds_symm hF
          · exact False.elim (hu_ne (h1.trans h2.symm))
        have hFbd_u : F ∩ bd π.S = {u₁, u₂} := hFbd.trans hpair_eq.symm
        have hFγ_le : 2 * p + 1 ≤ 2 * p + 4 ∧ (F ∩ π.domγ).ncard ≤ (2 * p + 4) - 2 * p - 1 := by
          rw [hdom, hFN_card]
          omega
        have hinter_bd : ∀ n ∈ π.Γ.N ∩ (Θ ∩ discBd Δ),
            π.borderPlus u₁ ∩ π.borderPlus u₂ ⊆ π.borderPlus n := by
          rintro n ⟨hnN, hnΘ, hnbd⟩
          have hnΔ : n ∈ Δ := discBd_subset Δ hnbd
          have hn_bdS : n ∈ bd π.S := hΘ_bd hnΘ
          exact theorem_6_7_proof
            h𝒯 π htrue.1 hwarp hred hθ_67
            hnorm hF_u hFbd_u hFγ_le hΔ hF_bd hbd_sub hsmall
            ⟨⟨hnN, hnΔ⟩, hn_bdS⟩
        have hlink_Δ : Portrayal.LinkagePairs (π.areaGraph Δ).skeleton
            (π.borderPlus u₁) (π.borderPlus u₂) (q + 1)
            (π.nodeVertex u₁) (π.nodeVertex u₂) :=
          theorem_7_3_no_FN π hΘ hu₁_Θ hu₂_Θ hu_ne hnorm hF_u hFbd_u
            hΔ hF_bd hbd_Θ hinter_bd le_rfl hcard₁ hcard₂
        intro L hL_disj
        have hstep_A₂ : ∀ {a b : α}, A₂.skeleton.Adj a b → (π.areaGraph Δ).skeleton.Adj a b := by
          rintro a b ⟨hab, e, hinca, hincb⟩
          have he_A₂ : e ∈ A₂.edgeSet := A₂.edge_mem_of_inc hinca
          have he_Δ : e ∈ (π.areaGraph Δ).edgeSet := hsep.right_le.edgeSet_subset he_A₂
          have hinca_Δ : (π.areaGraph Δ).Inc e a :=
            (inc_iff_of_le hsep.right_le he_A₂).mp hinca
          have hincb_Δ : (π.areaGraph Δ).Inc e b :=
            (inc_iff_of_le hsep.right_le he_A₂).mp hincb
          exact ⟨hab, e, hinca_Δ, hincb_Δ⟩
        have hlift_A₂ : ∀ {a b : α} (w : A₂.skeleton.Walk a b),
            ∃ w' : (π.areaGraph Δ).skeleton.Walk a b, w'.support = w.support := by
          intro a b w
          induction w with
          | nil => exact ⟨.nil, rfl⟩
          | @cons a x b hadj tail ih =>
            obtain ⟨tail', hsup⟩ := ih
            refine ⟨.cons (hstep_A₂ hadj) tail', ?_⟩
            dsimp [SimpleGraph.Walk.support]
            rw [hsup]
        let L' : Fin (q + 1) →
            PathFromTo (π.areaGraph Δ).skeleton (π.borderPlus u₁) (π.borderPlus u₂) := fun i =>
          let w' := Classical.choose (hlift_A₂ (L i).walk)
          have hw'_sup : w'.support = (L i).walk.support :=
            Classical.choose_spec (hlift_A₂ (L i).walk)
          { first := (L i).first
            last := (L i).last
            walk := w'
            isPath := by
              rw [SimpleGraph.Walk.isPath_def, hw'_sup]
              exact (L i).isPath.support_nodup
            first_mem := (L i).first_mem
            last_mem := (L i).last_mem }
        have hL'_disj : Pairwise fun i j =>
            Disjoint {z | z ∈ (L' i).walk.support} {z | z ∈ (L' j).walk.support} := by
          intro i j hij
          have hi : (L' i).walk.support = (L i).walk.support :=
            Classical.choose_spec (hlift_A₂ (L i).walk)
          have hj : (L' j).walk.support = (L j).walk.support :=
            Classical.choose_spec (hlift_A₂ (L j).walk)
          simpa only [hi, hj] using hL_disj hij
        exact hlink_Δ L' hL'_disj
    have hwarpAt_le : ∀ Θ' ∈ cuffs π.S, π'.warpAt Θ' ≤ π.warpAt Θ' := by
      intro Θ' hΘ'
      apply csSup_le'
      rintro r ⟨c, hc_mem, hc_Θ', rfl⟩
      have hΘ'_bd : Θ' ⊆ bd π.S := by
        rcases hΘ' with ⟨x₀, _, rfl⟩
        exact connectedComponentIn_subset (bd π.S) x₀
      have hbd_c : (c ∩ bd π.S).Nonempty := hc_Θ'.mono (inter_subset_inter_right _ hΘ'_bd)
      rcases hC' ▸ hc_mem with h1 | h2 | hc_I₂
      · exact False.elim (hc₁_int (h1 ▸ hbd_c))
      · have hΘ'_eq : Θ' = Θ :=
          (Γ'.border_cell_subset_cuff hc₂_mem hΘ hc₂_Θ).2.2.2.2 Θ' hΘ' (h2 ▸ hc_Θ')
        rw [h2, hΘ'_eq]
        exact hcw_c₂
      · rw [hcw_I₂ hc_I₂ hbd_c]
        exact π.cellWarp_le_warpAt hc_I₂.1 hc_Θ'
    have hwarp' : π'.warp ≤ p := by
      have hne_cuffs : (cuffs π'.S).Nonempty := ⟨Θ, hΘ⟩
      have hSup_bdd : ∀ r ∈ {r | ∃ Θ' ∈ cuffs π'.S, r = π'.warpAt Θ'}, r ≤ p := by
        rintro r ⟨Θ', hΘ', rfl⟩
        exact (hwarpAt_le Θ' hΘ').trans ((π.warpAt_le_warp hΘ').trans hwarp)
      unfold Portrayal.warp
      rw [ite_eq_left hne_cuffs]
      exact max_le (π.one_le_warp.trans hwarp) (csSup_le ⟨π'.warpAt Θ, Θ, hΘ, rfl⟩ hSup_bdd)
    have hπ'_central : π'.IsCentral 𝒯 := by
      intro c hc_mem
      have hatt_lt : (attachments G (π'.cellGraph c)).ncard < θ := by
        have hle := π'.ncard_attachments_cellGraph_le hwarp' hc_mem
        omega
      change IsSmallWrt 𝒯 (cellG c)
      change (attachments G (cellG c)).ncard < θ at hatt_lt
      rcases hC' ▸ hc_mem with h1 | h2 | hc_I₂
      · rw [h1, hcellG_c₁] at hatt_lt ⊢
        exact hsmall.mono h𝒯 hsep.left_le hatt_lt
      · rw [h2, hcellG_c₂] at hatt_lt ⊢
        exact hsmall.mono h𝒯 hsep.right_le hatt_lt
      · rw [hcellG_I₂ hc_I₂]
        exact htrue.1 c hc_I₂.1
    have hzero_red : π.IsZeroRedundant 𝒯 := hred.isZeroRedundant h𝒯
    have hwarpAt_eq : ∀ Θ' ∈ cuffs π.S, π'.warpAt Θ' = π.warpAt Θ' := by
      intro Θ' hΘ'
      refine le_antisymm (hwarpAt_le Θ' hΘ') ?_
      by_contra hlt
      have hlt' : π'.warpAt Θ' < π.warpAt Θ' := lt_of_not_ge hlt
      have hsimpler : π'.IsSimpler π := by
        right
        refine ⟨Homeomorph.refl π.S, ?_, Θ', hΘ', ?_⟩
        · intro Θ'' hΘ''
          rw [Homeomorph.refl_apply, image_id]
          exact hwarpAt_le Θ'' hΘ''
        · rw [Homeomorph.refl_apply, image_id]
          exact hlt'
      exact hzero_red π' hπ'_central hsimpler
    have hπ'_resembles : π'.Resembles π := by
      refine ⟨Homeomorph.refl π.S, fun Θ' hΘ' => ?_⟩
      rw [Homeomorph.refl_apply, image_id]
      exact hwarpAt_eq Θ' hΘ'
    -- Compare `π'.truth` and `π.truth`.
    have hc₁_card : (tilde c₁).ncard = 3 := by
      rw [← hFN_card, hFN, htilde_c₁]
    have htruth_sub_pos : ∀ i : Fin 6, 0 < i.val → i.val < 4 →
        {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - i.val} ⊆
        {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - i.val} := by
      intro i hi_pos _ c ⟨hc_mem, hint, hcard_c⟩
      have hne₁ : c ≠ c₁ := by
        rintro rfl
        omega
      have hne₂ : c ≠ c₂ := fun h => hint (h ▸ hc₂_bd)
      exact ⟨(((hC' ▸ hc_mem).resolve_left hne₁).resolve_left hne₂).1, hint, hcard_c⟩
    have hc₀_int : ¬ (c₀ ∩ bd π.S).Nonempty := by
      intro hbd₀
      obtain ⟨u₀, v₀, hne_uv, htilde₀, _, _, _, _⟩ := π.Γ.border_cell_exists_ends hc₀ hbd₀
      have h2 : (tilde c₀).ncard = 2 := by rw [htilde₀, ncard_pair hne_uv]
      omega
    have htruth_le_0 : π'.truth 0 ≤ π.truth 0 := by
      simp only [Portrayal.truth, Fin.val_zero, Nat.sub_zero]
      simp only [show (0 : ℕ) < 4 by decide, ↓reduceIte]
      let B₀ := {c ∈ I₂ | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3}
      have hB₀_fin : B₀.Finite := π.Γ.finite_cells.subset fun _ h => h.1.1
      have hset_new : {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3} =
          insert c₁ B₀ := by
        ext c
        simp only [B₀, mem_ofPred_eq, hC', mem_insert_iff]
        constructor
        · rintro ⟨rfl | rfl | hc_I₂, hint, hcard_c⟩
          · exact Or.inl rfl
          · exact False.elim (hint hc₂_bd)
          · exact Or.inr ⟨hc_I₂, hint, hcard_c⟩
        · rintro (rfl | ⟨hc_I₂, hint, hcard_c⟩)
          · exact ⟨Or.inl rfl, hc₁_int, hc₁_card⟩
          · exact ⟨Or.inr (Or.inr hc_I₂), hint, hcard_c⟩
      have hc₁_not_B₀ : c₁ ∉ B₀ := fun h => hc₁_not_I₂ h.1
      have hsub_old : insert c₀ B₀ ⊆
          {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3} := by
        rintro c (rfl | ⟨hc_I₂, hint, hcard_c⟩)
        · exact ⟨hc₀, hc₀_int, hc₀_card⟩
        · exact ⟨hc_I₂.1, hint, hcard_c⟩
      have hc₀_not_B₀ : c₀ ∉ B₀ :=
        fun h => Set.disjoint_left.mp hdisj_I ⟨hc₀, hc₀_Δ⟩ h.1
      rw [hset_new, ncard_insert_of_notMem hc₁_not_B₀ hB₀_fin]
      have hle_old := ncard_le_ncard hsub_old (π.Γ.finite_cells.subset fun _ h => h.1)
      rw [ncard_insert_of_notMem hc₀_not_B₀ hB₀_fin] at hle_old
      exact hle_old
    have htruth_le : ∀ i : Fin 6, π'.truth i ≤ π.truth i := by
      intro i
      by_cases hi0 : i = 0
      · exact hi0 ▸ htruth_le_0
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
        simp only [Portrayal.truth]
        split_ifs with h4 h5
        · exact ncard_le_ncard (htruth_sub_pos i hi_pos h4)
            (π.Γ.finite_cells.subset fun _ h => h.1)
        · exact ncard_le_ncard (sdiff_subset_sdiff hN'_sub Subset.rfl)
            (π.Γ.finite_N.subset sdiff_subset)
        · exact ncard_le_ncard (inter_subset_inter_left _ hN'_sub)
            (π.Γ.finite_N.subset inter_subset_left)
    have htruth_eq : ∀ i : Fin 6, π'.truth i = π.truth i := by
      intro i
      refine le_antisymm (htruth_le i) ?_
      by_contra hlt
      have hex_lt : ∃ k : Fin 6, π'.truth k < π.truth k := ⟨i, lt_of_not_ge hlt⟩
      have hex_nat : ∃ n, ∃ hn : n < 6, π'.truth ⟨n, hn⟩ < π.truth ⟨n, hn⟩ := by
        rcases hex_lt with ⟨⟨n, hn⟩, h⟩
        exact ⟨n, hn, h⟩
      let m := Nat.find hex_nat
      obtain ⟨hm6, hm_lt⟩ := Nat.find_spec hex_nat
      have htruer : π'.IsTruer π := by
        refine ⟨⟨m, hm6⟩, fun j hj => ?_, hm_lt⟩
        apply le_antisymm (htruth_le j)
        by_contra hlt_j
        exact Nat.find_min hex_nat hj ⟨j.isLt, lt_of_not_ge hlt_j⟩
      exact htrue.2.2 π' hπ'_central htruer hπ'_resembles
    have hN_int_eq : Γ'.N \ bd π.S = π.Γ.N \ bd π.S := by
      apply eq_of_subset_of_ncard_le (sdiff_subset_sdiff hN'_sub Subset.rfl) _
        (π.Γ.finite_N.subset sdiff_subset)
      have htr := htruth_eq ⟨4, by decide⟩
      simp only [Portrayal.truth] at htr
      exact htr.ge
    have hN_bd_eq : Γ'.N ∩ bd π.S = π.Γ.N ∩ bd π.S := by
      apply eq_of_subset_of_ncard_le (inter_subset_inter_left _ hN'_sub) _
        (π.Γ.finite_N.subset inter_subset_left)
      have htr := htruth_eq ⟨5, by decide⟩
      simp only [Portrayal.truth] at htr
      exact htr.ge
    have hN_eq_all : Γ'.N = π.Γ.N := by
      refine Subset.antisymm hN'_sub fun x hx => ?_
      by_cases hxbd : x ∈ bd π.S
      · have hx' : x ∈ π.Γ.N ∩ bd π.S := ⟨hx, hxbd⟩
        rw [← hN_bd_eq] at hx'
        exact hx'.1
      · have hx' : x ∈ π.Γ.N \ bd π.S := ⟨hx, hxbd⟩
        rw [← hN_int_eq] at hx'
        exact hx'.1
    have hΔ_N_sub : Δ ∩ π.Γ.N ⊆ {n₁, n₂, n₃} := by
      rintro x ⟨hxΔ, hxN⟩
      have hxN' : x ∈ Γ'.N := hN_eq_all.symm ▸ hxN
      rw [hN'_eq] at hxN'
      rcases hxN' with ⟨_, hx_notΔ⟩ | hx_tr
      · exact False.elim (hx_notΔ hxΔ)
      · exact hx_tr
    have htc₀_sub : tilde c₀ ⊆ Δ ∩ π.Γ.N :=
      fun x hx => ⟨closure_minimal hc₀_Δ hΔ.isClosed hx.1, π.Γ.tilde_subset_N hc₀ hx⟩
    have hΔ_N_fin : (Δ ∩ π.Γ.N).Finite := π.Γ.finite_N.inter_of_right Δ
    have hΔ_N_le3 : (Δ ∩ π.Γ.N).ncard ≤ 3 := by
      have hfin_tr : ({n₁, n₂, n₃} : Set π.S).Finite :=
          by rw [← hFN]; exact π.Γ.finite_N.inter_of_right F
      calc (Δ ∩ π.Γ.N).ncard
        _ ≤ ({n₁, n₂, n₃} : Set π.S).ncard := ncard_le_ncard hΔ_N_sub hfin_tr
        _ = 3 := by rw [← hFN, hFN_card]
    exact eq_of_subset_of_ncard_le htc₀_sub (by omega) hΔ_N_fin
  · exact Or.inr hex_sep

/-! ## 5. Standard Linkage Union $S$ and Crossing Cells $D(A, B)$: (11.4)–(11.7) (Pages 193–196) -/

namespace Portrayal.SystemOfStandardLinkages

variable {α : Type u} {β : Type v} {G : Hypergraph α β} {π : Portrayal G}

private lemma walk_support_subset_vertexSet {H : Hypergraph α β} {u v : α}
    (hu : u ∈ H.vertexSet) (W : H.skeleton.Walk u v) :
    {z | z ∈ W.support} ⊆ H.vertexSet := by
  induction W with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    exact hz ▸ hu
  | @cons u w v hadj W ih =>
    rcases hadj with ⟨_, e, _, hew⟩
    have hw : w ∈ H.vertexSet := H.vertex_mem_of_inc hew
    intro z hz
    change z ∈ u :: W.support at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hu
    · exact ih hw hz

theorem cellSet_subset_cellGraph (sys : π.SystemOfStandardLinkages)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (i : Fin (π.Γ.N ∩ Θ).ncard) :
    sys.cellSet Θ hΘ i ⊆ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet := by
  intro z hz
  rw [cellSet, mem_iUnion] at hz
  rcases hz with ⟨j, hzj⟩
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbd_i : ((sys.E Θ hΘ).cell i ∩ bd π.S).Nonempty :=
    ((sys.E Θ hΘ).cell_inter_cuff_nonempty i).mono (inter_subset_inter_right _ hΘ_bd)
  have hfirst_mem : ((sys.SL Θ hΘ).L i j).first ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet :=
    π.p3_subset ((sys.E Θ hΘ).cell i) ((sys.E Θ hΘ).cell_mem i) hbd_i ((sys.E Θ hΘ).node i)
      (((sys.E Θ hΘ).cell_tilde i) ▸ mem_insert _ _) (((sys.SL Θ hΘ).L i j).first_mem)
  exact walk_support_subset_vertexSet hfirst_mem ((sys.SL Θ hΘ).L i j).walk hzj

end Portrayal.SystemOfStandardLinkages

/-- Existence of a `SystemOfStandardLinkages` from (9.8) (`exists_cuffStandardLinkages`). -/
theorem exists_systemOfStandardLinkages
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ) :
    Nonempty π.SystemOfStandardLinkages := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have hexE : ∀ Θ ∈ cuffs π.S, Nonempty (π.Γ.CuffEnumeration Θ (π.Γ.N ∩ Θ).ncard) := by
    intro Θ hΘ
    have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
    exact π.Γ.exists_cuffEnumeration hΘ hΘ_arc
  let E_fn : ∀ Θ ∈ cuffs π.S, π.Γ.CuffEnumeration Θ (π.Γ.N ∩ Θ).ncard :=
    fun Θ hΘ => Classical.choice (hexE Θ hΘ)
  let SL_fn : ∀ Θ (hΘ : Θ ∈ cuffs π.S),
      CuffStandardLinkages π Θ (π.Γ.N ∩ Θ).ncard (π.warpAt Θ) (E_fn Θ hΘ) :=
    fun Θ hΘ => Classical.choice
      (exists_cuffStandardLinkages h𝒯 π htrue hred hwarp hθ (E_fn Θ hΘ))
  exact ⟨⟨E_fn, SL_fn⟩⟩

/-- For every node $n \in N(\Gamma)$, $\gamma(n)$ belongs to at least two distinct cells of
$\Gamma$,
and hence $\gamma(n) \in V(\alpha(-c))$ for every $c \in C(\Gamma)$ and $n \in N(\Gamma)$. -/
theorem Portrayal.gammaImage_N_subset_otherVertices
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (c : Set π.S) :
    π.gammaImage π.Γ.N ⊆ π.otherVertices c := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  rintro v ⟨n, ⟨hnN, hndom⟩, rfl⟩
  have h87 := (theorem_8_7_proof
    h𝒯 π htrue hred hwarp hθ hnN).1
  have hfin : {d ∈ π.Γ.CStar | n ∈ tilde d}.Finite :=
    π.Γ.finite_cells.subset fun _ hd => hd.1.1
  have hsub_ne : ({d ∈ π.Γ.CStar | n ∈ tilde d} \ {c}).Nonempty := by
    by_contra hemp
    have hsub : {d ∈ π.Γ.CStar | n ∈ tilde d} ⊆ {c} :=
      fun d hd => by_contra fun hne => hemp ⟨d, hd, hne⟩
    have hle1 : {d ∈ π.Γ.CStar | n ∈ tilde d}.ncard ≤ 1 :=
      (ncard_le_ncard hsub (finite_singleton c)).trans (ncard_singleton c).le
    omega
  obtain ⟨d, ⟨hd_star, hnd⟩, hd_ne⟩ := hsub_ne
  exact ⟨d, hd_star.1, mem_singleton_iff.not.mp hd_ne, π.p2 d hd_star.1 n ⟨hnd, hndom⟩⟩

/-- Disjointness of $\gamma(N(\Gamma))$ and $S$: $\gamma(N(\Gamma)) \cap S = \emptyset$. -/
theorem Portrayal.SystemOfStandardLinkages.disjoint_gammaImage_N_S
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages) :
    Disjoint (π.gammaImage π.Γ.N) sys.S := by
  rw [Set.disjoint_left]
  rintro v ⟨n, ⟨hnN, hndom⟩, rfl⟩ hvS
  rw [Portrayal.SystemOfStandardLinkages.S, mem_iUnion₂] at hvS
  rcases hvS with ⟨Θ, hΘ, hv_cuff⟩
  rw [Portrayal.SystemOfStandardLinkages.cuffSet, mem_iUnion] at hv_cuff
  rcases hv_cuff with ⟨i, hv_cell⟩
  have hvc : π.nodeVertex n ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet :=
    sys.cellSet_subset_cellGraph hΘ i hv_cell
  have hvo : π.nodeVertex n ∈ π.otherVertices ((sys.E Θ hΘ).cell i) :=
    π.gammaImage_N_subset_otherVertices h𝒯 htrue hred hwarp hθ ((sys.E Θ hΘ).cell i)
      ⟨n, ⟨hnN, hndom⟩, rfl⟩
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbd_i : ((sys.E Θ hΘ).cell i ∩ bd π.S).Nonempty :=
    ((sys.E Θ hΘ).cell_inter_cuff_nonempty i).mono (inter_subset_inter_right _ hΘ_bd)
  obtain ⟨m, hm_t, hvm_bp⟩ := π.p6_borderPlus ((sys.E Θ hΘ).cell_mem i) hbd_i hvc hvo
  have hk_pos : 0 < (π.Γ.N ∩ Θ).ncard := by have := (sys.E Θ hΘ).two_le; omega
  have htilde_i := (sys.E Θ hΘ).cell_tilde i
  have hn₁_t : (sys.E Θ hΘ).node i ∈ tilde ((sys.E Θ hΘ).cell i) :=
    htilde_i ▸ mem_insert _ _
  have hn₂_t : (sys.E Θ hΘ).node (cyclicSucc hk_pos i) ∈ tilde ((sys.E Θ hΘ).cell i) :=
    htilde_i ▸ mem_insert_of_mem _ (mem_singleton _)
  have hne₁₂ : (sys.E Θ hΘ).node i ≠ (sys.E Θ hΘ).node (cyclicSucc hk_pos i) :=
    (sys.E Θ hΘ).injective_node.ne (cyclicSucc_ne_self (sys.E Θ hΘ).two_le i).symm
  have h98 := theorem_9_8_proof h𝒯 π htrue hred hwarp hθ hΘ
    ((sys.E Θ hΘ).cell_mem i) ((sys.E Θ hΘ).cell_inter_cuff_nonempty i) hn₁_t hn₂_t hne₁₂
  rw [Portrayal.SystemOfStandardLinkages.cellSet, mem_iUnion] at hv_cell
  rcases hv_cell with ⟨j, hzj⟩
  rw [htilde_i] at hm_t
  rcases hm_t with rfl | rfl
  · rcases hvm_bp with hv_bs | ⟨_, hEq⟩
    · exact Set.disjoint_left.mp h98.2.2.1 hv_bs ⟨n, hnN, rfl⟩
    · exact (((sys.SL Θ hΘ).isStandard i).2.1 j).1 (hEq ▸ hzj)
  · rcases hvm_bp with hv_bs | ⟨_, hEq⟩
    · exact Set.disjoint_left.mp h98.2.2.2.1 hv_bs ⟨n, hnN, rfl⟩
    · exact (((sys.SL Θ hΘ).isStandard i).2.1 j).2 (hEq ▸ hzj)

/-- For every cuff $\Theta$ and index $i$, $\beta(n_i) \cup \beta(n_{i+1}) \subseteq \text{cellSet }
\Theta\ i$. -/
theorem Portrayal.SystemOfStandardLinkages.borderSet_subset_cellSet
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (i : Fin (π.Γ.N ∩ Θ).ncard) :
    let hk_pos : 0 < (π.Γ.N ∩ Θ).ncard := by have := (sys.E Θ hΘ).two_le; omega
    (∀ r : Fin (π.Γ.N ∩ Θ).ncard, (π.borderSet ((sys.E Θ hΘ).node r)).ncard = π.warpAt Θ) ∧
    π.borderSet ((sys.E Θ hΘ).node i) ⊆ sys.cellSet Θ hΘ i ∧
    π.borderSet ((sys.E Θ hΘ).node (cyclicSucc hk_pos i)) ⊆ sys.cellSet Θ hΘ i := by
  intro hk_pos
  have hcard : ∀ r : Fin (π.Γ.N ∩ Θ).ncard,
      (π.borderSet ((sys.E Θ hΘ).node r)).ncard = π.warpAt Θ := by
    intro r
    have htilde_r := (sys.E Θ hΘ).cell_tilde r
    have hn₁_t : (sys.E Θ hΘ).node r ∈ tilde ((sys.E Θ hΘ).cell r) :=
      htilde_r ▸ mem_insert _ _
    have hn₂_t : (sys.E Θ hΘ).node (cyclicSucc hk_pos r) ∈ tilde ((sys.E Θ hΘ).cell r) :=
      htilde_r ▸ mem_insert_of_mem _ (mem_singleton _)
    have hne₁₂ : (sys.E Θ hΘ).node r ≠ (sys.E Θ hΘ).node (cyclicSucc hk_pos r) :=
      (sys.E Θ hΘ).injective_node.ne (cyclicSucc_ne_self (sys.E Θ hΘ).two_le r).symm
    exact (theorem_9_8_proof h𝒯 π htrue hred hwarp hθ hΘ
      ((sys.E Θ hΘ).cell_mem r) ((sys.E Θ hΘ).cell_inter_cuff_nonempty r) hn₁_t hn₂_t hne₁₂).1
  refine ⟨hcard, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, hj⟩ := (sys.SL Θ hΘ).exists_first_eq hcard i hu
    exact mem_iUnion.mpr ⟨j, hj ▸ ((sys.SL Θ hΘ).L i j).walk.start_mem_support⟩
  · intro u hu
    obtain ⟨j, hj⟩ := (sys.SL Θ hΘ).exists_last_eq hcard i hu
    exact mem_iUnion.mpr ⟨j, hj ▸ ((sys.SL Θ hΘ).L i j).walk.end_mem_support⟩

/-- For an internal cell $c_0 \in C(\Gamma)$:
(1) $V(\alpha(c_0) \cap \alpha(-c_0)) = \gamma(\tilde{c}_0)$, and
(2) $V(\alpha(c_0)) \cap S = \emptyset$. -/
theorem Portrayal.SystemOfStandardLinkages.internal_cell_properties
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hint : ¬ (c₀ ∩ bd π.S).Nonempty) :
    (π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀ = π.gammaImage (tilde c₀) ∧
    Disjoint (π.cellGraph c₀).vertexSet sys.S := by
  have hinter_eq : (π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀ = π.gammaImage (tilde c₀) := by
    refine Subset.antisymm (fun v ⟨hvc, hvo⟩ => π.p5 c₀ hc₀ hint v hvc hvo) ?_
    rintro v ⟨n, ⟨hnt, hndom⟩, rfl⟩
    exact ⟨π.p2 c₀ hc₀ n ⟨hnt, hndom⟩,
      π.gammaImage_N_subset_otherVertices h𝒯 htrue hred hwarp hθ c₀
        ⟨n, ⟨π.Γ.tilde_subset_N hc₀ hnt, hndom⟩, rfl⟩⟩
  refine ⟨hinter_eq, ?_⟩
  rw [Set.disjoint_left]
  intro v hvc hvS
  rw [Portrayal.SystemOfStandardLinkages.S, mem_iUnion₂] at hvS
  rcases hvS with ⟨Θ, hΘ, hv_cuff⟩
  rw [Portrayal.SystemOfStandardLinkages.cuffSet, mem_iUnion] at hv_cuff
  rcases hv_cuff with ⟨i, hv_cell⟩
  have hvd : v ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet :=
    sys.cellSet_subset_cellGraph hΘ i hv_cell
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbd_i : ((sys.E Θ hΘ).cell i ∩ bd π.S).Nonempty :=
    ((sys.E Θ hΘ).cell_inter_cuff_nonempty i).mono (inter_subset_inter_right _ hΘ_bd)
  have hd_ne : (sys.E Θ hΘ).cell i ≠ c₀ := fun h => hint (h ▸ hbd_i)
  have hvo : v ∈ π.otherVertices c₀ := ⟨(sys.E Θ hΘ).cell i, (sys.E Θ hΘ).cell_mem i, hd_ne, hvd⟩
  have hv_γ : v ∈ π.gammaImage (tilde c₀) := hinter_eq ▸ ⟨hvc, hvo⟩
  have hv_γN : v ∈ π.gammaImage π.Γ.N := by
    rcases hv_γ with ⟨n, ⟨hnt, hndom⟩, rfl⟩
    exact ⟨n, ⟨π.Γ.tilde_subset_N hc₀ hnt, hndom⟩, rfl⟩
  exact Set.disjoint_left.mp
    (sys.disjoint_gammaImage_N_S h𝒯 π htrue hred hwarp hθ)
    hv_γN (sys.cellSet_subset_S hΘ i hv_cell)

/-- For a border cell $c_0 = E.\text{cell } i$ on cuff $\Theta$:
(1) $V(\alpha(c_0) \cap \alpha(-c_0)) = (\beta(n_i) \cup \beta(n_{i+1})) \cup \gamma(\tilde{c}_0)$,
(2) $V(\alpha(c_0) \cap \alpha(-c_0)) \cap S = \beta(n_i) \cup \beta(n_{i+1})$,
(3) $V(\alpha(c_0) \cap \alpha(-c_0)) \setminus S = \gamma(\tilde{c}_0)$, and
(4) $V(\alpha(c_0)) \setminus (S \cup V(\alpha(-c_0))) = V(\alpha(c_0)) \setminus (\text{cellSet }
\Theta\ i \cup V(\alpha(-c_0)))$. -/
theorem Portrayal.SystemOfStandardLinkages.border_cell_properties
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (i : Fin (π.Γ.N ∩ Θ).ncard) :
    let hk_pos : 0 < (π.Γ.N ∩ Θ).ncard := by have := (sys.E Θ hΘ).two_le; omega
    let c₀ := (sys.E Θ hΘ).cell i
    let n₁ := (sys.E Θ hΘ).node i
    let n₂ := (sys.E Θ hΘ).node (cyclicSucc hk_pos i)
    (π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀ =
      (π.borderSet n₁ ∪ π.borderSet n₂) ∪ π.gammaImage (tilde c₀) ∧
    ((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀) ∩ sys.S =
      π.borderSet n₁ ∪ π.borderSet n₂ ∧
    ((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀) \ sys.S =
      π.gammaImage (tilde c₀) ∧
    (π.cellGraph c₀).vertexSet \ (sys.S ∪ π.otherVertices c₀) =
      (π.cellGraph c₀).vertexSet \ (sys.cellSet Θ hΘ i ∪ π.otherVertices c₀) := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  intro hk_pos c₀ n₁ n₂
  have hc₀ : c₀ ∈ π.Γ.C := (sys.E Θ hΘ).cell_mem i
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbd_c₀ : (c₀ ∩ bd π.S).Nonempty :=
    ((sys.E Θ hΘ).cell_inter_cuff_nonempty i).mono (inter_subset_inter_right _ hΘ_bd)
  have htilde_c₀ : tilde c₀ = {n₁, n₂} := (sys.E Θ hΘ).cell_tilde i
  have hn₁_t : n₁ ∈ tilde c₀ := htilde_c₀ ▸ mem_insert _ _
  have hn₂_t : n₂ ∈ tilde c₀ := htilde_c₀ ▸ mem_insert_of_mem _ (mem_singleton _)
  have hinter_eq : (π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀ =
      (π.borderSet n₁ ∪ π.borderSet n₂) ∪ π.gammaImage (tilde c₀) := by
    refine Subset.antisymm ?_ ?_
    · rintro v ⟨hvc, hvo⟩
      obtain ⟨m, hm_t, hvm_bp⟩ := π.p6_borderPlus hc₀ hbd_c₀ hvc hvo
      rcases hvm_bp with hv_bs | ⟨hmdom, rfl⟩
      · rw [htilde_c₀] at hm_t
        rcases hm_t with rfl | rfl
        · exact Or.inl (Or.inl hv_bs)
        · exact Or.inl (Or.inr hv_bs)
      · exact Or.inr ⟨m, ⟨hm_t, hmdom⟩, rfl⟩
    · rintro v ((hv_bs₁ | hv_bs₂) | ⟨m, ⟨hm_t, hmdom⟩, rfl⟩)
      · refine ⟨π.p3_subset c₀ hc₀ hbd_c₀ n₁ hn₁_t hv_bs₁, ?_⟩
        obtain ⟨r, hr_lt, hr_eq⟩ :=
          stepIdx_surjective (sys.E Θ hΘ).two_le (cyclicSucc hk_pos i) i
        have hr_pos : 0 < r := by
          by_contra hr0
          have hr_zero : r = 0 := by omega
          rw [hr_zero, stepIdx_zero] at hr_eq
          exact cyclicSucc_ne_self (sys.E Θ hΘ).two_le i hr_eq
        let prev := stepIdx (sys.E Θ hΘ).two_le (cyclicSucc hk_pos i) (r - 1)
        have hsucc_prev : cyclicSucc hk_pos prev = i := by
          rw [← stepIdx_succ, Nat.sub_add_cancel hr_pos, hr_eq]
        have hprev_ne : prev ≠ i := by
          rw [← hsucc_prev]
          exact (cyclicSucc_ne_self (sys.E Θ hΘ).two_le prev).symm
        have hcell_ne : (sys.E Θ hΘ).cell prev ≠ c₀ :=
          (sys.E Θ hΘ).injective_cell.ne hprev_ne
        have hbd_prev : ((sys.E Θ hΘ).cell prev ∩ bd π.S).Nonempty :=
          ((sys.E Θ hΘ).cell_inter_cuff_nonempty prev).mono (inter_subset_inter_right _ hΘ_bd)
        have hn₁_prev : n₁ ∈ tilde ((sys.E Θ hΘ).cell prev) := by
          rw [(sys.E Θ hΘ).cell_tilde prev]
          change n₁ ∈ {(sys.E Θ hΘ).node prev, (sys.E Θ hΘ).node (cyclicSucc hk_pos prev)}
          rw [hsucc_prev]
          exact mem_insert_of_mem _ (mem_singleton _)
        exact ⟨(sys.E Θ hΘ).cell prev, (sys.E Θ hΘ).cell_mem prev, hcell_ne,
          π.p3_subset ((sys.E Θ hΘ).cell prev) ((sys.E Θ hΘ).cell_mem prev) hbd_prev n₁
            hn₁_prev hv_bs₁⟩
      · refine ⟨π.p3_subset c₀ hc₀ hbd_c₀ n₂ hn₂_t hv_bs₂, ?_⟩
        let next := cyclicSucc hk_pos i
        have hnext_ne : next ≠ i := cyclicSucc_ne_self (sys.E Θ hΘ).two_le i
        have hcell_ne : (sys.E Θ hΘ).cell next ≠ c₀ :=
          (sys.E Θ hΘ).injective_cell.ne hnext_ne
        have hbd_next : ((sys.E Θ hΘ).cell next ∩ bd π.S).Nonempty :=
          ((sys.E Θ hΘ).cell_inter_cuff_nonempty next).mono (inter_subset_inter_right _ hΘ_bd)
        have hn₂_next : n₂ ∈ tilde ((sys.E Θ hΘ).cell next) := by
          rw [(sys.E Θ hΘ).cell_tilde next]
          exact mem_insert _ _
        exact ⟨(sys.E Θ hΘ).cell next, (sys.E Θ hΘ).cell_mem next, hcell_ne,
          π.p3_subset ((sys.E Θ hΘ).cell next) ((sys.E Θ hΘ).cell_mem next) hbd_next n₂
            hn₂_next hv_bs₂⟩
      · exact ⟨π.p2 c₀ hc₀ m ⟨hm_t, hmdom⟩,
          π.gammaImage_N_subset_otherVertices h𝒯 htrue hred hwarp hθ c₀
            ⟨m, ⟨π.Γ.tilde_subset_N hc₀ hm_t, hmdom⟩, rfl⟩⟩
  obtain ⟨_, hbs₁_sub, hbs₂_sub⟩ :=
    sys.borderSet_subset_cellSet h𝒯 π htrue hred hwarp hθ hΘ i
  have hbs_sub_S : π.borderSet n₁ ∪ π.borderSet n₂ ⊆ sys.S :=
    union_subset (hbs₁_sub.trans (sys.cellSet_subset_S hΘ i))
      (hbs₂_sub.trans (sys.cellSet_subset_S hΘ i))
  have hγ_disj_S : Disjoint (π.gammaImage (tilde c₀)) sys.S := by
    refine (sys.disjoint_gammaImage_N_S h𝒯 π htrue hred hwarp hθ).mono_left ?_
    rintro v ⟨m, ⟨hm_t, hmdom⟩, rfl⟩
    exact ⟨m, ⟨π.Γ.tilde_subset_N hc₀ hm_t, hmdom⟩, rfl⟩
  refine ⟨hinter_eq, ?_, ?_, ?_⟩
  · rw [hinter_eq, union_inter_distrib_right,
      inter_eq_self_of_subset_left hbs_sub_S,
      hγ_disj_S.inter_eq, union_empty]
  · have hbs_sdiff : (π.borderSet n₁ ∪ π.borderSet n₂) \ sys.S = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.2 (hbs_sub_S hx.1)
    rw [hinter_eq, union_sdiff_distrib, hbs_sdiff, empty_union,
      hγ_disj_S.sdiff_eq_left]
  · ext v
    simp only [mem_sdiff, mem_union, not_or]
    refine and_congr_right fun hvc => ⟨fun ⟨hnotS, hnotO⟩ =>
        ⟨fun hcell => hnotS (sys.cellSet_subset_S hΘ i hcell), hnotO⟩, ?_⟩
    rintro ⟨hnot_cell, hnotO⟩
    refine ⟨fun hvS => ?_, hnotO⟩
    rw [Portrayal.SystemOfStandardLinkages.S, mem_iUnion₂] at hvS
    rcases hvS with ⟨Θ', hΘ', hv_cuff⟩
    rw [Portrayal.SystemOfStandardLinkages.cuffSet, mem_iUnion] at hv_cuff
    rcases hv_cuff with ⟨i', hv_cell⟩
    have hvd' : v ∈ (π.cellGraph ((sys.E Θ' hΘ').cell i')).vertexSet :=
      sys.cellSet_subset_cellGraph hΘ' i' hv_cell
    by_cases hcell_eq : (sys.E Θ' hΘ').cell i' = c₀
    · have hΘ'_eq : Θ' = Θ :=
        (π.Γ.border_cell_subset_cuff hc₀ hΘ ((sys.E Θ hΘ).cell_inter_cuff_nonempty i)).2.2.2.2
          Θ' hΘ' (hcell_eq ▸ (sys.E Θ' hΘ').cell_inter_cuff_nonempty i')
      rcases hΘ'_eq with rfl
      have hi'_eq : i' = i := (sys.E Θ' hΘ').injective_cell hcell_eq
      rcases hi'_eq with rfl
      exact hnot_cell hv_cell
    · exact hnotO ⟨(sys.E Θ' hΘ').cell i', (sys.E Θ' hΘ').cell_mem i', hcell_eq, hvd'⟩

/-- **Graph Minors XVII, (11.4)** (pages 193–194):
"For any separation $(A, B)$ of $G$, if $d \in D(A, B)$ then*
$$
V(A \cap B) \cap (V(\alpha(d)) - (S \cup V(\alpha(-d)))) \ne \emptyset.
$$" -/
theorem theorem_11_4_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {A B : Hypergraph α β} (hsep : G.IsSeparation A B)
    {d : Set π.S} (hd : d ∈ π.crossingCells A B) :
    ((A ∩ B).vertexSet ∩ ((π.cellGraph d).vertexSet \ (sys.S ∪ π.otherVertices d))).Nonempty := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  rcases hd with ⟨⟨hdC, hd_max⟩, hnotA, hnotB⟩
  rw [Set.not_subset] at hnotA hnotB
  rcases hnotA with ⟨u₁, ⟨n₁, ⟨hn₁_t, hn₁_dom⟩, rfl⟩, hu₁_notA⟩
  rcases hnotB with ⟨u₂, ⟨n₂, ⟨hn₂_t, hn₂_dom⟩, rfl⟩, hu₂_notB⟩
  have hu₂_G : π.nodeVertex n₂ ∈ G.vertexSet := π.nodeVertex_mem n₂ hn₂_dom
  rw [← hsep.vertexSet_union] at hu₂_G
  have hu₂_A : π.nodeVertex n₂ ∈ A.vertexSet := hu₂_G.resolve_right hu₂_notB
  have hne₁₂ : n₁ ≠ n₂ := by
    rintro rfl
    exact hu₁_notA hu₂_A
  by_cases hbd : (d ∩ bd π.S).Nonempty
  · -- Border cell case: use the node path `L₀` from the standard linkage in `α(d)`.
    rcases hbd with ⟨x₀, hxd, hxbd⟩
    let Θ := connectedComponentIn (bd π.S) x₀
    have hΘ : Θ ∈ cuffs π.S := ⟨x₀, hxbd, rfl⟩
    have hdΘ : (d ∩ Θ).Nonempty := ⟨x₀, hxd, mem_connectedComponentIn hxbd⟩
    have hd_range : d ∈ Set.range (sys.E Θ hΘ).cell := by
      rw [(sys.E Θ hΘ).range_cell]; exact ⟨hdC, hdΘ⟩
    rcases hd_range with ⟨i, rfl⟩
    have hk_pos : 0 < (π.Γ.N ∩ Θ).ncard := by have := (sys.E Θ hΘ).two_le; omega
    have hstd := (sys.SL Θ hΘ).isStandard i
    rcases hstd.2.2 with ⟨L₀, hL₀_disj⟩ | ⟨c', hc'C, hint', _, hsub'⟩
    · have htilde_i : tilde ((sys.E Θ hΘ).cell i) =
          {(sys.E Θ hΘ).node i, (sys.E Θ hΘ).node (cyclicSucc hk_pos i)} :=
        (sys.E Θ hΘ).cell_tilde i
      have hn₁_pair : n₁ = (sys.E Θ hΘ).node i ∨ n₁ = (sys.E Θ hΘ).node (cyclicSucc hk_pos i) := by
        have h : n₁ ∈ ({(sys.E Θ hΘ).node i, (sys.E Θ hΘ).node (cyclicSucc hk_pos i)} : Set π.S) :=
          htilde_i ▸ hn₁_t
        exact h
      have hn₂_pair : n₂ = (sys.E Θ hΘ).node i ∨ n₂ = (sys.E Θ hΘ).node (cyclicSucc hk_pos i) := by
        have h : n₂ ∈ ({(sys.E Θ hΘ).node i, (sys.E Θ hΘ).node (cyclicSucc hk_pos i)} : Set π.S) :=
          htilde_i ▸ hn₂_t
        exact h
      have hbd_props := sys.border_cell_properties h𝒯 π htrue hred hwarp hθ hΘ i
      have hbs_props := sys.borderSet_subset_cellSet h𝒯 π htrue hred hwarp hθ hΘ i
      have hL₀_first : L₀.first = π.nodeVertex ((sys.E Θ hΘ).node i) :=
        mem_singleton_iff.mp L₀.first_mem
      have hL₀_last : L₀.last = π.nodeVertex ((sys.E Θ hΘ).node (cyclicSucc hk_pos i)) :=
        mem_singleton_iff.mp L₀.last_mem
      have hL₀_internal : ∀ v ∈ L₀.walk.support,
          v ≠ π.nodeVertex ((sys.E Θ hΘ).node i) →
          v ≠ π.nodeVertex ((sys.E Θ hΘ).node (cyclicSucc hk_pos i)) →
          v ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet \
            (sys.S ∪ π.otherVertices ((sys.E Θ hΘ).cell i)) := by
        intro v hv_sup hne_first hne_last
        rw [hbd_props.2.2.2]
        have hfirst_c : L₀.first ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet := by
          rw [hL₀_first]
          have hndom_i : (sys.E Θ hΘ).node i ∈ π.domγ := by
            rw [hdom]; exact ((sys.E Θ hΘ).node_mem i).1
          exact π.p2 ((sys.E Θ hΘ).cell i) hdC ((sys.E Θ hΘ).node i)
            ⟨htilde_i ▸ mem_insert _ _, hndom_i⟩
        have hvc : v ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet :=
          Portrayal.SystemOfStandardLinkages.walk_support_subset_vertexSet hfirst_c L₀.walk hv_sup
        have hnot_cellSet : v ∉ sys.cellSet Θ hΘ i := by
          rw [Portrayal.SystemOfStandardLinkages.cellSet, mem_iUnion]
          rintro ⟨j, hzj⟩
          exact Set.disjoint_left.mp (hL₀_disj j) hv_sup hzj
        refine ⟨hvc, fun hmem => ?_⟩
        rcases hmem with hcell | hvo
        · exact hnot_cellSet hcell
        · have hv_inter : v ∈ (π.cellGraph ((sys.E Θ hΘ).cell i)).vertexSet ∩
              π.otherVertices ((sys.E Θ hΘ).cell i) := ⟨hvc, hvo⟩
          rw [hbd_props.1] at hv_inter
          rcases hv_inter with (hv_bs₁ | hv_bs₂) | ⟨m, ⟨hm_t, _⟩, rfl⟩
          · exact hnot_cellSet (hbs_props.2.1 hv_bs₁)
          · exact hnot_cellSet (hbs_props.2.2 hv_bs₂)
          · rw [htilde_i] at hm_t
            rcases hm_t with rfl | rfl
            · exact hne_first rfl
            · exact hne_last rfl
      have hex_W : ∃ W : (π.cellGraph ((sys.E Θ hΘ).cell i)).skeleton.Walk
          (π.nodeVertex n₁) (π.nodeVertex n₂),
          ∀ v ∈ W.support, v ∈ L₀.walk.support := by
        rcases hn₁_pair with h1 | h1 <;> rcases hn₂_pair with h2 | h2
        · exact (hne₁₂ (h1.trans h2.symm)).elim
        · refine ⟨L₀.walk.copy (hL₀_first.trans (congrArg π.nodeVertex h1.symm))
            (hL₀_last.trans (congrArg π.nodeVertex h2.symm)), ?_⟩
          intro v hv
          rwa [SimpleGraph.Walk.support_copy] at hv
        · refine ⟨L₀.walk.reverse.copy (hL₀_last.trans (congrArg π.nodeVertex h1.symm))
            (hL₀_first.trans (congrArg π.nodeVertex h2.symm)), ?_⟩
          intro v hv
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse]
              at hv
          exact hv
        · exact (hne₁₂ (h1.trans h2.symm)).elim
      obtain ⟨W, hW_sub⟩ := hex_W
      let WG : G.skeleton.Walk (π.nodeVertex n₁) (π.nodeVertex n₂) :=
        W.map (SimpleGraph.Hom.ofLE (skeleton_le_of_le (π.cellGraph_le _ hdC)))
      obtain ⟨v, hv_sup, hv_ne₁, hv_ne₂, hv_AB⟩ :=
        exists_internal_mem_inter_of_walk_of_isSeparation hsep WG hu₁_notA hu₂_A hu₂_notB
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hv_sup
      rcases hv_sup with ⟨v', hv'_W, rfl⟩
      change v' ≠ π.nodeVertex n₁ at hv_ne₁
      change v' ≠ π.nodeVertex n₂ at hv_ne₂
      change v' ∈ (A ∩ B).vertexSet at hv_AB
      have hv'_L₀ : v' ∈ L₀.walk.support := hW_sub v' hv'_W
      have hne_i : v' ≠ π.nodeVertex ((sys.E Θ hΘ).node i) := by
        rcases hn₁_pair with h1 | h1 <;> rcases hn₂_pair with h2 | h2
        · exact (hne₁₂ (h1.trans h2.symm)).elim
        · rwa [← h1]
        · rwa [← h2]
        · exact (hne₁₂ (h1.trans h2.symm)).elim
      have hne_succ : v' ≠ π.nodeVertex ((sys.E Θ hΘ).node (cyclicSucc hk_pos i)) := by
        rcases hn₁_pair with h1 | h1 <;> rcases hn₂_pair with h2 | h2
        · exact (hne₁₂ (h1.trans h2.symm)).elim
        · rwa [← h2]
        · rwa [← h1]
        · exact (hne₁₂ (h1.trans h2.symm)).elim
      exact ⟨v', hv_AB, hL₀_internal v' hv'_L₀ hne_i hne_succ⟩
    · exfalso
      have hc'_ne : c' ≠ (sys.E Θ hΘ).cell i := fun h => hint' (h ▸ ⟨x₀, hxd, hxbd⟩)
      exact hd_max ⟨c', hc'C, hc'_ne, hsub'⟩
  · -- Internal cell case: use (9.1) (`theorem_9_1_proof`).
    obtain ⟨L₀, hL₀_int⟩ :=
      theorem_9_1_proof h𝒯 π htrue hred hwarp hθ hdC hbd hn₁_t hn₂_t hne₁₂
    have hint_props := sys.internal_cell_properties h𝒯 π htrue hred hwarp hθ hdC hbd
    have hL₀_first : L₀.first = π.nodeVertex n₁ := mem_singleton_iff.mp L₀.first_mem
    have hL₀_last : L₀.last = π.nodeVertex n₂ := mem_singleton_iff.mp L₀.last_mem
    let W : (π.cellGraph d).skeleton.Walk (π.nodeVertex n₁) (π.nodeVertex n₂) :=
      L₀.walk.copy hL₀_first hL₀_last
    let WG : G.skeleton.Walk (π.nodeVertex n₁) (π.nodeVertex n₂) :=
      W.map (SimpleGraph.Hom.ofLE (skeleton_le_of_le (π.cellGraph_le d hdC)))
    obtain ⟨v, hv_sup, hv_ne₁, hv_ne₂, hv_AB⟩ :=
      exists_internal_mem_inter_of_walk_of_isSeparation hsep WG hu₁_notA hu₂_A hu₂_notB
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv_sup
    rcases hv_sup with ⟨v', hv'_W, rfl⟩
    change v' ≠ π.nodeVertex n₁ at hv_ne₁
    change v' ≠ π.nodeVertex n₂ at hv_ne₂
    change v' ∈ (A ∩ B).vertexSet at hv_AB
    have hv'_L₀ : v' ∈ L₀.walk.support := by
      dsimp only [W] at hv'_W
      rwa [SimpleGraph.Walk.support_copy] at hv'_W
    have hfirst_c : L₀.first ∈ (π.cellGraph d).vertexSet := by
      rw [hL₀_first]
      exact π.p2 d hdC n₁ ⟨hn₁_t, hn₁_dom⟩
    have hv'_c : v' ∈ (π.cellGraph d).vertexSet :=
      Portrayal.SystemOfStandardLinkages.walk_support_subset_vertexSet
        hfirst_c L₀.walk hv'_L₀
    refine ⟨v', hv_AB, hv'_c, ?_⟩
    rintro (hv'_S | hv'_O)
    · exact Set.disjoint_left.mp hint_props.2 hv'_c hv'_S
    · have hv'_γ : v' ∈ π.gammaImage (tilde d) := hint_props.1 ▸ ⟨hv'_c, hv'_O⟩
      have hv'_img : v' ∈ π.nodeVertex '' tilde d := by
        rcases hv'_γ with ⟨m, ⟨hm_t, _⟩, rfl⟩
        exact ⟨m, hm_t, rfl⟩
      rcases hL₀_int v' hv'_L₀ hv'_img with hEq₁ | hEq₂
      · exact hv_ne₁ hEq₁
      · exact hv_ne₂ hEq₂

/-- **Graph Minors XVII, (11.5)** (page 194):
"For any separation $(A, B)$ of $G$,*
$$|D(A, B)| \le |V(A \cap B) - (S \cup \gamma(N(\Gamma)))|.$$" -/
theorem theorem_11_5_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {A B : Hypergraph α β} (hsep : G.IsSeparation A B) :
    (π.crossingCells A B).ncard ≤
      ((A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N)).ncard := by
  classical
  by_cases hD_ne : (π.crossingCells A B).Nonempty
  · obtain ⟨d₀, hd₀⟩ := hD_ne
    have hex : ∀ d : π.crossingCells A B,
        ∃ v : α, v ∈ (A ∩ B).vertexSet ∧
          v ∈ (π.cellGraph d.val).vertexSet \ (sys.S ∪ π.otherVertices d.val) :=
      fun d => theorem_11_4_proof h𝒯 π htrue hred hwarp hθ sys hsep d.property
    choose v_fn hv_spec using hex
    let f : Set π.S → α := fun d =>
      if hd : d ∈ π.crossingCells A B then v_fn ⟨d, hd⟩ else v_fn ⟨d₀, hd₀⟩
    have hf_maps : f '' π.crossingCells A B ⊆
        (A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N) := by
      rintro _ ⟨d, hd, rfl⟩
      dsimp only [f]
      rw [dite_eq_left hd]
      obtain ⟨hv_AB, hvc, hv_not⟩ := hv_spec ⟨d, hd⟩
      refine ⟨hv_AB, fun hmem => hv_not ?_⟩
      rcases hmem with hv_S | hv_γN
      · exact Or.inl hv_S
      · exact Or.inr (π.gammaImage_N_subset_otherVertices h𝒯 htrue hred hwarp hθ d hv_γN)
    have hf_inj : InjOn f (π.crossingCells A B) := by
      intro d₁ hd₁ d₂ hd₂ hEq
      dsimp only [f] at hEq
      rw [dite_eq_left hd₁, dite_eq_left hd₂] at hEq
      by_contra hne
      obtain ⟨_, _, hv₁_not⟩ := hv_spec ⟨d₁, hd₁⟩
      obtain ⟨_, hvc₂, _⟩ := hv_spec ⟨d₂, hd₂⟩
      exact hv₁_not (Or.inr ⟨d₂, hd₂.1.1, Ne.symm hne, hEq ▸ hvc₂⟩)
    have hfin_target : ((A ∩ B).vertexSet \ (sys.S ∪ π.gammaImage π.Γ.N)).Finite :=
      (G.vertexSet_finite.subset (inter_subset_left.trans hsep.left_le.vertexSet_subset)).subset
        sdiff_subset
    rw [← hf_inj.ncard_image]
    exact ncard_le_ncard hf_maps hfin_target
  · rw [not_nonempty_iff_eq_empty.mp hD_ne, ncard_empty]
    exact Nat.zero_le _

/-! ## 5. Bounding and Determining $|V(A \cap B)|$: (11.6) and (11.7) (Pages 194–196) -/

/-- Every vertex in the support of `(sys.SL Θ hΘ).circWalk i₀ u k` belongs to `sys.S`. -/
theorem Portrayal.SystemOfStandardLinkages.support_circWalk_subset_S
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (i₀ : Fin (π.Γ.N ∩ Θ).ncard)
    {u : α} (hu : u ∈ π.borderSet ((sys.E Θ hΘ).node i₀))
    {z : α} (hz : z ∈ ((sys.SL Θ hΘ).circWalk i₀ u (π.Γ.N ∩ Θ).ncard).support) :
    z ∈ sys.S := by
  obtain ⟨hcard, hbs₁_sub, _⟩ :=
    sys.borderSet_subset_cellSet h𝒯 π htrue hred hwarp hθ hΘ i₀
  rw [← ((sys.SL Θ hΘ).circWalk i₀ u (π.Γ.N ∩ Θ).ncard).cons_tail_support, List.mem_cons] at hz
  rcases hz with rfl | hz_tail
  · exact sys.cellSet_subset_S hΘ i₀ (hbs₁_sub hu)
  · rw [CuffStandardLinkages.mem_support_tail_circWalk_iff] at hz_tail
    rcases hz_tail with ⟨r, _, hzr⟩
    set idx := stepIdx (sys.E Θ hΘ).two_le i₀ r
    have hcur_bs : (sys.SL Θ hΘ).traceVertex i₀ u r ∈ π.borderSet ((sys.E Θ hΘ).node idx) :=
      (sys.SL Θ hΘ).traceVertex_mem_borderSet hcard i₀ hu r
    obtain ⟨j, _, _, _, hwalk_sup, _, _⟩ := (sys.SL Θ hΘ).step_spec_of_mem hcard idx hcur_bs
    have hz_j : z ∈ (((sys.SL Θ hΘ).L idx j).walk).support :=
      hwalk_sup ▸ List.mem_of_mem_tail hzr
    exact sys.cellSet_subset_S hΘ idx (mem_iUnion.mpr ⟨j, hz_j⟩)

/-- For every cell $c_0 \in C(\Gamma)$, $|V(\alpha(c_0) \cap \alpha(-c_0))| \le 2p + 2$. -/
theorem Portrayal.SystemOfStandardLinkages.ncard_inter_otherVertices_le
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    (sys : π.SystemOfStandardLinkages)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) :
    ((π.cellGraph c₀).vertexSet ∩ π.otherVertices c₀).ncard ≤ 2 * p + 2 := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have hp_pos : 1 ≤ p := π.one_le_warp.trans hwarp
  have hγ_le : (π.gammaImage (tilde c₀)).ncard ≤ (tilde c₀).ncard := by
    have hsub : π.gammaImage (tilde c₀) ⊆ π.nodeVertex '' tilde c₀ := by
      rintro _ ⟨n, ⟨hnt, _⟩, rfl⟩
      exact ⟨n, hnt, rfl⟩
    exact (ncard_le_ncard hsub ((π.Γ.finite_tilde_cell hc₀).image π.nodeVertex)).trans
      (ncard_image_le (π.Γ.finite_tilde_cell hc₀))
  by_cases hbd : (c₀ ∩ bd π.S).Nonempty
  · rcases hbd with ⟨x₀, hxc₀, hxbd⟩
    let Θ := connectedComponentIn (bd π.S) x₀
    have hΘ : Θ ∈ cuffs π.S := ⟨x₀, hxbd, rfl⟩
    have hc₀Θ : (c₀ ∩ Θ).Nonempty := ⟨x₀, hxc₀, mem_connectedComponentIn hxbd⟩
    have hc₀_range : c₀ ∈ Set.range (sys.E Θ hΘ).cell := by
      rw [(sys.E Θ hΘ).range_cell]; exact ⟨hc₀, hc₀Θ⟩
    rcases hc₀_range with ⟨i₀, hi₀_eq⟩
    have hk_pos : 0 < (π.Γ.N ∩ Θ).ncard := by have := (sys.E Θ hΘ).two_le; omega
    have hbd_props := sys.border_cell_properties h𝒯 π htrue hred hwarp hθ hΘ i₀
    obtain ⟨hcard, _, _⟩ :=
      sys.borderSet_subset_cellSet h𝒯 π htrue hred hwarp hθ hΘ i₀
    have hq_le_p : π.warpAt Θ ≤ p := (π.warpAt_le_warp hΘ).trans hwarp
    have hbs₁_le : (π.borderSet ((sys.E Θ hΘ).node i₀)).ncard ≤ p :=
      (hcard i₀).trans_le hq_le_p
    have hbs₂_le : (π.borderSet ((sys.E Θ hΘ).node (cyclicSucc hk_pos i₀))).ncard ≤ p :=
      (hcard (cyclicSucc hk_pos i₀)).trans_le hq_le_p
    have htc₀_le2 : (tilde ((sys.E Θ hΘ).cell i₀)).ncard ≤ 2 := by
      rw [(sys.E Θ hΘ).cell_tilde i₀]
      exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
    have hγ_le2 : (π.gammaImage (tilde ((sys.E Θ hΘ).cell i₀))).ncard ≤ 2 := by
      rw [hi₀_eq]; exact hγ_le.trans (hi₀_eq ▸ htc₀_le2)
    rw [← hi₀_eq, hbd_props.1]
    have h1 := ncard_union_le
      (π.borderSet ((sys.E Θ hΘ).node i₀) ∪
        π.borderSet ((sys.E Θ hΘ).node (cyclicSucc hk_pos i₀)))
      (π.gammaImage (tilde ((sys.E Θ hΘ).cell i₀)))
    have h2 := ncard_union_le
      (π.borderSet ((sys.E Θ hΘ).node i₀))
      (π.borderSet ((sys.E Θ hΘ).node (cyclicSucc hk_pos i₀)))
    omega
  · have hint_props := sys.internal_cell_properties h𝒯 π htrue hred hwarp hθ hc₀ hbd
    rw [hint_props.1]
    have htc₀_le3 : (tilde c₀).ncard ≤ 3 := π.Γ.ncard_tilde_cell_le hc₀
    omega

end PaperLib.GraphMinor.GM17
end
