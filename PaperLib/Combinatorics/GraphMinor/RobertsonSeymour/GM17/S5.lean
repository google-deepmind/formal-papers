/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscUnion
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscsInSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM17
open Set Topology Metric PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM10
    PaperLib.GraphMinor.Hypergraph
local notation "𝕀" => unitInterval
universe u v

@[nolint unusedArguments] private lemma Painting.border_cell_subset_bd {S : Type}
    [TopologicalSpace S] [T2Space S]
    (Γ : Painting S) {c : Set S} (hc : c ∈ Γ.C) (hbd : (c ∩ bd S).Nonempty) :
    tilde c ⊆ bd S := by
  obtain ⟨u, v, _, htilde, _, _, hu, hv⟩ := Γ.border_cell_exists_ends hc hbd
  intro n hn
  rw [htilde] at hn
  rcases hn with rfl | rfl
  · exact hu.2
  · exact hv.2

@[simp]
theorem Portrayal.cellsUnion_empty_vertexSet {α : Type u} {β : Type v} {G : Hypergraph α β}
    (π : Portrayal G) : (π.cellsUnion ∅).vertexSet = ∅ := by
  ext v
  simp [Portrayal.cellsUnion]

@[simp]
theorem Portrayal.cellsUnion_empty_edgeSet {α : Type u} {β : Type v} {G : Hypergraph α β}
    (π : Portrayal G) : (π.cellsUnion ∅).edgeSet = ∅ := by
  ext e
  simp [Portrayal.cellsUnion]

theorem Portrayal.isSmallWrt_cellsUnion_empty {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ : ℕ}
    (π : Portrayal G) (hTangle : IsTangle G θ 𝒯) (hθ : 1 ≤ θ) :
    IsSmallWrt 𝒯 (π.cellsUnion ∅) := by
  have hcov : (∅ : Set (Set π.S)) ∪ π.Γ.C = π.Γ.C := empty_union _
  have hdisj : Disjoint (∅ : Set (Set π.S)) π.Γ.C := Set.empty_disjoint _
  have hsep : G.IsSeparation (π.cellsUnion ∅) (π.cellsUnion π.Γ.C) :=
    π.isSeparation_cellsUnion hcov hdisj
  have hord : separationOrder (π.cellsUnion ∅) (π.cellsUnion π.Γ.C) < θ := by
    unfold separationOrder
    have hinter : (π.cellsUnion ∅ ∩ π.cellsUnion π.Γ.C).vertexSet = ∅ := by
      rw [inter_vertexSet, π.cellsUnion_empty_vertexSet, empty_inter]
    rw [hinter, ncard_empty]
    exact hθ
  rcases hTangle.axiom1 hsep hord with h1 | h2
  · exact ⟨π.cellsUnion π.Γ.C, h1⟩
  · exfalso
    have hV : (π.cellsUnion π.Γ.C).vertexSet = G.vertexSet :=
      congrArg Hypergraph.vertexSet π.cellsUnion_C
    exact hTangle.axiom3 h2 hV

/-- Unified portrayal construction for the proofs of (5.3) and (5.4) (pages 172–173):
given a $\mathcal{T}$-central portrayal $\pi$ of $G$, a normal cut along $F$ with
$F \cap \operatorname{dom}(\gamma) = \emptyset$ and $\beta = \emptyset$ on
$F \cap N(\Gamma) \cap \operatorname{bd}(\Sigma)$ partitioning $C(\Gamma)$ into $I_{\text{keep}}$
and $I_{\text{absorb}} = C(\Gamma) \setminus I_{\text{keep}}$ such that $\alpha(I_{\text{absorb}})$
is small relative to $\mathcal{T}$, if the cut side $I_{\text{keep}}$ yields a simpler surface
$S'$ with a painting $\Gamma'$ satisfying `IsCutSidePainting`, then there is a $\mathcal{T}$-central
portrayal $\pi'$ of $G$ on $S'$ that is simpler than $\pi$. -/
@[nolint unusedArguments] theorem Portrayal.exists_simpler_of_isCutSidePainting
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ : ℕ}
    (hTangle : IsTangle G θ 𝒯) (hθ : 1 ≤ θ)
    (π : Portrayal G) [CompactSpace π.S] [T2Space π.S] (hT : π.IsCentral 𝒯)
    {F : Set π.S} (hFγ : F ∩ π.domγ = ∅)
    (hβF : ∀ n ∈ F ∩ (π.Γ.N ∩ bd π.S), π.borderSet n = ∅)
    {I_keep I_absorb : Set (Set π.S)}
    (hI_keep : I_keep ⊆ π.Γ.C) (hI_absorb : I_absorb = π.Γ.C \ I_keep)
    (hsep : ∀ c₁ ∈ I_keep, ∀ c₂ ∈ I_absorb, tilde c₁ ∩ tilde c₂ ⊆ F)
    (hsmall : IsSmallWrt 𝒯 (π.cellsUnion I_absorb))
    {S' : Type} [tS' : TopologicalSpace S'] [CompactSpace S'] [T2Space S']
        [connS' : ConnectedSpace S']
    (hsS' : IsSurface S') (hsimpS' : IsSimplerThan S' π.S)
    {ι : π.S → S'} {Γ' : Painting S'}
    (hcut : IsCutSidePainting π.S π.Γ F I_keep S' ι Γ') :
    ∃ π' : Portrayal G, π'.IsCentral 𝒯 ∧ π'.IsSimpler π := by
  classical
  have : ConnectedSpace π.S := π.connected
  have hI_absorb_sub : I_absorb ⊆ π.Γ.C := hI_absorb ▸ sdiff_subset
  have ⟨hsep_G, hV_disj⟩ :=
    π.isSeparation_order_zero_of_normal_cut hFγ hβF hI_keep hI_absorb hsep
  let N₁ : Set π.S := {n ∈ π.Γ.N \ F | ∃ c ∈ I_keep, n ∈ tilde c}
  have hcell_eq : ∀ {c₁ c₂ : Set π.S}, ι '' c₁ = ι '' c₂ → c₁ = c₂ :=
    fun h => hcut.inj.image_injective h
  let d₀ : Set S' := hcut.cells_nonempty.some
  have hd₀_mem : d₀ ∈ Γ'.C := hcut.cells_nonempty.some_mem
  let baseGraph : Set S' → Hypergraph α β := fun d =>
    if h : ∃ c ∈ I_keep, d = ι '' c then π.cellGraph h.choose else π.cellsUnion ∅
  have hbase_eq : ∀ c ∈ I_keep, baseGraph (ι '' c) = π.cellGraph c := by
    intro c hc
    have hex : ∃ c₀ ∈ I_keep, ι '' c = ι '' c₀ := ⟨c, hc, rfl⟩
    dsimp [baseGraph]
    rw [dite_eq_left hex]
    exact congrArg π.cellGraph (hcell_eq hex.choose_spec.2).symm
  have hbase_bot : ∀ d, d ∉ (fun c => ι '' c) '' I_keep → baseGraph d = π.cellsUnion ∅ := by
    intro d hd
    have hnot : ¬ ∃ c ∈ I_keep, d = ι '' c := fun ⟨c, hc, hEq⟩ => hd ⟨c, hc, hEq.symm⟩
    dsimp [baseGraph]
    rw [dite_eq_right hnot]
  have hbase_le : ∀ d, baseGraph d ≤ G := by
    intro d
    by_cases hd : ∃ c ∈ I_keep, d = ι '' c
    · obtain ⟨c, hc, rfl⟩ := hd
      rw [hbase_eq c hc]
      exact π.cellGraph_le c (hI_keep hc)
    · rw [hbase_bot d (fun ⟨c, hc, hEq⟩ => hd ⟨c, hc, hEq.symm⟩)]
      exact π.cellsUnion_le ∅
  have hbase_sub_keep : ∀ d, (baseGraph d).vertexSet ⊆ (π.cellsUnion I_keep).vertexSet := by
    intro d v hv
    by_cases hd : ∃ c ∈ I_keep, d = ι '' c
    · obtain ⟨c, hc, rfl⟩ := hd
      rw [hbase_eq c hc] at hv
      exact (π.cellGraph_le_cellsUnion hc (hI_keep hc)).vertexSet_subset hv
    · rw [hbase_bot d (fun ⟨c, hc, hEq⟩ => hd ⟨c, hc, hEq.symm⟩),
        π.cellsUnion_empty_vertexSet] at hv
      exact hv.elim
  let α' : Set S' → Hypergraph α β := fun d =>
    if d = d₀ then baseGraph d ∪ π.cellsUnion I_absorb else baseGraph d
  have hle_α' : ∀ d, baseGraph d ≤ α' d := by
    intro d
    dsimp [α']
    split_ifs
    · exact le_union_left (hbase_le d) (π.cellsUnion_le I_absorb)
    · exact le_rfl
  let β' : S' → Set α := fun x =>
    if h : ∃ n ∈ N₁, x = ι n then π.borderSet h.choose else ∅
  have hβ'_eq : ∀ n ∈ N₁, β' (ι n) = π.borderSet n := by
    intro n hn
    have hex : ∃ m ∈ N₁, ι n = ι m := ⟨n, hn, rfl⟩
    dsimp [β']
    rw [dite_eq_left hex]
    exact congrArg π.borderSet (hcut.inj hex.choose_spec.2).symm
  have hβ'_empty : ∀ x ∉ ι '' N₁, β' x = ∅ := by
    intro x hx
    have hnot : ¬ ∃ n ∈ N₁, x = ι n := fun ⟨n, hn, hEq⟩ => hx ⟨n, hn, hEq.symm⟩
    dsimp [β']
    rw [dite_eq_right hnot]
  let γ' : S' → α := fun x =>
    if h : ∃ n, x = ι n then π.nodeVertex h.choose
    else π.nodeVertex (Classical.arbitrary π.S)
  have hγ'_eq : ∀ n : π.S, γ' (ι n) = π.nodeVertex n := by
    intro n
    have hex : ∃ m, ι n = ι m := ⟨n, rfl⟩
    dsimp [γ']
    rw [dite_eq_left hex]
    exact congrArg π.nodeVertex (hcut.inj hex.choose_spec).symm
  have hbp_F : ∀ n ∈ F ∩ (π.Γ.N ∩ bd π.S),
      ∀ v, ¬ (v ∈ π.borderSet n ∨ (n ∈ π.domγ ∧ v = π.nodeVertex n)) := by
    rintro n ⟨hnF, hnN, hnbd⟩ v (hvn | ⟨hnγ, _⟩)
    · rw [hβF n ⟨hnF, hnN, hnbd⟩] at hvn
      exact hvn
    · exact eq_empty_iff_forall_notMem.mp hFγ n ⟨hnF, hnγ⟩
  have hbp_sep_Θ : ∀ {Θ : Set π.S}, Θ ∈ cuffs π.S →
      ∀ {n₁ n₂ a b : π.S}, n₁ ∈ π.Γ.N ∩ Θ → n₂ ∈ π.Γ.N ∩ Θ →
      a ∈ F ∩ (π.Γ.N ∩ Θ) → b ∈ F ∩ (π.Γ.N ∩ Θ) →
      GM19.InOrderOn Θ n₁ a n₂ b →
      ∀ v, (v ∈ π.borderSet n₁ ∨ (n₁ ∈ π.domγ ∧ v = π.nodeVertex n₁)) →
        (v ∈ π.borderSet n₂ ∨ (n₂ ∈ π.domγ ∧ v = π.nodeVertex n₂)) → False := by
    intro Θ hΘ n₁ n₂ a b hn₁ hn₂ ha hb hord v hv₁ hv₂
    have hΘ_bd : Θ ⊆ bd π.S := by
      rcases hΘ with ⟨x₀, _, rfl⟩
      exact connectedComponentIn_subset (bd π.S) x₀
    rcases π.p7 Θ hΘ n₁ hn₁ a ha.2 n₂ hn₂ b hb.2 hord v hv₁ hv₂ with hva | hvb
    · exact hbp_F a ⟨ha.1, ha.2.1, hΘ_bd ha.2.2⟩ v hva
    · exact hbp_F b ⟨hb.1, hb.2.1, hΘ_bd hb.2.2⟩ v hvb
  have hbp_same_cuff : ∀ {n₁ n₂ : π.S} {Θ : Set π.S}, Θ ∈ cuffs π.S →
      n₁ ∈ π.Γ.N ∩ Θ → n₂ ∈ π.Γ.N →
      ∀ v, (v ∈ π.borderSet n₁ ∨ (n₁ ∈ π.domγ ∧ v = π.nodeVertex n₁)) →
        ((n₂ ∈ bd π.S ∧ v ∈ π.borderSet n₂) ∨ (n₂ ∈ π.domγ ∧ v = π.nodeVertex n₂)) →
        n₂ ∈ Θ := by
    intro n₁ n₂ Θ hΘ hn₁ hn₂N v hv₁ hv₂
    by_contra hn₂Θ
    rcases hv₁ with hv₁β | ⟨hn₁γ, rfl⟩
    · rcases hv₂ with ⟨hn₂bd, hv₂β⟩ | ⟨hn₂γ, rfl⟩
      · obtain ⟨Θ₂, hΘ₂, hn₂Θ₂⟩ := exists_cuff_of_mem_bd hn₂bd
        have hne : Θ ≠ Θ₂ := fun hEq => hn₂Θ (hEq ▸ hn₂Θ₂)
        exact (π.p4_disjoint Θ hΘ Θ₂ hΘ₂ hne n₁ hn₁ n₂ ⟨hn₂N, hn₂Θ₂⟩).le_bot ⟨hv₁β, hv₂β⟩
      · exact π.p4_notMem Θ hΘ n₁ hn₁ n₂ hn₂γ hn₂Θ hv₁β
    · rcases hv₂ with ⟨hn₂bd, hv₂β⟩ | ⟨hn₂γ, hEq⟩
      · obtain ⟨Θ₂, hΘ₂, hn₂Θ₂⟩ := exists_cuff_of_mem_bd hn₂bd
        have hn₁_not_Θ₂ : n₁ ∉ Θ₂ := by
          intro hn₁Θ₂
          have hEqΘ : Θ = Θ₂ := by
            rcases hΘ with ⟨x₁, _, rfl⟩
            rcases hΘ₂ with ⟨x₂, _, rfl⟩
            exact (connectedComponentIn_eq hn₁.2).trans (connectedComponentIn_eq hn₁Θ₂).symm
          exact hn₂Θ (hEqΘ ▸ hn₂Θ₂)
        exact π.p4_notMem Θ₂ hΘ₂ n₂ ⟨hn₂N, hn₂Θ₂⟩ n₁ hn₁γ hn₁_not_Θ₂ hv₂β
      · rw [← π.nodeVertex_injOn hn₁γ hn₂γ hEq] at hn₂Θ
        exact hn₂Θ hn₁.2
  let π' : Portrayal G :=
    { S := S'
      top := tS'
      isSurface := hsS'
      connected := connS'
      Γ := Γ'
      cellGraph := α'
      borderSet := β'
      domγ := ι '' (N₁ ∩ π.domγ)
      nodeVertex := γ'
      cellGraph_le := by
        intro d _
        dsimp [α']
        split_ifs
        · exact union_le (hbase_le d) (π.cellsUnion_le I_absorb)
        · exact hbase_le d
      borderSet_subset := by
        intro x ⟨_, hxbd⟩
        by_cases hxN₁ : x ∈ ι '' N₁
        · obtain ⟨n, hn, rfl⟩ := hxN₁
          rw [hβ'_eq n hn]
          exact π.borderSet_subset n ⟨hn.1.1, (hcut.bd_node_iff n hn).mp hxbd⟩
        · rw [hβ'_empty x hxN₁]
          exact empty_subset _
      domγ_subset := by
        refine Subset.trans (image_mono inter_subset_left) hcut.nodes_sub
      nodeVertex_mem := by
        rintro _ ⟨n, ⟨_, hnγ⟩, rfl⟩
        rw [hγ'_eq n]
        exact π.nodeVertex_mem n hnγ
      nodeVertex_injOn := by
        rintro _ ⟨n₁, ⟨_, hn₁γ⟩, rfl⟩ _ ⟨n₂, ⟨_, hn₂γ⟩, rfl⟩ hEq
        rw [hγ'_eq n₁, hγ'_eq n₂] at hEq
        rw [π.nodeVertex_injOn hn₁γ hn₂γ hEq]
      p1_vertex := by
        intro v hv
        obtain ⟨c, hc, hvc⟩ := π.p1_vertex v hv
        by_cases hc_keep : c ∈ I_keep
        · refine ⟨ι '' c, hcut.cells_sub (mem_image_of_mem _ hc_keep), ?_⟩
          exact (hle_α' (ι '' c)).vertexSet_subset (by rwa [hbase_eq c hc_keep])
        · have hc_abs : c ∈ I_absorb := by
            rw [hI_absorb]
            exact ⟨hc, hc_keep⟩
          refine ⟨d₀, hd₀_mem, ?_⟩
          dsimp [α']
          rw [ite_eq_left rfl]
          exact Or.inr ((π.cellGraph_le_cellsUnion hc_abs hc).vertexSet_subset hvc)
      p1_edge := by
        intro e he
        obtain ⟨c, hc, hec⟩ := π.p1_edge e he
        by_cases hc_keep : c ∈ I_keep
        · refine ⟨ι '' c, hcut.cells_sub (mem_image_of_mem _ hc_keep), ?_⟩
          exact (hle_α' (ι '' c)).edgeSet_subset (by rwa [hbase_eq c hc_keep])
        · have hc_abs : c ∈ I_absorb := by
            rw [hI_absorb]
            exact ⟨hc, hc_keep⟩
          refine ⟨d₀, hd₀_mem, ?_⟩
          dsimp [α']
          rw [ite_eq_left rfl]
          exact Or.inr ((π.cellGraph_le_cellsUnion hc_abs hc).edgeSet_subset hec)
      p1_disjoint := by
        have hbase_disj_abs : ∀ d, Disjoint (baseGraph d).edgeSet (π.cellsUnion I_absorb).edgeSet :=
            by
          intro d
          by_cases hd : ∃ c ∈ I_keep, d = ι '' c
          · obtain ⟨c, hc, rfl⟩ := hd
            rw [hbase_eq c hc, disjoint_left]
            intro e hec he_abs
            rw [Portrayal.cellsUnion, mem_iUnion₂] at he_abs
            obtain ⟨c₂, ⟨hc₂, hc₂C⟩, hec₂⟩ := he_abs
            have hne : c ≠ c₂ := by
              rintro rfl
              rw [hI_absorb] at hc₂
              exact hc₂.2 hc
            exact (π.p1_disjoint c (hI_keep hc) c₂ hc₂C hne).le_bot ⟨hec, hec₂⟩
          · rw [hbase_bot d (fun ⟨c, hc, hEq⟩ => hd ⟨c, hc, hEq.symm⟩),
              π.cellsUnion_empty_edgeSet]
            exact Set.empty_disjoint _
        have hbase_disj : ∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (baseGraph d₁).edgeSet
            (baseGraph d₂).edgeSet := by
          intro d₁ d₂ hne
          by_cases hd₁ : ∃ c₁ ∈ I_keep, d₁ = ι '' c₁
          · by_cases hd₂ : ∃ c₂ ∈ I_keep, d₂ = ι '' c₂
            · obtain ⟨c₁, hc₁, rfl⟩ := hd₁
              obtain ⟨c₂, hc₂, rfl⟩ := hd₂
              rw [hbase_eq c₁ hc₁, hbase_eq c₂ hc₂]
              exact π.p1_disjoint c₁ (hI_keep hc₁) c₂ (hI_keep hc₂)
                (fun h => hne (congrArg _ h))
            · rw [hbase_bot d₂ (fun ⟨c, hc, hEq⟩ => hd₂ ⟨c, hc, hEq.symm⟩),
                π.cellsUnion_empty_edgeSet]
              exact Set.disjoint_empty _
          · rw [hbase_bot d₁ (fun ⟨c, hc, hEq⟩ => hd₁ ⟨c, hc, hEq.symm⟩),
              π.cellsUnion_empty_edgeSet]
            exact Set.empty_disjoint _
        intro d₁ _ d₂ _ hne
        dsimp [α']
        by_cases hd₁ : d₁ = d₀
        · have hd₂ : d₂ ≠ d₀ := fun h => hne (hd₁.trans h.symm)
          rw [ite_eq_left hd₁, ite_eq_right hd₂, union_edgeSet]
          exact (hbase_disj d₁ d₂ hne).union_left (hbase_disj_abs d₂).symm
        · rw [ite_eq_right hd₁]
          split_ifs with hd₂
          · rw [union_edgeSet]
            exact (hbase_disj d₁ d₂ hne).union_right (hbase_disj_abs d₁)
          · exact hbase_disj d₁ d₂ hne
      p2 := by
        rintro d hd _ ⟨hx_tilde, ⟨n, ⟨hnN₁, hnγ⟩, rfl⟩⟩
        have hd_mem : d ∈ (fun c => ι '' c) '' I_keep := by
          by_contra hd_not
          exact (hcut.new_cell_disjoint d hd hd_not).le_bot ⟨hx_tilde, mem_image_of_mem ι hnN₁⟩
        obtain ⟨c, hc, rfl⟩ := hd_mem
        replace hx_tilde := (hcut.tilde_image c hc n hnN₁.1.2).mp hx_tilde
        rw [hγ'_eq n]
        exact (hle_α' (ι '' c)).vertexSet_subset
          (by rw [hbase_eq c hc]; exact π.p2 c (hI_keep hc) n ⟨hx_tilde, hnγ⟩)
      p3_notMem := by
        rintro _ ⟨⟨n, ⟨hnN₁, hnγ⟩, rfl⟩, hxbd⟩
        rw [hγ'_eq n, hβ'_eq n hnN₁]
        exact π.p3_notMem n ⟨hnγ, (hcut.bd_node_iff n hnN₁).mp hxbd⟩
      p3_subset := by
        intro d hd hdbd x hx_tilde
        by_cases hxN₁ : x ∈ ι '' N₁
        · obtain ⟨n, hnN₁, rfl⟩ := hxN₁
          have hd_mem : d ∈ (fun c => ι '' c) '' I_keep := by
            by_contra hd_not
            exact (hcut.new_cell_disjoint d hd hd_not).le_bot ⟨hx_tilde, mem_image_of_mem ι hnN₁⟩
          obtain ⟨c, hc, rfl⟩ := hd_mem
          replace hx_tilde := (hcut.tilde_image c hc n hnN₁.1.2).mp hx_tilde
          rw [hβ'_eq n hnN₁]
          refine Subset.trans ?_ (hle_α' (ι '' c)).vertexSet_subset
          rw [hbase_eq c hc]
          exact π.p3_subset c (hI_keep hc) ((hcut.bd_cell_iff c hc).mp hdbd) n hx_tilde
        · rw [hβ'_empty x hxN₁]
          exact empty_subset _
      p4_disjoint := by
        intro Φ₁ hΦ₁ Φ₂ hΦ₂ hne x₁ hx₁ x₂ hx₂
        by_cases hx₁N₁ : x₁ ∈ ι '' N₁
        · by_cases hx₂N₁ : x₂ ∈ ι '' N₁
          · obtain ⟨n₁, hn₁, rfl⟩ := hx₁N₁
            obtain ⟨n₂, hn₂, rfl⟩ := hx₂N₁
            rw [hβ'_eq n₁ hn₁, hβ'_eq n₂ hn₂]
            have hx₂_not_Φ₁ : ι n₂ ∉ Φ₁ := by
              intro hmem
              have hEq : Φ₁ = Φ₂ := by
                rcases hΦ₁ with ⟨z₁, _, rfl⟩
                rcases hΦ₂ with ⟨z₂, _, rfl⟩
                exact (connectedComponentIn_eq hmem).trans (connectedComponentIn_eq hx₂.2).symm
              exact hne hEq
            obtain ⟨Θ, hΘ, hn₁Θ, hn₂_cases⟩ := hcut.cuff_sep Φ₁ hΦ₁ n₁ hn₁ hx₁.2 n₂ hn₂ hx₂_not_Φ₁
            have hΦ₂_bd : Φ₂ ⊆ bd S' := by
              rcases hΦ₂ with ⟨z₂, _, rfl⟩
              exact connectedComponentIn_subset (bd S') z₂
            have hn₂_bd : n₂ ∈ bd π.S := (hcut.bd_node_iff n₂ hn₂).mp (hΦ₂_bd hx₂.2)
            rw [disjoint_left]
            intro v hv₁ hv₂
            rcases hn₂_cases with hn₂_not_Θ | ⟨hn₂Θ, a, ha, b, hb, hord⟩
            · exact hn₂_not_Θ (hbp_same_cuff hΘ ⟨hn₁.1.1, hn₁Θ⟩ hn₂.1.1 v
                (Or.inl hv₁) (Or.inl ⟨hn₂_bd, hv₂⟩))
            · exact hbp_sep_Θ hΘ ⟨hn₁.1.1, hn₁Θ⟩ ⟨hn₂.1.1, hn₂Θ⟩ ha hb hord v
                (Or.inl hv₁) (Or.inl hv₂)
          · rw [hβ'_empty x₂ hx₂N₁]
            exact Set.disjoint_empty _
        · rw [hβ'_empty x₁ hx₁N₁]
          exact Set.empty_disjoint _
      p4_notMem := by
        rintro Φ hΦ x₁ hx₁ _ ⟨n₂, ⟨hn₂, hn₂γ⟩, rfl⟩ hx₂_not_Φ hv₁
        by_cases hx₁N₁ : x₁ ∈ ι '' N₁
        · obtain ⟨n₁, hn₁, rfl⟩ := hx₁N₁
          rw [hγ'_eq n₂, hβ'_eq n₁ hn₁] at hv₁
          obtain ⟨Θ, hΘ, hn₁Θ, hn₂_cases⟩ := hcut.cuff_sep Φ hΦ n₁ hn₁ hx₁.2 n₂ hn₂ hx₂_not_Φ
          rcases hn₂_cases with hn₂_not_Θ | ⟨hn₂Θ, a, ha, b, hb, hord⟩
          · exact hn₂_not_Θ (hbp_same_cuff hΘ ⟨hn₁.1.1, hn₁Θ⟩ hn₂.1.1 (π.nodeVertex n₂)
              (Or.inl hv₁) (Or.inr ⟨hn₂γ, rfl⟩))
          · exact hbp_sep_Θ hΘ ⟨hn₁.1.1, hn₁Θ⟩ ⟨hn₂.1.1, hn₂Θ⟩ ha hb hord (π.nodeVertex n₂)
              (Or.inl hv₁) (Or.inr ⟨hn₂γ, rfl⟩)
        · rw [hβ'_empty x₁ hx₁N₁] at hv₁
          exact hv₁
      p5 := by
        intro d hd hdbd v hv ⟨d₂, _, hd₂_ne, hv₂⟩
        have hv_not_abs : v ∉ (π.cellsUnion I_absorb).vertexSet := by
          intro hv_abs
          have hv_keep : v ∈ (π.cellsUnion I_keep).vertexSet := by
            by_cases hd_eq : d = d₀
            · have hd₂_ne_d₀ : d₂ ≠ d₀ := fun h => hd₂_ne (h.trans hd_eq.symm)
              dsimp [α'] at hv₂
              rw [ite_eq_right hd₂_ne_d₀] at hv₂
              exact hbase_sub_keep d₂ hv₂
            · dsimp [α'] at hv
              rw [ite_eq_right hd_eq] at hv
              exact hbase_sub_keep d hv
          exact eq_empty_iff_forall_notMem.mp hV_disj v ⟨hv_keep, hv_abs⟩
        have hv_base : v ∈ (baseGraph d).vertexSet := by
          dsimp [α'] at hv
          split_ifs at hv with h
          · exact hv.resolve_right hv_not_abs
          · exact hv
        have hv₂_base : v ∈ (baseGraph d₂).vertexSet := by
          dsimp [α'] at hv₂
          split_ifs at hv₂ with h
          · exact hv₂.resolve_right hv_not_abs
          · exact hv₂
        have hd_mem : d ∈ (fun c => ι '' c) '' I_keep := by
          by_contra hd_not
          rw [hbase_bot d hd_not, π.cellsUnion_empty_vertexSet] at hv_base
          exact hv_base
        have hd₂_mem : d₂ ∈ (fun c => ι '' c) '' I_keep := by
          by_contra hd₂_not
          rw [hbase_bot d₂ hd₂_not, π.cellsUnion_empty_vertexSet] at hv₂_base
          exact hv₂_base
        obtain ⟨c, hc, rfl⟩ := hd_mem
        obtain ⟨c₂, hc₂, rfl⟩ := hd₂_mem
        rw [hbase_eq c hc] at hv_base
        rw [hbase_eq c₂ hc₂] at hv₂_base
        have hc_bd : ¬ (c ∩ bd π.S).Nonempty := mt (hcut.bd_cell_iff c hc).mpr hdbd
        have hc₂_ne : c₂ ≠ c := fun h => hd₂_ne (congrArg _ h)
        obtain ⟨n, ⟨hn_tilde, hnγ⟩, rfl⟩ :=
          π.p5 c (hI_keep hc) hc_bd v hv_base ⟨c₂, hI_keep hc₂, hc₂_ne, hv₂_base⟩
        have hnF : n ∉ F := fun h => eq_empty_iff_forall_notMem.mp hFγ n ⟨h, hnγ⟩
        have hnN₁ : n ∈ N₁ := ⟨⟨π.Γ.tilde_subset_N (hI_keep hc) hn_tilde, hnF⟩, c, hc, hn_tilde⟩
        exact ⟨ι n, ⟨(hcut.tilde_image c hc n hnF).mpr hn_tilde, mem_image_of_mem ι ⟨hnN₁, hnγ⟩⟩,
            hγ'_eq n⟩
      p6 := by
        intro d hd hdbd v hv ⟨d₂, _, hd₂_ne, hv₂⟩
        have hv_not_abs : v ∉ (π.cellsUnion I_absorb).vertexSet := by
          intro hv_abs
          have hv_keep : v ∈ (π.cellsUnion I_keep).vertexSet := by
            by_cases hd_eq : d = d₀
            · have hd₂_ne_d₀ : d₂ ≠ d₀ := fun h => hd₂_ne (h.trans hd_eq.symm)
              dsimp [α'] at hv₂
              rw [ite_eq_right hd₂_ne_d₀] at hv₂
              exact hbase_sub_keep d₂ hv₂
            · dsimp [α'] at hv
              rw [ite_eq_right hd_eq] at hv
              exact hbase_sub_keep d hv
          exact eq_empty_iff_forall_notMem.mp hV_disj v ⟨hv_keep, hv_abs⟩
        have hv_base : v ∈ (baseGraph d).vertexSet := by
          dsimp [α'] at hv
          split_ifs at hv with h
          · exact hv.resolve_right hv_not_abs
          · exact hv
        have hv₂_base : v ∈ (baseGraph d₂).vertexSet := by
          dsimp [α'] at hv₂
          split_ifs at hv₂ with h
          · exact hv₂.resolve_right hv_not_abs
          · exact hv₂
        have hd_mem : d ∈ (fun c => ι '' c) '' I_keep := by
          by_contra hd_not
          rw [hbase_bot d hd_not, π.cellsUnion_empty_vertexSet] at hv_base
          exact hv_base
        have hd₂_mem : d₂ ∈ (fun c => ι '' c) '' I_keep := by
          by_contra hd₂_not
          rw [hbase_bot d₂ hd₂_not, π.cellsUnion_empty_vertexSet] at hv₂_base
          exact hv₂_base
        obtain ⟨c, hc, rfl⟩ := hd_mem
        obtain ⟨c₂, hc₂, rfl⟩ := hd₂_mem
        rw [hbase_eq c hc] at hv_base
        rw [hbase_eq c₂ hc₂] at hv₂_base
        have hc_bd : (c ∩ bd π.S).Nonempty := (hcut.bd_cell_iff c hc).mp hdbd
        have hc₂_ne : c₂ ≠ c := fun h => hd₂_ne (congrArg _ h)
        obtain ⟨n, hn_tilde, hvn⟩ :=
          π.p6 c (hI_keep hc) hc_bd v hv_base ⟨c₂, hI_keep hc₂, hc₂_ne, hv₂_base⟩
        have hn_bd : n ∈ π.Γ.N ∩ bd π.S :=
          ⟨π.Γ.tilde_subset_N (hI_keep hc) hn_tilde,
            π.Γ.border_cell_subset_bd (hI_keep hc) hc_bd hn_tilde⟩
        have hnF : n ∉ F := fun h => hbp_F n ⟨h, hn_bd⟩ v hvn
        have hnN₁ : n ∈ N₁ := ⟨⟨hn_bd.1, hnF⟩, c, hc, hn_tilde⟩
        refine ⟨ι n, (hcut.tilde_image c hc n hnF).mpr hn_tilde, ?_⟩
        rw [hβ'_eq n hnN₁, hγ'_eq n, hcut.inj.mem_set_image]
        rcases hvn with hvn | ⟨hnγ, rfl⟩
        · exact Or.inl hvn
        · exact Or.inr ⟨⟨hnN₁, hnγ⟩, rfl⟩
      p7 := by
        intro Φ hΦ x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hord v hv₁ hv₃
        have hx₁N₁ : ∃ n₁ ∈ N₁, x₁ = ι n₁ ∧
            (v ∈ π.borderSet n₁ ∨ (n₁ ∈ π.domγ ∧ v = π.nodeVertex n₁)) := by
          by_cases h : x₁ ∈ ι '' N₁
          · obtain ⟨n₁, hn₁, rfl⟩ := h
            rw [hβ'_eq n₁ hn₁, hγ'_eq n₁, hcut.inj.mem_set_image] at hv₁
            exact ⟨n₁, hn₁, rfl, hv₁.imp_right fun ⟨⟨_, hn₁γ⟩, hEq⟩ => ⟨hn₁γ, hEq⟩⟩
          · rw [hβ'_empty x₁ h] at hv₁
            rcases hv₁ with hv₁ | ⟨⟨n₁, ⟨hn₁, _⟩, rfl⟩, _⟩
            · exact hv₁.elim
            · exact (h ⟨n₁, hn₁, rfl⟩).elim
        have hx₃N₁ : ∃ n₃ ∈ N₁, x₃ = ι n₃ ∧
            (v ∈ π.borderSet n₃ ∨ (n₃ ∈ π.domγ ∧ v = π.nodeVertex n₃)) := by
          by_cases h : x₃ ∈ ι '' N₁
          · obtain ⟨n₃, hn₃, rfl⟩ := h
            rw [hβ'_eq n₃ hn₃, hγ'_eq n₃, hcut.inj.mem_set_image] at hv₃
            exact ⟨n₃, hn₃, rfl, hv₃.imp_right fun ⟨⟨_, hn₃γ⟩, hEq⟩ => ⟨hn₃γ, hEq⟩⟩
          · rw [hβ'_empty x₃ h] at hv₃
            rcases hv₃ with hv₃ | ⟨⟨n₃, ⟨hn₃, _⟩, rfl⟩, _⟩
            · exact hv₃.elim
            · exact (h ⟨n₃, hn₃, rfl⟩).elim
        obtain ⟨n₁, hn₁, hx₁_eq, hvn₁⟩ := hx₁N₁
        obtain ⟨n₃, hn₃, hx₃_eq, hvn₃⟩ := hx₃N₁
        have hΦ_bd : Φ ⊆ bd S' := by
          rcases hΦ with ⟨z₀, _, rfl⟩
          exact connectedComponentIn_subset (bd S') z₀
        have hn₁_bd : n₁ ∈ bd π.S := (hcut.bd_node_iff n₁ hn₁).mp (hx₁_eq ▸ hΦ_bd hx₁.2)
        have hn₃_bd : n₃ ∈ bd π.S := (hcut.bd_node_iff n₃ hn₃).mp (hx₃_eq ▸ hΦ_bd hx₃.2)
        obtain ⟨Θ, hΘ, hn₁Θ⟩ := exists_cuff_of_mem_bd hn₁_bd
        have hn₃Θ : n₃ ∈ Θ :=
          hbp_same_cuff hΘ ⟨hn₁.1.1, hn₁Θ⟩ hn₃.1.1 v hvn₁
            (hvn₃.imp_left fun h => ⟨hn₃_bd, h⟩)
        rcases hcut.cuff_order Φ hΦ x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hord
            n₁ hn₁ hx₁_eq n₃ hn₃ hx₃_eq Θ hΘ hn₁Θ hn₃Θ with
          ⟨a, ha, b, hb, hordΘ⟩ |
          ⟨n₂, ⟨hn₂N₁, hn₂Θ⟩, hx₂_eq, b, hb, hordΘ⟩ |
          ⟨n₄, ⟨hn₄N₁, hn₄Θ⟩, hx₄_eq, a, ha, hordΘ⟩
        · exact (hbp_sep_Θ hΘ ⟨hn₁.1.1, hn₁Θ⟩ ⟨hn₃.1.1, hn₃Θ⟩ ha hb hordΘ v hvn₁ hvn₃).elim
        · have hb_mem : b ∈ π.Γ.N ∩ Θ := by
            rcases hb with hbF | ⟨⟨hbN₁, hbΘ⟩, _⟩
            · exact hbF.2
            · exact ⟨hbN₁.1.1, hbΘ⟩
          rcases π.p7 Θ hΘ n₁ ⟨hn₁.1.1, hn₁Θ⟩ n₂ ⟨hn₂N₁.1.1, hn₂Θ⟩ n₃ ⟨hn₃.1.1, hn₃Θ⟩
              b hb_mem hordΘ v hvn₁ hvn₃ with hvn₂ | hvnb
          · left
            rw [hx₂_eq, hβ'_eq n₂ hn₂N₁, hγ'_eq n₂, hcut.inj.mem_set_image]
            exact hvn₂.imp_right fun ⟨hn₂γ, hEq⟩ => ⟨⟨hn₂N₁, hn₂γ⟩, hEq⟩
          · rcases hb with hbF | ⟨⟨hbN₁, _⟩, hx₄_eq⟩
            · have hΘ_bd : Θ ⊆ bd π.S := by
                rcases hΘ with ⟨z₀, _, rfl⟩
                exact connectedComponentIn_subset (bd π.S) z₀
              exact (hbp_F b ⟨hbF.1, hbF.2.1, hΘ_bd hbF.2.2⟩ v hvnb).elim
            · right
              rw [hx₄_eq, hβ'_eq b hbN₁, hγ'_eq b, hcut.inj.mem_set_image]
              exact hvnb.imp_right fun ⟨hbγ, hEq⟩ => ⟨⟨hbN₁, hbγ⟩, hEq⟩
        · have ha_mem : a ∈ π.Γ.N ∩ Θ := by
            rcases ha with haF | ⟨⟨haN₁, haΘ⟩, _⟩
            · exact haF.2
            · exact ⟨haN₁.1.1, haΘ⟩
          rcases π.p7 Θ hΘ n₁ ⟨hn₁.1.1, hn₁Θ⟩ a ha_mem n₃ ⟨hn₃.1.1, hn₃Θ⟩
              n₄ ⟨hn₄N₁.1.1, hn₄Θ⟩ hordΘ v hvn₁ hvn₃ with hvna | hvn₄
          · rcases ha with haF | ⟨⟨haN₁, _⟩, hx₂_eq⟩
            · have hΘ_bd : Θ ⊆ bd π.S := by
                rcases hΘ with ⟨z₀, _, rfl⟩
                exact connectedComponentIn_subset (bd π.S) z₀
              exact (hbp_F a ⟨haF.1, haF.2.1, hΘ_bd haF.2.2⟩ v hvna).elim
            · left
              rw [hx₂_eq, hβ'_eq a haN₁, hγ'_eq a, hcut.inj.mem_set_image]
              exact hvna.imp_right fun ⟨haγ, hEq⟩ => ⟨⟨haN₁, haγ⟩, hEq⟩
          · right
            rw [hx₄_eq, hβ'_eq n₄ hn₄N₁, hγ'_eq n₄, hcut.inj.mem_set_image]
            exact hvn₄.imp_right fun ⟨hn₄γ, hEq⟩ => ⟨⟨hn₄N₁, hn₄γ⟩, hEq⟩ }
  have hπ'_central : π'.IsCentral 𝒯 := by
    intro d _
    have hbase_small : IsSmallWrt 𝒯 (baseGraph d) := by
      dsimp [baseGraph]
      split_ifs with hd
      · exact hT hd.choose (hI_keep hd.choose_spec.1)
      · exact π.isSmallWrt_cellsUnion_empty hTangle hθ
    change IsSmallWrt 𝒯 (α' d)
    dsimp [α']
    by_cases hd₀_eq : d = d₀
    · rw [ite_eq_left hd₀_eq]
      have hatt_abs_empty : attachments G (π.cellsUnion I_absorb) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        have hsub := attachments_subset_inter_of_isSeparation hsep_G.symm hv
        rw [inter_vertexSet, Set.inter_comm, hV_disj] at hsub
        exact hsub
      have hatt_lt : (attachments G (baseGraph d ∪ π.cellsUnion I_absorb)).ncard < θ := by
        have hsub : attachments G (baseGraph d ∪ π.cellsUnion I_absorb) ⊆
            attachments G (baseGraph d) := by
          refine Subset.trans attachments_union_subset ?_
          rw [hatt_abs_empty, union_empty]
        exact (ncard_le_ncard hsub attachments_finite).trans_lt
          (hbase_small.ncard_attachments_lt hTangle)
      exact hbase_small.union hTangle hsmall hatt_lt
    · rw [ite_eq_right hd₀_eq]
      exact hbase_small
  have hcellWarp_le : ∀ d ∈ Γ'.C, (d ∩ bd S').Nonempty → π'.cellWarp d ≤ π.warp := by
    intro d hd hdbd
    by_cases hd_mem : d ∈ (fun c => ι '' c) '' I_keep
    · obtain ⟨c, hc, rfl⟩ := hd_mem
      have hcbd : (c ∩ bd π.S).Nonempty := (hcut.bd_cell_iff c hc).mp hdbd
      rcases hcbd with ⟨x₀, hx₀c, hx₀bd⟩
      have hcbd' : (c ∩ bd π.S).Nonempty := ⟨x₀, hx₀c, hx₀bd⟩
      obtain ⟨Θ, hΘ, hx₀Θ⟩ := exists_cuff_of_mem_bd hx₀bd
      have hcΘ : (c ∩ Θ).Nonempty := ⟨x₀, hx₀c, hx₀Θ⟩
      have hle_c : π'.cellWarp (ι '' c) ≤ π.cellWarp c := by
        rw [π'.cellWarp_le_iff hd hdbd]
        have hc_le : π.CellWarpLE c (π.cellWarp c) := π.cellWarp_spec (hI_keep hc) hcbd'
        have hβ_eq_c : ∀ n ∈ tilde c, β' (ι n) = π.borderSet n := by
          intro n hn
          by_cases hnF : n ∈ F
          · have hn_bd : n ∈ π.Γ.N ∩ bd π.S :=
              ⟨π.Γ.tilde_subset_N (hI_keep hc) hn,
                π.Γ.border_cell_subset_bd (hI_keep hc) hcbd' hn⟩
            have hnotN₁ : ι n ∉ ι '' N₁ := by
              rintro ⟨m, hm, hEq⟩
              obtain rfl := hcut.inj hEq
              exact hm.1.2 hnF
            rw [hβ'_empty (ι n) hnotN₁, hβF n ⟨hnF, hn_bd⟩]
          · exact hβ'_eq n ⟨⟨π.Γ.tilde_subset_N (hI_keep hc) hn, hnF⟩, c, hc, hn⟩
        have hbp_eq_c : ∀ n ∈ tilde c, π'.borderPlus (ι n) = π.borderPlus n := by
          intro n hn
          ext v
          simp only [Portrayal.borderPlus, mem_ofPred_eq]
          change (v ∈ β' (ι n) ∨ (ι n ∈ ι '' (N₁ ∩ π.domγ) ∧ v = γ' (ι n))) ↔ _
          rw [hβ_eq_c n hn, hγ'_eq n, hcut.inj.mem_set_image]
          refine or_congr Iff.rfl (and_congr_left fun _ => ⟨fun h => h.2, fun hnγ => ?_⟩)
          have hnF : n ∉ F := fun h => eq_empty_iff_forall_notMem.mp hFγ n ⟨h, hnγ⟩
          exact ⟨⟨⟨π.Γ.tilde_subset_N (hI_keep hc) hn, hnF⟩, c, hc, hn⟩, hnγ⟩
        have hmem_N₁ : ∀ x, (π'.borderPlus x).ncard = π.cellWarp c + 1 → x ∈ ι '' N₁ := by
          intro x hx
          by_contra hxN
          have hemp : π'.borderPlus x = ∅ := by
            ext v
            simp only [Portrayal.borderPlus, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_or]
            refine ⟨?_, ?_⟩
            · change v ∉ β' x
              rw [hβ'_empty x hxN]
              exact notMem_empty v
            · rintro ⟨⟨n, ⟨hnN₁, _⟩, rfl⟩, _⟩
              exact hxN (mem_image_of_mem ι hnN₁)
          rw [hemp, ncard_empty] at hx
          omega
        have hsize : ∀ x ∈ tilde (ι '' c), (β' x).ncard ≤ π.cellWarp c := by
          intro x hx
          by_cases hxN : x ∈ ι '' N₁
          · obtain ⟨n, hnN₁, rfl⟩ := hxN
            have hn := (hcut.tilde_image c hc n hnN₁.1.2).mp hx
            obtain ⟨u, v, huv, htilde, -, -, -, -⟩ := π.Γ.border_cell_exists_ends (hI_keep hc) hcbd'
            obtain ⟨m, hm, hmn⟩ : ∃ m ∈ tilde c, n ≠ m := by
              rw [htilde] at hn ⊢
              rcases hn with rfl | rfl
              · exact ⟨v, Or.inr rfl, huv⟩
              · exact ⟨u, Or.inl rfl, huv.symm⟩
            rw [hβ_eq_c n hn]
            exact (hc_le n hn m hm hmn).1
          · rw [hβ'_empty x hxN, ncard_empty]
            exact Nat.zero_le _
        intro x₁ hx₁ x₂ hx₂ hne
        change (β' x₁).ncard ≤ π.cellWarp c ∧ (β' x₂).ncard ≤ π.cellWarp c ∧
          ((π'.borderPlus x₁).ncard = π.cellWarp c + 1 →
           (π'.borderPlus x₂).ncard = π.cellWarp c + 1 →
            Portrayal.LinkagePairs (α' (ι '' c)).skeleton (π'.borderPlus x₁) (π'.borderPlus x₂)
              (π.cellWarp c + 1) (γ' x₁) (γ' x₂))
        refine ⟨hsize x₁ hx₁, hsize x₂ hx₂, fun hbpx₁ hbpx₂ => ?_⟩
        obtain ⟨n₁, hn₁N, rfl⟩ := hmem_N₁ x₁ hbpx₁
        obtain ⟨n₂, hn₂N, rfl⟩ := hmem_N₁ x₂ hbpx₂
        have hn₁ := (hcut.tilde_image c hc n₁ hn₁N.1.2).mp hx₁
        have hn₂ := (hcut.tilde_image c hc n₂ hn₂N.1.2).mp hx₂
        have hne_n : n₁ ≠ n₂ := fun h => hne (congrArg ι h)
        obtain ⟨h1, h2, hlink⟩ := hc_le n₁ hn₁ n₂ hn₂ hne_n
        rw [hbp_eq_c n₁ hn₁] at hbpx₁
        rw [hbp_eq_c n₂ hn₂] at hbpx₂
        rw [hbp_eq_c n₁ hn₁, hbp_eq_c n₂ hn₂]
        rw [hγ'_eq n₁, hγ'_eq n₂]
        have hlink₀ := hlink hbpx₁ hbpx₂
        dsimp [α']
        split_ifs
        · rw [hbase_eq c hc]
          have hdisj_c : (π.cellGraph c).vertexSet ∩ (π.cellsUnion I_absorb).vertexSet = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro v ⟨hvc, hv_abs⟩
            exact eq_empty_iff_forall_notMem.mp hV_disj v
              ⟨(π.cellGraph_le_cellsUnion hc (hI_keep hc)).vertexSet_subset hvc, hv_abs⟩
          have hbp₁_sub : π.borderPlus n₁ ⊆ (π.cellGraph c).vertexSet := by
            rintro v (hvβ | ⟨hn₁γ, rfl⟩)
            · exact π.p3_subset c (hI_keep hc) hcbd' n₁ hn₁ hvβ
            · exact π.p2 c (hI_keep hc) n₁ ⟨hn₁, hn₁γ⟩
          exact linkagePairs_sup_of_disjoint (π.cellGraph_le c (hI_keep hc))
            (π.cellsUnion_le I_absorb) hdisj_c hbp₁_sub hlink₀
        · rwa [hbase_eq c hc]
      exact le_trans hle_c
        (le_trans (π.cellWarp_le_warpAt (hI_keep hc) hcΘ) (π.warpAt_le_warp hΘ))
    · have h0 : π'.cellWarp d = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [π'.cellWarp_le_iff hd hdbd]
        intro x₁ hx₁ x₂ hx₂ _
        have hx₁_not : x₁ ∉ ι '' N₁ :=
          disjoint_left.mp (hcut.new_cell_disjoint d hd hd_mem) hx₁
        have hx₂_not : x₂ ∉ ι '' N₁ :=
          disjoint_left.mp (hcut.new_cell_disjoint d hd hd_mem) hx₂
        have hbp₁_empty : π'.borderPlus x₁ = ∅ := by
          ext v
          simp only [Portrayal.borderPlus, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_or]
          refine ⟨?_, ?_⟩
          · change v ∉ β' x₁
            rw [hβ'_empty x₁ hx₁_not]
            exact notMem_empty v
          · rintro ⟨⟨n, ⟨hnN₁, _⟩, rfl⟩, _⟩
            exact hx₁_not (mem_image_of_mem ι hnN₁)
        change (β' x₁).ncard ≤ 0 ∧ (β' x₂).ncard ≤ 0 ∧ _
        rw [hβ'_empty x₁ hx₁_not, hβ'_empty x₂ hx₂_not, hbp₁_empty, ncard_empty]
        exact ⟨le_rfl, le_rfl, fun h => by omega⟩
      rw [h0]
      exact Nat.zero_le _
  have hwarp_le : π'.warp ≤ π.warp := by
    by_cases hne' : (cuffs S').Nonempty
    · have hSup_bdd : ∀ Φ ∈ cuffs S', π'.warpAt Φ ≤ π.warp := by
        intro Φ hΦ
        have hΦ_bd : Φ ⊆ bd S' := by
          rcases hΦ with ⟨z₀, _, rfl⟩
          exact connectedComponentIn_subset (bd S') z₀
        unfold Portrayal.warpAt
        by_cases hset_ne : {p | ∃ d ∈ Γ'.C, (d ∩ Φ).Nonempty ∧ p = π'.cellWarp d}.Nonempty
        · refine csSup_le hset_ne ?_
          rintro p ⟨d, hd, hdΦ, rfl⟩
          exact hcellWarp_le d hd (hdΦ.mono (inter_subset_inter_right d hΦ_bd))
        · rw [not_nonempty_iff_eq_empty.mp hset_ne, csSup_empty]
          exact Nat.zero_le _
      unfold Portrayal.warp
      rw [ite_eq_left hne']
      obtain ⟨Φ₀, hΦ₀⟩ := hne'
      refine max_le π.one_le_warp (csSup_le ⟨π'.warpAt Φ₀, Φ₀, hΦ₀, rfl⟩ ?_)
      rintro p ⟨Φ, hΦ, rfl⟩
      exact hSup_bdd Φ hΦ
    · unfold Portrayal.warp
      rw [ite_eq_right hne']
      exact π.one_le_warp
  exact ⟨π', hπ'_central, Or.inl ⟨hsimpS', hwarp_le⟩⟩

/-- Pure surface-and-painting topological cutting statement for (5.3) (page 172):
given a connected compact surface $\Sigma$, a painting $\Gamma$ in $\Sigma$, and a $\Gamma$-normal
$I$-arc $F \subseteq \Sigma$ with ends $n_1, n_2$ such that $F \cap \operatorname{bd}(\Sigma) =
\{n_1, n_2\}$ and $\tilde{c} \cap F = \emptyset$ for every internal cell $c \in C(\Gamma)$, cutting
$\Sigma$ along $F$ either:
(1) produces a connected simpler surface $\Sigma_0$ carrying a cut-side painting for the full cell
set $C(\Gamma)$ with at least one cuff, or
(2) partitions $C(\Gamma)$ into $I_1$ and $I_2 = C(\Gamma) \setminus I_1$ (separated by $F$) such
that for each side $(I_{\text{keep}}, I_{\text{absorb}}) \in \{(I_1, I_2), (I_2, I_1)\}$, either
$I_{\text{absorb}}$ is the set of cells in a closed disc $\Delta \subseteq \Sigma$ with
$F \subseteq \operatorname{bd}(\Delta) \subseteq F \cup \operatorname{bd}(\Sigma)$, or the surface
$\Sigma'$ of side $I_{\text{keep}}$ is simpler than $\Sigma$, has at least one cuff, and carries a
cut-side painting for $I_{\text{keep}}$. -/
@[expose] def CutNormalIArcPaintingStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S],
    IsSurface S → ∀ (Γ : Painting S) (F : Set S) (n₁ n₂ : S),
    Γ.IsNormal F → IsLineWithEnds F n₁ n₂ → F ∩ bd S = {n₁, n₂} →
    (∀ c ∈ Γ.C, Γ.IsInternalCell c → Disjoint (tilde c) F) →
    (∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : CompactSpace S₀) (_ : T2Space S₀)
        (_ : ConnectedSpace S₀) (ι₀ : S → S₀) (Γ₀ : Painting S₀),
      IsSurface S₀ ∧ IsSimplerThan S₀ S ∧ (cuffs S₀).Nonempty ∧
      IsCutSidePainting S Γ F Γ.C S₀ ι₀ Γ₀) ∨
    (∃ I₁ I₂ : Set (Set S),
      I₁ ⊆ Γ.C ∧ I₂ = Γ.C \ I₁ ∧
      (∀ c₁ ∈ I₁, ∀ c₂ ∈ I₂, tilde c₁ ∩ tilde c₂ ⊆ F) ∧
      ((∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧
          {c ∈ Γ.C | c ⊆ Δ} = I₁) ∨
       (∃ (S' : Type) (_ : TopologicalSpace S') (_ : CompactSpace S') (_ : T2Space S')
            (_ : ConnectedSpace S') (ι : S → S') (Γ' : Painting S'),
          IsSurface S' ∧ IsSimplerThan S' S ∧ (cuffs S').Nonempty ∧
          IsCutSidePainting S Γ F I₂ S' ι Γ')) ∧
      ((∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧
          {c ∈ Γ.C | c ⊆ Δ} = I₂) ∨
       (∃ (S' : Type) (_ : TopologicalSpace S') (_ : CompactSpace S') (_ : T2Space S')
            (_ : ConnectedSpace S') (ι : S → S') (Γ' : Painting S'),
          IsSurface S' ∧ IsSimplerThan S' S ∧ (cuffs S').Nonempty ∧
          IsCutSidePainting S Γ F I₁ S' ι Γ')))

/-- Pure surface-and-painting topological cutting statement for (5.4) (page 173):
given a connected compact surface $\Sigma$, a painting $\Gamma$ in $\Sigma$, and a $\Gamma$-normal
$O$-arc $F \subseteq \Sigma$ such that $\tilde{c} \cap F = \emptyset$ for every internal cell
$c \in C(\Gamma)$, diverting $F$ around $F \cap \operatorname{bd}(\Sigma)$ and cutting $\Sigma$
along $F$ (pasting discs onto the resulting new cuffs) either:
(1) produces a connected simpler surface $\hat{\Sigma}_0$ carrying a cut-side painting for the full
cell set $C(\Gamma)$ (whenever $C(\Gamma)$ is nonempty), or
(2) partitions $C(\Gamma)$ into $I_1$ and $I_2 = C(\Gamma) \setminus I_1$ (separated by
$F \cap \operatorname{bd}(\Sigma) = \emptyset$ after diverting) such that for each side
$(I_{\text{keep}}, I_{\text{absorb}}) \in \{(I_1, I_2), (I_2, I_1)\}$ with $I_{\text{keep}}$
nonempty, either $I_{\text{absorb}}$ is the set of cells in a closed disc $\Delta \subseteq \Sigma$
with $\operatorname{bd}(\Delta) = F$, or the capped surface $\hat{\Sigma}'$ of side
$I_{\text{keep}}$
is simpler than $\Sigma$ and carries a cut-side painting for $I_{\text{keep}}$. -/
@[expose] def CutNormalOArcPaintingStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S],
    IsSurface S → ∀ (Γ : Painting S) (F : Set S),
    Γ.IsNormal F → IsOArc F →
    (∀ c ∈ Γ.C, Γ.IsInternalCell c → Disjoint (tilde c) F) →
    (Γ.C.Nonempty ∧
      ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : CompactSpace S₀) (_ : T2Space S₀)
        (_ : ConnectedSpace S₀) (ι₀ : S → S₀) (Γ₀ : Painting S₀),
      IsSurface S₀ ∧ IsSimplerThan S₀ S ∧
      IsCutSidePainting S Γ ∅ Γ.C S₀ ι₀ Γ₀) ∨
    (∃ I₁ I₂ : Set (Set S),
      I₁ ⊆ Γ.C ∧ I₂ = Γ.C \ I₁ ∧
      (∀ c₁ ∈ I₁, ∀ c₂ ∈ I₂, tilde c₁ ∩ tilde c₂ = ∅) ∧
      ((∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F ∧ {c ∈ Γ.C | c ⊆ Δ} = I₁) ∨
       (I₂.Nonempty →
         ∃ (S' : Type) (_ : TopologicalSpace S') (_ : CompactSpace S') (_ : T2Space S')
            (_ : ConnectedSpace S') (ι : S → S') (Γ' : Painting S'),
          IsSurface S' ∧ IsSimplerThan S' S ∧
          IsCutSidePainting S Γ ∅ I₂ S' ι Γ')) ∧
      ((∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F ∧ {c ∈ Γ.C | c ⊆ Δ} = I₂) ∨
       (I₁.Nonempty →
         ∃ (S' : Type) (_ : TopologicalSpace S') (_ : CompactSpace S') (_ : T2Space S')
            (_ : ConnectedSpace S') (ι : S → S') (Γ' : Painting S'),
          IsSurface S' ∧ IsSimplerThan S' S ∧
          IsCutSidePainting S Γ ∅ I₁ S' ι Γ')))

end PaperLib.GraphMinor.GM17

end
