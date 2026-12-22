module

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Interval Thickness, Pendant Insertion, Forest Colorability, and Disjoint Unions

This module introduces the **interval thickness** `SimpleGraph.intervalThickness` (`θ(G)`)
and extremal function `SimpleGraph.maxIntervalThickness` (`Θ(n)`) of finite simple graphs, and
establishes pendant-edge insertion, interval colorability of all nonempty finite forests, the
arboricity upper bound `G.intervalThickness ≤ arboricity G`, and closure under vertex-disjoint
graph unions.

## Main declarations

- `SimpleGraph.intervalThickness`, `SimpleGraph.intervalThickness_def`,
  `SimpleGraph.intervalThickness_le_iff`, `SimpleGraph.intervalThickness_le_iff_exists_or_bot`,
  `SimpleGraph.le_intervalThickness_iff`, `SimpleGraph.intervalThickness_le_of_cover_or_bot`,
  `SimpleGraph.intervalThickness_bot`, `SimpleGraph.intervalThickness_eq_zero_iff`,
  `SimpleGraph.one_le_intervalThickness_iff`, `SimpleGraph.intervalThickness_eq_one_iff`,
  `SimpleGraph.Iso.intervalThickness_eq`, `SimpleGraph.intervalThickness_le_add_of_disjoint`:
  definition and foundational API for interval thickness.
- `SimpleGraph.maxIntervalThickness`, `SimpleGraph.maxIntervalThickness_def`,
  `SimpleGraph.intervalThickness_le_maxIntervalThickness`,
  `SimpleGraph.le_maxIntervalThickness_iff`, `SimpleGraph.maxIntervalThickness_le_iff`:
  extremal interval thickness over `n`-vertex simple graphs.
- `SimpleGraph.isIntervalColorable_fromEdgeSet_singleton`,
  `SimpleGraph.IsIntervalColorable.insert_pendant_edge`,
  `SimpleGraph.isIntervalColorable_sup_fromEdgeSet_singleton_of_eq_bot_or`,
  `SimpleGraph.IsAcyclic.isIntervalColorable`, `SimpleGraph.intervalThickness_le_arboricity`,
  `SimpleGraph.isIntervalColorable_iSup_of_pairwise_disjoint_support`,
  `SimpleGraph.intervalThickness_iSup_le_of_pairwise_disjoint_support`:
  pendant-edge insertion, interval colorability of all nonempty finite forests, the arboricity bound
  `G.intervalThickness ≤ arboricity G`, and closure under vertex-disjoint graph unions.

## References

* Maria Axenovich, Michael Zheng, *Interval colorings of graphs -- coordinated and unstable
  no-wait schedules*, arXiv:2205.05947 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Interval Thickness and Extremal Interval Thickness -/

section IntervalThickness

variable {V W ι : Type*}

/-- The *interval thickness* `θ(G)` of a finite simple graph `G`, defined as the minimum number
`k : ℕ` of pairwise edge-disjoint interval-colorable spanning subgraphs partitioning `E(G)`. -/
@[nolint unusedArguments]
noncomputable def intervalThickness [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : Fin k → SimpleGraph V,
    (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
      Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)}

/-- Definitional expansion of `SimpleGraph.intervalThickness`. -/
theorem intervalThickness_def [Finite V] (G : SimpleGraph V) :
    G.intervalThickness =
      sInf {k : ℕ | ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
          Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)} :=
  rfl

/-- Any single-edge simple graph `fromEdgeSet {s(u, v)}` (`u ≠ v`) is interval colorable. -/
theorem isIntervalColorable_fromEdgeSet_singleton {u v : V} (huv : u ≠ v) :
    (fromEdgeSet {s(u, v)}).IsIntervalColorable := by
  classical
  let G := fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  have hedge : G.edgeSet = {s(u, v)} := by
    ext e
    simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro rfl hdiag
    exact huv (Sym2.mk_isDiag_iff.mp hdiag)
  let C : G.EdgeLabeling ℕ := EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  refine ⟨1, Nat.one_pos, C, ?_, ⟨1, ?_⟩, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro w z₁ z₂ h₁ h₂ _
    have hs₁ : s(w, z₁) = s(u, v) := by
      have : s(w, z₁) ∈ G.edgeSet := h₁
      rwa [hedge, Set.mem_singleton_iff] at this
    have hs₂ : s(w, z₂) = s(u, v) := by
      have : s(w, z₂) ∈ G.edgeSet := h₂
      rwa [hedge, Set.mem_singleton_iff] at this
    rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨_, hz⟩ | ⟨hwz, _⟩
    · exact hz
    · exact (h₂.ne hwz).elim
  · ext c
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      have h1 : C ⟨s(x, y), he⟩ = 1 := rfl
      rw [h1]; omega
    · rintro ⟨hc1, hc2⟩
      obtain rfl : c = 1 := by omega
      have he : s(u, v) ∈ G.edgeSet := by rw [hedge]; exact Set.mem_singleton _
      exact ⟨⟨s(u, v), he⟩, rfl⟩
  · intro w
    exact ⟨fun a ha b hb z hz ↦ by
      obtain ⟨_, _, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
      obtain ⟨_, _, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hb
      obtain rfl : z = 1 := le_antisymm hz.2 hz.1
      exact ha⟩

private lemma isIntervalColorable_fromEdgeSet_of_mem_edgeSet {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (fromEdgeSet {e}).IsIntervalColorable := by
  induction e using Sym2.ind with | _ u v =>
  exact isIntervalColorable_fromEdgeSet_singleton (G.mem_edgeSet.mp he).ne

private lemma exists_intervalColorable_edgePartition_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ H : Fin #G.edgeFinset → SimpleGraph V,
      (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
        Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  classical
  let eqv : Fin #G.edgeFinset ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let H : Fin #G.edgeFinset → SimpleGraph V := fun i ↦ fromEdgeSet {(eqv i).val}
  have hedge : ∀ i, (H i).edgeSet = {(eqv i).val} := fun i ↦
    edgeSet_fromEdgeSet_of_subset (Set.singleton_subset_iff.mpr (mem_edgeFinset.mp
        (eqv i).property))
  refine ⟨H, fun i ↦ isIntervalColorable_fromEdgeSet_of_mem_edgeSet (mem_edgeFinset.mp
      (eqv i).property),
    fun i u v huv ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · have he : s(u, v) ∈ (H i).edgeSet := huv
    rw [hedge i, Set.mem_singleton_iff] at he
    exact G.mem_edgeSet.mp (he ▸ mem_edgeFinset.mp (eqv i).property)
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · have he : s(u, v) ∈ (H i).edgeSet := hi
      rw [hedge i, Set.mem_singleton_iff] at he
      exact G.mem_edgeSet.mp (he ▸ mem_edgeFinset.mp (eqv i).property)
    · refine ⟨eqv.symm ⟨s(u, v), mem_edgeFinset.mpr huv⟩, ?_⟩
      rw [← mem_edgeSet, hedge, eqv.apply_symm_apply]
      exact Set.mem_singleton _
  · dsimp only
    rw [hedge i, hedge j, Set.disjoint_singleton]
    exact fun h ↦ hij (eqv.injective (Subtype.ext h))

private lemma intervalThickness_mem [Finite V] (G : SimpleGraph V) :
    ∃ H : Fin G.intervalThickness → SimpleGraph V,
      (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
        Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  exact Nat.sInf_mem (s := {k : ℕ | ∃ H : Fin k → SimpleGraph V,
    (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
      Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)})
    ⟨#G.edgeFinset, exists_intervalColorable_edgePartition_card_edgeFinset G⟩

/-- Dropping `⊥` terms from a pairwise edge-disjoint decomposition over a finite index type `ι`
into `⊥` or interval-colorable subgraphs bounds `G.intervalThickness ≤ Nat.card ι`. -/
theorem intervalThickness_le_of_finite_partition_or_bot [Finite V] [Finite ι]
    {G : SimpleGraph V} (H : ι → SimpleGraph V)
    (hcol : ∀ i, H i = ⊥ ∨ (H i).IsIntervalColorable) (hLe : ∀ i, H i ≤ G) (hSup : ⨆ i, H i = G)
    (hDisj : Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)) :
    G.intervalThickness ≤ Nat.card ι := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i ↦ H i ≠ ⊥
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let H' : Fin #S → SimpleGraph V := fun k ↦ H (e k).val
  have hInf : G.intervalThickness ≤ #S := Nat.sInf_le ⟨H',
    fun k ↦ (hcol (e k).val).resolve_left (Finset.mem_filter.mp (e k).property).2,
    fun k ↦ hLe (e k).val, ?_, fun k₁ k₂ hne ↦ hDisj (fun h ↦ hne (e.injective (Subtype.ext h)))⟩
  · refine hInf.trans ?_
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ S
  · ext u v
    rw [iSup_adj, ← hSup, iSup_adj]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨(e k).val, hk⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have hne : H i ≠ ⊥ := fun hbot ↦ by simp [hbot] at hi
    exact ⟨e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩, by simpa [H'] using hi⟩

/-- Dropping `⊥` terms from a `Fin k`-indexed pairwise edge-disjoint decomposition into `⊥` or
interval-colorable subgraphs gives `G.intervalThickness ≤ k`. -/
theorem intervalThickness_le_of_cover_or_bot [Finite V] {G : SimpleGraph V} {k : ℕ}
    (H : Fin k → SimpleGraph V) (hcol : ∀ i, H i = ⊥ ∨ (H i).IsIntervalColorable)
    (hLe : ∀ i, H i ≤ G) (hSup : ⨆ i, H i = G)
    (hDisj : Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)) :
    G.intervalThickness ≤ k := by
  simpa only [Nat.card_fin] using
    intervalThickness_le_of_finite_partition_or_bot H hcol hLe hSup hDisj

/-- A finite simple graph `G` has `G.intervalThickness ≤ k` if and only if `G` admits an edge
partition into `m ≤ k` interval-colorable subgraphs. -/
theorem intervalThickness_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.intervalThickness ≤ k ↔
      ∃ m ≤ k, ∃ H : Fin m → SimpleGraph V,
        (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
          Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  refine ⟨fun hk ↦ ⟨G.intervalThickness, hk, intervalThickness_mem G⟩, ?_⟩
  rintro ⟨m, hm, H, hcol, hLe, hSup, hDisj⟩
  refine le_trans (Nat.sInf_le ?_) hm
  exact ⟨H, hcol, hLe, hSup, hDisj⟩

/-- A finite simple graph `G` has `G.intervalThickness ≤ k` if and only if `G` admits a
`Fin k`-indexed pairwise edge-disjoint decomposition into `⊥` or interval-colorable subgraphs. -/
theorem intervalThickness_le_iff_exists_or_bot [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.intervalThickness ≤ k ↔
      ∃ H : Fin k → SimpleGraph V,
        (∀ i, H i = ⊥ ∨ (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
          Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  constructor
  · intro hk
    obtain ⟨m, hm, H, hcol, hLe, hSup, hDisj⟩ := intervalThickness_le_iff.mp hk
    let H' : Fin k → SimpleGraph V := fun i ↦ if h : i.val < m then H ⟨i.val, h⟩ else ⊥
    refine ⟨H', fun i ↦ ?_, fun i ↦ ?_, ?_, fun i j hij ↦ ?_⟩
    · dsimp only [H']; split_ifs; · exact Or.inr (hcol _)
      · exact Or.inl rfl
    · dsimp only [H']; split_ifs; · exact hLe _
      · exact bot_le
    · ext u v
      rw [iSup_adj]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
      · dsimp only [H'] at hi; split_ifs at hi; · exact hLe _ hi
        · simp only [bot_adj] at hi
      · rw [← hSup, iSup_adj] at huv; obtain ⟨i, hi⟩ := huv
        exact ⟨⟨i.val, i.isLt.trans_le hm⟩, by dsimp only [H']; rw [dite_eq_left i.isLt]; exact hi⟩
    · dsimp only [H']
      split_ifs
      · exact hDisj fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      · rw [edgeSet_bot]; exact disjoint_bot_right
      · rw [edgeSet_bot]; exact disjoint_bot_left
      · rw [edgeSet_bot]; exact disjoint_bot_left
  · rintro ⟨H, hcol, hLe, hSup, hDisj⟩
    exact intervalThickness_le_of_cover_or_bot H hcol hLe hSup hDisj

/-- Lower-bound characterization of `SimpleGraph.intervalThickness`. -/
theorem le_intervalThickness_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.intervalThickness ↔
      ∀ m, (∃ H : Fin m → SimpleGraph V,
        (∀ i, (H i).IsIntervalColorable) ∧ (∀ i, H i ≤ G) ∧ (⨆ i, H i = G) ∧
          Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)) → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (Nat.sInf_le hm), fun h ↦ h G.intervalThickness (intervalThickness_mem G)⟩

/-- The edgeless graph `⊥` has interval thickness `0`. -/
@[simp]
theorem intervalThickness_bot [Finite V] : (⊥ : SimpleGraph V).intervalThickness = 0 :=
  Nat.eq_zero_of_le_zero <|
    Nat.sInf_le ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩

/-- A finite simple graph has interval thickness `0` if and only if it is edgeless (`⊥`). -/
theorem intervalThickness_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.intervalThickness = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ intervalThickness_bot⟩
  obtain ⟨_, _, _, hSup, _⟩ := intervalThickness_mem G
  rw [← hSup]; ext u v; rw [iSup_adj, bot_adj, iff_false]
  rintro ⟨i, _⟩; exact absurd i.isLt (by omega)

/-- A finite simple graph has interval thickness at least `1` if and only if its edge set is
nonempty. -/
theorem one_le_intervalThickness_iff [Finite V] {G : SimpleGraph V} :
    1 ≤ G.intervalThickness ↔ G.edgeSet.Nonempty := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, intervalThickness_eq_zero_iff, edgeSet_nonempty]

/-- A finite simple graph has interval thickness at least `1` if and only if `G ≠ ⊥`. -/
theorem one_le_intervalThickness_iff_ne_bot [Finite V] {G : SimpleGraph V} :
    1 ≤ G.intervalThickness ↔ G ≠ ⊥ := by
  rw [one_le_intervalThickness_iff, edgeSet_nonempty]

/-- A finite simple graph has interval thickness `1` if and only if it is interval colorable. -/
theorem intervalThickness_eq_one_iff [Finite V] {G : SimpleGraph V} :
    G.intervalThickness = 1 ↔ G.IsIntervalColorable := by
  constructor
  · intro h
    obtain ⟨H, hcol, hLe, hSup, _⟩ := intervalThickness_mem G
    have h0 : H ⟨0, by omega⟩ = G := by
      ext u v
      refine ⟨fun huv ↦ hLe ⟨0, by omega⟩ huv, fun huv ↦ ?_⟩
      rw [← hSup, iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      rwa [show i = ⟨0, by omega⟩ from Fin.ext (by omega)] at hi
    exact h0 ▸ hcol ⟨0, by omega⟩
  · intro hG
    refine le_antisymm ?_ (one_le_intervalThickness_iff_ne_bot.mpr hG.ne_bot)
    refine Nat.sInf_le ⟨fun _ ↦ G, fun _ ↦ hG, fun _ ↦ le_rfl, iSup_const, fun i j hij ↦ ?_⟩
    exact (hij (Subsingleton.elim i j)).elim

private lemma Iso.intervalThickness_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.intervalThickness ≤ H.intervalThickness := by
  obtain ⟨F, hcol, hLe, hSup, hDisj⟩ := intervalThickness_mem H
  let emb : W ↪ V := e.symm.toEquiv.toEmbedding
  let F' : Fin H.intervalThickness → SimpleGraph V := fun i ↦ (F i).map emb
  refine Nat.sInf_le ⟨F', fun i ↦ ?_, fun i u v huv ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · let isoᵢ : F i ≃g F' i := ⟨e.symm.toEquiv, by
      intro x y
      simp only [F', map_adj]
      exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by
          rw [← emb.injective ha, ← emb.injective hb]; exact hab,
        fun hxy ↦ ⟨x, y, hxy, rfl, rfl⟩⟩⟩
    exact isoᵢ.isIntervalColorable_iff.mp (hcol i)
  · rw [map_adj] at huv; obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
    exact e.symm.map_rel_iff.mpr (hLe i hxy)
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · rw [map_adj] at hi; obtain ⟨x, y, hxy, rfl, rfl⟩ := hi
      exact e.symm.map_rel_iff.mpr (hLe i hxy)
    · have huv₂ : (⨆ i, F i).Adj (e u) (e v) := hSup.symm ▸ e.map_rel_iff.mpr huv
      rw [iSup_adj] at huv₂; obtain ⟨i, hi⟩ := huv₂
      refine ⟨i, ?_⟩
      rw [map_adj]
      exact ⟨e u, e v, hi, e.symm_apply_apply u, e.symm_apply_apply v⟩
  · dsimp only
    rw [edgeSet_map, edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective emb.injective) (hDisj hij)

/-- Graph isomorphisms preserve `SimpleGraph.intervalThickness`. -/
theorem Iso.intervalThickness_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.intervalThickness = H.intervalThickness :=
  le_antisymm e.intervalThickness_le e.symm.intervalThickness_le

/-- Interval thickness is subadditive over finite pairwise edge-disjoint graph suprema. -/
theorem intervalThickness_iSup_le_sum_of_pairwise_disjoint [Finite V] [Fintype ι]
    {G : ι → SimpleGraph V} (hdisj : Pairwise (fun i j ↦ Disjoint (G i).edgeSet (G j).edgeSet)) :
    (⨆ i, G i).intervalThickness ≤ ∑ i, (G i).intervalThickness := by
  classical
  let H : (Σ i : ι, Fin (G i).intervalThickness) → SimpleGraph V := fun p ↦
    (intervalThickness_mem (G p.1)).choose p.2
  have hspec : ∀ i : ι,
      (∀ j, ((intervalThickness_mem (G i)).choose j).IsIntervalColorable) ∧
      (∀ j, (intervalThickness_mem (G i)).choose j ≤ G i) ∧
      (⨆ j, (intervalThickness_mem (G i)).choose j = G i) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint ((intervalThickness_mem (G i)).choose j₁).edgeSet
        ((intervalThickness_mem (G i)).choose j₂).edgeSet) :=
    fun i ↦ (intervalThickness_mem (G i)).choose_spec
  have hSup : ⨆ p, H p = ⨆ i, G i := by
    ext u v
    simp only [iSup_adj, H]
    refine ⟨fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨i, (hspec i).2.1 j hij⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    rw [← (hspec i).2.2.1, iSup_adj] at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨⟨i, j⟩, hj⟩
  have hDisj : Pairwise (fun p q ↦ Disjoint (H p).edgeSet (H q).edgeSet) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      exact (hspec i₁).2.2.2 fun h ↦ hne (congrArg (Sigma.mk i₁) h)
    · exact (hdisj hi).mono (edgeSet_mono ((hspec i₁).2.1 j₁)) (edgeSet_mono ((hspec i₂).2.1 j₂))
  have hbd := intervalThickness_le_of_finite_partition_or_bot H (fun p ↦ Or.inr ((hspec p.1).1 p.2))
    (fun p ↦ ((hspec p.1).2.1 p.2).trans (le_iSup G p.1)) hSup hDisj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin] using hbd

/-- Interval thickness is subadditive over edge-disjoint graph joins. -/
theorem intervalThickness_le_add_of_disjoint [Finite V] {G₁ G₂ : SimpleGraph V}
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) :
    (G₁ ⊔ G₂).intervalThickness ≤ G₁.intervalThickness + G₂.intervalThickness := by
  let G : Bool → SimpleGraph V := fun b ↦ cond b G₁ G₂
  have hsup : ⨆ b, G b = G₁ ⊔ G₂ := by
    ext u v; simp [G, iSup_adj, Bool.exists_bool, sup_adj, or_comm]
  have hsum : ∑ b : Bool, (G b).intervalThickness =
      G₁.intervalThickness + G₂.intervalThickness := by
    simp [G]
  have hdisj' : Pairwise (fun b₁ b₂ ↦ Disjoint (G b₁).edgeSet (G b₂).edgeSet) := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ hne
    · exact (hne rfl).elim
    · exact hdisj.symm
    · exact hdisj
    · exact (hne rfl).elim
  simpa only [hsup, hsum] using intervalThickness_iSup_le_sum_of_pairwise_disjoint hdisj'

/-- The extremal interval thickness `Θ(n) = max_{|V| = n} θ(G)` over `n`-vertex simple graphs. -/
noncomputable def maxIntervalThickness (n : ℕ) : ℕ :=
  sSup (Set.range fun G : SimpleGraph (Fin n) ↦ G.intervalThickness)

/-- Definitional expansion of `SimpleGraph.maxIntervalThickness`. -/
theorem maxIntervalThickness_def (n : ℕ) :
    maxIntervalThickness n = sSup (Set.range fun G : SimpleGraph (Fin n) ↦ G.intervalThickness) :=
  rfl

private lemma bddAbove_range_intervalThickness (n : ℕ) :
    BddAbove (Set.range fun G : SimpleGraph (Fin n) ↦ G.intervalThickness) :=
  (Set.finite_range _).bddAbove

private lemma nonempty_range_intervalThickness (n : ℕ) :
    (Set.range fun G : SimpleGraph (Fin n) ↦ G.intervalThickness).Nonempty :=
  ⟨0, ⊥, intervalThickness_bot⟩

/-- Every finite simple graph on `n` vertices has interval thickness at most
`maxIntervalThickness n`. -/
theorem intervalThickness_le_maxIntervalThickness [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hV : Nat.card V = n) : G.intervalThickness ≤ maxIntervalThickness n := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq (by rwa [Fintype.card_eq_nat_card])
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  let iso : G ≃g G' := ⟨e, by
    intro a b
    simp only [G', map_adj]
    exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by rw [← e.injective hx, ← e.injective hy]; exact hxy,
      fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩⟩
  rw [iso.intervalThickness_eq, maxIntervalThickness_def]
  exact le_csSup (bddAbove_range_intervalThickness n) ⟨G', rfl⟩

/-- Lower-bound characterization of `SimpleGraph.maxIntervalThickness`. -/
theorem le_maxIntervalThickness_iff {k n : ℕ} :
    k ≤ maxIntervalThickness n ↔ ∃ G : SimpleGraph (Fin n), k ≤ G.intervalThickness := by
  constructor
  · intro hk
    obtain ⟨G, hG⟩ := Nat.sSup_mem (nonempty_range_intervalThickness n)
      (bddAbove_range_intervalThickness n)
    exact ⟨G, hk.trans hG.symm.le⟩
  · rintro ⟨G, hG⟩
    exact hG.trans (intervalThickness_le_maxIntervalThickness (Nat.card_fin n))

/-- Upper-bound characterization of `SimpleGraph.maxIntervalThickness`. -/
theorem maxIntervalThickness_le_iff {k n : ℕ} :
    maxIntervalThickness n ≤ k ↔ ∀ G : SimpleGraph (Fin n), G.intervalThickness ≤ k := by
  constructor
  · intro hk G
    exact (intervalThickness_le_maxIntervalThickness (Nat.card_fin n)).trans hk
  · intro h
    rw [maxIntervalThickness_def]
    exact csSup_le (nonempty_range_intervalThickness n) (by rintro _ ⟨G, rfl⟩; exact h G)

end IntervalThickness

/-! ### 2. Pendant-Edge Insertion, Forest Colorability, and Disjoint Unions -/

section ForestAndDisjointUnion

variable {V ι : Type*}

/-- Attaching a pendant edge `{u, v}` where `v` is isolated in an interval-colorable graph `G'`
preserves interval colorability. -/
theorem IsIntervalColorable.insert_pendant_edge {G' : SimpleGraph V}
    (hG' : G'.IsIntervalColorable) {u v : V} (huv : u ≠ v) (hv : G'.IsIsolated v) :
    (G' ⊔ fromEdgeSet {s(u, v)}).IsIntervalColorable := by
  classical
  obtain ⟨t, ht, C₀, hC₀⟩ := hG'
  obtain ⟨C', hC'⟩ := hC₀.exists_isNormalizedIntervalEdgeColoring ht
  let a : ℕ := C'.minIncidentColor u
  let c₀ : ℕ := if 1 < a then a - 1 else 0
  let G := G' ⊔ fromEdgeSet {s(u, v)}
  have hnot_adj : ¬ G'.Adj u v := fun h ↦ hv u h.symm
  have hG_adj_iff : ∀ x y : V, G.Adj x y ↔ G'.Adj x y ∨ s(x, y) = s(u, v) := by
    intro x y
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr h'.1), fun h ↦ h.elim Or.inl fun h' ↦ ?_⟩
    refine Or.inr ⟨h', fun hxy ↦ ?_⟩
    subst hxy
    have h2 : u ∈ s(x, x) := h' ▸ Sym2.mem_mk_left u v
    have h3 : v ∈ s(x, x) := h' ▸ Sym2.mem_mk_right u v
    rw [Sym2.mem_iff] at h2 h3
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> exact huv rfl
  let Cfun : ∀ x y : V, G.Adj x y → ℕ :=
    fun x y _ ↦ if h : G'.Adj x y then C'.get x y h else c₀
  have hsym : ∀ (x y : V) (h : G.Adj x y), Cfun y x h.symm = Cfun x y h := by
    intro x y h
    dsimp only [Cfun]
    by_cases hxy : G'.Adj x y
    · rw [dite_eq_left hxy, dite_eq_left hxy.symm, EdgeLabeling.get_comm]
    · have hyx : ¬ G'.Adj y x := fun h' ↦ hxy h'.symm
      rw [dite_eq_right hxy, dite_eq_right hyx]
  let C : G.EdgeLabeling ℕ := EdgeLabeling.mk Cfun hsym
  have hC_get_of_G' : ∀ {x y : V} (h : G.Adj x y) (h' : G'.Adj x y),
      C.get x y h = C'.get x y h' := fun h h' ↦ by
    simp only [C, EdgeLabeling.get_mk, Cfun]
    exact dite_eq_left h'
  have hC_get_of_not_G' : ∀ {x y : V} (h : G.Adj x y), ¬ G'.Adj x y → C.get x y h = c₀ :=
    fun h h' ↦ by
      simp only [C, EdgeLabeling.get_mk, Cfun]
      exact dite_eq_right h'
  have hc₀_not_range : ¬ 1 < a → ∀ e : G'.edgeSet, C' e ≠ c₀ := by
    intro ha e heq
    have h1 : 1 ≤ C' e := hC'.one_le_apply e
    have h0 : c₀ = 0 := ite_eq_right ha
    omega
  have hproper : G.IsProperEdgeColoring C := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro w z₁ z₂ h₁ h₂ heq
    change C.get w z₁ h₁ = C.get w z₂ h₂ at heq
    by_cases h₁' : G'.Adj w z₁ <;> by_cases h₂' : G'.Adj w z₂
    · rw [hC_get_of_G' h₁ h₁', hC_get_of_G' h₂ h₂'] at heq
      exact isProperEdgeColoring_iff_forall_adj.mp hC'.1 w z₁ z₂ h₁' h₂' heq
    · exfalso
      rw [hC_get_of_G' h₁ h₁', hC_get_of_not_G' h₂ h₂'] at heq
      have hsw : s(w, z₂) = s(u, v) := ((hG_adj_iff w z₂).mp h₂).resolve_left h₂'
      have hwu : w = u ∨ w = v := by
        have := Sym2.mem_mk_left w z₂; rw [hsw, Sym2.mem_iff] at this; exact this
      rcases hwu with hwu | hwv
      · have hequ : C'.get u z₁ (hwu ▸ h₁') = c₀ := by subst hwu; exact heq
        by_cases ha : 1 < a
        · have hle : a ≤ C'.get u z₁ (hwu ▸ h₁') := C'.minIncidentColor_le_of_adj (hwu ▸ h₁')
          have hc₀ : c₀ = a - 1 := ite_eq_left ha
          omega
        · exact hc₀_not_range ha ⟨s(u, z₁), G'.mem_edgeSet.mpr (hwu ▸ h₁')⟩
            (by rw [← EdgeLabeling.get_eq (C := C') u z₁ (hwu ▸ h₁'), hequ])
      · exact hv z₁ (hwv ▸ h₁')
    · exfalso
      rw [hC_get_of_not_G' h₁ h₁', hC_get_of_G' h₂ h₂'] at heq
      have hsw : s(w, z₁) = s(u, v) := ((hG_adj_iff w z₁).mp h₁).resolve_left h₁'
      have hwu : w = u ∨ w = v := by
        have := Sym2.mem_mk_left w z₁; rw [hsw, Sym2.mem_iff] at this; exact this
      rcases hwu with hwu | hwv
      · have hequ : C'.get u z₂ (hwu ▸ h₂') = c₀ := by subst hwu; exact heq.symm
        by_cases ha : 1 < a
        · have hle : a ≤ C'.get u z₂ (hwu ▸ h₂') := C'.minIncidentColor_le_of_adj (hwu ▸ h₂')
          have hc₀ : c₀ = a - 1 := ite_eq_left ha
          omega
        · exact hc₀_not_range ha ⟨s(u, z₂), G'.mem_edgeSet.mpr (hwu ▸ h₂')⟩
            (by rw [← EdgeLabeling.get_eq (C := C') u z₂ (hwu ▸ h₂'), hequ])
      · exact hv z₂ (hwv ▸ h₂')
    · have hsw₁ : s(w, z₁) = s(u, v) := ((hG_adj_iff w z₁).mp h₁).resolve_left h₁'
      have hsw₂ : s(w, z₂) = s(u, v) := ((hG_adj_iff w z₂).mp h₂).resolve_left h₂'
      rcases Sym2.eq_iff.mp (hsw₁.trans hsw₂.symm) with ⟨_, hz⟩ | ⟨_, hwz₂⟩
      · exact hz
      · exact (h₁.ne hwz₂.symm).elim
  have hord : ∀ w : V, Set.OrdConnected (C.incidentColorSet w) := by
    intro w
    by_cases hwu : w = u
    · rw [hwu]
      have hinc_eq : C.incidentColorSet u = insert c₀ (C'.incidentColorSet u) := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          by_cases hz' : G'.Adj u z
          · exact Or.inr ⟨z, hz', (hC_get_of_G' hz hz').symm⟩
          · exact Or.inl (hC_get_of_not_G' hz hz')
        · rintro (rfl | ⟨z, hz, rfl⟩)
          · have hadj : G.Adj u v := (hG_adj_iff u v).mpr (Or.inr rfl)
            exact ⟨v, hadj, hC_get_of_not_G' hadj hnot_adj⟩
          · have hadj : G.Adj u z := (hG_adj_iff u z).mpr (Or.inl hz)
            exact ⟨z, hadj, hC_get_of_G' hadj hz⟩
      rw [hinc_eq]
      by_cases hiso : G'.IsIsolated u
      · rw [(C'.incidentColorSet_eq_empty_iff u).mpr hiso]
        have heq : insert c₀ (∅ : Set ℕ) = {c₀} := by ext x; simp
        rw [heq]; exact Set.ordConnected_singleton
      · have hIcc := hC'.isIntervalEdgeColoring.incidentColorSet_eq_Icc hiso
        have ha_ge : 1 ≤ a := hC'.one_le_minIncidentColor hiso
        have hab : a ≤ C'.maxIncidentColor u :=
          C'.minIncidentColor_le_maxIncidentColor
            (hC'.isIntervalEdgeColoring.finite_incidentColorSet u)
        rw [hIcc]
        have hIcc_ins : insert c₀ (Set.Icc a (C'.maxIncidentColor u)) =
            Set.Icc c₀ (C'.maxIncidentColor u) := by
          ext c
          simp only [Set.mem_insert_iff, Set.mem_Icc]
          by_cases ha : 1 < a
          · have hc₀ : c₀ = a - 1 := ite_eq_left ha; omega
          · have hc₀ : c₀ = 0 := ite_eq_right ha
            have ha1 : a = 1 := by omega
            omega
        rw [hIcc_ins]
        exact Set.ordConnected_Icc
    · by_cases hwv : w = v
      · rw [hwv]
        have hinc_eq : C.incidentColorSet v = {c₀} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact hC_get_of_not_G' hz fun h ↦ hv z h
          · rintro rfl
            have hadj : G.Adj v u := (hG_adj_iff v u).mpr (Or.inr Sym2.eq_swap)
            exact ⟨u, hadj, hC_get_of_not_G' hadj fun h ↦ hv u h⟩
        rw [hinc_eq]
        exact Set.ordConnected_singleton
      · have hinc_eq : C.incidentColorSet w = C'.incidentColorSet w := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨z, hz, rfl⟩
            have hz' : G'.Adj w z := by
              rcases (hG_adj_iff w z).mp hz with h | h
              · exact h
              · exfalso; have hmem := Sym2.mem_mk_left w z
                rw [h, Sym2.mem_iff] at hmem; exact hmem.elim hwu hwv
            exact ⟨z, hz', (hC_get_of_G' hz hz').symm⟩
          · rintro ⟨z, hz, rfl⟩
            have hadj : G.Adj w z := (hG_adj_iff w z).mpr (Or.inl hz)
            exact ⟨z, hadj, hC_get_of_G' hadj hz⟩
        rw [hinc_eq]
        exact hC'.2.2 w
  have hrange_ins : Set.range C = insert c₀ (Set.range C') := by
    ext c
    simp only [Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      by_cases h' : G'.Adj x y
      · refine Or.inr ⟨⟨s(x, y), h'⟩, ?_⟩
        rw [← EdgeLabeling.get_eq (C := C) x y he, ← EdgeLabeling.get_eq (C := C') x y h']
        exact (hC_get_of_G' he h').symm
      · refine Or.inl ?_
        rw [← EdgeLabeling.get_eq (C := C) x y he]
        exact hC_get_of_not_G' he h'
    · rintro (rfl | ⟨⟨e, he⟩, rfl⟩)
      · have hadj : G.Adj u v := (hG_adj_iff u v).mpr (Or.inr rfl)
        refine ⟨⟨s(u, v), hadj⟩, ?_⟩
        rw [← EdgeLabeling.get_eq (C := C) u v hadj]
        exact hC_get_of_not_G' hadj hnot_adj
      · induction e using Sym2.ind with | _ x y =>
        have hadj : G.Adj x y := (hG_adj_iff x y).mpr (Or.inl he)
        refine ⟨⟨s(x, y), hadj⟩, ?_⟩
        rw [← EdgeLabeling.get_eq (C := C) x y hadj, ← EdgeLabeling.get_eq (C := C') x y he]
        exact hC_get_of_G' hadj he
  by_cases ha : 1 < a
  · have hiso : ¬ G'.IsIsolated u := fun h ↦ by
      have ha0 : a = 0 := C'.minIncidentColor_eq_zero_of_isIsolated h; omega
    have hle_max : a ≤ C'.maxIncidentColor u :=
      C'.minIncidentColor_le_maxIncidentColor (hC'.isIntervalEdgeColoring.finite_incidentColorSet u)
    have hmax_le : C'.maxIncidentColor u ≤ t := hC'.maxIncidentColor_le u
    have hc₀_mem : c₀ ∈ Set.range C' := by
      rw [hC'.2.1, Set.mem_Ico]; have hc₀ : c₀ = a - 1 := ite_eq_left ha; omega
    refine ⟨t, ht, C, hproper, ⟨1, ?_⟩, hord⟩
    rw [hrange_ins, Set.insert_eq_of_mem hc₀_mem, hC'.2.1]
  · have hc₀ : c₀ = 0 := ite_eq_right ha
    refine ⟨t + 1, Nat.succ_pos t, C, hproper, ⟨0, ?_⟩, hord⟩
    rw [hrange_ins, hc₀, hC'.2.1]
    ext c; simp only [Set.mem_insert_iff, Set.mem_Ico, zero_add]; omega

/-- Adding a pendant edge `{u, v}` where `v` is isolated in `G'` (which is either `⊥` or interval
colorable) yields an interval-colorable graph. -/
theorem isIntervalColorable_sup_fromEdgeSet_singleton_of_eq_bot_or {G' : SimpleGraph V}
    (hG' : G' = ⊥ ∨ G'.IsIntervalColorable) {u v : V} (huv : u ≠ v) (hv : G'.IsIsolated v) :
    (G' ⊔ fromEdgeSet {s(u, v)}).IsIntervalColorable := by
  rcases hG' with rfl | hG'
  · rw [bot_sup_eq]; exact isIntervalColorable_fromEdgeSet_singleton huv
  · exact hG'.insert_pendant_edge huv hv

private lemma exists_degree_eq_one_of_isAcyclic_ne_bot [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) (hne : F ≠ ⊥) :
    ∃ v u : V, F.Adj v u ∧ F.neighborFinset v = {u} := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ ¬ F.IsIsolated v
  have hSne : S.Nonempty := by
    rw [← edgeSet_nonempty] at hne
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ a b =>
    have hab : F.Adj a b := F.mem_edgeSet.mp he
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.not_isIsolated_left⟩⟩
  have : Nonempty S := hSne.coe_sort
  let FS := F.induce (S : Set V)
  have hFS : FS.IsAcyclic := hF.induce (S : Set V)
  obtain ⟨⟨v, hvS⟩, hdeg⟩ := hFS.exists_degree_le_one
  have hvnot : ¬ F.IsIsolated v := by simpa [S] using hvS
  obtain ⟨u, huv⟩ := exists_adj_iff_not_isIsolated.mpr hvnot
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.not_isIsolated_right⟩
  have hFS_adj : FS.Adj ⟨v, hvS⟩ ⟨u, huS⟩ := huv
  have hFS_deg_pos : 1 ≤ FS.degree ⟨v, hvS⟩ := by
    rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
    exact ⟨⟨u, huS⟩, (mem_neighborFinset FS _ _).mpr hFS_adj⟩
  have hFS_deg_eq : FS.degree ⟨v, hvS⟩ = 1 := le_antisymm hdeg hFS_deg_pos
  refine ⟨v, u, huv, Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_neighborFinset F v u).mpr huv,
    fun w hw ↦ ?_⟩⟩
  have hvw : F.Adj v w := (mem_neighborFinset F v w).mp hw
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw.not_isIsolated_right⟩
  have h1 : ⟨u, huS⟩ ∈ FS.neighborFinset ⟨v, hvS⟩ := (mem_neighborFinset FS _ _).mpr hFS_adj
  have h2 : ⟨w, hwS⟩ ∈ FS.neighborFinset ⟨v, hvS⟩ := (mem_neighborFinset FS _ _).mpr hvw
  rw [← card_neighborFinset_eq_degree] at hFS_deg_eq
  exact congrArg Subtype.val (Finset.card_le_one.mp hFS_deg_eq.le ⟨w, hwS⟩ h2 ⟨u, huS⟩ h1)

/-- Every nonempty finite forest (acyclic simple graph with at least one edge) is interval
colorable. -/
theorem IsAcyclic.isIntervalColorable [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    (hne : F ≠ ⊥) : F.IsIntervalColorable := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  suffices h : ∀ m : ℕ, ∀ F : SimpleGraph V,
      F.IsAcyclic → F ≠ ⊥ → F.edgeSet.ncard = m → F.IsIntervalColorable from
    h F.edgeSet.ncard F hF hne rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hG hGne hm
    obtain ⟨v, u, hvu, hns⟩ := exists_degree_eq_one_of_isAcyclic_ne_bot hG hGne
    let G' := G.deleteEdges {s(u, v)}
    have hiso : G'.IsIsolated v := fun w hw ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hw
      have hwu : w = u := by
        rw [← Finset.mem_singleton, ← hns, mem_neighborFinset]; exact hw.1
      subst hwu; exact hw.2 Sym2.eq_swap
    have hG_eq : G = G' ⊔ fromEdgeSet {s(u, v)} := by
      ext x y
      rw [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
      refine ⟨fun hxy ↦ if heq : s(x, y) = s(u, v) then Or.inr ⟨heq, hxy.ne⟩
        else Or.inl ⟨hxy, heq⟩, ?_⟩
      rintro (⟨hxy, _⟩ | ⟨heq, _⟩)
      · exact hxy
      · rw [← mem_edgeSet, heq, mem_edgeSet]; exact hvu.symm
    have hlt : G'.edgeSet.ncard < m := by
      rw [← hm, ← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
      · rw [mem_edgeFinset] at he ⊢; exact edgeSet_mono (deleteEdges_le {s(u, v)}) he
      · have hmem : s(u, v) ∈ G'.edgeFinset := by
          rw [heq, mem_edgeFinset]; exact hvu.symm
        simp [G', mem_edgeFinset, mem_edgeSet] at hmem
    have hG'_col : G' = ⊥ ∨ G'.IsIntervalColorable := by
      by_cases hbot : G' = ⊥
      · exact Or.inl hbot
      · exact Or.inr (ih G'.edgeSet.ncard hlt G' (IsAcyclic.anti (deleteEdges_le _) hG) hbot rfl)
    rw [hG_eq]
    exact isIntervalColorable_sup_fromEdgeSet_singleton_of_eq_bot_or hG'_col hvu.ne' hiso

/-- The interval thickness of any finite simple graph is at most its forest arboricity. -/
theorem intervalThickness_le_arboricity [Finite V] (G : SimpleGraph V) :
    G.intervalThickness ≤ arboricity G := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := arboricity_le_iff.mp (le_refl (arboricity G))
  refine intervalThickness_le_of_cover_or_bot F (fun i ↦ ?_) hLe hSup hDisj
  by_cases hbot : F i = ⊥
  · exact Or.inl hbot
  · exact Or.inr ((hAcyc i).isIntervalColorable hbot)

/-- A finite supremum of `⊥` or interval-colorable subgraphs with pairwise disjoint active vertex
supports (and at least one non-`⊥` term) is interval colorable. -/
theorem isIntervalColorable_iSup_of_pairwise_disjoint_support [Finite ι] {H : ι → SimpleGraph V}
    (hsupp : ∀ i j v, i ≠ j → ¬ (H i).IsIsolated v → (H j).IsIsolated v)
    (hcol : ∀ i, H i = ⊥ ∨ (H i).IsIntervalColorable) (hne : ∃ i, H i ≠ ⊥) :
    (⨆ i, H i).IsIntervalColorable := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let G := ⨆ i, H i
  let S : Finset ι := Finset.univ.filter fun i ↦ H i ≠ ⊥
  have hSne : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hex : ∀ i : ι, ∃ t : ℕ, ∃ C : (H i).EdgeLabeling ℕ,
      (H i = ⊥ ∧ t = 0) ∨ (0 < t ∧ (H i).IsNormalizedIntervalEdgeColoring t C) := by
    intro i
    rcases hcol i with hbot | hicol
    · refine ⟨0, EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl), Or.inl ⟨hbot, rfl⟩⟩
    · obtain ⟨t, ht, C₀, hC₀⟩ := hicol
      obtain ⟨C, hC⟩ := hC₀.exists_isNormalizedIntervalEdgeColoring ht
      exact ⟨t, C, Or.inr ⟨ht, hC⟩⟩
  let t : ι → ℕ := fun i ↦ (hex i).choose
  let Cᵢ : ∀ i : ι, (H i).EdgeLabeling ℕ := fun i ↦ (hex i).choose_spec.choose
  have hCᵢ : ∀ i : ι,
      (H i = ⊥ ∧ t i = 0) ∨ (0 < t i ∧ (H i).IsNormalizedIntervalEdgeColoring (t i) (Cᵢ i)) :=
    fun i ↦ (hex i).choose_spec.choose_spec
  have huniq : ∀ {i j : ι} {u v : V}, (H i).Adj u v → (H j).Adj u v → i = j := by
    intro i j u v hi hj
    by_contra hne_ij
    exact (hsupp i j u hne_ij hi.not_isIsolated_left) v hj
  have hchoose_adj : ∀ {u v : V}, G.Adj u v → ∃ i : ι, (H i).Adj u v := fun h ↦ iSup_adj.mp h
  let Cfun : ∀ u v : V, G.Adj u v → ℕ := fun u v h ↦
    let i := (hchoose_adj h).choose
    (Cᵢ i).get u v (hchoose_adj h).choose_spec
  have hCfun_eq : ∀ {u v : V} (h : G.Adj u v) {i : ι} (hi : (H i).Adj u v),
      Cfun u v h = (Cᵢ i).get u v hi := by
    intro u v h i hi
    dsimp only [Cfun]
    have heq : (hchoose_adj h).choose = i := huniq (hchoose_adj h).choose_spec hi
    cases heq; rfl
  have hsym : ∀ (u v : V) (h : G.Adj u v), Cfun v u h.symm = Cfun u v h := by
    intro u v h
    obtain ⟨i, hi⟩ := hchoose_adj h
    rw [hCfun_eq h.symm hi.symm, hCfun_eq h hi, EdgeLabeling.get_comm]
  let C : G.EdgeLabeling ℕ := EdgeLabeling.mk Cfun hsym
  have hC_get : ∀ {u v : V} (h : G.Adj u v) {i : ι} (hi : (H i).Adj u v),
      C.get u v h = (Cᵢ i).get u v hi := fun {u v} h {i} hi ↦ by
    change Cfun u v h = (Cᵢ i).get u v hi
    exact hCfun_eq h hi
  let T : ℕ := S.sup t
  obtain ⟨iₘ, hiₘS, hT_eq⟩ := Finset.exists_mem_eq_sup S hSne t
  have hS_pos : ∀ i ∈ S, 0 < t i ∧ (H i).IsNormalizedIntervalEdgeColoring (t i) (Cᵢ i) := by
    intro i hi
    rcases hCᵢ i with ⟨hbot, _⟩ | hok
    · exact ((Finset.mem_filter.mp hi).2 hbot).elim
    · exact hok
  have hT_pos : 0 < T := by dsimp only [T]; rw [hT_eq]; exact (hS_pos iₘ hiₘS).1
  refine ⟨T, hT_pos, C, ?_, ⟨1, ?_⟩, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    obtain ⟨i₁, hi₁⟩ := hchoose_adj h₁
    obtain ⟨i₂, hi₂⟩ := hchoose_adj h₂
    have heqi : i₁ = i₂ := by
      by_contra hne_ij
      exact (hsupp i₁ i₂ v hne_ij hi₁.not_isIsolated_left) w₂ hi₂
    subst heqi
    change C.get v w₁ h₁ = C.get v w₂ h₂ at heq
    rw [hC_get h₁ hi₁, hC_get h₂ hi₂] at heq
    exact isProperEdgeColoring_iff_forall_adj.mp (hS_pos i₁ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i₁, fun hbot ↦ by simp [hbot] at hi₁⟩)).2.1 v w₁ w₂ hi₁ hi₂ heq
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      have he' : G.Adj u v := he
      obtain ⟨i, hi⟩ := hchoose_adj he'
      have hiS : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, fun hbot ↦ by simp [hbot] at hi⟩
      have hnorm := (hS_pos i hiS).2
      have hget : C ⟨s(u, v), he⟩ = (Cᵢ i) ⟨s(u, v), hi⟩ := by
        rw [← EdgeLabeling.get_eq (C := C) u v he, ← EdgeLabeling.get_eq (C := Cᵢ i) u v hi]
        exact hC_get he' hi
      rw [hget]
      have hmem : (Cᵢ i) ⟨s(u, v), hi⟩ ∈ Set.Ico 1 (1 + t i) :=
        hnorm.2.1 ▸ Set.mem_range_self _
      have hle : t i ≤ T := Finset.le_sup hiS
      rw [Set.mem_Ico] at hmem ⊢; omega
    · intro c hc
      dsimp only [T] at hc; rw [hT_eq] at hc
      have hmem : c ∈ Set.range (Cᵢ iₘ) := by rw [(hS_pos iₘ hiₘS).2.2.1]; exact hc
      obtain ⟨⟨e, he⟩, rfl⟩ := hmem
      induction e using Sym2.ind with | _ u v =>
      have he' : (H iₘ).Adj u v := he
      have heG : G.Adj u v := iSup_adj.mpr ⟨iₘ, he'⟩
      refine ⟨⟨s(u, v), heG⟩, ?_⟩
      rw [← EdgeLabeling.get_eq (C := C) u v heG, ← EdgeLabeling.get_eq (C := Cᵢ iₘ) u v he']
      exact hC_get heG he'
  · intro v
    by_cases hiso : G.IsIsolated v
    · rw [(C.incidentColorSet_eq_empty_iff v).mpr hiso]; exact Set.ordConnected_empty
    · obtain ⟨u₀, hu₀⟩ := exists_adj_iff_not_isIsolated.mpr hiso
      obtain ⟨i₀, hi₀⟩ := hchoose_adj hu₀
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i₀, fun hbot ↦ by simp [hbot] at hi₀⟩
      have hinc_eq : C.incidentColorSet v = (Cᵢ i₀).incidentColorSet v := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff]
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨j, hj⟩ := hchoose_adj hw
          have heq : j = i₀ := by
            by_contra hne_j
            exact (hsupp j i₀ v hne_j hj.not_isIsolated_left) u₀ hi₀
          subst heq
          exact ⟨w, hj, (hC_get hw hj).symm⟩
        · rintro ⟨w, hw, rfl⟩
          have hwG : G.Adj v w := iSup_adj.mpr ⟨i₀, hw⟩
          exact ⟨w, hwG, hC_get hwG hw⟩
      rw [hinc_eq]
      exact (hS_pos i₀ hi₀S).2.2.2 v

/-- For subgraphs `H : ι → SimpleGraph V` (`[Fintype ι]`) with pairwise disjoint active vertex
supports, `(⨆ i, H i).intervalThickness ≤ Finset.univ.sup fun i ↦ (H i).intervalThickness`. -/
theorem intervalThickness_iSup_le_of_pairwise_disjoint_support [Finite V] [Fintype ι]
    {H : ι → SimpleGraph V}
    (hsupp : ∀ i j v, i ≠ j → ¬ (H i).IsIsolated v → (H j).IsIsolated v) :
    (⨆ i, H i).intervalThickness ≤ Finset.univ.sup fun i ↦ (H i).intervalThickness := by
  classical
  let k : ℕ := Finset.univ.sup fun i ↦ (H i).intervalThickness
  have hex : ∀ i : ι, ∃ F : Fin k → SimpleGraph V,
      (∀ j, F j = ⊥ ∨ (F j).IsIntervalColorable) ∧ (∀ j, F j ≤ H i) ∧ (⨆ j, F j = H i) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (F j₁).edgeSet (F j₂).edgeSet) := fun i ↦
    intervalThickness_le_iff_exists_or_bot.mp
      (Finset.le_sup (f := fun i ↦ (H i).intervalThickness) (Finset.mem_univ i))
  let F : ι → Fin k → SimpleGraph V := fun i ↦ (hex i).choose
  have hF : ∀ i,
      (∀ j, F i j = ⊥ ∨ (F i j).IsIntervalColorable) ∧ (∀ j, F i j ≤ H i) ∧
        (⨆ j, F i j = H i) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (F i j₁).edgeSet (F i j₂).edgeSet) :=
    fun i ↦ (hex i).choose_spec
  let G' : Fin k → SimpleGraph V := fun j ↦ ⨆ i : ι, F i j
  refine intervalThickness_le_of_cover_or_bot G' (fun j ↦ ?_) (fun j ↦ ?_) ?_ (fun j₁ j₂ hj ↦ ?_)
  · by_cases hne : ∃ i, F i j ≠ ⊥
    · refine Or.inr (isIntervalColorable_iSup_of_pairwise_disjoint_support (fun i₁ i₂ v hii hv ↦ ?_)
        (fun i ↦ (hF i).1 j) hne)
      have hvH : ¬ (H i₁).IsIsolated v := fun h ↦ hv fun w hw ↦ h w ((hF i₁).2.1 j hw)
      have hvH₂ : (H i₂).IsIsolated v := hsupp i₁ i₂ v hii hvH
      exact fun w hw ↦ hvH₂ w ((hF i₂).2.1 j hw)
    · push Not at hne
      left
      ext u v
      simp only [G', iSup_adj, bot_adj, iff_false]
      rintro ⟨i, hi⟩
      rw [hne i] at hi
      exact hi
  · exact iSup_le fun i ↦ ((hF i).2.1 j).trans (le_iSup H i)
  · rw [iSup_comm]
    exact iSup_congr fun i ↦ (hF i).2.2.1
  · dsimp only
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, iSup_adj] at he₁ he₂
    obtain ⟨i₁, hi₁⟩ := he₁
    obtain ⟨i₂, hi₂⟩ := he₂
    by_cases hii : i₁ = i₂
    · subst hii
      exact Set.disjoint_left.mp ((hF i₁).2.2.2 hj)
        ((F i₁ j₁).mem_edgeSet.mpr hi₁) ((F i₁ j₂).mem_edgeSet.mpr hi₂)
    · have hu₁ : ¬ (H i₁).IsIsolated u := ((hF i₁).2.1 j₁ hi₁).not_isIsolated_left
      have hu₂ : (H i₂).IsIsolated u := hsupp i₁ i₂ u hii hu₁
      exact hu₂ v ((hF i₂).2.1 j₂ hi₂)

end ForestAndDisjointUnion

end SimpleGraph
