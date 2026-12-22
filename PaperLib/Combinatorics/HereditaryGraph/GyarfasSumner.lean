module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Forest Embeddings and the Multicolour Gyárfás–Sumner Conjecture

This module extends the $\chi$-boundedness foundations of
`PaperLib.Combinatorics.HereditaryGraph.ChiBounded` with forest-to-tree induced embeddings,
forest and clique-bound reformulations of `SimpleGraph.GyarfasSumnerConjecture`, monochromatic
induced-subgraph freeness for `SimpleGraph.EdgeLabeling`, and the canonical open multicolour
Gyárfás–Sumner conjecture (`SimpleGraph.GyarfasSumnerMulticolourConjecture`).

## Main declarations

- **Forest-to-tree induced embeddings**:
  `SimpleGraph.IsAcyclic.exists_isTree_option_isIndContained`,
  `SimpleGraph.IsAcyclic.exists_isTree_isIndContained`,
  `SimpleGraph.IsAcyclic.exists_isTree_isIndContained_two_le`,
  `SimpleGraph.exists_isTree_forall_isIndContained_of_isAcyclic`.
- **Forest equivalences for the Gyárfás–Sumner Conjecture**:
  `SimpleGraph.gyarfasSumnerConjecture_iff_isAcyclic`,
  `SimpleGraph.gyarfasSumnerConjecture_iff_forall_cliqueFree`,
  `SimpleGraph.GyarfasSumnerConjecture.isChiBoundedFor_of_isAcyclic`,
  `SimpleGraph.GyarfasSumnerConjecture.exists_chromaticNumber_le_of_isAcyclic`.
- **Monochromatic induced-subgraph freeness for edge labelings**:
  `SimpleGraph.EdgeLabeling.induce`, `SimpleGraph.EdgeLabeling.induce_def`,
  `SimpleGraph.EdgeLabeling.get_induce`,
  `SimpleGraph.EdgeLabeling.IsMonochromaticEmbedding`,
  `SimpleGraph.EdgeLabeling.isMonochromaticEmbedding_def`,
  `SimpleGraph.EdgeLabeling.HasMonochromaticIndCopy`,
  `SimpleGraph.EdgeLabeling.hasMonochromaticIndCopy_def`,
  `SimpleGraph.EdgeLabeling.IsMonochromaticIndFree`,
  `SimpleGraph.EdgeLabeling.isMonochromaticIndFree_def`,
  `SimpleGraph.EdgeLabeling.isMonochromaticIndFree_iff`,
  `SimpleGraph.EdgeLabeling.IsMonochromaticIndFree.mono_right`,
  `SimpleGraph.EdgeLabeling.IsMonochromaticIndFree.induce`,
  `SimpleGraph.EdgeLabeling.isMonochromaticIndFree_congr`.
- **Multicolour Gyárfás–Sumner Conjecture**:
  `SimpleGraph.GyarfasSumnerMulticolourConjectureAt`,
  `SimpleGraph.gyarfasSumnerMulticolourConjectureAt_def`,
  `SimpleGraph.gyarfasSumnerMulticolourConjectureAt_zero`,
  `SimpleGraph.gyarfasSumnerMulticolourConjectureAt_one_iff`,
  `SimpleGraph.GyarfasSumnerMulticolourConjectureAt.anti`,
  `SimpleGraph.gyarfasSumnerMulticolourConjectureAt_iff_isTree`,
  `SimpleGraph.GyarfasSumnerMulticolourConjectureAt.exists_chromaticNumber_le`,
  `SimpleGraph.GyarfasSumnerMulticolourConjectureAt.exists_chromaticNumber_le_of_card_le`,
  `SimpleGraph.GyarfasSumnerMulticolourConjectureAt.exists_chromaticNumber_le_of_forall_isAcyclic`,
  `SimpleGraph.GyarfasSumnerMulticolourConjecture`,
  `SimpleGraph.gyarfasSumnerMulticolourConjecture_def`,
  `SimpleGraph.GyarfasSumnerMulticolourConjecture.at`,
  `SimpleGraph.GyarfasSumnerMulticolourConjecture.gyarfasSumnerConjecture`,
  `SimpleGraph.GyarfasSumnerMulticolourConjecture.exists_chromaticNumber_le`.
- **Nontrivial positive and negative witnesses**:
  `SimpleGraph.cycleFourAlternatingLabeling`,
  `SimpleGraph.cycleFourAlternatingLabeling_isMonochromaticIndFree_pathGraph_three`,
  `SimpleGraph.not_const_isMonochromaticIndFree_cycleGraph_four_pathGraph_three`,
  `SimpleGraph.exists_top_fin_three_edgeLabeling_labelGraph_pathGraph_three_and_free`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Trees and near-linear stable sets*, arXiv:2409.09397
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Forest-to-Tree Induced Embeddings -/

section ForestToTree

private lemma not_reachable_of_closed {α : Type*} {G : SimpleGraph α} {S : Set α} {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) (hclosed : ∀ ⦃x y : α⦄, x ∈ S → G.Adj x y → y ∈ S) :
    ¬ G.Reachable a b := by
  rintro ⟨p⟩
  have hmem : ∀ {x y : α} (q : G.Walk x y), x ∈ S → y ∈ S := by
    intro x y q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun hx ↦ ih (hclosed hx hadj)
  exact hb (hmem p ha)

private noncomputable def forestRootTree {W : Type*} (H : SimpleGraph W) :
    SimpleGraph (Option W) where
  Adj x y :=
    match x, y with
    | some u, some v => H.Adj u v
    | none, some v => v = (H.connectedComponentMk v).out
    | some u, none => u = (H.connectedComponentMk u).out
    | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact h
    · exact H.loopless.irrefl _ h⟩

private def forestRootTree_some_embedding {W : Type*} (H : SimpleGraph W) :
    H ↪g forestRootTree H where
  toFun := some
  inj' := Option.some_injective W
  map_rel_iff' := Iff.rfl

private lemma connected_forestRootTree {W : Type*} (H : SimpleGraph W) :
    (forestRootTree H).Connected := by
  have hreach_root : ∀ x : Option W, (forestRootTree H).Reachable none x := by
    rintro (_ | v)
    · exact Reachable.refl none
    · let r : W := (H.connectedComponentMk v).out
      have hmk_r : H.connectedComponentMk r = H.connectedComponentMk v := Quot.out_eq _
      have hrep_r : r = (H.connectedComponentMk r).out := by rw [hmk_r]
      have hadj : (forestRootTree H).Adj none (some r) := hrep_r
      have hrv : H.Reachable r v := ConnectedComponent.exact hmk_r
      exact hadj.reachable.trans (hrv.map (forestRootTree_some_embedding H).toHom)
  exact ⟨fun x y ↦ (hreach_root x).symm.trans (hreach_root y)⟩

private lemma isBridge_forestRootTree_none_some {W : Type*} (H : SimpleGraph W) {r : W}
    (hr : r = (H.connectedComponentMk r).out) :
    (forestRootTree H).IsBridge s(none, some r) := by
  rw [isBridge_iff, reachable_comm]
  let c₀ : H.ConnectedComponent := H.connectedComponentMk r
  let S : Set (Option W) := {z | ∃ w : W, z = some w ∧ H.connectedComponentMk w = c₀}
  refine not_reachable_of_closed (S := S) ⟨r, rfl, rfl⟩ (by rintro ⟨_, h, _⟩; cases h) ?_
  rintro x y ⟨u, rfl, hu⟩ ⟨hadj, hne⟩
  rcases y with _ | v
  · have hrep : u = (H.connectedComponentMk u).out := hadj
    have hur : u = r := by rw [hrep, hu, ← hr]
    exact (hne (by simp [hur])).elim
  · have huv : H.Adj u v := hadj
    exact ⟨v, rfl, (ConnectedComponent.sound huv.reachable).symm.trans hu⟩

private lemma isBridge_forestRootTree_some_some {W : Type*} {H : SimpleGraph W} (hH : H.IsAcyclic)
    {u v : W} (huv : H.Adj u v) :
    (forestRootTree H).IsBridge s(some u, some v) := by
  rw [isBridge_iff]
  have hbridge : ¬ (H.deleteEdges {s(u, v)}).Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hH huv)
  let H' : SimpleGraph W := H.deleteEdges {s(u, v)}
  let r : W := (H.connectedComponentMk u).out
  have hnot_both : ¬ H'.Reachable u r ∨ ¬ H'.Reachable v r := by
    by_contra h
    push Not at h
    exact hbridge (h.1.trans h.2.symm)
  have hclosed_side : ∀ {a b : W}, H.connectedComponentMk a = H.connectedComponentMk u →
      ¬ H'.Reachable a b → ¬ H'.Reachable a r →
      ¬ ((forestRootTree H).deleteEdges {s(some u, some v)}).Reachable (some a) (some b) := by
    intro a b ha_comp hab har
    let S : Set (Option W) := {z | ∃ w : W, z = some w ∧ H'.Reachable a w}
    refine not_reachable_of_closed (S := S) ⟨a, rfl, Reachable.refl a⟩
      (by rintro ⟨w, hw, hreach⟩; exact hab (Option.some.inj hw ▸ hreach)) ?_
    rintro x y ⟨w, rfl, hreach⟩ ⟨hadj, hne⟩
    rcases y with _ | z
    · have hw_rep : w = (H.connectedComponentMk w).out := hadj
      have hHw : H.Reachable a w := hreach.mono (deleteEdges_le _)
      have hw_comp : H.connectedComponentMk w = H.connectedComponentMk u :=
        (ConnectedComponent.sound hHw).symm.trans ha_comp
      have hwr : w = r := by rw [hw_rep, hw_comp]
      exact (har (hwr ▸ hreach)).elim
    · have hwz : H.Adj w z := hadj
      refine ⟨z, rfl, hreach.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hwz, ?_⟩))⟩
      intro hmem
      have hne' : s(some w, some z) ∉ ({s(some u, some v)} : Set (Sym2 (Option W))) :=
        (deleteEdges_adj.mp ⟨hadj, hne⟩).2
      apply hne'
      simp only [Set.mem_singleton_iff] at hmem ⊢
      have hmap := congrArg (Sym2.map some) hmem
      simpa using hmap
  rcases hnot_both with hur | hvr
  · exact hclosed_side rfl hbridge hur
  · rw [reachable_comm]
    exact hclosed_side (ConnectedComponent.sound huv.reachable).symm
      (fun h ↦ hbridge h.symm) hvr

private lemma isTree_forestRootTree {W : Type*} {H : SimpleGraph W} (hH : H.IsAcyclic) :
    (forestRootTree H).IsTree := by
  refine ⟨connected_forestRootTree H, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rcases x with _ | u <;> rcases y with _ | v
  · exact hxy.elim
  · exact isBridge_forestRootTree_none_some H hxy
  · rw [Sym2.eq_swap]
    exact isBridge_forestRootTree_none_some H hxy
  · exact isBridge_forestRootTree_some_some hH hxy

/-- Every acyclic graph (forest) `H` on `W` embeds as an induced subgraph of a tree on
`Option W`, constructed by adjoining a root adjacent to one representative of each connected
component of `H`. -/
theorem IsAcyclic.exists_isTree_option_isIndContained {W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) : ∃ T : SimpleGraph (Option W), T.IsTree ∧ H ⊴ T :=
  ⟨forestRootTree H, isTree_forestRootTree hH, (forestRootTree_some_embedding H).isIndContained⟩

/-- Every finite acyclic graph (forest) `H` embeds as an induced subgraph of some finite tree
on `Fin n`. -/
theorem IsAcyclic.exists_isTree_isIndContained {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) : ∃ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree ∧ H ⊴ T := by
  obtain ⟨T₀, hT₀, hHT₀⟩ := hH.exists_isTree_option_isIndContained
  let e : Option W ≃ Fin (Nat.card (Option W)) := Finite.equivFin (Option W)
  let iso : T₀.comap e.symm ≃g T₀ := Iso.comap e.symm T₀
  exact ⟨Nat.card (Option W), T₀.comap e.symm, iso.isTree_iff.mpr hT₀,
    hHT₀.trans iso.symm.isIndContained⟩

/-- Every finite acyclic graph (forest) `H` embeds as an induced subgraph of some finite tree
on `Fin n` with at least two vertices (`2 ≤ n`). -/
theorem IsAcyclic.exists_isTree_isIndContained_two_le {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) : ∃ (n : ℕ) (T : SimpleGraph (Fin n)), 2 ≤ n ∧ T.IsTree ∧ H ⊴ T := by
  rcases isEmpty_or_nonempty W with hEmpty | hNonempty
  · refine ⟨2, pathGraph 2, le_rfl, isTree_pathGraph.mpr (by omega), ?_⟩
    exact ⟨⟨⟨isEmptyElim, fun x ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩⟩
  · obtain ⟨T₀, hT₀, hHT₀⟩ := hH.exists_isTree_option_isIndContained
    let e : Option W ≃ Fin (Nat.card (Option W)) := Finite.equivFin (Option W)
    let iso : T₀.comap e.symm ≃g T₀ := Iso.comap e.symm T₀
    have hcard : 2 ≤ Nat.card (Option W) := by
      have : Fintype W := Fintype.ofFinite W
      rw [Nat.card_eq_fintype_card, Fintype.card_option]
      have hpos : 0 < Fintype.card W := Fintype.card_pos
      omega
    exact ⟨Nat.card (Option W), T₀.comap e.symm, hcard, iso.isTree_iff.mpr hT₀,
      hHT₀.trans iso.symm.isIndContained⟩

private def disjointUnionGraph {ι : Type*} {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (Σ i, W i) where
  Adj a b := ∃ h : a.1 = b.1, (H b.1).Adj (h ▸ a.2) b.2
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    cases h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ ⟨_, hadj⟩
    exact (H i).loopless.irrefl u hadj⟩

private lemma isIndContained_disjointUnionGraph {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (i : ι) : H i ⊴ disjointUnionGraph H :=
  ⟨⟨⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩,
    fun {_ _} ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩⟩⟩

private lemma isAcyclic_disjointUnionGraph {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (hH : ∀ i, (H i).IsAcyclic) :
    (disjointUnionGraph H).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  rintro ⟨i, u⟩ ⟨j, v⟩ ⟨hij, huv⟩
  cases hij
  rw [isBridge_iff]
  have hbridge : ¬ ((H i).deleteEdges {s(u, v)}).Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (hH i) huv)
  let Hi' : SimpleGraph (W i) := (H i).deleteEdges {s(u, v)}
  let S : Set (Σ k, W k) := {z | ∃ h : z.1 = i, Hi'.Reachable u (h ▸ z.2)}
  refine not_reachable_of_closed (S := S) ⟨rfl, Reachable.refl u⟩
    (by rintro ⟨_, hreach⟩; exact hbridge hreach) ?_
  rintro ⟨k, x⟩ ⟨l, y⟩ ⟨hk, hreach⟩ hstep
  obtain ⟨⟨hkl, hxy⟩, hne⟩ := deleteEdges_adj.mp hstep
  cases hk
  cases hkl
  refine ⟨rfl, hreach.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hxy, ?_⟩))⟩
  intro hmem
  apply hne
  simp only [Set.mem_singleton_iff] at hmem ⊢
  have hmap := congrArg (Sym2.map (Sigma.mk k)) hmem
  simpa using hmap

/-- Any finite family of finite acyclic graphs (forests) embeds simultaneously as induced
subgraphs of a single finite tree on `Fin n` with `2 ≤ n`. -/
theorem exists_isTree_forall_isIndContained_of_isAcyclic {ι : Type*} [Finite ι]
    {W : ι → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i))
    (hH : ∀ i, (H i).IsAcyclic) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)), 2 ≤ n ∧ T.IsTree ∧ ∀ i, H i ⊴ T := by
  obtain ⟨n, T, hn, hT, hUT⟩ :=
    (isAcyclic_disjointUnionGraph H hH).exists_isTree_isIndContained_two_le
  exact ⟨n, T, hn, hT, fun i ↦ (isIndContained_disjointUnionGraph H i).trans hUT⟩

end ForestToTree

/-! ### 2. Forest Equivalences for the Gyárfás–Sumner Conjecture -/

section GyarfasSumnerForestEquiv

private lemma cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hcf : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hle : k + 1 ≤ s.card := by rw [hs.card_eq]; omega
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hle
  exact hcf t ⟨hs.isClique.subset (Finset.coe_subset.mpr hts), hcard⟩

/-- Universe-polymorphic forest elimination of `SimpleGraph.GyarfasSumnerConjecture`. -/
lemma GyarfasSumnerConjecture.isChiBoundedFor_of_isAcyclic {W : Type*} [Finite W]
    {H : SimpleGraph W} (hGS : GyarfasSumnerConjecture) (hH : H.IsAcyclic) :
    H.IsChiBoundedFor := by
  obtain ⟨_, _, hT, hHT⟩ := hH.exists_isTree_isIndContained
  exact (hGS.isChiBoundedFor hT).mono_left hHT

/-- Universe-polymorphic clique-bound elimination of `SimpleGraph.GyarfasSumnerConjecture` for
any finite acyclic graph (forest) `H`. -/
theorem GyarfasSumnerConjecture.exists_chromaticNumber_le_of_isAcyclic.{u, v}
    {W : Type u} [Finite W] {H : SimpleGraph W}
    (hGS : GyarfasSumnerConjecture) (hH : H.IsAcyclic) (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Type v) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) → G.chromaticNumber ≤ (c : ℕ∞) := by
  obtain ⟨f, hf_mono, hf⟩ := (hGS.isChiBoundedFor_of_isAcyclic hH).exists_monotone_chiBound
  refine ⟨max 1 (f k), le_max_left 1 (f k), fun V _ G hfree hcf ↦ ?_⟩
  have hbound := hf.chromaticNumber_le hfree
  have hfk : f G.cliqueNum ≤ max 1 (f k) :=
    (hf_mono (cliqueNum_le_of_cliqueFree hcf)).trans (le_max_right 1 (f k))
  exact hbound.trans (Nat.cast_le.mpr hfk)

/-- The Gyárfás–Sumner conjecture for trees is equivalent to the corresponding statement for all
finite acyclic graphs (forests). -/
theorem gyarfasSumnerConjecture_iff_isAcyclic :
    GyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic → H.IsChiBoundedFor := by
  refine ⟨fun hGS W _ H hH ↦ hGS.isChiBoundedFor_of_isAcyclic hH, fun h ↦ ?_⟩
  rw [gyarfasSumnerConjecture_def]
  exact fun W _ T hT ↦ h W T hT.isAcyclic

/-- The Gyárfás–Sumner conjecture is equivalent to the uniform chromatic-number bound over
finite induced-`H`-free, `K_{k + 1}`-free graphs for every finite acyclic graph `H` and every
`k ≥ 1`. -/
theorem gyarfasSumnerConjecture_iff_forall_cliqueFree :
    GyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic →
        ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
          G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) → G.chromaticNumber ≤ (c : ℕ∞) := by
  refine ⟨fun hGS W _ H hH k _ ↦ hGS.exists_chromaticNumber_le_of_isAcyclic hH k, fun h ↦ ?_⟩
  rw [gyarfasSumnerConjecture_iff_isAcyclic]
  intro W _ H hH
  classical
  let f : ℕ → ℕ
    | 0 => 0
    | k + 1 => (h W H hH (k + 1) (Nat.succ_pos k)).choose
  refine ⟨f, IsChiBoundedForWith.of_forall_cliqueFree_colorable fun V _ G ω hfree hcf ↦ ?_⟩
  cases ω with
  | zero =>
    have : IsEmpty V := cliqueFree_one.mp hcf
    exact Colorable.of_isEmpty 0
  | succ k =>
    have hspec := (h W H hH (k + 1) (Nat.succ_pos k)).choose_spec
    exact chromaticNumber_le_iff_colorable.mp (hspec.2 V G hfree hcf)

end GyarfasSumnerForestEquiv

/-! ### 3. Monochromatic Induced-Subgraph Freeness for Edge Labelings -/

namespace EdgeLabeling

section MonochromaticIndFree

variable {V V₁ V₂ W W₁ W₂ κ κ₁ κ₂ : Type*}
variable {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Restriction of an edge labeling `c : G.EdgeLabeling κ` to an induced subgraph `G.induce s`. -/
def induce (c : G.EdgeLabeling κ) (s : Set V) : (G.induce s).EdgeLabeling κ :=
  c.pullback (Embedding.induce s).toHom

lemma induce_def (c : G.EdgeLabeling κ) (s : Set V) :
    c.induce s = c.pullback (Embedding.induce s).toHom := rfl

@[simp, grind =]
lemma get_induce (c : G.EdgeLabeling κ) (s : Set V) (u v : s) (h : (G.induce s).Adj u v) :
    (c.induce s).get u v h = c.get u.val v.val h := rfl

lemma induce_compRight (c : G.EdgeLabeling κ₁) (σ : κ₁ → κ₂) (s : Set V) :
    (c.compRight σ).induce s = (c.induce s).compRight σ := rfl

/-- An induced embedding `f : H ↪g G` is **monochromatic** of color `a` under `c : G.EdgeLabeling κ`
if every edge of `H` maps to an edge of `G` with label `a`. -/
def IsMonochromaticEmbedding (c : G.EdgeLabeling κ) {H : SimpleGraph W} (a : κ)
    (f : H ↪g G) : Prop :=
  ∀ ⦃u v : W⦄ (h : H.Adj u v), c.get (f u) (f v) (f.map_adj_iff.mpr h) = a

lemma isMonochromaticEmbedding_def (c : G.EdgeLabeling κ) {H : SimpleGraph W} (a : κ)
    (f : H ↪g G) :
    c.IsMonochromaticEmbedding a f ↔
      ∀ ⦃u v : W⦄ (h : H.Adj u v), c.get (f u) (f v) (f.map_adj_iff.mpr h) = a := Iff.rfl

lemma IsMonochromaticEmbedding.comp_right {c : G.EdgeLabeling κ} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {a : κ} {f : H₂ ↪g G} (hf : c.IsMonochromaticEmbedding a f)
    (g : H₁ ↪g H₂) : c.IsMonochromaticEmbedding a (f.comp g) :=
  fun _ _ h ↦ hf (g.map_adj_iff.mpr h)

lemma isMonochromaticEmbedding_pullback_iff {c : G₂.EdgeLabeling κ} {H : SimpleGraph W}
    (g : G₁ ↪g G₂) (a : κ) (f : H ↪g G₁) :
    (c.pullback g.toHom).IsMonochromaticEmbedding a f ↔ c.IsMonochromaticEmbedding a (g.comp f) :=
  Iff.rfl

lemma isMonochromaticEmbedding_induce_iff {c : G.EdgeLabeling κ} {H : SimpleGraph W}
    (s : Set V) (a : κ) (f : H ↪g G.induce s) :
    (c.induce s).IsMonochromaticEmbedding a f ↔
      c.IsMonochromaticEmbedding a ((Embedding.induce s).comp f) :=
  Iff.rfl

lemma IsMonochromaticEmbedding.compRight {c : G.EdgeLabeling κ₁} {H : SimpleGraph W} {a : κ₁}
    {f : H ↪g G} (hf : c.IsMonochromaticEmbedding a f) (σ : κ₁ → κ₂) :
    (c.compRight σ).IsMonochromaticEmbedding (σ a) f :=
  fun _ _ h ↦ congrArg σ (hf h)

lemma isMonochromaticEmbedding_compRight_iff_of_injective {c : G.EdgeLabeling κ₁}
    {H : SimpleGraph W} {σ : κ₁ → κ₂} (hσ : Function.Injective σ) (a : κ₁) (f : H ↪g G) :
    (c.compRight σ).IsMonochromaticEmbedding (σ a) f ↔ c.IsMonochromaticEmbedding a f :=
  ⟨fun hf _ _ h ↦ hσ (hf h), fun hf ↦ hf.compRight σ⟩

@[simp, grind =]
lemma isMonochromaticEmbedding_compRight_equiv_iff {c : G.EdgeLabeling κ₁}
    {H : SimpleGraph W} (e : κ₁ ≃ κ₂) (a : κ₁) (f : H ↪g G) :
    (c.compRight e).IsMonochromaticEmbedding (e a) f ↔ c.IsMonochromaticEmbedding a f :=
  isMonochromaticEmbedding_compRight_iff_of_injective e.injective a f

lemma IsMonochromaticEmbedding.map_adj_labelGraph {c : G.EdgeLabeling κ} {H : SimpleGraph W}
    {a : κ} {f : H ↪g G} (hf : c.IsMonochromaticEmbedding a f) {u v : W} (h : H.Adj u v) :
    (c.labelGraph a).Adj (f u) (f v) :=
  (labelGraph_adj (f u) (f v)).mpr ⟨f.map_adj_iff.mpr h, hf h⟩

/-- An edge labeling `c : G.EdgeLabeling κ` contains a **monochromatic induced copy** of `H` of
color `a` if there exists a color-`a` monochromatic induced embedding `f : H ↪g G`. -/
def HasMonochromaticIndCopy (c : G.EdgeLabeling κ) (H : SimpleGraph W) (a : κ) : Prop :=
  ∃ f : H ↪g G, c.IsMonochromaticEmbedding a f

lemma hasMonochromaticIndCopy_def (c : G.EdgeLabeling κ) (H : SimpleGraph W) (a : κ) :
    c.HasMonochromaticIndCopy H a ↔ ∃ f : H ↪g G, c.IsMonochromaticEmbedding a f := Iff.rfl

lemma HasMonochromaticIndCopy.mono_left {c : G.EdgeLabeling κ} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {a : κ} (h : c.HasMonochromaticIndCopy H₂ a) (hsub : H₁ ⊴ H₂) :
    c.HasMonochromaticIndCopy H₁ a := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g⟩ := hsub
  exact ⟨f.comp g, hf.comp_right g⟩

lemma HasMonochromaticIndCopy.of_pullback {c : G₂.EdgeLabeling κ} {H : SimpleGraph W} {a : κ}
    {g : G₁ ↪g G₂} (h : (c.pullback g.toHom).HasMonochromaticIndCopy H a) :
    c.HasMonochromaticIndCopy H a := by
  obtain ⟨f, hf⟩ := h
  exact ⟨g.comp f, (isMonochromaticEmbedding_pullback_iff g a f).mp hf⟩

lemma HasMonochromaticIndCopy.of_induce {c : G.EdgeLabeling κ} {H : SimpleGraph W} {a : κ}
    {s : Set V} (h : (c.induce s).HasMonochromaticIndCopy H a) :
    c.HasMonochromaticIndCopy H a :=
  h.of_pullback

lemma HasMonochromaticIndCopy.compRight {c : G.EdgeLabeling κ₁} {H : SimpleGraph W} {a : κ₁}
    (h : c.HasMonochromaticIndCopy H a) (σ : κ₁ → κ₂) :
    (c.compRight σ).HasMonochromaticIndCopy H (σ a) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.compRight σ⟩

lemma HasMonochromaticIndCopy.isIndContained {c : G.EdgeLabeling κ} {H : SimpleGraph W} {a : κ}
    (h : c.HasMonochromaticIndCopy H a) : H ⊴ G :=
  let ⟨f, _⟩ := h; ⟨f⟩

/-- A monochromatic induced copy of `H` of color `a` in `G` is in particular an induced subgraph
of the color-`a` spanning subgraph `c.labelGraph a`. -/
lemma HasMonochromaticIndCopy.isIndContained_labelGraph {c : G.EdgeLabeling κ}
    {H : SimpleGraph W} {a : κ} (h : c.HasMonochromaticIndCopy H a) :
    H ⊴ c.labelGraph a := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨f.toEmbedding, fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ hf.map_adj_labelGraph hadj⟩⟩⟩
  exact f.map_adj_iff.mp (c.labelGraph_le hadj)

lemma hasMonochromaticIndCopy_congr_right (c : G.EdgeLabeling κ) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (a : κ) :
    c.HasMonochromaticIndCopy H₁ a ↔ c.HasMonochromaticIndCopy H₂ a :=
  ⟨fun h ↦ h.mono_left e.symm.isIndContained, fun h ↦ h.mono_left e.isIndContained⟩

lemma hasMonochromaticIndCopy_pullback_iso_iff (c : G₂.EdgeLabeling κ) (e : G₁ ≃g G₂)
    (H : SimpleGraph W) (a : κ) :
    (c.pullback e.toHom).HasMonochromaticIndCopy H a ↔ c.HasMonochromaticIndCopy H a := by
  refine ⟨fun h ↦ h.of_pullback (g := e.toEmbedding), fun ⟨f, hf⟩ ↦ ?_⟩
  refine ⟨e.symm.toEmbedding.comp f, fun u v h ↦ ?_⟩
  have hsimp : e (e.symm (f u)) = f u := e.apply_symm_apply (f u)
  have hsimp' : e (e.symm (f v)) = f v := e.apply_symm_apply (f v)
  have heq : (c.pullback e.toHom).get (e.symm (f u)) (e.symm (f v))
      ((e.symm.toEmbedding.comp f).map_adj_iff.mpr h) =
      c.get (f u) (f v) (f.map_adj_iff.mpr h) := by
    change c ⟨s(e (e.symm (f u)), e (e.symm (f v))), _⟩ = c ⟨s(f u, f v), _⟩
    congr 1
    exact Subtype.ext (by simp [hsimp, hsimp'])
  exact heq.trans (hf h)

lemma hasMonochromaticIndCopy_compRight_equiv_iff (c : G.EdgeLabeling κ₁) (e : κ₁ ≃ κ₂)
    (H : SimpleGraph W) (b : κ₂) :
    (c.compRight e).HasMonochromaticIndCopy H b ↔ c.HasMonochromaticIndCopy H (e.symm b) := by
  refine exists_congr fun f ↦ ?_
  rw [← isMonochromaticEmbedding_compRight_equiv_iff e (e.symm b) f, e.apply_symm_apply]

/-- Combined graph-isomorphism and palette-equivalence invariance of
`EdgeLabeling.HasMonochromaticIndCopy`. -/
lemma hasMonochromaticIndCopy_congr {c₁ : G₁.EdgeLabeling κ₁} {c₂ : G₂.EdgeLabeling κ₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (eκ : κ₁ ≃ κ₂)
    (hc : ∀ (u v : V₁) (h : G₁.Adj u v),
      eκ (c₁.get u v h) = c₂.get (eG u) (eG v) (eG.map_adj_iff.mpr h)) (a : κ₁) :
    c₁.HasMonochromaticIndCopy H₁ a ↔ c₂.HasMonochromaticIndCopy H₂ (eκ a) := by
  have heq : c₁.compRight eκ = c₂.pullback eG.toHom := EdgeLabeling.ext_get hc
  rw [← hasMonochromaticIndCopy_congr_right c₂ eH (eκ a),
    ← hasMonochromaticIndCopy_pullback_iso_iff c₂ eG H₁ (eκ a), ← heq,
    hasMonochromaticIndCopy_compRight_equiv_iff c₁ eκ H₁ (eκ a), eκ.symm_apply_apply]

/-- An edge labeling `c : G.EdgeLabeling κ` is **monochromatic induced-`H`-free** if no color
`a : κ` supports a monochromatic induced copy of `H` in `G`. -/
def IsMonochromaticIndFree (c : G.EdgeLabeling κ) (H : SimpleGraph W) : Prop :=
  ∀ a : κ, ¬ c.HasMonochromaticIndCopy H a

lemma isMonochromaticIndFree_def (c : G.EdgeLabeling κ) (H : SimpleGraph W) :
    c.IsMonochromaticIndFree H ↔ ∀ a : κ, ¬ c.HasMonochromaticIndCopy H a := Iff.rfl

@[grind =]
lemma isMonochromaticIndFree_iff (c : G.EdgeLabeling κ) (H : SimpleGraph W) :
    c.IsMonochromaticIndFree H ↔ ∀ (a : κ) (f : H ↪g G), ¬ c.IsMonochromaticEmbedding a f := by
  simp only [isMonochromaticIndFree_def, hasMonochromaticIndCopy_def, not_exists]

/-- If `H₁` is an induced subgraph of `H₂`, then every monochromatic induced-`H₁`-free edge
labeling is also monochromatic induced-`H₂`-free. -/
lemma IsMonochromaticIndFree.mono_right {c : G.EdgeLabeling κ} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hc : c.IsMonochromaticIndFree H₁) (hsub : H₁ ⊴ H₂) :
    c.IsMonochromaticIndFree H₂ :=
  fun a h ↦ hc a (h.mono_left hsub)

/-- Pulling back a monochromatic induced-`H`-free edge labeling along an induced embedding
preserves monochromatic induced-`H`-freeness. -/
lemma IsMonochromaticIndFree.pullback {c : G₂.EdgeLabeling κ} {H : SimpleGraph W}
    (hc : c.IsMonochromaticIndFree H) (g : G₁ ↪g G₂) :
    (c.pullback g.toHom).IsMonochromaticIndFree H :=
  fun a h ↦ hc a h.of_pullback

/-- Restricting a monochromatic induced-`H`-free edge labeling to an induced subgraph preserves
monochromatic induced-`H`-freeness. -/
lemma IsMonochromaticIndFree.induce {c : G.EdgeLabeling κ} {H : SimpleGraph W}
    (hc : c.IsMonochromaticIndFree H) (s : Set V) :
    (c.induce s).IsMonochromaticIndFree H :=
  hc.pullback (Embedding.induce s)

lemma IsMonochromaticIndFree.of_isInducedSubgraphFree (c : G.EdgeLabeling κ) {H : SimpleGraph W}
    (hG : G.IsInducedSubgraphFree H) : c.IsMonochromaticIndFree H :=
  fun _ h ↦ hG h.isIndContained

lemma isMonochromaticIndFree_of_isEmpty [IsEmpty κ] (c : G.EdgeLabeling κ) (H : SimpleGraph W) :
    c.IsMonochromaticIndFree H :=
  fun a ↦ isEmptyElim a

/-- On a singleton palette (`Unique κ`), monochromatic induced-`H`-freeness is equivalent to
ordinary induced-`H`-freeness of the underlying graph `G`. -/
lemma isMonochromaticIndFree_iff_isInducedSubgraphFree_of_unique [Unique κ]
    (c : G.EdgeLabeling κ) (H : SimpleGraph W) :
    c.IsMonochromaticIndFree H ↔ G.IsInducedSubgraphFree H := by
  refine ⟨fun hc hHG ↦ ?_, fun hG ↦ IsMonochromaticIndFree.of_isInducedSubgraphFree c hG⟩
  obtain ⟨f⟩ := hHG
  exact hc default ⟨f, fun _ _ _ ↦ Subsingleton.elim _ _⟩

lemma IsMonochromaticIndFree.of_compRight {c : G.EdgeLabeling κ₁} {H : SimpleGraph W}
    {σ : κ₁ → κ₂} (h : (c.compRight σ).IsMonochromaticIndFree H) :
    c.IsMonochromaticIndFree H :=
  fun a ha ↦ h (σ a) (ha.compRight σ)

/-- Post-composing an edge labeling on a nonempty palette with an injective map preserves and
reflects monochromatic induced-`H`-freeness. -/
lemma isMonochromaticIndFree_compRight_iff_of_injective [Nonempty κ₁]
    {c : G.EdgeLabeling κ₁} {H : SimpleGraph W} {σ : κ₁ → κ₂} (hσ : Function.Injective σ) :
    (c.compRight σ).IsMonochromaticIndFree H ↔ c.IsMonochromaticIndFree H := by
  refine ⟨IsMonochromaticIndFree.of_compRight, fun hc b ⟨f, hf⟩ ↦ ?_⟩
  by_cases hedge : ∃ u v : W, H.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    let a : κ₁ := c.get (f u) (f v) (f.map_adj_iff.mpr huv)
    have hσa : σ a = b := hf huv
    refine hc a ⟨f, fun x y hxy ↦ hσ ?_⟩
    exact (hf hxy).trans hσa.symm
  · push Not at hedge
    obtain ⟨a₀⟩ := ‹Nonempty κ₁›
    exact hc a₀ ⟨f, fun u v huv ↦ (hedge u v huv).elim⟩

lemma isMonochromaticIndFree_compRight_equiv_iff (c : G.EdgeLabeling κ₁) (e : κ₁ ≃ κ₂)
    (H : SimpleGraph W) :
    (c.compRight e).IsMonochromaticIndFree H ↔ c.IsMonochromaticIndFree H := by
  simp only [isMonochromaticIndFree_def, hasMonochromaticIndCopy_compRight_equiv_iff]
  exact ⟨fun h a ↦ by simpa using h (e a), fun h b ↦ h (e.symm b)⟩

lemma isMonochromaticIndFree_congr_right (c : G.EdgeLabeling κ) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    c.IsMonochromaticIndFree H₁ ↔ c.IsMonochromaticIndFree H₂ :=
  forall_congr' fun a ↦ not_congr (hasMonochromaticIndCopy_congr_right c e a)

lemma isMonochromaticIndFree_pullback_iso_iff (c : G₂.EdgeLabeling κ) (e : G₁ ≃g G₂)
    (H : SimpleGraph W) :
    (c.pullback e.toHom).IsMonochromaticIndFree H ↔ c.IsMonochromaticIndFree H :=
  forall_congr' fun a ↦ not_congr (hasMonochromaticIndCopy_pullback_iso_iff c e H a)

/-- Combined graph-isomorphism and palette-equivalence invariance of
`EdgeLabeling.IsMonochromaticIndFree`. -/
lemma isMonochromaticIndFree_congr {c₁ : G₁.EdgeLabeling κ₁} {c₂ : G₂.EdgeLabeling κ₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (eκ : κ₁ ≃ κ₂)
    (hc : ∀ (u v : V₁) (h : G₁.Adj u v),
      eκ (c₁.get u v h) = c₂.get (eG u) (eG v) (eG.map_adj_iff.mpr h)) :
    c₁.IsMonochromaticIndFree H₁ ↔ c₂.IsMonochromaticIndFree H₂ := by
  have heq : c₁.compRight eκ = c₂.pullback eG.toHom := EdgeLabeling.ext_get hc
  rw [← isMonochromaticIndFree_congr_right c₂ eH,
    ← isMonochromaticIndFree_pullback_iso_iff c₂ eG H₁, ← heq,
    isMonochromaticIndFree_compRight_equiv_iff]

end MonochromaticIndFree

end EdgeLabeling

/-! ### 4. The Multicolour Gyárfás–Sumner Conjecture -/

section MulticolourGyarfasSumner

/-- The **$t$-colour Gyárfás–Sumner conjecture**: for every finite acyclic graph (forest) `H` and
every `k ≥ 1`, there exists `c ≥ 1` such that every finite `K_{k + 1}`-free graph `G` admitting a
`Fin t`-edge-labeling with no monochromatic induced copy of `H` satisfies `χ(G) ≤ c`. -/
def GyarfasSumnerMulticolourConjectureAt (t : ℕ) : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic →
    ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 1 ≤ c ∧
      ∀ (V : Type) [Finite V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
        G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H → G.chromaticNumber ≤ (c : ℕ∞)

lemma gyarfasSumnerMulticolourConjectureAt_def (t : ℕ) :
    GyarfasSumnerMulticolourConjectureAt t ↔
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic →
        ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 1 ≤ c ∧
          ∀ (V : Type) [Finite V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
            G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H → G.chromaticNumber ≤ (c : ℕ∞) :=
  Iff.rfl

/-- The **multicolour Gyárfás–Sumner conjecture** asserts `GyarfasSumnerMulticolourConjectureAt t`
for every positive number of colours `t ≥ 1`. -/
def GyarfasSumnerMulticolourConjecture : Prop :=
  ∀ t : ℕ, 1 ≤ t → GyarfasSumnerMulticolourConjectureAt t

lemma gyarfasSumnerMulticolourConjecture_def :
    GyarfasSumnerMulticolourConjecture ↔
      ∀ t : ℕ, 1 ≤ t → GyarfasSumnerMulticolourConjectureAt t := Iff.rfl

/-- The `t = 0` case of the multicolour Gyárfás–Sumner conjecture holds unconditionally: any graph
admitting an edge labeling into `Fin 0` is edgeless and therefore `1`-colorable. -/
theorem gyarfasSumnerMulticolourConjectureAt_zero :
    GyarfasSumnerMulticolourConjectureAt 0 := by
  intro W _ H _ k _
  refine ⟨1, le_rfl, fun V _ G col _ _ ↦ ?_⟩
  have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ (col.get u v hadj).elim0
  subst hbot
  cases isEmpty_or_nonempty V
  · simp
  · rw [chromaticNumber_bot, Nat.cast_one]

/-- The `t = 1` case of the multicolour Gyárfás–Sumner conjecture is equivalent to the classical
Gyárfás–Sumner conjecture. -/
theorem gyarfasSumnerMulticolourConjectureAt_one_iff :
    GyarfasSumnerMulticolourConjectureAt 1 ↔ GyarfasSumnerConjecture := by
  rw [gyarfasSumnerMulticolourConjectureAt_def, gyarfasSumnerConjecture_iff_forall_cliqueFree]
  refine forall₄_congr fun W _ H _ ↦ forall₂_congr fun k _ ↦
    exists_congr fun c ↦ and_congr_right fun _ ↦
      forall₃_congr fun V _ G ↦ ?_
  constructor
  · intro h hfree hcf
    let col : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
    exact h col hcf
      ((EdgeLabeling.isMonochromaticIndFree_iff_isInducedSubgraphFree_of_unique col H).mpr hfree)
  · intro h col hcf hfree
    exact h ((EdgeLabeling.isMonochromaticIndFree_iff_isInducedSubgraphFree_of_unique col H).mp
      hfree) hcf

/-- Monotonicity (antitonicity) in the palette size `t`: the `t₂`-colour Gyárfás–Sumner
conjecture implies the `t₁`-colour conjecture whenever `t₁ ≤ t₂`. -/
theorem GyarfasSumnerMulticolourConjectureAt.anti {t₁ t₂ : ℕ}
    (h : GyarfasSumnerMulticolourConjectureAt t₂) (hle : t₁ ≤ t₂) :
    GyarfasSumnerMulticolourConjectureAt t₁ := by
  cases t₁ with
  | zero => exact gyarfasSumnerMulticolourConjectureAt_zero
  | succ m =>
    intro W _ H hH k hk
    obtain ⟨c, hc, hbound⟩ := h W H hH k hk
    refine ⟨c, hc, fun V _ G col hcf hfree ↦ ?_⟩
    have hfree' : (col.compRight (Fin.castLE hle)).IsMonochromaticIndFree H :=
      (EdgeLabeling.isMonochromaticIndFree_compRight_iff_of_injective
        (Fin.castLE_injective hle)).mpr hfree
    exact hbound V G (col.compRight (Fin.castLE hle)) hcf hfree'

/-- For every `t : ℕ`, `GyarfasSumnerMulticolourConjectureAt t` holds for all finite forests if
and only if it holds for all finite trees. -/
theorem gyarfasSumnerMulticolourConjectureAt_iff_isTree (t : ℕ) :
    GyarfasSumnerMulticolourConjectureAt t ↔
      ∀ (W : Type) [Finite W] (T : SimpleGraph W), T.IsTree →
        ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 1 ≤ c ∧
          ∀ (V : Type) [Finite V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
            G.CliqueFree (k + 1) → col.IsMonochromaticIndFree T → G.chromaticNumber ≤ (c : ℕ∞) := by
  refine ⟨fun h W _ T hT ↦ h W T hT.isAcyclic, fun h W _ H hH k hk ↦ ?_⟩
  obtain ⟨n, T, hT, hHT⟩ := hH.exists_isTree_isIndContained
  obtain ⟨c, hc, hbound⟩ := h (Fin n) T hT k hk
  exact ⟨c, hc, fun V _ G col hcf hfree ↦ hbound V G col hcf (hfree.mono_right hHT)⟩

/-- Universe-polymorphic elimination of `SimpleGraph.GyarfasSumnerMulticolourConjectureAt`,
handling arbitrary vertex universes and all `k : ℕ` (including `k = 0`). -/
theorem GyarfasSumnerMulticolourConjectureAt.exists_chromaticNumber_le.{u, v}
    {t : ℕ} (hM : GyarfasSumnerMulticolourConjectureAt t)
    {W : Type u} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic) (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Type v) [Finite V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
      G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H → G.chromaticNumber ≤ (c : ℕ∞) := by
  cases k with
  | zero =>
    refine ⟨1, le_rfl, fun V _ G _ hcf _ ↦ ?_⟩
    have : IsEmpty V := cliqueFree_one.mp hcf
    simp
  | succ k =>
    let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
    let isoW : H.comap eW.symm ≃g H := Iso.comap eW.symm H
    obtain ⟨c, hc, hbound⟩ := hM (Fin (Nat.card W)) (H.comap eW.symm)
      (isoW.isAcyclic_iff.mpr hH) (k + 1) (Nat.succ_pos k)
    refine ⟨c, hc, fun V _ G col hcf hfree ↦ ?_⟩
    let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let isoV : G.comap eV.symm ≃g G := Iso.comap eV.symm G
    let col' : (G.comap eV.symm).EdgeLabeling (Fin t) := col.pullback isoV.toHom
    have hcf' : (G.comap eV.symm).CliqueFree (k + 1 + 1) := hcf.comap isoV.toCopy.isContained
    have hfree' : col'.IsMonochromaticIndFree (H.comap eW.symm) := by
      rw [EdgeLabeling.isMonochromaticIndFree_congr_right col' isoW]
      exact (EdgeLabeling.isMonochromaticIndFree_pullback_iso_iff col isoV H).mpr hfree
    have hres := hbound (Fin (Nat.card V)) (G.comap eV.symm) col' hcf' hfree'
    rwa [chromaticNumber_congr isoV] at hres

/-- Universe-polymorphic elimination of `GyarfasSumnerMulticolourConjectureAt t` for an arbitrary
finite palette `κ` of cardinality at most `t`. -/
theorem GyarfasSumnerMulticolourConjectureAt.exists_chromaticNumber_le_of_card_le.{u, v, w}
    {t : ℕ} (hM : GyarfasSumnerMulticolourConjectureAt t)
    {W : Type u} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic) (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Type v) [Finite V] (G : SimpleGraph V)
      {κ : Type w} [Finite κ] (_hκ : Nat.card κ ≤ t) (col : G.EdgeLabeling κ),
      G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H → G.chromaticNumber ≤ (c : ℕ∞) := by
  obtain ⟨c, hc, hbound⟩ := hM.exists_chromaticNumber_le.{u, v} hH k
  refine ⟨c, hc, fun V _ G κ _ hκ col hcf hfree ↦ ?_⟩
  rcases isEmpty_or_nonempty κ with hEmpty | hNonempty
  · have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ isEmptyElim (col.get u v hadj)
    subst hbot
    cases isEmpty_or_nonempty V
    · simp
    · rw [chromaticNumber_bot]
      exact_mod_cast hc
  · let eκ : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
    let σ : κ → Fin t := Fin.castLE hκ ∘ eκ
    have hσ : Function.Injective σ := (Fin.castLE_injective hκ).comp eκ.injective
    have hfree' : (col.compRight σ).IsMonochromaticIndFree H :=
      (EdgeLabeling.isMonochromaticIndFree_compRight_iff_of_injective hσ).mpr hfree
    exact hbound V G (col.compRight σ) hcf hfree'

/-- Heterogeneous forest elimination: assuming `GyarfasSumnerMulticolourConjectureAt t`, for any
family of `t` finite forests `H : Fin t → SimpleGraph (W i)` and any `k : ℕ`, there exists a
uniform bound `c ≥ 1` on `χ(G)` over all finite `K_{k + 1}`-free graphs `G` equipped with a
`Fin t`-edge-labeling avoiding a color-`i` induced copy of `H i` for every `i : Fin t`. -/
theorem GyarfasSumnerMulticolourConjectureAt.exists_chromaticNumber_le_of_forall_isAcyclic.{u, v}
    {t : ℕ} (hM : GyarfasSumnerMulticolourConjectureAt t)
    {W : Fin t → Type u} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i))
    (hH : ∀ i, (H i).IsAcyclic) (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Type v) [Finite V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
      G.CliqueFree (k + 1) → (∀ i : Fin t, ¬ col.HasMonochromaticIndCopy (H i) i) →
      G.chromaticNumber ≤ (c : ℕ∞) := by
  obtain ⟨n, T, _, hT, hHT⟩ := exists_isTree_forall_isIndContained_of_isAcyclic H hH
  obtain ⟨c, hc, hbound⟩ := hM.exists_chromaticNumber_le.{0, v} hT.isAcyclic k
  refine ⟨c, hc, fun V _ G col hcf hfree ↦ hbound V G col hcf fun i hTi ↦ ?_⟩
  exact hfree i (hTi.mono_left (hHT i))

/-- Extracting `GyarfasSumnerMulticolourConjectureAt t` for every `t : ℕ` (including `t = 0`)
from `SimpleGraph.GyarfasSumnerMulticolourConjecture`. -/
lemma GyarfasSumnerMulticolourConjecture.at (hM : GyarfasSumnerMulticolourConjecture) (t : ℕ) :
    GyarfasSumnerMulticolourConjectureAt t := by
  cases t with
  | zero => exact gyarfasSumnerMulticolourConjectureAt_zero
  | succ m => exact hM (m + 1) (Nat.succ_pos m)

/-- The multicolour Gyárfás–Sumner conjecture implies the classical Gyárfás–Sumner conjecture. -/
theorem GyarfasSumnerMulticolourConjecture.gyarfasSumnerConjecture
    (hM : GyarfasSumnerMulticolourConjecture) : GyarfasSumnerConjecture :=
  gyarfasSumnerMulticolourConjectureAt_one_iff.mp (hM 1 le_rfl)

/-- Universe-polymorphic elimination of `SimpleGraph.GyarfasSumnerMulticolourConjecture`. -/
theorem GyarfasSumnerMulticolourConjecture.exists_chromaticNumber_le.{u, v}
    (hM : GyarfasSumnerMulticolourConjecture) (t : ℕ)
    {W : Type u} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic) (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Type v) [Finite V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
      G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H → G.chromaticNumber ≤ (c : ℕ∞) :=
  (hM.at t).exists_chromaticNumber_le hH k

end MulticolourGyarfasSumner

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The alternating `Fin 2`-edge-labeling of `cycleGraph 4`, assigning color `0` to `{0, 1}` and
`{2, 3}`, and color `1` to `{1, 2}` and `{3, 0}`. -/
def cycleFourAlternatingLabeling : (cycleGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun u v _ ↦ ⟨((u.val + v.val) / 2) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
    (fun u v _ ↦ by simp [Nat.add_comm])

lemma cycleFourAlternatingLabeling_def :
    cycleFourAlternatingLabeling =
      EdgeLabeling.mk
        (fun u v _ ↦ ⟨((u.val + v.val) / 2) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
        (fun u v _ ↦ by simp [Nat.add_comm]) := rfl

@[simp, grind =]
lemma get_cycleFourAlternatingLabeling (u v : Fin 4) (h : (cycleGraph 4).Adj u v) :
    cycleFourAlternatingLabeling.get u v h =
      ⟨((u.val + v.val) / 2) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := rfl

/-- Positive `[Nontrivial]` witness for `EdgeLabeling.IsMonochromaticIndFree`: the alternating
`Fin 2`-edge-labeling of `cycleGraph 4` avoids monochromatic induced copies of `pathGraph 3`
(even though `pathGraph 3 ⊴ cycleGraph 4`). -/
theorem cycleFourAlternatingLabeling_isMonochromaticIndFree_pathGraph_three :
    cycleFourAlternatingLabeling.IsMonochromaticIndFree (pathGraph 3) := by
  rw [EdgeLabeling.isMonochromaticIndFree_iff]
  intro a f hf
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hne : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have hadj01 : (cycleGraph 4).Adj (f 0) (f 1) := f.map_adj_iff.mpr h01
  have hadj12 : (cycleGraph 4).Adj (f 1) (f 2) := f.map_adj_iff.mpr h12
  have hcol : cycleFourAlternatingLabeling.get (f 0) (f 1) hadj01 =
      cycleFourAlternatingLabeling.get (f 1) (f 2) hadj12 :=
    (hf h01).trans (hf h12).symm
  rw [get_cycleFourAlternatingLabeling, get_cycleFourAlternatingLabeling] at hcol
  have hkey : ∀ (x y z : Fin 4), (cycleGraph 4).Adj x y → (cycleGraph 4).Adj y z →
      x ≠ z → ((x.val + y.val) / 2) % 2 ≠ ((y.val + z.val) / 2) % 2 := by decide
  exact hkey (f 0) (f 1) (f 2) hadj01 hadj12 hne (congrArg Fin.val hcol)

/-- Negative `[Nontrivial]` witness for `EdgeLabeling.IsMonochromaticIndFree`: every constant
`Fin 2`-edge-labeling of `cycleGraph 4` contains a monochromatic induced copy of `pathGraph 3`. -/
theorem not_const_isMonochromaticIndFree_cycleGraph_four_pathGraph_three (a : Fin 2) :
    ¬ EdgeLabeling.IsMonochromaticIndFree
        ((fun _ ↦ a) : (cycleGraph 4).EdgeLabeling (Fin 2)) (pathGraph 3) := by
  intro hfree
  let f : pathGraph 3 ↪g cycleGraph 4 :=
    ⟨⟨Fin.castLE (by omega : 3 ≤ 4), Fin.castLE_injective _⟩, fun {u v} ↦ by
      fin_cases u <;> fin_cases v <;> decide⟩
  exact hfree a ⟨f, fun _ _ _ ↦ rfl⟩

/-- Inducedness distinction witness on `[Nontrivial]` `⊤ : SimpleGraph (Fin 3)`: coloring two edges
of `K_3` with `0` and the third with `1` yields a `Fin 2`-edge-labeling that is monochromatic
induced-`pathGraph 3`-free even though its color-`0` subgraph `labelGraph 0` contains `pathGraph 3`
as an induced subgraph. -/
theorem exists_top_fin_three_edgeLabeling_labelGraph_pathGraph_three_and_free :
    ∃ col : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2),
      pathGraph 3 ⊴ col.labelGraph 0 ∧ col.IsMonochromaticIndFree (pathGraph 3) := by
  let col : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk
      (fun u v _ ↦ if u.val + v.val = 2 then (1 : Fin 2) else 0)
      (fun u v _ ↦ by simp [Nat.add_comm])
  refine ⟨col, ?_, ?_⟩
  · refine ⟨⟨⟨id, Function.injective_id⟩, fun {u v} ↦ ?_⟩⟩
    change (col.labelGraph 0).Adj u v ↔ (pathGraph 3).Adj u v
    rw [EdgeLabeling.labelGraph_adj]
    simp_rw [← EdgeLabeling.get_eq, col, EdgeLabeling.get_mk]
    fin_cases u <;> fin_cases v <;> decide
  · refine EdgeLabeling.IsMonochromaticIndFree.of_isInducedSubgraphFree col fun ⟨f⟩ ↦ ?_
    have hn02 : ¬ (pathGraph 3).Adj 0 2 := by decide
    have h02 : (⊤ : SimpleGraph (Fin 3)).Adj (f 0) (f 2) :=
      f.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    exact hn02 (f.map_adj_iff.mp h02)

end Witnesses

end SimpleGraph
