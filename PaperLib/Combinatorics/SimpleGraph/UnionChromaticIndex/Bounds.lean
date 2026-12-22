module

public import PaperLib.Combinatorics.SimpleGraph.UnionChromaticIndex.Defs

/-!
# Union Vertex-Distinguishing Edge Colorings: Bounds and Structural Lemmas

This module proves the fundamental impossibility results, power-set counting lower bounds,
spanning-subgraph extension bounds, and componentwise gluing constructions for union
vertex-distinguishing edge colorings and their empty-allowed variants.

All proofs rely only on standard Lean axioms.

## Main declarations

- `SimpleGraph.not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two`,
  `SimpleGraph.unionChromaticIndex_eq_top_of_enatCard_connectedComponent_le_two`,
  `SimpleGraph.unionChromaticIndex_eq_top_of_card_connectedComponent_le_two`,
  `SimpleGraph.not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two`,
  `SimpleGraph.emptyAllowedUnionChromaticIndex_eq_top_of_enatCard_connectedComponent_eq_two`, and
  `SimpleGraph.emptyAllowedUnionChromaticIndex_eq_top_of_card_connectedComponent_eq_two`:
  impossibility of distinguishing edge labelings in the presence of small connected components.
- `SimpleGraph.UnionEdgeColorable.card_le_two_pow_sub_one`,
  `SimpleGraph.UnionEdgeColorable.clog_le`, `SimpleGraph.clog_le_unionChromaticIndex`,
  `SimpleGraph.ceil_logb_le_unionChromaticIndex`,
  `SimpleGraph.EmptyAllowedUnionColorable.card_le_two_pow`,
  `SimpleGraph.EmptyAllowedUnionColorable.clog_le`,
  `SimpleGraph.clog_le_emptyAllowedUnionChromaticIndex`, and
  `SimpleGraph.ceil_logb_le_emptyAllowedUnionChromaticIndex`: power-set counting lower bounds.
- `SimpleGraph.UnionEdgeColorable.add_one_of_le`,
  `SimpleGraph.unionChromaticIndex_le_add_one_of_le`,
  `SimpleGraph.EmptyAllowedUnionColorable.of_le`, and
  `SimpleGraph.emptyAllowedUnionChromaticIndex_le_of_le`: spanning-subgraph extension bounds.
- `SimpleGraph.EdgeLabeling.glueComponents`, `SimpleGraph.EdgeLabeling.glueComponents_def`,
  `SimpleGraph.EdgeLabeling.glueComponents_get`,
  `SimpleGraph.EdgeLabeling.glueComponents_get_of_mem`,
  `SimpleGraph.EdgeLabeling.unionVertexColoring_glueComponents`,
  `SimpleGraph.EdgeLabeling.isEmptyAllowedUnionDistinguishing_glueComponents`, and
  `SimpleGraph.EdgeLabeling.isUnionVertexDistinguishing_glueComponents`: gluing componentwise
  edge labelings across `G.ConnectedComponent`.
-/

public section

namespace SimpleGraph

private lemma ceil_logb_two_eq_clog {m : ℕ} (hm : 0 < m) :
    ⌈Real.logb 2 (m : ℝ)⌉₊ = Nat.clog 2 m := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hm', Real.rpow_natCast,
    ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, Nat.cast_le, Nat.clog_le_iff_le_pow Nat.one_lt_two]

private lemma ceil_logb_two_natCast_add_one (n : ℕ) :
    ⌈Real.logb 2 ((n : ℝ) + 1)⌉₊ = Nat.clog 2 (n + 1) := by
  rw [← Nat.cast_add_one]
  exact ceil_logb_two_eq_clog (Nat.succ_pos n)

/-! ### 1. Small-component impossibility -/

private lemma mem_eq_or_eq_of_encard_le_two {V : Type*} {s : Set V} (hs : s.encard ≤ 2)
    {v u : V} (hv : v ∈ s) (hu : u ∈ s) (hvu : v ≠ u) {z : V} (hz : z ∈ s) :
    z = v ∨ z = u := by
  by_contra! hne
  have hsub : ({z, v, u} : Set V) ⊆ s := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have henc : ({z, v, u} : Set V).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hne.1, hne.2]),
      Set.encard_insert_of_notMem (by simp [hvu]), Set.encard_singleton]
    rfl
  have hle : (3 : ℕ∞) ≤ 2 := henc ▸ (Set.encard_le_encard hsub).trans hs
  exact absurd hle (by decide)

private lemma unionVertexColoring_eq_of_component_le_two {V α : Type*} {G : SimpleGraph V}
    (L : G.EdgeLabeling (Set α)) {C : G.ConnectedComponent} (hC : ENat.card C ≤ 2)
    {v u : V} (hv : v ∈ C.supp) (hvu : G.Adj v u) :
    L.unionVertexColoring v = L.unionVertexColoring u := by
  have hu : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hvu
  have hne : v ≠ u := G.ne_of_adj hvu
  have hsupp : C.supp.encard ≤ 2 := by simpa using hC
  have hv_only : ∀ w, G.Adj v w → w = u := fun w hvw ↦
    (mem_eq_or_eq_of_encard_le_two hsupp hv hu hne
      (C.mem_supp_of_adj_mem_supp hv hvw)).resolve_left hvw.ne'
  have hu_only : ∀ w, G.Adj u w → w = v := fun w huw ↦
    (mem_eq_or_eq_of_encard_le_two hsupp hv hu hne
      (C.mem_supp_of_adj_mem_supp hu huw)).resolve_right huw.ne'
  ext a
  simp only [EdgeLabeling.mem_unionVertexColoring_iff]
  constructor
  · rintro ⟨w, hvw, ha⟩
    cases (hv_only w hvw).symm
    refine ⟨v, hvu.symm, ?_⟩
    rwa [← L.get_comm u v hvu]
  · rintro ⟨w, huw, ha⟩
    cases (hu_only w huw).symm
    refine ⟨u, hvu, ?_⟩
    rwa [L.get_comm u v hvu]

/-- No edge labeling of `G` is union vertex-distinguishing if `G` has a connected component of
cardinality at most `2`. -/
theorem not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two {V α : Type*}
    {G : SimpleGraph V} {L : G.EdgeLabeling (Set α)}
    (hC : ∃ C : G.ConnectedComponent, ENat.card C ≤ 2) :
    ¬ L.IsUnionVertexDistinguishing := by
  rintro hL
  obtain ⟨C, hcard⟩ := hC
  obtain ⟨v, hv⟩ := C.nonempty_supp
  obtain ⟨a, ha⟩ := hL.unionVertexColoring_nonempty v
  obtain ⟨u, hvu, -⟩ := EdgeLabeling.mem_unionVertexColoring_iff.mp ha
  exact G.ne_of_adj hvu
    (hL.injective (unionVertexColoring_eq_of_component_le_two L hcard hv hvu))

/-- A graph with a connected component of cardinality at most `2` has union vertex-distinguishing
chromatic index `⊤`. -/
theorem unionChromaticIndex_eq_top_of_enatCard_connectedComponent_le_two {V : Type*}
    {G : SimpleGraph V} (hC : ∃ C : G.ConnectedComponent, ENat.card C ≤ 2) :
    G.unionChromaticIndex = ⊤ := by
  rw [unionChromaticIndex_eq_top_iff]
  intro k hk
  obtain ⟨L, hL⟩ := unionEdgeColorable_iff.mp hk
  exact not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two hC hL

/-- A finite graph with a connected component of order at most `2` has union vertex-distinguishing
chromatic index `⊤`. -/
theorem unionChromaticIndex_eq_top_of_card_connectedComponent_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hC : ∃ C : G.ConnectedComponent, Nat.card C ≤ 2) :
    G.unionChromaticIndex = ⊤ := by
  obtain ⟨C, hcard⟩ := hC
  refine unionChromaticIndex_eq_top_of_enatCard_connectedComponent_le_two ⟨C, ?_⟩
  rw [ENat.card_eq_coe_natCard]
  exact Nat.cast_le.mpr hcard

/-- No edge labeling of `G` is empty-allowed union vertex-distinguishing if `G` has a connected
component of cardinality `2`. -/
theorem not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two
    {V α : Type*} {G : SimpleGraph V} {L : G.EdgeLabeling (Set α)}
    (hC : ∃ C : G.ConnectedComponent, ENat.card C = 2) :
    ¬ L.IsEmptyAllowedUnionDistinguishing := by
  rintro hL
  obtain ⟨C, hcard⟩ := hC
  have hgt : 1 < C.supp.encard := by
    rw [C.encard_supp, hcard]
    decide
  obtain ⟨v, w, hv, hw, hvw⟩ := Set.one_lt_encard_iff.mp hgt
  obtain ⟨p⟩ := C.reachable_of_mem_supp hv hw
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hvw
  obtain ⟨u, -, hvu⟩ := adj_of_mem_walk_support p hp p.start_mem_support
  exact G.ne_of_adj hvu
    (EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff.mp hL
      (unionVertexColoring_eq_of_component_le_two L hcard.le hv hvu))

/-- A graph with a connected component of cardinality `2` has empty-allowed union
vertex-distinguishing chromatic index `⊤`. -/
theorem emptyAllowedUnionChromaticIndex_eq_top_of_enatCard_connectedComponent_eq_two {V : Type*}
    {G : SimpleGraph V} (hC : ∃ C : G.ConnectedComponent, ENat.card C = 2) :
    G.emptyAllowedUnionChromaticIndex = ⊤ := by
  rw [emptyAllowedUnionChromaticIndex_eq_top_iff]
  intro k hk
  obtain ⟨L, hL⟩ := emptyAllowedUnionColorable_iff.mp hk
  exact not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two hC hL

/-- A finite graph with a connected component of order `2` has empty-allowed union
vertex-distinguishing chromatic index `⊤`. -/
theorem emptyAllowedUnionChromaticIndex_eq_top_of_card_connectedComponent_eq_two {V : Type*}
    [Finite V] {G : SimpleGraph V} (hC : ∃ C : G.ConnectedComponent, Nat.card C = 2) :
    G.emptyAllowedUnionChromaticIndex = ⊤ := by
  obtain ⟨C, hcard⟩ := hC
  refine emptyAllowedUnionChromaticIndex_eq_top_of_enatCard_connectedComponent_eq_two ⟨C, ?_⟩
  rw [ENat.card_eq_coe_natCard]
  exact congrArg Nat.cast hcard

/-! ### 2. Counting lower bounds -/

/-- If a finite graph on `V` is union vertex-distinguishing `k`-edge-colorable, then `V` has at
most `2 ^ k - 1` vertices (the number of nonempty subsets of `Fin k`). -/
theorem UnionEdgeColorable.card_le_two_pow_sub_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : G.UnionEdgeColorable k) : Nat.card V ≤ 2 ^ k - 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨C, hC⟩ := unionEdgeColorable_iff.mp h
  let s : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  let f : V → s := fun v ↦
    ⟨(C.unionVertexColoring v).toFinset, Finset.mem_erase.mpr
      ⟨Set.toFinset_nonempty.mpr (hC.unionVertexColoring_nonempty v) |>.ne_empty,
       Finset.mem_univ _⟩⟩
  have hf : Function.Injective f := fun u v huv ↦
    hC.injective (Set.toFinset_inj.mp (Subtype.mk.inj huv))
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card V ≤ Fintype.card s := Fintype.card_le_of_injective f hf
    _ = 2 ^ k - 1 := by
      rw [Fintype.card_coe]
      simp [s]

/-- Discrete logarithm lower bound for `UnionEdgeColorable` on a finite vertex type. -/
theorem UnionEdgeColorable.clog_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.UnionEdgeColorable k) : Nat.clog 2 (Nat.card V + 1) ≤ k := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  have hle := h.card_le_two_pow_sub_one
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- Discrete logarithm lower bound `Nat.clog 2 (Nat.card V + 1) ≤ G.unionChromaticIndex` on any
finite graph `G`. -/
theorem clog_le_unionChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Nat.clog 2 (Nat.card V + 1) : ℕ∞) ≤ G.unionChromaticIndex := by
  rw [unionChromaticIndex_def]
  exact le_iInf₂ fun _ hk ↦ Nat.cast_le.mpr hk.clog_le

/-- Real base-2 ceiling logarithm lower bound `⌈Real.logb 2 (Nat.card V + 1)⌉₊ ≤
G.unionChromaticIndex` on any finite graph `G`. -/
theorem ceil_logb_le_unionChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ : ℕ∞) ≤ G.unionChromaticIndex := by
  rw [ceil_logb_two_natCast_add_one]
  exact clog_le_unionChromaticIndex G

/-- If a finite graph on `V` is empty-allowed union `k`-edge-colorable, then `V` has at most
`2 ^ k` vertices (the number of all subsets of `Fin k`). -/
theorem EmptyAllowedUnionColorable.card_le_two_pow {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : G.EmptyAllowedUnionColorable k) : Nat.card V ≤ 2 ^ k := by
  classical
  cases nonempty_fintype V
  obtain ⟨C, hC⟩ := emptyAllowedUnionColorable_iff.mp h
  let f : V → Finset (Fin k) := fun v ↦ (C.unionVertexColoring v).toFinset
  have hf : Function.Injective f := fun u v huv ↦
    EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff.mp hC (Set.toFinset_inj.mp huv)
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card V ≤ Fintype.card (Finset (Fin k)) := Fintype.card_le_of_injective f hf
    _ = 2 ^ k := by simp

/-- Discrete logarithm lower bound for `EmptyAllowedUnionColorable` on a finite vertex type. -/
theorem EmptyAllowedUnionColorable.clog_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.EmptyAllowedUnionColorable k) : Nat.clog 2 (Nat.card V) ≤ k :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr h.card_le_two_pow

/-- Discrete logarithm lower bound `Nat.clog 2 (Nat.card V) ≤ G.emptyAllowedUnionChromaticIndex`
on any finite graph `G`. -/
theorem clog_le_emptyAllowedUnionChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Nat.clog 2 (Nat.card V) : ℕ∞) ≤ G.emptyAllowedUnionChromaticIndex := by
  rw [emptyAllowedUnionChromaticIndex_def]
  exact le_iInf₂ fun _ hk ↦ Nat.cast_le.mpr hk.clog_le

/-- Real base-2 ceiling logarithm lower bound
`⌈Real.logb 2 (Nat.card V)⌉₊ ≤ G.emptyAllowedUnionChromaticIndex` on any finite nonempty graph
`G`. -/
theorem ceil_logb_le_emptyAllowedUnionChromaticIndex {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (⌈Real.logb 2 (Nat.card V : ℝ)⌉₊ : ℕ∞) ≤ G.emptyAllowedUnionChromaticIndex := by
  rw [ceil_logb_two_eq_clog Nat.card_pos]
  exact clog_le_emptyAllowedUnionChromaticIndex G

/-! ### 3. Spanning-subgraph extension -/

/-- Extending a union vertex-distinguishing `k`-edge-coloring of a spanning subgraph `F ≤ G` by
assigning `{Fin.last k}` to every edge of `G` outside `F` yields a union vertex-distinguishing
`(k + 1)`-edge-coloring of `G`. -/
theorem UnionEdgeColorable.add_one_of_le {V : Type*} {F G : SimpleGraph V} (hle : F ≤ G)
    {k : ℕ} (hF : F.UnionEdgeColorable k) : G.UnionEdgeColorable (k + 1) := by
  classical
  obtain ⟨C, hC⟩ := unionEdgeColorable_iff.mp hF
  let C' : G.EdgeLabeling (Set (Fin (k + 1))) := fun e ↦
    if he : e.val ∈ F.edgeSet then Fin.castSucc '' C ⟨e.val, he⟩ else {Fin.last k}
  have hpre : ∀ v : V, Fin.castSucc ⁻¹' (C'.unionVertexColoring v) = C.unionVertexColoring v := by
    intro v
    ext i
    simp only [Set.mem_preimage, EdgeLabeling.mem_unionVertexColoring_iff]
    constructor
    · rintro ⟨u, hGu, hi⟩
      change Fin.castSucc i ∈ C' ⟨s(v, u), hGu⟩ at hi
      dsimp only [C'] at hi
      split_ifs at hi with hFu
      · obtain ⟨j, hj, hji⟩ := hi
        obtain rfl := Fin.castSucc_injective k hji
        exact ⟨u, F.mem_edgeSet.mp hFu, hj⟩
      · exact absurd (Set.mem_singleton_iff.mp hi) (Fin.castSucc_lt_last i).ne
    · rintro ⟨u, hFu, hi⟩
      refine ⟨u, hle hFu, ?_⟩
      change Fin.castSucc i ∈ C' ⟨s(v, u), hle hFu⟩
      dsimp only [C']
      split_ifs with hFu'
      · exact Set.mem_image_of_mem _ hi
      · exact absurd (F.mem_edgeSet.mpr hFu) hFu'
  rw [unionEdgeColorable_iff]
  refine ⟨C', EdgeLabeling.isUnionVertexDistinguishing_iff.mpr
    ⟨fun e ↦ ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · dsimp only [C']
    split_ifs with he
    · exact (hC.edge_nonempty ⟨e.val, he⟩).image _
    · exact Set.singleton_nonempty _
  · obtain ⟨i, hi⟩ := hC.unionVertexColoring_nonempty v
    rw [← hpre v] at hi
    exact ⟨Fin.castSucc i, hi⟩
  · apply hC.injective
    rw [← hpre u, ← hpre v, huv]

/-- For any spanning subgraph `F ≤ G`, `G.unionChromaticIndex ≤ F.unionChromaticIndex + 1`. -/
theorem unionChromaticIndex_le_add_one_of_le {V : Type*} {F G : SimpleGraph V} (hle : F ≤ G) :
    G.unionChromaticIndex ≤ F.unionChromaticIndex + 1 := by
  cases h : F.unionChromaticIndex with
  | top => simp
  | coe k =>
    have hFk : F.UnionEdgeColorable k := unionChromaticIndex_le_iff.mp h.le
    exact mod_cast (hFk.add_one_of_le hle).unionChromaticIndex_le

/-- Extending an empty-allowed union `k`-edge-coloring of a spanning subgraph `F ≤ G` by assigning
`∅` to every edge of `G` outside `F` yields an empty-allowed union `k`-edge-coloring of `G`. -/
theorem EmptyAllowedUnionColorable.of_le {V : Type*} {F G : SimpleGraph V} (hle : F ≤ G)
    {k : ℕ} (hF : F.EmptyAllowedUnionColorable k) : G.EmptyAllowedUnionColorable k := by
  classical
  obtain ⟨C, hC⟩ := emptyAllowedUnionColorable_iff.mp hF
  let C' : G.EdgeLabeling (Set (Fin k)) := fun e ↦
    if he : e.val ∈ F.edgeSet then C ⟨e.val, he⟩ else ∅
  have heq : ∀ v : V, C'.unionVertexColoring v = C.unionVertexColoring v := by
    intro v
    ext i
    simp only [EdgeLabeling.mem_unionVertexColoring_iff]
    constructor
    · rintro ⟨u, hGu, hi⟩
      change i ∈ C' ⟨s(v, u), hGu⟩ at hi
      dsimp only [C'] at hi
      split_ifs at hi with hFu
      · exact ⟨u, F.mem_edgeSet.mp hFu, hi⟩
      · exact False.elim hi
    · rintro ⟨u, hFu, hi⟩
      refine ⟨u, hle hFu, ?_⟩
      change i ∈ C' ⟨s(v, u), hle hFu⟩
      dsimp only [C']
      split_ifs with hFu'
      · exact hi
      · exact absurd (F.mem_edgeSet.mpr hFu) hFu'
  rw [emptyAllowedUnionColorable_iff]
  refine ⟨C', EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff.mpr fun u v huv ↦
    EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff.mp hC ?_⟩
  rwa [← heq u, ← heq v]

/-- `SimpleGraph.emptyAllowedUnionChromaticIndex` is antitone with respect to spanning
subgraphs. -/
theorem emptyAllowedUnionChromaticIndex_le_of_le {V : Type*} {F G : SimpleGraph V}
    (hle : F ≤ G) :
    G.emptyAllowedUnionChromaticIndex ≤ F.emptyAllowedUnionChromaticIndex := by
  conv_rhs => rw [emptyAllowedUnionChromaticIndex_def]
  exact le_iInf₂ fun _ hk ↦ (hk.of_le hle).emptyAllowedUnionChromaticIndex_le

/-! ### 4. Componentwise coloring gluing -/

private lemma glueComponents_get_congr {V β : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling β)
    {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) {u v : V}
    (hu₁ : u ∈ c₁) (hv₁ : v ∈ c₁) (hu₂ : u ∈ c₂) (hv₂ : v ∈ c₂) (h : G.Adj u v) :
    (L c₁).get ⟨u, hu₁⟩ ⟨v, hv₁⟩ h = (L c₂).get ⟨u, hu₂⟩ ⟨v, hv₂⟩ h := by
  subst hc
  rfl

private lemma glueComponents_unionVertexColoring_congr {V α : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α))
    {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) {v : V} (hv₁ : v ∈ c₁) (hv₂ : v ∈ c₂) :
    (L c₁).unionVertexColoring ⟨v, hv₁⟩ = (L c₂).unionVertexColoring ⟨v, hv₂⟩ := by
  subst hc
  rfl

/-- Glue a family of edge labelings defined on each connected component `c.toSimpleGraph` of `G`
into a single edge labeling of `G`. -/
noncomputable def EdgeLabeling.glueComponents {V β : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling β) :
    G.EdgeLabeling β :=
  EdgeLabeling.mk
    (fun v u h ↦ (L (G.connectedComponentMk v)).get
      ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
      ⟨u, ((G.connectedComponentMk v).mem_supp_congr_adj h).mp
        ConnectedComponent.connectedComponentMk_mem⟩ h)
    (fun v u h ↦ by
      have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
        ConnectedComponent.connectedComponentMk_eq_of_adj h.symm
      let hv : v ∈ G.connectedComponentMk v := ConnectedComponent.connectedComponentMk_mem
      let hu : u ∈ G.connectedComponentMk v :=
        ((G.connectedComponentMk v).mem_supp_congr_adj h).mp hv
      have h' : (G.connectedComponentMk v).toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := h.symm
      rw [glueComponents_get_congr L hc _ _ hu hv h.symm]
      exact (L (G.connectedComponentMk v)).get_comm ⟨v, hv⟩ ⟨u, hu⟩ h')

/-- Definitional characterization of `EdgeLabeling.glueComponents`. -/
theorem EdgeLabeling.glueComponents_def {V β : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling β)
    {v u : V} (h : G.Adj v u) :
    (EdgeLabeling.glueComponents L).get v u h =
      (L (G.connectedComponentMk v)).get
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
        ⟨u, ((G.connectedComponentMk v).mem_supp_congr_adj h).mp
          ConnectedComponent.connectedComponentMk_mem⟩ h := by
  rfl

/-- Evaluating `EdgeLabeling.glueComponents` on an edge `v ~ u` via the component of `v`. -/
@[simp, grind =]
theorem EdgeLabeling.glueComponents_get {V β : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling β)
    (v u : V) (h : G.Adj v u) :
    (EdgeLabeling.glueComponents L).get v u h =
      (L (G.connectedComponentMk v)).get
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
        ⟨u, ((G.connectedComponentMk v).mem_supp_congr_adj h).mp
          ConnectedComponent.connectedComponentMk_mem⟩ h :=
  EdgeLabeling.glueComponents_def L h

/-- Evaluating `EdgeLabeling.glueComponents` on an edge `v ~ u` in terms of any component `c`
containing `v` and `u`. -/
theorem EdgeLabeling.glueComponents_get_of_mem {V β : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling β)
    (c : G.ConnectedComponent) {v u : V} (hv : v ∈ c) (hu : u ∈ c) (h : G.Adj v u) :
    (EdgeLabeling.glueComponents L).get v u h = (L c).get ⟨v, hv⟩ ⟨u, hu⟩ h := by
  rw [EdgeLabeling.glueComponents_get]
  exact glueComponents_get_congr L ((ConnectedComponent.mem_supp_iff c v).mp hv)
    ConnectedComponent.connectedComponentMk_mem
    (((G.connectedComponentMk v).mem_supp_congr_adj h).mp
      ConnectedComponent.connectedComponentMk_mem)
    hv hu h

/-- The union vertex color of `v` under `EdgeLabeling.glueComponents L` agrees with its union
vertex color in the connected component of `v`. -/
@[simp, grind =]
theorem EdgeLabeling.unionVertexColoring_glueComponents {V α : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α)) (v : V) :
    (EdgeLabeling.glueComponents L).unionVertexColoring v =
      (L (G.connectedComponentMk v)).unionVertexColoring
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ := by
  ext a
  simp only [EdgeLabeling.mem_unionVertexColoring_iff]
  constructor
  · rintro ⟨u, h, ha⟩
    exact ⟨⟨u, ((G.connectedComponentMk v).mem_supp_congr_adj h).mp
      ConnectedComponent.connectedComponentMk_mem⟩, h, ha⟩
  · rintro ⟨⟨u, hu⟩, h, ha⟩
    exact ⟨u, h, ha⟩

/-- Gluing empty-allowed union vertex-distinguishing component labelings whose vertex-color ranges
are pairwise disjoint across components yields an empty-allowed union vertex-distinguishing edge
labeling of `G`. -/
theorem EdgeLabeling.isEmptyAllowedUnionDistinguishing_glueComponents {V α : Type*}
    {G : SimpleGraph V} {L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α)}
    (hinj : ∀ c, Function.Injective (L c).unionVertexColoring)
    (hdisj : Pairwise fun c₁ c₂ ↦
      Disjoint (Set.range (L c₁).unionVertexColoring) (Set.range (L c₂).unionVertexColoring)) :
    (EdgeLabeling.glueComponents L).IsEmptyAllowedUnionDistinguishing := by
  rw [EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff]
  intro u v huv
  simp only [EdgeLabeling.unionVertexColoring_glueComponents] at huv
  have hc : G.connectedComponentMk u = G.connectedComponentMk v := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (Set.mem_range_self _)
      ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩, huv.symm⟩
  have hv_mem : v ∈ G.connectedComponentMk u := hc.symm
  rw [glueComponents_unionVertexColoring_congr L hc.symm
    ConnectedComponent.connectedComponentMk_mem hv_mem] at huv
  exact congrArg Subtype.val (hinj (G.connectedComponentMk u) huv)

/-- Gluing union vertex-distinguishing component labelings whose vertex-color ranges are pairwise
disjoint across components yields a union vertex-distinguishing edge labeling of `G`. -/
theorem EdgeLabeling.isUnionVertexDistinguishing_glueComponents {V α : Type*}
    {G : SimpleGraph V} {L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α)}
    (he : ∀ c e, (L c e).Nonempty)
    (hv : ∀ c v, ((L c).unionVertexColoring v).Nonempty)
    (hinj : ∀ c, Function.Injective (L c).unionVertexColoring)
    (hdisj : Pairwise fun c₁ c₂ ↦
      Disjoint (Set.range (L c₁).unionVertexColoring) (Set.range (L c₂).unionVertexColoring)) :
    (EdgeLabeling.glueComponents L).IsUnionVertexDistinguishing := by
  rw [EdgeLabeling.isUnionVertexDistinguishing_iff]
  refine ⟨fun ⟨e, heG⟩ ↦ ?_, fun v ↦ ?_,
    EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff.mp
      (EdgeLabeling.isEmptyAllowedUnionDistinguishing_glueComponents hinj hdisj)⟩
  · induction e using Sym2.inductionOn with
    | mk x y =>
      exact he (G.connectedComponentMk x)
        ⟨s(⟨x, ConnectedComponent.connectedComponentMk_mem⟩,
           ⟨y, ((G.connectedComponentMk x).mem_supp_congr_adj heG).mp
             ConnectedComponent.connectedComponentMk_mem⟩), heG⟩
  · rw [EdgeLabeling.unionVertexColoring_glueComponents]
    exact hv (G.connectedComponentMk v) ⟨v, ConnectedComponent.connectedComponentMk_mem⟩

end SimpleGraph
