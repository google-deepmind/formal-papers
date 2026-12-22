module

public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Combinatorics.SimpleGraph.EulerianLabeling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Eulerian Trail Graphs, Walk-Order Trail Containment, and Structural Criteria

This module develops reusable `SimpleGraph` theory for connected Eulerian trail graphs and
walk-order trails (trails whose vertex sequence has length `k`, hence edge-length `k - 1`),
extending `PaperLib.Combinatorics.SimpleGraph.Eulerian` and
`PaperLib.Combinatorics.SimpleGraph.EulerianLabeling`.

## Main declarations

- **Eulerian trail graphs and walk-order containment**: `SimpleGraph.IsTrailGraph`,
  `SimpleGraph.isTrailGraph_def`, `SimpleGraph.isTrailGraph_iff`,
  `SimpleGraph.isTrailGraph_zero`, `SimpleGraph.IsTrailGraph.pos`,
  `SimpleGraph.IsTrailGraph.connected`, `SimpleGraph.isTrailGraph_iff_exists_isEulerian`,
  `SimpleGraph.IsTrailGraph.card_edgeFinset`, `SimpleGraph.Iso.isTrailGraph_iff`,
  `SimpleGraph.IsTrailGraph.hasTrailOfVertices`, `SimpleGraph.HasTrailOfVertices`,
  `SimpleGraph.hasTrailOfVertices_def`, `SimpleGraph.hasTrailOfVertices_iff`,
  `SimpleGraph.hasTrailOfVertices_zero`, `SimpleGraph.HasTrailOfVertices.pos`,
  `SimpleGraph.HasTrailOfVertices.mono_graph`, `SimpleGraph.Iso.hasTrailOfVertices_iff`.
- **Finite realization, prefix monotonicity, and path/cycle containment**:
  `SimpleGraph.hasTrailOfVertices_of_isTrailGraph_isContained`,
  `SimpleGraph.HasTrailOfVertices.exists_fin_isTrailGraph_isContained`,
  `SimpleGraph.HasTrailOfVertices.mono_length`, `SimpleGraph.isTrailGraph_pathGraph`,
  `SimpleGraph.isTrailGraph_cycleGraph`,
  `SimpleGraph.hasTrailOfVertices_of_pathGraph_isContained`,
  `SimpleGraph.hasTrailOfVertices_of_cycleGraph_isContained`.
- **Walk incidence identity, obstructions, and active-component extraction**:
  `SimpleGraph.Walk.edges_countP_mem_add_endpoints`,
  `SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_lt`,
  `SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd`,
  `SimpleGraph.hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two`.

## References

* Masatoshi Osumi, *Ramsey Numbers of Trails*, arXiv:2109.00734 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Eulerian Trail Graphs and Walk-Order Trail Containment -/

section TrailDefinitions

/-- A simple graph `G` is a **`k`-vertex Eulerian trail graph** if `G` is connected and admits a
trail `p` traversing every edge of `G` with vertex sequence of length `k` (hence edge-length
`k - 1`). -/
def IsTrailGraph (k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.edgeSet = G.edgeSet ∧ p.support.length = k

/-- Definitional unfolding of `SimpleGraph.IsTrailGraph`. -/
lemma isTrailGraph_def (k : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsTrailGraph k G =
      (G.Connected ∧
        ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.edgeSet = G.edgeSet ∧ p.support.length = k) :=
  by rfl

/-- Characterization of `SimpleGraph.IsTrailGraph` via a spanning Eulerian trail of vertex-sequence
length `k`. -/
lemma isTrailGraph_iff {k : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsTrailGraph k G ↔
      G.Connected ∧
        ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.edgeSet = G.edgeSet ∧ p.support.length = k :=
  by rfl

/-- No simple graph belongs to `IsTrailGraph 0` because every walk has at least one vertex. -/
theorem isTrailGraph_zero {V : Type*} (G : SimpleGraph V) : ¬ IsTrailGraph 0 G := by
  rintro ⟨_, _, _, p, -, -, hlen⟩
  rw [Walk.length_support] at hlen
  omega

/-- Any `k` witnessing `IsTrailGraph k G` is strictly positive. -/
theorem IsTrailGraph.pos {k : ℕ} {V : Type*} {G : SimpleGraph V} (h : IsTrailGraph k G) :
    0 < k := by
  rcases h with ⟨_, _, _, p, -, -, hlen⟩
  rw [← hlen, Walk.length_support]
  omega

/-- Every graph satisfying `IsTrailGraph k G` is connected. -/
theorem IsTrailGraph.connected {k : ℕ} {V : Type*} {G : SimpleGraph V} (h : IsTrailGraph k G) :
    G.Connected :=
  h.1

/-- Equivalence between `SimpleGraph.IsTrailGraph k G` and connectivity plus an Eulerian trail of
vertex-sequence length `k`. -/
theorem isTrailGraph_iff_exists_isEulerian {k : ℕ} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} :
    IsTrailGraph k G ↔
      G.Connected ∧ ∃ (u v : V) (p : G.Walk u v), p.IsEulerian ∧ p.support.length = k := by
  rw [isTrailGraph_iff]
  refine and_congr_right fun _ ↦ ?_
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun p ↦ ?_
  refine ⟨fun ⟨hp, hedge, hlen⟩ ↦ ⟨hp.isEulerian_iff.mpr hedge, hlen⟩,
    fun ⟨hp, hlen⟩ ↦ ⟨hp.isTrail, hp.edgeSet_eq, hlen⟩⟩

/-- Every finite-edge graph satisfying `IsTrailGraph k G` has exactly `k - 1` edges. -/
theorem IsTrailGraph.card_edgeFinset {k : ℕ} {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (h : IsTrailGraph k G) : G.edgeFinset.card = k - 1 := by
  rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset]
  classical
  rcases h with ⟨_, u, v, p, hp, hedge, hlen⟩
  have hlen_p : p.length = k - 1 := by
    rw [Walk.length_support] at hlen
    omega
  rw [← hedge, ← p.coe_edges_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges, hlen_p]

/-- A simple graph `G` **has a `k`-vertex trail** if it admits a trail walk whose vertex sequence
has length `k` (so edge-length `k - 1`). -/
def HasTrailOfVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.support.length = k

/-- Definitional unfolding of `SimpleGraph.HasTrailOfVertices`. -/
lemma hasTrailOfVertices_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.HasTrailOfVertices k =
      (∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.support.length = k) := by rfl

/-- Characterization of `SimpleGraph.HasTrailOfVertices` via existence of a trail of
vertex-sequence length `k`. -/
lemma hasTrailOfVertices_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.HasTrailOfVertices k ↔ ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.support.length = k := by
  rfl

/-- Every `k`-vertex Eulerian trail graph admits a `k`-vertex trail. -/
theorem IsTrailGraph.hasTrailOfVertices {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (h : IsTrailGraph k G) : G.HasTrailOfVertices k := by
  rcases h with ⟨_, u, v, p, hp, -, hlen⟩
  exact ⟨u, v, p, hp, hlen⟩

/-- No simple graph has a `0`-vertex trail. -/
theorem hasTrailOfVertices_zero {V : Type*} (G : SimpleGraph V) : ¬ G.HasTrailOfVertices 0 := by
  rintro ⟨_, _, p, -, hlen⟩
  rw [Walk.length_support] at hlen
  omega

/-- Any `k` witnessing `G.HasTrailOfVertices k` is strictly positive. -/
theorem HasTrailOfVertices.pos {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTrailOfVertices k) : 0 < k := by
  rcases h with ⟨_, _, p, -, hlen⟩
  rw [← hlen, Walk.length_support]
  omega

/-- Upward monotonicity of `SimpleGraph.HasTrailOfVertices` under subgraph containment `G ⊑ G'`. -/
theorem HasTrailOfVertices.mono_graph {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {k : ℕ} (hGG' : G ⊑ G') (h : G.HasTrailOfVertices k) : G'.HasTrailOfVertices k := by
  obtain ⟨f⟩ := hGG'
  obtain ⟨u, v, p, hp, hlen⟩ := h
  exact ⟨f u, f v, p.map f.toHom, hp.map f.injective, by simpa using hlen⟩

/-- Invariance of `SimpleGraph.HasTrailOfVertices` under graph isomorphism. -/
theorem Iso.hasTrailOfVertices_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {k : ℕ} :
    G.HasTrailOfVertices k ↔ G'.HasTrailOfVertices k :=
  ⟨fun h ↦ h.mono_graph e.isContained, fun h ↦ h.mono_graph e.isContained'⟩

private lemma isTrailGraph_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {k : ℕ} (h : IsTrailGraph k G₁) : IsTrailGraph k G₂ := by
  rw [isTrailGraph_iff] at h ⊢
  rcases h with ⟨hconn, u, v, p, hp, hedge, hlen⟩
  refine ⟨e.connected_iff.mp hconn, e u, e v, p.map e.toHom, hp.map e.injective, ?_,
    by simpa using hlen⟩
  rw [Walk.edgeSet_map, hedge]
  ext x
  induction x using Sym2.ind with | _ a b =>
    refine ⟨?_, fun hx ↦ ⟨s(e.symm a, e.symm b), ?_, by simp⟩⟩
    · rintro ⟨y, hy, hy_eq⟩
      induction y using Sym2.ind with | _ a₀ b₀ =>
        change Sym2.map e.toHom s(a₀, b₀) = s(a, b) at hy_eq
        change s(e a₀, e b₀) = s(a, b) at hy_eq
        rw [← hy_eq]
        exact G₂.mem_edgeSet.mpr (e.map_adj_iff.mpr (G₁.mem_edgeSet.mp hy))
    · exact G₁.mem_edgeSet.mpr (e.symm.map_adj_iff.mpr (G₂.mem_edgeSet.mp hx))

/-- Invariance of `SimpleGraph.IsTrailGraph` under graph isomorphism. -/
theorem Iso.isTrailGraph_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {k : ℕ} : IsTrailGraph k G ↔ IsTrailGraph k G' :=
  ⟨isTrailGraph_of_iso e, isTrailGraph_of_iso e.symm⟩

end TrailDefinitions

/-! ### 2. Finite Realization, Prefix Monotonicity, and Path/Cycle Containment -/

section RealizationAndMembership

/-- If `H` is a `k`-vertex Eulerian trail graph contained in `G`, then `G` has a `k`-vertex
trail. -/
theorem hasTrailOfVertices_of_isTrailGraph_isContained {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (hH : IsTrailGraph k H) (hHG : H ⊑ G) :
    G.HasTrailOfVertices k :=
  hH.hasTrailOfVertices.mono_graph hHG

/-- Finite Eulerian realization: if `G` has a `k`-vertex trail, then `G` contains a subgraph copy
of a `k`-vertex Eulerian trail graph on `Fin r` for some `r : ℕ`. -/
theorem HasTrailOfVertices.exists_fin_isTrailGraph_isContained {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (h : G.HasTrailOfVertices k) :
    ∃ (r : ℕ) (H : SimpleGraph (Fin r)), IsTrailGraph k H ∧ H ⊑ G := by
  classical
  obtain ⟨u, v, p, hp, hlen⟩ := h
  let L : List V := p.support.dedup
  have hL_nd : L.Nodup := List.nodup_dedup p.support
  have hL_ne : L ≠ [] := fun hnil ↦ by
    have hmem : u ∈ L := List.mem_dedup.mpr p.start_mem_support
    rw [hnil] at hmem
    simp at hmem
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  let r : ℕ := L.length
  let f : Fin r → V := fun i ↦ L[i.val]
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hij)
  let H : SimpleGraph (Fin r) :=
    { Adj := fun i j ↦ s(f i, f j) ∈ p.edges
      symm := ⟨fun _ _ hij ↦ by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun i hii ↦ G.loopless.irrefl (f i) (p.edges_subset_edgeSet hii)⟩ }
  let toW : V → Fin r := fun x ↦
    if hx : x ∈ L then ⟨L.idxOf x, List.idxOf_lt_length_of_mem hx⟩ else ⟨0, hL_pos⟩
  have hf_toW : ∀ {x : V}, x ∈ L → f (toW x) = x := fun {x} hx ↦ by
    simp only [toW, hx, ↓reduceDIte, f]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have h_lift : ∀ {a b : V} (q : G.Walk a b),
      (∀ e ∈ q.edges, e ∈ p.edges) → (∀ x ∈ q.support, x ∈ L) →
      ∃ p' : H.Walk (toW a) (toW b),
        p'.edges.map (Sym2.map f) = q.edges ∧ p'.support.map f = q.support := by
    intro a b q
    induction q with
    | nil =>
      intro _ hqS
      exact ⟨.nil, rfl, by simp [hf_toW (hqS _ (Walk.start_mem_support _))]⟩
    | @cons a b c hab q' ih =>
      intro hqE hqS
      have haL : a ∈ L := hqS a (Walk.start_mem_support _)
      have hbL : b ∈ L := hqS b (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hadj : H.Adj (toW a) (toW b) := by
        change s(f (toW a), f (toW b)) ∈ p.edges
        rw [hf_toW haL, hf_toW hbL]
        exact hqE s(a, b) (List.Mem.head _)
      obtain ⟨q'', hq''E, hq''S⟩ := ih (fun e he ↦ hqE e (List.Mem.tail _ he))
        (fun x hx ↦ hqS x (List.Mem.tail _ hx))
      exact ⟨.cons hadj q'', by simp [hq''E, hf_toW haL, hf_toW hbL],
        by simp [hq''S, hf_toW haL]⟩
  obtain ⟨p', hp'E, hp'S⟩ :=
    h_lift p (fun _ h ↦ h) (fun x hx ↦ List.mem_dedup.mpr hx)
  have hp'_trail : p'.IsTrail := by
    rw [Walk.isTrail_def]
    exact List.Nodup.of_map (Sym2.map f) (hp'E ▸ hp.edges_nodup)
  have hp'_len : p'.support.length = k := by
    calc p'.support.length = (p'.support.map f).length := (List.length_map f).symm
      _ = p.support.length := congrArg List.length hp'S
      _ = k := hlen
  have hp'_edgeSet : p'.edgeSet = H.edgeSet := by
    refine p'.edgeSet_subset_edgeSet.antisymm fun e he ↦ ?_
    induction e using Sym2.ind with | _ i j =>
      have hij : s(f i, f j) ∈ p.edges := H.mem_edgeSet.mp he
      rw [← hp'E, List.mem_map] at hij
      obtain ⟨e', he', he'_eq⟩ := hij
      have he_eq : e' = s(i, j) := (Sym2.map.injective hf_inj) he'_eq
      exact Walk.mem_edgeSet.mpr (he_eq ▸ he')
  have hp'_supp : ∀ i : Fin r, i ∈ p'.support := fun i ↦ by
    have hmem : f i ∈ p.support := List.mem_dedup.mp (List.getElem_mem _)
    rw [← hp'S, List.mem_map] at hmem
    obtain ⟨j, hj, hfj⟩ := hmem
    exact hf_inj hfj ▸ hj
  have hH_conn : H.Connected :=
    { preconnected := fun i j ↦ Walk.reachable_of_mem_support (hp'_supp i) (hp'_supp j)
      nonempty := ⟨⟨0, hL_pos⟩⟩ }
  have hHG : H ⊑ G := ⟨⟨⟨f, fun {i j} hij ↦ p.edges_subset_edgeSet hij⟩, hf_inj⟩⟩
  exact ⟨r, H, ⟨hH_conn, toW u, toW v, p', hp'_trail, hp'_edgeSet, hp'_len⟩, hHG⟩

/-- Prefix monotonicity for trails: taking the first `k - 1` edges of an `m`-vertex trail yields a
`k`-vertex trail whenever `1 ≤ k ≤ m`. -/
theorem HasTrailOfVertices.mono_length {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hm : G.HasTrailOfVertices m) : G.HasTrailOfVertices k := by
  obtain ⟨u, v, p, hp, hlen⟩ := hm
  refine ⟨u, p.getVert (k - 1), p.take (k - 1), hp.take (k - 1), ?_⟩
  rw [Walk.length_support, Walk.take_length]
  rw [Walk.length_support] at hlen
  omega

private def pathGraphWalkDown (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k), (pathGraph k).Walk ⟨m, hm⟩ ⟨0, Nat.zero_lt_of_lt hm⟩
  | 0, _ => .nil
  | m + 1, hm =>
    .cons (by simp [pathGraph_adj]) (pathGraphWalkDown k m (Nat.lt_of_succ_lt hm))

private lemma pathGraphWalkDown_length (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k), (pathGraphWalkDown k m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by simp [pathGraphWalkDown, pathGraphWalkDown_length k m (Nat.lt_of_succ_lt hm)]

private lemma pathGraphWalkDown_support_le (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k) {x : Fin k}, x ∈ (pathGraphWalkDown k m hm).support → x.val ≤ m
  | 0, _, x, hx => by
    simp only [pathGraphWalkDown, Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | m + 1, hm, x, hx => by
    simp only [pathGraphWalkDown, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (pathGraphWalkDown_support_le k m (Nat.lt_of_succ_lt hm) hx).trans (Nat.le_succ m)

private lemma pathGraphWalkDown_isPath (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k), (pathGraphWalkDown k m hm).IsPath
  | 0, _ => .nil
  | m + 1, hm =>
    (pathGraphWalkDown_isPath k m (Nat.lt_of_succ_lt hm)).cons fun hmem ↦ by
      have hle := pathGraphWalkDown_support_le k m (Nat.lt_of_succ_lt hm) hmem
      change m + 1 ≤ m at hle
      omega

private lemma pathGraphWalkDown_mem_edges (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k) (i : ℕ) (hi : i + 1 ≤ m),
      s((⟨i + 1, by omega⟩ : Fin k), ⟨i, by omega⟩) ∈ (pathGraphWalkDown k m hm).edges
  | 0, _, _, hi => by omega
  | m + 1, hm, i, hi => by
    rw [pathGraphWalkDown, Walk.edges_cons, List.mem_cons]
    by_cases him : i = m
    · subst him
      exact Or.inl rfl
    · exact Or.inr (pathGraphWalkDown_mem_edges k m (Nat.lt_of_succ_lt hm) i (by omega))

/-- For every `k ≥ 1`, `pathGraph k` is a `k`-vertex Eulerian trail graph. -/
theorem isTrailGraph_pathGraph {k : ℕ} (hk : 1 ≤ k) : IsTrailGraph k (pathGraph k) := by
  rw [isTrailGraph_iff]
  let p := pathGraphWalkDown k (k - 1) (by omega)
  refine ⟨connected_pathGraph.mpr (by omega), ⟨k - 1, by omega⟩, ⟨0, hk⟩, p,
    (pathGraphWalkDown_isPath k (k - 1) (by omega)).isTrail, ?_, ?_⟩
  · refine p.edgeSet_subset_edgeSet.antisymm fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
      rw [Walk.mem_edgeSet]
      rw [mem_edgeSet, pathGraph_adj] at he
      rcases he with hab | hba
      · have hmem := pathGraphWalkDown_mem_edges k (k - 1) (by omega) a.val (by omega)
        have ha_eq : (⟨a.val, by omega⟩ : Fin k) = a := Fin.ext rfl
        have hb_eq : (⟨a.val + 1, by omega⟩ : Fin k) = b := Fin.ext hab
        rwa [ha_eq, hb_eq, Sym2.eq_swap] at hmem
      · have hmem := pathGraphWalkDown_mem_edges k (k - 1) (by omega) b.val (by omega)
        have ha_eq : (⟨b.val + 1, by omega⟩ : Fin k) = a := Fin.ext hba
        have hb_eq : (⟨b.val, by omega⟩ : Fin k) = b := Fin.ext rfl
        rwa [ha_eq, hb_eq] at hmem
  · rw [Walk.length_support, pathGraphWalkDown_length]
    omega

/-- For every `m ≥ 3`, `cycleGraph m` is an `(m + 1)`-vertex Eulerian trail graph. -/
theorem isTrailGraph_cycleGraph {m : ℕ} (hm : 3 ≤ m) : IsTrailGraph (m + 1) (cycleGraph m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [isTrailGraph_iff]
  let p := cycleGraph.cycle n
  have hp_trail : p.IsTrail := cycleGraph.isCycle_cycle.isTrail
  have hp_len : p.length = n + 3 := cycleGraph.length_cycle
  have hedge_card : (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
    have hsum := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = 2 * (n + 3) := by
      simp [cycleGraph_degree_three_le, mul_comm]
    omega
  have hp_fin : p.edges.toFinset = (cycleGraph (n + 3)).edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · rw [List.toFinset_card_of_nodup hp_trail.edges_nodup, Walk.length_edges, hp_len, hedge_card]
  have hp_edgeSet : p.edgeSet = (cycleGraph (n + 3)).edgeSet := by
    rw [← p.coe_edges_toFinset, hp_fin, coe_edgeFinset]
  exact ⟨connected_cycleGraph_add_one, 0, 0, p, hp_trail, hp_edgeSet,
    by rw [Walk.length_support, hp_len]⟩

/-- Any graph containing a copy of `pathGraph k` (`1 ≤ k`) has a `k`-vertex trail. -/
theorem hasTrailOfVertices_of_pathGraph_isContained {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hp : pathGraph k ⊑ G) : G.HasTrailOfVertices k :=
  hasTrailOfVertices_of_isTrailGraph_isContained (isTrailGraph_pathGraph hk) hp

/-- Any graph containing a copy of `cycleGraph m` (`3 ≤ m`) has an `(m + 1)`-vertex trail. -/
theorem hasTrailOfVertices_of_cycleGraph_isContained {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (hc : cycleGraph m ⊑ G) : G.HasTrailOfVertices (m + 1) :=
  hasTrailOfVertices_of_isTrailGraph_isContained (isTrailGraph_cycleGraph hm) hc

end RealizationAndMembership

/-! ### 3. Edge-Count, Odd-Degree, Active-Component Criteria and Walk Incidence Identity -/

section ObstructionAndExtraction

/-- Walk incidence identity: along any walk `W` from `u` to `w`, the number of traversed edge steps
incident to `v` plus the endpoint indicators at `u` and `w` equals twice the multiplicity of `v`
in `W.support`. -/
theorem Walk.edges_countP_mem_add_endpoints {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u w : V} (W : G.Walk u w) (v : V) :
    W.edges.countP (fun e ↦ v ∈ e) + (if v = u then 1 else 0) + (if v = w then 1 else 0) =
      2 * W.support.count v := by
  induction W with
  | nil =>
    rename_i u
    by_cases hv : v = u <;> simp [hv, eq_comm]
  | @cons u x₁ w h W' ih =>
    have hne : u ≠ x₁ := G.ne_of_adj h
    have hstep : (if v ∈ s(u, x₁) then (1 : ℕ) else 0) =
        (if v = u then 1 else 0) + (if v = x₁ then 1 else 0) := by
      by_cases hvu : v = u
      · subst hvu
        simp [Sym2.mem_iff, hne]
      · by_cases hvx : v = x₁
        · subst hvx
          simp [Sym2.mem_iff, hne.symm]
        · simp [Sym2.mem_iff, hvu, hvx]
    rw [Walk.edges_cons, List.countP_cons, Walk.support_cons, List.count_cons]
    simp only [decide_eq_true_eq, beq_iff_eq] at hstep ⊢
    have hcomm : (if u = v then (1 : ℕ) else 0) = if v = u then 1 else 0 := by
      by_cases h : u = v
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [hcomm]
    omega

/-- Edge-count obstruction: a finite-edge graph with strictly fewer than `k - 1` edges has no
`k`-vertex trail. -/
theorem not_hasTrailOfVertices_of_card_edgeFinset_lt {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hlt : G.edgeFinset.card < k - 1) :
    ¬ G.HasTrailOfVertices k := by
  rintro ⟨_, _, p, hp, hlen⟩
  have hle := hp.length_le_card_edgeFinset
  rw [Walk.length_support] at hlen
  omega

/-- Odd-degree obstruction: a finite graph with `k ≥ 2`, `|E(G)| = k - 1`, and strictly more than
`2` odd-degree vertices has no `k`-vertex trail. -/
theorem not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    {k : ℕ} (hk : 2 ≤ k) (heq : G.edgeFinset.card = k - 1)
    (hodd : 2 < G.oddDegreeFinset.card) : ¬ G.HasTrailOfVertices k := by
  rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset] at heq
  classical
  rintro ⟨u, v, p, hp, hlen⟩
  have hlen_p : p.length = k - 1 := by
    rw [Walk.length_support] at hlen
    omega
  have hp_card : p.edges.toFinset.card = G.edgeSet.ncard := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges, hlen_p, heq]
  have hp_sub : p.edges.toFinset ⊆ G.edgeSet.toFinset := fun e he ↦
    (Set.mem_toFinset).mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hp_eq_fin : p.edges.toFinset = G.edgeSet.toFinset := by
    refine Finset.eq_of_subset_of_card_le hp_sub ?_
    rw [hp_card, ← Set.ncard_coe_finset G.edgeSet.toFinset, Set.coe_toFinset]
  have hp_edgeSet : p.edgeSet = G.edgeSet := by
    rw [← p.coe_edges_toFinset, hp_eq_fin, Set.coe_toFinset]
  have hp_eul : p.IsEulerian := hp.isEulerian_iff.mpr hp_edgeSet
  have hsub : G.oddDegreeFinset ⊆ ({u, v} : Finset V) := by
    intro w hw
    rw [mem_oddDegreeFinset] at hw
    by_contra hwuv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
    have hev : Even (G.degree w) := (hp_eul.even_degree_iff (w := w)).mpr fun _ ↦ hwuv
    exact Nat.not_even_iff_odd.mpr hw hev
  have hle : G.oddDegreeFinset.card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- Active-component trail extraction: every nonempty finite actively connected graph with at most
`2` odd-degree vertices has a `k`-vertex trail for all `1 ≤ k ≤ |E(G)| + 1`. -/
theorem hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hne : Nonempty V) (hact : G.IsActiveConnected) (hodd : G.oddDegreeFinset.card ≤ 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ G.edgeFinset.card + 1) :
    G.HasTrailOfVertices k := by
  rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset] at hkm
  classical
  have heven_odd : Even G.oddDegreeFinset.card := G.even_card_oddDegreeFinset
  have hcard_eq : Fintype.card {w : V | Odd (G.degree w)} = G.oddDegreeFinset.card := by
    rw [Fintype.card_subtype]
    congr 1
  have h02 : Fintype.card {w : V | Odd (G.degree w)} = 0 ∨
      Fintype.card {w : V | Odd (G.degree w)} = 2 := by
    obtain ⟨r, hr⟩ := heven_odd
    omega
  obtain ⟨u, v, p, hp⟩ := exists_isEulerian_iff.mpr ⟨hne, hact, h02⟩
  have hlen : p.support.length = G.edgeSet.ncard + 1 := by
    rw [Walk.length_support, ← Walk.length_edges,
      ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      ← Set.ncard_coe_finset p.edges.toFinset, p.coe_edges_toFinset, hp.edgeSet_eq]
  exact HasTrailOfVertices.mono_length hk1 hkm ⟨u, v, p, hp.isTrail, hlen⟩

end ObstructionAndExtraction

end SimpleGraph
