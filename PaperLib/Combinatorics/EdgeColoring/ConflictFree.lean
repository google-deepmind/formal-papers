module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.ConflictFreeColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Conflict-Free Edge Colorings and Conflict-Free Chromatic Index

This module develops closed edge neighborhoods, conflict-free edge colorings, $k$-conflict-free
edge colorability, and the conflict-free chromatic index $\chi'_{\mathrm{CF}}(G)$ on canonical
Mathlib `SimpleGraph`, `SimpleGraph.EdgeLabeling`, and `SimpleGraph.lineGraph` carriers:

1. **Closed edge neighborhoods and conflict-free edge colorings**:
   `SimpleGraph.closedEdgeNeighborSet` and `SimpleGraph.IsConflictFreeEdgeColoring`, with exact
   equivalence to `G.lineGraph.IsClosedCFColoring`, proper edge coloring inclusion, injective color
   relabeling, isomorphism invariance, and computable decidability under `[Fintype G.edgeSet]`.
2. **Conflict-free edge colorability and chromatic index ($\chi'_{\mathrm{CF}}(G)$)**:
   `SimpleGraph.IsConflictFreeEdgeColorable` and `SimpleGraph.conflictFreeChromaticIndex`, with
   line-graph equivalence, Vizing bound, $k = 0$ and $k = 1$ characterizations, finite edge-count
   bound, and connected-component decomposition.

## Main declarations

- `SimpleGraph.closedEdgeNeighborSet`, `SimpleGraph.closedEdgeNeighborSet_def`,
  `SimpleGraph.mem_closedEdgeNeighborSet_iff`, `SimpleGraph.self_mem_closedEdgeNeighborSet`,
  `SimpleGraph.mem_closedEdgeNeighborSet_comm`,
  `SimpleGraph.closedEdgeNeighborSet_eq_lineGraph_closedNeighborSet`,
  `SimpleGraph.mem_closedEdgeNeighborSet_mk_iff`.
- `SimpleGraph.IsConflictFreeEdgeColoring`, `SimpleGraph.isConflictFreeEdgeColoring_def`,
  `SimpleGraph.isConflictFreeEdgeColoring_iff`,
  `SimpleGraph.isConflictFreeEdgeColoring_iff_lineGraph`,
  `SimpleGraph.IsConflictFreeEdgeColoring.compRight_of_injective`,
  `SimpleGraph.IsProperEdgeColoring.isConflictFreeEdgeColoring`,
  `SimpleGraph.isConflictFreeEdgeColoring_bot`,
  `SimpleGraph.Iso.isConflictFreeEdgeColoring_iff`,
  `SimpleGraph.decidableIsConflictFreeEdgeColoring`.
- `SimpleGraph.IsConflictFreeEdgeColorable`, `SimpleGraph.isConflictFreeEdgeColorable_def`,
  `SimpleGraph.isConflictFreeEdgeColorable_iff`,
  `SimpleGraph.decidableIsConflictFreeEdgeColorable`,
  `SimpleGraph.IsConflictFreeEdgeColorable.mono`,
  `SimpleGraph.isConflictFreeEdgeColorable_iff_lineGraph`,
  `SimpleGraph.isConflictFreeEdgeColorable_of_colorable_lineGraph`,
  `SimpleGraph.Iso.isConflictFreeEdgeColorable_iff`,
  `SimpleGraph.isConflictFreeEdgeColorable_zero_iff`,
  `SimpleGraph.isConflictFreeEdgeColorable_bot`,
  `SimpleGraph.lineGraph_eq_bot_iff`,
  `SimpleGraph.isConflictFreeEdgeColorable_one_iff`,
  `SimpleGraph.isConflictFreeEdgeColorable_one_iff_forall_subsingleton_neighborSet`,
  `SimpleGraph.isConflictFreeEdgeColorable_card_edgeFinset`,
  `SimpleGraph.toSimpleGraph_hom_mapEdgeSet_injective`,
  `SimpleGraph.mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff`,
  `SimpleGraph.isConflictFreeEdgeColorable_iff_forall_connectedComponent`.
- `SimpleGraph.conflictFreeChromaticIndex`, `SimpleGraph.conflictFreeChromaticIndex_def`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_closedCFChromaticNumber_lineGraph`,
  `SimpleGraph.IsConflictFreeEdgeColorable.conflictFreeChromaticIndex_le`,
  `SimpleGraph.conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable`,
  `SimpleGraph.conflictFreeChromaticIndex_le_chromaticNumber_lineGraph`,
  `SimpleGraph.conflictFreeChromaticIndex_le_maxDegree_add_one`,
  `SimpleGraph.Iso.conflictFreeChromaticIndex_eq`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_iff`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_succ_iff`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_zero_iff`,
  `SimpleGraph.conflictFreeChromaticIndex_bot`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_one_iff`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_one_iff_forall_subsingleton_neighborSet`,
  `SimpleGraph.conflictFreeChromaticIndex_le_card_edgeFinset`,
  `SimpleGraph.conflictFreeChromaticIndex_toSimpleGraph_le`,
  `SimpleGraph.conflictFreeChromaticIndex_le_of_forall_connectedComponent`,
  `SimpleGraph.conflictFreeChromaticIndex_eq_iSup_connectedComponent`.

## References

* Yuxin Jin, Yuping Gao, *Conflict-free chromatic index of bipartite graphs*, arXiv:2604.24183
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Closed Edge Neighborhoods and Conflict-Free Edge Colorings -/

section ClosedEdgeNeighborSet

variable {V W α β : Type*}

/-- The *closed edge neighborhood* $N_G[e]$ of an edge $e \in E(G)$, consisting of all edges of $G$
that share at least one endpoint with $e$ (including $e$ itself). -/
def closedEdgeNeighborSet (G : SimpleGraph V) (e : G.edgeSet) : Set G.edgeSet :=
  {e' : G.edgeSet | ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)}

/-- Definitional expansion of `SimpleGraph.closedEdgeNeighborSet`. -/
lemma closedEdgeNeighborSet_def (G : SimpleGraph V) (e : G.edgeSet) :
    G.closedEdgeNeighborSet e =
      {e' : G.edgeSet | ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)} :=
  rfl

/-- Membership characterization for `SimpleGraph.closedEdgeNeighborSet`. -/
@[simp, grind =]
lemma mem_closedEdgeNeighborSet_iff {G : SimpleGraph V} {e e' : G.edgeSet} :
    e' ∈ G.closedEdgeNeighborSet e ↔ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V) :=
  Iff.rfl

/-- Every edge belongs to its own closed edge neighborhood. -/
lemma self_mem_closedEdgeNeighborSet (G : SimpleGraph V) (e : G.edgeSet) :
    e ∈ G.closedEdgeNeighborSet e := by
  rcases e with ⟨e, _⟩
  induction e using Sym2.ind with | _ u v => exact ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩

/-- Symmetry of membership in `SimpleGraph.closedEdgeNeighborSet`. -/
lemma mem_closedEdgeNeighborSet_comm {G : SimpleGraph V} {e e' : G.edgeSet} :
    e' ∈ G.closedEdgeNeighborSet e ↔ e ∈ G.closedEdgeNeighborSet e' :=
  ⟨fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩⟩

/-- The closed edge neighborhood of `e` in `G` coincides with the closed vertex neighborhood of `e`
in the line graph `G.lineGraph`. -/
theorem closedEdgeNeighborSet_eq_lineGraph_closedNeighborSet (G : SimpleGraph V) (e : G.edgeSet) :
    G.closedEdgeNeighborSet e = G.lineGraph.closedNeighborSet e := by
  ext e'
  rw [mem_closedEdgeNeighborSet_iff, G.lineGraph.mem_closedNeighborSet]
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · by_cases heq : e' = e
    · exact Or.inl heq
    · exact Or.inr (lineGraph_adj_iff_exists.mpr ⟨Ne.symm heq, hv⟩)
  · exact h.elim (fun heq ↦ heq ▸ G.self_mem_closedEdgeNeighborSet e)
      (fun hadj ↦ (lineGraph_adj_iff_exists.mp hadj).2)

/-- Endpoint membership characterization for `G.closedEdgeNeighborSet ⟨s(u, v), huv⟩`. -/
lemma mem_closedEdgeNeighborSet_mk_iff {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {e' : G.edgeSet} :
    e' ∈ G.closedEdgeNeighborSet ⟨s(u, v), huv⟩ ↔ u ∈ (e' : Sym2 V) ∨ v ∈ (e' : Sym2 V) := by
  simp only [mem_closedEdgeNeighborSet_iff, Sym2.mem_iff]
  exact ⟨fun ⟨w, hw, he'⟩ ↦ hw.elim (fun h ↦ Or.inl (h ▸ he')) (fun h ↦ Or.inr (h ▸ he')),
    fun h ↦ h.elim (fun hu ↦ ⟨u, Or.inl rfl, hu⟩) (fun hv ↦ ⟨v, Or.inr rfl, hv⟩)⟩

/-- An edge labeling `φ : G.EdgeLabeling α` is a *conflict-free edge coloring* of `G` if every
closed edge neighborhood `G.closedEdgeNeighborSet e` admits a color `c : α` that appears on a
unique edge in `G.closedEdgeNeighborSet e`. The coloring need not be proper. -/
def IsConflictFreeEdgeColoring (G : SimpleGraph V) (φ : G.EdgeLabeling α) : Prop :=
  ∀ e : G.edgeSet, ∃ c : α, ∃! e' : G.edgeSet, e' ∈ G.closedEdgeNeighborSet e ∧ φ e' = c

/-- Definitional expansion of `SimpleGraph.IsConflictFreeEdgeColoring`. -/
lemma isConflictFreeEdgeColoring_def (G : SimpleGraph V) (φ : G.EdgeLabeling α) :
    G.IsConflictFreeEdgeColoring φ =
      (∀ e : G.edgeSet,
        ∃ c : α, ∃! e' : G.edgeSet, e' ∈ G.closedEdgeNeighborSet e ∧ φ e' = c) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsConflictFreeEdgeColoring`. -/
@[simp, grind =]
lemma isConflictFreeEdgeColoring_iff {G : SimpleGraph V} {φ : G.EdgeLabeling α} :
    G.IsConflictFreeEdgeColoring φ ↔
      ∀ e : G.edgeSet, ∃ c : α, ∃! e' : G.edgeSet, e' ∈ G.closedEdgeNeighborSet e ∧ φ e' = c :=
  Iff.rfl

/-- An edge labeling `φ` of `G` is a conflict-free edge coloring if and only if `φ` is a
closed-neighborhood conflict-free vertex coloring of the line graph `G.lineGraph`. -/
theorem isConflictFreeEdgeColoring_iff_lineGraph (G : SimpleGraph V) (φ : G.EdgeLabeling α) :
    G.IsConflictFreeEdgeColoring φ ↔ G.lineGraph.IsClosedCFColoring (φ : G.edgeSet → α) := by
  rw [isConflictFreeEdgeColoring_iff, isClosedCFColoring_iff G.lineGraph (fun e ↦ φ e)]
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · obtain ⟨c, e₀, ⟨he₀, rfl⟩, huniq⟩ := h e
    rw [G.closedEdgeNeighborSet_eq_lineGraph_closedNeighborSet e] at he₀
    refine ⟨e₀, he₀, fun e' he' hcol ↦ huniq e' ⟨?_, hcol⟩⟩
    rwa [G.closedEdgeNeighborSet_eq_lineGraph_closedNeighborSet e]
  · obtain ⟨e₀, he₀, huniq⟩ := h e
    rw [← G.closedEdgeNeighborSet_eq_lineGraph_closedNeighborSet e] at he₀
    refine ⟨φ e₀, e₀, ⟨he₀, rfl⟩, fun e' ⟨he', hcol⟩ ↦ huniq e' ?_ hcol⟩
    rwa [← G.closedEdgeNeighborSet_eq_lineGraph_closedNeighborSet e]

/-- Post-composing a conflict-free edge coloring with an injective map on colors preserves
conflict-freeness. -/
theorem IsConflictFreeEdgeColoring.compRight_of_injective {G : SimpleGraph V}
    {φ : G.EdgeLabeling α} (hφ : G.IsConflictFreeEdgeColoring φ) {f : α → β}
    (hf : Function.Injective f) : G.IsConflictFreeEdgeColoring (φ.compRight f) := fun e ↦ by
  obtain ⟨c, e₀, ⟨he₀, hc⟩, huniq⟩ := hφ e
  exact ⟨f c, e₀, ⟨he₀, by simp [hc]⟩,
    fun e' ⟨he', hcol⟩ ↦ huniq e' ⟨he', hf (by simpa using hcol)⟩⟩

/-- Every proper edge coloring of `G` is a conflict-free edge coloring, since the color of each
edge `e` occurs uniquely at `e` within `G.closedEdgeNeighborSet e`. -/
theorem IsProperEdgeColoring.isConflictFreeEdgeColoring {G : SimpleGraph V}
    {φ : G.EdgeLabeling α} (hφ : G.IsProperEdgeColoring φ) :
    G.IsConflictFreeEdgeColoring φ :=
  (G.isConflictFreeEdgeColoring_iff_lineGraph φ).mpr
    (G.equivLineGraphColoring α ⟨φ, hφ⟩).isClosedCFColoring

/-- Every edge labeling of the edgeless graph `⊥` is vacuously a conflict-free edge coloring. -/
theorem isConflictFreeEdgeColoring_bot (φ : (⊥ : SimpleGraph V).EdgeLabeling α) :
    (⊥ : SimpleGraph V).IsConflictFreeEdgeColoring φ :=
  (isProperEdgeColoring_bot φ).isConflictFreeEdgeColoring

/-- Graph isomorphisms preserve and reflect conflict-free edge colorings under pullback. -/
theorem Iso.isConflictFreeEdgeColoring_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') (φ : G'.EdgeLabeling α) :
    G.IsConflictFreeEdgeColoring (φ.pullback f.toHom) ↔ G'.IsConflictFreeEdgeColoring φ := by
  have hEq : (φ.pullback f.toHom : G.edgeSet → α) = (φ : G'.edgeSet → α) ∘ f.lineGraph := by
    funext ⟨e, _⟩
    exact congrArg φ (Subtype.ext (by induction e using Sym2.ind with | _ u v => rfl))
  rw [G.isConflictFreeEdgeColoring_iff_lineGraph, G'.isConflictFreeEdgeColoring_iff_lineGraph, hEq]
  exact f.lineGraph.isClosedCFColoring_comp_iff (φ : G'.edgeSet → α)

/-- Computable decidability of `SimpleGraph.IsConflictFreeEdgeColoring` on graphs with finitely many
edges and decidable vertex and color equality. -/
instance decidableIsConflictFreeEdgeColoring {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq α] (φ : G.EdgeLabeling α) :
    Decidable (G.IsConflictFreeEdgeColoring φ) :=
  let shares : G.edgeSet → G.edgeSet → Bool := fun e e' ↦
    Sym2.lift ⟨fun u v ↦ decide (u ∈ (e' : Sym2 V) ∨ v ∈ (e' : Sym2 V)),
      fun u v ↦ by simp [or_comm]⟩ (e : Sym2 V)
  let instEdgeEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
  let _ := instEdgeEq
  let instInner (e e₀ : G.edgeSet) :
      Decidable (shares e e₀ = true ∧
        ∀ e' : G.edgeSet, shares e e' = true → φ e' = φ e₀ → e' = e₀) :=
    @instDecidableAnd _ _ inferInstance
      (@Fintype.decidableForallFintype G.edgeSet _
        (fun e' ↦ inferInstanceAs (Decidable (shares e e' = true → φ e' = φ e₀ → e' = e₀)))
        ‹Fintype G.edgeSet›)
  let instMid (e : G.edgeSet) :
      Decidable (∃ e₀ : G.edgeSet, shares e e₀ = true ∧
        ∀ e' : G.edgeSet, shares e e' = true → φ e' = φ e₀ → e' = e₀) :=
    @Fintype.decidableExistsFintype G.edgeSet _ (fun e₀ ↦ instInner e e₀) ‹Fintype G.edgeSet›
  let instAll :
      Decidable (∀ e : G.edgeSet, ∃ e₀ : G.edgeSet, shares e e₀ = true ∧
        ∀ e' : G.edgeSet, shares e e' = true → φ e' = φ e₀ → e' = e₀) :=
    @Fintype.decidableForallFintype G.edgeSet _ instMid ‹Fintype G.edgeSet›
  @decidable_of_iff'
    (G.IsConflictFreeEdgeColoring φ)
    (∀ e : G.edgeSet, ∃ e₀ : G.edgeSet, shares e e₀ = true ∧
      ∀ e' : G.edgeSet, shares e e' = true → φ e' = φ e₀ → e' = e₀)
    (by
      have hlift : ∀ e e' : G.edgeSet, shares e e' = true ↔ e' ∈ G.closedEdgeNeighborSet e :=
        fun ⟨e, he⟩ e' ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            rw [mem_closedEdgeNeighborSet_mk_iff he]
            simp [shares]
      simp only [hlift, isConflictFreeEdgeColoring_iff]
      refine forall_congr' fun e ↦ ⟨?_, ?_⟩
      · rintro ⟨c, e₀, ⟨he₀, rfl⟩, huniq⟩
        exact ⟨e₀, he₀, fun e' he' hcol ↦ huniq e' ⟨he', hcol⟩⟩
      · rintro ⟨e₀, he₀, huniq⟩
        exact ⟨φ e₀, e₀, ⟨he₀, rfl⟩, fun e' ⟨he', hcol⟩ ↦ huniq e' he' hcol⟩)
    instAll

end ClosedEdgeNeighborSet

/-! ### 2. Conflict-Free Edge Colorability and Chromatic Index -/

section ConflictFreeChromaticIndex

variable {V W : Type*}

/-- A simple graph `G` is *`k`-conflict-free edge-colorable* if it admits a conflict-free edge
coloring with palette `Fin k`. -/
def IsConflictFreeEdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ φ : G.EdgeLabeling (Fin k), G.IsConflictFreeEdgeColoring φ

/-- Definitional expansion of `SimpleGraph.IsConflictFreeEdgeColorable`. -/
lemma isConflictFreeEdgeColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsConflictFreeEdgeColorable k =
      ∃ φ : G.EdgeLabeling (Fin k), G.IsConflictFreeEdgeColoring φ := rfl

/-- Logical characterization of `SimpleGraph.IsConflictFreeEdgeColorable`. -/
@[grind =]
lemma isConflictFreeEdgeColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsConflictFreeEdgeColorable k ↔
      ∃ φ : G.EdgeLabeling (Fin k), G.IsConflictFreeEdgeColoring φ := Iff.rfl

/-- Computable decidability of `SimpleGraph.IsConflictFreeEdgeColorable` when `G.edgeSet` is
finite and `V` has decidable equality. -/
instance decidableIsConflictFreeEdgeColorable {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] (k : ℕ) : Decidable (G.IsConflictFreeEdgeColorable k) :=
  decidable_of_iff' (∃ φ : G.EdgeLabeling (Fin k), G.IsConflictFreeEdgeColoring φ)
    G.isConflictFreeEdgeColorable_iff

/-- Monotonicity of `SimpleGraph.IsConflictFreeEdgeColorable` in the palette size. -/
theorem IsConflictFreeEdgeColorable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.IsConflictFreeEdgeColorable k₁) : G.IsConflictFreeEdgeColorable k₂ :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.compRight (Fin.castLE hle), hφ.compRight_of_injective (Fin.castLE_injective hle)⟩

/-- `G` is `k`-conflict-free edge-colorable if and only if its line graph `G.lineGraph` is
`k`-closed-neighborhood conflict-free vertex-colorable. -/
theorem isConflictFreeEdgeColorable_iff_lineGraph (G : SimpleGraph V) (k : ℕ) :
    G.IsConflictFreeEdgeColorable k ↔ G.lineGraph.IsClosedCFColorable k := by
  rw [isConflictFreeEdgeColorable_iff, G.lineGraph.isClosedCFColorable_iff]
  exact exists_congr fun φ ↦ G.isConflictFreeEdgeColoring_iff_lineGraph φ

/-- Every proper `k`-edge-colorability (`G.lineGraph.Colorable k`) implies `k`-conflict-free
edge-colorability. -/
theorem isConflictFreeEdgeColorable_of_colorable_lineGraph {G : SimpleGraph V} {k : ℕ}
    (h : G.lineGraph.Colorable k) : G.IsConflictFreeEdgeColorable k :=
  (G.isConflictFreeEdgeColorable_iff_lineGraph k).mpr h.isClosedCFColorable

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsConflictFreeEdgeColorable`. -/
theorem Iso.isConflictFreeEdgeColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') (k : ℕ) :
    G.IsConflictFreeEdgeColorable k ↔ G'.IsConflictFreeEdgeColorable k := by
  rw [G.isConflictFreeEdgeColorable_iff_lineGraph, G'.isConflictFreeEdgeColorable_iff_lineGraph]
  exact f.lineGraph.isClosedCFColorable_iff k

/-- A graph is `0`-conflict-free edge-colorable if and only if it is edgeless (`G = ⊥`). -/
@[simp]
theorem isConflictFreeEdgeColorable_zero_iff (G : SimpleGraph V) :
    G.IsConflictFreeEdgeColorable 0 ↔ G = ⊥ := by
  rw [isConflictFreeEdgeColorable_iff_lineGraph, G.lineGraph.isClosedCFColorable_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨fun ⟨_, he⟩ ↦ by simp at he⟩⟩
  ext u v
  exact ⟨fun huv ↦ False.elim (h.false ⟨s(u, v), huv⟩), False.elim⟩

/-- The edgeless graph `⊥` is `k`-conflict-free edge-colorable for every `k : ℕ`. -/
theorem isConflictFreeEdgeColorable_bot (k : ℕ) :
    (⊥ : SimpleGraph V).IsConflictFreeEdgeColorable k :=
  ((isConflictFreeEdgeColorable_zero_iff (⊥ : SimpleGraph V)).mpr rfl).mono (Nat.zero_le k)

/-- The line graph `G.lineGraph` is edgeless if and only if every vertex of `G` has at most one
neighbor (i.e. `G` is a matching plus isolated vertices). -/
theorem lineGraph_eq_bot_iff (G : SimpleGraph V) :
    G.lineGraph = ⊥ ↔ ∀ v : V, (G.neighborSet v).Subsingleton := by
  refine ⟨fun h v w₁ hw₁ w₂ hw₂ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hedge : (⟨s(v, w₁), hw₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), hw₂⟩ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hne hw
      · exact G.loopless.irrefl v (hw ▸ hw₁)
    have hadj : G.lineGraph.Adj ⟨s(v, w₁), hw₁⟩ ⟨s(v, w₂), hw₂⟩ :=
      lineGraph_adj_iff_exists.mpr ⟨hedge, v, Sym2.mem_mk_left v w₁, Sym2.mem_mk_left v w₂⟩
    exact (bot_adj _ _).mp (h ▸ hadj)
  · ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [bot_adj, iff_false]
    intro hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    have hw : w₁ = w₂ := h v he₁ he₂
    subst hw
    exact hne rfl

/-- A graph is `1`-conflict-free edge-colorable if and only if its line graph is edgeless. -/
theorem isConflictFreeEdgeColorable_one_iff (G : SimpleGraph V) :
    G.IsConflictFreeEdgeColorable 1 ↔ G.lineGraph = ⊥ := by
  rw [isConflictFreeEdgeColorable_iff_lineGraph, G.lineGraph.isClosedCFColorable_one_iff]

/-- A graph is `1`-conflict-free edge-colorable if and only if every vertex has at most one
neighbor. -/
theorem isConflictFreeEdgeColorable_one_iff_forall_subsingleton_neighborSet (G : SimpleGraph V) :
    G.IsConflictFreeEdgeColorable 1 ↔ ∀ v : V, (G.neighborSet v).Subsingleton :=
  G.isConflictFreeEdgeColorable_one_iff.trans G.lineGraph_eq_bot_iff

/-- Every graph with finitely many edges is `(G.edgeFinset.card)`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.IsConflictFreeEdgeColorable G.edgeFinset.card := by
  rw [isConflictFreeEdgeColorable_iff_lineGraph, edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact G.lineGraph.isClosedCFColorable_of_finite

/-- The edge map induced by `c.toSimpleGraph_hom` on a connected component is injective. -/
theorem toSimpleGraph_hom_mapEdgeSet_injective {G : SimpleGraph V}
    (c : G.ConnectedComponent) : Function.Injective c.toSimpleGraph_hom.mapEdgeSet :=
  fun ⟨_, _⟩ ⟨_, _⟩ heq ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))

/-- Closed edge neighborhoods around an edge of a connected component `c` pull back cleanly along
`c.toSimpleGraph_hom`. -/
theorem mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff {G : SimpleGraph V}
    (c : G.ConnectedComponent) (e : c.toSimpleGraph.edgeSet) (e' : G.edgeSet) :
    e' ∈ G.closedEdgeNeighborSet (c.toSimpleGraph_hom.mapEdgeSet e) ↔
      ∃ e'_c ∈ c.toSimpleGraph.closedEdgeNeighborSet e,
        c.toSimpleGraph_hom.mapEdgeSet e'_c = e' := by
  refine ⟨fun ⟨w, hw_e, hw_e'⟩ ↦ ?_, fun ⟨e'_c, ⟨v, hv₁, hv₂⟩, hmap⟩ ↦ ?_⟩
  · obtain ⟨v, hv_e, rfl⟩ := Sym2.mem_map.mp hw_e
    rcases e' with ⟨e', he'⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hw_e'
    exact ⟨⟨s(v, ⟨u, c.mem_supp_of_adj_mem_supp v.property he'⟩), he'⟩,
      ⟨v, hv_e, Sym2.mem_mk_left _ _⟩, Subtype.ext rfl⟩
  · rw [← hmap]
    exact ⟨v.val, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩

/-- A graph is `k`-conflict-free edge-colorable if and only if each of its connected components is
`k`-conflict-free edge-colorable. -/
theorem isConflictFreeEdgeColorable_iff_forall_connectedComponent (G : SimpleGraph V) (k : ℕ) :
    G.IsConflictFreeEdgeColorable k ↔
      ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsConflictFreeEdgeColorable k := by
  refine ⟨fun ⟨φ, hφ⟩ c ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨φ.pullback c.toSimpleGraph_hom, fun e ↦ ?_⟩
    obtain ⟨col, e₀, ⟨he₀, hcol⟩, huniq⟩ := hφ (c.toSimpleGraph_hom.mapEdgeSet e)
    obtain ⟨e₀_c, he₀_c, rfl⟩ := (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e e₀).mp he₀
    refine ⟨col, e₀_c, ⟨he₀_c, hcol⟩, fun e'_c ⟨he'_c, hcol'⟩ ↦
      toSimpleGraph_hom_mapEdgeSet_injective c (huniq _ ⟨?_, hcol'⟩)⟩
    exact (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e _).mpr ⟨e'_c, he'_c, rfl⟩
  · classical
    choose φ_c hφ_c using h
    let g : ∀ c : G.ConnectedComponent, ∀ x y : V, x ∈ c → y ∈ c → G.Adj x y → Fin k :=
      fun c x y hx hy hxy ↦ φ_c c ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
    have hg_congr : ∀ {c₁ c₂ : G.ConnectedComponent} (_ : c₁ = c₂)
        (x y : V) hx₁ hy₁ hx₂ hy₂ hxy, g c₁ x y hx₁ hy₁ hxy = g c₂ x y hx₂ hy₂ hxy := by
      rintro c _ rfl x y hx₁ hy₁ hx₂ hy₂ hxy; rfl
    let f : ∀ u v : V, G.Adj u v → Fin k := fun u v huv ↦
      g (G.connectedComponentMk u) u v ConnectedComponent.connectedComponentMk_mem
        ((G.connectedComponentMk u).mem_supp_of_adj_mem_supp
          ConnectedComponent.connectedComponentMk_mem huv) huv
    have hf_symm : ∀ (u v : V) (huv : G.Adj u v), f v u huv.symm = f u v huv := by
      intro u v huv
      have hc : G.connectedComponentMk v = G.connectedComponentMk u :=
        ConnectedComponent.connectedComponentMk_eq_of_adj huv.symm
      exact (hg_congr hc v u _ _ _ _ huv.symm).trans
        (congrArg (φ_c (G.connectedComponentMk u)) (Subtype.ext Sym2.eq_swap))
    let φ : G.EdgeLabeling (Fin k) := EdgeLabeling.mk f hf_symm
    have hpull : ∀ c : G.ConnectedComponent, φ.pullback c.toSimpleGraph_hom = φ_c c := by
      intro c
      refine EdgeLabeling.ext_get fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_
      have huvG : G.Adj u v := huv
      have hmap : c.toSimpleGraph_hom.mapEdgeSet ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩ = ⟨s(u, v), huvG⟩ :=
        Subtype.ext rfl
      rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply, hmap,
        ← EdgeLabeling.get_eq φ u v huvG, EdgeLabeling.get_mk, EdgeLabeling.get_eq]
      dsimp only [f]
      exact hg_congr (hu : G.connectedComponentMk u = c) u v _ _ hu hv huvG
    refine ⟨φ, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      let c := G.connectedComponentMk u
      have hu : u ∈ c := ConnectedComponent.connectedComponentMk_mem
      let e_c : c.toSimpleGraph.edgeSet := ⟨s(⟨u, hu⟩, ⟨v, c.mem_supp_of_adj_mem_supp hu he⟩), he⟩
      have hmap_e : c.toSimpleGraph_hom.mapEdgeSet e_c = ⟨s(u, v), he⟩ := Subtype.ext rfl
      obtain ⟨col, e₀_c, ⟨he₀_c, hcol⟩, huniq⟩ := hφ_c c e_c
      refine ⟨col, c.toSimpleGraph_hom.mapEdgeSet e₀_c, ⟨?_, (congrFun (hpull c) e₀_c).trans hcol⟩,
          fun e' ⟨he', hcol'⟩ ↦ ?_⟩
      · rw [← hmap_e]
        exact (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e_c _).mpr ⟨e₀_c, he₀_c, rfl⟩
      · rw [← hmap_e] at he'
        obtain ⟨e'_c, he'_c, rfl⟩ :=
          (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e_c e').mp he'
        exact congrArg c.toSimpleGraph_hom.mapEdgeSet
          (huniq e'_c ⟨he'_c, (congrFun (hpull c) e'_c).symm.trans hcol'⟩)

/-- The *conflict-free chromatic index* $\chi'_{\mathrm{CF}}(G) \in \mathbb{N}_\infty$: the least
`k : ℕ` for which `G` admits a conflict-free edge coloring with `Fin k`, or `⊤` if none exists. -/
noncomputable def conflictFreeChromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsConflictFreeEdgeColorable k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.conflictFreeChromaticIndex`. -/
lemma conflictFreeChromaticIndex_def (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex = ⨅ (k : ℕ) (_ : G.IsConflictFreeEdgeColorable k), (k : ℕ∞) := rfl

/-- The conflict-free chromatic index of `G` equals the closed-neighborhood conflict-free chromatic
number of its line graph `G.lineGraph`. -/
theorem conflictFreeChromaticIndex_eq_closedCFChromaticNumber_lineGraph (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex = G.lineGraph.closedCFChromaticNumber := by
  rw [conflictFreeChromaticIndex_def, G.lineGraph.closedCFChromaticNumber_def]
  simp only [isConflictFreeEdgeColorable_iff_lineGraph]

/-- If `G` is `k`-conflict-free edge-colorable, then `G.conflictFreeChromaticIndex ≤ k`. -/
theorem IsConflictFreeEdgeColorable.conflictFreeChromaticIndex_le {G : SimpleGraph V} {k : ℕ}
    (h : G.IsConflictFreeEdgeColorable k) : G.conflictFreeChromaticIndex ≤ k :=
  iInf₂_le k h

/-- Threshold characterization: `G.conflictFreeChromaticIndex ≤ k` if and only if
`G.IsConflictFreeEdgeColorable k`. -/
theorem conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable (G : SimpleGraph V) (k : ℕ) :
    G.conflictFreeChromaticIndex ≤ k ↔ G.IsConflictFreeEdgeColorable k := by
  rw [G.conflictFreeChromaticIndex_eq_closedCFChromaticNumber_lineGraph,
    G.lineGraph.closedCFChromaticNumber_le_iff_isClosedCFColorable,
    G.isConflictFreeEdgeColorable_iff_lineGraph]

/-- The conflict-free chromatic index never exceeds the proper chromatic index
`G.lineGraph.chromaticNumber`. -/
theorem conflictFreeChromaticIndex_le_chromaticNumber_lineGraph (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex ≤ G.lineGraph.chromaticNumber := by
  rw [G.conflictFreeChromaticIndex_eq_closedCFChromaticNumber_lineGraph]
  exact G.lineGraph.closedCFChromaticNumber_le_chromaticNumber

/-- By Vizing's theorem, every finite simple graph satisfies
$\chi'_{\mathrm{CF}}(G) \le \Delta(G) + 1$. -/
theorem conflictFreeChromaticIndex_le_maxDegree_add_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.conflictFreeChromaticIndex ≤ (G.maxDegree + 1 : ℕ) :=
  G.conflictFreeChromaticIndex_le_chromaticNumber_lineGraph.trans
    G.chromaticNumber_lineGraph_le_maxDegree_add_one

/-- Graph isomorphisms preserve `SimpleGraph.conflictFreeChromaticIndex`. -/
theorem Iso.conflictFreeChromaticIndex_eq {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') : G.conflictFreeChromaticIndex = G'.conflictFreeChromaticIndex := by
  simp only [conflictFreeChromaticIndex_def, f.isConflictFreeEdgeColorable_iff]

/-- Exact value characterization of `G.conflictFreeChromaticIndex = k` in `ℕ∞`. -/
theorem conflictFreeChromaticIndex_eq_iff (G : SimpleGraph V) (k : ℕ) :
    G.conflictFreeChromaticIndex = k ↔
      G.IsConflictFreeEdgeColorable k ∧ ∀ m < k, ¬ G.IsConflictFreeEdgeColorable m := by
  rw [G.conflictFreeChromaticIndex_eq_closedCFChromaticNumber_lineGraph,
    G.lineGraph.closedCFChromaticNumber_eq_iff]
  simp only [isConflictFreeEdgeColorable_iff_lineGraph]

/-- Successor characterization: `G.conflictFreeChromaticIndex = k + 1` if and only if `G` is
`(k + 1)`-conflict-free edge-colorable and not `k`-conflict-free edge-colorable. -/
theorem conflictFreeChromaticIndex_eq_succ_iff (G : SimpleGraph V) (k : ℕ) :
    G.conflictFreeChromaticIndex = (k + 1 : ℕ) ↔
      G.IsConflictFreeEdgeColorable (k + 1) ∧ ¬ G.IsConflictFreeEdgeColorable k := by
  rw [G.conflictFreeChromaticIndex_eq_closedCFChromaticNumber_lineGraph,
    G.lineGraph.closedCFChromaticNumber_eq_succ_iff]
  simp only [isConflictFreeEdgeColorable_iff_lineGraph]

/-- `G.conflictFreeChromaticIndex = 0` if and only if `G = ⊥`. -/
@[simp]
theorem conflictFreeChromaticIndex_eq_zero_iff (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable,
    isConflictFreeEdgeColorable_zero_iff]

/-- The edgeless graph `⊥` has conflict-free chromatic index `0`. -/
theorem conflictFreeChromaticIndex_bot : (⊥ : SimpleGraph V).conflictFreeChromaticIndex = 0 :=
  (conflictFreeChromaticIndex_eq_zero_iff (⊥ : SimpleGraph V)).mpr rfl

/-- `G.conflictFreeChromaticIndex = 1` if and only if `G` is nonempty (`G ≠ ⊥`) and its line graph
is edgeless (`G.lineGraph = ⊥`). -/
theorem conflictFreeChromaticIndex_eq_one_iff (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex = 1 ↔ G ≠ ⊥ ∧ G.lineGraph = ⊥ := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, conflictFreeChromaticIndex_eq_succ_iff,
    isConflictFreeEdgeColorable_one_iff, isConflictFreeEdgeColorable_zero_iff, and_comm]

/-- `G.conflictFreeChromaticIndex = 1` if and only if `G ≠ ⊥` and every vertex of `G` has at most
one neighbor. -/
theorem conflictFreeChromaticIndex_eq_one_iff_forall_subsingleton_neighborSet
    (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex = 1 ↔ G ≠ ⊥ ∧ ∀ v : V, (G.neighborSet v).Subsingleton := by
  rw [conflictFreeChromaticIndex_eq_one_iff, lineGraph_eq_bot_iff]

/-- For every graph with finitely many edges, `G.conflictFreeChromaticIndex ≤ G.edgeFinset.card`. -/
theorem conflictFreeChromaticIndex_le_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.conflictFreeChromaticIndex ≤ (G.edgeFinset.card : ℕ) :=
  G.isConflictFreeEdgeColorable_card_edgeFinset.conflictFreeChromaticIndex_le

/-- Each connected component of `G` has conflict-free chromatic index at most that of `G`. -/
theorem conflictFreeChromaticIndex_toSimpleGraph_le (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph.conflictFreeChromaticIndex ≤ G.conflictFreeChromaticIndex := by
  rw [G.conflictFreeChromaticIndex_def]; simp only [le_iInf_iff]
  exact fun k hk ↦
    ((G.isConflictFreeEdgeColorable_iff_forall_connectedComponent k).mp hk
      c).conflictFreeChromaticIndex_le

/-- If every connected component of `G` has conflict-free chromatic index at most `k`, then so does
`G`. -/
theorem conflictFreeChromaticIndex_le_of_forall_connectedComponent {G : SimpleGraph V} {k : ℕ∞}
    (h : ∀ c : G.ConnectedComponent, c.toSimpleGraph.conflictFreeChromaticIndex ≤ k) :
    G.conflictFreeChromaticIndex ≤ k := by
  by_cases htop : k = ⊤
  · simp [htop]
  · rw [← ENat.natCast_toNat htop, conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable,
      isConflictFreeEdgeColorable_iff_forall_connectedComponent]
    intro c
    rw [← conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable, ENat.natCast_toNat htop]
    exact h c

/-- The conflict-free chromatic index of `G` is the supremum over its connected components. -/
theorem conflictFreeChromaticIndex_eq_iSup_connectedComponent (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex =
      ⨆ c : G.ConnectedComponent, c.toSimpleGraph.conflictFreeChromaticIndex :=
  le_antisymm
    (conflictFreeChromaticIndex_le_of_forall_connectedComponent fun c ↦
      le_iSup (fun c' : G.ConnectedComponent ↦ c'.toSimpleGraph.conflictFreeChromaticIndex) c)
    (iSup_le G.conflictFreeChromaticIndex_toSimpleGraph_le)

end ConflictFreeChromaticIndex

end SimpleGraph
