module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Zero-Visibility Graph Searching and Vertex-Boundary Lower Bounds

This module develops closed neighborhoods, exterior and interior vertex boundaries, the
zero-visibility $k$-search game of Bernshteyn and Lee (*Electron. J. Combin.* 29 (2022), Paper
3.9), the inspection number $\mathrm{in}(G)$, its deterministic cleared-set and possible-set
characterizations, and vertex-boundary lower-bound criteria on finite simple graphs
(`SimpleGraph V`):

1. **Closed neighborhoods and vertex boundaries**: finite closed neighborhood
   `SimpleGraph.closedNhdFinset`, exterior vertex boundary `SimpleGraph.extBoundaryFinset`, and
   interior vertex boundary `SimpleGraph.intBoundaryFinset`, together with disjoint-union
   cardinality identities, complementation duality
   $\partial_G(S^c) = \partial'_G(S)$, positivity of vertex boundaries on proper nonempty subsets
   of connected graphs, and graph-isomorphism equivariance.
2. **Zero-visibility $k$-search game and deterministic evolution**: lazy walks
   `SimpleGraph.IsLazyWalk`, winning inspection sequences `SimpleGraph.IsSearchWin`, bounded-width
   existence `SimpleGraph.HasKSearchWin`, deterministic intruder-possible sets
   `SimpleGraph.searchPossibleStep` / `SimpleGraph.possibleAfter`, fully cleared sets
   `SimpleGraph.fullyClearedAfter` / `SimpleGraph.searchClearedStep`, immediate cleared sets
   `SimpleGraph.clearedImmediateAfter`, the exact boundary-erosion identity
   `SimpleGraph.searchClearedStep_eq_sdiff_intBoundaryFinset`, and the equivalence between winning
   strategies and emptying the possible set (or immediately clearing the whole graph on the final
   turn).
3. **Inspection number and vertex-boundary lower bounds**: the inspection number
   `SimpleGraph.inspectionNumber`, order/monotonicity/isomorphism API, nontrivial connected lower
   bound $2 \le \mathrm{in}(G)$, the Bernshteyn--Lee interior vertex-boundary criterion
   `SimpleGraph.exists_intBoundaryFinset_lt_of_inspectionNumber_le`, its exterior-boundary
   adaptation `SimpleGraph.exists_extBoundaryFinset_lt_of_inspectionNumber_le`, exact evaluations
   on edgeless and complete graphs, and concrete hypothesis-sharpness witnesses.

## Main declarations

- `SimpleGraph.closedNhdFinset`, `SimpleGraph.extBoundaryFinset`, `SimpleGraph.intBoundaryFinset`,
  `SimpleGraph.closedNhdFinset_eq_union_extBoundaryFinset`, `SimpleGraph.card_closedNhdFinset_eq`,
  `SimpleGraph.extBoundaryFinset_compl`, `SimpleGraph.intBoundaryFinset_compl`,
  `SimpleGraph.card_intBoundaryFinset_pos_of_connected`,
  `SimpleGraph.Iso.closedNhdFinset_image`, `SimpleGraph.Iso.extBoundaryFinset_image`,
  `SimpleGraph.Iso.intBoundaryFinset_image`
- `SimpleGraph.IsLazyWalk`, `SimpleGraph.IsSearchWin`, `SimpleGraph.HasKSearchWin`,
  `SimpleGraph.searchPossibleStep`, `SimpleGraph.possibleAfter`, `SimpleGraph.fullyClearedAfter`,
  `SimpleGraph.searchClearedStep`, `SimpleGraph.clearedImmediateAfter`,
  `SimpleGraph.searchClearedStep_eq_sdiff_intBoundaryFinset`,
  `SimpleGraph.isSearchWin_iff_possibleAfter_eq_empty`,
  `SimpleGraph.isSearchWin_of_fullyClearedAfter_eq_univ`,
  `SimpleGraph.isSearchWin_iff_clearedImmediateAfter_last_eq_univ`
- `SimpleGraph.inspectionNumber`, `SimpleGraph.hasKSearchWin_inspectionNumber`,
  `SimpleGraph.inspectionNumber_le_iff`, `SimpleGraph.inspectionNumber_le_card`,
  `SimpleGraph.one_le_inspectionNumber`, `SimpleGraph.two_le_inspectionNumber_of_connected`,
  `SimpleGraph.Iso.inspectionNumber_eq`
- `SimpleGraph.exists_intBoundaryFinset_lt_of_inspectionNumber_le`,
  `SimpleGraph.exists_extBoundaryFinset_lt_of_inspectionNumber_le`,
  `SimpleGraph.inspectionNumber_bot`, `SimpleGraph.inspectionNumber_top`,
  `SimpleGraph.inspectionNumber_bot_unit`, `SimpleGraph.inspectionNumber_top_fin2`,
  `SimpleGraph.not_exists_intBoundaryFinset_lt_unit`

## References

* Athipatana Iamphongsai, Teeradej Kittipassorn, *An Isoperimetric Inequality and
  Pursuit-Evasion Games on Triangular Grid Graphs*, arXiv:2312.12110 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Closed Neighborhoods and Vertex Boundaries -/

section VertexBoundaries

variable {V W : Type*} [Fintype V]

/-- The closed neighborhood $N_G[S] = \{u \in V \mid u \in S \lor \exists v \in S,\; v \sim_G u\}$
of a finite vertex set `S : Finset V` in a finite simple graph `G : SimpleGraph V`. -/
noncomputable def closedNhdFinset (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ u ∈ S ∨ ∃ v ∈ S, G.Adj v u

/-- Explicit `Finset.filter` characterization of `SimpleGraph.closedNhdFinset`. -/
theorem closedNhdFinset_def (G : SimpleGraph V) (S : Finset V)
    [DecidablePred fun u ↦ u ∈ S ∨ ∃ v ∈ S, G.Adj v u] :
    G.closedNhdFinset S = Finset.univ.filter fun u ↦ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  ext u
  simp [closedNhdFinset]

/-- Membership characterization for `SimpleGraph.closedNhdFinset`. -/
@[simp, grind =]
theorem mem_closedNhdFinset_iff {G : SimpleGraph V} {S : Finset V} {u : V} :
    u ∈ G.closedNhdFinset S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp [closedNhdFinset]

/-- The exterior vertex boundary
$\partial_G(S) = \{v \in V \setminus S \mid \exists u \in S,\; u \sim_G v\}$
of a finite vertex set `S : Finset V` in a finite simple graph `G : SimpleGraph V`. -/
noncomputable def extBoundaryFinset (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∉ S ∧ ∃ u ∈ S, G.Adj u v

/-- Explicit `Finset.filter` characterization of `SimpleGraph.extBoundaryFinset`. -/
theorem extBoundaryFinset_def (G : SimpleGraph V) (S : Finset V)
    [DecidablePred fun v ↦ v ∉ S ∧ ∃ u ∈ S, G.Adj u v] :
    G.extBoundaryFinset S = Finset.univ.filter fun v ↦ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  ext v
  simp [extBoundaryFinset]

/-- Membership characterization for `SimpleGraph.extBoundaryFinset`. -/
@[simp, grind =]
theorem mem_extBoundaryFinset_iff {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ G.extBoundaryFinset S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  simp [extBoundaryFinset]

/-- The interior vertex boundary
$\partial'_G(S) = \{u \in S \mid \exists v \in V \setminus S,\; u \sim_G v\}$
of a finite vertex set `S : Finset V` in a finite simple graph `G : SimpleGraph V`. -/
noncomputable def intBoundaryFinset (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ u ∈ S ∧ ∃ v ∉ S, G.Adj u v

/-- Explicit `Finset.filter` characterization of `SimpleGraph.intBoundaryFinset`. -/
theorem intBoundaryFinset_def (G : SimpleGraph V) (S : Finset V)
    [DecidablePred fun u ↦ u ∈ S ∧ ∃ v ∉ S, G.Adj u v] :
    G.intBoundaryFinset S = Finset.univ.filter fun u ↦ u ∈ S ∧ ∃ v ∉ S, G.Adj u v := by
  ext u
  simp [intBoundaryFinset]

/-- Membership characterization for `SimpleGraph.intBoundaryFinset`. -/
@[simp, grind =]
theorem mem_intBoundaryFinset_iff {G : SimpleGraph V} {S : Finset V} {u : V} :
    u ∈ G.intBoundaryFinset S ↔ u ∈ S ∧ ∃ v ∉ S, G.Adj u v := by
  simp [intBoundaryFinset]

/-- The closed neighborhood `G.closedNhdFinset S` is the union of `S` and
`G.extBoundaryFinset S`. -/
theorem closedNhdFinset_eq_union_extBoundaryFinset [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : G.closedNhdFinset S = S ∪ G.extBoundaryFinset S := by
  ext u
  simp only [mem_closedNhdFinset_iff, Finset.mem_union, mem_extBoundaryFinset_iff]
  tauto

/-- Every set `S` is disjoint from its exterior vertex boundary `G.extBoundaryFinset S`. -/
theorem disjoint_extBoundaryFinset (G : SimpleGraph V) (S : Finset V) :
    Disjoint S (G.extBoundaryFinset S) := by
  rw [Finset.disjoint_left]
  intro v hv hbv
  exact (mem_extBoundaryFinset_iff.mp hbv).1 hv

/-- The cardinality of the closed neighborhood equals `S.card + (G.extBoundaryFinset S).card`. -/
theorem card_closedNhdFinset_eq (G : SimpleGraph V) (S : Finset V) :
    (G.closedNhdFinset S).card = S.card + (G.extBoundaryFinset S).card := by
  classical
  rw [G.closedNhdFinset_eq_union_extBoundaryFinset S,
    Finset.card_union_of_disjoint (G.disjoint_extBoundaryFinset S)]

/-- Complementation duality: the exterior boundary of `Sᶜ` equals the interior boundary of `S`. -/
theorem extBoundaryFinset_compl [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.extBoundaryFinset Sᶜ = G.intBoundaryFinset S := by
  ext u
  simp only [mem_extBoundaryFinset_iff, Finset.mem_compl, not_not, mem_intBoundaryFinset_iff]
  constructor
  · rintro ⟨hu, v, hv, hadj⟩
    exact ⟨hu, v, hv, hadj.symm⟩
  · rintro ⟨hu, v, hv, hadj⟩
    exact ⟨hu, v, hv, hadj.symm⟩

/-- Complementation duality: the interior boundary of `Sᶜ` equals the exterior boundary of `S`. -/
theorem intBoundaryFinset_compl [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.intBoundaryFinset Sᶜ = G.extBoundaryFinset S := by
  rw [← G.extBoundaryFinset_compl Sᶜ, compl_compl]

/-- Cardinality form of complementation duality between exterior and interior boundaries. -/
theorem card_extBoundaryFinset_compl [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    (G.extBoundaryFinset Sᶜ).card = (G.intBoundaryFinset S).card := by
  rw [G.extBoundaryFinset_compl S]

/-- The interior vertex boundary of `S` is a subset of `S`. -/
theorem intBoundaryFinset_subset (G : SimpleGraph V) (S : Finset V) :
    G.intBoundaryFinset S ⊆ S := by
  intro u hu
  exact (mem_intBoundaryFinset_iff.mp hu).1

/-- The exterior boundary of the empty set is empty. -/
@[simp]
theorem extBoundaryFinset_empty (G : SimpleGraph V) : G.extBoundaryFinset ∅ = ∅ := by
  ext v
  simp

/-- The exterior boundary of the full vertex set is empty. -/
@[simp]
theorem extBoundaryFinset_univ (G : SimpleGraph V) : G.extBoundaryFinset Finset.univ = ∅ := by
  ext v
  simp

/-- The interior boundary of the empty set is empty. -/
@[simp]
theorem intBoundaryFinset_empty (G : SimpleGraph V) : G.intBoundaryFinset ∅ = ∅ := by
  ext u
  simp

/-- The interior boundary of the full vertex set is empty. -/
@[simp]
theorem intBoundaryFinset_univ (G : SimpleGraph V) : G.intBoundaryFinset Finset.univ = ∅ := by
  ext u
  simp

/-- The closed neighborhood of the empty set is empty. -/
@[simp]
theorem closedNhdFinset_empty (G : SimpleGraph V) : G.closedNhdFinset ∅ = ∅ := by
  ext u
  simp

/-- The closed neighborhood of the full vertex set is the full vertex set. -/
@[simp]
theorem closedNhdFinset_univ (G : SimpleGraph V) :
    G.closedNhdFinset Finset.univ = Finset.univ := by
  ext u
  simp

/-- Every set `S` is contained in its closed neighborhood `G.closedNhdFinset S`. -/
theorem subset_closedNhdFinset (G : SimpleGraph V) (S : Finset V) : S ⊆ G.closedNhdFinset S := by
  intro u hu
  exact mem_closedNhdFinset_iff.mpr (Or.inl hu)

/-- `SimpleGraph.closedNhdFinset` is monotone with respect to inclusion. -/
theorem closedNhdFinset_mono (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    G.closedNhdFinset S ⊆ G.closedNhdFinset T := by
  intro u hu
  rcases mem_closedNhdFinset_iff.mp hu with huS | ⟨v, hvS, hadj⟩
  · exact mem_closedNhdFinset_iff.mpr (Or.inl (h huS))
  · exact mem_closedNhdFinset_iff.mpr (Or.inr ⟨v, h hvS, hadj⟩)

/-- The closed neighborhood of `S` is empty if and only if `S` is empty. -/
theorem closedNhdFinset_eq_empty_iff (G : SimpleGraph V) (S : Finset V) :
    G.closedNhdFinset S = ∅ ↔ S = ∅ := by
  constructor
  · intro h
    exact Finset.subset_empty.mp ((G.subset_closedNhdFinset S).trans h.le)
  · rintro rfl
    exact G.closedNhdFinset_empty

/-- Membership in the closed neighborhood of a singleton `{v}`. -/
theorem mem_closedNhdFinset_singleton {G : SimpleGraph V} {u v : V} :
    u ∈ G.closedNhdFinset {v} ↔ u = v ∨ G.Adj v u := by
  simp

private lemma exists_mem_intBoundaryFinset_of_walk {G : SimpleGraph V} {S : Finset V}
    {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    (G.intBoundaryFinset S).Nonempty := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hw
    · exact ⟨a, mem_intBoundaryFinset_iff.mpr ⟨hu, b, hb, hadj⟩⟩

/-- Every nonempty proper subset of a connected finite graph has a nonempty interior vertex
boundary. -/
theorem intBoundaryFinset_nonempty_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    (G.intBoundaryFinset S).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  have hnotall : ∃ w : V, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hnu (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w, hw⟩ := hnotall
  obtain ⟨p⟩ := hconn u w
  exact exists_mem_intBoundaryFinset_of_walk p hu hw

/-- Every nonempty proper subset of a connected finite graph has positive interior vertex boundary
cardinality. -/
theorem card_intBoundaryFinset_pos_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    0 < (G.intBoundaryFinset S).card :=
  Finset.card_pos.mpr (G.intBoundaryFinset_nonempty_of_connected hconn hne hnu)

/-- Every nonempty proper subset of a connected finite graph has positive exterior vertex boundary
cardinality. -/
theorem card_extBoundaryFinset_pos_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    0 < (G.extBoundaryFinset S).card := by
  classical
  rw [← G.intBoundaryFinset_compl S]
  refine G.card_intBoundaryFinset_pos_of_connected hconn ?_ ?_
  · by_contra hne'
    rw [Finset.not_nonempty_iff_eq_empty] at hne'
    have huniv : S = Finset.univ := by
      have := congrArg (·ᶜ) hne'
      simpa using this
    exact hnu huniv
  · intro hcompl
    have hempty : S = ∅ := by
      have := congrArg (·ᶜ) hcompl
      simpa using this
    exact hne.ne_empty hempty

/-- Graph isomorphisms commute with `SimpleGraph.closedNhdFinset`. -/
theorem Iso.closedNhdFinset_image [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    H.closedNhdFinset (S.image e) = (G.closedNhdFinset S).image e := by
  ext w
  simp only [mem_closedNhdFinset_iff, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨y, ⟨v, hv, rfl⟩, hadj⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · refine ⟨e.symm w, Or.inr ⟨v, hv, ?_⟩, e.apply_symm_apply w⟩
      rw [← e.map_rel_iff]
      simpa using hadj
  · rintro ⟨u, hu | ⟨v, hv, hadj⟩, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨e v, ⟨v, hv, rfl⟩, e.map_rel_iff.mpr hadj⟩

/-- Graph isomorphisms commute with `SimpleGraph.extBoundaryFinset`. -/
theorem Iso.extBoundaryFinset_image [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    H.extBoundaryFinset (S.image e) = (G.extBoundaryFinset S).image e := by
  ext w
  simp only [mem_extBoundaryFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨hw, y, ⟨u, hu, rfl⟩, hadj⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩, u, hu, ?_⟩,
      e.apply_symm_apply w⟩
    rw [← e.map_rel_iff]
    simpa using hadj
  · rintro ⟨v, ⟨hvS, u, huS, hadj⟩, rfl⟩
    refine ⟨?_, e u, ⟨u, huS, rfl⟩, e.map_rel_iff.mpr hadj⟩
    rintro ⟨v', hv', heq⟩
    exact hvS (e.injective heq ▸ hv')

/-- Graph isomorphisms commute with `SimpleGraph.intBoundaryFinset`. -/
theorem Iso.intBoundaryFinset_image [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    H.intBoundaryFinset (S.image e) = (G.intBoundaryFinset S).image e := by
  ext w
  simp only [mem_intBoundaryFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, y, hy, hadj⟩
    refine ⟨u, ⟨hu, e.symm y, fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩, ?_⟩, rfl⟩
    rw [← e.map_rel_iff]
    simpa using hadj
  · rintro ⟨u, ⟨huS, v, hvS, hadj⟩, rfl⟩
    refine ⟨⟨u, huS, rfl⟩, e v, ?_, e.map_rel_iff.mpr hadj⟩
    rintro ⟨v', hv', heq⟩
    exact hvS (e.injective heq ▸ hv')

/-- Graph isomorphisms preserve the cardinality of `SimpleGraph.closedNhdFinset`. -/
theorem Iso.card_closedNhdFinset_image [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    (H.closedNhdFinset (S.image e)).card = (G.closedNhdFinset S).card := by
  rw [e.closedNhdFinset_image S, Finset.card_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve the cardinality of `SimpleGraph.extBoundaryFinset`. -/
theorem Iso.card_extBoundaryFinset_image [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    (H.extBoundaryFinset (S.image e)).card = (G.extBoundaryFinset S).card := by
  rw [e.extBoundaryFinset_image S, Finset.card_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve the cardinality of `SimpleGraph.intBoundaryFinset`. -/
theorem Iso.card_intBoundaryFinset_image [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    (H.intBoundaryFinset (S.image e)).card = (G.intBoundaryFinset S).card := by
  rw [e.intBoundaryFinset_image S, Finset.card_image_of_injective _ e.injective]

end VertexBoundaries

/-! ### Zero-Visibility $k$-Search Game and Deterministic Evolution -/

section SearchGameDefs

variable {V W : Type*}

/-- A trajectory `w : Fin T → V` is a *lazy walk* in `G : SimpleGraph V` if at every step the
intruder either stays at the current vertex or moves along an edge of `G`. -/
def IsLazyWalk (G : SimpleGraph V) {T : ℕ} (w : Fin T → V) : Prop :=
  ∀ (i : Fin T) (hi : i.val + 1 < T),
    w i = w ⟨i.val + 1, hi⟩ ∨ G.Adj (w i) (w ⟨i.val + 1, hi⟩)

/-- Definitional expansion of `SimpleGraph.IsLazyWalk`. -/
theorem isLazyWalk_def (G : SimpleGraph V) {T : ℕ} (w : Fin T → V) :
    G.IsLazyWalk w ↔
      ∀ (i : Fin T) (hi : i.val + 1 < T),
        w i = w ⟨i.val + 1, hi⟩ ∨ G.Adj (w i) (w ⟨i.val + 1, hi⟩) :=
  Iff.rfl

/-- Graph isomorphisms preserve lazy walks. -/
theorem Iso.isLazyWalk_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : ℕ} {w : Fin T → V} : H.IsLazyWalk (e ∘ w) ↔ G.IsLazyWalk w := by
  simp only [isLazyWalk_def, Function.comp_apply, e.injective.eq_iff, e.map_rel_iff]

/-- A finite sequence `seq : List (Finset V)` of inspected vertex sets is a *winning zero-visibility
search strategy* on `G` if every lazy walk of length `seq.length` intersects `seq[i]` at some turn
`i`. Note that the empty sequence `[]` is never winning. -/
def IsSearchWin (G : SimpleGraph V) (seq : List (Finset V)) : Prop :=
  ∀ w : Fin seq.length → V, G.IsLazyWalk w → ∃ i : Fin seq.length, w i ∈ seq[i]

/-- Definitional expansion of `SimpleGraph.IsSearchWin`. -/
theorem isSearchWin_def (G : SimpleGraph V) (seq : List (Finset V)) :
    G.IsSearchWin seq ↔
      ∀ w : Fin seq.length → V, G.IsLazyWalk w → ∃ i : Fin seq.length, w i ∈ seq[i] :=
  Iff.rfl

/-- The empty inspection sequence is never a winning search strategy. -/
@[simp]
theorem not_isSearchWin_nil (G : SimpleGraph V) : ¬ G.IsSearchWin [] := by
  intro h
  obtain ⟨i, _⟩ := h Fin.elim0 fun i _ ↦ Fin.elim0 i
  exact Fin.elim0 i

/-- A single-turn strategy `[X]` wins if and only if `X` contains every vertex of `V`. -/
theorem isSearchWin_singleton_iff (G : SimpleGraph V) (X : Finset V) :
    G.IsSearchWin [X] ↔ ∀ v : V, v ∈ X := by
  constructor
  · intro h v
    obtain ⟨i, hi⟩ := h (fun _ ↦ v) fun i hi ↦ by simp at hi
    simpa [Fin.eq_zero i] using hi
  · intro hv w _
    exact ⟨⟨0, by simp⟩, hv _⟩

/-- Winning search strategies are inherited by spanning subgraphs (`G ≤ H`). -/
theorem IsSearchWin.mono_graph {G H : SimpleGraph V} (hle : G ≤ H) {seq : List (Finset V)}
    (hwin : H.IsSearchWin seq) : G.IsSearchWin seq := by
  intro w hw
  refine hwin w fun i hi ↦ ?_
  rcases hw i hi with heq | hadj
  · exact Or.inl heq
  · exact Or.inr (hle hadj)

/-- Graph isomorphisms transport winning search strategies by mapping each inspected set. -/
theorem Iso.isSearchWin_map_image_iff [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {seq : List (Finset V)} :
    H.IsSearchWin (seq.map (Finset.image e)) ↔ G.IsSearchWin seq := by
  constructor
  · intro hH w hw
    let wH : Fin (seq.map (Finset.image e)).length → W :=
      fun i ↦ e (w (i.cast (List.length_map _)))
    have hwH : H.IsLazyWalk wH := by
      intro i hi
      have hi' : i.val + 1 < seq.length := by simpa using hi
      rcases hw (i.cast (List.length_map _)) hi' with heq | hadj
      · exact Or.inl (congrArg e heq)
      · exact Or.inr (e.map_rel_iff.mpr hadj)
    obtain ⟨i, hi⟩ := hH wH hwH
    have hi' : wH i ∈ (seq.map (Finset.image e))[i.val] := hi
    rw [List.getElem_map, Finset.mem_image] at hi'
    obtain ⟨u, hu, heu⟩ := hi'
    exact ⟨i.cast (List.length_map _), e.injective heu ▸ hu⟩
  · intro hG w hw
    let wG : Fin seq.length → V :=
      fun i ↦ e.symm (w (i.cast (List.length_map _).symm))
    have hwG : G.IsLazyWalk wG := by
      intro i hi
      have hi' : i.val + 1 < (seq.map (Finset.image e)).length := by simpa using hi
      rcases hw (i.cast (List.length_map _).symm) hi' with heq | hadj
      · exact Or.inl (congrArg e.symm heq)
      · exact Or.inr (e.symm.map_rel_iff.mpr hadj)
    obtain ⟨i, hi⟩ := hG wG hwG
    refine ⟨i.cast (List.length_map _).symm, ?_⟩
    change w (i.cast (List.length_map _).symm) ∈
      (seq.map (Finset.image e))[i.val]'(by simp)
    rw [List.getElem_map, Finset.mem_image]
    exact ⟨wG i, hi, e.apply_symm_apply _⟩

/-- `G.HasKSearchWin k` asserts that the searcher has a winning zero-visibility search strategy
inspecting at most `k` vertices on each turn. -/
def HasKSearchWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ seq : List (Finset V), (∀ X ∈ seq, X.card ≤ k) ∧ G.IsSearchWin seq

/-- Definitional expansion of `SimpleGraph.HasKSearchWin`. -/
theorem hasKSearchWin_def (G : SimpleGraph V) (k : ℕ) :
    G.HasKSearchWin k ↔
      ∃ seq : List (Finset V), (∀ X ∈ seq, X.card ≤ k) ∧ G.IsSearchWin seq :=
  Iff.rfl

/-- Monotonicity of `SimpleGraph.HasKSearchWin` in the number of searchers `k`. -/
theorem hasKSearchWin_mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : G.HasKSearchWin k₁) : G.HasKSearchWin k₂ := by
  obtain ⟨seq, hcard, hwin⟩ := h
  exact ⟨seq, fun X hX ↦ (hcard X hX).trans hk, hwin⟩

/-- Monotonicity of `SimpleGraph.HasKSearchWin` under spanning subgraphs (`G ≤ H`). -/
theorem HasKSearchWin.mono_graph {G H : SimpleGraph V} (hle : G ≤ H) {k : ℕ}
    (h : H.HasKSearchWin k) : G.HasKSearchWin k := by
  obtain ⟨seq, hcard, hwin⟩ := h
  exact ⟨seq, hcard, hwin.mono_graph hle⟩

/-- Graph isomorphisms preserve existence of a winning `k`-search strategy. -/
theorem Iso.hasKSearchWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    H.HasKSearchWin k ↔ G.HasKSearchWin k := by
  classical
  constructor
  · rintro ⟨seq, hcard, hwin⟩
    refine ⟨seq.map (Finset.image e.symm), ?_, (e.symm.isSearchWin_map_image_iff).mpr hwin⟩
    intro Y hY
    rw [List.mem_map] at hY
    obtain ⟨X, hX, rfl⟩ := hY
    rw [Finset.card_image_of_injective _ e.symm.injective]
    exact hcard X hX
  · rintro ⟨seq, hcard, hwin⟩
    refine ⟨seq.map (Finset.image e), ?_, (e.isSearchWin_map_image_iff).mpr hwin⟩
    intro Y hY
    rw [List.mem_map] at hY
    obtain ⟨X, hX, rfl⟩ := hY
    rw [Finset.card_image_of_injective _ e.injective]
    exact hcard X hX

end SearchGameDefs

section DeterministicEvolution

variable {V : Type*} [Fintype V]

/-- One deterministic turn of the intruder-possible set: removing the inspected vertices `X` from
the current possible set `P`, then expanding by the closed neighborhood `G.closedNhdFinset`. -/
noncomputable def searchPossibleStep (G : SimpleGraph V) (P X : Finset V) : Finset V := by
  classical
  exact G.closedNhdFinset (P \ X)

/-- Definitional expansion of `SimpleGraph.searchPossibleStep`. -/
theorem searchPossibleStep_def [DecidableEq V] (G : SimpleGraph V) (P X : Finset V) :
    G.searchPossibleStep P X = G.closedNhdFinset (P \ X) := by
  ext v
  simp [searchPossibleStep]

/-- Membership characterization for `SimpleGraph.searchPossibleStep`. -/
@[simp, grind =]
theorem mem_searchPossibleStep_iff {G : SimpleGraph V} {P X : Finset V} {v : V} :
    v ∈ G.searchPossibleStep P X ↔ (v ∈ P ∧ v ∉ X) ∨ ∃ u ∈ P, u ∉ X ∧ G.Adj u v := by
  classical
  simp only [searchPossibleStep, mem_closedNhdFinset_iff, Finset.mem_sdiff]
  constructor
  · rintro (h | ⟨u, ⟨huP, huX⟩, hadj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, huP, huX, hadj⟩
  · rintro (h | ⟨u, huP, huX, hadj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, ⟨huP, huX⟩, hadj⟩

/-- The set of vertices where the intruder can reside after the inspection sequence `seq` has been
executed and the intruder has made a lazy move following the last inspection. -/
noncomputable def possibleAfter (G : SimpleGraph V) (seq : List (Finset V)) : Finset V :=
  seq.foldl G.searchPossibleStep Finset.univ

/-- Definitional expansion of `SimpleGraph.possibleAfter`. -/
theorem possibleAfter_def (G : SimpleGraph V) (seq : List (Finset V)) :
    G.possibleAfter seq = seq.foldl G.searchPossibleStep Finset.univ :=
  rfl

/-- Before any inspection, every vertex is a possible intruder position. -/
@[simp, grind =]
theorem possibleAfter_nil (G : SimpleGraph V) : G.possibleAfter [] = Finset.univ :=
  rfl

/-- Appending one inspection `X` updates `SimpleGraph.possibleAfter` via `searchPossibleStep`. -/
theorem possibleAfter_append_singleton (G : SimpleGraph V) (seq : List (Finset V)) (X : Finset V) :
    G.possibleAfter (seq ++ [X]) = G.searchPossibleStep (G.possibleAfter seq) X := by
  simp [possibleAfter, List.foldl_append]

/-- The set of vertices that are *fully cleared* (impossible for the intruder to occupy) after the
inspection sequence `seq` and the subsequent lazy intruder move. -/
noncomputable def fullyClearedAfter (G : SimpleGraph V) (seq : List (Finset V)) : Finset V := by
  classical
  exact (G.possibleAfter seq)ᶜ

/-- Definitional expansion of `SimpleGraph.fullyClearedAfter`. -/
theorem fullyClearedAfter_def [DecidableEq V] (G : SimpleGraph V) (seq : List (Finset V)) :
    G.fullyClearedAfter seq = (G.possibleAfter seq)ᶜ := by
  ext v
  simp [fullyClearedAfter]

/-- Membership characterization for `SimpleGraph.fullyClearedAfter`. -/
@[simp, grind =]
theorem mem_fullyClearedAfter_iff {G : SimpleGraph V} {seq : List (Finset V)} {v : V} :
    v ∈ G.fullyClearedAfter seq ↔ v ∉ G.possibleAfter seq := by
  classical
  simp [fullyClearedAfter]

/-- Before any inspection, no vertex is fully cleared. -/
@[simp, grind =]
theorem fullyClearedAfter_nil (G : SimpleGraph V) : G.fullyClearedAfter [] = ∅ := by
  ext v
  simp

/-- Dual step on fully cleared vertex sets: `G.searchClearedStep C X` is the set of vertices that
remain free of the intruder after inspecting `X` and allowing one lazy intruder move. -/
noncomputable def searchClearedStep (G : SimpleGraph V) (C X : Finset V) : Finset V := by
  classical
  exact (G.searchPossibleStep Cᶜ X)ᶜ

/-- Definitional expansion of `SimpleGraph.searchClearedStep`. -/
theorem searchClearedStep_def [DecidableEq V] (G : SimpleGraph V) (C X : Finset V) :
    G.searchClearedStep C X = (G.searchPossibleStep Cᶜ X)ᶜ := by
  ext v
  simp [searchClearedStep]

/-- Membership characterization for `SimpleGraph.searchClearedStep`: a vertex `v` is fully cleared
after inspecting `X` if and only if `v` and all its neighbors lie in `C ∪ X`. -/
theorem mem_searchClearedStep_iff {G : SimpleGraph V} {C X : Finset V} {v : V} :
    v ∈ G.searchClearedStep C X ↔
      (v ∈ C ∨ v ∈ X) ∧ ∀ u, G.Adj u v → u ∈ C ∨ u ∈ X := by
  classical
  simp only [searchClearedStep, Finset.mem_compl, mem_searchPossibleStep_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hnv
      push Not at hnv
      exact h (Or.inl hnv)
    · intro u hadj
      by_contra hnu
      push Not at hnu
      exact h (Or.inr ⟨u, hnu.1, hnu.2, hadj⟩)
  · rintro ⟨hv, hnbr⟩ (⟨hvc, hvx⟩ | ⟨u, huc, hux, hadj⟩)
    · exact hv.elim hvc hvx
    · exact (hnbr u hadj).elim huc hux

/-- Closed-neighborhood characterization of `SimpleGraph.searchClearedStep`: `v` is fully cleared
if and only if its closed neighborhood `G.closedNhdFinset {v}` is contained in `C ∪ X`. -/
theorem mem_searchClearedStep_iff_closedNhd [DecidableEq V] {G : SimpleGraph V}
    {C X : Finset V} {v : V} :
    v ∈ G.searchClearedStep C X ↔ ∀ u ∈ G.closedNhdFinset {v}, u ∈ C ∪ X := by
  simp only [mem_searchClearedStep_iff, mem_closedNhdFinset_singleton, Finset.mem_union]
  constructor
  · rintro ⟨hv, hnbr⟩ u (rfl | hadj)
    · exact hv
    · exact hnbr u hadj.symm
  · intro hall
    refine ⟨hall v (Or.inl rfl), fun u hadj ↦ hall u (Or.inr hadj.symm)⟩

/-- Boundary-erosion identity: `G.searchClearedStep C X` equals `(C ∪ X) \ G.intBoundaryFinset
(C ∪ X)`. -/
theorem searchClearedStep_eq_sdiff_intBoundaryFinset [DecidableEq V] (G : SimpleGraph V)
    (C X : Finset V) :
    G.searchClearedStep C X = (C ∪ X) \ G.intBoundaryFinset (C ∪ X) := by
  ext v
  simp only [mem_searchClearedStep_iff, Finset.mem_sdiff, Finset.mem_union,
    mem_intBoundaryFinset_iff]
  constructor
  · rintro ⟨hv, hnbr⟩
    refine ⟨hv, ?_⟩
    rintro ⟨_, u, hu, hadj⟩
    exact hu (hnbr u hadj.symm)
  · rintro ⟨hv, hnb⟩
    refine ⟨hv, fun u hadj ↦ ?_⟩
    by_contra hu
    exact hnb ⟨hv, u, hu, hadj.symm⟩

/-- Appending an inspection `X` updates `SimpleGraph.fullyClearedAfter` via
`SimpleGraph.searchClearedStep`. -/
theorem fullyClearedAfter_append_singleton (G : SimpleGraph V) (seq : List (Finset V))
    (X : Finset V) :
    G.fullyClearedAfter (seq ++ [X]) = G.searchClearedStep (G.fullyClearedAfter seq) X := by
  classical
  have hcompl : (G.fullyClearedAfter seq)ᶜ = G.possibleAfter seq := by
    ext v
    simp
  ext v
  rw [mem_fullyClearedAfter_iff, possibleAfter_append_singleton,
    searchClearedStep_def, Finset.mem_compl, hcompl]

/-- Every vertex is fully cleared after `seq` if and only if the possible set after `seq` is
empty. -/
theorem fullyClearedAfter_eq_univ_iff_possibleAfter_eq_empty (G : SimpleGraph V)
    (seq : List (Finset V)) :
    G.fullyClearedAfter seq = Finset.univ ↔ G.possibleAfter seq = ∅ := by
  constructor
  · intro h
    ext v
    have hv : v ∈ G.fullyClearedAfter seq := h ▸ Finset.mem_univ v
    simp [mem_fullyClearedAfter_iff.mp hv]
  · intro h
    ext v
    simp [h]

/-- A vertex `v` belongs to `G.possibleAfter seq` if and only if there is a lazy walk of length
`seq.length + 1` ending at `v` that avoids `seq[i]` at every turn `i < seq.length`. -/
theorem mem_possibleAfter_iff_exists_lazyWalk (G : SimpleGraph V) (seq : List (Finset V)) (v : V) :
    v ∈ G.possibleAfter seq ↔
      ∃ w : Fin (seq.length + 1) → V,
        G.IsLazyWalk w ∧ w ⟨seq.length, Nat.lt_succ_self _⟩ = v ∧
          ∀ i : Fin seq.length, w i.castSucc ∉ seq[i] := by
  induction seq using List.reverseRecOn generalizing v with
  | nil =>
    simp only [possibleAfter_nil, Finset.mem_univ, List.length_nil, true_iff]
    refine ⟨fun _ ↦ v, fun i hi ↦ by omega, rfl, fun i ↦ Fin.elim0 i⟩
  | append_singleton pref X ih =>
    rw [possibleAfter_append_singleton, mem_searchPossibleStep_iff]
    have hlen : (pref ++ [X]).length = pref.length + 1 := by simp
    constructor
    · intro hv
      have hu : ∃ u ∈ G.possibleAfter pref, u ∉ X ∧ (u = v ∨ G.Adj u v) := by
        rcases hv with ⟨hvP, hvX⟩ | ⟨u, huP, huX, hadj⟩
        · exact ⟨v, hvP, hvX, Or.inl rfl⟩
        · exact ⟨u, huP, huX, Or.inr hadj⟩
      obtain ⟨u, huP, huX, hstep⟩ := hu
      obtain ⟨w', hw', hwend, hwavoid⟩ := (ih u).mp huP
      let w : Fin ((pref ++ [X]).length + 1) → V := fun i ↦
        if hi : i.val ≤ pref.length then w' ⟨i.val, Nat.lt_succ_of_le hi⟩ else v
      refine ⟨w, ?_, ?_, ?_⟩
      · intro i hi
        have hi' : i.val + 1 ≤ pref.length + 1 := by omega
        by_cases hlt : i.val < pref.length
        · have h1 : i.val ≤ pref.length := Nat.le_of_lt hlt
          have h2 : i.val + 1 ≤ pref.length := hlt
          simpa [w, h1, h2] using hw' ⟨i.val, Nat.lt_succ_of_le h1⟩ (Nat.lt_succ_of_le h2)
        · have heq : i.val = pref.length := by omega
          have h1 : i.val ≤ pref.length := Nat.le_of_eq heq
          have h2 : ¬ i.val + 1 ≤ pref.length := by omega
          simpa [w, h1, h2, heq, hwend] using hstep
      · simp [w]
      · intro i
        by_cases hlt : i.val < pref.length
        · have h1 : i.val ≤ pref.length := Nat.le_of_lt hlt
          have hget : (pref ++ [X])[i.val] = pref[i.val] :=
            List.getElem_append_left hlt
          simpa [w, h1, hget] using hwavoid ⟨i.val, hlt⟩
        · have heq : i.val = pref.length := by omega
          have h1 : i.val ≤ pref.length := Nat.le_of_eq heq
          have hget : (pref ++ [X])[i.val] = X := by
            simp [heq]
          simpa [w, h1, heq, hget, hwend] using huX
    · rintro ⟨w, hw, hwend, hwavoid⟩
      let w' : Fin (pref.length + 1) → V := fun i ↦ w ⟨i.val, by omega⟩
      have hw' : G.IsLazyWalk w' := by
        intro i hi
        exact hw ⟨i.val, by omega⟩ (by simpa [hlen] using Nat.lt_succ_of_lt hi)
      have hwavoid' : ∀ i : Fin pref.length, w' i.castSucc ∉ pref[i] := by
        intro i
        have hget : (pref ++ [X])[i.val]'(by omega) = pref[i.val] :=
          List.getElem_append_left i.isLt
        simpa [w', hget] using hwavoid ⟨i.val, by omega⟩
      have huP : w' ⟨pref.length, Nat.lt_succ_self _⟩ ∈ G.possibleAfter pref :=
        (ih _).mpr ⟨w', hw', rfl, hwavoid'⟩
      have huX : w' ⟨pref.length, Nat.lt_succ_self _⟩ ∉ X := by
        have hget : (pref ++ [X])[pref.length]'(by omega) = X := by simp
        simpa [w', hget] using hwavoid ⟨pref.length, by omega⟩
      have hstep :
          w' ⟨pref.length, Nat.lt_succ_self _⟩ = v ∨
            G.Adj (w' ⟨pref.length, Nat.lt_succ_self _⟩) v := by
        have hlast := hw ⟨pref.length, by omega⟩ (by simp [hlen])
        have hidx : (⟨pref.length + 1, by simp [hlen]⟩ : Fin ((pref ++ [X]).length + 1)) =
            ⟨(pref ++ [X]).length, Nat.lt_succ_self _⟩ := by
          ext
          exact hlen.symm
        simpa [w', hidx, hwend] using hlast
      rcases hstep with rfl | hadj
      · exact Or.inl ⟨huP, huX⟩
      · exact Or.inr ⟨_, huP, huX, hadj⟩

/-- A nonempty inspection sequence `seq` is a winning search strategy if and only if
`G.possibleAfter seq = ∅`. -/
theorem isSearchWin_iff_possibleAfter_eq_empty (G : SimpleGraph V) {seq : List (Finset V)}
    (hseq : seq ≠ []) : G.IsSearchWin seq ↔ G.possibleAfter seq = ∅ := by
  classical
  have hsplit : seq = seq.dropLast ++ [seq.getLast hseq] :=
    (List.dropLast_append_getLast hseq).symm
  generalize hpref : seq.dropLast = pref at hsplit
  generalize hlast : seq.getLast hseq = X at hsplit
  subst hsplit
  have hlen : (pref ++ [X]).length = pref.length + 1 := by simp
  rw [possibleAfter_append_singleton, searchPossibleStep_def, closedNhdFinset_eq_empty_iff,
    Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro hwin u huP
    by_contra huX
    obtain ⟨w', hw', hwend, hwavoid⟩ := (G.mem_possibleAfter_iff_exists_lazyWalk pref u).mp huP
    let w : Fin (pref ++ [X]).length → V := fun i ↦ w' (i.cast hlen)
    have hw : G.IsLazyWalk w := by
      intro i hi
      have hi' : (i.cast hlen).val + 1 < pref.length + 1 := by simpa [hlen] using hi
      exact hw' (i.cast hlen) hi'
    obtain ⟨i, hi⟩ := hwin w hw
    by_cases hlt : i.val < pref.length
    · have hget : (pref ++ [X])[i.val] = pref[i.val] := List.getElem_append_left hlt
      have hfin : i.cast hlen = (⟨i.val, hlt⟩ : Fin pref.length).castSucc := by
        ext
        rfl
      exact hwavoid ⟨i.val, hlt⟩ (by simpa [w, hget, hfin] using hi)
    · have heq : i.val = pref.length := by omega
      have hget : (pref ++ [X])[i.val] = X := by simp [heq]
      have hfin : i.cast hlen = ⟨pref.length, Nat.lt_succ_self _⟩ := by
        ext
        exact heq
      have hwi : w i = u := by simpa [w, hfin] using hwend
      exact huX (by simpa [hget, hwi] using hi)
  · intro hsub w hw
    by_contra hnone
    push Not at hnone
    let w' : Fin (pref.length + 1) → V := fun i ↦ w (i.cast hlen.symm)
    have hw' : G.IsLazyWalk w' := by
      intro i hi
      have hi' : (i.cast hlen.symm).val + 1 < (pref ++ [X]).length := by simpa [hlen] using hi
      exact hw (i.cast hlen.symm) hi'
    have hwavoid : ∀ i : Fin pref.length, w' i.castSucc ∉ pref[i] := by
      intro i
      have hget : (pref ++ [X])[i.val]'(by omega) = pref[i.val] := List.getElem_append_left i.isLt
      have hfin : i.castSucc.cast hlen.symm = ⟨i.val, by omega⟩ := by
        ext
        rfl
      simpa [w', hget, hfin] using hnone ⟨i.val, by omega⟩
    have huP : w' ⟨pref.length, Nat.lt_succ_self _⟩ ∈ G.possibleAfter pref :=
      (G.mem_possibleAfter_iff_exists_lazyWalk pref _).mpr ⟨w', hw', rfl, hwavoid⟩
    have huX : w' ⟨pref.length, Nat.lt_succ_self _⟩ ∈ X := hsub huP
    have hget : (pref ++ [X])[pref.length]'(by omega) = X := by simp
    have hfin : (⟨pref.length, Nat.lt_succ_self _⟩ : Fin (pref.length + 1)).cast hlen.symm =
        ⟨pref.length, by omega⟩ := by
      ext
      rfl
    exact hnone ⟨pref.length, by omega⟩ (by simpa [w', hget, hfin] using huX)

/-- A nonempty inspection sequence `seq` is a winning search strategy if and only if every vertex is
fully cleared after `seq`. -/
theorem isSearchWin_iff_fullyClearedAfter_eq_univ (G : SimpleGraph V) {seq : List (Finset V)}
    (hseq : seq ≠ []) : G.IsSearchWin seq ↔ G.fullyClearedAfter seq = Finset.univ := by
  rw [G.isSearchWin_iff_possibleAfter_eq_empty hseq,
    G.fullyClearedAfter_eq_univ_iff_possibleAfter_eq_empty seq]

/-- Sufficient condition for a nonempty sequence `seq` to be a winning search strategy: its fully
cleared set equals `Finset.univ`. -/
theorem isSearchWin_of_fullyClearedAfter_eq_univ (G : SimpleGraph V) {seq : List (Finset V)}
    (hseq : seq ≠ []) (h : G.fullyClearedAfter seq = Finset.univ) : G.IsSearchWin seq :=
  (G.isSearchWin_iff_fullyClearedAfter_eq_univ hseq).mpr h

/-- The *immediate cleared set* `G.clearedImmediateAfter seq t` right after turn `t`'s inspection
(before the intruder moves following turn `t`): the union of the vertices fully cleared by the
first `t` turns with the `t`-th inspected set `seq.getD t ∅`. -/
noncomputable def clearedImmediateAfter (G : SimpleGraph V) (seq : List (Finset V)) (t : ℕ) :
    Finset V := by
  classical
  exact G.fullyClearedAfter (seq.take t) ∪ seq.getD t ∅

/-- Definitional expansion of `SimpleGraph.clearedImmediateAfter`. -/
theorem clearedImmediateAfter_def [DecidableEq V] (G : SimpleGraph V) (seq : List (Finset V))
    (t : ℕ) :
    G.clearedImmediateAfter seq t = G.fullyClearedAfter (seq.take t) ∪ seq.getD t ∅ := by
  ext v
  simp [clearedImmediateAfter]

/-- At turn `0` of a nonempty sequence `seq`, the immediate cleared set is `seq[0]`. -/
theorem clearedImmediateAfter_zero (G : SimpleGraph V) {seq : List (Finset V)}
    (h0 : 0 < seq.length) : G.clearedImmediateAfter seq 0 = seq[0] := by
  classical
  simp [clearedImmediateAfter_def, List.getD, List.getElem?_eq_getElem h0]

/-- For `t < seq.length`, `G.clearedImmediateAfter seq t` is `G.fullyClearedAfter (seq.take t) ∪
seq[t]`. -/
theorem clearedImmediateAfter_eq_union [DecidableEq V] (G : SimpleGraph V)
    {seq : List (Finset V)} {t : ℕ} (ht : t < seq.length) :
    G.clearedImmediateAfter seq t = G.fullyClearedAfter (seq.take t) ∪ seq[t] := by
  rw [G.clearedImmediateAfter_def seq t, List.getD, List.getElem?_eq_getElem ht, Option.getD_some]

/-- After turn `t`'s inspection and the subsequent intruder move, the fully cleared set is obtained
by removing the interior vertex boundary from `G.clearedImmediateAfter seq t`. -/
theorem fullyClearedAfter_take_succ_eq_sdiff_intBoundaryFinset [DecidableEq V]
    (G : SimpleGraph V) {seq : List (Finset V)} {t : ℕ} (ht : t < seq.length) :
    G.fullyClearedAfter (seq.take (t + 1)) =
      G.clearedImmediateAfter seq t \ G.intBoundaryFinset (G.clearedImmediateAfter seq t) := by
  rw [List.take_succ_eq_append_getElem ht, G.fullyClearedAfter_append_singleton,
    G.searchClearedStep_eq_sdiff_intBoundaryFinset, G.clearedImmediateAfter_eq_union ht]

/-- Recurrence for `SimpleGraph.clearedImmediateAfter` across consecutive turns `t` and `t + 1`. -/
theorem clearedImmediateAfter_succ_eq [DecidableEq V] (G : SimpleGraph V)
    {seq : List (Finset V)} {t : ℕ} (ht : t + 1 < seq.length) :
    G.clearedImmediateAfter seq (t + 1) =
      (G.clearedImmediateAfter seq t \ G.intBoundaryFinset (G.clearedImmediateAfter seq t)) ∪
        seq[t + 1] := by
  rw [G.clearedImmediateAfter_eq_union ht,
    G.fullyClearedAfter_take_succ_eq_sdiff_intBoundaryFinset (Nat.lt_of_succ_lt ht)]

/-- Pointwise recurrence for `SimpleGraph.clearedImmediateAfter`: a vertex `v` is immediately
cleared at turn `t + 1` if and only if it is inspected at turn `t + 1`, or both `v` and every
neighbor of `v` were immediately cleared at turn `t`. -/
theorem mem_clearedImmediateAfter_succ_iff {G : SimpleGraph V} {seq : List (Finset V)}
    {t : ℕ} (ht : t + 1 < seq.length) {v : V} :
    v ∈ G.clearedImmediateAfter seq (t + 1) ↔
      v ∈ seq[t + 1] ∨
        (v ∈ G.clearedImmediateAfter seq t ∧
          ∀ u, G.Adj u v → u ∈ G.clearedImmediateAfter seq t) := by
  classical
  rw [G.clearedImmediateAfter_succ_eq ht, Finset.mem_union, Finset.mem_sdiff,
    mem_intBoundaryFinset_iff]
  constructor
  · rintro (⟨hv, hnb⟩ | hvX)
    · refine Or.inr ⟨hv, fun u hadj ↦ ?_⟩
      by_contra hu
      exact hnb ⟨hv, u, hu, hadj.symm⟩
    · exact Or.inl hvX
  · rintro (hvX | ⟨hv, hnbr⟩)
    · exact Or.inr hvX
    · refine Or.inl ⟨hv, ?_⟩
      rintro ⟨_, u, hu, hadj⟩
      exact hu (hnbr u hadj.symm)

/-- A nonempty inspection sequence `seq` is a winning search strategy if and only if the immediate
cleared set on the final turn `seq.length - 1` equals `Finset.univ`. -/
theorem isSearchWin_iff_clearedImmediateAfter_last_eq_univ (G : SimpleGraph V)
    {seq : List (Finset V)} (hseq : seq ≠ []) :
    G.IsSearchWin seq ↔ G.clearedImmediateAfter seq (seq.length - 1) = Finset.univ := by
  classical
  have hpos : 0 < seq.length := List.length_pos_of_ne_nil hseq
  have hlt : seq.length - 1 < seq.length := Nat.sub_lt hpos Nat.one_pos
  have htake : seq.take (seq.length - 1 + 1) = seq := by
    rw [Nat.sub_add_cancel hpos, List.take_length]
  rw [G.isSearchWin_iff_fullyClearedAfter_eq_univ hseq]
  have hfc : G.fullyClearedAfter seq =
      G.clearedImmediateAfter seq (seq.length - 1) \
        G.intBoundaryFinset (G.clearedImmediateAfter seq (seq.length - 1)) := by
    conv_lhs => rw [← htake]
    exact G.fullyClearedAfter_take_succ_eq_sdiff_intBoundaryFinset hlt
  rw [hfc]
  constructor
  · intro h
    exact Finset.eq_univ_iff_forall.mpr fun v ↦ Finset.sdiff_subset (h ▸ Finset.mem_univ v)
  · intro h
    rw [h, G.intBoundaryFinset_univ, Finset.sdiff_empty]

end DeterministicEvolution

/-! ### Inspection Number and Vertex-Boundary Lower Bounds -/

section InspectionNumber

variable {V W : Type*}

/-- Every finite simple graph `G` admits a winning search strategy inspecting at most
`Fintype.card V` vertices per turn (namely `[Finset.univ]`). -/
theorem exists_hasKSearchWin [Finite V] (G : SimpleGraph V) : ∃ k : ℕ, G.HasKSearchWin k := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, [Finset.univ], ?_, ?_⟩
  · intro X hX
    simp only [List.mem_singleton] at hX
    subst hX
    simp
  · rw [G.isSearchWin_singleton_iff]
    intro v
    exact Finset.mem_univ v

variable [Fintype V]

/-- The *inspection number* $\mathrm{in}(G)$ of a finite simple graph `G : SimpleGraph V`: the
minimum number `k : ℕ` of vertices inspected per turn for which the searcher has a winning
zero-visibility search strategy. -/
noncomputable def inspectionNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find G.exists_hasKSearchWin

/-- Definitional expansion of `SimpleGraph.inspectionNumber`. -/
theorem inspectionNumber_def (G : SimpleGraph V) [d : DecidablePred G.HasKSearchWin] :
    G.inspectionNumber = @Nat.find G.HasKSearchWin d G.exists_hasKSearchWin := by
  dsimp only [inspectionNumber]
  exact le_antisymm
    (@Nat.find_min' _ (fun a ↦ Classical.propDecidable (G.HasKSearchWin a))
      G.exists_hasKSearchWin _ (@Nat.find_spec _ d G.exists_hasKSearchWin))
    (@Nat.find_min' _ d G.exists_hasKSearchWin _
      (@Nat.find_spec _ (fun a ↦ Classical.propDecidable (G.HasKSearchWin a))
        G.exists_hasKSearchWin))

/-- Every finite graph `G` admits a winning search strategy with `G.inspectionNumber` searchers. -/
theorem hasKSearchWin_inspectionNumber (G : SimpleGraph V) :
    G.HasKSearchWin G.inspectionNumber := by
  classical
  exact Nat.find_spec G.exists_hasKSearchWin

/-- Order characterization of `SimpleGraph.inspectionNumber`: `G.inspectionNumber ≤ k` if and only
if `G` admits a winning `k`-search strategy. -/
theorem inspectionNumber_le_iff (G : SimpleGraph V) {k : ℕ} :
    G.inspectionNumber ≤ k ↔ G.HasKSearchWin k := by
  classical
  constructor
  · intro hk
    exact hasKSearchWin_mono hk G.hasKSearchWin_inspectionNumber
  · intro hk
    exact Nat.find_min' G.exists_hasKSearchWin hk

/-- The inspection number of `G` is at most the number of vertices `Fintype.card V`. -/
theorem inspectionNumber_le_card (G : SimpleGraph V) : G.inspectionNumber ≤ Fintype.card V := by
  rw [G.inspectionNumber_le_iff]
  refine ⟨[Finset.univ], ?_, (G.isSearchWin_singleton_iff _).mpr fun _ ↦ Finset.mem_univ _⟩
  intro X hX
  simp only [List.mem_singleton] at hX
  subst hX
  simp

/-- Monotonicity of `SimpleGraph.inspectionNumber` under spanning subgraphs (`G ≤ H`). -/
theorem inspectionNumber_mono {G H : SimpleGraph V} (hle : G ≤ H) :
    G.inspectionNumber ≤ H.inspectionNumber := by
  rw [G.inspectionNumber_le_iff]
  exact H.hasKSearchWin_inspectionNumber.mono_graph hle

/-- Graph isomorphisms preserve `SimpleGraph.inspectionNumber`. -/
theorem Iso.inspectionNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.inspectionNumber = G.inspectionNumber := by
  apply le_antisymm
  · rw [H.inspectionNumber_le_iff, e.hasKSearchWin_iff]
    exact G.hasKSearchWin_inspectionNumber
  · rw [G.inspectionNumber_le_iff, ← e.hasKSearchWin_iff]
    exact H.hasKSearchWin_inspectionNumber

/-- The inspection number of `G` is `0` if and only if the vertex type `V` is empty. -/
theorem inspectionNumber_eq_zero_iff (G : SimpleGraph V) :
    G.inspectionNumber = 0 ↔ IsEmpty V := by
  constructor
  · intro h0
    rw [← Nat.le_zero, G.inspectionNumber_le_iff] at h0
    obtain ⟨seq, hcard, hwin⟩ := h0
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨i, hi⟩ := hwin (fun _ ↦ v) fun _ _ ↦ Or.inl rfl
    have hle := hcard seq[i] (List.getElem_mem _)
    have hpos : 0 < seq[i].card := Finset.card_pos.mpr ⟨v, hi⟩
    omega
  · intro hempty
    rw [← Nat.le_zero, G.inspectionNumber_le_iff]
    refine ⟨[∅], ?_, ?_⟩
    · intro X hX
      simp only [List.mem_singleton] at hX
      subst hX
      simp
    · rw [G.isSearchWin_singleton_iff]
      intro v
      exact (hempty.false v).elim

/-- Every finite graph on a nonempty vertex set has inspection number at least `1`. -/
theorem one_le_inspectionNumber [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.inspectionNumber := by
  by_contra h
  have h0 : G.inspectionNumber = 0 := by omega
  have hempty : IsEmpty V := (G.inspectionNumber_eq_zero_iff).mp h0
  exact not_isEmpty_of_nonempty V hempty

/-- Every connected finite graph on at least two vertices has inspection number at least `2`. -/
theorem two_le_inspectionNumber_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : 2 ≤ G.inspectionNumber := by
  classical
  by_contra hlt
  have hle1 : G.inspectionNumber ≤ 1 := by omega
  obtain ⟨seq, hcard, hwin⟩ := (G.inspectionNumber_le_iff).mp hle1
  have hseq : seq ≠ [] := by
    rintro rfl
    exact G.not_isSearchWin_nil hwin
  have hall : ∀ t : ℕ, G.fullyClearedAfter (seq.take t) = ∅ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      by_cases ht : t < seq.length
      · rw [List.take_succ_eq_append_getElem ht, G.fullyClearedAfter_append_singleton, ih,
          G.searchClearedStep_eq_sdiff_intBoundaryFinset, Finset.empty_union]
        by_cases hne : seq[t].Nonempty
        · have hle : seq[t].card ≤ 1 := hcard seq[t] (List.getElem_mem _)
          have hnu : seq[t] ≠ Finset.univ := by
            intro huniv
            have hcardV : 2 ≤ Fintype.card V := Fintype.one_lt_card
            have : Fintype.card V ≤ 1 := by simpa [huniv] using hle
            omega
          have hpos := G.card_intBoundaryFinset_pos_of_connected hconn hne hnu
          have hsub := G.intBoundaryFinset_subset seq[t]
          have heq : G.intBoundaryFinset seq[t] = seq[t] :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [heq, Finset.sdiff_self]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.empty_sdiff]
      · have htake : seq.take (t + 1) = seq.take t := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [htake, ih]
  have huniv : G.fullyClearedAfter seq = Finset.univ :=
    (G.isSearchWin_iff_fullyClearedAfter_eq_univ hseq).mp hwin
  have hempty : G.fullyClearedAfter seq = ∅ := by
    simpa [List.take_length] using hall seq.length
  have : (Finset.univ : Finset V).card = 0 := by rw [← huniv, hempty, Finset.card_empty]
  simp [Fintype.card_ne_zero] at this

/-- Bernshteyn--Lee interior vertex-boundary criterion: if `G` is a connected finite graph on at
least two vertices with `G.inspectionNumber ≤ m`, then for every `1 ≤ i ≤ Fintype.card V` there
exists a vertex subset `C : Finset V` with `i < C.card + m`, `C.card < i`, and
`(G.intBoundaryFinset C).card < m`. -/
theorem exists_intBoundaryFinset_lt_of_inspectionNumber_le [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {m i : ℕ} (hm : G.inspectionNumber ≤ m) (hi1 : 1 ≤ i)
    (hi2 : i ≤ Fintype.card V) :
    ∃ C : Finset V, i < C.card + m ∧ C.card < i ∧ (G.intBoundaryFinset C).card < m := by
  classical
  have hm2 : 2 ≤ m := (G.two_le_inspectionNumber_of_connected hconn).trans hm
  by_cases him : i ≤ m
  · have hsub_le : i - 1 ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨C, _, hCcard⟩ := Finset.exists_subset_card_eq hsub_le
    have hbd_le : (G.intBoundaryFinset C).card ≤ C.card :=
      Finset.card_le_card (G.intBoundaryFinset_subset C)
    exact ⟨C, by omega, by omega, by omega⟩
  · obtain ⟨seq, hcard, hwin⟩ := (G.inspectionNumber_le_iff).mp hm
    have hseq : seq ≠ [] := by
      rintro rfl
      exact G.not_isSearchWin_nil hwin
    have hpos : 0 < seq.length := List.length_pos_of_ne_nil hseq
    have hex : ∃ t : ℕ, t < seq.length ∧ i ≤ (G.clearedImmediateAfter seq t).card := by
      refine ⟨seq.length - 1, Nat.sub_lt hpos Nat.one_pos, ?_⟩
      rw [(G.isSearchWin_iff_clearedImmediateAfter_last_eq_univ hseq).mp hwin, Finset.card_univ]
      exact hi2
    set t := Nat.find hex with ht_def
    have ht_spec : t < seq.length ∧ i ≤ (G.clearedImmediateAfter seq t).card := Nat.find_spec hex
    obtain ⟨ht_lt, ht_ge⟩ := ht_spec
    have ht_ne : t ≠ 0 := by
      intro ht0
      have h0_ge : i ≤ (G.clearedImmediateAfter seq 0).card := ht0 ▸ ht_ge
      rw [G.clearedImmediateAfter_zero hpos] at h0_ge
      have h0_le : seq[0].card ≤ m := hcard seq[0] (List.getElem_mem _)
      omega
    set s := t - 1 with hs_def
    have hs_succ : s + 1 = t := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht_ne)
    have hs_lt : s < t := by omega
    have hs_len : s < seq.length := lt_trans hs_lt ht_lt
    set C := G.clearedImmediateAfter seq s with hC_def
    have hC_lt : C.card < i := by
      by_contra hge
      exact Nat.find_min hex hs_lt ⟨hs_len, not_lt.mp hge⟩
    have hs1_lt : s + 1 < seq.length := hs_succ ▸ ht_lt
    have hstep : G.clearedImmediateAfter seq t =
        (C \ G.intBoundaryFinset C) ∪ seq[t] := by
      have h := G.clearedImmediateAfter_succ_eq (t := s) hs1_lt
      simpa only [hs_succ, hC_def] using h
    have hunion_le : (G.clearedImmediateAfter seq t).card ≤
        (C \ G.intBoundaryFinset C).card + seq[t].card := by
      rw [hstep]
      exact Finset.card_union_le _ _
    have hsdiff_add : (C \ G.intBoundaryFinset C).card + (G.intBoundaryFinset C).card = C.card :=
      Finset.card_sdiff_add_card_eq_card (G.intBoundaryFinset_subset C)
    have hXt_le : seq[t].card ≤ m := hcard seq[t] (List.getElem_mem _)
    have hmain : i + (G.intBoundaryFinset C).card ≤ C.card + m := by omega
    have hCne : C.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hC0 : C.card = 0 := by rw [hne, Finset.card_empty]
      omega
    have hCnu : C ≠ Finset.univ := by
      intro huniv
      have hCcard : C.card = Fintype.card V := by rw [huniv, Finset.card_univ]
      omega
    have hbd_pos : 0 < (G.intBoundaryFinset C).card :=
      G.card_intBoundaryFinset_pos_of_connected hconn hCne hCnu
    exact ⟨C, by omega, hC_lt, by omega⟩

/-- Exterior vertex-boundary adaptation of the Bernshteyn--Lee criterion: if `G` is a connected
finite graph on at least two vertices with `G.inspectionNumber ≤ m`, then for every
`i < Fintype.card V` there exists a vertex subset `D : Finset V` with `i < D.card`,
`D.card < i + m`, and `(G.extBoundaryFinset D).card < m`. -/
theorem exists_extBoundaryFinset_lt_of_inspectionNumber_le [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {m i : ℕ} (hm : G.inspectionNumber ≤ m) (hi : i < Fintype.card V) :
    ∃ D : Finset V, i < D.card ∧ D.card < i + m ∧ (G.extBoundaryFinset D).card < m := by
  classical
  obtain ⟨C, h1, h2, h3⟩ :=
    G.exists_intBoundaryFinset_lt_of_inspectionNumber_le hconn hm (i := Fintype.card V - i)
      (by omega) (by omega)
  refine ⟨Cᶜ, ?_, ?_, ?_⟩
  · have hCcard : C.card ≤ Fintype.card V := Finset.card_le_univ C
    rw [Finset.card_compl]
    omega
  · have hCcard : C.card ≤ Fintype.card V := Finset.card_le_univ C
    rw [Finset.card_compl]
    omega
  · rwa [G.card_extBoundaryFinset_compl C]

end InspectionNumber

/-! ### Exact Evaluations and Hypothesis-Sharpness Witnesses -/

section ExactAndSharpness

variable {V : Type*} [Fintype V]

/-- Every edgeless graph `⊥` on a nonempty finite vertex set has inspection number `1`. -/
theorem inspectionNumber_bot [Nonempty V] : (⊥ : SimpleGraph V).inspectionNumber = 1 := by
  classical
  apply le_antisymm
  · rw [(⊥ : SimpleGraph V).inspectionNumber_le_iff]
    let vs : List V := (Finset.univ : Finset V).toList
    refine ⟨vs.map (fun v ↦ ({v} : Finset V)), ?_, ?_⟩
    · intro X hX
      rw [List.mem_map] at hX
      obtain ⟨v, _, rfl⟩ := hX
      simp
    · intro w hw
      have hlen : 0 < (vs.map (fun v ↦ ({v} : Finset V))).length := by
        rw [List.length_map, Finset.length_toList]
        exact Fintype.card_pos
      have hconst : ∀ (k : ℕ) (hk : k < (vs.map (fun v ↦ ({v} : Finset V))).length),
          w ⟨k, hk⟩ = w ⟨0, hlen⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hstep := hw ⟨k, Nat.lt_of_succ_lt hk⟩ hk
          rcases hstep with heq | hadj
          · rw [← heq, ih (Nat.lt_of_succ_lt hk)]
          · exact hadj.elim
      have hmem : w ⟨0, hlen⟩ ∈ vs := Finset.mem_toList.mpr (Finset.mem_univ _)
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hj' : j < (vs.map (fun v ↦ ({v} : Finset V))).length := by simpa using hj
      refine ⟨⟨j, hj'⟩, ?_⟩
      change w ⟨j, hj'⟩ ∈ (vs.map (fun v ↦ ({v} : Finset V)))[j]
      rw [hconst j hj', List.getElem_map, hget]
      exact Finset.mem_singleton_self _
  · exact (⊥ : SimpleGraph V).one_le_inspectionNumber

/-- Every complete graph `⊤` on a finite vertex set has inspection number equal to
`Fintype.card V`. -/
theorem inspectionNumber_top : (⊤ : SimpleGraph V).inspectionNumber = Fintype.card V := by
  classical
  apply le_antisymm (⊤ : SimpleGraph V).inspectionNumber_le_card
  by_contra hlt
  push Not at hlt
  obtain ⟨seq, hcard, hwin⟩ :=
    ((⊤ : SimpleGraph V).inspectionNumber_le_iff).mp (Nat.le_sub_one_of_lt hlt)
  have hex : ∀ i : Fin seq.length, ∃ v : V, v ∉ seq[i] := by
    intro i
    have hlt_card : seq[i].card < (Finset.univ : Finset V).card := by
      have hle := hcard seq[i] (List.getElem_mem _)
      rw [Finset.card_univ]
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    exact ⟨v, hv⟩
  let w : Fin seq.length → V := fun i ↦ Classical.choose (hex i)
  have hw : (⊤ : SimpleGraph V).IsLazyWalk w := by
    intro i hi
    by_cases heq : w i = w ⟨i.val + 1, hi⟩
    · exact Or.inl heq
    · exact Or.inr heq
  obtain ⟨i, hi⟩ := hwin w hw
  exact Classical.choose_spec (hex i) hi

/-- Concrete witness: the one-vertex graph `(⊥ : SimpleGraph Unit)` has inspection number `1`. -/
theorem inspectionNumber_bot_unit : (⊥ : SimpleGraph Unit).inspectionNumber = 1 :=
  inspectionNumber_bot

/-- Concrete witness: the complete graph `(⊤ : SimpleGraph (Fin 2))` has inspection number `2`. -/
theorem inspectionNumber_top_fin2 : (⊤ : SimpleGraph (Fin 2)).inspectionNumber = 2 := by
  simpa using (inspectionNumber_top (V := Fin 2))

/-- Concrete witness: the two-vertex edgeless graph `(⊥ : SimpleGraph (Fin 2))` has inspection
number `1` (showing sharpness of connectedness in `two_le_inspectionNumber_of_connected`). -/
theorem inspectionNumber_bot_fin2 : (⊥ : SimpleGraph (Fin 2)).inspectionNumber = 1 :=
  inspectionNumber_bot

/-- Sharpness of `[Nontrivial V]` in `exists_intBoundaryFinset_lt_of_inspectionNumber_le`: on the
connected one-vertex graph `(⊥ : SimpleGraph Unit)` (where `inspectionNumber = 1`), no subset
satisfies the criterion at `m = 1` and `i = 1`. -/
theorem not_exists_intBoundaryFinset_lt_unit :
    ¬ ∃ C : Finset Unit,
        1 < C.card + 1 ∧ C.card < 1 ∧ ((⊥ : SimpleGraph Unit).intBoundaryFinset C).card < 1 := by
  rintro ⟨C, h1, h2, _⟩
  omega

/-- Sharpness of `G.Connected` in `exists_intBoundaryFinset_lt_of_inspectionNumber_le`: on the
nontrivial disconnected graph `(⊥ : SimpleGraph (Fin 2))` (where `inspectionNumber = 1`), no
subset satisfies the criterion at `m = 1` and `i = 1`. -/
theorem not_exists_intBoundaryFinset_lt_bot_fin2 :
    ¬ ∃ C : Finset (Fin 2),
        1 < C.card + 1 ∧ C.card < 1 ∧ ((⊥ : SimpleGraph (Fin 2)).intBoundaryFinset C).card < 1 := by
  rintro ⟨C, h1, h2, _⟩
  omega

end ExactAndSharpness

end SimpleGraph
