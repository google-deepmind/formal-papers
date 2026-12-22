module

public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Multipartite Tournaments, Bipartite Tournaments, and Directed Four-Kings

This module develops multipartite tournaments (`Digraph.IsMultipartiteTournament`), bipartite
tournaments (`Digraph.IsBipartiteTournament`), and extended directed `q`-kings (`Digraph.IsQKing`)
on arbitrary and finite vertex types, building on `PaperLib.Combinatorics.Digraph.MetricGirth`
and `PaperLib.Combinatorics.Digraph.Tournament`:

1. **Multipartite tournaments (`Digraph.IsMultipartiteTournament`)**:
   orientations of complete multipartite simple graphs `(⊤ : SimpleGraph ι).comap part` with
   surjective part assignment onto a nontrivial index type `ι`; characterizations, underlying
   `SimpleGraph.IsCompleteMultipartite`, converse and isomorphism invariance, embedding of
   nontrivial ordinary tournaments via `id`, finite degree balances, and source/sink part rigidity.
2. **Bipartite tournaments (`Digraph.IsBipartiteTournament`)**:
   explicit two-part formulation on nonempty disjoint covering sets `U, W : Set V`; symmetry,
   converse and isomorphism invariance, `SimpleGraph.IsBipartiteWith`, `Bool`-valued partition
   projection `IsBipartiteTournament.toPart`, and exact equivalence with `Bool`-indexed multipartite
   tournaments.
3. **Extended directed `q`-kings (`Digraph.IsQKing`)**:
   `ℕ`-bounded extended directed reachability `∀ w, D.edist v w ≤ q`, monotonicity in `q` and `D`,
   isomorphism invariance, equivalence `D.IsQKing 2 v ↔ D.IsKing v`, and simple-path realization.
4. **Existence of `4`-kings (Gutin 1986; Petrović–Thomassen 1991)**:
   unique-or-no-source `2`-king criterion for a source vertex, Gutin / Petrović–Thomassen's
   `4`-king existence theorem for finite multipartite tournaments with at most one source
   (`IsMultipartiteTournament.exists_isQKing_four`), and Petrović–Thomassen's theorem that every
   source-free finite bipartite tournament contains at least two `4`-kings in each part
   (`IsBipartiteTournament.exists_two_isQKing_four`), together with finite sharpness witnesses on
   `Fin 4`.

## Main declarations

- `Digraph.IsMultipartiteTournament`, `Digraph.isMultipartiteTournament_def`,
  `Digraph.isMultipartiteTournament_iff`, `Digraph.IsMultipartiteTournament.isOrientationOf`,
  `Digraph.IsMultipartiteTournament.isCompleteMultipartite_toSimpleGraphInclusive`,
  `Digraph.isMultipartiteTournament_reverse_iff`, `Digraph.Iso.isMultipartiteTournament_iff`,
  `Digraph.IsTournament.isMultipartiteTournament_id`,
  `Digraph.IsMultipartiteTournament.outDegree_add_inDegree_eq`,
  `Digraph.IsMultipartiteTournament.isSource_iff`,
  `Digraph.IsMultipartiteTournament.part_eq_of_isSource`,
  `Digraph.IsMultipartiteTournament.outNeighborSet_eq_empty_iff`
- `Digraph.IsBipartiteTournament`, `Digraph.isBipartiteTournament_def`,
  `Digraph.isBipartiteTournament_iff`, `Digraph.IsBipartiteTournament.symm`,
  `Digraph.isBipartiteTournament_comm`, `Digraph.isBipartiteTournament_reverse_iff`,
  `Digraph.IsBipartiteTournament.isBipartiteWith`, `Digraph.IsBipartiteTournament.toPart`,
  `Digraph.IsBipartiteTournament.isMultipartiteTournament`,
  `Digraph.isMultipartiteTournament_bool_iff_isBipartiteTournament`,
  `Digraph.Iso.isBipartiteTournament_iff`
- `Digraph.IsQKing`, `Digraph.isQKing_def`, `Digraph.isQKing_iff`, `Digraph.IsQKing.edist_le`,
  `Digraph.IsQKing.mono`, `Digraph.Iso.isQKing_iff`, `Digraph.isQKing_two_iff_isKing`,
  `Digraph.isQKing_iff_forall_exists_arrowWalk_isPath`
- `Digraph.IsMultipartiteTournament.isQKing_two_of_isSource`,
  `Digraph.IsMultipartiteTournament.exists_isQKing_two_of_isSource`,
  `Digraph.IsMultipartiteTournament.isQKing_four_of_forall_inDegree_le`,
  `Digraph.IsMultipartiteTournament.exists_isQKing_four`,
  `Digraph.IsBipartiteTournament.isQKing_four_of_forall_mem_left_outDegree_le`,
  `Digraph.IsBipartiteTournament.exists_two_isQKing_four`
- `Digraph.exists_fin_four_bipartite_no_source_two_isQKing_four`,
  `Digraph.exists_fin_four_unique_source_one_isQKing_four`,
  `Digraph.exists_fin_four_two_sources_no_isQKing_four`

## References

* Jiangdong Ai, Stefanie Gerke, Gregory Gutin, *Kings in Multipartite Hypertournaments*,
  arXiv:2011.05878 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Multipartite Tournaments -/

section MultipartiteTournament
variable {V : Type*}

/-- A digraph `D` on `V` is a multipartite tournament with part assignment `part : V → ι` if `D`
is oriented, every pair of vertices in distinct parts is joined by an arc in one direction (and no
arc joins vertices in the same part), every part index in `ι` is nonempty, and there are at least
two parts (`Nontrivial ι`). -/
structure IsMultipartiteTournament (D : Digraph V) {ι : Type*} (part : V → ι) : Prop where
  /-- The digraph `D` is oriented (asymmetric). -/
  isOriented : D.IsOriented
  /-- Two vertices are adjacent in one of the two directions if and only if they belong to
  distinct parts. -/
  adj_or_adj_iff : ∀ ⦃u v : V⦄, (D.Adj u v ∨ D.Adj v u) ↔ part u ≠ part v
  /-- Every part index is realized by at least one vertex. -/
  surjective : Function.Surjective part
  /-- There are at least two distinct parts. -/
  nontrivial : Nontrivial ι

/-- Propositional unfolding of `Digraph.IsMultipartiteTournament`. -/
lemma isMultipartiteTournament_def (D : Digraph V) {ι : Type*} (part : V → ι) :
    D.IsMultipartiteTournament part =
      (D.IsOriented ∧ (∀ ⦃u v : V⦄, (D.Adj u v ∨ D.Adj v u) ↔ part u ≠ part v) ∧
        Function.Surjective part ∧ Nontrivial ι) :=
  propext ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `Digraph.IsMultipartiteTournament` in terms of its four defining fields. -/
@[grind =] theorem isMultipartiteTournament_iff {D : Digraph V} {ι : Type*} {part : V → ι} :
    D.IsMultipartiteTournament part ↔
      D.IsOriented ∧ (∀ ⦃u v : V⦄, (D.Adj u v ∨ D.Adj v u) ↔ part u ≠ part v) ∧
        Function.Surjective part ∧ Nontrivial ι :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsMultipartiteTournament
variable {ι : Type*} {D : Digraph V} {part : V → ι}

/-- Every multipartite tournament is loopless. -/
theorem isLoopless (h : D.IsMultipartiteTournament part) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- Adjacent vertices in a multipartite tournament lie in distinct parts. -/
theorem ne_part_of_adj (h : D.IsMultipartiteTournament part) {u v : V} (hadj : D.Adj u v) :
    part u ≠ part v :=
  (h.adj_or_adj_iff).mp (.inl hadj)

/-- There is no directed arc between vertices in the same part of a multipartite tournament. -/
theorem not_adj_of_part_eq (h : D.IsMultipartiteTournament part) {u v : V}
    (heq : part u = part v) : ¬ D.Adj u v :=
  fun hadj ↦ h.ne_part_of_adj hadj heq

/-- Vertices in distinct parts of a multipartite tournament have an arc in at least one direction.
-/
theorem adj_or_adj_of_ne_part (h : D.IsMultipartiteTournament part) {u v : V}
    (hne : part u ≠ part v) : D.Adj u v ∨ D.Adj v u :=
  (h.adj_or_adj_iff).mpr hne

/-- Between vertices in distinct parts of a multipartite tournament, `(u, v)` is an arc if and
only if `(v, u)` is not an arc. -/
theorem adj_iff_not_adj (h : D.IsMultipartiteTournament part) {u v : V}
    (hne : part u ≠ part v) : D.Adj u v ↔ ¬ D.Adj v u :=
  ⟨h.isOriented.not_adj_symm, fun hn ↦ (h.adj_or_adj_of_ne_part hne).resolve_right hn⟩

/-- Every vertex in a multipartite tournament has a partner in a different part. -/
theorem exists_ne_part (h : D.IsMultipartiteTournament part) (v : V) :
    ∃ w : V, part w ≠ part v := by
  obtain ⟨j, hj⟩ := @exists_ne ι h.nontrivial (part v)
  obtain ⟨w, hw⟩ := h.surjective j
  exact ⟨w, hw ▸ hj⟩

/-- Every multipartite tournament has a nonempty vertex set. -/
theorem nonempty (h : D.IsMultipartiteTournament part) : Nonempty V := by
  obtain ⟨i⟩ := h.nontrivial.to_nonempty
  obtain ⟨v, _⟩ := h.surjective i
  exact ⟨v⟩

/-- Every multipartite tournament has at least two distinct vertices. -/
theorem nontrivial_vertices (h : D.IsMultipartiteTournament part) : Nontrivial V := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨w, hw⟩ := h.exists_ne_part v
  exact ⟨⟨w, v, fun heq ↦ hw (congrArg part heq)⟩⟩

/-- Every multipartite tournament with part map `part : V → ι` is an orientation of the complete
multipartite simple graph `(⊤ : SimpleGraph ι).comap part`. -/
theorem isOrientationOf (h : D.IsMultipartiteTournament part) :
    D.IsOrientationOf ((⊤ : SimpleGraph ι).comap part) := by
  rw [isOrientationOf_iff]
  refine ⟨h.isOriented, ?_⟩
  ext u v
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.comap_adj,
    SimpleGraph.top_adj, ne_eq, h.adj_or_adj_iff]
  exact ⟨And.right, fun hne ↦ ⟨fun heq ↦ hne (congrArg part heq), hne⟩⟩

/-- The underlying inclusive simple graph of a multipartite tournament is complete multipartite. -/
theorem isCompleteMultipartite_toSimpleGraphInclusive (h : D.IsMultipartiteTournament part) :
    D.toSimpleGraphInclusive.IsCompleteMultipartite := by
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  rw [h.isOrientationOf.toSimpleGraphInclusive_eq] at huv hvw ⊢
  simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj, not_not] at huv hvw ⊢
  exact huv.trans hvw

/-- Relabeling the part indices by an equivalence preserves multipartite tournaments. -/
theorem comp_equiv {κ : Type*} (h : D.IsMultipartiteTournament part) (e : ι ≃ κ) :
    D.IsMultipartiteTournament (e ∘ part) where
  isOriented := h.isOriented
  adj_or_adj_iff _ _ := h.adj_or_adj_iff.trans e.injective.ne_iff.symm
  surjective := e.surjective.comp h.surjective
  nontrivial := @Function.Injective.nontrivial ι κ h.nontrivial e e.injective

/-- In a multipartite tournament, `D.outNeighborSet v` is contained in `{w | part w ≠ part v}`. -/
theorem outNeighborSet_subset (h : D.IsMultipartiteTournament part) (v : V) :
    D.outNeighborSet v ⊆ {w : V | part w ≠ part v} :=
  fun _ hw ↦ (h.ne_part_of_adj hw).symm

/-- In a multipartite tournament, `D.inNeighborSet v` is contained in `{u | part u ≠ part v}`. -/
theorem inNeighborSet_subset (h : D.IsMultipartiteTournament part) (v : V) :
    D.inNeighborSet v ⊆ {u : V | part u ≠ part v} :=
  fun _ hu ↦ h.ne_part_of_adj hu

/-- The out-neighborhood and in-neighborhood of any vertex in a multipartite tournament are
disjoint. -/
theorem disjoint_outNeighborSet_inNeighborSet (h : D.IsMultipartiteTournament part) (v : V) :
    Disjoint (D.outNeighborSet v) (D.inNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hvw hwv ↦ h.isOriented.not_adj_symm hvw hwv

/-- The union of the out-neighborhood and in-neighborhood of `v` in a multipartite tournament is
precisely the set of vertices in other parts. -/
theorem outNeighborSet_union_inNeighborSet (h : D.IsMultipartiteTournament part) (v : V) :
    D.outNeighborSet v ∪ D.inNeighborSet v = {w : V | part w ≠ part v} := by
  ext w
  simp only [Set.mem_union, mem_outNeighborSet_iff, mem_inNeighborSet_iff, Set.mem_ofPred_eq,
    ne_comm]
  exact @h.adj_or_adj_iff v w

/-- At every vertex `v` of a finite multipartite tournament, `D.outDegree v + D.inDegree v`
equals the number of vertices outside `v`'s part. -/
theorem outDegree_add_inDegree_eq [Fintype V] (h : D.IsMultipartiteTournament part) (v : V) :
    D.outDegree v + D.inDegree v = ({w : V | part w ≠ part v} : Set V).ncard := by
  rw [outDegree_eq_ncard, inDegree_eq_ncard,
    ← Set.ncard_union_eq (h.disjoint_outNeighborSet_inNeighborSet v) (Set.toFinite _)
      (Set.toFinite _),
    h.outNeighborSet_union_inNeighborSet v]

/-- At every vertex `v` of a finite multipartite tournament, `D.outDegree v + D.inDegree v`
equals `Fintype.card V` minus the size of `v`'s part. -/
theorem outDegree_add_inDegree_eq_card_sub [Fintype V] (h : D.IsMultipartiteTournament part)
    (v : V) :
    D.outDegree v + D.inDegree v =
      Fintype.card V - ({w : V | part w = part v} : Set V).ncard := by
  rw [h.outDegree_add_inDegree_eq v]
  have hcompl : ({w : V | part w ≠ part v} : Set V) = ({w : V | part w = part v} : Set V)ᶜ := by
    ext w; simp
  have huniv := Set.ncard_add_ncard_compl ({w : V | part w = part v} : Set V)
  rw [Nat.card_eq_fintype_card, ← hcompl] at huniv
  omega

/-- A vertex `v` in a multipartite tournament is a source if and only if no vertex from another part
has an arc into `v`. -/
theorem isSource_iff (h : D.IsMultipartiteTournament part) {v : V} :
    D.IsSource v ↔ ∀ u : V, part u ≠ part v → ¬ D.Adj u v := by
  rw [Digraph.isSource_iff]
  refine ⟨fun hs u _ ↦ hs u, fun hs u huv ↦ hs u (h.ne_part_of_adj huv) huv⟩

/-- A vertex `v` in a multipartite tournament is a source if and only if `v` beats every vertex
in every other part. -/
theorem isSource_iff_forall_adj (h : D.IsMultipartiteTournament part) {v : V} :
    D.IsSource v ↔ ∀ u : V, part u ≠ part v → D.Adj v u := by
  rw [h.isSource_iff]
  exact forall₂_congr fun u hne ↦ (h.adj_iff_not_adj hne.symm).symm

/-- In a multipartite tournament, `v` has empty in-neighborhood if and only if `v` beats every
vertex in every other part. -/
theorem inNeighborSet_eq_empty_iff (h : D.IsMultipartiteTournament part) {v : V} :
    D.inNeighborSet v = ∅ ↔ ∀ u : V, part u ≠ part v → D.Adj v u := by
  rw [← isSource_iff_inNeighborSet_eq_empty, h.isSource_iff_forall_adj]

/-- Any two sources of a multipartite tournament lie in the same part. -/
theorem part_eq_of_isSource (h : D.IsMultipartiteTournament part) {s₁ s₂ : V}
    (hs₁ : D.IsSource s₁) (hs₂ : D.IsSource s₂) : part s₁ = part s₂ := by
  by_contra hne
  exact (h.adj_or_adj_of_ne_part hne).elim (hs₂.not_adj s₁) (hs₁.not_adj s₂)

/-- A vertex `v` in a multipartite tournament is a sink if and only if `v` has no arc to any
vertex in another part. -/
theorem isSink_iff (h : D.IsMultipartiteTournament part) {v : V} :
    D.IsSink v ↔ ∀ u : V, part u ≠ part v → ¬ D.Adj v u := by
  rw [Digraph.isSink_iff]
  refine ⟨fun hs u _ ↦ hs u, fun hs u hvu ↦ hs u (h.ne_part_of_adj hvu).symm hvu⟩

/-- A vertex `v` in a multipartite tournament is a sink if and only if every vertex in every other
part beats `v`. -/
theorem isSink_iff_forall_adj (h : D.IsMultipartiteTournament part) {v : V} :
    D.IsSink v ↔ ∀ u : V, part u ≠ part v → D.Adj u v := by
  rw [h.isSink_iff]
  exact forall₂_congr fun u hne ↦ (h.adj_iff_not_adj hne).symm

/-- In a multipartite tournament, `v` has empty out-neighborhood if and only if every vertex in
every other part beats `v`. -/
theorem outNeighborSet_eq_empty_iff (h : D.IsMultipartiteTournament part) {v : V} :
    D.outNeighborSet v = ∅ ↔ ∀ u : V, part u ≠ part v → D.Adj u v := by
  rw [← isSink_iff_outNeighborSet_eq_empty, h.isSink_iff_forall_adj]

/-- Any two sinks of a multipartite tournament lie in the same part. -/
theorem part_eq_of_isSink (h : D.IsMultipartiteTournament part) {t₁ t₂ : V}
    (ht₁ : D.IsSink t₁) (ht₂ : D.IsSink t₂) : part t₁ = part t₂ := by
  by_contra hne
  exact (h.adj_or_adj_of_ne_part hne).elim (ht₁.not_adj t₂) (ht₂.not_adj t₁)

/-- In a multipartite tournament, no vertex can be both a source and a sink. -/
theorem not_isSink_of_isSource (h : D.IsMultipartiteTournament part) {v : V}
    (hs : D.IsSource v) : ¬ D.IsSink v := by
  obtain ⟨w, hw⟩ := h.exists_ne_part v
  exact fun hsink ↦ hsink.not_adj w ((h.isSource_iff_forall_adj.mp hs) w hw)

end IsMultipartiteTournament

/-- Characterization of `IsMultipartiteTournament` as an orientation of `(⊤ : SimpleGraph ι).comap
part` with surjective `part` and `Nontrivial ι`. -/
theorem isMultipartiteTournament_iff_isOrientationOf {D : Digraph V} {ι : Type*} {part : V → ι} :
    D.IsMultipartiteTournament part ↔
      D.IsOrientationOf ((⊤ : SimpleGraph ι).comap part) ∧
        Function.Surjective part ∧ Nontrivial ι := by
  refine ⟨fun h ↦ ⟨h.isOrientationOf, h.surjective, h.nontrivial⟩, fun ⟨hor, hsurj, hnt⟩ ↦ ?_⟩
  refine ⟨hor.isOriented, fun u v ↦ ?_, hsurj, hnt⟩
  refine ⟨fun hadj ↦ ?_, fun hne ↦ hor.adj_or_adj_of_adj hne⟩
  rcases hadj with huv | hvu
  · exact hor.adj_of_adj huv
  · exact (hor.adj_of_adj hvu).symm

/-- Arc reversal preserves and reflects multipartite tournaments. -/
@[simp] theorem isMultipartiteTournament_reverse_iff {D : Digraph V} {ι : Type*} {part : V → ι} :
    D.reverse.IsMultipartiteTournament part ↔ D.IsMultipartiteTournament part := by
  simp only [isMultipartiteTournament_iff, isOriented_reverse_iff, reverse_adj, or_comm]

/-- Reversing all arcs of a multipartite tournament produces a multipartite tournament with the same
part assignment. -/
theorem IsMultipartiteTournament.reverse {D : Digraph V} {ι : Type*} {part : V → ι}
    (h : D.IsMultipartiteTournament part) : D.reverse.IsMultipartiteTournament part :=
  isMultipartiteTournament_reverse_iff.mpr h

/-- Digraph isomorphisms preserve and reflect multipartite tournaments. -/
theorem Iso.isMultipartiteTournament_iff {W ι : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {part : W → ι} :
    D.IsMultipartiteTournament (part ∘ φ) ↔ E.IsMultipartiteTournament part := by
  rw [Digraph.isMultipartiteTournament_iff, Digraph.isMultipartiteTournament_iff,
    φ.isOriented_iff]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨hadj, hsurj, hnt⟩
    refine ⟨fun x y ↦ ?_, fun i ↦ ?_, hnt⟩
    · obtain ⟨u, rfl⟩ := φ.surjective x
      obtain ⟨v, rfl⟩ := φ.surjective y
      simpa [φ.map_rel_iff] using @hadj u v
    · obtain ⟨v, hv⟩ := hsurj i
      exact ⟨φ v, hv⟩
  · rintro ⟨hadj, hsurj, hnt⟩
    refine ⟨fun u v ↦ ?_, fun i ↦ ?_, hnt⟩
    · simpa [φ.map_rel_iff] using @hadj (φ u) (φ v)
    · obtain ⟨x, hx⟩ := hsurj i
      obtain ⟨v, rfl⟩ := φ.surjective x
      exact ⟨v, hx⟩

/-- Transporting a multipartite tournament along a digraph isomorphism. -/
theorem IsMultipartiteTournament.iso {W ι : Type*} {D : Digraph V} {E : Digraph W}
    {part : V → ι} (h : D.IsMultipartiteTournament part) (φ : D.Iso E) :
    E.IsMultipartiteTournament (part ∘ φ.symm) := by
  rw [← φ.isMultipartiteTournament_iff]
  simpa [Function.comp_def] using h

/-- Every tournament on a nontrivial vertex type is a multipartite tournament with singleton parts
`part = id`. -/
theorem IsTournament.isMultipartiteTournament_id [Nontrivial V] {D : Digraph V}
    (h : D.IsTournament) : D.IsMultipartiteTournament id where
  isOriented := h.isOriented
  adj_or_adj_iff _ _ :=
    ⟨fun hor ↦ hor.elim h.isLoopless.ne_of_adj fun hvu ↦ (h.isLoopless.ne_of_adj hvu).symm,
      fun hne ↦ h.adj_or_adj hne⟩
  surjective := surjective_id
  nontrivial := inferInstance

end MultipartiteTournament

/-! ### 2. Bipartite Tournaments -/

section BipartiteTournament
variable {V : Type*}

/-- A digraph `D` on `V` is a bipartite tournament with parts `U` and `W` if `D` is oriented,
`U` and `W` are nonempty disjoint sets covering `V`, and arcs exist in one direction between two
vertices if and only if one lies in `U` and the other lies in `W`. -/
structure IsBipartiteTournament (D : Digraph V) (U W : Set V) : Prop where
  /-- The digraph `D` is oriented (asymmetric). -/
  isOriented : D.IsOriented
  /-- The two parts `U` and `W` are disjoint. -/
  disjoint : Disjoint U W
  /-- The two parts `U` and `W` cover the entire vertex type. -/
  union_eq : U ∪ W = Set.univ
  /-- The left part `U` is nonempty. -/
  left_nonempty : U.Nonempty
  /-- The right part `W` is nonempty. -/
  right_nonempty : W.Nonempty
  /-- Two vertices have a directed arc in one direction if and only if they belong to opposite
  parts. -/
  adj_or_adj_iff : ∀ ⦃u v : V⦄, (D.Adj u v ∨ D.Adj v u) ↔ (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)

/-- Propositional unfolding of `Digraph.IsBipartiteTournament`. -/
lemma isBipartiteTournament_def (D : Digraph V) (U W : Set V) :
    D.IsBipartiteTournament U W =
      (D.IsOriented ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧ U.Nonempty ∧ W.Nonempty ∧
        ∀ ⦃u v : V⦄, (D.Adj u v ∨ D.Adj v u) ↔ (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) :=
  propext ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Characterization of `Digraph.IsBipartiteTournament` in terms of its defining fields. -/
@[grind =] theorem isBipartiteTournament_iff {D : Digraph V} {U W : Set V} :
    D.IsBipartiteTournament U W ↔
      D.IsOriented ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧ U.Nonempty ∧ W.Nonempty ∧
        ∀ ⦃u v : V⦄, (D.Adj u v ∨ D.Adj v u) ↔ (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsBipartiteTournament
variable {D : Digraph V} {U W : Set V}

/-- Swapping the two parts of a bipartite tournament yields a bipartite tournament. -/
theorem symm (h : D.IsBipartiteTournament U W) : D.IsBipartiteTournament W U where
  isOriented := h.isOriented
  disjoint := h.disjoint.symm
  union_eq := (Set.union_comm W U).trans h.union_eq
  left_nonempty := h.right_nonempty
  right_nonempty := h.left_nonempty
  adj_or_adj_iff _ _ := h.adj_or_adj_iff.trans or_comm

/-- Every bipartite tournament is loopless. -/
theorem isLoopless (h : D.IsBipartiteTournament U W) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- Every vertex belongs to `U` or `W`. -/
theorem mem_or_mem (h : D.IsBipartiteTournament U W) (v : V) : v ∈ U ∨ v ∈ W := by
  have hv : v ∈ U ∪ W := h.union_eq.symm ▸ Set.mem_univ v
  exact hv

/-- A vertex in `U` does not belong to `W`. -/
theorem not_mem_right_of_mem_left (h : D.IsBipartiteTournament U W) {v : V} (hv : v ∈ U) :
    v ∉ W :=
  Set.disjoint_left.mp h.disjoint hv

/-- A vertex in `W` does not belong to `U`. -/
theorem not_mem_left_of_mem_right (h : D.IsBipartiteTournament U W) {v : V} (hv : v ∈ W) :
    v ∉ U :=
  Set.disjoint_right.mp h.disjoint hv

/-- Membership in `U` is equivalent to non-membership in `W`. -/
theorem mem_left_iff_not_mem_right (h : D.IsBipartiteTournament U W) {v : V} : v ∈ U ↔ v ∉ W :=
  ⟨h.not_mem_right_of_mem_left, fun hnw ↦ (h.mem_or_mem v).resolve_right hnw⟩

/-- Membership in `W` is equivalent to non-membership in `U`. -/
theorem mem_right_iff_not_mem_left (h : D.IsBipartiteTournament U W) {v : V} : v ∈ W ↔ v ∉ U :=
  h.symm.mem_left_iff_not_mem_right

/-- Any vertex in `U` and any vertex in `W` are joined by an arc in at least one direction. -/
theorem adj_or_adj_of_mem (h : D.IsBipartiteTournament U W) {u v : V} (hu : u ∈ U) (hv : v ∈ W) :
    D.Adj u v ∨ D.Adj v u :=
  (h.adj_or_adj_iff).mpr (.inl ⟨hu, hv⟩)

/-- Between `u ∈ U` and `v ∈ W`, `(u, v)` is an arc if and only if `(v, u)` is not an arc. -/
theorem adj_iff_not_adj_of_mem (h : D.IsBipartiteTournament U W) {u v : V}
    (hu : u ∈ U) (hv : v ∈ W) : D.Adj u v ↔ ¬ D.Adj v u :=
  ⟨h.isOriented.not_adj_symm, fun hn ↦ (h.adj_or_adj_of_mem hu hv).resolve_right hn⟩

/-- If `u ∈ U` and `D.Adj u v`, then `v ∈ W`. -/
theorem mem_right_of_adj_left (h : D.IsBipartiteTournament U W) {u v : V}
    (hadj : D.Adj u v) (hu : u ∈ U) : v ∈ W := by
  rcases (h.adj_or_adj_iff).mp (.inl hadj) with ⟨_, hv⟩ | ⟨huW, _⟩
  · exact hv
  · exact (h.not_mem_right_of_mem_left hu huW).elim

/-- If `u ∈ W` and `D.Adj u v`, then `v ∈ U`. -/
theorem mem_left_of_adj_right (h : D.IsBipartiteTournament U W) {u v : V}
    (hadj : D.Adj u v) (hu : u ∈ W) : v ∈ U :=
  h.symm.mem_right_of_adj_left hadj hu

/-- If `v ∈ U` and `D.Adj u v`, then `u ∈ W`. -/
theorem mem_right_of_adj_left' (h : D.IsBipartiteTournament U W) {u v : V}
    (hadj : D.Adj u v) (hv : v ∈ U) : u ∈ W := by
  rcases (h.adj_or_adj_iff).mp (.inl hadj) with ⟨_, hvW⟩ | ⟨huW, _⟩
  · exact (h.not_mem_right_of_mem_left hv hvW).elim
  · exact huW

/-- If `v ∈ W` and `D.Adj u v`, then `u ∈ U`. -/
theorem mem_left_of_adj_right' (h : D.IsBipartiteTournament U W) {u v : V}
    (hadj : D.Adj u v) (hv : v ∈ W) : u ∈ U :=
  h.symm.mem_right_of_adj_left' hadj hv

/-- No arc joins two vertices in `U`. -/
theorem not_adj_of_mem_left (h : D.IsBipartiteTournament U W) {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) : ¬ D.Adj u v :=
  fun hadj ↦ h.not_mem_right_of_mem_left hv (h.mem_right_of_adj_left hadj hu)

/-- No arc joins two vertices in `W`. -/
theorem not_adj_of_mem_right (h : D.IsBipartiteTournament U W) {u v : V}
    (hu : u ∈ W) (hv : v ∈ W) : ¬ D.Adj u v :=
  h.symm.not_adj_of_mem_left hu hv

/-- The inclusive underlying simple graph of a bipartite tournament `D` with parts `U, W` satisfies
`SimpleGraph.IsBipartiteWith U W`. -/
theorem isBipartiteWith (h : D.IsBipartiteTournament U W) :
    D.toSimpleGraphInclusive.IsBipartiteWith U W where
  disjoint := h.disjoint
  mem_of_adj _ _ hadj := by
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    exact (h.adj_or_adj_iff).mp hadj.2

/-- The inclusive underlying simple graph of a bipartite tournament is bipartite (`Colorable 2`). -/
theorem isBipartite (h : D.IsBipartiteTournament U W) : D.toSimpleGraphInclusive.IsBipartite :=
  h.isBipartiteWith.isBipartite

/-- Canonical `Bool`-valued part map associated to a bipartite tournament, sending `U` to `true`
and `W` to `false`. -/
noncomputable def toPart (_h : D.IsBipartiteTournament U W) (v : V) : Bool := by
  classical exact decide (v ∈ U)

/-- Definitional unfolding of `IsBipartiteTournament.toPart`. -/
lemma toPart_def (h : D.IsBipartiteTournament U W) :
    h.toPart = fun v ↦ @decide (v ∈ U) (Classical.propDecidable _) := rfl

/-- Under `h.toPart`, `h.toPart v = true` holds if and only if `v ∈ U`. -/
@[simp] theorem toPart_eq_true_iff (h : D.IsBipartiteTournament U W) {v : V} :
    h.toPart v = true ↔ v ∈ U := by
  classical simp [toPart]

/-- Under `h.toPart`, `h.toPart v = false` holds if and only if `v ∈ W`. -/
@[simp] theorem toPart_eq_false_iff (h : D.IsBipartiteTournament U W) {v : V} :
    h.toPart v = false ↔ v ∈ W := by
  rw [← Bool.not_eq_true, toPart_eq_true_iff, ← h.mem_right_iff_not_mem_left]

/-- Every bipartite tournament is a multipartite tournament with respect to its canonical `Bool`
part map `h.toPart`. -/
theorem isMultipartiteTournament (h : D.IsBipartiteTournament U W) :
    D.IsMultipartiteTournament h.toPart where
  isOriented := h.isOriented
  adj_or_adj_iff u v := by
    rw [h.adj_or_adj_iff]
    cases hu : h.toPart u <;> cases hv : h.toPart v
    · have huW : u ∈ W := h.toPart_eq_false_iff.mp hu
      have hvW : v ∈ W := h.toPart_eq_false_iff.mp hv
      simp [h.not_mem_left_of_mem_right huW, h.not_mem_left_of_mem_right hvW]
    · have huW : u ∈ W := h.toPart_eq_false_iff.mp hu
      have hvU : v ∈ U := h.toPart_eq_true_iff.mp hv
      simp [huW, hvU]
    · have huU : u ∈ U := h.toPart_eq_true_iff.mp hu
      have hvW : v ∈ W := h.toPart_eq_false_iff.mp hv
      simp [huU, hvW]
    · have huU : u ∈ U := h.toPart_eq_true_iff.mp hu
      have hvU : v ∈ U := h.toPart_eq_true_iff.mp hv
      simp [h.not_mem_right_of_mem_left huU, h.not_mem_right_of_mem_left hvU]
  surjective b := by
    cases b
    · obtain ⟨w, hw⟩ := h.right_nonempty
      exact ⟨w, h.toPart_eq_false_iff.mpr hw⟩
    · obtain ⟨u, hu⟩ := h.left_nonempty
      exact ⟨u, h.toPart_eq_true_iff.mpr hu⟩
  nontrivial := inferInstance

end IsBipartiteTournament

/-- Symmetry of the two parts in `Digraph.IsBipartiteTournament`. -/
theorem isBipartiteTournament_comm {D : Digraph V} {U W : Set V} :
    D.IsBipartiteTournament U W ↔ D.IsBipartiteTournament W U :=
  ⟨IsBipartiteTournament.symm, IsBipartiteTournament.symm⟩

/-- Arc reversal preserves and reflects bipartite tournaments. -/
@[simp] theorem isBipartiteTournament_reverse_iff {D : Digraph V} {U W : Set V} :
    D.reverse.IsBipartiteTournament U W ↔ D.IsBipartiteTournament U W := by
  simp only [isBipartiteTournament_iff, isOriented_reverse_iff, reverse_adj, or_comm]

/-- Reversing all arcs of a bipartite tournament yields a bipartite tournament with the same parts.
-/
theorem IsBipartiteTournament.reverse {D : Digraph V} {U W : Set V}
    (h : D.IsBipartiteTournament U W) : D.reverse.IsBipartiteTournament U W :=
  isBipartiteTournament_reverse_iff.mpr h

/-- A `Bool`-indexed map `part : V → Bool` makes `D` a multipartite tournament if and only if `D`
is a bipartite tournament with parts `{v | part v = true}` and `{v | part v = false}`. -/
theorem isMultipartiteTournament_bool_iff_isBipartiteTournament {D : Digraph V} {part : V → Bool} :
    D.IsMultipartiteTournament part ↔
      D.IsBipartiteTournament {v : V | part v = true} {v : V | part v = false} := by
  constructor
  · intro h
    refine ⟨h.isOriented, Set.disjoint_left.mpr fun v ht hf ↦ ?_, ?_, h.surjective true,
      h.surjective false, fun u v ↦ ?_⟩
    · exact Bool.noConfusion (ht.symm.trans hf)
    · ext v; cases hv : part v <;> simp [hv]
    · rw [h.adj_or_adj_iff]
      simp only [Set.mem_ofPred_eq]
      cases hu : part u <;> cases hv : part v <;> simp
  · intro h
    refine ⟨h.isOriented, fun u v ↦ ?_, ?_, inferInstance⟩
    · rw [h.adj_or_adj_iff]
      simp only [Set.mem_ofPred_eq]
      cases hu : part u <;> cases hv : part v <;> simp
    · rintro (_ | _)
      · exact h.right_nonempty
      · exact h.left_nonempty

/-- Digraph isomorphisms preserve and reflect bipartite tournaments. -/
theorem Iso.isBipartiteTournament_iff {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {U W' : Set W} :
    D.IsBipartiteTournament (φ ⁻¹' U) (φ ⁻¹' W') ↔ E.IsBipartiteTournament U W' := by
  rw [Digraph.isBipartiteTournament_iff, Digraph.isBipartiteTournament_iff, φ.isOriented_iff]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨hdisj, hunion, hU, hW, hadj⟩
    refine ⟨Set.disjoint_left.mpr fun x hxU hxW ↦ ?_, ?_, ?_, ?_, fun x y ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := φ.surjective x
      exact Set.disjoint_left.mp hdisj hxU hxW
    · ext x
      obtain ⟨u, rfl⟩ := φ.surjective x
      simpa using congrArg (u ∈ ·) hunion
    · obtain ⟨u, hu⟩ := hU; exact ⟨φ u, hu⟩
    · obtain ⟨u, hu⟩ := hW; exact ⟨φ u, hu⟩
    · obtain ⟨u, rfl⟩ := φ.surjective x
      obtain ⟨v, rfl⟩ := φ.surjective y
      simpa [φ.map_rel_iff] using @hadj u v
  · rintro ⟨hdisj, hunion, hU, hW, hadj⟩
    refine ⟨hdisj.preimage φ, ?_, ?_, ?_, fun u v ↦ ?_⟩
    · rw [← Set.preimage_union, hunion, Set.preimage_univ]
    · obtain ⟨x, hx⟩ := hU; obtain ⟨u, rfl⟩ := φ.surjective x; exact ⟨u, hx⟩
    · obtain ⟨x, hx⟩ := hW; obtain ⟨u, rfl⟩ := φ.surjective x; exact ⟨u, hx⟩
    · simpa [φ.map_rel_iff] using @hadj (φ u) (φ v)

end BipartiteTournament

/-! ### 3. Directed `q`-Kings -/

section QKing
variable {V : Type*}

/-- A vertex `v` is a `q`-king (directed `q`-king) in a digraph `D` if every vertex `w : V` is
reachable from `v` in at most `q` directed steps (`D.edist v w ≤ q`). -/
def IsQKing (D : Digraph V) (q : ℕ) (v : V) : Prop :=
  ∀ w : V, D.edist v w ≤ q

/-- Definitional unfolding of `Digraph.IsQKing`. -/
lemma isQKing_def (D : Digraph V) (q : ℕ) (v : V) :
    D.IsQKing q v = ∀ w : V, D.edist v w ≤ q := rfl

/-- Characterization of `Digraph.IsQKing` via `Digraph.edist`. -/
@[simp, grind =] theorem isQKing_iff {D : Digraph V} {q : ℕ} {v : V} :
    D.IsQKing q v ↔ ∀ w : V, D.edist v w ≤ q := .rfl

/-- Every vertex `w` is at extended directed distance at most `q` from a `q`-king `v`. -/
theorem IsQKing.edist_le {D : Digraph V} {q : ℕ} {v : V} (hv : D.IsQKing q v) (w : V) :
    D.edist v w ≤ q := hv w

/-- Monotonicity of `IsQKing` in the step bound `q`: every `q₁`-king with `q₁ ≤ q₂` is a `q₂`-king.
-/
theorem IsQKing.mono {D : Digraph V} {q₁ q₂ : ℕ} {v : V} (hq : q₁ ≤ q₂)
    (hv : D.IsQKing q₁ v) : D.IsQKing q₂ v :=
  fun w ↦ (hv w).trans (Nat.cast_le.mpr hq)

/-- Monotonicity of `IsQKing` under spanning subdigraph inclusion. -/
theorem IsQKing.of_le {D₁ D₂ : Digraph V} {q : ℕ} {v : V} (hle : D₁ ≤ D₂)
    (hv : D₁.IsQKing q v) : D₂.IsQKing q v :=
  fun w ↦ (edist_anti hle v w).trans (hv w)

/-- Digraph isomorphisms preserve and reflect `q`-kings. -/
theorem Iso.isQKing_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {q : ℕ} {v : V} : E.IsQKing q (φ v) ↔ D.IsQKing q v := by
  simp only [Digraph.isQKing_iff]
  refine ⟨fun h w ↦ ?_, fun h x ↦ ?_⟩
  · simpa [φ.edist_eq] using h (φ w)
  · obtain ⟨w, rfl⟩ := φ.surjective x
    simpa [φ.edist_eq] using h w

/-- A vertex `v` is a `2`-king in the sense of `IsQKing 2 v` if and only if it is a king in the
sense of `Digraph.IsKing`. -/
theorem isQKing_two_iff_isKing {D : Digraph V} {v : V} : D.IsQKing 2 v ↔ D.IsKing v := by
  rw [isQKing_iff, isKing_iff]
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · have hle : D.edist v w ≤ (2 : ℕ) := by simpa using h w
    obtain ⟨p, -, hplen⟩ := edist_le_iff_exists_isPath.mp hle
    cases p with
    | nil => exact .inl rfl
    | @cons x _ q e =>
      cases q with
      | nil => exact .inr (.inl e.down)
      | @cons y _ r e' =>
        have hr0 : TauCeti.ArrowWalk.length r = 0 := by
          change TauCeti.ArrowWalk.length r + 1 + 1 ≤ 2 at hplen
          omega
        have hvy : v = y := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v y r hr0
        exact .inr (.inr ⟨x, hvy ▸ e'.down, e.down⟩)
  · rcases h w with rfl | hvw | ⟨u, hvu, huw⟩
    · simp
    · exact (edist_le_of_adj hvw).trans (by norm_num)
    · calc
        D.edist v w ≤ D.edist v u + D.edist u w := D.edist_triangle v u w
        _ ≤ 1 + 1 := add_le_add (edist_le_of_adj hvu) (edist_le_of_adj huw)
        _ = (2 : ℕ) := by norm_num

/-- Simple-path characterization of `q`-kings: `v` is a `q`-king if and only if every vertex `w`
is reached from `v` by a simple directed path (`ArrowWalk.IsPath`) of length at most `q`. -/
theorem isQKing_iff_forall_exists_arrowWalk_isPath {D : Digraph V} {q : ℕ} {v : V} :
    D.IsQKing q v ↔
      ∀ w : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v w, p.IsPath ∧ p.length ≤ q := by
  simp only [isQKing_iff, edist_le_iff_exists_isPath]

end QKing

/-! ### 4. Directed 4-Kings in Multipartite Tournaments -/

section MultipartiteFourKings
variable {V : Type*}

private lemma edist_le_two_of_adj_adj {D : Digraph V} {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) : D.edist a c ≤ 2 := by
  calc
    D.edist a c ≤ D.edist a b + D.edist b c := D.edist_triangle a b c
    _ ≤ 1 + 1 := add_le_add (edist_le_of_adj hab) (edist_le_of_adj hbc)
    _ = (2 : ℕ) := by norm_num

private lemma edist_le_three_of_adj_adj_adj {D : Digraph V} {a b c d : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) : D.edist a d ≤ 3 := by
  calc
    D.edist a d ≤ D.edist a c + D.edist c d := D.edist_triangle a c d
    _ ≤ (2 : ℕ) + 1 := add_le_add (edist_le_two_of_adj_adj hab hbc) (edist_le_of_adj hcd)
    _ = (3 : ℕ) := by norm_num

private lemma exists_mem_notMem_of_ncard_le [Finite V] {A B : Set V} {y : V}
    (hyA : y ∈ A) (hyB : y ∉ B) (hcard : A.ncard ≤ B.ncard) : ∃ w ∈ B, w ∉ A := by
  by_contra hsub
  push Not at hsub
  have hins : insert y B ⊆ A := Set.insert_subset_iff.mpr ⟨hyA, hsub⟩
  have hle : (insert y B).ncard ≤ A.ncard := Set.ncard_le_ncard hins (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hyB (Set.toFinite _)] at hle
  omega

/-- In any multipartite tournament (possibly infinite) with at most one source, a source vertex `s`
is automatically a `2`-king (and hence a `4`-king). -/
theorem IsMultipartiteTournament.isQKing_two_of_isSource {D : Digraph V} {ι : Type*}
    {part : V → ι} (hD : D.IsMultipartiteTournament part)
    (hsub : {v : V | D.IsSource v}.Subsingleton) {s : V} (hs : D.IsSource s) :
    D.IsQKing 2 s := by
  intro w
  by_cases hws : w = s
  · subst hws; simp
  by_cases hpart : part w = part s
  · have hnw : ¬ D.IsSource w := fun hw ↦ hws (hsub hw hs)
    rw [Digraph.isSource_iff] at hnw
    push Not at hnw
    obtain ⟨u, huw⟩ := hnw
    have hus : part u ≠ part s := hpart ▸ hD.ne_part_of_adj huw
    have hsu : D.Adj s u := (hD.isSource_iff_forall_adj.mp hs) u hus
    exact edist_le_two_of_adj_adj hsu huw
  · have hsw : D.Adj s w := (hD.isSource_iff_forall_adj.mp hs) w hpart
    exact (edist_le_of_adj hsw).trans (by norm_num)

/-- In any multipartite tournament with at most one source, if a source exists then there is a
`2`-king. -/
theorem IsMultipartiteTournament.exists_isQKing_two_of_isSource {D : Digraph V} {ι : Type*}
    {part : V → ι} (hD : D.IsMultipartiteTournament part)
    (hsub : {v : V | D.IsSource v}.Subsingleton) (hsrc : ∃ s : V, D.IsSource s) :
    ∃ v : V, D.IsQKing 2 v :=
  let ⟨s, hs⟩ := hsrc
  ⟨s, hD.isQKing_two_of_isSource hsub hs⟩

/-- **Gutin–Petrović–Thomassen (minimum-indegree criterion)**: in a finite source-free multipartite
tournament `D`, any vertex `v` of minimum indegree is a `4`-king (indeed, it reaches every vertex
outside its own part in at most `3` steps). -/
theorem IsMultipartiteTournament.isQKing_four_of_forall_inDegree_le [Fintype V] {D : Digraph V}
    {ι : Type*} {part : V → ι} (hD : D.IsMultipartiteTournament part)
    (hnosrc : ∀ x : V, ¬ D.IsSource x) {v : V} (hv : ∀ x : V, D.inDegree v ≤ D.inDegree x) :
    D.IsQKing 4 v := by
  have hthree : ∀ y : V, part y ≠ part v → D.edist v y ≤ 3 := by
    intro y hy_ne
    by_contra hnot3
    have hvy : ¬ D.Adj v y := fun hadj ↦ hnot3 ((edist_le_of_adj hadj).trans (by norm_num))
    have hyv : D.Adj y v := (hD.adj_iff_not_adj hy_ne).mpr hvy
    have hin_sub : ∀ {x : V}, D.Adj x y → part x ≠ part v → D.Adj x v := by
      intro x hxy hx_ne
      refine (hD.adj_iff_not_adj hx_ne).mpr fun hvx ↦ ?_
      exact hnot3 ((edist_le_two_of_adj_adj hvx hxy).trans (by norm_num))
    have hex_u : ∃ u : V, D.Adj u y ∧ part u = part v := by
      by_contra hno_u
      push Not at hno_u
      have hsub : insert y (D.inNeighborSet y) ⊆ D.inNeighborSet v := by
        rintro x (rfl | hxy)
        · exact hyv
        · exact hin_sub hxy (hno_u x hxy)
      have hlt : D.inDegree y < D.inDegree v := by
        rw [inDegree_eq_ncard, inDegree_eq_ncard]
        calc
          (D.inNeighborSet y).ncard < (D.inNeighborSet y).ncard + 1 := Nat.lt_succ_self _
          _ = (insert y (D.inNeighborSet y)).ncard :=
            (Set.ncard_insert_of_notMem (hD.isLoopless.not_adj_self y) (Set.toFinite _)).symm
          _ ≤ (D.inNeighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      exact Nat.not_le_of_lt hlt (hv y)
    obtain ⟨u, huy, huv_part⟩ := hex_u
    have hsub_u : insert y (D.inNeighborSet u) ⊆ D.inNeighborSet v := by
      rintro z (rfl | hzu)
      · exact hyv
      · have hzv_part : part z ≠ part v := huv_part ▸ hD.ne_part_of_adj hzu
        refine (hD.adj_iff_not_adj hzv_part).mpr fun hvz ↦ ?_
        exact hnot3 (edist_le_three_of_adj_adj_adj hvz hzu huy)
    have hlt_u : D.inDegree u < D.inDegree v := by
      rw [inDegree_eq_ncard, inDegree_eq_ncard]
      calc
        (D.inNeighborSet u).ncard < (D.inNeighborSet u).ncard + 1 := Nat.lt_succ_self _
        _ = (insert y (D.inNeighborSet u)).ncard :=
          (Set.ncard_insert_of_notMem (hD.isOriented.not_adj_symm huy) (Set.toFinite _)).symm
        _ ≤ (D.inNeighborSet v).ncard := Set.ncard_le_ncard hsub_u (Set.toFinite _)
    exact Nat.not_le_of_lt hlt_u (hv u)
  intro y
  by_cases hy_part : part y = part v
  · have hny := hnosrc y
    rw [Digraph.isSource_iff] at hny
    push Not at hny
    obtain ⟨w, hwy⟩ := hny
    have hwn : part w ≠ part v := hy_part ▸ hD.ne_part_of_adj hwy
    calc
      D.edist v y ≤ D.edist v w + D.edist w y := D.edist_triangle v w y
      _ ≤ (3 : ℕ) + 1 := add_le_add (hthree w hwn) (edist_le_of_adj hwy)
      _ = (4 : ℕ) := by norm_num
  · exact (hthree y hy_part).trans (by norm_num)

/-- **Gutin (1986) / Petrović–Thomassen (1991) 4-king theorem**: every finite multipartite
tournament with at most one source possesses a `4`-king. -/
theorem IsMultipartiteTournament.exists_isQKing_four [Finite V] {D : Digraph V} {ι : Type*}
    {part : V → ι} (hD : D.IsMultipartiteTournament part)
    (hsub : {v : V | D.IsSource v}.Subsingleton) : ∃ v : V, D.IsQKing 4 v := by
  cases nonempty_fintype V
  by_cases hsrc : ∃ s : V, D.IsSource s
  · obtain ⟨s, hs⟩ := hD.exists_isQKing_two_of_isSource hsub hsrc
    exact ⟨s, hs.mono (by omega)⟩
  · have : Nonempty V := hD.nonempty
    obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun x ↦ D.inDegree x)
      Finset.univ_nonempty
    exact ⟨v, hD.isQKing_four_of_forall_inDegree_le (fun x hx ↦ hsrc ⟨x, hx⟩)
      fun x ↦ hv x (Finset.mem_univ x)⟩

end MultipartiteFourKings

/-! ### 5. Directed 4-Kings in Source-Free Bipartite Tournaments -/

section BipartiteFourKings
variable {V : Type*}

private lemma edist_le_three_of_adj_mem_right [Fintype V] {D : Digraph V} {U W : Set V}
    (hD : D.IsBipartiteTournament U W) {u u' y : V} (hu : u ∈ U) (hu' : u' ∈ U)
    (hu'y : D.Adj u' y) (hdeg : D.outDegree u' ≤ D.outDegree u) : D.edist u y ≤ 3 := by
  by_cases huy : D.Adj u y
  · exact (edist_le_of_adj huy).trans (by norm_num)
  · rw [outDegree_eq_ncard, outDegree_eq_ncard] at hdeg
    obtain ⟨w, hw_out, hw_not⟩ :=
      exists_mem_notMem_of_ncard_le (y := y) hu'y huy hdeg
    have hwW : w ∈ W := hD.mem_right_of_adj_left hw_out hu
    have hwu' : D.Adj w u' := (hD.symm.adj_iff_not_adj_of_mem hwW hu').mpr hw_not
    exact edist_le_three_of_adj_adj_adj hw_out hwu' hu'y

private lemma isQKing_four_of_forall_mem_right_edist_le_three {D : Digraph V} {U W : Set V}
    (hD : D.IsBipartiteTournament U W) (hnosrc : ∀ v : V, ¬ D.IsSource v) {u : V}
    (hthree : ∀ y ∈ W, D.edist u y ≤ 3) : D.IsQKing 4 u := by
  intro x
  rcases hD.mem_or_mem x with hxU | hxW
  · have hnx := hnosrc x
    rw [Digraph.isSource_iff] at hnx
    push Not at hnx
    obtain ⟨w, hwx⟩ := hnx
    have hwW : w ∈ W := hD.mem_right_of_adj_left' hwx hxU
    calc
      D.edist u x ≤ D.edist u w + D.edist w x := D.edist_triangle u w x
      _ ≤ (3 : ℕ) + 1 := add_le_add (hthree w hwW) (edist_le_of_adj hwx)
      _ = (4 : ℕ) := by norm_num
  · exact (hthree x hxW).trans (by norm_num)

/-- In a finite source-free bipartite tournament `D`, every vertex in the left part `U` maximizing
`D.outDegree` among `U` is a `4`-king. -/
theorem IsBipartiteTournament.isQKing_four_of_forall_mem_left_outDegree_le [Fintype V]
    {D : Digraph V} {U W : Set V} (hD : D.IsBipartiteTournament U W)
    (hnosrc : ∀ v : V, ¬ D.IsSource v) {u : V} (hu : u ∈ U)
    (hmax : ∀ u' ∈ U, D.outDegree u' ≤ D.outDegree u) : D.IsQKing 4 u := by
  refine isQKing_four_of_forall_mem_right_edist_le_three hD hnosrc fun y hyW ↦ ?_
  have hny := hnosrc y
  rw [Digraph.isSource_iff] at hny
  push Not at hny
  obtain ⟨u', hu'y⟩ := hny
  have hu'U : u' ∈ U := hD.mem_left_of_adj_right' hu'y hyW
  exact edist_le_three_of_adj_mem_right hD hu hu'U hu'y (hmax u' hu'U)

private lemma exists_two_left_isQKing_four [Finite V] {D : Digraph V} {U W : Set V}
    (hD : D.IsBipartiteTournament U W) (hnosrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ u₁ u₂ : V, u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ≠ u₂ ∧ D.IsQKing 4 u₁ ∧ D.IsQKing 4 u₂ := by
  classical
  cases nonempty_fintype V
  let Ufin : Finset V := Finset.univ.filter (· ∈ U)
  have hUfin_ne : Ufin.Nonempty :=
    let ⟨u, hu⟩ := hD.left_nonempty
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  obtain ⟨u₁, hu₁_mem, hu₁_max⟩ := Finset.exists_max_image Ufin (fun u ↦ D.outDegree u) hUfin_ne
  have hu₁U : u₁ ∈ U := (Finset.mem_filter.mp hu₁_mem).2
  have hking₁ : D.IsQKing 4 u₁ :=
    hD.isQKing_four_of_forall_mem_left_outDegree_le hnosrc hu₁U fun u' hu' ↦
      hu₁_max u' (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
  let S : Set V := {u ∈ U | ∃ w₁ ∈ W, D.Adj w₁ u₁ ∧ D.Adj u w₁}
  let Sfin : Finset V := Finset.univ.filter (· ∈ S)
  have hSfin_ne : Sfin.Nonempty := by
    have hnu₁ := hnosrc u₁
    rw [Digraph.isSource_iff] at hnu₁
    push Not at hnu₁
    obtain ⟨w₁, hw₁u₁⟩ := hnu₁
    have hw₁W : w₁ ∈ W := hD.mem_right_of_adj_left' hw₁u₁ hu₁U
    have hnw₁ := hnosrc w₁
    rw [Digraph.isSource_iff] at hnw₁
    push Not at hnw₁
    obtain ⟨u, huw₁⟩ := hnw₁
    have huU : u ∈ U := hD.mem_left_of_adj_right' huw₁ hw₁W
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huU, w₁, hw₁W, hw₁u₁, huw₁⟩⟩
  obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := Finset.exists_max_image Sfin (fun u ↦ D.outDegree u) hSfin_ne
  have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp hu₂_mem).2
  obtain ⟨hu₂U, w₀, hw₀W, hw₀u₁, hu₂w₀⟩ := hu₂S
  have hne : u₁ ≠ u₂ := by
    rintro rfl
    exact hD.isOriented.not_adj_symm hw₀u₁ hu₂w₀
  have hking₂ : D.IsQKing 4 u₂ := by
    refine isQKing_four_of_forall_mem_right_edist_le_three hD hnosrc fun y hyW ↦ ?_
    have hny := hnosrc y
    rw [Digraph.isSource_iff] at hny
    push Not at hny
    obtain ⟨u', hu'y⟩ := hny
    have hu'U : u' ∈ U := hD.mem_left_of_adj_right' hu'y hyW
    by_cases hu'S : u' ∈ S
    · exact edist_le_three_of_adj_mem_right hD hu₂U hu'U hu'y
        (hu₂_max u' (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'S⟩))
    · have hnot_u'w₀ : ¬ D.Adj u' w₀ := fun hu'w₀ ↦ hu'S ⟨hu'U, w₀, hw₀W, hw₀u₁, hu'w₀⟩
      have hw₀u' : D.Adj w₀ u' := (hD.symm.adj_iff_not_adj_of_mem hw₀W hu'U).mpr hnot_u'w₀
      exact edist_le_three_of_adj_adj_adj hu₂w₀ hw₀u' hu'y
  exact ⟨u₁, u₂, hu₁U, hu₂U, hne, hking₁, hking₂⟩

/-- **Petrović–Thomassen (1991) bipartite two-4-kings theorem**: every finite source-free
bipartite tournament contains at least two distinct `4`-kings in each part. -/
theorem IsBipartiteTournament.exists_two_isQKing_four [Finite V] {D : Digraph V} {U W : Set V}
    (hD : D.IsBipartiteTournament U W) (hnosrc : ∀ v : V, ¬ D.IsSource v) :
    (∃ u₁ u₂ : V, u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ≠ u₂ ∧ D.IsQKing 4 u₁ ∧ D.IsQKing 4 u₂) ∧
      (∃ w₁ w₂ : V, w₁ ∈ W ∧ w₂ ∈ W ∧ w₁ ≠ w₂ ∧ D.IsQKing 4 w₁ ∧ D.IsQKing 4 w₂) :=
  ⟨exists_two_left_isQKing_four hD hnosrc, exists_two_left_isQKing_four hD.symm hnosrc⟩

end BipartiteFourKings

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 4` -/

section Witnesses

private lemma isBipartiteTournament_fin4 {D : Digraph (Fin 4)}
    (hor : ∀ u v : Fin 4, D.Adj u v → ¬ D.Adj v u)
    (hdich : ∀ u v : Fin 4, (D.Adj u v ∨ D.Adj v u) ↔
      ((u = 0 ∨ u = 2) ∧ (v = 1 ∨ v = 3)) ∨ ((u = 1 ∨ u = 3) ∧ (v = 0 ∨ v = 2))) :
    D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) where
  isOriented := fun _ _ huv ↦ hor _ _ huv
  disjoint := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) <;> decide
  union_eq := by
    ext x
    fin_cases x <;> simp
  left_nonempty := ⟨0, by simp⟩
  right_nonempty := ⟨1, by simp⟩
  adj_or_adj_iff u v := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hdich u v

private lemma not_isQKing_four_of_isSource_ne {D : Digraph (Fin 4)} {s v : Fin 4}
    (hs : D.IsSource s) (hne : v ≠ s) : ¬ D.IsQKing 4 v := by
  intro hq
  have hnt : ¬ ReflTransGen D.Adj v s := fun hrt ↦ hne (hs.eq_of_reflTransGen hrt)
  have htop : D.edist v s = ⊤ := edist_eq_top_iff_not_reflTransGen.mpr hnt
  have hle := hq.edist_le s
  rw [htop] at hle
  exact (top_le_iff.mp hle |> ENat.natCast_ne_top 4).elim

/-- Positive witness on `Fin 4`: the directed `4`-cycle `0 → 1 → 2 → 3 → 0` is a source-free
bipartite tournament with bipartition `{0, 2}` and `{1, 3}` in which every vertex (and hence two
distinct vertices in each part) is a `4`-king. -/
theorem exists_fin_four_bipartite_no_source_two_isQKing_four :
    ∃ D : Digraph (Fin 4),
      D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) ∧
        (∀ v : Fin 4, ¬ D.IsSource v) ∧
        (∃ u₁ u₂ : Fin 4, u₁ ∈ ({0, 2} : Set (Fin 4)) ∧ u₂ ∈ ({0, 2} : Set (Fin 4)) ∧
          u₁ ≠ u₂ ∧ D.IsQKing 4 u₁ ∧ D.IsQKing 4 u₂) ∧
        (∃ w₁ w₂ : Fin 4, w₁ ∈ ({1, 3} : Set (Fin 4)) ∧ w₂ ∈ ({1, 3} : Set (Fin 4)) ∧
          w₁ ≠ w₂ ∧ D.IsQKing 4 w₁ ∧ D.IsQKing 4 w₂) := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
  have hbip : D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) :=
    isBipartiteTournament_fin4
      (fun u v huv hvu ↦ by revert huv hvu; fin_cases u <;> fin_cases v <;> decide)
      (fun u v ↦ by
        change (v = u + 1 ∨ u = v + 1) ↔ _
        fin_cases u <;> fin_cases v <;> decide)
  have hnosrc : ∀ v : Fin 4, ¬ D.IsSource v := by
    intro v hv
    have hadj : D.Adj (v + 3) v := by
      change v = (v + 3) + 1
      fin_cases v <;> rfl
    exact hv.not_adj (v + 3) hadj
  have hking : ∀ v : Fin 4, D.IsQKing 4 v := by
    intro v w
    have hstep : ∀ x : Fin 4, D.Adj x (x + 1) := fun _ ↦ rfl
    have h1 : ∀ x : Fin 4, D.edist x (x + 1) ≤ 1 := fun x ↦ edist_le_of_adj (hstep x)
    have h2 : ∀ x : Fin 4, D.edist x (x + 2) ≤ 2 := fun x ↦
      edist_le_two_of_adj_adj (hstep x) (show D.Adj (x + 1) (x + 2) by fin_cases x <;> rfl)
    have h3 : ∀ x : Fin 4, D.edist x (x + 3) ≤ 3 := fun x ↦
      edist_le_three_of_adj_adj_adj (hstep x)
        (show D.Adj (x + 1) (x + 2) by fin_cases x <;> rfl)
        (show D.Adj (x + 2) (x + 3) by fin_cases x <;> rfl)
    have hcases : w = v ∨ w = v + 1 ∨ w = v + 2 ∨ w = v + 3 := by
      fin_cases v <;> fin_cases w <;> decide
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · exact (h1 v).trans (by norm_num)
    · exact (h2 v).trans (by norm_num)
    · exact (h3 v).trans (by norm_num)
  exact ⟨D, hbip, hnosrc, ⟨0, 2, by simp, by simp, by decide, hking 0, hking 2⟩,
    ⟨1, 3, by simp, by simp, by decide, hking 1, hking 3⟩⟩

/-- Sharpness witness on `Fin 4` for the source-free hypothesis in
`IsBipartiteTournament.exists_two_isQKing_four`: the bipartite tournament with arcs `0 → 1`,
`0 → 3`, `1 → 2`, `3 → 2` has unique source `0` (`{v | D.IsSource v} = {0}`), a unique `4`-king
(namely `0 ∈ U`, which is even a `2`-king), and zero `4`-kings in `W = {1, 3}`. -/
theorem exists_fin_four_unique_source_one_isQKing_four :
    ∃ D : Digraph (Fin 4),
      D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) ∧
        {v : Fin 4 | D.IsSource v} = {0} ∧
        D.IsQKing 2 0 ∧ D.IsQKing 4 0 ∧ ∀ v : Fin 4, v ≠ 0 → ¬ D.IsQKing 4 v := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 3)) ∨ ((u = 1 ∨ u = 3) ∧ v = 2)⟩
  have hbip : D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) :=
    isBipartiteTournament_fin4 (by decide) (by decide)
  have hs0 : D.IsSource 0 := by
    rw [Digraph.isSource_iff]
    decide
  have hsrcs : {v : Fin 4 | D.IsSource v} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ hs0⟩
    fin_cases v
    · rfl
    · exact (hv.not_adj 0 (Or.inl ⟨rfl, .inl rfl⟩)).elim
    · exact (hv.not_adj 1 (Or.inr ⟨.inl rfl, rfl⟩)).elim
    · exact (hv.not_adj 0 (Or.inl ⟨rfl, .inr rfl⟩)).elim
  have hking0 : D.IsQKing 2 0 := by
    have hsub : {v : Fin 4 | D.IsSource v}.Subsingleton := by
      rw [hsrcs]; exact Set.subsingleton_singleton
    exact hbip.isMultipartiteTournament.isQKing_two_of_isSource hsub hs0
  exact ⟨D, hbip, hsrcs, hking0, hking0.mono (by omega),
    fun v hv ↦ not_isQKing_four_of_isSource_ne hs0 hv⟩

/-- Sharpness witness on `Fin 4` for `{v | D.IsSource v}.Subsingleton` in
`IsMultipartiteTournament.exists_isQKing_four`: the bipartite tournament with arcs `0 → 1`,
`0 → 3`, `2 → 1`, `2 → 3` has two distinct sources `0` and `2` and admits zero `4`-kings. -/
theorem exists_fin_four_two_sources_no_isQKing_four :
    ∃ D : Digraph (Fin 4),
      D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) ∧
        D.IsSource 0 ∧ D.IsSource 2 ∧ ¬ {v : Fin 4 | D.IsSource v}.Subsingleton ∧
        ∀ v : Fin 4, ¬ D.IsQKing 4 v := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∨ u = 2) ∧ (v = 1 ∨ v = 3)⟩
  have hbip : D.IsBipartiteTournament ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) :=
    isBipartiteTournament_fin4 (by decide) (by decide)
  have hs0 : D.IsSource 0 := by rw [Digraph.isSource_iff]; decide
  have hs2 : D.IsSource 2 := by rw [Digraph.isSource_iff]; decide
  have hnsub : ¬ {v : Fin 4 | D.IsSource v}.Subsingleton :=
    fun hsub ↦ (by decide : (0 : Fin 4) ≠ 2) (hsub hs0 hs2)
  refine ⟨D, hbip, hs0, hs2, hnsub, fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; exact not_isQKing_four_of_isSource_ne hs2 (by decide)
  · exact not_isQKing_four_of_isSource_ne hs0 hv0

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` fails both
`IsMultipartiteTournament` (for every part assignment) and `IsBipartiteTournament`. -/
theorem not_isMultipartiteTournament_bot_fin_four :
    (∀ {ι : Type*} (part : Fin 4 → ι), ¬ (⊥ : Digraph (Fin 4)).IsMultipartiteTournament part) ∧
      ∀ U W : Set (Fin 4), ¬ (⊥ : Digraph (Fin 4)).IsBipartiteTournament U W := by
  refine ⟨fun {ι} part h ↦ ?_, fun U W h ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h.exists_ne_part 0
    exact (h.adj_or_adj_of_ne_part hw).elim id id
  · obtain ⟨u, hu⟩ := h.left_nonempty
    obtain ⟨w, hw⟩ := h.right_nonempty
    exact (h.adj_or_adj_of_mem hu hw).elim id id

end Witnesses

end Digraph
