module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases

/-!
# Graph Irredundance, Irredundance Number, and Irredundance Graphs

Reusable foundations for private neighborhoods, irredundant vertex subsets, the upper
irredundance number $\mathrm{IR}(G)$, maximum irredundant sets ($\mathrm{IR}(G)$-sets),
the irredundance reconfiguration graph $G(\mathrm{IR})$, $\mathrm{IR}$-trees, and
$\mathrm{IR}$-graph realizability on canonical Mathlib `SimpleGraph` carriers under
standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.privateNeighborSet`: the $D$-private neighborhood
  $\mathrm{PN}_G(v, D) = N_G[v] \setminus N_G[D \setminus \{v\}]$.
- `PaperLib.SimpleGraph.extPrivateNeighborSet`: the external $D$-private neighborhood
  $\mathrm{EPN}_G(v, D) = \mathrm{PN}_G(v, D) \setminus \{v\}$.
- `PaperLib.SimpleGraph.IsIrredundantSet`: predicate asserting that every $v \in D$ has a
  nonempty $D$-private neighborhood.
- `PaperLib.SimpleGraph.irNumber`: the upper irredundance number $\mathrm{IR}(G)$ of a finite
  simple graph.
- `PaperLib.SimpleGraph.IsIRSet`: predicate asserting that $D$ is an irredundant set of
  cardinality $\mathrm{IR}(G)$.
- `PaperLib.SimpleGraph.irGraph`: the irredundance reconfiguration graph $G(\mathrm{IR})$ on
  $\mathrm{IR}(G)$-sets.
- `PaperLib.SimpleGraph.Iso.irGraphIso`: graph isomorphism induced on irredundance graphs.
- `PaperLib.SimpleGraph.IsIRTree`: predicate asserting that $G(\mathrm{IR})$ is a tree.
- `PaperLib.SimpleGraph.IsIRGraph`: realizability predicate asserting that $H \cong G(\mathrm{IR})$
  for some finite simple graph $G$.

## Main results

- **Private neighborhoods**: `PaperLib.SimpleGraph.disjoint_privateNeighborSet`,
  `PaperLib.SimpleGraph.disjoint_extPrivateNeighborSet`,
  `PaperLib.SimpleGraph.Iso.image_privateNeighborSet`,
  `PaperLib.SimpleGraph.Iso.image_extPrivateNeighborSet`.
- **Irredundant sets**: `PaperLib.SimpleGraph.IsIndepSet.isIrredundantSet`,
  `PaperLib.SimpleGraph.IsIrredundantSet.mono`,
  `PaperLib.SimpleGraph.IsIrredundantSet.nonempty_extPrivateNeighborSet_of_adj`,
  `PaperLib.SimpleGraph.Iso.isIrredundantSet_image_iff`, positive/negative witnesses.
- **Upper irredundance number and $\mathrm{IR}(G)$-sets**:
  `PaperLib.SimpleGraph.indepNum_le_irNumber`, `PaperLib.SimpleGraph.irNumber_le_card`,
  `PaperLib.SimpleGraph.exists_isIrredundantSet_ncard_eq_irNumber`,
  `PaperLib.SimpleGraph.ncard_le_irNumber`, `PaperLib.SimpleGraph.exists_isIRSet`,
  `PaperLib.SimpleGraph.Iso.irNumber_eq`, `PaperLib.SimpleGraph.Iso.isIRSet_image_iff`.
- **Irredundance graphs and trees**: `PaperLib.SimpleGraph.irGraph_adj_iff_sdiff`,
  `PaperLib.SimpleGraph.isIRGraph_iff`, and witnesses
  `PaperLib.SimpleGraph.isIRTree_top_fin_two` /
  `PaperLib.SimpleGraph.not_isIRTree_top_fin_three`.

## References

- E. J. Cockayne, S. T. Hedetniemi, and D. J. Miller, *Properties of Hereditary Hypergraphs and
  Middle Graphs*, Canadian Mathematical Bulletin 21 (1978), 461–468.
  DOI: `10.4153/cmb-1978-079-5`.
- B. Bollobás and E. J. Cockayne, *Graph-theoretic parameters concerning domination, independence,
  and irredundance*, Journal of Graph Theory 3 (1979), 241–249.
  DOI: `10.1002/jgt.3190030306`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, CRC Press, 2015.
  DOI: `10.1201/b19731`.
* C. M. Mynhardt, A. Roux, *Irredundance Trees of Diameter 3*, arXiv:2104.09004 (2021) (source
  licensed under CC BY 4.0).

## Tags

simple graph, private neighborhood, irredundance, upper irredundance number, irredundance graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Private and External Private Neighborhoods -/

section PrivateNeighborhoods

variable {V W : Type*}

/-- The **$D$-private neighborhood** $\mathrm{PN}(v, D) = N[v] \setminus N[D \setminus \{v\}]$
of a vertex `v` with respect to `D`. -/
def privateNeighborSet (G : SimpleGraph V) (v : V) (D : Set V) : Set V :=
  G.closedNeighborSet v \ G.setClosedNeighborSet (D \ {v})

/-- Definitional expansion of `PaperLib.SimpleGraph.privateNeighborSet`. -/
lemma privateNeighborSet_def (G : SimpleGraph V) (v : V) (D : Set V) :
    privateNeighborSet G v D = G.closedNeighborSet v \ G.setClosedNeighborSet (D \ {v}) := by rfl

/-- Characterization of membership in `privateNeighborSet G v D`. -/
@[simp, grind =]
lemma mem_privateNeighborSet (G : SimpleGraph V) (v w : V) (D : Set V) :
    w ∈ privateNeighborSet G v D ↔
      (w = v ∨ G.Adj v w) ∧ (w ∈ D → w = v) ∧ ∀ u ∈ D, u ≠ v → ¬ G.Adj u w := by
  simp only [privateNeighborSet, Set.mem_sdiff, mem_closedNeighborSet, mem_setClosedNeighborSet,
    Set.mem_singleton_iff, not_or, not_and, not_not, not_exists]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h u hu hne hadj ↦ h u ⟨hu, hne⟩ hadj, fun h u ⟨hu, hne⟩ hadj ↦ h u hu hne hadj⟩

/-- A vertex `v` belongs to its own `D`-private neighborhood iff it has no neighbor in
`D \ {v}`. -/
lemma self_mem_privateNeighborSet_iff (G : SimpleGraph V) (v : V) (D : Set V) :
    v ∈ privateNeighborSet G v D ↔ ∀ u ∈ D, u ≠ v → ¬ G.Adj u v := by simp

/-- The **external $D$-private neighborhood**
$\mathrm{EPN}(v, D) = \mathrm{PN}(v, D) \setminus \{v\}$ of `v` with respect to `D`. -/
def extPrivateNeighborSet (G : SimpleGraph V) (v : V) (D : Set V) : Set V :=
  privateNeighborSet G v D \ {v}

/-- Definitional expansion of `PaperLib.SimpleGraph.extPrivateNeighborSet`. -/
lemma extPrivateNeighborSet_def (G : SimpleGraph V) (v : V) (D : Set V) :
    extPrivateNeighborSet G v D = privateNeighborSet G v D \ {v} := by rfl

/-- Characterization of membership in `extPrivateNeighborSet G v D`. -/
@[simp, grind =]
lemma mem_extPrivateNeighborSet (G : SimpleGraph V) (v w : V) (D : Set V) :
    w ∈ extPrivateNeighborSet G v D ↔
      w ∉ D ∧ G.Adj v w ∧ ∀ u ∈ D, u ≠ v → ¬ G.Adj u w := by
  simp only [extPrivateNeighborSet, Set.mem_sdiff, mem_privateNeighborSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hwv, hmem, hadj⟩, hne⟩ ↦ ⟨fun hwD ↦ hne (hmem hwD), hwv.resolve_left hne, hadj⟩,
    fun ⟨hwD, hvw, hadj⟩ ↦ ⟨⟨Or.inr hvw, fun hwD' ↦ False.elim (hwD hwD'), hadj⟩, hvw.ne.symm⟩⟩

/-- The external `D`-private neighborhood of `v` is contained in its `D`-private neighborhood. -/
lemma extPrivateNeighborSet_subset_privateNeighborSet (G : SimpleGraph V) (v : V) (D : Set V) :
    extPrivateNeighborSet G v D ⊆ privateNeighborSet G v D := Set.sdiff_subset

/-- The external `D`-private neighborhood of `v` is a subset of `Dᶜ`. -/
lemma extPrivateNeighborSet_subset_compl (G : SimpleGraph V) (v : V) (D : Set V) :
    extPrivateNeighborSet G v D ⊆ Dᶜ := fun _ hw ↦ (mem_extPrivateNeighborSet G v _ D).mp hw |>.1

/-- Every external `D`-private neighbor of `v` is adjacent to `v` in `G`. -/
lemma adj_of_mem_extPrivateNeighborSet {G : SimpleGraph V} {v w : V} {D : Set V}
    (hw : w ∈ extPrivateNeighborSet G v D) : G.Adj v w :=
  ((mem_extPrivateNeighborSet G v w D).mp hw).2.1

/-- An external `D`-private neighbor of `v` does not belong to `D`. -/
lemma not_mem_of_mem_extPrivateNeighborSet {G : SimpleGraph V} {v w : V} {D : Set V}
    (hw : w ∈ extPrivateNeighborSet G v D) : w ∉ D :=
  ((mem_extPrivateNeighborSet G v w D).mp hw).1

/-- An external `D`-private neighbor of `v` is not adjacent to any vertex `u ∈ D` distinct from
`v`. -/
lemma not_adj_of_mem_extPrivateNeighborSet {G : SimpleGraph V} {u v w : V} {D : Set V}
    (hw : w ∈ extPrivateNeighborSet G v D) (hu : u ∈ D) (huv : u ≠ v) : ¬ G.Adj u w :=
  ((mem_extPrivateNeighborSet G v w D).mp hw).2.2 u hu huv

/-- Distinct vertices with `u ∈ D` have disjoint `D`-private neighborhoods. -/
theorem disjoint_privateNeighborSet {G : SimpleGraph V} {D : Set V} {u v : V}
    (hu : u ∈ D) (huv : u ≠ v) :
    Disjoint (privateNeighborSet G u D) (privateNeighborSet G v D) := by
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [mem_privateNeighborSet] at hwu hwv
  rcases hwu.1 with rfl | hau
  · exact huv (hwv.2.1 hu)
  · exact hwv.2.2 u hu huv hau

/-- Distinct vertices with `u ∈ D` have disjoint external `D`-private neighborhoods. -/
theorem disjoint_extPrivateNeighborSet {G : SimpleGraph V} {D : Set V} {u v : V}
    (hu : u ∈ D) (huv : u ≠ v) :
    Disjoint (extPrivateNeighborSet G u D) (extPrivateNeighborSet G v D) :=
  (disjoint_privateNeighborSet hu huv).mono
    (extPrivateNeighborSet_subset_privateNeighborSet G u D)
    (extPrivateNeighborSet_subset_privateNeighborSet G v D)

/-- If `v` has a neighbor `u ∈ D \ {v}`, every `D`-private neighbor of `v` is external. -/
theorem mem_extPrivateNeighborSet_of_adj {G : SimpleGraph V} {D : Set V} {u v w : V}
    (hu : u ∈ D) (hvu : G.Adj v u) (hw : w ∈ privateNeighborSet G v D) :
    w ∈ extPrivateNeighborSet G v D := by
  refine ⟨hw, fun hwv ↦ ?_⟩
  rw [hwv] at hw
  exact (mem_privateNeighborSet G v v D).mp hw |>.2.2 u hu hvu.ne.symm hvu.symm

/-- Graph isomorphisms push `privateNeighborSet` forward by image. -/
theorem Iso.image_privateNeighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    e '' privateNeighborSet G v D = privateNeighborSet H (e v) (e '' D) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_privateNeighborSet] at hw ⊢
    refine ⟨hw.1.imp (congrArg e) (e.map_adj_iff.mpr ·), fun hD ↦ ?_, fun u' hu' hne hadj ↦ ?_⟩
    · rcases hD with ⟨x, hx, hxe⟩
      exact congrArg e (hw.2.1 ((e.injective hxe) ▸ hx))
    · rcases hu' with ⟨u, hu, rfl⟩
      exact hw.2.2 u hu (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
  · intro hy
    rw [mem_privateNeighborSet] at hy
    refine ⟨e.symm y, (mem_privateNeighborSet G v (e.symm y) D).mpr ⟨?_, ?_, ?_⟩,
      e.apply_symm_apply y⟩
    · rcases hy.1 with h | hadj
      · exact Or.inl (e.symm_apply_eq.mpr h)
      · exact Or.inr (e.map_adj_iff.mp (by simpa using hadj))
    · intro hD
      exact e.symm_apply_eq.mpr (hy.2.1 ⟨e.symm y, hD, e.apply_symm_apply y⟩)
    · intro u hu hne hadj
      exact hy.2.2 (e u) ⟨u, hu, rfl⟩ (e.injective.ne hne)
        (by simpa using e.map_adj_iff.mpr hadj)

/-- Graph isomorphisms push `extPrivateNeighborSet` forward by image. -/
theorem Iso.image_extPrivateNeighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    e '' extPrivateNeighborSet G v D = extPrivateNeighborSet H (e v) (e '' D) := by
  rw [extPrivateNeighborSet_def, extPrivateNeighborSet_def,
    Set.image_sdiff e.injective, Iso.image_privateNeighborSet e, Set.image_singleton]

end PrivateNeighborhoods

/-! ### 2. Irredundant Sets -/

section IrredundantSets

variable {V W : Type*}

/-- A vertex set `D` is **irredundant** in `G` if every vertex `v ∈ D` has a nonempty
`D`-private neighborhood `privateNeighborSet G v D`. -/
def IsIrredundantSet (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v ∈ D, (privateNeighborSet G v D).Nonempty

/-- Definitional expansion of `PaperLib.SimpleGraph.IsIrredundantSet`. -/
lemma isIrredundantSet_def (G : SimpleGraph V) (D : Set V) :
    IsIrredundantSet G D = ∀ v ∈ D, (privateNeighborSet G v D).Nonempty := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsIrredundantSet`. -/
@[grind =]
lemma isIrredundantSet_iff (G : SimpleGraph V) (D : Set V) :
    IsIrredundantSet G D ↔ ∀ v ∈ D, (privateNeighborSet G v D).Nonempty := Iff.rfl

/-- The empty vertex set is irredundant in any simple graph `G`. -/
@[simp]
lemma isIrredundantSet_empty (G : SimpleGraph V) : IsIrredundantSet G ∅ := by
  simp [isIrredundantSet_iff]

/-- Every singleton vertex set `{v}` is irredundant in `G`. -/
@[simp]
lemma isIrredundantSet_singleton (G : SimpleGraph V) (v : V) : IsIrredundantSet G {v} := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨x, by simp⟩

/-- Irredundance is hereditary: every subset of an irredundant set is irredundant. -/
theorem IsIrredundantSet.mono {G : SimpleGraph V} {D₁ D₂ : Set V}
    (hsub : D₁ ⊆ D₂) (hD₂ : IsIrredundantSet G D₂) : IsIrredundantSet G D₁ := by
  intro v hv
  obtain ⟨w, hw⟩ := hD₂ v (hsub hv)
  rw [mem_privateNeighborSet] at hw
  exact ⟨w, (mem_privateNeighborSet G v w D₁).mpr
    ⟨hw.1, fun hw1 ↦ hw.2.1 (hsub hw1), fun u hu hne ↦ hw.2.2 u (hsub hu) hne⟩⟩

/-- Every independent set of vertices is irredundant (each vertex is its own private neighbor). -/
theorem IsIndepSet.isIrredundantSet {G : SimpleGraph V} {D : Set V} (hD : G.IsIndepSet D) :
    IsIrredundantSet G D := fun v hv ↦ ⟨v, (self_mem_privateNeighborSet_iff G v D).mpr
  fun _ hu hne ↦ hD hu hv hne⟩

/-- In an irredundant set `D`, any non-isolated vertex `v ∈ D` in `G[D]` has a nonempty external
`D`-private neighborhood. -/
theorem IsIrredundantSet.nonempty_extPrivateNeighborSet_of_adj {G : SimpleGraph V} {D : Set V}
    (hD : IsIrredundantSet G D) {u v : V} (hu : u ∈ D) (hv : v ∈ D) (hvu : G.Adj v u) :
    (extPrivateNeighborSet G v D).Nonempty := by
  obtain ⟨w, hw⟩ := hD v hv
  exact ⟨w, mem_extPrivateNeighborSet_of_adj hu hvu hw⟩

/-- Graph isomorphisms preserve and reflect irredundant sets. -/
theorem Iso.isIrredundantSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    IsIrredundantSet H (e '' D) ↔ IsIrredundantSet G D := by
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (e v) ⟨v, hv, rfl⟩
    rw [← Iso.image_privateNeighborSet e] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx⟩
  · rcases hw with ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := h v hv
    exact ⟨e x, Iso.image_privateNeighborSet e v D ▸ ⟨x, hx, rfl⟩⟩

/-- Exact characterization of irredundant sets in a complete graph: only subsingletons. -/
theorem isIrredundantSet_top_iff {D : Set V} :
    IsIrredundantSet (⊤ : SimpleGraph V) D ↔ D.Subsingleton := by
  refine ⟨fun h u hu v hv ↦ by_contra fun huv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h u hu
    rw [mem_privateNeighborSet] at hw
    rcases eq_or_ne v w with rfl | hvw
    · exact huv (hw.2.1 hv).symm
    · exact hw.2.2 v hv (fun h ↦ huv h.symm) hvw
  · rw [show D = {v} from h.eq_singleton_of_mem hv]
    exact isIrredundantSet_singleton (⊤ : SimpleGraph V) v v rfl

/-- Exact characterization of irredundant sets in an edgeless graph: all vertex subsets. -/
theorem isIrredundantSet_bot (D : Set V) : IsIrredundantSet (⊥ : SimpleGraph V) D :=
  fun v _ ↦ ⟨v, by simp⟩

/-- Positive witness for `PaperLib.SimpleGraph.IsIrredundantSet`: singleton sets are always
irredundant. -/
theorem exists_isIrredundantSet_nontrivial [Nonempty V] (G : SimpleGraph V) :
    ∃ D : Set V, D.Nonempty ∧ IsIrredundantSet G D :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨{v}, Set.singleton_nonempty v, isIrredundantSet_singleton G v⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsIrredundantSet`: no pair in a complete graph is
irredundant. -/
theorem exists_not_isIrredundantSet_top [Nontrivial V] :
    ∃ D : Set V, ¬ IsIrredundantSet (⊤ : SimpleGraph V) D := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨{u, v}, fun h ↦ huv ?_⟩
  exact isIrredundantSet_top_iff.mp h (by simp) (by simp)

end IrredundantSets

/-! ### 3. Upper Irredundance Number and `IR(G)`-Sets -/

section IrNumber

variable {V W : Type*}

/-- The **upper irredundance number** $\mathrm{IR}(G)$ of a simple graph `G`: the supremum of
cardinalities of finite irredundant sets in `G` (attained on finite graphs). -/
noncomputable def irNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, IsIrredundantSet G (S : Set V) ∧ S.card = n}

/-- Definitional expansion of `PaperLib.SimpleGraph.irNumber`. -/
lemma irNumber_def (G : SimpleGraph V) :
    irNumber G = sSup {n | ∃ S : Finset V, IsIrredundantSet G (S : Set V) ∧ S.card = n} := by rfl

/-- The set of cardinalities of irredundant finsets in a finite graph `G` is bounded above. -/
lemma bddAbove_irredundantSet_card [Finite V] (G : SimpleGraph V) :
    BddAbove {n | ∃ S : Finset V, IsIrredundantSet G (S : Set V) ∧ S.card = n} := by
  refine ⟨Nat.card V, ?_⟩
  rintro n ⟨S, -, rfl⟩
  rw [← Set.ncard_coe_finset, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Every finite graph admits an irredundant finset achieving `irNumber G`. -/
theorem exists_isIrredundantSet_finset_card_eq_irNumber [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsIrredundantSet G (S : Set V) ∧ S.card = irNumber G := by
  have hne : {n | ∃ S : Finset V, IsIrredundantSet G (S : Set V) ∧ S.card = n}.Nonempty :=
    ⟨0, ∅, by simp, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_irredundantSet_card G)

/-- Every finite graph admits an irredundant set of cardinality `irNumber G`. -/
theorem exists_isIrredundantSet_ncard_eq_irNumber [Finite V] (G : SimpleGraph V) :
    ∃ D : Set V, IsIrredundantSet G D ∧ D.ncard = irNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isIrredundantSet_finset_card_eq_irNumber G
  exact ⟨(S : Set V), hS, by simpa only [Set.ncard_coe_finset] using hcard⟩

/-- The `Finset.card` of any irredundant finset is at most `irNumber G`. -/
theorem finset_card_le_irNumber [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsIrredundantSet G (S : Set V)) : S.card ≤ irNumber G :=
  le_csSup (bddAbove_irredundantSet_card G) ⟨S, hS, rfl⟩

/-- The `Set.ncard` of any irredundant set in a finite graph is at most `irNumber G`. -/
theorem ncard_le_irNumber [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : IsIrredundantSet G D) : D.ncard ≤ irNumber G := by
  have hfin : D.Finite := Set.toFinite D
  rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
  refine finset_card_le_irNumber ?_
  simpa only [Set.Finite.coe_toFinset] using hD

/-- The independence number is at most the upper irredundance number:
$\alpha(G) \le \mathrm{IR}(G)$. -/
theorem indepNum_le_irNumber [Finite V] (G : SimpleGraph V) : G.indepNum ≤ irNumber G := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact finset_card_le_irNumber (IsIndepSet.isIrredundantSet hS.isIndepSet)

/-- Upper bound `irNumber G ≤ Nat.card V` on finite graphs. -/
theorem irNumber_le_card [Finite V] (G : SimpleGraph V) : irNumber G ≤ Nat.card V := by
  obtain ⟨D, -, hD⟩ := exists_isIrredundantSet_ncard_eq_irNumber G
  rw [← hD, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Every nonempty finite graph has `1 ≤ irNumber G`. -/
theorem one_le_irNumber [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ irNumber G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using ncard_le_irNumber (isIrredundantSet_singleton G v)

/-- `irNumber G = 0` iff the vertex type is empty. -/
theorem irNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) : irNumber G = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun _ ↦ ?_⟩
  · rw [not_isEmpty_iff] at hne
    have := one_le_irNumber G
    omega
  · have hle := irNumber_le_card G
    rw [Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty V›)] at hle
    exact Nat.le_zero.mp hle

/-- The complete graph on any nonempty finite vertex type has upper irredundance number `1`. -/
@[simp]
theorem irNumber_top [Finite V] [Nonempty V] : irNumber (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_irNumber (⊤ : SimpleGraph V))
  obtain ⟨D, hD, hcard⟩ := exists_isIrredundantSet_ncard_eq_irNumber (⊤ : SimpleGraph V)
  rw [← hcard]
  rcases (isIrredundantSet_top_iff.mp hD).eq_empty_or_singleton with rfl | ⟨_, rfl⟩
  · simp
  · simp

/-- The edgeless graph on a finite vertex type has upper irredundance number `Nat.card V`. -/
@[simp]
theorem irNumber_bot [Finite V] : irNumber (⊥ : SimpleGraph V) = Nat.card V := by
  refine le_antisymm (irNumber_le_card (⊥ : SimpleGraph V)) ?_
  simpa using ncard_le_irNumber (isIrredundantSet_bot (Set.univ : Set V))

private lemma irNumber_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : irNumber G ≤ irNumber H := by
  obtain ⟨D, hD, hcard⟩ := exists_isIrredundantSet_ncard_eq_irNumber G
  have hD' : IsIrredundantSet H (e '' D) := (Iso.isIrredundantSet_image_iff e D).mpr hD
  have hnc : (e '' D).ncard = D.ncard := Set.ncard_image_of_injective D e.injective
  exact hcard ▸ hnc ▸ ncard_le_irNumber hD'

/-- Graph isomorphisms preserve the upper irredundance number. -/
theorem Iso.irNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : irNumber G = irNumber H :=
  le_antisymm (irNumber_le_of_iso e) (irNumber_le_of_iso e.symm)

/-- A vertex subset `D` is an **$\mathrm{IR}(G)$-set** if it is irredundant and has
cardinality `irNumber G`. -/
def IsIRSet (G : SimpleGraph V) (D : Set V) : Prop :=
  IsIrredundantSet G D ∧ D.ncard = irNumber G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsIRSet`. -/
lemma isIRSet_def (G : SimpleGraph V) (D : Set V) :
    IsIRSet G D = (IsIrredundantSet G D ∧ D.ncard = irNumber G) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsIRSet`. -/
@[simp, grind =]
lemma isIRSet_iff (G : SimpleGraph V) (D : Set V) :
    IsIRSet G D ↔ IsIrredundantSet G D ∧ D.ncard = irNumber G := Iff.rfl

/-- Every `IR(G)`-set is irredundant in `G`. -/
lemma IsIRSet.isIrredundantSet {G : SimpleGraph V} {D : Set V} (hD : IsIRSet G D) :
    IsIrredundantSet G D := hD.1

/-- Every `IR(G)`-set has cardinality equal to `irNumber G`. -/
lemma IsIRSet.ncard_eq {G : SimpleGraph V} {D : Set V} (hD : IsIRSet G D) :
    D.ncard = irNumber G := hD.2

/-- Every finite graph admits at least one `IR(G)`-set. -/
theorem exists_isIRSet [Finite V] (G : SimpleGraph V) : ∃ D : Set V, IsIRSet G D :=
  exists_isIrredundantSet_ncard_eq_irNumber G

/-- The subtype of `IR(G)`-sets of a finite simple graph `G` is nonempty. -/
instance instNonemptySubtypeIsIRSet [Finite V] (G : SimpleGraph V) :
    Nonempty {D : Set V // IsIRSet G D} :=
  ⟨⟨(exists_isIRSet G).choose, (exists_isIRSet G).choose_spec⟩⟩

/-- Graph isomorphisms preserve and reflect `IR`-sets. -/
theorem Iso.isIRSet_image_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) : IsIRSet H (e '' D) ↔ IsIRSet G D := by
  simp only [isIRSet_iff, Iso.isIrredundantSet_image_iff e,
    Set.ncard_image_of_injective _ e.injective, Iso.irNumber_eq e]

/-- Any irredundant superset of an `IR(G)`-set coincides with it. -/
theorem IsIRSet.eq_of_subset [Finite V] {G : SimpleGraph V} {D D' : Set V}
    (hD : IsIRSet G D) (hsub : D ⊆ D') (hD' : IsIrredundantSet G D') : D = D' :=
  Set.eq_of_subset_of_ncard_le hsub
    ((ncard_le_irNumber hD').trans_eq hD.ncard_eq.symm) (Set.toFinite D')

end IrNumber

/-! ### 4. Irredundance Graphs, Irredundance Trees, and Realizability -/

section IrGraph

variable {V W : Type*}

/-- The **irredundance graph** (`IR`-graph) $G(\mathrm{IR})$ of a simple graph `G`:
its vertices are the `IR(G)`-sets, and two `IR(G)`-sets `X` and `Y` are adjacent iff `Y` is
obtained from `X` by swapping a vertex `u ∈ X` for an adjacent vertex `v ∈ Y \ X`. -/
def irGraph (G : SimpleGraph V) : SimpleGraph {D : Set V // IsIRSet G D} where
  Adj X Y := ∃ u ∈ X.val, ∃ v ∈ Y.val, v ∉ X.val ∧ G.Adj u v ∧ Y.val = insert v (X.val \ {u})
  symm := ⟨by
    rintro X Y ⟨u, hu, v, hv, hvX, huv, hY⟩
    refine ⟨v, hv, u, hu, ?_, huv.symm, ?_⟩
    · rw [hY, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      rintro (rfl | ⟨-, hne⟩)
      · exact huv.ne rfl
      · exact hne rfl
    · ext w
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, ?_⟩
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · refine Or.inr ⟨?_, fun hwv ↦ hvX (hwv ▸ hw)⟩
          rw [hY]
          exact Or.inr ⟨hw, hwu⟩
      · rintro (rfl | ⟨hwY, hwv⟩)
        · exact hu
        · rw [hY, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hwY
          rcases hwY with rfl | ⟨hwX, -⟩
          · exact absurd rfl hwv
          · exact hwX⟩
  loopless := ⟨by
    rintro X ⟨-, -, v, hv, hvX, -⟩
    exact hvX hv⟩

/-- Definitional adjacency characterization of `irGraph G`. -/
@[simp, grind =]
lemma irGraph_adj (G : SimpleGraph V) (X Y : {D : Set V // IsIRSet G D}) :
    (irGraph G).Adj X Y ↔
      ∃ u ∈ X.val, ∃ v ∈ Y.val, v ∉ X.val ∧ G.Adj u v ∧ Y.val = insert v (X.val \ {u}) :=
  Iff.rfl

/-- Symmetric-difference characterization of adjacency in `irGraph G`: `X ~ Y` iff `X \ Y = {u}`
and `Y \ X = {v}` for adjacent vertices `u` and `v`. -/
theorem irGraph_adj_iff_sdiff (G : SimpleGraph V)
    (X Y : {D : Set V // IsIRSet G D}) :
    (irGraph G).Adj X Y ↔ ∃ u v : V, X.val \ Y.val = {u} ∧ Y.val \ X.val = {v} ∧ G.Adj u v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hvX, huv, hY⟩
    refine ⟨u, v, ?_, ?_, huv⟩
    · ext w
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hY, Set.mem_insert_iff, not_or, not_and,
        not_not]
      refine ⟨fun ⟨hwX, hwv, hwu⟩ ↦ hwu hwX, fun hwu ↦ ?_⟩
      subst hwu
      exact ⟨hu, huv.ne, fun _ ↦ rfl⟩
    · ext w
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hY, Set.mem_insert_iff]
      refine ⟨fun ⟨hw, hwX⟩ ↦ hw.elim id fun h ↦ absurd h.1 hwX, fun h ↦ ?_⟩
      subst h
      exact ⟨Or.inl rfl, hvX⟩
  · rintro ⟨u, v, hXY, hYX, huv⟩
    have hu : u ∈ X.val \ Y.val := by rw [hXY]; rfl
    have hv : v ∈ Y.val \ X.val := by rw [hYX]; rfl
    refine ⟨u, hu.1, v, hv.1, hv.2, huv, ?_⟩
    ext w
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hwY ↦ ?_, ?_⟩
    · by_cases hwX : w ∈ X.val
      · right; exact ⟨hwX, fun hwu ↦ hu.2 (hwu ▸ hwY)⟩
      · left; have : w ∈ Y.val \ X.val := ⟨hwY, hwX⟩; rw [hYX] at this; exact this
    · rintro (rfl | ⟨hwX, hwu⟩)
      · exact hv.1
      · by_contra hwY
        have : w ∈ X.val \ Y.val := ⟨hwX, hwY⟩
        rw [hXY] at this
        exact hwu this

/-- Any two adjacent `IR`-sets differ by single-element differences `(X \ Y).ncard = 1`. -/
theorem ncard_sdiff_eq_one_of_irGraph_adj {G : SimpleGraph V}
    {X Y : {D : Set V // IsIRSet G D}} (hadj : (irGraph G).Adj X Y) :
    (X.val \ Y.val).ncard = 1 := by
  obtain ⟨u, _, hXY, -, -⟩ := (irGraph_adj_iff_sdiff G X Y).mp hadj
  rw [hXY, Set.ncard_singleton]

/-- Graph isomorphism induces an isomorphism of irredundance graphs. -/
def Iso.irGraphIso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : irGraph G ≃g irGraph H where
  toFun X := ⟨e '' X.val, (Iso.isIRSet_image_iff e X.val).mpr X.property⟩
  invFun Y := ⟨e.symm '' Y.val, (Iso.isIRSet_image_iff e.symm Y.val).mpr Y.property⟩
  left_inv X := Subtype.ext <| by ext x; simp
  right_inv Y := Subtype.ext <| by ext y; simp
  map_rel_iff' := by
    intro X Y
    refine ⟨?_, ?_⟩
    · rintro ⟨u', hu', v', hv', hv'X, huv', hY'⟩
      rcases hu' with ⟨u, hu, rfl⟩
      rcases hv' with ⟨v, hv, rfl⟩
      refine ⟨u, hu, v, hv, fun hvX ↦ hv'X ⟨v, hvX, rfl⟩, e.map_adj_iff.mp huv', ?_⟩
      apply e.injective.image_injective
      rw [Set.image_insert_eq, Set.image_sdiff e.injective, Set.image_singleton]
      exact hY'
    · rintro ⟨u, hu, v, hv, hvX, huv, hY⟩
      refine ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, ?_, e.map_adj_iff.mpr huv, ?_⟩
      · rintro ⟨w, hwX, hwe⟩
        exact hvX ((e.injective hwe) ▸ hwX)
      · change e '' Y.val = insert (e v) ((e '' X.val) \ {e u})
        rw [hY, Set.image_insert_eq, Set.image_sdiff e.injective, Set.image_singleton]

@[simp]
lemma Iso.irGraphIso_apply_coe [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (X : {D : Set V // IsIRSet G D}) :
    (Iso.irGraphIso e X : Set W) = e '' X.val := by rfl

/-- Underlying vertex set of `(Iso.irGraphIso e).symm Y`. -/
lemma Iso.irGraphIso_symm_apply_coe [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Y : {D : Set W // IsIRSet H D}) :
    ((Iso.irGraphIso e).symm Y : Set V) = e.symm '' Y.val := by rfl

/-- `PaperLib.SimpleGraph.Iso.irGraphIso` maps the identity isomorphism to the identity
isomorphism. -/
@[simp]
lemma Iso.irGraphIso_refl [Finite V] (G : SimpleGraph V) :
    Iso.irGraphIso (_root_.SimpleGraph.Iso.refl (G := G)) = _root_.SimpleGraph.Iso.refl :=
  RelIso.ext fun _ ↦ Subtype.ext (Set.image_id _)

/-- `PaperLib.SimpleGraph.Iso.irGraphIso` commutes with graph isomorphism inversion. -/
@[simp]
lemma Iso.irGraphIso_symm [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (Iso.irGraphIso e).symm = Iso.irGraphIso e.symm :=
  RelIso.ext fun _ ↦ Subtype.ext rfl

/-- `PaperLib.SimpleGraph.Iso.irGraphIso` commutes with graph isomorphism composition. -/
@[simp]
lemma Iso.irGraphIso_trans {U : Type*} [Finite U] [Finite V] [Finite W]
    {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.irGraphIso (e₁.trans e₂) = (Iso.irGraphIso e₁).trans (Iso.irGraphIso e₂) :=
  RelIso.ext fun X ↦ Subtype.ext (Set.image_image e₂ e₁ X.val).symm

/-- A simple graph `G` has an **$\mathrm{IR}$-tree** (written `IsIRTree G`) when
its irredundance graph `irGraph G` is a tree. -/
def IsIRTree (G : SimpleGraph V) : Prop := (irGraph G).IsTree

/-- Definitional expansion of `PaperLib.SimpleGraph.IsIRTree`. -/
lemma isIRTree_def (G : SimpleGraph V) : IsIRTree G = (irGraph G).IsTree := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsIRTree`. -/
@[simp, grind =]
lemma isIRTree_iff (G : SimpleGraph V) : IsIRTree G ↔ (irGraph G).IsTree := Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsIRTree`. -/
theorem Iso.isIRTree_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsIRTree G ↔ IsIRTree H := (Iso.irGraphIso e).isTree_iff

/-- A graph `H` is an **$\mathrm{IR}$-graph** (`IsIRGraph H`) if `H` is isomorphic to
the irredundance graph `irGraph G` of some finite simple graph `G`. -/
def IsIRGraph (H : SimpleGraph W) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (irGraph G ≃g H)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsIRGraph`. -/
lemma isIRGraph_def (H : SimpleGraph W) :
    IsIRGraph H = ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (irGraph G ≃g H) := by rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.IsIRGraph` over arbitrary finite
simple graphs `G`. -/
theorem isIRGraph_iff.{u} {W : Type*} (H : SimpleGraph W) :
    IsIRGraph H ↔ ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), Nonempty (irGraph G ≃g H) := by
  refine ⟨fun ⟨n, G, ⟨e⟩⟩ ↦ ?_, fun ⟨V, _, G, ⟨e⟩⟩ ↦ ?_⟩
  · let φEquiv : Fin n ≃ (Fin n ⊕ ULift.{u} (Fin 0)) :=
      { toFun := Sum.inl
        invFun := Sum.elim id fun x ↦ x.down.elim0
        left_inv := fun _ ↦ rfl
        right_inv := fun | .inl _ => rfl | .inr x => x.down.elim0 }
    let G' : SimpleGraph (Fin n ⊕ ULift.{u} (Fin 0)) := G.comap φEquiv.symm
    have hiso : G ≃g G' :=
      { toEquiv := φEquiv
        map_rel_iff' := fun {a b} ↦ by simp [G'] }
    exact ⟨Fin n ⊕ ULift.{u} (Fin 0), inferInstance, G', ⟨(Iso.irGraphIso hiso).symm.trans e⟩⟩
  · let φ : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let G' : SimpleGraph (Fin (Nat.card V)) := G.comap φ.symm
    have hiso : G ≃g G' :=
      { toEquiv := φ
        map_rel_iff' := fun {a b} ↦ by simp [G'] }
    exact ⟨Nat.card V, G', ⟨(Iso.irGraphIso hiso).symm.trans e⟩⟩

/-- Isomorphic graphs preserve and reflect being an `IR`-graph. -/
theorem Iso.isIRGraph_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    IsIRGraph H₁ ↔ IsIRGraph H₂ := by
  refine ⟨fun ⟨n, G, ⟨φ⟩⟩ ↦ ⟨n, G, ⟨φ.trans e⟩⟩, fun ⟨n, G, ⟨φ⟩⟩ ↦ ⟨n, G, ⟨φ.trans e.symm⟩⟩⟩

/-- Every `IR`-graph has a finite vertex type. -/
theorem IsIRGraph.finite {H : SimpleGraph W} (hH : IsIRGraph H) : Finite W := by
  obtain ⟨_, G, ⟨e⟩⟩ := hH
  exact Finite.of_equiv _ e.toEquiv

/-- Positive `IsIRTree` witness: the complete graph `K_2` has irredundance graph `K_2`, which
is a tree. -/
theorem isIRTree_top_fin_two : IsIRTree (⊤ : SimpleGraph (Fin 2)) := by
  let e : irGraph (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun X ↦
        have hnc : X.val.ncard = 1 := X.property.ncard_eq.trans irNumber_top
        (Set.ncard_eq_one.mp hnc).choose
      invFun := fun v ↦ ⟨{v}, isIrredundantSet_singleton _ v, by simp⟩
      left_inv := fun X ↦ Subtype.ext <| by
        have hnc : X.val.ncard = 1 := X.property.ncard_eq.trans irNumber_top
        exact (Set.ncard_eq_one.mp hnc).choose_spec.symm
      right_inv := fun v ↦ by
        dsimp only
        have hspec := (Set.ncard_eq_one.mp
          (by simp : ({v} : Set (Fin 2)).ncard = 1)).choose_spec
        rw [Set.singleton_eq_singleton_iff] at hspec
        exact hspec.symm
      map_rel_iff' := by
        intro X Y
        have hX : X.val.ncard = 1 := X.property.ncard_eq.trans irNumber_top
        have hY : Y.val.ncard = 1 := Y.property.ncard_eq.trans irNumber_top
        let x := (Set.ncard_eq_one.mp hX).choose
        let y := (Set.ncard_eq_one.mp hY).choose
        have hx : X.val = {x} := (Set.ncard_eq_one.mp hX).choose_spec
        have hy : Y.val = {y} := (Set.ncard_eq_one.mp hY).choose_spec
        change (⊤ : SimpleGraph (Fin 2)).Adj x y ↔ (irGraph (⊤ : SimpleGraph (Fin 2))).Adj X Y
        simp only [top_adj, irGraph_adj_iff_sdiff, hx, hy]
        refine ⟨fun hxy ↦ ⟨x, y, Set.sdiff_singleton_eq_self (by simpa using hxy.symm),
          Set.sdiff_singleton_eq_self (by simpa using hxy), hxy⟩,
          fun ⟨u, _, hXY, _, _⟩ hxeq ↦ ?_⟩
        rw [hxeq, Set.sdiff_self] at hXY
        exact (Set.singleton_nonempty u).ne_empty hXY.symm }
  rw [isIRTree_iff, e.isTree_iff]
  refine ⟨connected_top, fun _ c hc ↦ ?_⟩
  have hlen := hc.support_nodup.length_le_card
  have hthree := hc.three_le_length
  rw [List.length_tail, Walk.length_support, Fintype.card_fin] at hlen
  omega

/-- Negative `IsIRTree` witness: `K_3` has `K_3` as its irredundance graph, which contains a
triangle and is therefore not a tree. -/
theorem not_isIRTree_top_fin_three : ¬ IsIRTree (⊤ : SimpleGraph (Fin 3)) := by
  intro htree
  let X₀ : {D : Set (Fin 3) // IsIRSet (⊤ : SimpleGraph (Fin 3)) D} :=
    ⟨{0}, isIrredundantSet_singleton _ 0, by simp⟩
  let X₁ : {D : Set (Fin 3) // IsIRSet (⊤ : SimpleGraph (Fin 3)) D} :=
    ⟨{1}, isIrredundantSet_singleton _ 1, by simp⟩
  let X₂ : {D : Set (Fin 3) // IsIRSet (⊤ : SimpleGraph (Fin 3)) D} :=
    ⟨{2}, isIrredundantSet_singleton _ 2, by simp⟩
  have h01 : (irGraph (⊤ : SimpleGraph (Fin 3))).Adj X₀ X₁ :=
    ⟨0, rfl, 1, rfl, by simp [X₀], by decide,
      by ext x; simp only [X₁, X₀, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_sdiff]; omega⟩
  have h12 : (irGraph (⊤ : SimpleGraph (Fin 3))).Adj X₁ X₂ :=
    ⟨1, rfl, 2, rfl, by simp [X₁], by decide,
      by ext x; simp only [X₂, X₁, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_sdiff]; omega⟩
  have h20 : (irGraph (⊤ : SimpleGraph (Fin 3))).Adj X₂ X₀ :=
    ⟨2, rfl, 0, rfl, by simp [X₂], by decide,
      by ext x; simp only [X₀, X₂, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_sdiff]; omega⟩
  have hne01 : X₀ ≠ X₁ := fun h ↦ by
    have : (0 : Fin 3) ∈ X₁.val := (congrArg Subtype.val h) ▸ (rfl : (0 : Fin 3) ∈ X₀.val)
    simp [X₁] at this
  have hne12 : X₁ ≠ X₂ := fun h ↦ by
    have : (1 : Fin 3) ∈ X₂.val := (congrArg Subtype.val h) ▸ (rfl : (1 : Fin 3) ∈ X₁.val)
    simp [X₂] at this
  have hne20 : X₂ ≠ X₀ := fun h ↦ by
    have : (2 : Fin 3) ∈ X₀.val := (congrArg Subtype.val h) ▸ (rfl : (2 : Fin 3) ∈ X₂.val)
    simp [X₀] at this
  have hc : (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def, hne01.symm, hne12, hne20]
    · simp [Walk.edges_cons, hne01, hne01.symm, hne12, hne20.symm]
  exact htree.isAcyclic _ hc

end IrGraph

end PaperLib.SimpleGraph
