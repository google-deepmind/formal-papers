module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Partition
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graphical Bell Numbers, 2-Bell Numbers, and Average Color Count

This module establishes the finite-partition (`Finpartition`) equivalence and cardinality API for
`SimpleGraph.Partition`, and defines the graphical Stirling numbers $S(G, k)$, neighbor-filtered
counts $S_{W, i}(G, k)$, the graphical Bell number $\mathcal{B}(G)$, the graphical $2$-Bell
number $\mathcal{T}(G)$, and the rational average color count
$\mathcal{A}(G) := \mathcal{T}(G) / \mathcal{B}(G) \in \mathbb{Q}$, together with isomorphism
invariance, subgraph monotonicity, and the sharp bound $\mathcal{A}(G) \le |V|$.

## Main declarations

* `SimpleGraph.Partition.equivFinpartition`: equivalence between `G.Partition` and independent-set
  `Finpartition (Finset.univ : Finset V)` instances.
* `SimpleGraph.colorPartitionCount`, `SimpleGraph.colorPartitionSubsetCount`: the graphical
  Stirling numbers $S(G, k)$ and neighbor-filtered refinements $S_{W, i}(G, k)$.
* `SimpleGraph.graphicalBell`, `SimpleGraph.graphicalTwoBell`, `SimpleGraph.avgColorCount`:
  $\mathcal{B}(G)$, $\mathcal{T}(G)$, and $\mathcal{A}(G) \in \mathbb{Q}$.
* `SimpleGraph.avgColorCount_le_card`, `SimpleGraph.avgColorCount_eq_card_iff`: upper bound
  $\mathcal{A}(G) \le |V|$ and complete-graph rigidity.

## Source correspondence

* `def:sg_gb_partition_bell`: `SimpleGraph.Partition.equivFinpartition`,
  `SimpleGraph.colorPartitionCount`, `SimpleGraph.colorPartitionSubsetCount`,
  `SimpleGraph.graphicalBell`, `SimpleGraph.graphicalTwoBell`, `SimpleGraph.avgColorCount`,
  `SimpleGraph.graphicalBell_pos`, `SimpleGraph.avgColorCount_le_card`,
  `SimpleGraph.avgColorCount_eq_card_iff`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

private theorem part_nonempty {V : Type*} {G : SimpleGraph V} {P : G.Partition} {s : Set V}
    (hs : s ∈ P.parts) : s.Nonempty :=
  Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)

namespace Partition

section Basic

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- Extensionality for graph partitions: two partitions of `G` with equal `parts` coincide. -/
@[ext]
theorem ext {P Q : G.Partition} (h : P.parts = Q.parts) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- Every vertex belongs to its `partOfVertex`, and any part containing `v` equals
`partOfVertex v`. -/
theorem partOfVertex_eq_of_mem {P : G.Partition} {s : Set V} {v : V}
    (hs : s ∈ P.parts) (hv : v ∈ s) : P.partOfVertex v = s := by
  have hmem := P.mem_partOfVertex v
  by_contra hne
  exact Set.disjoint_left.1
    (P.isPartition.pairwiseDisjoint (P.partOfVertex_mem v) hs hne) hmem hv

/-- Two vertices lie in the same part of `P` iff their `partOfVertex` blocks agree. -/
theorem partOfVertex_eq_iff {P : G.Partition} {u v : V} :
    P.partOfVertex u = P.partOfVertex v ↔ u ∈ P.partOfVertex v :=
  ⟨fun h ↦ h ▸ P.mem_partOfVertex u,
    fun h ↦ P.partOfVertex_eq_of_mem (P.partOfVertex_mem v) h⟩

/-- On a finite vertex type, `G.Partition` is finite. -/
instance instFinite [Finite V] (G : SimpleGraph V) : Finite G.Partition :=
  Finite.of_injective (fun P : G.Partition ↦ P.parts) fun _ _ h ↦ ext h

/-- A partition of a supergraph `H ≥ G` is also a partition of `G`. -/
def ofLe (hGH : G ≤ H) : H.Partition ↪ G.Partition where
  toFun P :=
    { parts := P.parts
      isPartition := P.isPartition
      independent := fun s hs _ hx _ hy hne hadj ↦ P.independent s hs hx hy hne (hGH hadj) }
  inj' _ _ h := ext (congrArg (fun R : G.Partition ↦ R.parts) h)

@[simp]
theorem ofLe_apply_parts (hGH : G ≤ H) (P : H.Partition) :
    (ofLe hGH P).parts = P.parts := rfl

/-- Transport of graph partitions along a graph isomorphism `e : G ≃g G'`. -/
def congr (e : G ≃g G') : G.Partition ≃ G'.Partition where
  toFun P :=
    { parts := (fun s : Set V ↦ e '' s) '' P.parts
      isPartition := by
        refine ⟨fun h0 ↦ ?_, fun w ↦ ?_⟩
        · obtain ⟨s, hs, hemp⟩ := h0
          exact ((part_nonempty hs).image e).ne_empty hemp
        · obtain ⟨s, ⟨hs, hws⟩, huniq⟩ := P.isPartition.2 (e.symm w)
          refine ⟨e '' s, ⟨⟨s, hs, rfl⟩, ⟨e.symm w, hws, e.apply_symm_apply w⟩⟩, ?_⟩
          rintro t ⟨⟨s', hs', rfl⟩, ⟨x, hx, hxw⟩⟩
          have hx' : e.symm w ∈ s' := by rw [← hxw, e.symm_apply_apply]; exact hx
          have hs_eq : s' = s := huniq s' ⟨hs', hx'⟩
          subst hs_eq
          rfl
      independent := by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
        exact P.independent s hs hx hy (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.1 hadj) }
  invFun P :=
    { parts := (fun t : Set W ↦ e.symm '' t) '' P.parts
      isPartition := by
        refine ⟨fun h0 ↦ ?_, fun v ↦ ?_⟩
        · obtain ⟨t, ht, hemp⟩ := h0
          exact ((part_nonempty ht).image e.symm).ne_empty hemp
        · obtain ⟨t, ⟨ht, hvt⟩, huniq⟩ := P.isPartition.2 (e v)
          refine ⟨e.symm '' t, ⟨⟨t, ht, rfl⟩, ⟨e v, hvt, e.symm_apply_apply v⟩⟩, ?_⟩
          rintro s ⟨⟨t', ht', rfl⟩, ⟨y, hy, hyw⟩⟩
          have hy' : e v ∈ t' := by rw [← hyw, e.apply_symm_apply]; exact hy
          have ht_eq : t' = t := huniq t' ⟨ht', hy'⟩
          subst ht_eq
          rfl
      independent := by
        rintro _ ⟨t, ht, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
        exact P.independent t ht hx hy (fun h ↦ hne (congrArg e.symm h))
          (e.symm.map_adj_iff.1 hadj) }
  left_inv P := ext <| Set.ext fun s ↦ by
    simp only [Set.mem_image]
    refine ⟨?_, fun hs ↦ ⟨e '' s, ⟨s, hs, rfl⟩, by ext x; simp⟩⟩
    rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    convert hs' using 1
    ext x
    simp
  right_inv P := ext <| Set.ext fun t ↦ by
    simp only [Set.mem_image]
    refine ⟨?_, fun ht ↦ ⟨e.symm '' t, ⟨t, ht, rfl⟩, by ext y; simp⟩⟩
    rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
    convert ht' using 1
    ext y
    simp

@[simp]
theorem congr_apply_parts (e : G ≃g G') (P : G.Partition) :
    (congr e P).parts = (fun s : Set V ↦ e '' s) '' P.parts := rfl

@[simp]
theorem congr_symm (e : G ≃g G') :
    (congr e).symm = congr e.symm := rfl

/-- Congruence along a graph isomorphism preserves the number of parts of a partition. -/
theorem card_parts_congr (e : G ≃g G') (P : G.Partition) :
    Nat.card (congr e P).parts = Nat.card P.parts := by
  refine Nat.card_congr
    ⟨fun t ↦ ⟨e.symm '' t.val, by
        obtain ⟨s, hs, hst⟩ := t.property
        convert hs using 1
        ext x
        rw [← hst]
        simp⟩,
     fun s ↦ ⟨e '' s.val, ⟨s.val, s.property, rfl⟩⟩,
     fun t ↦ Subtype.ext <| by ext y; simp,
     fun s ↦ Subtype.ext <| by ext x; simp⟩

/-- The parts of `G.selfColoring.toPartition` are precisely the vertex singletons `{v}`. -/
theorem parts_selfColoring (G : SimpleGraph V) :
    G.selfColoring.toPartition.parts = Set.range fun v : V ↦ ({v} : Set V) := by
  ext s
  simp only [Coloring.toPartition, Coloring.colorClasses, Setoid.classes, Set.mem_ofPred_eq,
    Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, Set.ext fun x ↦ ?_⟩
    change G.selfColoring x = G.selfColoring v ↔ x = v
    rfl
  · rintro ⟨v, rfl⟩
    refine ⟨v, Set.ext fun x ↦ ?_⟩
    change x = v ↔ G.selfColoring x = G.selfColoring v
    rfl

/-- The singleton partition `G.selfColoring.toPartition` has `Nat.card V` parts. -/
theorem card_parts_selfColoring (G : SimpleGraph V) :
    Nat.card G.selfColoring.toPartition.parts = Nat.card V := by
  rw [parts_selfColoring]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun v : V ↦ ⟨{v}, v, rfl⟩) ⟨?_, ?_⟩)
  · intro u v h
    exact Set.singleton_injective (congrArg Subtype.val h)
  · rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩

/-- On a finite vertex type, the number of parts in any partition is at most `Nat.card V`. -/
theorem card_parts_le_card [Finite V] (P : G.Partition) :
    Nat.card P.parts ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype P.parts := (Set.toFinite P.parts).fintype
  have hinj : Function.Injective (fun s : P.parts ↦ (part_nonempty s.property).some) := by
    intro s t h
    dsimp only at h
    have hs : (part_nonempty s.property).some ∈ s.val :=
      (part_nonempty s.property).some_mem
    have ht : (part_nonempty t.property).some ∈ t.val :=
      (part_nonempty t.property).some_mem
    by_contra hne
    have hdisj := P.isPartition.pairwiseDisjoint s.property t.property (Subtype.coe_ne_coe.mpr hne)
    exact Set.disjoint_left.1 hdisj hs (h ▸ ht)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ hinj

/-- On a nonempty finite vertex type, every graph partition has at least `1` part. -/
theorem one_le_card_parts [Finite V] [Nonempty V] (P : G.Partition) :
    1 ≤ Nat.card P.parts := by
  classical
  have : Nonempty P.parts := ⟨⟨P.partOfVertex (Classical.arbitrary V),
    P.partOfVertex_mem (Classical.arbitrary V)⟩⟩
  exact Nat.card_pos

/-- A partition `P : G.Partition` with finite vertex set yields a `(Nat.card P.parts)`-coloring. -/
theorem colorable_of_finite [Finite V] (P : G.Partition) : G.Colorable (Nat.card P.parts) := by
  classical
  have : Fintype P.parts := (Set.toFinite P.parts).fintype
  simpa [Nat.card_eq_fintype_card] using P.colorable

/-- Equivalence between `G.Partition` and independent-set `Finpartition`s of `Finset.univ`. -/
noncomputable def equivFinpartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.Partition ≃
      {P : Finpartition (Finset.univ : Finset V) // ∀ s ∈ P.parts, G.IsIndepSet (s : Set V)} where
  toFun P := by
    classical
    refine ⟨{
      parts := ((Set.toFinite P.parts).toFinset).image fun s : Set V ↦ s.toFinset
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro a ha b hb hne
        simp only [Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset] at ha hb
        obtain ⟨sa, hsa, rfl⟩ := ha
        obtain ⟨sb, hsb, rfl⟩ := hb
        have hsne : sa ≠ sb := fun h ↦ hne (by subst h; rfl)
        change Disjoint sa.toFinset sb.toFinset
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Set.mem_toFinset] at hx hx'
        exact Set.disjoint_left.1 (P.isPartition.pairwiseDisjoint hsa hsb hsne) hx hx'
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_image, Set.Finite.mem_toFinset,
          Finset.mem_univ, iff_true]
        refine ⟨(P.partOfVertex x).toFinset, ⟨P.partOfVertex x, P.partOfVertex_mem x, rfl⟩,
          Set.mem_toFinset.2 (P.mem_partOfVertex x)⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, Set.Finite.mem_toFinset, not_exists,
          not_and]
        intro s hs h0
        obtain ⟨x, hx⟩ := part_nonempty hs
        exact Finset.notMem_empty x (h0 ▸ Set.mem_toFinset.2 hx) },
      fun s hs ↦ by
        simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        rw [Set.coe_toFinset]
        exact P.independent t ht⟩
  invFun P :=
    { parts := (fun s : Finset V ↦ (s : Set V)) '' (P.val.parts : Set (Finset V))
      isPartition := by
        refine ⟨fun h0 ↦ ?_, fun v ↦ ?_⟩
        · obtain ⟨s, hs, hemp⟩ := h0
          dsimp only at hemp
          rw [Finset.coe_eq_empty] at hemp
          exact P.val.ne_bot hs hemp
        · refine ⟨(P.val.part v : Set V),
            ⟨⟨P.val.part v, P.val.part_mem.2 (Finset.mem_univ v), rfl⟩,
              P.val.mem_part (Finset.mem_univ v)⟩, ?_⟩
          rintro _ ⟨⟨s, hs, rfl⟩, hv⟩
          exact congrArg (SetLike.coe : Finset V → Set V) (P.val.part_eq_of_mem hs hv).symm
      independent := by
        rintro _ ⟨s, hs, rfl⟩
        exact P.property s hs }
  left_inv P := ext <| Set.ext fun s ↦ by
    classical
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
      convert hs' using 1
      ext x
      simp
    · refine ⟨(Set.toFinite s).toFinset, ⟨s, hs, ?_⟩, ?_⟩
      · ext x; simp
      · ext x; simp
  right_inv P := Subtype.ext <| Finpartition.ext <| Finset.ext fun s ↦ by
    classical
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun hs ↦ ⟨(s : Set V), ⟨s, hs, rfl⟩, by ext x; simp⟩⟩
    rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    convert hs' using 1
    ext x
    simp

/-- Membership characterization of `(equivFinpartition G P).1.parts`. -/
@[simp]
theorem mem_parts_equivFinpartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : G.Partition) (s : Finset V) :
    s ∈ (equivFinpartition G P).val.parts ↔ (s : Set V) ∈ P.parts := by
  classical
  constructor
  · intro hs
    simp only [equivFinpartition, Equiv.coe_fn_mk, Finset.mem_image, Set.Finite.mem_toFinset] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simpa using ht
  · intro hs
    simp only [equivFinpartition, Equiv.coe_fn_mk, Finset.mem_image, Set.Finite.mem_toFinset]
    refine ⟨(s : Set V), hs, ?_⟩
    ext x
    simp

@[simp]
theorem card_parts_equivFinpartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : G.Partition) :
    #(equivFinpartition G P).val.parts = Nat.card P.parts := by
  classical
  have : Fintype P.parts := (Set.toFinite P.parts).fintype
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun s _ ↦ s.val.toFinset) ?_ ?_ ?_
  · intro s _
    rw [mem_parts_equivFinpartition]
    simp
  · intro s₁ _ s₂ _ h
    exact Subtype.ext (by ext x; simpa using Finset.ext_iff.1 h x)
  · intro t ht
    exact ⟨⟨(t : Set V), (mem_parts_equivFinpartition G P t).1 ht⟩, Finset.mem_univ _,
      by ext x; simp⟩

end Basic

end Partition

section Counts

variable {V W : Type*} (G H : SimpleGraph V) {G' : SimpleGraph W}

/-- The graphical Stirling number $S(G, k)$: the number of partitions of $G$ into `k` nonempty
independent sets. -/
@[nolint unusedArguments]
noncomputable def colorPartitionCount [Finite V] (k : ℕ) : ℕ :=
  Nat.card {P : G.Partition // Nat.card P.parts = k}

/-- Definitional unfolding of `SimpleGraph.colorPartitionCount`. -/
theorem colorPartitionCount_def [Finite V] (k : ℕ) :
    G.colorPartitionCount k = Nat.card {P : G.Partition // Nat.card P.parts = k} := rfl

/-- Refined graphical Stirling number $S_{W, i}(G, k)$: the number of `k`-block color partitions of
`G` in which exactly `i` blocks intersect `W : Set V`. -/
@[nolint unusedArguments]
noncomputable def colorPartitionSubsetCount [Finite V] (W : Set V) (i k : ℕ) : ℕ :=
  Nat.card {P : G.Partition //
    Nat.card P.parts = k ∧ Nat.card {s : P.parts // (s.val ∩ W).Nonempty} = i}

/-- Definitional unfolding of `SimpleGraph.colorPartitionSubsetCount`. -/
theorem colorPartitionSubsetCount_def [Finite V] (W : Set V) (i k : ℕ) :
    G.colorPartitionSubsetCount W i k =
      Nat.card {P : G.Partition //
        Nat.card P.parts = k ∧ Nat.card {s : P.parts // (s.val ∩ W).Nonempty} = i} := rfl

/-- The graphical Bell number $\mathcal{B}(G)$: the total number of partitions of $V$ into
nonempty independent sets of $G$. -/
@[nolint unusedArguments]
noncomputable def graphicalBell [Finite V] : ℕ :=
  Nat.card G.Partition

/-- Definitional unfolding of `SimpleGraph.graphicalBell`. -/
theorem graphicalBell_def [Finite V] :
    G.graphicalBell = Nat.card G.Partition := rfl

/-- The graphical $2$-Bell number $\mathcal{T}(G)$: the sum of block counts $|P|$ over all
independent partitions $P$ of $G$. -/
@[nolint unusedArguments]
noncomputable def graphicalTwoBell [Finite V] : ℕ :=
  ∑ᶠ P : G.Partition, Nat.card P.parts

/-- Definitional unfolding of `SimpleGraph.graphicalTwoBell`. -/
theorem graphicalTwoBell_def [Finite V] :
    G.graphicalTwoBell = ∑ᶠ P : G.Partition, Nat.card P.parts := rfl

/-- The average number of colors $\mathcal{A}(G) := \mathcal{T}(G) / \mathcal{B}(G) \in \mathbb{Q}$
in the non-equivalent colorings of `G`. -/
noncomputable def avgColorCount [Finite V] : ℚ :=
  (G.graphicalTwoBell : ℚ) / (G.graphicalBell : ℚ)

/-- Definitional unfolding of `SimpleGraph.avgColorCount`. -/
theorem avgColorCount_def [Finite V] :
    G.avgColorCount = (G.graphicalTwoBell : ℚ) / (G.graphicalBell : ℚ) := rfl

variable {G H}

/-- For `[Fintype V] [DecidableEq V]`, `colorPartitionCount` matches counting independent-set
`Finpartition (Finset.univ : Finset V)` instances by part count. -/
theorem colorPartitionCount_eq_card_finpartition [Fintype V] [DecidableEq V] (k : ℕ) :
    G.colorPartitionCount k =
      Nat.card {P : Finpartition (Finset.univ : Finset V) //
        (∀ s ∈ P.parts, G.IsIndepSet (s : Set V)) ∧ #P.parts = k} := by
  let e := Partition.equivFinpartition G
  rw [colorPartitionCount]
  refine Nat.card_congr
    ⟨fun P ↦ ⟨(e P.val).val, (e P.val).property,
      (Partition.card_parts_equivFinpartition G P.val).trans P.property⟩,
     fun P ↦ ⟨e.symm ⟨P.val, P.property.1⟩, by
       have hc := Partition.card_parts_equivFinpartition G (e.symm ⟨P.val, P.property.1⟩)
       rw [e.apply_symm_apply] at hc
       exact hc.symm.trans P.property.2⟩,
     fun P ↦ Subtype.ext (e.symm_apply_apply P.val),
     fun P ↦ by
       dsimp only
       exact Subtype.ext (congrArg (fun x ↦ x.val) (e.apply_symm_apply ⟨P.val, P.property.1⟩))⟩

/-- For `[Fintype V] [DecidableEq V]`, `colorPartitionSubsetCount` matches counting independent-set
`Finpartition`s by total part count and count of parts meeting `W`. -/
theorem colorPartitionSubsetCount_eq_card_finpartition [Fintype V] [DecidableEq V]
    (W : Finset V) (i k : ℕ) :
    G.colorPartitionSubsetCount (W : Set V) i k =
      Nat.card {P : Finpartition (Finset.univ : Finset V) //
        (∀ s ∈ P.parts, G.IsIndepSet (s : Set V)) ∧ #P.parts = k ∧
          #{s ∈ P.parts | (s ∩ W).Nonempty} = i} := by
  classical
  let e := Partition.equivFinpartition G
  have hintersect (P : G.Partition) :
      Nat.card {s : P.parts // (s.val ∩ (W : Set V)).Nonempty} =
        #{s ∈ (e P).val.parts | (s ∩ W).Nonempty} := by
    have : Fintype P.parts := (Set.toFinite P.parts).fintype
    have : Fintype {s : P.parts // (s.val ∩ (W : Set V)).Nonempty} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun s _ ↦ s.val.val.toFinset) ?_ ?_ ?_
    · intro s _
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · rw [Partition.mem_parts_equivFinpartition]
        simp
      · obtain ⟨x, hxs, hxW⟩ := s.property
        exact ⟨x, Finset.mem_inter.2 ⟨Set.mem_toFinset.2 hxs, hxW⟩⟩
    · intro s₁ _ s₂ _ h
      exact Subtype.ext <| Subtype.ext <| by ext x; simpa using Finset.ext_iff.1 h x
    · intro s hs
      obtain ⟨hs_mem, x, hx⟩ := Finset.mem_filter.1 hs
      rw [Finset.mem_inter] at hx
      refine ⟨⟨⟨(s : Set V), (Partition.mem_parts_equivFinpartition G P s).1 hs_mem⟩,
        ⟨x, hx.1, hx.2⟩⟩, Finset.mem_univ _, ?_⟩
      ext y
      simp
  rw [colorPartitionSubsetCount]
  refine Nat.card_congr
    ⟨fun P ↦ ⟨(e P.val).val, (e P.val).property,
        (Partition.card_parts_equivFinpartition G P.val).trans P.property.1,
        (hintersect P.val).symm.trans P.property.2⟩,
     fun P ↦ ⟨e.symm ⟨P.val, P.property.1⟩, by
       have hc := Partition.card_parts_equivFinpartition G (e.symm ⟨P.val, P.property.1⟩)
       rw [e.apply_symm_apply] at hc
       exact hc.symm.trans P.property.2.1, by
       have hi := hintersect (e.symm ⟨P.val, P.property.1⟩)
       rw [e.apply_symm_apply] at hi
       exact hi.trans P.property.2.2⟩,
     fun P ↦ Subtype.ext (e.symm_apply_apply P.val),
     fun P ↦ by
       dsimp only
       exact Subtype.ext (congrArg (fun x ↦ x.val) (e.apply_symm_apply ⟨P.val, P.property.1⟩))⟩

/-- `colorPartitionCount` vanishes when `k > Nat.card V`. -/
theorem colorPartitionCount_eq_zero_of_lt [Finite V] {k : ℕ} (hk : Nat.card V < k) :
    G.colorPartitionCount k = 0 := by
  rw [colorPartitionCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP⟩ ↦ ?_⟩
  have hle := P.card_parts_le_card
  omega

/-- On a nonempty finite graph, `G.colorPartitionCount 0 = 0`. -/
@[simp]
theorem colorPartitionCount_zero_of_nonempty [Finite V] [Nonempty V] :
    G.colorPartitionCount 0 = 0 := by
  rw [colorPartitionCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP⟩ ↦ ?_⟩
  have hle := P.one_le_card_parts
  omega

/-- `G.colorPartitionCount k = 0` whenever `G` is not `k`-colorable. -/
theorem colorPartitionCount_eq_zero_of_not_colorable [Finite V] {k : ℕ} (hnc : ¬ G.Colorable k) :
    G.colorPartitionCount k = 0 := by
  rw [colorPartitionCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP⟩ ↦ hnc ?_⟩
  exact hP ▸ P.colorable_of_finite

/-- `G.colorPartitionCount k = 0` for `k < G.chromaticNumber`. -/
theorem colorPartitionCount_eq_zero_of_lt_chromaticNumber [Finite V] {k : ℕ}
    (hk : (k : ℕ∞) < G.chromaticNumber) :
    G.colorPartitionCount k = 0 :=
  colorPartitionCount_eq_zero_of_not_colorable fun hc ↦
    not_lt_of_ge hc.chromaticNumber_le hk

/-- Every finite graph has a unique partition into `Nat.card V` independent sets (all
singletons). -/
@[simp]
theorem colorPartitionCount_card_self [Finite V] :
    G.colorPartitionCount (Nat.card V) = 1 := by
  classical
  have huniq : ∀ P : {P : G.Partition // Nat.card P.parts = Nat.card V},
      P = ⟨G.selfColoring.toPartition, Partition.card_parts_selfColoring G⟩ := by
    intro ⟨P, hP⟩
    apply Subtype.ext
    apply Partition.ext
    have : Fintype V := Fintype.ofFinite V
    have : Fintype P.parts := (Set.toFinite P.parts).fintype
    have hinj : Function.Injective (fun s : P.parts ↦ (part_nonempty s.property).some) := by
      intro s t h
      dsimp only at h
      by_contra hne
      have hdisj :=
        P.isPartition.pairwiseDisjoint s.property t.property (Subtype.coe_ne_coe.mpr hne)
      exact Set.disjoint_left.1 hdisj (part_nonempty s.property).some_mem
        (h ▸ (part_nonempty t.property).some_mem)
    have hsurj : Function.Surjective (fun s : P.parts ↦ (part_nonempty s.property).some) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩ |>.2
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hs_single : ∀ s ∈ P.parts, ∃ v : V, s = ({v} : Set V) := fun s hs ↦ by
      refine ⟨(part_nonempty hs).some, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
      · obtain ⟨t, ht⟩ := hsurj x
        have hst : s = t.val := by
          by_contra hne
          exact Set.disjoint_left.1 (P.isPartition.pairwiseDisjoint hs t.property hne) hx
            (ht ▸ (part_nonempty t.property).some_mem)
        simp [← hst, ← ht]
      · rw [Set.mem_singleton_iff.1 hx]
        exact (part_nonempty hs).some_mem
    rw [Partition.parts_selfColoring]
    refine Set.ext fun s ↦ ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := hs_single s hs
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hs_single (P.partOfVertex v) (P.partOfVertex_mem v)
      have hvw : v = w := by simpa [hw] using P.mem_partOfVertex v
      subst hvw
      change ({v} : Set V) ∈ P.parts
      exact hw ▸ P.partOfVertex_mem v
  rw [colorPartitionCount, Nat.card_eq_one_iff_exists]
  exact ⟨⟨G.selfColoring.toPartition, Partition.card_parts_selfColoring G⟩, huniq⟩

/-- `colorPartitionSubsetCount G W i k` vanishes when `i > Nat.card W`. -/
theorem colorPartitionSubsetCount_eq_zero_of_card_lt [Finite V] {W : Set V} {i k : ℕ}
    (hi : Nat.card W < i) :
    G.colorPartitionSubsetCount W i k = 0 := by
  classical
  rw [colorPartitionSubsetCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, _, hP⟩ ↦ ?_⟩
  have : Fintype W := Fintype.ofFinite W
  have : Fintype {s : P.parts // (s.val ∩ W).Nonempty} := Fintype.ofFinite _
  have hinj : Function.Injective
      (fun s : {s : P.parts // (s.val ∩ W).Nonempty} ↦
        (⟨s.property.some, s.property.some_mem.2⟩ : W)) := by
    intro s t h
    have heq : s.property.some = t.property.some := Subtype.mk.inj h
    by_contra hne
    have hdisj := P.isPartition.pairwiseDisjoint s.val.property t.val.property
      (fun hst ↦ hne (Subtype.ext (Subtype.ext hst)))
    exact Set.disjoint_left.1 hdisj s.property.some_mem.1 (heq ▸ t.property.some_mem.1)
  have hle : Nat.card {s : P.parts // (s.val ∩ W).Nonempty} ≤ Nat.card W := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ hinj
  omega

/-- `colorPartitionSubsetCount G W i k` vanishes when `i > k`. -/
theorem colorPartitionSubsetCount_eq_zero_of_lt [Finite V] {W : Set V} {i k : ℕ} (hik : k < i) :
    G.colorPartitionSubsetCount W i k = 0 := by
  classical
  rw [colorPartitionSubsetCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hk, hi⟩ ↦ ?_⟩
  have : Fintype P.parts := (Set.toFinite P.parts).fintype
  have : Fintype {s : P.parts // (s.val ∩ W).Nonempty} := Fintype.ofFinite _
  have hle : Nat.card {s : P.parts // (s.val ∩ W).Nonempty} ≤ Nat.card P.parts := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  omega

/-- Summing $S_{W, i}(G, k)$ over `i ≤ Nat.card W` yields $S(G, k)$. -/
theorem colorPartitionCount_eq_sum_colorPartitionSubsetCount [Finite V] (W : Set V) (k : ℕ) :
    G.colorPartitionCount k =
      ∑ i ∈ Finset.range (Nat.card W + 1), G.colorPartitionSubsetCount W i k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  have : Fintype {P : G.Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  let f : {P : G.Partition // Nat.card P.parts = k} → ℕ := fun P ↦
    Nat.card {s : P.val.parts // (s.val ∩ W).Nonempty}
  have hmaps : ∀ P ∈ (Finset.univ : Finset {P : G.Partition // Nat.card P.parts = k}),
      f P ∈ Finset.range (Nat.card W + 1) := fun P _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have : Fintype {s : P.val.parts // (s.val ∩ W).Nonempty} := Fintype.ofFinite _
    have hinj : Function.Injective
        (fun s : {s : P.val.parts // (s.val ∩ W).Nonempty} ↦ (⟨s.property.some,
          s.property.some_mem.2⟩ : W)) := by
      intro s t h
      by_contra hne
      have hdisj := P.val.isPartition.pairwiseDisjoint s.val.property t.val.property
        (fun hst ↦ hne (Subtype.ext (Subtype.ext hst)))
      exact Set.disjoint_left.1 hdisj s.property.some_mem.1
        ((Subtype.mk.inj h) ▸ t.property.some_mem.1)
    dsimp only [f]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ hinj
  rw [colorPartitionCount, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : Fintype {P : G.Partition //
      Nat.card P.parts = k ∧ Nat.card {s : P.parts // (s.val ∩ W).Nonempty} = i} :=
    Fintype.ofFinite _
  rw [colorPartitionSubsetCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun P _ ↦ ⟨P.val, P.property.1⟩) ?_ ?_ ?_
  · intro P _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, P.property.2⟩
  · intro P₁ _ P₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro P hP
    exact ⟨⟨P.val, P.property, (Finset.mem_filter.1 hP).2⟩, Finset.mem_univ _, rfl⟩

/-- On the empty subset `W = ∅`, only `i = 0` contributes to `colorPartitionSubsetCount`. -/
@[simp]
theorem colorPartitionSubsetCount_empty [Finite V] (i k : ℕ) :
    G.colorPartitionSubsetCount ∅ i k = if i = 0 then G.colorPartitionCount k else 0 := by
  split_ifs with hi
  · subst hi
    simp [colorPartitionSubsetCount, colorPartitionCount]
  · exact G.colorPartitionSubsetCount_eq_zero_of_card_lt (W := ∅) (i := i) (k := k)
      (by simp; omega)

/-- Every finite graph has at least one color partition (`G.selfColoring.toPartition`). -/
theorem graphicalBell_pos [Finite V] : 0 < G.graphicalBell := by
  rw [graphicalBell]
  exact Nat.card_pos

/-- `graphicalBell G ≠ 0` as a simp-friendly corollary of `graphicalBell_pos`. -/
@[simp]
theorem graphicalBell_ne_zero [Finite V] : G.graphicalBell ≠ 0 :=
  G.graphicalBell_pos.ne'

/-- $\mathcal{B}(G) = \sum_{k=0}^{|V|} S(G, k)$. -/
theorem graphicalBell_eq_sum_colorPartitionCount [Finite V] :
    G.graphicalBell = ∑ k ∈ Finset.range (Nat.card V + 1), G.colorPartitionCount k := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  rw [graphicalBell, Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hmaps : ∀ P ∈ (Finset.univ : Finset G.Partition),
      Nat.card P.parts ∈ Finset.range (Nat.card V + 1) := fun P _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : Fintype {P : G.Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  rw [colorPartitionCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun P _ ↦ P.val) (fun P _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
    P.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun P hP ↦
      ⟨⟨P, (Finset.mem_filter.1 hP).2⟩, Finset.mem_univ _, rfl⟩

/-- On a nonempty finite graph, $\mathcal{B}(G) = \sum_{k=1}^{|V|} S(G, k)$. -/
theorem graphicalBell_eq_sum_colorPartitionCount_Icc [Finite V] [Nonempty V] :
    G.graphicalBell = ∑ k ∈ Finset.Icc 1 (Nat.card V), G.colorPartitionCount k := by
  rw [graphicalBell_eq_sum_colorPartitionCount, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
    colorPartitionCount_zero_of_nonempty, zero_add]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

/-- Filtered sum of $S(G, k)$ starting from `G.chromaticNumber`. -/
theorem graphicalBell_eq_sum_colorPartitionCount_chromaticNumber [Finite V] :
    G.graphicalBell =
      ∑ k ∈ (Finset.range (Nat.card V + 1)).filter (fun k : ℕ ↦ G.chromaticNumber ≤ (k : ℕ∞)),
        G.colorPartitionCount k := by
  rw [graphicalBell_eq_sum_colorPartitionCount, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (Nat.card V + 1)) (fun k : ℕ ↦ G.chromaticNumber ≤ (k : ℕ∞))]
  have h0 : ∑ k ∈ (Finset.range (Nat.card V + 1)).filter
      (fun k : ℕ ↦ ¬ G.chromaticNumber ≤ (k : ℕ∞)),
      G.colorPartitionCount k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ G.colorPartitionCount_eq_zero_of_lt_chromaticNumber
      (not_le.1 (Finset.mem_filter.1 hk).2)
  rw [h0, add_zero]

/-- $\mathcal{T}(G) = \sum_{k=0}^{|V|} k\,S(G, k)$. -/
theorem graphicalTwoBell_eq_sum_mul_colorPartitionCount [Finite V] :
    G.graphicalTwoBell = ∑ k ∈ Finset.range (Nat.card V + 1), k * G.colorPartitionCount k := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  rw [graphicalTwoBell, finsum_eq_sum_of_fintype]
  have hmaps : ∀ P ∈ (Finset.univ : Finset G.Partition),
      Nat.card P.parts ∈ Finset.range (Nat.card V + 1) := fun P _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ P ∈ (Finset.univ : Finset G.Partition) with Nat.card P.parts = k,
      Nat.card P.parts =
      ∑ P ∈ (Finset.univ : Finset G.Partition) with Nat.card P.parts = k, k :=
    Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.1 hP).2
  have : Fintype {P : G.Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, colorPartitionCount,
    Nat.card_eq_fintype_card, ← Finset.card_univ]
  congr 1
  symm
  exact Finset.card_bij (fun P _ ↦ P.val) (fun P _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
    P.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun P hP ↦
      ⟨⟨P, (Finset.mem_filter.1 hP).2⟩, Finset.mem_univ _, rfl⟩

/-- On a finite graph, $\mathcal{T}(G) = \sum_{k=1}^{|V|} k\,S(G, k)$. -/
theorem graphicalTwoBell_eq_sum_mul_colorPartitionCount_Icc [Finite V] :
    G.graphicalTwoBell = ∑ k ∈ Finset.Icc 1 (Nat.card V), k * G.colorPartitionCount k := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), zero_mul, zero_add]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

/-- Filtered sum representation of $\mathcal{T}(G)$ starting from `G.chromaticNumber`. -/
theorem graphicalTwoBell_eq_sum_mul_colorPartitionCount_chromaticNumber [Finite V] :
    G.graphicalTwoBell =
      ∑ k ∈ (Finset.range (Nat.card V + 1)).filter (fun k : ℕ ↦ G.chromaticNumber ≤ (k : ℕ∞)),
        k * G.colorPartitionCount k := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (Nat.card V + 1))
      (fun k : ℕ ↦ G.chromaticNumber ≤ (k : ℕ∞))]
  have h0 : ∑ k ∈ (Finset.range (Nat.card V + 1)).filter
      (fun k : ℕ ↦ ¬ G.chromaticNumber ≤ (k : ℕ∞)),
      k * G.colorPartitionCount k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [G.colorPartitionCount_eq_zero_of_lt_chromaticNumber
        (not_le.1 (Finset.mem_filter.1 hk).2), mul_zero]
  rw [h0, add_zero]

/-- On an empty vertex type, $\mathcal{B}(G) = 1$. -/
@[simp]
theorem graphicalBell_of_isEmpty [Finite V] [IsEmpty V] :
    G.graphicalBell = 1 := by
  rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_of_isEmpty, zero_add,
    Finset.sum_range_one]
  simpa using G.colorPartitionCount_card_self

/-- On an empty vertex type, $\mathcal{T}(G) = 0$. -/
@[simp]
theorem graphicalTwoBell_of_isEmpty [Finite V] [IsEmpty V] :
    G.graphicalTwoBell = 0 := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_of_isEmpty, zero_add,
    Finset.sum_range_one, zero_mul]

/-- On an empty vertex type, $\mathcal{A}(G) = 0$. -/
@[simp]
theorem avgColorCount_of_isEmpty [Finite V] [IsEmpty V] :
    G.avgColorCount = 0 := by
  simp [avgColorCount]

/-- On a nonempty finite graph, $\mathcal{T}(G) > 0$. -/
theorem graphicalTwoBell_pos [Finite V] [Nonempty V] : 0 < G.graphicalTwoBell := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  rw [graphicalTwoBell, finsum_eq_sum_of_fintype]
  exact Finset.sum_pos' (fun P _ ↦ Nat.zero_le _)
    ⟨G.selfColoring.toPartition, Finset.mem_univ _,
      (G.selfColoring.toPartition).one_le_card_parts⟩

/-- Unconditionally, $0 \le \mathcal{A}(G)$. -/
theorem avgColorCount_nonneg [Finite V] : 0 ≤ G.avgColorCount := by
  rw [avgColorCount]
  positivity

/-- On a nonempty finite graph, $0 < \mathcal{A}(G)$. -/
theorem avgColorCount_pos [Finite V] [Nonempty V] : 0 < G.avgColorCount := by
  rw [avgColorCount]
  exact div_pos (Nat.cast_pos.2 G.graphicalTwoBell_pos) (Nat.cast_pos.2 G.graphicalBell_pos)

/-- Cross-multiplication criterion for equality of average color counts. -/
theorem avgColorCount_eq_avgColorCount_iff [Finite V] [Finite W] :
    G.avgColorCount = G'.avgColorCount ↔
      G.graphicalTwoBell * G'.graphicalBell = G'.graphicalTwoBell * G.graphicalBell := by
  rw [avgColorCount, avgColorCount,
    div_eq_div_iff (Nat.cast_ne_zero.2 G.graphicalBell_ne_zero)
      (Nat.cast_ne_zero.2 G'.graphicalBell_ne_zero)]
  exact_mod_cast Iff.rfl

/-- Cross-multiplication criterion for strict inequality of average color counts. -/
theorem avgColorCount_lt_avgColorCount_iff [Finite V] [Finite W] :
    G.avgColorCount < G'.avgColorCount ↔
      G.graphicalTwoBell * G'.graphicalBell < G'.graphicalTwoBell * G.graphicalBell := by
  rw [avgColorCount, avgColorCount,
    div_lt_div_iff₀ (Nat.cast_pos.2 G.graphicalBell_pos) (Nat.cast_pos.2 G'.graphicalBell_pos)]
  exact_mod_cast Iff.rfl

/-- Cross-multiplication criterion for weak inequality of average color counts. -/
theorem avgColorCount_le_avgColorCount_iff [Finite V] [Finite W] :
    G.avgColorCount ≤ G'.avgColorCount ↔
      G.graphicalTwoBell * G'.graphicalBell ≤ G'.graphicalTwoBell * G.graphicalBell := by
  rw [avgColorCount, avgColorCount,
    div_le_div_iff₀ (Nat.cast_pos.2 G.graphicalBell_pos) (Nat.cast_pos.2 G'.graphicalBell_pos)]
  exact_mod_cast Iff.rfl

/-- Isomorphism invariance of $S(G, k)$. -/
theorem Iso.colorPartitionCount_eq [Finite V] [Finite W] (e : G ≃g G') (k : ℕ) :
    G.colorPartitionCount k = G'.colorPartitionCount k := by
  rw [colorPartitionCount, colorPartitionCount]
  exact Nat.card_congr
    ⟨fun P ↦ ⟨Partition.congr e P.val, (Partition.card_parts_congr e P.val).trans P.property⟩,
     fun P ↦ ⟨(Partition.congr e).symm P.val, by
       have h := Partition.card_parts_congr e ((Partition.congr e).symm P.val)
       rw [(Partition.congr e).apply_symm_apply] at h
       exact h.symm.trans P.property⟩,
     fun P ↦ Subtype.ext ((Partition.congr e).symm_apply_apply P.val),
     fun P ↦ Subtype.ext ((Partition.congr e).apply_symm_apply P.val)⟩

/-- Isomorphism invariance of $S_{W, i}(G, k)$. -/
theorem Iso.colorPartitionSubsetCount_eq [Finite V] [Finite W] (e : G ≃g G')
    (S : Set V) (i k : ℕ) :
    G.colorPartitionSubsetCount S i k = G'.colorPartitionSubsetCount (e '' S) i k := by
  have himg (P : G.Partition) :
      Nat.card {s : (Partition.congr e P).parts // (s.val ∩ (e '' S)).Nonempty} =
        Nat.card {s : P.parts // (s.val ∩ S).Nonempty} := by
    refine Nat.card_congr
      ⟨fun s ↦ ⟨⟨e.symm '' s.val.val, by
        obtain ⟨t, ht, hts⟩ := s.val.property
        convert ht using 1
        ext x; rw [← hts]; simp⟩, by
        obtain ⟨y, hy1, z, hz, rfl⟩ := s.property
        exact ⟨z, ⟨e z, hy1, e.symm_apply_apply z⟩, hz⟩⟩,
       fun s ↦ ⟨⟨e '' s.val.val, ⟨s.val.val, s.val.property, rfl⟩⟩, by
        obtain ⟨x, hxs, hxS⟩ := s.property
        exact ⟨e x, Set.mem_image_of_mem e hxs, Set.mem_image_of_mem e hxS⟩⟩,
       fun s ↦ Subtype.ext <| Subtype.ext <| by ext x; simp,
       fun s ↦ Subtype.ext <| Subtype.ext <| by ext x; simp⟩
  rw [colorPartitionSubsetCount, colorPartitionSubsetCount]
  refine Nat.card_congr
    ⟨fun P ↦ ⟨Partition.congr e P.val, (Partition.card_parts_congr e P.val).trans P.property.1,
      (himg P.val).trans P.property.2⟩,
     fun P ↦ ⟨Partition.congr e.symm P.val, ?_, ?_⟩,
     fun P ↦ Subtype.ext ((Partition.congr e).symm_apply_apply P.val),
     fun P ↦ Subtype.ext ((Partition.congr e).apply_symm_apply P.val)⟩
  · have h := Partition.card_parts_congr e (Partition.congr e.symm P.val)
    rw [← Partition.congr_symm, (Partition.congr e).apply_symm_apply] at h
    exact h.symm.trans P.property.1
  · have h := himg (Partition.congr e.symm P.val)
    rw [← Partition.congr_symm, (Partition.congr e).apply_symm_apply] at h
    exact h.symm.trans P.property.2

/-- Isomorphism invariance of $\mathcal{B}(G)$. -/
theorem Iso.graphicalBell_eq [Finite V] [Finite W] (e : G ≃g G') :
    G.graphicalBell = G'.graphicalBell :=
  Nat.card_congr (Partition.congr e)

/-- Isomorphism invariance of $\mathcal{T}(G)$. -/
theorem Iso.graphicalTwoBell_eq [Finite V] [Finite W] (e : G ≃g G') :
    G.graphicalTwoBell = G'.graphicalTwoBell := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  have : Fintype G'.Partition := Fintype.ofFinite G'.Partition
  rw [graphicalTwoBell, graphicalTwoBell, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Partition.congr e) _ _ fun P ↦ (Partition.card_parts_congr e P).symm

/-- Isomorphism invariance of $\mathcal{A}(G)$. -/
theorem Iso.avgColorCount_eq [Finite V] [Finite W] (e : G ≃g G') :
    G.avgColorCount = G'.avgColorCount := by
  rw [avgColorCount, avgColorCount, e.graphicalBell_eq, e.graphicalTwoBell_eq]

/-- Adding edges cannot increase $S(G, k)$. -/
theorem colorPartitionCount_le_of_le [Finite V] (hGH : G ≤ H) (k : ℕ) :
    H.colorPartitionCount k ≤ G.colorPartitionCount k := by
  classical
  have : Fintype {P : G.Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  have : Fintype {P : H.Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  rw [colorPartitionCount, colorPartitionCount, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective
    (fun P ↦ ⟨Partition.ofLe hGH P.val, P.property⟩)
    fun _ _ h ↦ Subtype.ext ((Partition.ofLe hGH).injective (Subtype.mk.inj h))

/-- Adding edges cannot increase $\mathcal{B}(G)$. -/
theorem graphicalBell_le_of_le [Finite V] (hGH : G ≤ H) :
    H.graphicalBell ≤ G.graphicalBell := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  have : Fintype H.Partition := Fintype.ofFinite H.Partition
  rw [graphicalBell, graphicalBell, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (Partition.ofLe hGH) (Partition.ofLe hGH).injective

/-- Universal upper bound: $\mathcal{A}(G) \le |V|$ for every finite graph `G`. -/
theorem avgColorCount_le_card [Finite V] :
    G.avgColorCount ≤ (Nat.card V : ℚ) := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  rw [avgColorCount, div_le_iff₀ (Nat.cast_pos.2 G.graphicalBell_pos)]
  norm_cast
  calc
    G.graphicalTwoBell = ∑ P : G.Partition, Nat.card P.parts := by
      rw [graphicalTwoBell, finsum_eq_sum_of_fintype]
    _ ≤ ∑ _P : G.Partition, Nat.card V :=
      Finset.sum_le_sum fun P _ ↦ P.card_parts_le_card
    _ = Nat.card V * G.graphicalBell := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, graphicalBell,
        Nat.card_eq_fintype_card (α := G.Partition), mul_comm]

/-- Rigidity of the upper bound: for a finite graph `G`, $\mathcal{A}(G) = |V|$ iff `G`
is complete (`G = ⊤`). -/
theorem avgColorCount_eq_card_iff [Finite V] :
    G.avgColorCount = (Nat.card V : ℚ) ↔ G = ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.Partition := Fintype.ofFinite G.Partition
  constructor
  · intro heq
    by_contra hne
    obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.1 hne
    let s : Set V := {u, v}
    have hs_indep : G.IsIndepSet s := by
      intro x hx y hy hxy hadj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hnadj hadj
      · exact hnadj hadj.symm
      · exact hxy rfl
    let P₀ : G.Partition :=
      { parts := insert s ((fun w : {w : V // w ∉ s} ↦ ({w.val} : Set V)) '' Set.univ)
        isPartition := by
          refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
          · rcases h0 with hemp | ⟨w, _, hw⟩
            · exact (Set.insert_nonempty u {v}).ne_empty hemp.symm
            · exact (Set.singleton_nonempty w.val).ne_empty hw
          · by_cases hxs : x ∈ s
            · refine ⟨s, ⟨Or.inl rfl, hxs⟩, ?_⟩
              rintro t ⟨(rfl | ⟨w, _, rfl⟩), hxt⟩
              · rfl
              · exact False.elim (w.property (Set.mem_singleton_iff.1 hxt ▸ hxs))
            · refine ⟨{x}, ⟨Or.inr ⟨⟨x, hxs⟩, trivial, rfl⟩, rfl⟩, ?_⟩
              rintro t ⟨(rfl | ⟨w, _, rfl⟩), hxt⟩
              · exact False.elim (hxs hxt)
              · exact congrArg singleton (Set.mem_singleton_iff.1 hxt).symm
        independent := by
          rintro t (rfl | ⟨w, _, rfl⟩)
          · exact hs_indep
          · simp [IsAntichain] }
    have hlt_card : Nat.card P₀.parts < Nat.card V := by
      have : Fintype P₀.parts := (Set.toFinite P₀.parts).fintype
      let pick : P₀.parts → V := fun t ↦
        if t.val = s then u else (part_nonempty t.property).some
      have hinj : Function.Injective pick := by
        intro t₁ t₂ h
        dsimp only [pick] at h
        by_cases h1 : t₁.val = s <;> by_cases h2 : t₂.val = s
        · exact Subtype.ext (h1.trans h2.symm)
        · simp only [h1, ↓reduceIte, h2] at h
          have hmem2 := (part_nonempty t₂.property).some_mem
          exact False.elim (Set.disjoint_left.1
            (P₀.isPartition.pairwiseDisjoint t₁.property t₂.property (by rw [h1]; exact Ne.symm h2))
            (by rw [h1]; exact Or.inl rfl) (h ▸ hmem2))
        · simp only [h1, ↓reduceIte, h2] at h
          have hmem1 := (part_nonempty t₁.property).some_mem
          exact False.elim (Set.disjoint_left.1
            (P₀.isPartition.pairwiseDisjoint t₂.property t₁.property (by rw [h2]; exact Ne.symm h1))
            (by rw [h2]; exact Or.inl rfl) (h.symm ▸ hmem1))
        · simp only [h1, ↓reduceIte, h2] at h
          by_contra hne
          exact Set.disjoint_left.1
            (P₀.isPartition.pairwiseDisjoint t₁.property t₂.property (Subtype.coe_ne_coe.mpr hne))
            (part_nonempty t₁.property).some_mem
            (h ▸ (part_nonempty t₂.property).some_mem)
      have hnotMem : v ∉ Set.range pick := by
        rintro ⟨t, ht⟩
        dsimp only [pick] at ht
        by_cases hts : t.val = s
        · simp only [hts, ↓reduceIte] at ht
          exact huv ht
        · simp only [hts, ↓reduceIte] at ht
          exact Set.disjoint_left.1 (P₀.isPartition.pairwiseDisjoint t.property (Or.inl rfl) hts)
            (ht ▸ (part_nonempty t.property).some_mem) (Or.inr rfl)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem _ hinj hnotMem
    have hlt_two : G.graphicalTwoBell < Nat.card V * G.graphicalBell := by
      rw [graphicalTwoBell, finsum_eq_sum_of_fintype, graphicalBell,
        Nat.card_eq_fintype_card (α := G.Partition), ← Finset.card_univ]
      calc
        ∑ P : G.Partition, Nat.card P.parts
            < ∑ _P : G.Partition, Nat.card V :=
          Finset.sum_lt_sum (fun P _ ↦ P.card_parts_le_card) ⟨P₀, Finset.mem_univ _, hlt_card⟩
        _ = Nat.card V * #(Finset.univ : Finset G.Partition) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [avgColorCount, div_eq_iff (Nat.cast_ne_zero.2 G.graphicalBell_ne_zero)] at heq
    norm_cast at heq
    omega
  · rintro rfl
    have htop_col : ∀ {k : ℕ}, k ≠ Nat.card V → k < Nat.card V + 1 →
        ¬ (⊤ : SimpleGraph V).Colorable k := fun {k} hkv hk hc ↦ by
      have hcard : Nat.card V ≤ k := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_fin k]
        exact Fintype.card_le_of_injective hc.some (Hom.injective_of_top_hom hc.some)
      omega
    have hbell : (⊤ : SimpleGraph V).graphicalBell = 1 := by
      rw [graphicalBell_eq_sum_colorPartitionCount]
      have hsub : ∀ k ∈ Finset.range (Nat.card V + 1),
          (⊤ : SimpleGraph V).colorPartitionCount k = if k = Nat.card V then 1 else 0 := by
        intro k hk
        split_ifs with hkv
        · exact hkv ▸ colorPartitionCount_card_self
        · exact colorPartitionCount_eq_zero_of_not_colorable
            (htop_col hkv (Finset.mem_range.1 hk))
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
      simp
    have htwo : (⊤ : SimpleGraph V).graphicalTwoBell = Nat.card V := by
      rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount]
      have hsub : ∀ k ∈ Finset.range (Nat.card V + 1),
          k * (⊤ : SimpleGraph V).colorPartitionCount k =
            if k = Nat.card V then Nat.card V else 0 := by
        intro k hk
        split_ifs with hkv
        · rw [hkv, colorPartitionCount_card_self, mul_one]
        · rw [colorPartitionCount_eq_zero_of_not_colorable
            (htop_col hkv (Finset.mem_range.1 hk)), mul_zero]
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
      simp
    rw [avgColorCount, hbell, htwo]
    simp

/-- On a finite graph, $\mathcal{A}(G) < |V|$ iff $G \neq \top$. -/
theorem avgColorCount_lt_card_iff [Finite V] :
    G.avgColorCount < (Nat.card V : ℚ) ↔ G ≠ ⊤ := by
  simp [lt_iff_le_and_ne, avgColorCount_le_card, avgColorCount_eq_card_iff]

end Counts

end SimpleGraph
