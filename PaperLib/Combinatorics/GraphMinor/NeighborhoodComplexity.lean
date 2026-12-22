module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.GraphMinor.Contraction
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset

/-!
# Neighborhood Complexity and Clique Counting for Sparse Minor-Closed Graphs

This module develops open neighborhood traces, closed distance-$s$ ball traces, clique-counting
bounds for $d$-degenerate graphs, and unconditional radius-$1$ linear neighborhood complexity for
minor-bounded sparse graphs, all proved strictly under standard Lean axioms:

1. **Open neighborhood traces and closed distance-$s$ ball traces
   (`PaperLib.SimpleGraph.openNeighborTraces`, `PaperLib.SimpleGraph.openNeighborTracesGeTwo`,
   `PaperLib.SimpleGraph.closedBallInterSet`, `PaperLib.SimpleGraph.closedBallTraces`)**:
   external open-neighborhood intersections with a finite vertex subset $A$, traces of cardinality
   at least $2$, closed extended-distance ball intersections $\{a \in A \mid d_G(v, a) \le s\}$
   and their trace family, radius-$0$ and radius-$1$ characterizations, empty-set behavior, and
   graph-isomorphism invariance.
2. **Clique-counting bound for $d$-degenerate graphs
   (`PaperLib.SimpleGraph.card_nonempty_cliques_le_of_isDegeneracyOrdering`,
   `PaperLib.SimpleGraph.card_nonempty_cliques_le_of_isSubgraphDegenerate`)**:
   every finite graph admitting a $d$-degeneracy ordering (equivalently, every finite
   $d$-subgraph-degenerate graph) contains at most $2^d |W|$ nonempty cliques.
3. **Unconditional radius-$1$ linear neighborhood complexity
   (`PaperLib.SimpleGraph.ncard_edgeSet_le_of_minor_edge_bound`,
   `PaperLib.SimpleGraph.isSubgraphDegenerate_two_mul_of_minor_edge_bound`,
   `PaperLib.SimpleGraph.card_openNeighborTracesGeTwo_le_of_minor_edge_bound`,
   `PaperLib.SimpleGraph.card_openNeighborTraces_le_of_minor_edge_bound`)**:
   if every finite minor $H$ of $G$ on $n$ vertices satisfies $|E(H)| \le c n$, then $G$ is
   $(2 c)$-subgraph-degenerate, and every finite vertex subset $A$ admits at most
   $(2 c + 2^{2 c}) |A|$ distinct external open-neighborhood traces of size at least $2$ and at
   most $1 + (1 + 2 c + 2^{2 c}) |A|$ distinct external open-neighborhood traces overall.

## Main definitions

* `PaperLib.SimpleGraph.openNeighborTraces`
* `PaperLib.SimpleGraph.openNeighborTracesGeTwo`
* `PaperLib.SimpleGraph.closedBallInterSet`
* `PaperLib.SimpleGraph.closedBallTraces`

## Main results

* `PaperLib.SimpleGraph.mem_openNeighborTraces_iff`,
  `PaperLib.SimpleGraph.subset_of_mem_openNeighborTraces`,
  `PaperLib.SimpleGraph.mem_openNeighborTracesGeTwo_iff`,
  `PaperLib.SimpleGraph.openNeighborTracesGeTwo_subset_openNeighborTraces`.
* `PaperLib.SimpleGraph.mem_closedBallInterSet_iff`,
  `PaperLib.SimpleGraph.closedBallInterSet_subset`,
  `PaperLib.SimpleGraph.closedBallInterSet_empty`,
  `PaperLib.SimpleGraph.closedBallInterSet_zero_eq`,
  `PaperLib.SimpleGraph.closedBallInterSet_one_eq`,
  `PaperLib.SimpleGraph.mem_closedBallTraces_iff`,
  `PaperLib.SimpleGraph.ncard_closedBallTraces_empty_of_nonempty`,
  `PaperLib.SimpleGraph.Iso.closedBallInterSet_image`,
  `PaperLib.SimpleGraph.Iso.closedBallTraces_image`,
  `PaperLib.SimpleGraph.Iso.ncard_closedBallTraces_eq`.
* `PaperLib.SimpleGraph.card_nonempty_cliques_le_of_isDegeneracyOrdering`,
  `PaperLib.SimpleGraph.card_nonempty_cliques_le_of_isSubgraphDegenerate`.
* `PaperLib.SimpleGraph.ncard_edgeSet_le_of_minor_edge_bound`,
  `PaperLib.SimpleGraph.isSubgraphDegenerate_two_mul_of_minor_edge_bound`,
  `PaperLib.SimpleGraph.card_openNeighborTracesGeTwo_le_of_minor_edge_bound`,
  `PaperLib.SimpleGraph.card_openNeighborTraces_le_of_minor_edge_bound`.

## References

* D. R. Wood, *On the maximum number of cliques in a graph*, Graphs and Combinatorics 23 (2007),
  no. 3, 337--352.
* F. Reidl, F. Sánchez Villaamil, and K. Stavropoulos, *Characterising bounded expansion by
  neighbourhood complexity*, European Journal of Combinatorics 75 (2019), 152--168.
* R. Diestel, *Graph Theory*, 5th edition, Graduate Texts in Mathematics 173, Springer, 2017,
  Chapter 7.
* Nicolas Bousquet, Daniel W. Cranston, *A Linear Kernel for Independent Set Reconfiguration in
  Planar Graphs*, arXiv:2506.03319 (2026) (source licensed under CC BY 4.0).

## Tags

graph minor, neighborhood complexity, clique counting, degeneracy, sparse graphs
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Open Neighborhood Traces and Closed Distance-$s$ Ball Traces -/

section Traces

variable {V W : Type*}

/-- The finset of distinct open-neighborhood traces $N_G(v) \cap A$ realized by external vertices
$v \in V \setminus A$ in a finite simple graph `G`. -/
def openNeighborTraces [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (Finset V) :=
  (Finset.univ \ A).image (fun v ↦ A.filter (G.Adj v))

/-- Membership characterization of `PaperLib.SimpleGraph.openNeighborTraces`. -/
@[grind =]
lemma mem_openNeighborTraces_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A Y : Finset V} :
    Y ∈ openNeighborTraces G A ↔ ∃ v ∉ A, A.filter (G.Adj v) = Y := by
  simp [openNeighborTraces]

/-- Every open-neighborhood trace of `A` is a subset of `A`. -/
theorem subset_of_mem_openNeighborTraces [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A Y : Finset V} (hY : Y ∈ openNeighborTraces G A) : Y ⊆ A := by
  obtain ⟨v, -, rfl⟩ := mem_openNeighborTraces_iff.mp hY
  exact Finset.filter_subset _ A

/-- The finset of distinct external open-neighborhood traces $N_G(v) \cap A$ ($v \notin A$) of
cardinality at least $2$. -/
def openNeighborTracesGeTwo [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (Finset V) :=
  (openNeighborTraces G A).filter (fun Y ↦ 2 ≤ Y.card)

/-- Membership characterization of `PaperLib.SimpleGraph.openNeighborTracesGeTwo`. -/
@[grind =]
lemma mem_openNeighborTracesGeTwo_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A Y : Finset V} :
    Y ∈ openNeighborTracesGeTwo G A ↔ (∃ v ∉ A, A.filter (G.Adj v) = Y) ∧ 2 ≤ Y.card := by
  simp [openNeighborTracesGeTwo, mem_openNeighborTraces_iff]

/-- Traces of cardinality at least $2$ form a sub-family of
`PaperLib.SimpleGraph.openNeighborTraces`. -/
theorem openNeighborTracesGeTwo_subset_openNeighborTraces [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    openNeighborTracesGeTwo G A ⊆ openNeighborTraces G A :=
  Finset.filter_subset _ _

/-- The intersection $B_G^s(v) \cap A := \{a \in A \mid d_G(v, a) \le s\}$ of the closed
extended-distance ball of radius $s$ centered at $v$ with a vertex subset $A \subseteq V$. -/
def closedBallInterSet (G : SimpleGraph V) (s : ℕ) (A : Set V) (v : V) : Set V :=
  {a ∈ A | G.edist v a ≤ s}

/-- Membership characterization of `PaperLib.SimpleGraph.closedBallInterSet`. -/
@[simp, grind =]
lemma mem_closedBallInterSet_iff {G : SimpleGraph V} {s : ℕ} {A : Set V} {v a : V} :
    a ∈ closedBallInterSet G s A v ↔ a ∈ A ∧ G.edist v a ≤ s := Iff.rfl

/-- Every closed ball intersection with `A` is a subset of `A`. -/
theorem closedBallInterSet_subset (G : SimpleGraph V) (s : ℕ) (A : Set V) (v : V) :
    closedBallInterSet G s A v ⊆ A :=
  fun _ ha ↦ ha.1

/-- The closed ball intersection with the empty set is empty. -/
@[simp]
lemma closedBallInterSet_empty (G : SimpleGraph V) (s : ℕ) (v : V) :
    closedBallInterSet G s ∅ v = ∅ := by
  ext a
  simp

/-- At radius $0$, the closed ball intersection with $A$ retains only $v$ if $v \in A$. -/
theorem closedBallInterSet_zero_eq (G : SimpleGraph V) (A : Set V) (v : V) :
    closedBallInterSet G 0 A v = {a ∈ A | a = v} := by
  ext a
  simp only [mem_closedBallInterSet_iff, Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero,
    edist_eq_zero_iff]
  exact and_congr_right fun _ ↦ eq_comm

/-- At radius $1$, the closed ball intersection with $A$ consists of all $a \in A$ equal to or
adjacent to $v$. -/
theorem closedBallInterSet_one_eq (G : SimpleGraph V) (A : Set V) (v : V) :
    closedBallInterSet G 1 A v = {a ∈ A | a = v ∨ G.Adj v a} := by
  ext a
  simp only [mem_closedBallInterSet_iff, Set.mem_ofPred_eq, Nat.cast_one,
    edist_le_one_iff_adj_or_eq, eq_comm, or_comm]

/-- The family $\{B_G^s(v) \cap A \mid v \in V\}$ of all closed distance-$s$ ball traces on
$A \subseteq V$. -/
def closedBallTraces (G : SimpleGraph V) (s : ℕ) (A : Set V) : Set (Set V) :=
  Set.range (closedBallInterSet G s A)

/-- Membership characterization of `PaperLib.SimpleGraph.closedBallTraces`. -/
@[grind =]
lemma mem_closedBallTraces_iff {G : SimpleGraph V} {s : ℕ} {A Y : Set V} :
    Y ∈ closedBallTraces G s A ↔ ∃ v : V, closedBallInterSet G s A v = Y := Iff.rfl

/-- On any nonempty vertex type, the empty target set realizes exactly one closed ball trace
(namely `∅`). -/
theorem ncard_closedBallTraces_empty_of_nonempty [Nonempty V] (G : SimpleGraph V) (s : ℕ) :
    (closedBallTraces G s ∅).ncard = 1 := by
  have hEq : closedBallTraces G s ∅ = {∅} := by
    ext Y
    simp only [mem_closedBallTraces_iff, closedBallInterSet_empty, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Classical.arbitrary V, h.symm⟩⟩
  rw [hEq, Set.ncard_singleton]

/-- Graph isomorphisms transport closed distance-$s$ ball intersections. -/
theorem Iso.closedBallInterSet_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : ℕ) (A : Set V) (v : V) :
    e '' closedBallInterSet G s A v = closedBallInterSet H s (e '' A) (e v) := by
  ext b
  simp only [Set.mem_image, mem_closedBallInterSet_iff]
  constructor
  · rintro ⟨a, ⟨haA, hdist⟩, rfl⟩
    exact ⟨⟨a, haA, rfl⟩, by rwa [e.edist_eq]⟩
  · rintro ⟨⟨a, haA, rfl⟩, hdist⟩
    exact ⟨a, ⟨haA, by rwa [e.edist_eq] at hdist⟩, rfl⟩

/-- Graph isomorphisms transport the family of closed distance-$s$ ball traces via direct image. -/
theorem Iso.closedBallTraces_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : ℕ) (A : Set V) :
    closedBallTraces H s (e '' A) = (fun S : Set V ↦ e '' S) '' closedBallTraces G s A := by
  ext T
  simp only [mem_closedBallTraces_iff, Set.mem_image]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨closedBallInterSet G s A (e.symm w), ⟨e.symm w, rfl⟩, ?_⟩
    rw [Iso.closedBallInterSet_image e, e.apply_symm_apply]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, (Iso.closedBallInterSet_image e s A v).symm⟩

/-- Graph isomorphisms preserve the cardinality of `PaperLib.SimpleGraph.closedBallTraces`. -/
theorem Iso.ncard_closedBallTraces_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : ℕ) (A : Set V) :
    (closedBallTraces H s (e '' A)).ncard = (closedBallTraces G s A).ncard := by
  rw [Iso.closedBallTraces_image e, Set.ncard_image_of_injective _ e.injective.image_injective]

end Traces

/-! ### 2. Clique-Counting Bound for $d$-Degenerate Graphs -/

section DegenerateCliques

variable {W : Type*}

/-- Every finite simple graph admitting a $d$-degeneracy ordering has at most $2^d |W|$ nonempty
cliques. -/
theorem card_nonempty_cliques_le_of_isDegeneracyOrdering [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d n : ℕ} {ord : Fin n ≃ W}
    (hord : H.IsDegeneracyOrdering d ord) :
    (Finset.univ.filter fun Y : Finset W ↦ Y.Nonempty ∧ H.IsClique (Y : Set W)).card ≤
      2 ^ d * Fintype.card W := by
  let 𝒞 : Finset (Finset W) :=
    Finset.univ.filter fun Y : Finset W ↦ Y.Nonempty ∧ H.IsClique (Y : Set W)
  change 𝒞.card ≤ 2 ^ d * Fintype.card W
  by_cases hne : 𝒞.Nonempty
  · obtain ⟨Y₀, hY₀⟩ := hne
    obtain ⟨w₀, -⟩ := (Finset.mem_filter.mp hY₀).2.1
    let i₀ : Fin n := ord.symm w₀
    let T : Finset (Σ _ : Fin n, Finset (Fin n)) :=
      Finset.univ.sigma fun i : Fin n ↦ (H.earlierNeighborFinset ord i).powerset
    let f : Finset W → Σ _ : Fin n, Finset (Fin n) := fun Y ↦
      if h : (Y.image ord.symm).Nonempty then
        let i := (Y.image ord.symm).max' h
        ⟨i, (Y.image ord.symm).erase i⟩
      else ⟨i₀, ∅⟩
    have hf_mem : ∀ Y ∈ 𝒞, f Y ∈ T := by
      intro Y hY
      have hYne : Y.Nonempty := (Finset.mem_filter.mp hY).2.1
      have hYcl : H.IsClique (Y : Set W) := (Finset.mem_filter.mp hY).2.2
      have hSne : (Y.image ord.symm).Nonempty := hYne.image ord.symm
      simp only [f, hSne, ↓reduceDIte, T, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      intro j hj
      have hne_ij : j ≠ (Y.image ord.symm).max' hSne := (Finset.mem_erase.mp hj).1
      have hj_img : j ∈ Y.image ord.symm := (Finset.mem_erase.mp hj).2
      have hi_img : (Y.image ord.symm).max' hSne ∈ Y.image ord.symm := Finset.max'_mem _ hSne
      have hjlt : j < (Y.image ord.symm).max' hSne :=
        lt_of_le_of_ne (Finset.le_max' _ j hj_img) hne_ij
      have hj_mem : ord j ∈ Y := by
        obtain ⟨u, hu, hju⟩ := Finset.mem_image.mp hj_img
        rwa [← hju, ord.apply_symm_apply]
      have hi_mem : ord ((Y.image ord.symm).max' hSne) ∈ Y := by
        obtain ⟨u, hu, hiu⟩ := Finset.mem_image.mp hi_img
        rwa [← hiu, ord.apply_symm_apply]
      exact mem_earlierNeighborFinset.mpr
        ⟨hjlt, hYcl hj_mem hi_mem (ord.injective.ne hne_ij)⟩
    have hf_inj : Set.InjOn f (𝒞 : Set (Finset W)) := by
      intro Y₁ hY₁ Y₂ hY₂ hEq
      have hS₁ : (Y₁.image ord.symm).Nonempty := (Finset.mem_filter.mp hY₁).2.1.image ord.symm
      have hS₂ : (Y₂.image ord.symm).Nonempty := (Finset.mem_filter.mp hY₂).2.1.image ord.symm
      simp only [f, hS₁, hS₂, ↓reduceDIte, Sigma.mk.inj_iff] at hEq
      obtain ⟨hmax, herase⟩ := hEq
      have herase' :
          (Y₁.image ord.symm).erase ((Y₁.image ord.symm).max' hS₁) =
            (Y₂.image ord.symm).erase ((Y₂.image ord.symm).max' hS₂) := eq_of_heq herase
      have hImgEq : Y₁.image ord.symm = Y₂.image ord.symm := by
        rw [← Finset.insert_erase (Finset.max'_mem _ hS₁),
          ← Finset.insert_erase (Finset.max'_mem _ hS₂), herase', hmax]
      ext w
      have hw := Finset.ext_iff.mp hImgEq (ord.symm w)
      simpa only [Finset.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right] using hw
    have hcard_le : 𝒞.card ≤ T.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hdeg := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord
    have hcard_W : n = Fintype.card W := by
      simpa [Fintype.card_fin] using Fintype.card_congr ord
    calc 𝒞.card
        ≤ T.card := hcard_le
      _ = ∑ i : Fin n, 2 ^ #(H.earlierNeighborFinset ord i) := by
            simp [T, Finset.card_sigma, Finset.card_powerset]
      _ ≤ ∑ _ : Fin n, 2 ^ d :=
            Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by omega) (hdeg i)
      _ = n * 2 ^ d := by simp
      _ = 2 ^ d * Fintype.card W := by rw [hcard_W, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Every finite $d$-subgraph-degenerate simple graph has at most $2^d |W|$ nonempty cliques. -/
theorem card_nonempty_cliques_le_of_isSubgraphDegenerate [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ} (h : H.IsSubgraphDegenerate d) :
    (Finset.univ.filter fun Y : Finset W ↦ Y.Nonempty ∧ H.IsClique (Y : Set W)).card ≤
      2 ^ d * Fintype.card W := by
  obtain ⟨ord, hord⟩ := h.isDegenerate
  exact card_nonempty_cliques_le_of_isDegeneracyOrdering hord

end DegenerateCliques

/-! ### 3. Radius-$1$ Linear Neighborhood Complexity for Minor-Bounded Sparse Graphs -/

section RadiusOneNeighborhoodComplexity

variable {V W : Type*}

/-- Transfer of a minor edge-density bound from `Fin n` to arbitrary finite vertex types. -/
theorem ncard_edgeSet_le_of_minor_edge_bound [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {c : ℕ} (hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G → F.edgeSet.ncard ≤ c * n)
    (hHG : IsMinor H G) :
    H.edgeSet.ncard ≤ c * Nat.card W := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let φ : H ≃g H.map e := Iso.map e H
  have hminor : IsMinor (H.map e) G := φ.isMinor_congr_left.mp hHG
  have himg : Sym2.map e '' H.edgeSet = (H.map e).edgeSet := by
    ext f
    induction f with
    | mk x y =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨g, hg, hEq⟩
        induction g with
        | mk u v =>
          rw [Sym2.map_mk, Sym2.eq_iff] at hEq
          have huv : H.Adj u v := hg
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e.injective.ne huv.ne, u, v, huv, rfl, rfl⟩
          · exact ⟨e.injective.ne huv.ne', v, u, huv.symm, rfl, rfl⟩
      · rintro ⟨-, u, v, huv, rfl, rfl⟩
        exact ⟨s(u, v), huv, Sym2.map_mk e u v⟩
  rw [← Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective e.injective), himg]
  exact hc (H.map e) hminor

/-- If every finite minor $F$ of $G$ on $n$ vertices has at most $c n$ edges, then $G$ is
$(2 c)$-subgraph-degenerate. -/
theorem isSubgraphDegenerate_two_mul_of_minor_edge_bound {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G → F.edgeSet.ncard ≤ c * n) :
    G.IsSubgraphDegenerate (2 * c) := by
  intro S hSfin hSne
  classical
  have : Fintype S := hSfin.fintype
  have hSpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hSne.to_subtype
  let HS : SimpleGraph S := G.induce S
  have hedge : HS.edgeSet.ncard ≤ c * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card]
    exact ncard_edgeSet_le_of_minor_edge_bound hc (isMinor_induce G S)
  have hsum : ∑ v : S, HS.degree v ≤ (2 * c) * Fintype.card S := by
    rw [HS.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]
    calc 2 * HS.edgeSet.ncard
        ≤ 2 * (c * Fintype.card S) := Nat.mul_le_mul_left 2 hedge
      _ = (2 * c) * Fintype.card S := by rw [Nat.mul_assoc]
  have hex : ∃ v : S, HS.degree v ≤ 2 * c := by
    by_contra! hall
    have hgt : (2 * c + 1) * Fintype.card S ≤ ∑ v : S, HS.degree v := by
      calc (2 * c + 1) * Fintype.card S
          = ∑ _ : S, (2 * c + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ v : S, HS.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    have hstrict : (2 * c) * Fintype.card S < (2 * c + 1) * Fintype.card S := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_add_of_pos_right hSpos
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v.val, v.property, ?_⟩
  have hnbr : Subtype.val '' HS.neighborSet v = {w ∈ S | G.Adj v.val w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← hnbr, Set.ncard_image_of_injective _ Subtype.val_injective, ncard_neighborSet]
  exact hv

/-- Auxiliary bound for external neighborhood traces of cardinality at least `c + 1`. -/
private lemma card_high_traces_le {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G → F.edgeSet.ncard ≤ c * n)
    {A : Finset V} {ℱhi : Finset (Finset V)} {w : Finset V → V}
    (hsub : ∀ Y ∈ ℱhi, Y ⊆ A) (hcard : ∀ Y ∈ ℱhi, c + 1 ≤ Y.card)
    (hnotA : ∀ Y ∈ ℱhi, w Y ∉ A) (hadj : ∀ Y ∈ ℱhi, ∀ a ∈ Y, G.Adj (w Y) a)
    (hinj : Set.InjOn w (ℱhi : Set (Finset V))) :
    ℱhi.card ≤ c * A.card := by
  classical
  let Whi : Finset V := ℱhi.image w
  have hdisj : Disjoint A Whi := by
    rw [Finset.disjoint_right]
    intro v hv
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hv
    exact hnotA Y hY
  have hWhi_card : Whi.card = ℱhi.card := Finset.card_image_of_injOn hinj
  let S : Finset V := A ∪ Whi
  have hS_card : S.card = A.card + ℱhi.card := by
    rw [Finset.card_union_of_disjoint hdisj, hWhi_card]
  let HS : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hHS_edge : HS.edgeSet.ncard ≤ c * (A.card + ℱhi.card) := by
    rw [← hS_card, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact ncard_edgeSet_le_of_minor_edge_bound hc (isMinor_induce G (S : Set V))
  let Ehi : Finset (Σ _ : Finset V, V) := ℱhi.sigma fun Y ↦ Y
  have hEhi_lb : (c + 1) * ℱhi.card ≤ Ehi.card := by
    rw [Finset.card_sigma]
    calc (c + 1) * ℱhi.card
        = ∑ _ ∈ ℱhi, (c + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ Y ∈ ℱhi, Y.card := Finset.sum_le_sum fun Y hY ↦ hcard Y hY
  have hEhi_ub : Ehi.card ≤ HS.edgeFinset.card := by
    let g : {p : Σ _ : Finset V, V // p ∈ Ehi} → Sym2 (S : Set V) := fun x ↦
      s(⟨w x.val.1, Finset.mem_union_right A (Finset.mem_image_of_mem w
          (Finset.mem_sigma.mp x.property).1)⟩,
        ⟨x.val.2, Finset.mem_union_left Whi
          (hsub x.val.1 (Finset.mem_sigma.mp x.property).1 (Finset.mem_sigma.mp x.property).2)⟩)
    have hcard_att : Ehi.card = (Finset.univ : Finset {p // p ∈ Ehi}).card := by
      simp
    rw [hcard_att]
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x _
      obtain ⟨hY, ha⟩ := Finset.mem_sigma.mp x.property
      rw [Finset.mem_coe, mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hadj x.val.1 hY x.val.2 ha
    · intro x₁ _ x₂ _ hEq
      obtain ⟨hY₁, ha₁⟩ := Finset.mem_sigma.mp x₁.property
      obtain ⟨hY₂, ha₂⟩ := Finset.mem_sigma.mp x₂.property
      rcases Sym2.eq_iff.mp hEq with ⟨hw, ha⟩ | ⟨hwa, _⟩
      · have hw' : w x₁.val.1 = w x₂.val.1 := congrArg Subtype.val hw
        have ha' : x₁.val.2 = x₂.val.2 := congrArg Subtype.val ha
        have hYeq : x₁.val.1 = x₂.val.1 := hinj hY₁ hY₂ hw'
        exact Subtype.ext (Sigma.ext hYeq (heq_of_eq ha'))
      · have hwa' : w x₁.val.1 = x₂.val.2 := congrArg Subtype.val hwa
        exact False.elim (hnotA x₁.val.1 hY₁ (hwa' ▸ hsub x₂.val.1 hY₂ ha₂))
  have hncard_eq : HS.edgeFinset.card = HS.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hchain : (c + 1) * ℱhi.card ≤ c * (A.card + ℱhi.card) :=
    hEhi_lb.trans (hEhi_ub.trans (hncard_eq ▸ hHS_edge))
  have hmul : c * ℱhi.card + ℱhi.card ≤ c * A.card + c * ℱhi.card := by
    simpa [Nat.add_mul, Nat.mul_add, Nat.one_mul] using hchain
  omega

/-- Auxiliary matching predicate used to construct an auxiliary minor on `A` from low-cardinality
external neighborhood traces. -/
private def IsTraceMatching (A : Finset V) (ℱlo : Finset (Finset V))
    (M : Finset (Sym2 (A : Set V) × Finset V)) : Prop :=
  (∀ p ∈ M, ¬ p.1.IsDiag ∧ p.2 ∈ ℱlo ∧ ∀ a : (A : Set V), a ∈ p.1 → a.val ∈ p.2) ∧
    (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧
    (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)

/-- The simple graph on `A` whose edges are the first projections of pairs in a trace matching. -/
private def traceMatchingGraph {A : Finset V} {ℱlo : Finset (Finset V)}
    {M : Finset (Sym2 (A : Set V) × Finset V)} (hM : IsTraceMatching A ℱlo M) :
    SimpleGraph (A : Set V) where
  Adj a b := ∃ Y, (s(a, b), Y) ∈ M
  symm := ⟨fun _ _ ⟨Y, hY⟩ ↦ ⟨Y, Sym2.eq_swap ▸ hY⟩⟩
  loopless := ⟨fun _ ⟨_, hY⟩ ↦ (hM.1 _ hY).1 rfl⟩

/-- Every graph formed from a valid trace matching on `A` is a minor of `G`, via star-shaped
branch sets centered at vertices of `A` and augmented with witnesses `w Y` for oriented edges. -/
private lemma isMinor_traceMatchingGraph {G : SimpleGraph V} {A : Finset V}
    {ℱlo : Finset (Finset V)} {M : Finset (Sym2 (A : Set V) × Finset V)}
    {w : Finset V → V} (hM : IsTraceMatching A ℱlo M)
    (hnotA : ∀ Y ∈ ℱlo, w Y ∉ A) (hadj : ∀ Y ∈ ℱlo, ∀ a ∈ Y, G.Adj (w Y) a)
    (hinj : Set.InjOn w (ℱlo : Set (Finset V))) :
    IsMinor (traceMatchingGraph hM) G := by
  let H := traceMatchingGraph hM
  let B : ↥(A : Set V) → Set V := fun a ↦
    ({a.val} : Set V) ∪ {v : V | ∃ e Y, (e, Y) ∈ M ∧ e.out.1 = a ∧ v = w Y}
  refine (isMinor_iff H G).mpr ⟨B, (isMinorModel_iff H G B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun a ↦ ⟨a.val, Or.inl rfl⟩
  · intro a
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨a.val, Or.inl rfl⟩⟩⟩
    have hreach_center : ∀ z : B a, (G.induce (B a)).Reachable ⟨a.val, Or.inl rfl⟩ z := by
      rintro ⟨z, rfl | ⟨e, Y, heY, hout, rfl⟩⟩
      · exact .refl _
      · have hae : a ∈ e :=
          hout ▸ Eq.mp (congrArg (e.out.1 ∈ ·) (Quot.out_eq e)) (Sym2.mem_mk_left _ _)
        have haY : a.val ∈ Y := (hM.1 _ heY).2.2 a hae
        have hYlo : Y ∈ ℱlo := (hM.1 _ heY).2.1
        exact Adj.reachable (hadj Y hYlo a.val haY).symm
    exact (hreach_center x).symm.trans (hreach_center y)
  · intro a b hab
    rw [Set.disjoint_left]
    rintro x (rfl | ⟨e₁, Y₁, heY₁, hout₁, rfl⟩) (hxb | ⟨e₂, Y₂, heY₂, hout₂, hEq⟩)
    · exact hab (Subtype.ext hxb)
    · exact hnotA Y₂ (hM.1 _ heY₂).2.1 (hEq ▸ a.property)
    · exact hnotA Y₁ (hM.1 _ heY₁).2.1 (hxb ▸ b.property)
    · have hYeq : Y₁ = Y₂ := hinj (hM.1 _ heY₁).2.1 (hM.1 _ heY₂).2.1 hEq
      have hpeq : (e₁, Y₁) = (e₂, Y₂) := hM.2.2 _ heY₁ _ heY₂ hYeq
      have heeq : e₁ = e₂ := congrArg Prod.fst hpeq
      exact hab (hout₁.symm.trans ((congrArg (fun e : Sym2 (A : Set V) ↦ e.out.1) heeq).trans
        hout₂))
  · intro a b ⟨Y, heY⟩
    have hYlo : Y ∈ ℱlo := (hM.1 _ heY).2.1
    have hpair : s(s(a, b).out.1, s(a, b).out.2) = s(a, b) := Quot.out_eq s(a, b)
    rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hbY : b.val ∈ Y := (hM.1 _ heY).2.2 b (Sym2.mem_mk_right a b)
      exact ⟨w Y, Or.inr ⟨s(a, b), Y, heY, h1, rfl⟩, b.val, Or.inl rfl, hadj Y hYlo b.val hbY⟩
    · have haY : a.val ∈ Y := (hM.1 _ heY).2.2 a (Sym2.mem_mk_left a b)
      exact ⟨a.val, Or.inl rfl, w Y, Or.inr ⟨s(a, b), Y, heY, h1, rfl⟩,
        (hadj Y hYlo a.val haY).symm⟩

/-- Auxiliary bound for external neighborhood traces of cardinality between `2` and `c`. -/
private lemma card_low_traces_le {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G → F.edgeSet.ncard ≤ c * n)
    {A : Finset V} {ℱlo : Finset (Finset V)} {w : Finset V → V}
    (hsub : ∀ Y ∈ ℱlo, Y ⊆ A) (hge2 : ∀ Y ∈ ℱlo, 2 ≤ Y.card)
    (hnotA : ∀ Y ∈ ℱlo, w Y ∉ A) (hadj : ∀ Y ∈ ℱlo, ∀ a ∈ Y, G.Adj (w Y) a)
    (hinj : Set.InjOn w (ℱlo : Set (Finset V))) :
    ℱlo.card ≤ (c + 2 ^ (2 * c)) * A.card := by
  classical
  let Valid : Finset (Finset (Sym2 (A : Set V) × Finset V)) :=
    (Finset.univ ×ˢ ℱlo).powerset.filter (IsTraceMatching A ℱlo)
  have hEmpty_mem : (∅ : Finset (Sym2 (A : Set V) × Finset V)) ∈ Valid := by
    simp [Valid, IsTraceMatching]
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Valid Finset.card ⟨∅, hEmpty_mem⟩
  have hM : IsTraceMatching A ℱlo M := (Finset.mem_filter.mp hM_mem).2
  let H : SimpleGraph (A : Set V) := traceMatchingGraph hM
  have hH_minor : IsMinor H G := isMinor_traceMatchingGraph hM hnotA hadj hinj
  have hEdgeEq : H.edgeSet = ((M.image Prod.fst : Finset (Sym2 (A : Set V))) : Set _) := by
    ext e
    induction e with
    | mk a b =>
      simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_image, Prod.exists]
      exact ⟨fun ⟨Y, hY⟩ ↦ ⟨s(a, b), Y, hY, rfl⟩, fun ⟨_, Y, hY, hEq⟩ ↦ ⟨Y, hEq ▸ hY⟩⟩
  have hM_card_eq_edges : M.card = H.edgeSet.ncard := by
    rw [hEdgeEq, Set.ncard_coe_finset]
    exact (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ hM.2.1 p₁ hp₁ p₂ hp₂ hEq).symm
  have hM_le : M.card ≤ c * A.card := by
    rw [hM_card_eq_edges]
    simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset] using
      ncard_edgeSet_le_of_minor_edge_bound hc hH_minor
  have hH_degen : H.IsSubgraphDegenerate (2 * c) :=
    isSubgraphDegenerate_two_mul_of_minor_edge_bound fun F hFH ↦ hc F (hFH.trans hH_minor)
  let matched : Finset (Finset V) := M.image Prod.snd
  have hmatched_sub : matched ⊆ ℱlo := by
    intro Y hY
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hY
    exact (hM.1 p hp).2.1
  have hmatched_card : matched.card = M.card :=
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ hM.2.2 p₁ hp₁ p₂ hp₂ hEq
  let unmatched : Finset (Finset V) := ℱlo \ matched
  let lift : Finset V → Finset (A : Set V) :=
    fun Y ↦ Finset.univ.filter fun a : (A : Set V) ↦ a.val ∈ Y
  have hlift_inj : Set.InjOn lift (unmatched : Set (Finset V)) := by
    intro Y₁ hY₁ Y₂ hY₂ hEq
    have hY₁sub : Y₁ ⊆ A := hsub Y₁ (Finset.mem_sdiff.mp hY₁).1
    have hY₂sub : Y₂ ⊆ A := hsub Y₂ (Finset.mem_sdiff.mp hY₂).1
    ext x
    constructor
    · intro hx
      have hmem : (⟨x, hY₁sub hx⟩ : (A : Set V)) ∈ lift Y₁ := by simp [lift, hx]
      rw [hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hx
      have hmem : (⟨x, hY₂sub hx⟩ : (A : Set V)) ∈ lift Y₂ := by simp [lift, hx]
      rw [← hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2
  have hlift_clique : ∀ Y ∈ unmatched,
      lift Y ∈ Finset.univ.filter fun Z : Finset (A : Set V) ↦
        Z.Nonempty ∧ H.IsClique (Z : Set (A : Set V)) := by
    intro Y hY
    obtain ⟨hYlo, hYnot⟩ := Finset.mem_sdiff.mp hY
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hYpos : 0 < Y.card := by
        have := hge2 Y hYlo
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hYpos
      exact ⟨⟨x, hsub Y hYlo hx⟩, by simp [lift, hx]⟩
    · intro a ha b hb hab
      by_contra hnadj
      have haY : a.val ∈ Y := (Finset.mem_filter.mp ha).2
      have hbY : b.val ∈ Y := (Finset.mem_filter.mp hb).2
      let M' : Finset (Sym2 (A : Set V) × Finset V) := insert (s(a, b), Y) M
      have hnotmem : (s(a, b), Y) ∉ M := fun hmem ↦
        hYnot (Finset.mem_image.mpr ⟨(s(a, b), Y), hmem, rfl⟩)
      have hM'_valid : IsTraceMatching A ℱlo M' := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpM
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hab, hYlo, fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          · exact hM.1 p hpM
        · intro p₁ hp₁ p₂ hp₂ hEq
          rcases Finset.mem_insert.mp hp₁ with rfl | hp₁M <;>
            rcases Finset.mem_insert.mp hp₂ with rfl | hp₂M
          · rfl
          · rcases p₂ with ⟨e₂, Y₂⟩
            dsimp only at hEq
            exact False.elim (hnadj ⟨Y₂, hEq ▸ hp₂M⟩)
          · rcases p₁ with ⟨e₁, Y₁⟩
            dsimp only at hEq
            exact False.elim (hnadj ⟨Y₁, hEq.symm ▸ hp₁M⟩)
          · exact hM.2.1 p₁ hp₁M p₂ hp₂M hEq
        · intro p₁ hp₁ p₂ hp₂ hEq
          rcases Finset.mem_insert.mp hp₁ with rfl | hp₁M <;>
            rcases Finset.mem_insert.mp hp₂ with rfl | hp₂M
          · rfl
          · exact False.elim (hYnot (Finset.mem_image.mpr ⟨p₂, hp₂M, hEq.symm⟩))
          · exact False.elim (hYnot (Finset.mem_image.mpr ⟨p₁, hp₁M, hEq⟩))
          · exact hM.2.2 p₁ hp₁M p₂ hp₂M hEq
      have hM'_mem : M' ∈ Valid := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun p hp ↦ ?_, hM'_valid⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hM'_valid.1 p hp).2.1⟩
      have hle := hM_max M' hM'_mem
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      omega
  have hunmatched_le : unmatched.card ≤ 2 ^ (2 * c) * A.card := by
    calc unmatched.card
        ≤ (Finset.univ.filter fun Z : Finset (A : Set V) ↦
            Z.Nonempty ∧ H.IsClique (Z : Set (A : Set V))).card :=
          Finset.card_le_card_of_injOn lift hlift_clique hlift_inj
      _ ≤ 2 ^ (2 * c) * Fintype.card (A : Set V) :=
          card_nonempty_cliques_le_of_isSubgraphDegenerate hH_degen
      _ = 2 ^ (2 * c) * A.card := by simp
  have hsplit : unmatched.card + matched.card = ℱlo.card :=
    Finset.card_sdiff_add_card_eq_card hmatched_sub
  rw [Nat.add_mul]
  omega

/-- Unconditional radius-$1$ linear neighborhood complexity for external traces of cardinality at
least $2$: if every finite minor $F$ of $G$ on $n$ vertices has at most $c n$ edges, then every
finite vertex subset $A$ satisfies
`#(openNeighborTracesGeTwo G A) ≤ (2 * c + 2 ^ (2 * c)) * A.card`. -/
theorem card_openNeighborTracesGeTwo_le_of_minor_edge_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    (hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G → F.edgeSet.ncard ≤ c * n)
    (A : Finset V) :
    (openNeighborTracesGeTwo G A).card ≤ (2 * c + 2 ^ (2 * c)) * A.card := by
  classical
  let ℱ := openNeighborTracesGeTwo G A
  change ℱ.card ≤ (2 * c + 2 ^ (2 * c)) * A.card
  by_cases hne : ℱ.Nonempty
  · obtain ⟨Y₀, hY₀⟩ := hne
    obtain ⟨⟨v₀, -, -⟩, -⟩ := mem_openNeighborTracesGeTwo_iff.mp hY₀
    let w : Finset V → V := fun Y ↦
      if h : ∃ v ∉ A, A.filter (G.Adj v) = Y then h.choose else v₀
    have hw_notA : ∀ Y ∈ ℱ, w Y ∉ A := by
      intro Y hY
      have hex : ∃ v ∉ A, A.filter (G.Adj v) = Y := (mem_openNeighborTracesGeTwo_iff.mp hY).1
      simpa only [w, hex, ↓reduceDIte] using hex.choose_spec.1
    have hw_filter : ∀ Y ∈ ℱ, A.filter (G.Adj (w Y)) = Y := by
      intro Y hY
      have hex : ∃ v ∉ A, A.filter (G.Adj v) = Y := (mem_openNeighborTracesGeTwo_iff.mp hY).1
      simpa only [w, hex, ↓reduceDIte] using hex.choose_spec.2
    have hw_sub : ∀ Y ∈ ℱ, Y ⊆ A := fun Y hY ↦ by
      rw [← hw_filter Y hY]
      exact Finset.filter_subset _ A
    have hw_adj : ∀ Y ∈ ℱ, ∀ a ∈ Y, G.Adj (w Y) a := fun Y hY a ha ↦ by
      rw [← hw_filter Y hY] at ha
      exact (Finset.mem_filter.mp ha).2
    have hw_inj : Set.InjOn w (ℱ : Set (Finset V)) := by
      intro Y₁ hY₁ Y₂ hY₂ hEq
      rw [← hw_filter Y₁ hY₁, ← hw_filter Y₂ hY₂, hEq]
    let ℱhi : Finset (Finset V) := ℱ.filter fun Y ↦ c + 1 ≤ Y.card
    let ℱlo : Finset (Finset V) := ℱ.filter fun Y ↦ ¬ c + 1 ≤ Y.card
    have hhi_le : ℱhi.card ≤ c * A.card :=
      card_high_traces_le hc
        (fun Y hY ↦ hw_sub Y (Finset.mem_filter.mp hY).1)
        (fun Y hY ↦ (Finset.mem_filter.mp hY).2)
        (fun Y hY ↦ hw_notA Y (Finset.mem_filter.mp hY).1)
        (fun Y hY ↦ hw_adj Y (Finset.mem_filter.mp hY).1)
        (hw_inj.mono (Finset.filter_subset _ ℱ))
    have hlo_le : ℱlo.card ≤ (c + 2 ^ (2 * c)) * A.card :=
      card_low_traces_le hc
        (fun Y hY ↦ hw_sub Y (Finset.mem_filter.mp hY).1)
        (fun Y hY ↦ (mem_openNeighborTracesGeTwo_iff.mp (Finset.mem_filter.mp hY).1).2)
        (fun Y hY ↦ hw_notA Y (Finset.mem_filter.mp hY).1)
        (fun Y hY ↦ hw_adj Y (Finset.mem_filter.mp hY).1)
        (hw_inj.mono (Finset.filter_subset _ ℱ))
    have hdisj : Disjoint ℱhi ℱlo :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : ℱhi ∪ ℱlo = ℱ := by
      ext Y
      simp only [Finset.mem_union, Finset.mem_filter, ℱhi, ℱlo]
      tauto
    have hpart : ℱhi.card + ℱlo.card = ℱ.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum : c * A.card + (c + 2 ^ (2 * c)) * A.card = (2 * c + 2 ^ (2 * c)) * A.card := by
      rw [Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.add_assoc]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Unconditional radius-$1$ linear neighborhood complexity for all external open-neighborhood
traces: if every finite minor $F$ of $G$ on $n$ vertices has at most $c n$ edges, then every
finite vertex subset $A$ satisfies
`#(openNeighborTraces G A) ≤ 1 + (1 + 2 * c + 2 ^ (2 * c)) * A.card`. -/
theorem card_openNeighborTraces_le_of_minor_edge_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    (hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G → F.edgeSet.ncard ≤ c * n)
    (A : Finset V) :
    (openNeighborTraces G A).card ≤ 1 + (1 + 2 * c + 2 ^ (2 * c)) * A.card := by
  have hcover :
      openNeighborTraces G A ⊆
        ({∅} : Finset (Finset V)) ∪ A.image singleton ∪ openNeighborTracesGeTwo G A := by
    intro Y hY
    by_cases h2 : 2 ≤ Y.card
    · exact Finset.mem_union_right _
        (mem_openNeighborTracesGeTwo_iff.mpr ⟨mem_openNeighborTraces_iff.mp hY, h2⟩)
    · refine Finset.mem_union_left _ ?_
      by_cases h0 : Y.card = 0
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Finset.card_eq_zero.mp h0))
      · have h1 : Y.card = 1 := by omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have ha : a ∈ A := subset_of_mem_openNeighborTraces hY (Finset.mem_singleton_self a)
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem singleton ha)
  have hcard_ge2 := card_openNeighborTracesGeTwo_le_of_minor_edge_bound hc A
  have himg : (A.image (singleton : V → Finset V)).card ≤ A.card := Finset.card_image_le
  have hcard_cov :
      (openNeighborTraces G A).card ≤
        1 + A.card + (openNeighborTracesGeTwo G A).card := by
    calc (openNeighborTraces G A).card
        ≤ (({∅} : Finset (Finset V)) ∪ A.image singleton ∪ openNeighborTracesGeTwo G A).card :=
          Finset.card_le_card hcover
      _ ≤ (({∅} : Finset (Finset V)) ∪ A.image singleton).card +
            (openNeighborTracesGeTwo G A).card := Finset.card_union_le _ _
      _ ≤ ({∅} : Finset (Finset V)).card + (A.image singleton).card +
            (openNeighborTracesGeTwo G A).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + A.card + (openNeighborTracesGeTwo G A).card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_right (Nat.add_le_add_left himg 1) _
  have hident : 1 + A.card + (2 * c + 2 ^ (2 * c)) * A.card =
      1 + (1 + 2 * c + 2 ^ (2 * c)) * A.card := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  omega

end RadiusOneNeighborhoodComplexity

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete witness on `pathGraph 4` with `A = {0, 2}`: the external vertices `1` and `3` realize
exactly two open-neighborhood traces (`{0, 2}` and `{2}`), of which one has cardinality at least
`2`. -/
private theorem openNeighborTraces_pathGraph_four_witness :
    (openNeighborTraces (pathGraph 4) ({0, 2} : Finset (Fin 4))).card = 2 ∧
      (openNeighborTracesGeTwo (pathGraph 4) ({0, 2} : Finset (Fin 4))).card = 1 := by
  constructor <;> decide

/-- Concrete witness on `cycleGraph 5` with `A = {0, 2}`: the external vertices `1`, `3`, and `4`
realize three distinct open-neighborhood traces (`{0, 2}`, `{2}`, and `{0}`), of which one has
cardinality at least `2`. -/
private theorem openNeighborTraces_cycleGraph_five_witness :
    (openNeighborTraces (cycleGraph 5) ({0, 2} : Finset (Fin 5))).card = 3 ∧
      (openNeighborTracesGeTwo (cycleGraph 5) ({0, 2} : Finset (Fin 5))).card = 1 := by
  constructor <;> decide

/-- Intended-domain joint satisfiability witness for the minor edge-density hypothesis: every
finite minor of `pathGraph 4` on `n` vertices has at most `n` edges (`c = 1`). -/
private theorem minor_edge_bound_pathGraph_four {n : ℕ} (F : SimpleGraph (Fin n))
    (hF : IsMinor F (pathGraph 4)) : F.edgeSet.ncard ≤ 1 * n := by
  classical
  rcases n with _ | _ | _ | n
  · have hEmpty : F.edgeSet = ∅ := by
      ext e
      induction e with
      | mk u _ => exact u.elim0
    simp [hEmpty]
  · have hEmpty : F.edgeSet = ∅ := by
      ext e
      induction e with
      | mk u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        exact fun hadj ↦ hadj.ne (Fin.ext (by omega))
    simp [hEmpty]
  · have hsub : F.edgeSet ⊆ ({s((0 : Fin 2), 1)} : Set (Sym2 (Fin 2))) := by
      intro e he
      induction e with
      | mk u v =>
        have hne : u ≠ v := (F.mem_edgeSet.mp he).ne
        fin_cases u <;> fin_cases v
        · exact False.elim (hne rfl)
        · exact Set.mem_singleton _
        · exact Set.mem_singleton_iff.mpr Sym2.eq_swap
        · exact False.elim (hne rfl)
    calc F.edgeSet.ncard
        ≤ ({s((0 : Fin 2), 1)} : Set (Sym2 (Fin 2))).ncard := Set.ncard_le_ncard hsub
      _ = 1 := Set.ncard_singleton _
      _ ≤ 1 * 2 := by omega
  · have hP4 : (pathGraph 4).edgeSet.ncard = 3 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      decide
    have hle : F.edgeSet.ncard ≤ (pathGraph 4).edgeSet.ncard := hF.ncard_edgeSet_le
    omega

end Witnesses

end PaperLib.SimpleGraph
