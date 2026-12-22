module

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Doubly Resolving Sets and Doubly Metric Dimension of Simple Graphs

This module develops doubly resolving pairs, doubly resolving sets, and the doubly metric dimension
`SimpleGraph.doublyMetricDim` on canonical `Mathlib` `SimpleGraph` carriers:

1. **Doubly resolving pairs and sets (`SimpleGraph.DoublyResolves`,
   `SimpleGraph.IsDoublyResolvingSet`, `SimpleGraph.doublyMetricDim`)**:
   defined in full generality via `SimpleGraph.edist` as
   `G.edist u x + G.edist v y ≠ G.edist v x + G.edist u y`, together with connected reductions to
   natural-number sums and integer differences
   `(G.dist u x : ℤ) - (G.dist u y : ℤ) ≠ (G.dist v x : ℤ) - (G.dist v y : ℤ)`, subset
   monotonicity, `Set.univ` generators, inclusion in metric generators
   (`IsDoublyResolvingSet.isMetricGenerator`), optimal basis existence on `[Finite V]`, and
   isomorphism invariance.
2. **General bounds**: `2 ≤ G.doublyMetricDim` on nontrivial finite graphs, and
   `G.doublyMetricDim ≤ Fintype.card V - 1` on connected finite graphs of order at least `3`
   (by deleting any vertex of degree at least `2`).
3. **Exact values on standard families**:
   - Complete graphs: `(⊤ : SimpleGraph V).doublyMetricDim = max 2 (Fintype.card V - 1)` for
     `2 ≤ Fintype.card V`.
   - Finite trees: `T.doublyMetricDim = T.leaves.card` (`SimpleGraph.IsTree.doublyMetricDim_eq`).
   - Path graphs: `(pathGraph n).doublyMetricDim = 2` for `2 ≤ n`.
   - Cycle graphs: `(cycleGraph n).doublyMetricDim = if Even n then 3 else 2` for `3 ≤ n`.
4. **Non-vacuity and separation witnesses**: positive and negative witnesses on `pathGraph 3`,
   `cycleGraph 4`, `cycleGraph 5`, and `⊤ : SimpleGraph (Fin 4)`.

## Main declarations

* `SimpleGraph.DoublyResolves`, `SimpleGraph.IsDoublyResolvingSet`,
  `SimpleGraph.doublyMetricDim`, `SimpleGraph.IsDoublyResolvingBasis`.
* `SimpleGraph.Connected.doublyResolves_iff_sub_ne`,
  `SimpleGraph.IsDoublyResolvingSet.isMetricGenerator`, `SimpleGraph.metricDim_le_doublyMetricDim`,
  `SimpleGraph.Iso.doublyMetricDim_eq`.
* `SimpleGraph.two_le_doublyMetricDim_of_nontrivial`,
  `SimpleGraph.Connected.doublyMetricDim_le_card_sub_one`.
* `SimpleGraph.doublyMetricDim_top`, `SimpleGraph.IsTree.doublyMetricDim_eq`,
  `SimpleGraph.doublyMetricDim_pathGraph`, `SimpleGraph.doublyMetricDim_cycleGraph`.

## References

* Jozef Kratica, Vera Kovačević-Vujčić, Mirjana Čangalović, *A new lower bound for doubly metric
  dimension and related extremal differences*, arXiv:2310.06071 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Doubly Resolving Pairs, Sets, and Dimension -/

section Core

variable {V W : Type*}

/-- Vertices `x` and `y` *doubly resolve* vertices `u` and `v` in `G` if
`G.edist u x + G.edist v y ≠ G.edist v x + G.edist u y` (on connected graphs, equivalently
`d(u, x) - d(u, y) ≠ d(v, x) - d(v, y)` in `ℤ`). -/
def DoublyResolves (G : SimpleGraph V) (x y u v : V) : Prop :=
  G.edist u x + G.edist v y ≠ G.edist v x + G.edist u y

/-- Definitional expansion of `SimpleGraph.DoublyResolves`. -/
theorem doublyResolves_def (G : SimpleGraph V) (x y u v : V) :
    G.DoublyResolves x y u v = (G.edist u x + G.edist v y ≠ G.edist v x + G.edist u y) := rfl

/-- Logical characterization of `SimpleGraph.DoublyResolves`. -/
@[simp, grind =] theorem doublyResolves_iff (G : SimpleGraph V) (x y u v : V) :
    G.DoublyResolves x y u v ↔ G.edist u x + G.edist v y ≠ G.edist v x + G.edist u y := Iff.rfl

theorem doublyResolves_comm_left (G : SimpleGraph V) (x y u v : V) :
    G.DoublyResolves x y u v ↔ G.DoublyResolves y x u v := by
  simp only [doublyResolves_iff, ne_eq, add_comm (G.edist u x) (G.edist v y),
    add_comm (G.edist v x) (G.edist u y)]
  exact eq_comm.not

theorem doublyResolves_comm_right (G : SimpleGraph V) (x y u v : V) :
    G.DoublyResolves x y u v ↔ G.DoublyResolves x y v u := by
  simp only [doublyResolves_iff, ne_eq]
  exact eq_comm.not

/-- No vertex `x` doubly resolves any pair together with itself. -/
theorem not_doublyResolves_self_left (G : SimpleGraph V) (x u v : V) :
    ¬ G.DoublyResolves x x u v := by
  simp [doublyResolves_iff, add_comm]

/-- No pair `(x, y)` doubly resolves a vertex `u` from itself. -/
theorem not_doublyResolves_self_right (G : SimpleGraph V) (x y u : V) :
    ¬ G.DoublyResolves x y u u := by
  simp [doublyResolves_iff]

/-- On a connected graph, `DoublyResolves` reduces to an inequality of `ℕ`-valued distances. -/
theorem Connected.doublyResolves_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (x y u v : V) :
    G.DoublyResolves x y u v ↔ G.dist u x + G.dist v y ≠ G.dist v x + G.dist u y := by
  rw [doublyResolves_iff, ← (hconn u x).coe_dist_eq_edist, ← (hconn v y).coe_dist_eq_edist,
    ← (hconn v x).coe_dist_eq_edist, ← (hconn u y).coe_dist_eq_edist,
    ← Nat.cast_add, ← Nat.cast_add, Nat.cast_injective.ne_iff]

/-- On a connected graph, `DoublyResolves` is equivalent to distinct `ℤ`-valued distance
differences `(G.dist u x : ℤ) - (G.dist u y : ℤ) ≠ (G.dist v x : ℤ) - (G.dist v y : ℤ)`. -/
theorem Connected.doublyResolves_iff_sub_ne {G : SimpleGraph V} (hconn : G.Connected)
    (x y u v : V) :
    G.DoublyResolves x y u v ↔
      (G.dist u x : ℤ) - (G.dist u y : ℤ) ≠ (G.dist v x : ℤ) - (G.dist v y : ℤ) := by
  rw [hconn.doublyResolves_iff_dist]
  omega

/-- A vertex subset `S : Set V` is a *doubly resolving set* of `G` if every pair of distinct
vertices `u ≠ v` is doubly resolved by some pair `x, y ∈ S`. -/
def IsDoublyResolvingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ x ∈ S, ∃ y ∈ S, G.DoublyResolves x y u v

/-- Definitional expansion of `SimpleGraph.IsDoublyResolvingSet`. -/
theorem isDoublyResolvingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsDoublyResolvingSet S ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ x ∈ S, ∃ y ∈ S, G.DoublyResolves x y u v := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsDoublyResolvingSet`. -/
@[simp, grind =] theorem isDoublyResolvingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsDoublyResolvingSet S ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ x ∈ S, ∃ y ∈ S, G.DoublyResolves x y u v := Iff.rfl

/-- Connected `ℤ`-difference characterization of `SimpleGraph.IsDoublyResolvingSet`. -/
theorem Connected.isDoublyResolvingSet_iff_sub_ne {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) :
    G.IsDoublyResolvingSet S ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        ∃ x ∈ S, ∃ y ∈ S,
          (G.dist u x : ℤ) - (G.dist u y : ℤ) ≠ (G.dist v x : ℤ) - (G.dist v y : ℤ) := by
  simp only [isDoublyResolvingSet_iff, hconn.doublyResolves_iff_sub_ne]

/-- Any superset of a doubly resolving set is a doubly resolving set. -/
theorem IsDoublyResolvingSet.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsDoublyResolvingSet S) : G.IsDoublyResolvingSet T := fun _ _ huv ↦
  let ⟨x, hx, y, hy, hxy⟩ := hS huv
  ⟨x, hST hx, y, hST hy, hxy⟩

/-- The full vertex set `Set.univ` is always a doubly resolving set of `G`. -/
theorem isDoublyResolvingSet_univ (G : SimpleGraph V) : G.IsDoublyResolvingSet Set.univ := by
  intro u v huv
  refine ⟨u, Set.mem_univ u, v, Set.mem_univ v, ?_⟩
  rw [doublyResolves_iff, edist_self, edist_self, zero_add]
  exact fun h ↦ by
    have hpos : (0 : ℕ∞) < G.edist v u + G.edist u v :=
      add_pos_of_pos_of_nonneg (edist_pos_of_ne huv.symm) zero_le
    exact hpos.ne h

/-- Every doubly resolving set is a metric generator. -/
theorem IsDoublyResolvingSet.isMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDoublyResolvingSet S) : G.IsMetricGenerator S := by
  intro u v huv
  obtain ⟨x, hx, y, hy, hxy⟩ := hS huv
  by_contra hnot
  push Not at hnot
  have h1 : G.edist u x = G.edist v x := by rw [G.edist_comm, hnot x hx, G.edist_comm]
  have h2 : G.edist v y = G.edist u y := by rw [G.edist_comm, ← hnot y hy, G.edist_comm]
  exact hxy (by rw [h1, h2])

/-- The *doubly metric dimension* `G.doublyMetricDim` of a simple graph `G`, defined as the
infimum of cardinalities of finite doubly resolving sets of `G`. -/
noncomputable def doublyMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsDoublyResolvingSet (S : Set V)}

/-- Definitional expansion of `SimpleGraph.doublyMetricDim`. -/
theorem doublyMetricDim_def (G : SimpleGraph V) :
    G.doublyMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsDoublyResolvingSet (S : Set V)} := rfl

/-- A vertex subset `S` is a *doubly resolving basis* of `G` if `S` is finite, is a doubly
resolving set, and satisfies `S.ncard = G.doublyMetricDim`. -/
def IsDoublyResolvingBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ G.IsDoublyResolvingSet S ∧ S.ncard = G.doublyMetricDim

theorem isDoublyResolvingBasis_def (G : SimpleGraph V) (S : Set V) :
    G.IsDoublyResolvingBasis S ↔
      S.Finite ∧ G.IsDoublyResolvingSet S ∧ S.ncard = G.doublyMetricDim := Iff.rfl

@[grind =] theorem isDoublyResolvingBasis_iff (G : SimpleGraph V) (S : Set V) :
    G.IsDoublyResolvingBasis S ↔
      S.Finite ∧ G.IsDoublyResolvingSet S ∧ S.ncard = G.doublyMetricDim := Iff.rfl

/-- Every finite graph admits a finite doubly resolving set of cardinality `G.doublyMetricDim`. -/
theorem exists_finset_card_eq_doublyMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.doublyMetricDim ∧ G.IsDoublyResolvingSet (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsDoublyResolvingSet (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isDoublyResolvingSet_univ⟩

/-- Any finite doubly resolving set `S` satisfies `G.doublyMetricDim ≤ S.card`. -/
theorem doublyMetricDim_le_of_isDoublyResolvingSet {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsDoublyResolvingSet (S : Set V)) : G.doublyMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- The doubly metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem doublyMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.doublyMetricDim ≤ Fintype.card V :=
  (doublyMetricDim_le_of_isDoublyResolvingSet (S := Finset.univ)
    (by simpa using G.isDoublyResolvingSet_univ)).trans_eq Finset.card_univ

/-- On any finite graph, `G.metricDim ≤ G.doublyMetricDim`. -/
theorem metricDim_le_doublyMetricDim [Finite V] (G : SimpleGraph V) :
    G.metricDim ≤ G.doublyMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_doublyMetricDim
  exact (metricDim_le_of_isMetricGenerator hS.isMetricGenerator).trans_eq hcard

/-- Graph isomorphisms preserve `DoublyResolves`. -/
theorem Iso.doublyResolves_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {x y u v : V} : H.DoublyResolves (f x) (f y) (f u) (f v) ↔ G.DoublyResolves x y u v := by
  unfold DoublyResolves
  simp only [f.edist_eq]

/-- Graph isomorphisms preserve doubly resolving sets. -/
theorem Iso.isDoublyResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsDoublyResolvingSet (f '' S) ↔ G.IsDoublyResolvingSet S := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, hy, rfl⟩, hxy⟩ := h (f.injective.ne huv)
    exact ⟨x, hx, y, hy, (f.doublyResolves_iff).mp hxy⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h (f.symm.injective.ne huv)
    refine ⟨f x, Set.mem_image_of_mem f hx, f y, Set.mem_image_of_mem f hy, ?_⟩
    rw [← f.apply_symm_apply u, ← f.apply_symm_apply v, f.doublyResolves_iff]
    exact hxy

/-- Graph isomorphisms preserve doubly metric dimension. -/
theorem Iso.doublyMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.doublyMetricDim = H.doublyMetricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isDoublyResolvingSet_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isDoublyResolvingSet_iff.mpr hT⟩

end Core

/-! ### 2. General Lower and Upper Bounds -/

section Bounds

variable {V : Type*}

/-- Every finite nontrivial graph has doubly metric dimension at least `2`. -/
theorem two_le_doublyMetricDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ G.doublyMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_doublyMetricDim
  rw [← hcard]
  by_contra hlt
  have hle : S.card ≤ 1 := by omega
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨x, hx, y, hy, hxy⟩ := hS huv
  have heq : x = y := Finset.card_le_one.mp hle x hx y hy
  subst heq
  exact not_doublyResolves_self_left G x u v hxy

private lemma two_le_degree_of_adj_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) (hxy : x ≠ y) : 2 ≤ G.degree u := by
  classical
  refine (Finset.card_pair hxy).symm.trans_le
    ((Finset.card_le_card fun z hz ↦ ?_).trans_eq (G.card_neighborFinset_eq_degree u))
  rcases Finset.mem_insert.mp hz with hzx | hz
  · rw [hzx]; exact (G.mem_neighborFinset u x).mpr hx
  · rw [Finset.mem_singleton.mp hz]; exact (G.mem_neighborFinset u y).mpr hy

/-- Every finite connected graph on at least `3` vertices contains a vertex of degree at least
`2`. -/
theorem Connected.exists_two_le_degree_of_three_le_card {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ z : V, 2 ≤ G.degree z := by
  classical
  obtain ⟨a⟩ := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hwa⟩ := exists_ne a
  obtain ⟨p⟩ := hconn a w
  let b : V := p.snd
  have hab : G.Adj a b := p.adj_snd (Walk.not_nil_of_ne hwa.symm)
  have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card :=
    (Finset.card_le_two).trans_lt (by rw [Finset.card_univ]; omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨q, hq_path, -⟩ := hconn.exists_path_of_dist a c
  have hq_nil : ¬ q.Nil := Walk.not_nil_of_ne (Ne.symm hc.1)
  have haq : G.Adj a q.snd := q.adj_snd hq_nil
  by_cases hqb : q.snd = b
  · cases q with
    | nil => exact (hq_nil Walk.Nil.nil).elim
    | @cons _ x _ hax q' =>
      rw [Walk.snd_cons] at hqb
      subst hqb
      have hq'_nil : ¬ q'.Nil := Walk.not_nil_of_ne (Ne.symm hc.2)
      have hbx : G.Adj b q'.snd := q'.adj_snd hq'_nil
      have hnodup := hq_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      have hmem : q'.snd ∈ q'.support := q'.getVert_mem_support 1
      have hne_ba : q'.snd ≠ a := fun h ↦ hnodup.1 (h ▸ hmem)
      exact ⟨b, two_le_degree_of_adj_ne hab.symm hbx hne_ba.symm⟩
  · exact ⟨a, two_le_degree_of_adj_ne hab haq (Ne.symm hqb)⟩

/-- Deleting a vertex `z` of degree at least `2` from a connected graph yields a doubly resolving
set `{z}ᶜ`. -/
theorem Connected.isDoublyResolvingSet_compl_singleton_of_two_le_degree {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected) {z : V}
    (hz : 2 ≤ G.degree z) : G.IsDoublyResolvingSet ({z}ᶜ : Set V) := by
  classical
  rw [hconn.isDoublyResolvingSet_iff_sub_ne]
  intro u v huv
  by_cases hu : u = z
  · subst hu
    have hvu : v ≠ u := huv.symm
    have hcard_lt : ({v} : Finset V).card < (G.neighborFinset u).card := by
      rw [Finset.card_singleton, G.card_neighborFinset_eq_degree]; omega
    obtain ⟨x, hxN, hxv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    rw [Finset.mem_singleton] at hxv
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hxN
    refine ⟨x, fun h ↦ hux.ne h.symm, v, hvu, ?_⟩
    have hdux : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hux
    have hdvx : 1 ≤ G.dist v x := hconn.pos_dist_of_ne (Ne.symm hxv)
    have hduv : 1 ≤ G.dist u v := hconn.pos_dist_of_ne huv
    rw [hdux, dist_self]
    omega
  · by_cases hv : v = z
    · subst hv
      have huz : u ≠ v := huv
      have hcard_lt : ({u} : Finset V).card < (G.neighborFinset v).card := by
        rw [Finset.card_singleton, G.card_neighborFinset_eq_degree]; omega
      obtain ⟨x, hxN, hxu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      rw [Finset.mem_singleton] at hxu
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hxN
      refine ⟨x, fun h ↦ hvx.ne h.symm, u, huz, ?_⟩
      have hdvx : G.dist v x = 1 := dist_eq_one_iff_adj.mpr hvx
      have hdux : 1 ≤ G.dist u x := hconn.pos_dist_of_ne (Ne.symm hxu)
      have hdvu : 1 ≤ G.dist v u := hconn.pos_dist_of_ne huv.symm
      rw [hdvx, dist_self]
      omega
    · refine ⟨u, hu, v, hv, ?_⟩
      have hduv : 1 ≤ G.dist u v := hconn.pos_dist_of_ne huv
      rw [dist_self, dist_self, G.dist_comm (u := v) (v := u)]
      omega

/-- Every finite connected graph on at least `3` vertices has doubly metric dimension at most
`Fintype.card V - 1`. -/
theorem Connected.doublyMetricDim_le_card_sub_one [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) : G.doublyMetricDim ≤ Nat.card V - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard ⊢
  obtain ⟨z, hz⟩ := hconn.exists_two_le_degree_of_three_le_card hcard
  have hS : G.IsDoublyResolvingSet ((Finset.univ.erase z : Finset V) : Set V) := by
    have hcoe : ((Finset.univ.erase z : Finset V) : Set V) = ({z}ᶜ : Set V) := by ext w; simp
    exact hcoe ▸ hconn.isDoublyResolvingSet_compl_singleton_of_two_le_degree hz
  simpa [Finset.card_erase_of_mem (Finset.mem_univ z)] using
    doublyMetricDim_le_of_isDoublyResolvingSet hS

end Bounds

/-! ### 3. Complete Graphs, Trees, Path Graphs, and Cycle Graphs -/

section Families

section CompleteGraph

variable {V : Type*}

/-- For `2 ≤ Fintype.card V`, the doubly metric dimension of the complete graph `⊤` equals
`max 2 (Fintype.card V - 1)`. -/
theorem doublyMetricDim_top [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).doublyMetricDim = max 2 (Fintype.card V - 1) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases h2 : Fintype.card V = 2
  · have hmax : max 2 (Fintype.card V - 1) = 2 := by omega
    rw [hmax]
    exact le_antisymm ((⊤ : SimpleGraph V).doublyMetricDim_le_card.trans_eq h2)
      (two_le_doublyMetricDim_of_nontrivial (⊤ : SimpleGraph V))
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hmax : max 2 (Fintype.card V - 1) = Fintype.card V - 1 := by omega
    rw [hmax]
    refine le_antisymm ?_ ?_
    · simpa [Nat.card_eq_fintype_card] using
        (connected_top (V := V)).doublyMetricDim_le_card_sub_one (by simpa using h3)
    · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_doublyMetricDim
      rw [← hcard]
      by_contra hlt
      have hcomp : 2 ≤ (Finset.univ \ S).card := by
        have hsub : S ⊆ Finset.univ := Finset.subset_univ S
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
      rw [Finset.mem_sdiff] at hu hv
      obtain ⟨x, hxS, y, hyS, hxy⟩ := hS huv
      have hux : x ≠ u := fun h ↦ hu.2 (h ▸ hxS)
      have hvx : x ≠ v := fun h ↦ hv.2 (h ▸ hxS)
      have huy : y ≠ u := fun h ↦ hu.2 (h ▸ hyS)
      have hvy : y ≠ v := fun h ↦ hv.2 (h ▸ hyS)
      rw [doublyResolves_iff, edist_top_of_ne hux.symm, edist_top_of_ne hvy.symm,
        edist_top_of_ne hvx.symm, edist_top_of_ne huy.symm] at hxy
      exact hxy rfl

/-- On `Fin n` with `2 ≤ n`, `(⊤ : SimpleGraph (Fin n)).doublyMetricDim = max 2 (n - 1)`. -/
theorem doublyMetricDim_top_fin {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).doublyMetricDim = max 2 (n - 1) := by
  simpa using doublyMetricDim_top (V := Fin n) (by simpa using hn)

end CompleteGraph

section Tree

variable {V : Type*} {T : SimpleGraph V}

private lemma IsTree.dist_unique_neighbor_add_one [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {l u w : V} (hl : l ∈ T.leaves) (hadj : T.Adj l u) (hw : w ≠ l) :
    T.dist l w = 1 + T.dist u w := by
  let p := hT.uniquePath l w
  have hp_ne : ¬ p.Nil := Walk.not_nil_of_ne hw.symm
  have hpsnd : T.Adj l p.snd := p.adj_snd hp_ne
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp hl
  have heq : p.snd = u := (huniq p.snd hpsnd).trans (huniq u hadj).symm
  have hmem : u ∈ p.support := by
    revert hp_ne heq
    cases p with
    | nil => intro h; exact (h .nil).elim
    | @cons _ x _ _ q =>
      intro _ heq
      rw [Walk.snd_cons] at heq
      subst heq
      exact List.mem_cons_of_mem _ q.start_mem_support
  have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
  rw [dist_eq_one_iff_adj.mpr hadj] at hsum
  exact hsum.symm

/-- Every leaf of a finite tree `T` belongs to every doubly resolving set of `T`. -/
theorem IsTree.leaves_subset_of_isDoublyResolving [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {S : Set V} (hS : T.IsDoublyResolvingSet S) :
    (T.leaves : Set V) ⊆ S := by
  intro l hl
  obtain ⟨u, hadj, -⟩ := mem_leaves_iff_isTerminalVertex.mp (Finset.mem_coe.mp hl)
  obtain ⟨x, hxS, y, hyS, hxy⟩ := hS hadj.ne
  rw [hT.connected.doublyResolves_iff_dist] at hxy
  by_contra hlS
  have hxl : x ≠ l := fun h ↦ hlS (h ▸ hxS)
  have hyl : y ≠ l := fun h ↦ hlS (h ▸ hyS)
  rw [hT.dist_unique_neighbor_add_one (Finset.mem_coe.mp hl) hadj hxl,
    hT.dist_unique_neighbor_add_one (Finset.mem_coe.mp hl) hadj hyl] at hxy
  exact hxy (by omega)

private lemma IsTree.mem_leaves_of_max_dist_in_sector [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {o u x : V} (hu : u ≠ o) (hx : x ∈ hT.sector o u)
    (hmax : ∀ z ∈ hT.sector o u, T.dist o z ≤ T.dist o x) : x ∈ T.leaves := by
  classical
  have hxo : x ≠ o := by
    rintro rfl
    have h := hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hx)
    exact hu h
  have hpar := hT.isChild_treeParent hxo
  have hdeg_le : T.degree x ≤ 1 := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hadj₁ : T.Adj x y₁ := (T.mem_neighborFinset x y₁).mp hy₁
    have hadj₂ : T.Adj x y₂ := (T.mem_neighborFinset x y₂).mp hy₂
    have hchild₁ : hT.IsChild o y₁ x := by
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj₁ with h | h
      · exfalso
        have hsec : y₁ ∈ hT.sector o u := hT.isAncestor_trans hx h.isAncestor
        have hlen := h.vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at hlen
        have := hmax y₁ hsec
        omega
      · exact h
    have hchild₂ : hT.IsChild o y₂ x := by
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj₂ with h | h
      · exfalso
        have hsec : y₂ ∈ hT.sector o u := hT.isAncestor_trans hx h.isAncestor
        have hlen := h.vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at hlen
        have := hmax y₂ hsec
        omega
      · exact h
    exact hchild₁.unique_parent hchild₂
  have : Nontrivial V := ⟨⟨u, o, hu⟩⟩
  have hge1 := hT.one_le_degree Fintype.one_lt_card x
  exact mem_leaves_iff.mpr (by omega)

/-- The set of leaves of a finite tree `T` is a doubly resolving set of `T`. -/
theorem IsTree.isDoublyResolvingSet_leaves [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    T.IsDoublyResolvingSet (T.leaves : Set V) := by
  classical
  intro u v huv
  let Sv : Finset V := Finset.univ.filter fun w ↦ w ∈ hT.sector v u
  have hSv_ne : Sv.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hT.self_mem_sector v u⟩⟩
  obtain ⟨x, hxSv, hxmax⟩ := Sv.exists_max_image (fun w ↦ T.dist v w) hSv_ne
  have hx_sec : x ∈ hT.sector v u := (Finset.mem_filter.mp hxSv).2
  have hx_leaf : x ∈ T.leaves := hT.mem_leaves_of_max_dist_in_sector huv hx_sec fun z hz ↦
    hxmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
  let Su : Finset V := Finset.univ.filter fun w ↦ w ∈ hT.sector u v
  have hSu_ne : Su.Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hT.self_mem_sector u v⟩⟩
  obtain ⟨y, hySu, hymax⟩ := Su.exists_max_image (fun w ↦ T.dist u w) hSu_ne
  have hy_sec : y ∈ hT.sector u v := (Finset.mem_filter.mp hySu).2
  have hy_leaf : y ∈ T.leaves := hT.mem_leaves_of_max_dist_in_sector huv.symm hy_sec fun z hz ↦
    hymax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
  refine ⟨x, Finset.mem_coe.mpr hx_leaf, y, Finset.mem_coe.mpr hy_leaf, ?_⟩
  rw [hT.connected.doublyResolves_iff_dist]
  have hdx := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hx_sec)
  have hdy := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hy_sec)
  have hpos : 0 < T.dist u v := hT.connected.pos_dist_of_ne huv
  rw [T.dist_comm (u := v) (v := u)] at hdx
  omega

/-- For any finite tree `T`, its doubly metric dimension equals its number of leaves. -/
theorem IsTree.doublyMetricDim_eq [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    T.doublyMetricDim = T.leaves.card := by
  classical
  refine le_antisymm (doublyMetricDim_le_of_isDoublyResolvingSet hT.isDoublyResolvingSet_leaves) ?_
  obtain ⟨S, hcard, hS⟩ := T.exists_finset_card_eq_doublyMetricDim
  rw [← hcard]
  have hsub : T.leaves ⊆ S := fun l hl ↦
    Finset.mem_coe.mp (hT.leaves_subset_of_isDoublyResolving hS (Finset.mem_coe.mpr hl))
  exact Finset.card_le_card hsub

end Tree

section PathAndCycle

private lemma card_leaves_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).leaves.card = 2 := by
  have hset : (pathGraph n).leaves = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext i
    rw [mem_leaves_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hdeg : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
        have hnf : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
          ext j
          simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
      rw [hi, hdeg]
      simp
    · by_cases hil : i.val = n - 1
      · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hil
        have hdeg : (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
          have hnf : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
            ext j
            simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
        rw [hi, hdeg]
        simp
      · have hdeg : (pathGraph n).degree i = 2 := by
          have hnf : (pathGraph n).neighborFinset i =
              {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
            ext j
            simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rw [← card_neighborFinset_eq_degree, hnf,
            Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
        simp [hdeg, Fin.ext_iff, hi0, hil]
  rw [hset, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h; omega)]

/-- For `2 ≤ n`, the doubly metric dimension of `pathGraph n` equals `2`. -/
@[simp] theorem doublyMetricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).doublyMetricDim = 2 := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  rw [hT.doublyMetricDim_eq, card_leaves_pathGraph hn]

private lemma cycleDist_fin_eq {n : ℕ} [NeZero n] (x y : Fin n) :
    cycleDist n x y = if x.val ≤ y.val then min (y.val - x.val) (n + x.val - y.val)
      else min (n + y.val - x.val) (x.val - y.val) := by
  rw [cycleDist_def]
  rcases le_or_gt x y with hle | hgt
  · rw [ite_eq_left (Fin.le_def.mp hle), Fin.coe_sub_iff_le.mpr hle]
    by_cases heq : x = y
    · subst heq; simp
    · have hlt : x < y := lt_of_le_of_ne hle heq
      rw [Fin.coe_sub_iff_lt.mpr hlt]
  · rw [ite_eq_right (not_le.mpr (Fin.lt_def.mp hgt)), Fin.coe_sub_iff_lt.mpr hgt,
      Fin.coe_sub_iff_le.mpr hgt.le]

private lemma cycleDist_zero (n : ℕ) [NeZero n] (u : Fin n) :
    cycleDist n u 0 = min u.val (n - u.val) := by
  rw [cycleDist_comm, cycleDist_fin_eq]
  simp

private lemma cycleGraph_odd_endpoints_doublyResolving {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) :
    (cycleGraph n).IsDoublyResolvingSet ({0, ⟨n / 2, by omega⟩} : Set (Fin n)) := by
  rw [(connected_cycleGraph (n := n)).isDoublyResolvingSet_iff_sub_ne]
  intro u v huv
  refine ⟨0, Set.mem_insert _ _, ⟨n / 2, by omega⟩, Set.mem_insert_of_mem _ rfl, ?_⟩
  simp only [dist_cycleGraph]
  obtain ⟨k, hk⟩ := hodd
  have hmid : (⟨n / 2, by omega⟩ : Fin n).val = k := by simp; omega
  have hc0 : ∀ w : Fin n, cycleDist n w 0 = if w.val ≤ k then w.val else 2 * k + 1 - w.val := by
    intro w; rw [cycleDist_zero]; split_ifs <;> omega
  have hcm : ∀ w : Fin n, cycleDist n w ⟨n / 2, by omega⟩ =
      if w.val ≤ k then k - w.val
      else if w.val ≤ 2 * k then w.val - k else 2 * k + 1 - w.val + k := by
    intro w
    rw [cycleDist_fin_eq, hmid]
    split_ifs <;> omega
  rw [hc0 u, hc0 v, hcm u, hcm v]
  have hne_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  split_ifs <;> omega

private lemma cycleGraph_even_triple_doublyResolving {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (heven : Even n) :
    (cycleGraph n).IsDoublyResolvingSet ({0, 1, ⟨n / 2, by omega⟩} : Set (Fin n)) := by
  rw [(connected_cycleGraph (n := n)).isDoublyResolvingSet_iff_sub_ne]
  intro u v huv
  obtain ⟨k, hk⟩ := heven
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hmid : (⟨n / 2, by omega⟩ : Fin n).val = k := by simp; omega
  have hc0 : ∀ w : Fin n, cycleDist n w 0 = if w.val ≤ k then w.val else 2 * k - w.val := by
    intro w; rw [cycleDist_zero]; split_ifs <;> omega
  have hcm : ∀ w : Fin n, cycleDist n w ⟨n / 2, by omega⟩ =
      if w.val ≤ k then k - w.val else w.val - k := by
    intro w; rw [cycleDist_fin_eq, hmid]; split_ifs <;> omega
  by_cases h0m : (cycleDist n u 0 : ℤ) - cycleDist n u ⟨n / 2, by omega⟩ ≠
      (cycleDist n v 0 : ℤ) - cycleDist n v ⟨n / 2, by omega⟩
  · exact ⟨0, Set.mem_insert _ _, ⟨n / 2, by omega⟩,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl),
      by simpa [dist_cycleGraph] using h0m⟩
  · push Not at h0m
    rw [hc0 u, hc0 v, hcm u, hcm v] at h0m
    have hne_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    have hsum : u.val + v.val = 2 * k ∧ 1 ≤ u.val ∧ u.val ≤ 2 * k - 1 ∧
        1 ≤ v.val ∧ v.val ≤ 2 * k - 1 ∧ u.val ≠ k ∧ v.val ≠ k := by
      split_ifs at h0m <;> omega
    rcases hsum with ⟨hsum, hu1, hu2, hv1, hv2, huk, hvk⟩
    have hc1 : ∀ w : Fin n, 1 ≤ w.val → w.val ≤ 2 * k - 1 → w.val ≠ k →
        cycleDist n w 1 = if w.val < k then w.val - 1 else 2 * k + 1 - w.val := by
      intro w hw1 hw2 hwk
      rw [cycleDist_fin_eq, h1val]
      split_ifs <;> omega
    refine ⟨1, Set.mem_insert_of_mem _ (Set.mem_insert _ _), 0, Set.mem_insert _ _, ?_⟩
    simp only [dist_cycleGraph]
    rw [hc1 u hu1 hu2 huk, hc1 v hv1 hv2 hvk, hc0 u, hc0 v]
    split_ifs <;> omega

private lemma three_le_doublyMetricDim_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    3 ≤ (cycleGraph n).doublyMetricDim := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, hk⟩ := heven
  obtain ⟨S, hcard, hS⟩ := (cycleGraph n).exists_finset_card_eq_doublyMetricDim
  rw [← hcard]
  by_contra hlt
  have hle2 : S.card ≤ 2 := by omega
  obtain ⟨a, b, hSab⟩ : ∃ a b : Fin n, (S : Set (Fin n)) ⊆ {a, b} := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · exact ⟨0, 0, by simp⟩
    · rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
      · refine ⟨x₀, x₀, fun x hx ↦ ?_⟩
        rw [Finset.card_le_one.mp (by omega) x hx x₀ ‹_›]
        simp
      · obtain ⟨a, b, -, hSab⟩ := Finset.card_eq_two.mp heq2
        exact ⟨a, b, fun x hx ↦ by rw [hSab] at hx; simpa using hx⟩
  have hS' : (cycleGraph n).IsDoublyResolvingSet ({0, b - a} : Set (Fin n)) := by
    refine ((TauCeti.cycleGraphAddRightIso (-a)).isDoublyResolvingSet_iff.mpr hS).mono ?_
    rintro y ⟨x, hx, rfl⟩
    rcases hSab hx with rfl | rfl <;> simp [TauCeti.cycleGraphAddRightIso_apply, sub_eq_add_neg]
  rw [(connected_cycleGraph (n := n)).isDoublyResolvingSet_iff_sub_ne] at hS'
  set d : Fin n := b - a
  have hno : ∀ u v : Fin n, u ≠ v →
      (cycleDist n u 0 : ℤ) - cycleDist n u d =
        (cycleDist n v 0 : ℤ) - cycleDist n v d → False := by
    intro u v huv heq
    obtain ⟨x, hx, y, hy, hxy⟩ := hS' huv
    simp only [dist_cycleGraph] at hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at hxy <;> omega
  by_cases hd0 : d.val = 0
  · have hd : d = 0 := Fin.ext hd0
    refine hno 0 ⟨1, by omega⟩ (by simp [Fin.ext_iff]) (by simp [hd])
  · by_cases hdk : d.val = k
    · let u : Fin n := ⟨1, by omega⟩
      let v : Fin n := ⟨2 * k - 1, by omega⟩
      refine hno u v (by simp [u, v, Fin.ext_iff]; omega) ?_
      rw [cycleDist_zero, cycleDist_zero, cycleDist_fin_eq u d, cycleDist_fin_eq v d]
      simp only [u, v, hdk, hk]
      split_ifs <;> omega
    · by_cases hdlt : d.val < k
      · let v : Fin n := ⟨2 * k - 1, by omega⟩
        refine hno 0 v (by simp [v, Fin.ext_iff]; omega) ?_
        rw [cycleDist_zero, cycleDist_zero, cycleDist_fin_eq 0 d, cycleDist_fin_eq v d]
        simp only [Fin.val_zero, v, hk]
        split_ifs <;> omega
      · let v : Fin n := ⟨1, by omega⟩
        refine hno 0 v (by simp [v, Fin.ext_iff]) ?_
        rw [cycleDist_zero, cycleDist_zero, cycleDist_fin_eq 0 d, cycleDist_fin_eq v d]
        simp only [Fin.val_zero, v, hk]
        split_ifs <;> omega

/-- For `3 ≤ n`, the doubly metric dimension of `cycleGraph n` is `3` if `n` is even and `2` if
`n` is odd. -/
theorem doublyMetricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).doublyMetricDim = if Even n then 3 else 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  split_ifs with heven
  · have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := heven; omega
    refine le_antisymm ?_ (three_le_doublyMetricDim_cycleGraph_even hn4 heven)
    have hS : (cycleGraph n).IsDoublyResolvingSet
        (({0, 1, ⟨n / 2, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        cycleGraph_even_triple_doublyResolving hn4 heven
    exact (doublyMetricDim_le_of_isDoublyResolvingSet hS).trans Finset.card_le_three
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    refine le_antisymm ?_ (two_le_doublyMetricDim_of_nontrivial (cycleGraph n))
    have hS : (cycleGraph n).IsDoublyResolvingSet
        (({0, ⟨n / 2, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        cycleGraph_odd_endpoints_doublyResolving hn hodd
    exact (doublyMetricDim_le_of_isDoublyResolvingSet hS).trans Finset.card_le_two

end PathAndCycle

end Families

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `{0, 2}` is a doubly resolving set of `pathGraph 3`. -/
theorem isDoublyResolvingSet_pathGraph_three :
    Nontrivial (Fin 3) ∧ (pathGraph 3).IsDoublyResolvingSet ({0, 2} : Set (Fin 3)) := by
  refine ⟨inferInstance, ?_⟩
  have hleaves : ((pathGraph 3).leaves : Set (Fin 3)) = {0, 2} := by
    ext i
    simp only [Finset.mem_coe, mem_leaves_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> decide
  exact hleaves ▸ (isTree_pathGraph.mpr (by decide)).isDoublyResolvingSet_leaves

/-- Negative `[Nontrivial]` witness: `{0, 2}` is not a doubly resolving set of `cycleGraph 4`. -/
theorem not_isDoublyResolvingSet_cycleGraph_four_pair :
    Nontrivial (Fin 4) ∧ ¬ (cycleGraph 4).IsDoublyResolvingSet ({0, 2} : Set (Fin 4)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h (by decide : (1 : Fin 4) ≠ 3)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    exact absurd hxy (by simp only [doublyResolves_iff, edist_cycleGraph]; decide)

/-- Exact doubly metric dimension of `cycleGraph 4`. -/
theorem doublyMetricDim_cycleGraph_four : (cycleGraph 4).doublyMetricDim = 3 := by
  rw [doublyMetricDim_cycleGraph (by decide), ite_eq_left (by decide)]

/-- Exact doubly metric dimension of `cycleGraph 5`. -/
theorem doublyMetricDim_cycleGraph_five : (cycleGraph 5).doublyMetricDim = 2 := by
  rw [doublyMetricDim_cycleGraph (by decide), ite_eq_right (by decide)]

/-- Exact doubly metric dimension of `⊤ : SimpleGraph (Fin 4)`. -/
theorem doublyMetricDim_top_fin_four : (⊤ : SimpleGraph (Fin 4)).doublyMetricDim = 3 := by
  rw [doublyMetricDim_top_fin (by decide)]; decide

end Witnesses

end SimpleGraph
