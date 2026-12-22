module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Metric Balls, Spheres, Edge Balls, and $r$-Nice Sets on Simple Graphs

Reusable Layer-3 infrastructure for closed metric balls (`SimpleGraph.metricBall`), metric spheres
(`SimpleGraph.metricSphere`), edge balls (`SimpleGraph.edgeBall`), vertex-to-set and set-to-set
distances (`SimpleGraph.edistToSet`, `SimpleGraph.edistSets`), $r$-nice sets
(`SimpleGraph.IsRNice`), canonical nice ball envelopes (`SimpleGraph.niceBallEnvelope`), uniform
degree-bounded cardinality bounds, and countability of connected locally finite graphs.

## Main declarations

* `SimpleGraph.metricBall`, `SimpleGraph.metricBall_def`, `SimpleGraph.mem_metricBall_iff`,
  `SimpleGraph.self_mem_metricBall`, `SimpleGraph.metricBall_zero`, `SimpleGraph.metricBall_mono`,
  `SimpleGraph.mem_metricBall_iff_exists_walk`, `SimpleGraph.adj_mem_metricBall_succ`,
  `SimpleGraph.Iso.image_metricBall`.
* `SimpleGraph.metricSphere`, `SimpleGraph.metricSphere_def`, `SimpleGraph.mem_metricSphere_iff`,
  `SimpleGraph.metricSphere_zero`, `SimpleGraph.metricSphere_subset_metricBall`.
* `SimpleGraph.finite_metricBall`, `SimpleGraph.finite_metricSphere`,
  `SimpleGraph.ncard_metricBall_le`, `SimpleGraph.ncard_edgeSet_metricBall_le`.
* `SimpleGraph.edgeBall`, `SimpleGraph.edgeBall_def`, `SimpleGraph.mem_edgeBall_iff`,
  `SimpleGraph.edgeBall_mk`, `SimpleGraph.finite_edgeBall`, `SimpleGraph.ncard_edgeBall_le`.
* `SimpleGraph.edistToSet`, `SimpleGraph.edistToSet_def`, `SimpleGraph.edistToSet_le_of_mem`,
  `SimpleGraph.le_edistToSet_iff`, `SimpleGraph.edistSets`, `SimpleGraph.edistSets_def`,
  `SimpleGraph.le_edistSets_iff`, `SimpleGraph.edistSets_empty_left`,
  `SimpleGraph.edistSets_empty_right`, `SimpleGraph.edistSets_singleton`,
  `SimpleGraph.edistSets_le_of_mem`, `SimpleGraph.exists_mem_edist_eq_edistSets`,
  `SimpleGraph.edistSets_symm`, `SimpleGraph.edistSets_eq_zero_of_mem_inter`,
  `SimpleGraph.edistSets_eq_zero_iff`, `SimpleGraph.edistSets_anti_left`,
  `SimpleGraph.edistSets_anti_right`.
* `SimpleGraph.IsRNice`, `SimpleGraph.isRNice_def`, `SimpleGraph.isRNice_iff`,
  `SimpleGraph.niceBallEnvelope`, `SimpleGraph.niceBallEnvelope_def`,
  `SimpleGraph.mem_niceBallEnvelope_iff`, `SimpleGraph.metricBall_subset_niceBallEnvelope`,
  `SimpleGraph.niceBallEnvelope_subset_metricBall`, `SimpleGraph.isRNice_niceBallEnvelope`.
* `SimpleGraph.Connected.countable_of_locallyFinite`.

## References

* Victoria Horan, *On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs*,
  arXiv:1508.00403 (2015) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-- The closed combinatorial metric ball of radius `r` around `x` in `G`:
`{y | G.edist x y ≤ r}`. Works uniformly on disconnected graphs via `SimpleGraph.edist`. -/
@[expose]
def metricBall (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y : V | G.edist x y ≤ r}

/-- Definitional expansion of `SimpleGraph.metricBall`. -/
lemma metricBall_def (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricBall x r = {y : V | G.edist x y ≤ r} := rfl

/-- Membership characterization of `SimpleGraph.metricBall`. -/
@[simp, grind =]
lemma mem_metricBall_iff {G : SimpleGraph V} {x y : V} {r : ℕ} :
    y ∈ G.metricBall x r ↔ G.edist x y ≤ r := Iff.rfl

/-- Every vertex belongs to its own closed metric ball of any radius. -/
lemma self_mem_metricBall (G : SimpleGraph V) (x : V) (r : ℕ) : x ∈ G.metricBall x r := by
  simp [metricBall]

/-- The closed metric ball of radius `0` is the singleton `{x}`. -/
@[simp]
lemma metricBall_zero (G : SimpleGraph V) (x : V) : G.metricBall x 0 = {x} := by
  ext y
  simp [metricBall]

/-- Closed metric balls are monotone in the radius. -/
lemma metricBall_mono {G : SimpleGraph V} {x : V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    G.metricBall x r₁ ⊆ G.metricBall x r₂ :=
  fun _ hy ↦ mem_metricBall_iff.mpr (le_trans hy (Nat.cast_le.mpr h))

/-- Membership in `G.metricBall x r` is equivalent to the existence of a walk of length `≤ r`. -/
lemma mem_metricBall_iff_exists_walk {G : SimpleGraph V} {x y : V} {r : ℕ} :
    y ∈ G.metricBall x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  constructor
  · intro hy
    have hne : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hy
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    exact ⟨p, Nat.cast_le.mp (le_trans (le_of_eq hp) (mem_metricBall_iff.mp hy))⟩
  · rintro ⟨p, hp⟩
    exact (p.edist_le).trans (Nat.cast_le.mpr hp)

/-- Every neighbor of a vertex in `G.metricBall x r` lies in `G.metricBall x (r + 1)`. -/
lemma adj_mem_metricBall_succ {G : SimpleGraph V} {x y z : V} {r : ℕ}
    (hy : y ∈ G.metricBall x r) (hyz : G.Adj y z) : z ∈ G.metricBall x (r + 1) := by
  have hadj : G.edist y z ≤ 1 := by rw [edist_eq_one_iff_adj.mpr hyz]
  calc G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
    _ ≤ (r : ℕ∞) + 1 := add_le_add hy hadj
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Graph isomorphisms send closed metric balls to closed metric balls. -/
lemma Iso.image_metricBall {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : V) (r : ℕ) :
    e '' G.metricBall x r = H.metricBall (e x) r := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [metricBall] using hy
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    have h := e.edist_eq x (e.symm w)
    rw [e.apply_symm_apply] at h
    exact mem_metricBall_iff.mpr (h ▸ hw)

/-- The combinatorial metric sphere of radius `r` around `x` in `G`: `{y | G.edist x y = r}`. -/
@[expose]
def metricSphere (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y : V | G.edist x y = r}

/-- Definitional expansion of `SimpleGraph.metricSphere`. -/
lemma metricSphere_def (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricSphere x r = {y : V | G.edist x y = r} := rfl

/-- Membership characterization of `SimpleGraph.metricSphere`. -/
@[simp, grind =]
lemma mem_metricSphere_iff {G : SimpleGraph V} {x y : V} {r : ℕ} :
    y ∈ G.metricSphere x r ↔ G.edist x y = r := Iff.rfl

/-- The metric sphere of radius `0` is the singleton `{x}`. -/
@[simp]
lemma metricSphere_zero (G : SimpleGraph V) (x : V) : G.metricSphere x 0 = {x} := by
  ext y
  simp [metricSphere]

/-- Every metric sphere is contained in the corresponding closed metric ball. -/
lemma metricSphere_subset_metricBall (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricSphere x r ⊆ G.metricBall x r :=
  fun _ hy ↦ hy.le

private lemma metricBall_succ_subset (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricBall x (r + 1) ⊆ G.metricBall x r ∪ ⋃ u ∈ G.metricBall x r, G.neighborSet u := by
  intro y hy
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hy
  cases p with
  | nil => exact Or.inl (G.self_mem_metricBall x r)
  | @cons _ u _ hxu q =>
    let p' := Walk.cons hxu q
    have hnp : ¬ p'.Nil := by simp [p']
    have hlen : p'.dropLast.length ≤ r := by
      have hdl := Walk.length_dropLast p'
      have hp' : p'.length ≤ r + 1 := hp
      omega
    refine Or.inr (Set.mem_biUnion (mem_metricBall_iff_exists_walk.mpr ⟨p'.dropLast, hlen⟩) ?_)
    exact p'.adj_penultimate hnp

/-- In a locally finite graph, every closed metric ball `G.metricBall x r` is finite. -/
theorem finite_metricBall (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r : ℕ) :
    (G.metricBall x r).Finite := by
  induction r with
  | zero => simp
  | succ r ih =>
    refine (ih.union (ih.biUnion fun u _ ↦ ?_)).subset (G.metricBall_succ_subset x r)
    simpa [SimpleGraph.coe_neighborFinset] using (G.neighborFinset u).finite_toSet

/-- In a locally finite graph, every metric sphere `G.metricSphere x r` is finite. -/
theorem finite_metricSphere (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r : ℕ) :
    (G.metricSphere x r).Finite :=
  (G.finite_metricBall x r).subset (G.metricSphere_subset_metricBall x r)

/-- Uniform cardinality bound on closed metric balls in a graph of maximum degree `≤ Δ`. -/
theorem ncard_metricBall_le (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (x : V) (r : ℕ) :
    (G.metricBall x r).ncard ≤ (Δ + 1) ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hfin := G.finite_metricBall x r
    have hsub : G.metricBall x (r + 1) ⊆
        (hfin.toFinset ∪ hfin.toFinset.biUnion fun u ↦ G.neighborFinset u : Finset V) := by
      intro y hy
      rcases G.metricBall_succ_subset x r hy with h1 | h2
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr h1))
      · rcases Set.mem_iUnion₂.mp h2 with ⟨u, hu, huy⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨u, hfin.mem_toFinset.mpr hu, (G.mem_neighborFinset u _).mpr huy⟩))
    have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hcard
    have hbi : (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card ≤
        hfin.toFinset.card * Δ := by
      calc (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card
          ≤ ∑ u ∈ hfin.toFinset, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ hfin.toFinset, Δ := Finset.sum_le_sum fun u _ ↦ hΔ u
        _ = hfin.toFinset.card * Δ := by simp
    have hfin_eq : hfin.toFinset.card = (G.metricBall x r).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    calc (G.metricBall x (r + 1)).ncard
        ≤ hfin.toFinset.card + (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card :=
          hcard.trans (Finset.card_union_le _ _)
      _ ≤ hfin.toFinset.card + hfin.toFinset.card * Δ := Nat.add_le_add_left hbi _
      _ = (G.metricBall x r).ncard * (Δ + 1) := by
        rw [hfin_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (r + 1) := (Nat.pow_succ _ _).symm

/-- Uniform bound on the number of edges of `G` with at least one endpoint in `G.metricBall x r`. -/
theorem ncard_edgeSet_metricBall_le (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (x : V) (r : ℕ) :
    {e ∈ G.edgeSet | ∃ u ∈ e, u ∈ G.metricBall x r}.ncard ≤ Δ * (Δ + 1) ^ r := by
  classical
  have hfin := G.finite_metricBall x r
  let E : Finset (Sym2 V) :=
    hfin.toFinset.biUnion fun u ↦ (G.neighborFinset u).image fun v ↦ s(u, v)
  have hsub : {e ∈ G.edgeSet | ∃ u ∈ e, u ∈ G.metricBall x r} ⊆ (E : Set (Sym2 V)) := by
    rintro e ⟨he, u, hue, hub⟩
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, hfin.mem_toFinset.mpr hub, ?_⟩)
    exact Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr he, rfl⟩
  have hcard := Set.ncard_le_ncard hsub E.finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  have hE : E.card ≤ hfin.toFinset.card * Δ := by
    calc E.card ≤ ∑ u ∈ hfin.toFinset, ((G.neighborFinset u).image fun v ↦ s(u, v)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ hfin.toFinset, (G.neighborFinset u).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _u ∈ hfin.toFinset, Δ := Finset.sum_le_sum fun u _ ↦ hΔ u
      _ = hfin.toFinset.card * Δ := by simp
  have hfin_eq : hfin.toFinset.card = (G.metricBall x r).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  calc {e ∈ G.edgeSet | ∃ u ∈ e, u ∈ G.metricBall x r}.ncard
      ≤ hfin.toFinset.card * Δ := hcard.trans hE
    _ = Δ * (G.metricBall x r).ncard := by rw [hfin_eq, mul_comm]
    _ ≤ Δ * (Δ + 1) ^ r := Nat.mul_le_mul_left Δ (G.ncard_metricBall_le hΔ x r)

/-- The closed combinatorial ball of radius `r` around an edge (unordered pair) `e : Sym2 V`:
all vertices at distance at most `r` from at least one endpoint of `e`. -/
@[expose]
def edgeBall (G : SimpleGraph V) (e : Sym2 V) (r : ℕ) : Set V :=
  {y : V | ∃ u ∈ e, G.edist u y ≤ r}

/-- Definitional expansion of `SimpleGraph.edgeBall`. -/
lemma edgeBall_def (G : SimpleGraph V) (e : Sym2 V) (r : ℕ) :
    G.edgeBall e r = {y : V | ∃ u ∈ e, G.edist u y ≤ r} := rfl

/-- Membership characterization of `SimpleGraph.edgeBall`. -/
@[simp, grind =]
lemma mem_edgeBall_iff {G : SimpleGraph V} {e : Sym2 V} {y : V} {r : ℕ} :
    y ∈ G.edgeBall e r ↔ ∃ u ∈ e, G.edist u y ≤ r := Iff.rfl

/-- The edge ball around `s(u, v)` is the union of the metric balls around `u` and `v`. -/
@[simp]
lemma edgeBall_mk (G : SimpleGraph V) (u v : V) (r : ℕ) :
    G.edgeBall s(u, v) r = G.metricBall u r ∪ G.metricBall v r := by
  ext y
  simp [edgeBall, metricBall]

/-- Every edge ball in a locally finite graph is finite. -/
theorem finite_edgeBall (G : SimpleGraph V) [G.LocallyFinite] (e : Sym2 V) (r : ℕ) :
    (G.edgeBall e r).Finite := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeBall_mk]
    exact (G.finite_metricBall u r).union (G.finite_metricBall v r)

/-- Uniform cardinality bound on edge balls in a graph of maximum degree `≤ Δ`. -/
theorem ncard_edgeBall_le (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (e : Sym2 V) (r : ℕ) :
    (G.edgeBall e r).ncard ≤ 2 * (Δ + 1) ^ r := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeBall_mk]
    calc (G.metricBall u r ∪ G.metricBall v r).ncard
        ≤ (G.metricBall u r).ncard + (G.metricBall v r).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (Δ + 1) ^ r + (Δ + 1) ^ r :=
          Nat.add_le_add (G.ncard_metricBall_le hΔ u r) (G.ncard_metricBall_le hΔ v r)
      _ = 2 * (Δ + 1) ^ r := (Nat.two_mul _).symm

/-- Extended distance from a vertex `x` to a vertex set `S` (equals `⊤` if `S = ∅` or `S` is
unreachable from `x`). -/
@[expose]
noncomputable def edistToSet (G : SimpleGraph V) (x : V) (S : Set V) : ℕ∞ :=
  ⨅ y ∈ S, G.edist x y

/-- Definitional expansion of `SimpleGraph.edistToSet`. -/
lemma edistToSet_def (G : SimpleGraph V) (x : V) (S : Set V) :
    G.edistToSet x S = ⨅ y ∈ S, G.edist x y := rfl

/-- Upper bound on `G.edistToSet x S` from a witness `y ∈ S`. -/
lemma edistToSet_le_of_mem {G : SimpleGraph V} {x y : V} {S : Set V} (hy : y ∈ S) :
    G.edistToSet x S ≤ G.edist x y :=
  iInf₂_le y hy

/-- Lower-bound characterization of `SimpleGraph.edistToSet`. -/
@[simp, grind =]
lemma le_edistToSet_iff {G : SimpleGraph V} {x : V} {S : Set V} {d : ℕ∞} :
    d ≤ G.edistToSet x S ↔ ∀ y ∈ S, d ≤ G.edist x y := by
  simp [edistToSet]

/-- Extended distance between two vertex sets `A` and `B` (equals `⊤` if either is empty or no
pair is connected). -/
@[expose]
noncomputable def edistSets (G : SimpleGraph V) (A B : Set V) : ℕ∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, G.edist x y

/-- Definitional expansion of `SimpleGraph.edistSets`. -/
lemma edistSets_def (G : SimpleGraph V) (A B : Set V) :
    G.edistSets A B = ⨅ x ∈ A, ⨅ y ∈ B, G.edist x y := rfl

/-- Lower-bound characterization of `SimpleGraph.edistSets`. -/
@[simp, grind =]
lemma le_edistSets_iff {G : SimpleGraph V} {A B : Set V} {d : ℕ∞} :
    d ≤ G.edistSets A B ↔ ∀ x ∈ A, ∀ y ∈ B, d ≤ G.edist x y := by
  simp [edistSets]

/-- Extended distance from the empty set is `⊤`. -/
@[simp]
lemma edistSets_empty_left (G : SimpleGraph V) (B : Set V) :
    G.edistSets ∅ B = ⊤ := by
  simp [edistSets]

/-- Extended distance to the empty set is `⊤`. -/
@[simp]
lemma edistSets_empty_right (G : SimpleGraph V) (A : Set V) :
    G.edistSets A ∅ = ⊤ := by
  simp [edistSets]

/-- Extended distance between singletons `{x}` and `{y}` equals `G.edist x y`. -/
@[simp]
lemma edistSets_singleton (G : SimpleGraph V) (x y : V) :
    G.edistSets {x} {y} = G.edist x y := by
  simp [edistSets]

/-- Upper bound on `G.edistSets A B` from witnesses `x ∈ A` and `y ∈ B`. -/
lemma edistSets_le_of_mem {G : SimpleGraph V} {A B : Set V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) : G.edistSets A B ≤ G.edist x y :=
  (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- When `A` and `B` are nonempty, `G.edistSets A B` is attained by some pair `x ∈ A`, `y ∈ B`. -/
theorem exists_mem_edist_eq_edistSets {G : SimpleGraph V} {A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, G.edist x y = G.edistSets A B := by
  by_cases htop : G.edistSets A B = ⊤
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := hB
    exact ⟨x, hx, y, hy, (top_unique (htop ▸ G.edistSets_le_of_mem hx hy)).trans htop.symm⟩
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    have hlt : ¬ ∀ x ∈ A, ∀ y ∈ B, ((d + 1 : ℕ) : ℕ∞) ≤ G.edist x y := by
      intro hall
      have hle := G.le_edistSets_iff.mpr hall
      rw [← hd] at hle
      exact absurd (Nat.cast_le.mp hle) (by omega)
    push Not at hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := hlt
    refine ⟨x, hx, y, hy, le_antisymm ?_ ?_⟩
    · have hle_d : G.edist x y ≤ (d : ℕ∞) := Order.le_of_lt_add_one (by simpa using hxy)
      simpa [← hd] using hle_d
    · exact G.edistSets_le_of_mem hx hy

/-- Symmetry of `SimpleGraph.edistSets`. -/
lemma edistSets_symm (G : SimpleGraph V) (A B : Set V) :
    G.edistSets A B = G.edistSets B A := by
  apply le_antisymm
  · rw [le_edistSets_iff]
    intro y hy x hx
    rw [G.edist_comm]
    exact G.edistSets_le_of_mem hx hy
  · rw [le_edistSets_iff]
    intro x hx y hy
    rw [G.edist_comm]
    exact G.edistSets_le_of_mem hy hx

/-- If `A` and `B` share an element, `G.edistSets A B = 0`. -/
lemma edistSets_eq_zero_of_mem_inter {G : SimpleGraph V} {A B : Set V} {x : V}
    (hxA : x ∈ A) (hxB : x ∈ B) : G.edistSets A B = 0 :=
  le_bot_iff.mp (by simpa using G.edistSets_le_of_mem hxA hxB)

/-- `G.edistSets A B = 0` if and only if `A` and `B` intersect. -/
lemma edistSets_eq_zero_iff {G : SimpleGraph V} {A B : Set V} :
    G.edistSets A B = 0 ↔ ∃ x ∈ A, x ∈ B := by
  constructor
  · intro h
    have h1 : ¬ ((1 : ℕ∞) ≤ G.edistSets A B) := by simp [h]
    rw [le_edistSets_iff] at h1
    push Not at h1
    obtain ⟨x, hx, y, hy, hxy⟩ := h1
    have h0 : G.edist x y = 0 := Order.lt_one_iff.mp hxy
    rw [G.edist_eq_zero_iff] at h0
    exact ⟨x, hx, h0 ▸ hy⟩
  · rintro ⟨x, hxA, hxB⟩
    exact G.edistSets_eq_zero_of_mem_inter hxA hxB

/-- Antitonicity of `SimpleGraph.edistSets` in the first argument. -/
lemma edistSets_anti_left {G : SimpleGraph V} {A₁ A₂ B : Set V}
    (hsub : A₁ ⊆ A₂) : G.edistSets A₂ B ≤ G.edistSets A₁ B :=
  le_edistSets_iff.mpr fun _ hx _ hy ↦ G.edistSets_le_of_mem (hsub hx) hy

/-- Antitonicity of `SimpleGraph.edistSets` in the second argument. -/
lemma edistSets_anti_right {G : SimpleGraph V} {A B₁ B₂ : Set V}
    (hsub : B₁ ⊆ B₂) : G.edistSets A B₂ ≤ G.edistSets A B₁ := by
  rw [G.edistSets_symm A B₂, G.edistSets_symm A B₁]
  exact G.edistSets_anti_left hsub

/-- A vertex set `B ⊆ V` is **`r`-nice** in `G` (in the sense of Martineau--Severo) if it is finite
and nonempty, and every vertex `x ∉ B` lies in some closed `r`-ball disjoint from `B`. -/
@[expose]
def IsRNice (G : SimpleGraph V) (r : ℕ) (B : Set V) : Prop :=
  B.Finite ∧ B.Nonempty ∧
    ∀ x : V, x ∉ B → ∃ z : V, x ∈ G.metricBall z r ∧ Disjoint (G.metricBall z r) B

/-- Definitional expansion of `SimpleGraph.IsRNice`. -/
lemma isRNice_def (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    G.IsRNice r B =
      (B.Finite ∧ B.Nonempty ∧
        ∀ x : V, x ∉ B → ∃ z : V, x ∈ G.metricBall z r ∧ Disjoint (G.metricBall z r) B) := rfl

/-- Logical characterization of `SimpleGraph.IsRNice`. -/
@[simp, grind =]
lemma isRNice_iff {G : SimpleGraph V} {r : ℕ} {B : Set V} :
    G.IsRNice r B ↔
      B.Finite ∧ B.Nonempty ∧
        ∀ x : V, x ∉ B → ∃ z : V, x ∈ G.metricBall z r ∧ Disjoint (G.metricBall z r) B := Iff.rfl

/-- The canonical `r`-nice envelope around `G.metricBall v ℓ`, obtained by removing every closed
`r`-ball whose center lies at distance strictly greater than `ℓ + r` from `v`. -/
@[expose]
def niceBallEnvelope (G : SimpleGraph V) (v : V) (ℓ r : ℕ) : Set V :=
  (⋃ z ∈ {z : V | ((ℓ + r : ℕ) : ℕ∞) < G.edist z v}, G.metricBall z r)ᶜ

/-- Definitional expansion of `SimpleGraph.niceBallEnvelope`. -/
lemma niceBallEnvelope_def (G : SimpleGraph V) (v : V) (ℓ r : ℕ) :
    G.niceBallEnvelope v ℓ r =
      (⋃ z ∈ {z : V | ((ℓ + r : ℕ) : ℕ∞) < G.edist z v}, G.metricBall z r)ᶜ := rfl

/-- Membership characterization of `SimpleGraph.niceBallEnvelope`. -/
@[simp, grind =]
lemma mem_niceBallEnvelope_iff {G : SimpleGraph V} {v x : V} {ℓ r : ℕ} :
    x ∈ G.niceBallEnvelope v ℓ r ↔
      ∀ z : V, ((ℓ + r : ℕ) : ℕ∞) < G.edist z v → x ∉ G.metricBall z r := by
  simp [niceBallEnvelope]

/-- The closed ball `G.metricBall v ℓ` is contained in `G.niceBallEnvelope v ℓ r`. -/
lemma metricBall_subset_niceBallEnvelope (G : SimpleGraph V) (v : V) (ℓ r : ℕ) :
    G.metricBall v ℓ ⊆ G.niceBallEnvelope v ℓ r := by
  intro x hx
  rw [mem_niceBallEnvelope_iff]
  intro z hz hxz
  have hle : G.edist z v ≤ ((ℓ + r : ℕ) : ℕ∞) := by
    calc G.edist z v ≤ G.edist z x + G.edist x v := G.edist_triangle
      _ = G.edist z x + G.edist v x := by rw [edist_comm (u := x) (v := v)]
      _ ≤ (r : ℕ∞) + (ℓ : ℕ∞) := add_le_add hxz hx
      _ = ((ℓ + r : ℕ) : ℕ∞) := by rw [add_comm (r : ℕ∞), ← Nat.cast_add]
  exact not_lt_of_ge hle hz

/-- The envelope `G.niceBallEnvelope v ℓ r` is contained in `G.metricBall v (ℓ + r)`. -/
lemma niceBallEnvelope_subset_metricBall (G : SimpleGraph V) (v : V) (ℓ r : ℕ) :
    G.niceBallEnvelope v ℓ r ⊆ G.metricBall v (ℓ + r) := by
  intro x hx
  by_contra hnot
  have hlt : ((ℓ + r : ℕ) : ℕ∞) < G.edist x v := by
    rw [edist_comm]
    exact lt_of_not_ge hnot
  exact (mem_niceBallEnvelope_iff.mp hx x hlt) (G.self_mem_metricBall x r)

/-- In a locally finite graph, `G.niceBallEnvelope v ℓ r` is `r`-nice. -/
theorem isRNice_niceBallEnvelope (G : SimpleGraph V) [G.LocallyFinite] (v : V) (ℓ r : ℕ) :
    G.IsRNice r (G.niceBallEnvelope v ℓ r) := by
  refine ⟨(G.finite_metricBall v (ℓ + r)).subset (G.niceBallEnvelope_subset_metricBall v ℓ r),
    ⟨v, G.metricBall_subset_niceBallEnvelope v ℓ r (G.self_mem_metricBall v ℓ)⟩, ?_⟩
  intro x hx
  rw [mem_niceBallEnvelope_iff] at hx
  push Not at hx
  obtain ⟨z, hz, hxz⟩ := hx
  refine ⟨z, hxz, Set.disjoint_left.mpr fun y hyz hyB ↦ (mem_niceBallEnvelope_iff.mp hyB z hz) hyz⟩

/-- Every connected locally finite simple graph has a countable vertex type. -/
theorem Connected.countable_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) : Countable V := by
  obtain ⟨v₀⟩ := hG.nonempty
  let layer : ℕ → Set V := Nat.rec {v₀} fun _ s ↦ ⋃ u ∈ s, G.neighborSet u
  have hlayer_countable : ∀ n : ℕ, (layer n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton v₀
    | succ n ih =>
      exact ih.biUnion fun u _ ↦
        (by simpa [SimpleGraph.coe_neighborFinset] using
          (G.neighborFinset u).finite_toSet : (G.neighborSet u).Finite).countable
  have hwalk : ∀ {u v : V} (p : G.Walk u v) (n : ℕ), u ∈ layer n → v ∈ layer (n + p.length) := by
    intro u v p
    induction p with
    | nil => intro n hu; exact hu
    | cons hadj q ih =>
      intro n hu
      have hmem : _ ∈ layer (n + 1) := Set.mem_biUnion hu hadj
      have hlen : n + (Walk.cons hadj q).length = (n + 1) + q.length := by
        simp only [Walk.length_cons]
        omega
      rw [hlen]
      exact ih (n + 1) hmem
  have huniv : (Set.univ : Set V) ⊆ ⋃ n : ℕ, layer n := fun v _ ↦ by
    obtain ⟨p⟩ := hG v₀ v
    exact Set.mem_iUnion.mpr ⟨p.length, by simpa using hwalk p 0 (Set.mem_singleton v₀)⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hlayer_countable).mono huniv)

/-- Positive nontrivial witness for `IsRNice`: `{0}` is `0`-nice in `K₂`. -/
private theorem exists_nontrivial_isRNice_witness :
    ∃ (G : SimpleGraph (Fin 2)) (r : ℕ) (B : Set (Fin 2)), G.IsRNice r B :=
  ⟨⊤, 0, {0}, Set.finite_singleton 0, Set.singleton_nonempty 0, fun x hx ↦
    ⟨x, (⊤ : SimpleGraph (Fin 2)).self_mem_metricBall x 0, by simp [metricBall_zero, hx]⟩⟩

/-- Negative nontrivial witness for `IsRNice`: `{0, 2}` is not `1`-nice in `C₄`. -/
private theorem exists_nontrivial_not_isRNice_witness :
    ∃ (G : SimpleGraph (Fin 4)) (r : ℕ) (B : Set (Fin 4)),
      B.Finite ∧ B.Nonempty ∧ ¬ G.IsRNice r B := by
  refine ⟨cycleGraph 4, 1, {0, 2}, (Set.finite_singleton 0).union (Set.finite_singleton 2),
    ⟨0, Or.inl rfl⟩, fun hnice ↦ ?_⟩
  obtain ⟨z, hz1, hdisj⟩ := hnice.2.2 1 (by simp)
  have hadj01 : (cycleGraph 4).Adj 0 1 := by decide
  have hadj03 : (cycleGraph 4).Adj 0 3 := by decide
  fin_cases z
  · exact Set.disjoint_left.mp hdisj ((cycleGraph 4).self_mem_metricBall 0 1) (Or.inl rfl)
  · exact Set.disjoint_left.mp hdisj
      (mem_metricBall_iff.mpr (le_of_eq (edist_eq_one_iff_adj.mpr hadj01.symm))) (Or.inl rfl)
  · exact Set.disjoint_left.mp hdisj ((cycleGraph 4).self_mem_metricBall 2 1) (Or.inr rfl)
  · exact Set.disjoint_left.mp hdisj
      (mem_metricBall_iff.mpr (le_of_eq (edist_eq_one_iff_adj.mpr hadj03.symm))) (Or.inl rfl)

end SimpleGraph
