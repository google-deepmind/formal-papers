module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Local Metric Dimension and Local Fractional Metric Dimension of Simple Graphs

This module develops local resolving neighborhoods, local metric generators, local metric
dimension, local resolving functions, and local fractional metric dimension on canonical
`Mathlib` `SimpleGraph` carriers:

1. **Local resolving neighborhoods**: `SimpleGraph.localResolvingNeighborhood`,
   `SimpleGraph.localResolvingFinset`, `SimpleGraph.localResolvingCard`,
   `SimpleGraph.minLocalResolvingCard`, `SimpleGraph.maxLocalResolvingCard`, with endpoint
   membership (`2 ≤ localResolvingCard` on edges), connected `dist` characterizations, and
   isomorphism equivariance.
2. **Local metric dimension**: `SimpleGraph.IsLocalMetricGenerator` and
   `SimpleGraph.localMetricDim`, with monotonicity, `Set.univ` generators, existence of optimal
   finite generators on `[Finite V]`, edge lower bounds `1 ≤ localMetricDim`, and isomorphism
   invariance.
3. **Local fractional metric dimension and strong LP duality**: `SimpleGraph.IsLocalResolvingFun`,
   `SimpleGraph.localFracMetricDim`, `SimpleGraph.resolvingEdgeFinset`,
   `SimpleGraph.IsLocalResolvingDual`, weak and strong LP duality via
   `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`, coupled
   attainment of optimal primal and dual functions, and isomorphism invariance.
4. **Classical bounds and bipartite characterization** (Okamoto–Phinezy–Zhang 2010,
   Arumugam–Mathew 2012, Aisyah–Utoyo–Susilowati 2019):
   `SimpleGraph.card_div_sub_localMetricDim_le_localFracMetricDim`
   ($n / (n - \mathrm{ldim}(G) + 1) \le \mathrm{ldim}_{\mathrm{f}}(G)$),
   `SimpleGraph.localFracMetricDim_le_card_div_minLocalResolvingCard`
   ($\mathrm{ldim}_{\mathrm{f}}(G) \le n / \ell(G)$),
   `SimpleGraph.Connected.localFracMetricDim_eq_one_iff_isBipartite`,
   `SimpleGraph.localFracMetricDim_le_localMetricDim`, and vertex-transitive / resolving-degree
   lower bounds in terms of `maxLocalResolvingCard`.
5. **Graph blowups and non-vacuity witnesses**: `SimpleGraph.blowup` with exact distance,
   local resolving neighborhood, and local fractional metric dimension bounds, together with
   nontrivial positive and negative witnesses on `⊤ : SimpleGraph (Fin 3)` and
   `starGraph (0 : Fin 3)`.

## Main declarations

* `SimpleGraph.localResolvingNeighborhood`, `SimpleGraph.localResolvingFinset`,
  `SimpleGraph.localResolvingCard`, `SimpleGraph.minLocalResolvingCard`,
  `SimpleGraph.maxLocalResolvingCard`.
* `SimpleGraph.IsLocalMetricGenerator`, `SimpleGraph.localMetricDim`.
* `SimpleGraph.IsLocalResolvingFun`, `SimpleGraph.localFracMetricDim`,
  `SimpleGraph.resolvingEdgeFinset`, `SimpleGraph.IsLocalResolvingDual`.
* `SimpleGraph.exists_isLocalResolvingFun_and_isLocalResolvingDual_sum_eq`,
  `SimpleGraph.card_div_sub_localMetricDim_le_localFracMetricDim`,
  `SimpleGraph.localFracMetricDim_le_card_div_minLocalResolvingCard`,
  `SimpleGraph.Connected.localFracMetricDim_eq_one_iff_isBipartite`,
  `SimpleGraph.card_div_maxLocalResolvingCard_le_localFracMetricDim_of_vertexTransitive`.
* `SimpleGraph.blowup`.

## References

* Amal S. Alali, Shahbaz Ali, Muhammad Adnan, Delfim F. M. Torres, *On Sharp Bounds of Local
  Fractional Metric Dimension for Certain Symmetrical Algebraic Structure Graphs*,
  arXiv:2311.03147 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Local resolving neighborhoods and extremal sizes -/

section LocalResolving

variable {V W : Type*}

/-- The local resolving neighborhood `R{u, w}` of a vertex pair `{u, w}` in `G`: all vertices `v`
having distinct extended distances `G.edist v u ≠ G.edist v w`. -/
def localResolvingNeighborhood (G : SimpleGraph V) (u w : V) : Set V :=
  {v : V | G.edist v u ≠ G.edist v w}

/-- Definitional expansion of `SimpleGraph.localResolvingNeighborhood`. -/
theorem localResolvingNeighborhood_def (G : SimpleGraph V) (u w : V) :
    G.localResolvingNeighborhood u w = {v : V | G.edist v u ≠ G.edist v w} := rfl

/-- Membership characterization for `SimpleGraph.localResolvingNeighborhood`. -/
@[simp, grind =] theorem mem_localResolvingNeighborhood_iff {G : SimpleGraph V} {u w v : V} :
    v ∈ G.localResolvingNeighborhood u w ↔ G.edist v u ≠ G.edist v w := Iff.rfl

/-- Symmetry of `SimpleGraph.localResolvingNeighborhood` in the vertex pair. -/
theorem localResolvingNeighborhood_comm (G : SimpleGraph V) (u w : V) :
    G.localResolvingNeighborhood u w = G.localResolvingNeighborhood w u := by
  ext v; simp [ne_comm]

/-- A vertex `u ≠ w` always belongs to `G.localResolvingNeighborhood u w`. -/
theorem left_mem_localResolvingNeighborhood {G : SimpleGraph V} {u w : V} (hne : u ≠ w) :
    u ∈ G.localResolvingNeighborhood u w := by
  rw [mem_localResolvingNeighborhood_iff, edist_self]
  exact Ne.symm (edist_pos_of_ne hne).ne'

/-- A vertex `w ≠ u` always belongs to `G.localResolvingNeighborhood u w`. -/
theorem right_mem_localResolvingNeighborhood {G : SimpleGraph V} {u w : V} (hne : u ≠ w) :
    w ∈ G.localResolvingNeighborhood u w := by
  rw [localResolvingNeighborhood_comm]
  exact left_mem_localResolvingNeighborhood hne.symm

/-- Adjacent vertices always belong to each other's local resolving neighborhood. -/
theorem mem_localResolvingNeighborhood_of_adj {G : SimpleGraph V} {u w : V} (hadj : G.Adj u w) :
    u ∈ G.localResolvingNeighborhood u w ∧ w ∈ G.localResolvingNeighborhood u w :=
  ⟨left_mem_localResolvingNeighborhood hadj.ne, right_mem_localResolvingNeighborhood hadj.ne⟩

/-- On a connected graph, `v ∈ G.localResolvingNeighborhood u w` iff `G.dist v u ≠ G.dist v w`. -/
theorem Connected.mem_localResolvingNeighborhood_iff_dist {G : SimpleGraph V}
    (hconn : G.Connected) {u w v : V} :
    v ∈ G.localResolvingNeighborhood u w ↔ G.dist v u ≠ G.dist v w := by
  rw [mem_localResolvingNeighborhood_iff, ← (hconn v u).coe_dist_eq_edist,
    ← (hconn v w).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- On a bipartite connected graph, every adjacent pair resolves the entire vertex set. -/
theorem IsBipartite.localResolvingNeighborhood_eq_univ {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected) {u w : V} (hadj : G.Adj u w) :
    G.localResolvingNeighborhood u w = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, hconn.mem_localResolvingNeighborhood_iff_dist]
  obtain ⟨c⟩ := hbip
  have hwalk : ∀ {a b : V} (p : G.Walk a b), (c a : ℕ) % 2 = ((c b : ℕ) + p.length) % 2 := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b d hab p ih =>
      have hcab : (c a : ℕ) ≠ (c b : ℕ) := Fin.val_ne_of_ne (c.valid hab)
      have hca := (c a).isLt
      have hcb := (c b).isLt
      rw [Walk.length_cons]
      omega
  intro heq
  obtain ⟨pu, hpu⟩ := (hconn v u).exists_walk_length_eq_dist
  obtain ⟨pw, hpw⟩ := (hconn v w).exists_walk_length_eq_dist
  have h1 := hwalk pu
  have h2 := hwalk pw
  have hc_uw : (c u : ℕ) ≠ (c w : ℕ) := Fin.val_ne_of_ne (c.valid hadj)
  have hcu := (c u).isLt
  have hcw := (c w).isLt
  omega

/-- Graph isomorphisms preserve local resolving neighborhoods. -/
theorem Iso.mem_localResolvingNeighborhood_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u w v : V} :
    e v ∈ H.localResolvingNeighborhood (e u) (e w) ↔ v ∈ G.localResolvingNeighborhood u w := by
  simp [e.edist_eq]

/-- Sym2-lifted local resolving neighborhood `R{e}` for an unordered pair `e : Sym2 V`. -/
def edgeLocalResolvingNeighborhood (G : SimpleGraph V) (e : Sym2 V) : Set V :=
  e.lift ⟨fun u w ↦ G.localResolvingNeighborhood u w, localResolvingNeighborhood_comm G⟩

/-- Definitional expansion of `SimpleGraph.edgeLocalResolvingNeighborhood`. -/
theorem edgeLocalResolvingNeighborhood_def (G : SimpleGraph V) (e : Sym2 V) :
    G.edgeLocalResolvingNeighborhood e =
      e.lift ⟨fun u w ↦ G.localResolvingNeighborhood u w, localResolvingNeighborhood_comm G⟩ :=
  rfl

/-- Evaluation of `SimpleGraph.edgeLocalResolvingNeighborhood` on `s(u, w)`. -/
@[simp, grind =] theorem edgeLocalResolvingNeighborhood_mk (G : SimpleGraph V) (u w : V) :
    G.edgeLocalResolvingNeighborhood s(u, w) = G.localResolvingNeighborhood u w := rfl

section FiniteNeighborhoods

variable [Fintype V]

/-- The finite set of vertices locally resolving an unordered pair `e : Sym2 V`. -/
noncomputable def localResolvingFinset (G : SimpleGraph V) (e : Sym2 V) : Finset V := by
  classical exact (Set.toFinite (G.edgeLocalResolvingNeighborhood e)).toFinset

/-- Definitional expansion of `SimpleGraph.localResolvingFinset`. -/
theorem localResolvingFinset_def (G : SimpleGraph V) (e : Sym2 V) :
    G.localResolvingFinset e =
      let : Fintype (G.edgeLocalResolvingNeighborhood e) := Fintype.ofFinite _
      (G.edgeLocalResolvingNeighborhood e).toFinset := rfl

/-- Membership characterization for `SimpleGraph.localResolvingFinset`. -/
@[simp, grind =] theorem mem_localResolvingFinset_iff {G : SimpleGraph V} {e : Sym2 V} {v : V} :
    v ∈ G.localResolvingFinset e ↔ v ∈ G.edgeLocalResolvingNeighborhood e := by
  classical simp [localResolvingFinset]

/-- The cardinality `|R{e}|` of the local resolving neighborhood of an unordered pair `e`. -/
noncomputable def localResolvingCard (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  (G.localResolvingFinset e).card

/-- Definitional expansion of `SimpleGraph.localResolvingCard`. -/
theorem localResolvingCard_def (G : SimpleGraph V) (e : Sym2 V) :
    G.localResolvingCard e = (G.localResolvingFinset e).card := rfl

/-- Every edge `e ∈ G.edgeSet` has local resolving cardinality at least `2`. -/
theorem two_le_localResolvingCard {G : SimpleGraph V} {e : G.edgeSet} :
    2 ≤ G.localResolvingCard e.val := by
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u w =>
    rw [mem_edgeSet] at hs
    have hsub : ({u, w} : Finset V) ⊆ G.localResolvingFinset s(u, w) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk]
      rcases hx with rfl | rfl
      · exact left_mem_localResolvingNeighborhood hs.ne
      · exact right_mem_localResolvingNeighborhood hs.ne
    simpa [Finset.card_pair hs.ne, localResolvingCard_def] using Finset.card_le_card hsub

/-- Upper bound `localResolvingCard G e ≤ Fintype.card V`. -/
theorem localResolvingCard_le_card (G : SimpleGraph V) (e : Sym2 V) :
    G.localResolvingCard e ≤ Fintype.card V :=
  (G.localResolvingFinset e).card_le_univ

/-- The minimum local resolving cardinality `\ell(G) = \min_{e ∈ E(G)} |R{e}|`
(`0` if `E(G) = ∅`). -/
noncomputable def minLocalResolvingCard (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k}

/-- Definitional expansion of `SimpleGraph.minLocalResolvingCard`. -/
theorem minLocalResolvingCard_def (G : SimpleGraph V) :
    G.minLocalResolvingCard = sInf {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k} := rfl

/-- The maximum local resolving cardinality `\beta(G) = \max_{e ∈ E(G)} |R{e}|`
(`0` if `E(G) = ∅`). -/
noncomputable def maxLocalResolvingCard (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k}

/-- Definitional expansion of `SimpleGraph.maxLocalResolvingCard`. -/
theorem maxLocalResolvingCard_def (G : SimpleGraph V) :
    G.maxLocalResolvingCard = sSup {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k} := rfl

/-- When `G` has an edge, `2 ≤ G.minLocalResolvingCard`. -/
theorem two_le_minLocalResolvingCard {G : SimpleGraph V} (hadj : ∃ u w : V, G.Adj u w) :
    2 ≤ G.minLocalResolvingCard := by
  obtain ⟨u, w, huw⟩ := hadj
  have hne : {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k}.Nonempty :=
    ⟨_, ⟨s(u, w), huw⟩, rfl⟩
  obtain ⟨e, he⟩ := Nat.sInf_mem hne
  rw [minLocalResolvingCard_def, ← he]
  exact two_le_localResolvingCard

/-- For every edge `e : G.edgeSet`, `G.minLocalResolvingCard ≤ G.localResolvingCard e.1`. -/
theorem minLocalResolvingCard_le (G : SimpleGraph V) (e : G.edgeSet) :
    G.minLocalResolvingCard ≤ G.localResolvingCard e.val :=
  Nat.sInf_le ⟨e, rfl⟩

/-- When `G` has an edge, `G.minLocalResolvingCard ≤ Fintype.card V`. -/
theorem minLocalResolvingCard_le_card {G : SimpleGraph V} (hadj : ∃ u w : V, G.Adj u w) :
    G.minLocalResolvingCard ≤ Fintype.card V := by
  obtain ⟨u, w, huw⟩ := hadj
  exact (G.minLocalResolvingCard_le ⟨s(u, w), huw⟩).trans (G.localResolvingCard_le_card _)

/-- For every edge `e : G.edgeSet`, `G.localResolvingCard e.1 ≤ G.maxLocalResolvingCard`. -/
theorem le_maxLocalResolvingCard (G : SimpleGraph V) (e : G.edgeSet) :
    G.localResolvingCard e.val ≤ G.maxLocalResolvingCard := by
  refine le_csSup ?_ ⟨e, rfl⟩
  exact ⟨Fintype.card V, fun k ⟨e', he'⟩ ↦ he' ▸ G.localResolvingCard_le_card e'.val⟩

/-- When `G` has an edge, `2 ≤ G.maxLocalResolvingCard`. -/
theorem two_le_maxLocalResolvingCard {G : SimpleGraph V} (hadj : ∃ u w : V, G.Adj u w) :
    2 ≤ G.maxLocalResolvingCard := by
  obtain ⟨u, w, huw⟩ := hadj
  exact (two_le_localResolvingCard (e := (⟨s(u, w), huw⟩ : G.edgeSet))).trans
    (G.le_maxLocalResolvingCard _)

/-- `G.maxLocalResolvingCard ≤ Fintype.card V`. -/
theorem maxLocalResolvingCard_le_card (G : SimpleGraph V) :
    G.maxLocalResolvingCard ≤ Fintype.card V := by
  by_cases hne : {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k}.Nonempty
  · exact csSup_le hne fun k ⟨e, he⟩ ↦ he ▸ G.localResolvingCard_le_card e.val
  · have hem : {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [maxLocalResolvingCard_def, hem]
    simp

/-- When `G` has an edge, there exists an edge `e` achieving `G.maxLocalResolvingCard`. -/
theorem exists_edge_localResolvingCard_eq_max {G : SimpleGraph V} (hadj : ∃ u w : V, G.Adj u w) :
    ∃ e : G.edgeSet, G.localResolvingCard e.val = G.maxLocalResolvingCard := by
  obtain ⟨u, w, huw⟩ := hadj
  have hne : {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k}.Nonempty :=
    ⟨_, ⟨s(u, w), huw⟩, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k} :=
    ⟨Fintype.card V, fun k ⟨e, he⟩ ↦ he ▸ G.localResolvingCard_le_card e.val⟩
  exact Nat.sSup_mem hne hbdd

/-- Graph isomorphisms preserve `localResolvingCard`. -/
@[simp] theorem Iso.localResolvingCard_map [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e : Sym2 V) :
    H.localResolvingCard (e.map f) = G.localResolvingCard e := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    symm
    refine Finset.card_nbij (fun v ↦ f v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
      (fun y hy ↦ ?_)
    · simp only [Finset.mem_coe, mem_localResolvingFinset_iff, Sym2.map_mk,
        edgeLocalResolvingNeighborhood_mk] at hv ⊢
      exact (f.mem_localResolvingNeighborhood_iff).mpr hv
    · refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      simp only [Finset.mem_coe, mem_localResolvingFinset_iff, Sym2.map_mk,
        edgeLocalResolvingNeighborhood_mk] at hy ⊢
      have hy' := (f.mem_localResolvingNeighborhood_iff (u := u) (w := w) (v := f.symm y)).mp
      rw [f.apply_symm_apply] at hy'
      exact hy' hy

end FiniteNeighborhoods

end LocalResolving

/-! ### 2. Local metric generators and local metric dimension -/

section LocalMetricDim

variable {V W : Type*}

/-- A vertex subset `S : Set V` is a *local metric generator* (local resolving set) of `G` if
every adjacent pair of vertices `u ~ w` has distinct extended distances to some `v ∈ S`. -/
def IsLocalMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u w : V⦄, G.Adj u w → ∃ v ∈ S, G.edist v u ≠ G.edist v w

/-- Definitional expansion of `SimpleGraph.IsLocalMetricGenerator`. -/
theorem isLocalMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsLocalMetricGenerator S ↔
      ∀ ⦃u w : V⦄, G.Adj u w → ∃ v ∈ S, G.edist v u ≠ G.edist v w := Iff.rfl

/-- Characterization of `SimpleGraph.IsLocalMetricGenerator` via `localResolvingNeighborhood`. -/
theorem isLocalMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsLocalMetricGenerator S ↔
      ∀ ⦃u w : V⦄, G.Adj u w → (S ∩ G.localResolvingNeighborhood u w).Nonempty := by
  simp only [IsLocalMetricGenerator, Set.Nonempty, Set.mem_inter_iff,
    mem_localResolvingNeighborhood_iff]

/-- On a connected graph, `IsLocalMetricGenerator` can be checked with natural-number `G.dist`. -/
theorem Connected.isLocalMetricGenerator_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) :
    G.IsLocalMetricGenerator S ↔
      ∀ ⦃u w : V⦄, G.Adj u w → ∃ v ∈ S, G.dist v u ≠ G.dist v w := by
  refine forall₃_congr fun u w _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← (hconn v u).coe_dist_eq_edist, ← (hconn v w).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- Any superset of a local metric generator is a local metric generator. -/
theorem IsLocalMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsLocalMetricGenerator S) : G.IsLocalMetricGenerator T := fun _ _ huw ↦
  let ⟨v, hv, hne⟩ := hS huw
  ⟨v, hST hv, hne⟩

/-- The full vertex set `Set.univ` is always a local metric generator of `G`. -/
theorem isLocalMetricGenerator_univ (G : SimpleGraph V) :
    G.IsLocalMetricGenerator (Set.univ : Set V) := fun u _ huw ↦
  ⟨u, Set.mem_univ u, left_mem_localResolvingNeighborhood huw.ne⟩

/-- The *local metric dimension* `G.localMetricDim`, defined as the minimum cardinality of a finite
local metric generator of `G`. -/
noncomputable def localMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsLocalMetricGenerator (S : Set V)}

/-- Definitional expansion of `SimpleGraph.localMetricDim`. -/
theorem localMetricDim_def (G : SimpleGraph V) :
    G.localMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsLocalMetricGenerator (S : Set V)} := rfl

/-- Every finite graph admits a finite local metric generator of cardinality `G.localMetricDim`. -/
theorem exists_finset_card_eq_localMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.localMetricDim ∧ G.IsLocalMetricGenerator (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show G.localMetricDim ∈
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsLocalMetricGenerator (S : Set V)} from
    Nat.sInf_mem ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      simpa using G.isLocalMetricGenerator_univ⟩

/-- Any finite local metric generator `S` yields `G.localMetricDim ≤ S.card`. -/
theorem localMetricDim_le_of_isLocalMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsLocalMetricGenerator (S : Set V)) : G.localMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Any finite graph has `G.localMetricDim ≤ Fintype.card V`. -/
theorem localMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.localMetricDim ≤ Fintype.card V :=
  (localMetricDim_le_of_isLocalMetricGenerator (S := Finset.univ)
    (by simpa using G.isLocalMetricGenerator_univ)).trans_eq Finset.card_univ

/-- Any finite graph with at least one edge has `1 ≤ G.localMetricDim`. -/
theorem one_le_localMetricDim_of_exists_adj [Finite V] {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) : 1 ≤ G.localMetricDim := by
  obtain ⟨u, w, huw⟩ := hadj
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localMetricDim
  obtain ⟨v, hv, -⟩ := hS huw
  exact hcard ▸ Finset.card_pos.mpr ⟨v, hv⟩

/-- Graph isomorphisms preserve local metric generators. -/
theorem Iso.isLocalMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : H.IsLocalMetricGenerator (e '' S) ↔ G.IsLocalMetricGenerator S := by
  refine ⟨fun h u w huw ↦ ?_, fun h u w huw ↦ ?_⟩
  · obtain ⟨y, ⟨v, hv, rfl⟩, hne⟩ := h (e.map_adj_iff.mpr huw)
    exact ⟨v, hv, by simpa using hne⟩
  · obtain ⟨v, hv, hne⟩ := h (e.symm.map_adj_iff.mpr huw)
    refine ⟨e v, Set.mem_image_of_mem e hv, ?_⟩
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply w, e.edist_eq, e.edist_eq]
    exact hne

/-- Graph isomorphisms preserve `localMetricDim`. -/
theorem Iso.localMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.localMetricDim = H.localMetricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image e, Finset.card_image_of_injective S e.injective,
      by rw [Finset.coe_image]; exact e.isLocalMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image e.symm, Finset.card_image_of_injective T e.symm.injective,
      by rw [Finset.coe_image]; exact e.symm.isLocalMetricGenerator_iff.mpr hT⟩

end LocalMetricDim

/-! ### 3. Local resolving functions, local fractional metric dimension, and strong LP duality -/

section LocalFractional

variable {V W : Type*} [Fintype V]

/-- A function `ζ : V → ℝ` is a *local resolving function* of `G` if `0 ≤ ζ v ≤ 1` for every
vertex `v` and `1 ≤ ∑ v ∈ G.localResolvingFinset e.1, ζ v` for every edge `e : G.edgeSet`. -/
def IsLocalResolvingFun (G : SimpleGraph V) (ζ : V → ℝ) : Prop :=
  (∀ v : V, ζ v ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ e : G.edgeSet, (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset e.val, ζ v

/-- Definitional expansion of `SimpleGraph.IsLocalResolvingFun`. -/
theorem isLocalResolvingFun_def (G : SimpleGraph V) (ζ : V → ℝ) :
    G.IsLocalResolvingFun ζ ↔
      (∀ v : V, ζ v ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ e : G.edgeSet, (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset e.val, ζ v := Iff.rfl

/-- Explicit component characterization of `SimpleGraph.IsLocalResolvingFun`. -/
@[simp, grind =] theorem isLocalResolvingFun_iff (G : SimpleGraph V) (ζ : V → ℝ) :
    G.IsLocalResolvingFun ζ ↔
      (∀ v : V, 0 ≤ ζ v ∧ ζ v ≤ 1) ∧
        ∀ ⦃u w : V⦄, G.Adj u w →
          (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset s(u, w), ζ v := by
  refine and_congr Iff.rfl ⟨fun h u w huw ↦ h ⟨s(u, w), huw⟩, fun h ⟨s, hs⟩ ↦ ?_⟩
  induction s using Sym2.ind with
  | _ u w => exact h (G.mem_edgeSet.mp hs)

/-- Nonnegativity projection for a local resolving function. -/
theorem IsLocalResolvingFun.nonneg {G : SimpleGraph V} {ζ : V → ℝ}
    (hζ : G.IsLocalResolvingFun ζ) (v : V) : 0 ≤ ζ v := (hζ.1 v).1

/-- Unit upper-bound projection for a local resolving function. -/
theorem IsLocalResolvingFun.le_one {G : SimpleGraph V} {ζ : V → ℝ}
    (hζ : G.IsLocalResolvingFun ζ) (v : V) : ζ v ≤ 1 := (hζ.1 v).2

/-- Edge-sum projection for a local resolving function. -/
theorem IsLocalResolvingFun.one_le_sum {G : SimpleGraph V} {ζ : V → ℝ}
    (hζ : G.IsLocalResolvingFun ζ) (e : G.edgeSet) :
    (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset e.val, ζ v := hζ.2 e

/-- The constant function `1` is always a local resolving function. -/
theorem isLocalResolvingFun_one (G : SimpleGraph V) :
    G.IsLocalResolvingFun (fun _ : V ↦ (1 : ℝ)) := by
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun e ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (by have := two_le_localResolvingCard (e := e); omega :
    1 ≤ G.localResolvingCard e.val)

/-- Indicator function of a finite local metric generator is a local resolving function. -/
theorem IsLocalMetricGenerator.isLocalResolvingFun_indicator [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsLocalMetricGenerator (S : Set V)) :
    G.IsLocalResolvingFun (fun v : V ↦ if v ∈ S then (1 : ℝ) else 0) := by
  refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · by_cases hv : v ∈ S <;> simp [hv]
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u w =>
      obtain ⟨v, hvS, hvne⟩ := hS (G.mem_edgeSet.mp hs)
      have hmem : v ∈ G.localResolvingFinset s(u, w) := by
        rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk]
        exact hvne
      have hle : (if v ∈ S then (1 : ℝ) else 0) ≤
          ∑ x ∈ G.localResolvingFinset s(u, w), if x ∈ S then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun x : V ↦ if x ∈ S then (1 : ℝ) else 0)
          (fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]) hmem
      calc
        (1 : ℝ) = if v ∈ S then (1 : ℝ) else 0 := by simp [Finset.mem_coe.mp hvS]
        _ ≤ ∑ x ∈ G.localResolvingFinset s(u, w), if x ∈ S then (1 : ℝ) else 0 := hle

/-- The *local fractional metric dimension* `G.localFracMetricDim`, defined as the infimum of
`∑ v : V, ζ v` over all local resolving functions `ζ : V → ℝ`. -/
noncomputable def localFracMetricDim (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ ζ : V → ℝ, G.IsLocalResolvingFun ζ ∧ ∑ v : V, ζ v = r}

/-- Definitional expansion of `SimpleGraph.localFracMetricDim`. -/
theorem localFracMetricDim_def (G : SimpleGraph V) :
    G.localFracMetricDim =
      sInf {r : ℝ | ∃ ζ : V → ℝ, G.IsLocalResolvingFun ζ ∧ ∑ v : V, ζ v = r} := rfl

/-- Any local resolving function `ζ` gives the upper bound `G.localFracMetricDim ≤ ∑ v, ζ v`. -/
theorem localFracMetricDim_le_of_isLocalResolvingFun {G : SimpleGraph V} {ζ : V → ℝ}
    (hζ : G.IsLocalResolvingFun ζ) : G.localFracMetricDim ≤ ∑ v : V, ζ v :=
  csInf_le ⟨0, fun _ ⟨_, hf, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun v _ ↦ hf.nonneg v⟩ ⟨ζ, hζ, rfl⟩

/-- Lower bound principle for `SimpleGraph.localFracMetricDim`. -/
theorem le_localFracMetricDim_of_forall {G : SimpleGraph V} {c : ℝ}
    (hc : ∀ ζ : V → ℝ, G.IsLocalResolvingFun ζ → c ≤ ∑ v : V, ζ v) :
    c ≤ G.localFracMetricDim :=
  le_csInf ⟨_, _, G.isLocalResolvingFun_one, rfl⟩ fun _ ⟨ζ, hζ, hr⟩ ↦ hr ▸ hc ζ hζ

/-- Nonnegativity of `SimpleGraph.localFracMetricDim`. -/
theorem localFracMetricDim_nonneg (G : SimpleGraph V) : 0 ≤ G.localFracMetricDim :=
  le_localFracMetricDim_of_forall fun _ hζ ↦ Finset.sum_nonneg fun v _ ↦ hζ.nonneg v

/-- `G.localFracMetricDim` is at most `Fintype.card V`. -/
theorem localFracMetricDim_le_card (G : SimpleGraph V) :
    G.localFracMetricDim ≤ Fintype.card V := by
  simpa using G.localFracMetricDim_le_of_isLocalResolvingFun G.isLocalResolvingFun_one

/-- `G.localFracMetricDim` is at most `G.localMetricDim`. -/
theorem localFracMetricDim_le_localMetricDim (G : SimpleGraph V) :
    G.localFracMetricDim ≤ G.localMetricDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localMetricDim
  have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hS.isLocalResolvingFun_indicator
  have hsum : (∑ v : V, if v ∈ S then (1 : ℝ) else 0) = S.card := by
    simp [Finset.sum_ite_mem]
  rw [hsum, hcard] at hle
  exact hle

/-- The finite set of edges `e` whose local resolving neighborhood contains `v`. -/
noncomputable def resolvingEdgeFinset (G : SimpleGraph V) (v : V) : Finset G.edgeSet := by
  classical
  exact (Set.toFinite {e : G.edgeSet | v ∈ G.edgeLocalResolvingNeighborhood e.val}).toFinset

/-- Definitional expansion of `SimpleGraph.resolvingEdgeFinset`. -/
theorem resolvingEdgeFinset_def (G : SimpleGraph V) (v : V) :
    G.resolvingEdgeFinset v =
      let : Fintype {e : G.edgeSet | v ∈ G.edgeLocalResolvingNeighborhood e.val} :=
        Fintype.ofFinite _
      {e : G.edgeSet | v ∈ G.edgeLocalResolvingNeighborhood e.val}.toFinset := rfl

/-- Membership characterization for `SimpleGraph.resolvingEdgeFinset`. -/
@[simp, grind =] theorem mem_resolvingEdgeFinset_iff {G : SimpleGraph V} {v : V}
    {e : G.edgeSet} :
    e ∈ G.resolvingEdgeFinset v ↔ v ∈ G.edgeLocalResolvingNeighborhood e.val := by
  classical simp [resolvingEdgeFinset]

/-- Dual packing predicate for local fractional metric dimension: an edge weight `y : G.edgeSet → ℝ`
with `0 ≤ y e` for every edge `e` and `∑ e ∈ G.resolvingEdgeFinset v, y e ≤ 1` for every vertex
`v`. -/
def IsLocalResolvingDual (G : SimpleGraph V) (y : G.edgeSet → ℝ) : Prop :=
  (∀ e : G.edgeSet, 0 ≤ y e) ∧ ∀ v : V, ∑ e ∈ G.resolvingEdgeFinset v, y e ≤ 1

/-- Definitional expansion of `SimpleGraph.IsLocalResolvingDual`. -/
theorem isLocalResolvingDual_def (G : SimpleGraph V) (y : G.edgeSet → ℝ) :
    G.IsLocalResolvingDual y ↔
      (∀ e : G.edgeSet, 0 ≤ y e) ∧ ∀ v : V, ∑ e ∈ G.resolvingEdgeFinset v, y e ≤ 1 :=
  Iff.rfl

/-- **Weak LP duality** (pointwise): any dual packing `y` has total weight at most any local
resolving function `ζ`. -/
theorem IsLocalResolvingDual.sum_le_sum_of_isLocalResolvingFun {G : SimpleGraph V}
    [Fintype G.edgeSet] {y : G.edgeSet → ℝ} {ζ : V → ℝ}
    (hy : G.IsLocalResolvingDual y) (hζ : G.IsLocalResolvingFun ζ) :
    ∑ e : G.edgeSet, y e ≤ ∑ v : V, ζ v := by
  classical
  calc
    ∑ e : G.edgeSet, y e
        ≤ ∑ e : G.edgeSet, y e * ∑ v ∈ G.localResolvingFinset e.val, ζ v := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      simpa using mul_le_mul_of_nonneg_left (hζ.one_le_sum e) (hy.1 e)
    _ = ∑ e : G.edgeSet, ∑ v : V,
          if v ∈ G.localResolvingFinset e.val then y e * ζ v else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    _ = ∑ v : V, ζ v * ∑ e ∈ G.resolvingEdgeFinset v, y e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) fun e _ ↦ mul_comm _ _
    _ ≤ ∑ v : V, ζ v := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simpa using mul_le_mul_of_nonneg_left (hy.2 v) (hζ.nonneg v)

/-- Any dual packing `y` gives a lower bound `∑ e, y e ≤ G.localFracMetricDim`. -/
theorem le_localFracMetricDim_of_isLocalResolvingDual {G : SimpleGraph V} [Fintype G.edgeSet]
    {y : G.edgeSet → ℝ} (hy : G.IsLocalResolvingDual y) :
    ∑ e : G.edgeSet, y e ≤ G.localFracMetricDim :=
  le_localFracMetricDim_of_forall fun _ hζ ↦ hy.sum_le_sum_of_isLocalResolvingFun hζ

section DualityStrong

private noncomputable def localResolvingMatrix (G : SimpleGraph V) :
    Matrix G.edgeSet V ℝ := by
  classical exact Matrix.of fun e v ↦ if v ∈ G.localResolvingFinset e.val then 1 else 0

private lemma localResolvingMatrix_mulVec (G : SimpleGraph V) (x : V → ℝ) (e : G.edgeSet) :
    (localResolvingMatrix G *ᵥ x) e = ∑ v ∈ G.localResolvingFinset e.val, x v := by
  classical
  simp only [Matrix.mulVec, dotProduct, localResolvingMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl

private lemma localResolvingMatrix_transpose_mulVec (G : SimpleGraph V) [Fintype G.edgeSet]
    (y : G.edgeSet → ℝ) (v : V) :
    ((localResolvingMatrix G)ᵀ *ᵥ y) v = ∑ e ∈ G.resolvingEdgeFinset v, y e := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, localResolvingMatrix,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

/-- **Strong LP duality** (coupled attainment): every finite simple graph admits a local resolving
function `ζ` and a dual edge packing `y` attaining equal total weights. -/
theorem exists_isLocalResolvingFun_and_isLocalResolvingDual_sum_eq (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ (ζ : V → ℝ) (y : G.edgeSet → ℝ),
      G.IsLocalResolvingFun ζ ∧ G.IsLocalResolvingDual y ∧ ∑ v : V, ζ v = ∑ e : G.edgeSet, y e := by
  classical
  let A := localResolvingMatrix G
  let onesE : G.edgeSet → ℝ := fun _ ↦ 1
  let onesV : V → ℝ := fun _ ↦ 1
  have hP : ∃ x : V → ℝ, LinearProgramming.IsIneqPrimalFeasible A onesE x := by
    refine ⟨onesV, LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun e ↦ ?_, fun _ ↦ zero_le_one⟩⟩
    dsimp [A, onesE, onesV]
    rw [localResolvingMatrix_mulVec]
    exact (G.isLocalResolvingFun_one).one_le_sum e
  have hD : ∃ y : G.edgeSet → ℝ, LinearProgramming.IsIneqDualFeasible A onesV y := by
    refine ⟨0, LinearProgramming.isIneqDualFeasible_iff.mpr ⟨fun v ↦ ?_, fun _ ↦ le_rfl⟩⟩
    dsimp [A, onesV]
    rw [localResolvingMatrix_transpose_mulVec]
    simp
  obtain ⟨x, y, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hxFeas := hxOpt.isIneqPrimalFeasible
  have hyFeas := hyOpt.isIneqDualFeasible
  let ζ : V → ℝ := fun v ↦ min (x v) 1
  have hζ : G.IsLocalResolvingFun ζ := by
    refine ⟨fun v ↦ ⟨le_min (hxFeas.nonneg v) zero_le_one, min_le_right _ _⟩, fun e ↦ ?_⟩
    by_cases hge : ∃ u ∈ G.localResolvingFinset e.val, 1 ≤ x u
    · obtain ⟨u, hu, hux⟩ := hge
      have hζu : ζ u = 1 := min_eq_right hux
      rw [← hζu]
      exact Finset.single_le_sum (fun w _ ↦ le_min (hxFeas.nonneg w) zero_le_one) hu
    · push Not at hge
      have hcongr : (∑ v ∈ G.localResolvingFinset e.val, ζ v) =
          ∑ v ∈ G.localResolvingFinset e.val, x v :=
        Finset.sum_congr rfl fun v hv ↦ min_eq_left (hge v hv).le
      rw [hcongr, ← localResolvingMatrix_mulVec]
      exact hxFeas.le_mulVec e
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨hyFeas.nonneg, fun v ↦ ?_⟩
    rw [← localResolvingMatrix_transpose_mulVec]
    exact hyFeas.le v
  have hsum_eq : ∑ v : V, ζ v = ∑ e : G.edgeSet, y e := by
    have hlow : ∑ e : G.edgeSet, y e ≤ ∑ v : V, ζ v := hy.sum_le_sum_of_isLocalResolvingFun hζ
    have hupp : ∑ v : V, ζ v ≤ ∑ v : V, x v := Finset.sum_le_sum fun v _ ↦ min_le_left (x v) 1
    have hxy : ∑ v : V, x v = ∑ e : G.edgeSet, y e := by
      simpa [onesV, onesE, dotProduct] using hEq
    exact le_antisymm (hupp.trans_eq hxy) hlow
  exact ⟨ζ, y, hζ, hy, hsum_eq⟩

/-- Every finite simple graph attains `G.localFracMetricDim` at some local resolving function. -/
theorem exists_isLocalResolvingFun_sum_eq_localFracMetricDim (G : SimpleGraph V) :
    ∃ ζ : V → ℝ, G.IsLocalResolvingFun ζ ∧ ∑ v : V, ζ v = G.localFracMetricDim := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨ζ, _, hζ, hy, hEq⟩ := G.exists_isLocalResolvingFun_and_isLocalResolvingDual_sum_eq
  exact ⟨ζ, hζ, le_antisymm (hEq ▸ le_localFracMetricDim_of_isLocalResolvingDual hy)
    (G.localFracMetricDim_le_of_isLocalResolvingFun hζ)⟩

/-- Every finite simple graph attains `G.localFracMetricDim` at some dual packing `y`. -/
theorem exists_isLocalResolvingDual_sum_eq_localFracMetricDim (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ y : G.edgeSet → ℝ, G.IsLocalResolvingDual y ∧
      ∑ e : G.edgeSet, y e = G.localFracMetricDim := by
  obtain ⟨ζ, y, hζ, hy, hEq⟩ := G.exists_isLocalResolvingFun_and_isLocalResolvingDual_sum_eq
  exact ⟨y, hy, le_antisymm (le_localFracMetricDim_of_isLocalResolvingDual hy)
    (hEq ▸ G.localFracMetricDim_le_of_isLocalResolvingFun hζ)⟩

end DualityStrong

private lemma iso_localFracMetricDim_le [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.localFracMetricDim ≤ H.localFracMetricDim := by
  classical
  obtain ⟨ζ, hζ, hsum⟩ := H.exists_isLocalResolvingFun_sum_eq_localFracMetricDim
  have hζG : G.IsLocalResolvingFun (ζ ∘ e) := by
    refine ⟨fun a ↦ hζ.1 (e a), fun ⟨s, hs⟩ ↦ ?_⟩
    induction s using Sym2.ind with
    | _ u w =>
      have hadj : H.Adj (e u) (e w) := e.map_adj_iff.mpr (G.mem_edgeSet.mp hs)
      have hsub := hζ.2 ⟨s(e u, e w), hadj⟩
      refine hsub.trans_eq ?_
      refine Finset.sum_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ h ↦ e.symm.injective h) (fun x hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩)
        (fun y _ ↦ by simp)
      · rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk] at hy ⊢
        have h' := (e.mem_localResolvingNeighborhood_iff (u := u) (w := w) (v := e.symm y)).mp
        rw [e.apply_symm_apply] at h'
        exact h' hy
      · rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk] at hx ⊢
        exact (e.mem_localResolvingNeighborhood_iff).mpr hx
  have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζG
  rwa [Fintype.sum_equiv e.toEquiv (fun v ↦ (ζ ∘ e) v) ζ fun _ ↦ rfl, hsum] at hle

/-- Graph isomorphisms preserve `localFracMetricDim`. -/
theorem Iso.localFracMetricDim_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.localFracMetricDim = H.localFracMetricDim :=
  le_antisymm (iso_localFracMetricDim_le e) (iso_localFracMetricDim_le e.symm)

end LocalFractional

/-! ### 4. Classical upper/lower bounds and bipartite characterization -/

section ClassicalBounds

variable {V : Type*} [Fintype V]

/-- When `G` has at least one edge, `1 ≤ G.localFracMetricDim`. -/
theorem one_le_localFracMetricDim_of_exists_adj {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) : (1 : ℝ) ≤ G.localFracMetricDim := by
  obtain ⟨u, w, huw⟩ := hadj
  refine le_localFracMetricDim_of_forall fun ζ hζ ↦ ?_
  calc
    (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset s(u, w), ζ v := hζ.one_le_sum ⟨s(u, w), huw⟩
    _ ≤ ∑ v : V, ζ v := Finset.sum_le_univ_sum_of_nonneg hζ.nonneg

/-- Upper bound `G.localFracMetricDim ≤ Fintype.card V / G.minLocalResolvingCard` when `G` has
an edge. -/
theorem localFracMetricDim_le_card_div_minLocalResolvingCard {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) :
    G.localFracMetricDim ≤ (Fintype.card V : ℝ) / (G.minLocalResolvingCard : ℝ) := by
  have hℓ2 : 2 ≤ G.minLocalResolvingCard := G.two_le_minLocalResolvingCard hadj
  have hℓ_pos : (0 : ℝ) < (G.minLocalResolvingCard : ℝ) := by exact_mod_cast (by omega : 0 < _)
  let c : ℝ := 1 / (G.minLocalResolvingCard : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one hℓ_pos]
    exact_mod_cast (by omega : 1 ≤ G.minLocalResolvingCard)
  have hζ : G.IsLocalResolvingFun (fun _ : V ↦ c) := by
    refine ⟨fun _ ↦ ⟨hc0, hc1⟩, fun e ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (G.minLocalResolvingCard : ℝ) ≤ (G.localResolvingCard e.val : ℝ) := by
      exact_mod_cast G.minLocalResolvingCard_le e
    change 1 ≤ (G.localResolvingCard e.val : ℝ) * (1 / (G.minLocalResolvingCard : ℝ))
    rw [mul_one_div, le_div_iff₀ hℓ_pos]
    simpa using hcard
  have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at hle
  exact hle

/-- Lower bound `n / (n - G.localMetricDim + 1) ≤ G.localFracMetricDim` when `G` has an edge. -/
theorem card_div_sub_localMetricDim_le_localFracMetricDim {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) :
    (Fintype.card V : ℝ) / ((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ) ≤
      G.localFracMetricDim := by
  classical
  set n := Fintype.card V
  set k := G.localMetricDim
  have hk1 : 1 ≤ k := G.one_le_localMetricDim_of_exists_adj hadj
  have hkn : k ≤ n := G.localMetricDim_le_card
  have hden_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k + 1)
  refine le_localFracMetricDim_of_forall fun ζ hζ ↦ ?_
  by_cases hk_eq1 : k = 1
  · have hsum : (1 : ℝ) ≤ ∑ v : V, ζ v := by
      obtain ⟨u, w, huw⟩ := hadj
      exact (hζ.one_le_sum ⟨s(u, w), huw⟩).trans (Finset.sum_le_univ_sum_of_nonneg hζ.nonneg)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrat : (n : ℝ) / ((n - k + 1 : ℕ) : ℝ) = 1 := by
      rw [hk_eq1, Nat.sub_add_cancel (hk1.trans hkn), div_self hn_pos.ne']
    exact hrat ▸ hsum
  · have hk2 : 2 ≤ k := by omega
    have hpow_ne : (Finset.univ.powersetCard (k - 1) : Finset (Finset V)).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; omega)
    obtain ⟨T, hT_mem, hT_max⟩ :=
      Finset.exists_max_image (Finset.univ.powersetCard (k - 1)) (fun S ↦ ∑ v ∈ S, ζ v) hpow_ne
    have hT_card : T.card = k - 1 := (Finset.mem_powersetCard.mp hT_mem).2
    have hnot_gen : ¬ G.IsLocalMetricGenerator (T : Set V) := by
      intro hgen
      have hle := G.localMetricDim_le_of_isLocalMetricGenerator hgen
      omega
    rw [isLocalMetricGenerator_iff] at hnot_gen
    push Not at hnot_gen
    obtain ⟨u, w, huw, hdisj⟩ := hnot_gen
    have hR_sub : G.localResolvingFinset s(u, w) ⊆ Finset.univ \ T := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT ↦ ?_⟩
      have hxR : x ∈ G.localResolvingNeighborhood u w := by
        simpa [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk] using hx
      have hne : ((T : Set V) ∩ G.localResolvingNeighborhood u w).Nonempty := ⟨x, hxT, hxR⟩
      exact Set.ne_empty_iff_nonempty.mpr hne hdisj
    have hR_ne : (G.localResolvingFinset s(u, w)).Nonempty :=
      ⟨u, by rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk]
             exact left_mem_localResolvingNeighborhood huw.ne⟩
    obtain ⟨w₀, hw₀_R, hw₀_max⟩ := Finset.exists_max_image (G.localResolvingFinset s(u, w)) ζ hR_ne
    have hw₀_notT : w₀ ∉ T := (Finset.mem_sdiff.mp (hR_sub hw₀_R)).2
    have hw₀_lb : (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ≤ ζ w₀ := by
      have h1 : (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset s(u, w), ζ v := hζ.one_le_sum ⟨s(u, w), huw⟩
      have h2 : ∑ v ∈ G.localResolvingFinset s(u, w), ζ v ≤
          ∑ _ ∈ G.localResolvingFinset s(u, w), ζ w₀ :=
        Finset.sum_le_sum fun v hv ↦ hw₀_max v hv
      have h3 : (G.localResolvingFinset s(u, w)).card ≤ n - k + 1 := by
        calc
          (G.localResolvingFinset s(u, w)).card ≤ (Finset.univ \ T).card :=
            Finset.card_le_card hR_sub
          _ = n - (k - 1) := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT_card]
          _ = n - k + 1 := by omega
      have h4 : ((G.localResolvingFinset s(u, w)).card : ℝ) * ζ w₀ ≤
          ((n - k + 1 : ℕ) : ℝ) * ζ w₀ := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (hζ.nonneg w₀)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      rw [div_le_iff₀ hden_pos]
      linarith
    have hT_le : ∀ t ∈ T, ζ w₀ ≤ ζ t := by
      intro t htT
      let T' := insert w₀ (T.erase t)
      have hT'_card : T'.card = k - 1 := by
        have hnot : w₀ ∉ T.erase t := fun h ↦ hw₀_notT (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem htT, hT_card]
        omega
      have hT'_mem : T' ∈ Finset.univ.powersetCard (k - 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'_card⟩
      have hsum_le := hT_max T' hT'_mem
      have hnot : w₀ ∉ T.erase t := fun h ↦ hw₀_notT (Finset.mem_of_mem_erase h)
      have h1 : ∑ v ∈ T', ζ v = ζ w₀ + ∑ v ∈ T.erase t, ζ v :=
        Finset.sum_insert hnot
      have h2 : ∑ v ∈ T, ζ v = ζ t + ∑ v ∈ T.erase t, ζ v :=
        (Finset.add_sum_erase T ζ htT).symm
      linarith
    have hT_sum : ((k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ) ≤ ∑ t ∈ T, ζ t := by
      calc
        ((k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)
            = ∑ _ ∈ T, ((1 : ℝ) / ((n - k + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, hT_card, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ t ∈ T, ζ t := Finset.sum_le_sum fun t ht ↦ hw₀_lb.trans (hT_le t ht)
    have hR_sum : (1 : ℝ) ≤ ∑ v ∈ G.localResolvingFinset s(u, w), ζ v :=
      hζ.one_le_sum ⟨s(u, w), huw⟩
    have hdisj_T_R : Disjoint T (G.localResolvingFinset s(u, w)) := by
      rw [Finset.disjoint_left]
      intro x hxT hxR
      exact (Finset.mem_sdiff.mp (hR_sub hxR)).2 hxT
    have hunion_sum : ∑ v ∈ T ∪ G.localResolvingFinset s(u, w), ζ v =
        (∑ t ∈ T, ζ t) + ∑ v ∈ G.localResolvingFinset s(u, w), ζ v :=
      Finset.sum_union hdisj_T_R
    have hall_le : ∑ v ∈ T ∪ G.localResolvingFinset s(u, w), ζ v ≤ ∑ v : V, ζ v :=
      Finset.sum_le_univ_sum_of_nonneg hζ.nonneg
    have hnat_sum : ((n : ℝ)) = ((k - 1 : ℕ) : ℝ) + ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n = (k - 1) + (n - k + 1))
    calc
      (n : ℝ) / ((n - k + 1 : ℕ) : ℝ)
          = ((k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ) + 1 := by
        rw [hnat_sum, add_div, div_self hden_pos.ne']
      _ ≤ (∑ t ∈ T, ζ t) + ∑ v ∈ G.localResolvingFinset s(u, w), ζ v := by linarith
      _ ≤ ∑ v : V, ζ v := by linarith

/-- **Bipartite characterization**: on a connected finite graph with `2 ≤ Fintype.card V`,
`G.localFracMetricDim = 1` if and only if `G.IsBipartite`. -/
theorem Connected.localFracMetricDim_eq_one_iff_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.localFracMetricDim = 1 ↔ G.IsBipartite := by
  classical
  have hadj : ∃ u w : V, G.Adj u w := by
    have h1lt : 1 < Fintype.card V := by omega
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h1lt
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact (huv rfl).elim
    | cons hab _ => exact ⟨u, _, hab⟩
  constructor
  · intro h1
    obtain ⟨ζ, hζ, hsum⟩ := G.exists_isLocalResolvingFun_sum_eq_localFracMetricDim
    rw [h1] at hsum
    have hex : ∃ v₀ : V, 0 < ζ v₀ := by
      by_contra hnot
      push Not at hnot
      have hle0 : ∑ v : V, ζ v ≤ 0 := Finset.sum_nonpos fun v _ ↦ hnot v
      linarith
    obtain ⟨v₀, hv₀⟩ := hex
    have hv₀_mem : ∀ ⦃u w : V⦄, G.Adj u w → G.dist v₀ u ≠ G.dist v₀ w := by
      intro u w huw heq
      have hnot : v₀ ∉ G.localResolvingFinset s(u, w) := by
        rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk,
          hconn.mem_localResolvingNeighborhood_iff_dist]
        exact not_not.mpr heq
      have hR_le : ∑ v ∈ G.localResolvingFinset s(u, w), ζ v ≤
          ∑ v ∈ Finset.univ.erase v₀, ζ v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩)
          fun v _ _ ↦ hζ.nonneg v
      have hfull : ∑ v ∈ Finset.univ.erase v₀, ζ v + ζ v₀ = ∑ v : V, ζ v :=
        Finset.sum_erase_add Finset.univ ζ (Finset.mem_univ v₀)
      have h1_le := hζ.one_le_sum ⟨s(u, w), huw⟩
      linarith
    refine ⟨Coloring.mk (fun x : V ↦ if G.dist v₀ x % 2 = 0 then (0 : Fin 2) else 1) ?_⟩
    intro u w huw
    have hdiff := huw.diff_dist_adj (u := v₀)
    have hne := hv₀_mem huw
    have hcases : G.dist v₀ u = G.dist v₀ w + 1 ∨ G.dist v₀ w = G.dist v₀ u + 1 := by
      rcases hdiff with h | h | h
      · exact absurd h.symm hne
      · omega
      · omega
    rcases hcases with h | h <;> rw [h] <;> split_ifs with h1 h2 <;> simp_all <;> omega
  · intro hbip
    have hle1 : G.localFracMetricDim ≤ 1 := by
      have hℓ : G.minLocalResolvingCard = Fintype.card V := by
        refine le_antisymm (G.minLocalResolvingCard_le_card hadj) ?_
        obtain ⟨u, w, huw⟩ := hadj
        have hne : {k : ℕ | ∃ e : G.edgeSet, G.localResolvingCard e.val = k}.Nonempty :=
          ⟨_, ⟨s(u, w), huw⟩, rfl⟩
        obtain ⟨⟨s, hs⟩, he⟩ := Nat.sInf_mem hne
        rw [minLocalResolvingCard_def, ← he]
        induction s using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hs
          have huniv := hbip.localResolvingNeighborhood_eq_univ hconn hab
          have hfin : G.localResolvingFinset s(a, b) = Finset.univ := by
            ext x
            simp [mem_localResolvingFinset_iff, huniv]
          rw [localResolvingCard_def, hfin, Finset.card_univ]
      have hbound := G.localFracMetricDim_le_card_div_minLocalResolvingCard hadj
      rw [hℓ, div_self (by exact_mod_cast (by omega : Fintype.card V ≠ 0))] at hbound
      exact hbound
    exact le_antisymm hle1 (G.one_le_localFracMetricDim_of_exists_adj hadj)

/-- For a graph `G`, the *resolving degree* of vertex `v` is the number of edges `e` whose local
resolving neighborhood contains `v`. -/
noncomputable def resolvingDegree (G : SimpleGraph V) (v : V) : ℕ :=
  (G.resolvingEdgeFinset v).card

/-- Definitional expansion of `SimpleGraph.resolvingDegree`. -/
theorem resolvingDegree_def (G : SimpleGraph V) (v : V) :
    G.resolvingDegree v = (G.resolvingEdgeFinset v).card := rfl

/-- Sum of resolving degrees over all vertices equals sum of `localResolvingCard` over all edges. -/
theorem sum_resolvingDegree_eq_sum_localResolvingCard (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∑ v : V, G.resolvingDegree v = ∑ e : G.edgeSet, G.localResolvingCard e.val := by
  classical
  simp only [resolvingDegree_def, localResolvingCard_def, Finset.card_eq_sum_ones]
  have h1 : ∀ v : V, ∑ _ ∈ G.resolvingEdgeFinset v, (1 : ℕ) =
      ∑ e : G.edgeSet, if v ∈ G.localResolvingFinset e.val then 1 else 0 := by
    intro v
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  have h2 : ∀ e : G.edgeSet, ∑ _ ∈ G.localResolvingFinset e.val, (1 : ℕ) =
      ∑ v : V, if v ∈ G.localResolvingFinset e.val then 1 else 0 := by
    intro e
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Unconditional lower bound in terms of minimum/maximum resolving degree and
`G.maxLocalResolvingCard`:
`(min_v resolvingDegree / max_v resolvingDegree) * (n / β(G)) ≤ G.localFracMetricDim`. -/
theorem resolvingDegree_ratio_mul_le_localFracMetricDim {G : SimpleGraph V}
    (hadj : ∃ u w : V, G.Adj u w) :
    ∀ v_min : V, (∀ v : V, G.resolvingDegree v_min ≤ G.resolvingDegree v) →
    ∀ v_max : V, (∀ v : V, G.resolvingDegree v ≤ G.resolvingDegree v_max) →
      ((G.resolvingDegree v_min : ℝ) / (G.resolvingDegree v_max : ℝ)) *
        ((Fintype.card V : ℝ) / (G.maxLocalResolvingCard : ℝ)) ≤ G.localFracMetricDim := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  intro v_min hmin v_max hmax
  by_cases hmax0 : G.resolvingDegree v_max = 0
  · simp [hmax0, G.localFracMetricDim_nonneg]
  · have hmax_pos : (0 : ℝ) < (G.resolvingDegree v_max : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hmax0
    have hy : G.IsLocalResolvingDual (fun _ : G.edgeSet ↦ 1 / (G.resolvingDegree v_max : ℝ)) := by
      refine ⟨fun _ ↦ by positivity, fun v ↦ ?_⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hmax_pos]
      exact_mod_cast hmax v
    have hdual := G.le_localFracMetricDim_of_isLocalResolvingDual hy
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at hdual
    have hsum_ineq : Fintype.card V * G.resolvingDegree v_min ≤
        Fintype.card G.edgeSet * G.maxLocalResolvingCard := by
      calc
        Fintype.card V * G.resolvingDegree v_min
            = ∑ _ : V, G.resolvingDegree v_min := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ v : V, G.resolvingDegree v := Finset.sum_le_sum fun v _ ↦ hmin v
        _ = ∑ e : G.edgeSet, G.localResolvingCard e.val :=
            G.sum_resolvingDegree_eq_sum_localResolvingCard
        _ ≤ ∑ _ : G.edgeSet, G.maxLocalResolvingCard :=
            Finset.sum_le_sum fun e _ ↦ G.le_maxLocalResolvingCard e
        _ = Fintype.card G.edgeSet * G.maxLocalResolvingCard := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hβ_pos : (0 : ℝ) < (G.maxLocalResolvingCard : ℝ) := by
      exact_mod_cast (by have := G.two_le_maxLocalResolvingCard hadj; omega : 0 < _)
    have hsum_real : (Fintype.card V : ℝ) * (G.resolvingDegree v_min : ℝ) ≤
        (Fintype.card G.edgeSet : ℝ) * (G.maxLocalResolvingCard : ℝ) := by
      exact_mod_cast hsum_ineq
    calc
      ((G.resolvingDegree v_min : ℝ) / (G.resolvingDegree v_max : ℝ)) *
          ((Fintype.card V : ℝ) / (G.maxLocalResolvingCard : ℝ))
          = ((Fintype.card V : ℝ) * (G.resolvingDegree v_min : ℝ)) /
              ((G.resolvingDegree v_max : ℝ) * (G.maxLocalResolvingCard : ℝ)) := by ring
      _ ≤ ((Fintype.card G.edgeSet : ℝ) * (G.maxLocalResolvingCard : ℝ)) /
            ((G.resolvingDegree v_max : ℝ) * (G.maxLocalResolvingCard : ℝ)) :=
          div_le_div_of_nonneg_right hsum_real (by positivity)
      _ = (Fintype.card G.edgeSet : ℝ) / (G.resolvingDegree v_max : ℝ) := by
          field_simp [hβ_pos.ne']
      _ ≤ G.localFracMetricDim := hdual

/-- On any vertex-transitive finite graph with at least one edge,
`n / β(G) ≤ G.localFracMetricDim`. -/
theorem card_div_maxLocalResolvingCard_le_localFracMetricDim_of_vertexTransitive
    {G : SimpleGraph V} (hadj : ∃ u w : V, G.Adj u w)
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) :
    (Fintype.card V : ℝ) / (G.maxLocalResolvingCard : ℝ) ≤ G.localFracMetricDim := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  have hconst : ∀ u v : V, G.resolvingDegree u = G.resolvingDegree v := by
    intro u v
    obtain ⟨φ, rfl⟩ := hvt u v
    rw [resolvingDegree_def, resolvingDegree_def]
    refine Finset.card_nbij (fun e ↦ φ.mapEdgeSet e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ φ.mapEdgeSet.injective h) (fun e' he' ↦ ?_)
    · simp only [Finset.mem_coe, mem_resolvingEdgeFinset_iff] at he ⊢
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        simpa [Iso.mapEdgeSet, edgeLocalResolvingNeighborhood_mk] using he
    · refine ⟨φ.symm.mapEdgeSet e', ?_, by ext1; simp [Iso.mapEdgeSet, Sym2.map_map]⟩
      simp only [Finset.mem_coe, mem_resolvingEdgeFinset_iff] at he' ⊢
      rcases e' with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have h' := φ.symm.mem_localResolvingNeighborhood_iff (u := a) (w := b) (v := φ u)
        simp only [edgeLocalResolvingNeighborhood_mk] at he'
        simpa [Iso.mapEdgeSet, edgeLocalResolvingNeighborhood_mk] using h'.mpr he'
  obtain ⟨u₀, w₀, huw₀⟩ := hadj
  have h := G.resolvingDegree_ratio_mul_le_localFracMetricDim ⟨u₀, w₀, huw₀⟩ u₀
    (fun v ↦ (hconst u₀ v).le) u₀ (fun v ↦ (hconst v u₀).le)
  have hpos : G.resolvingDegree u₀ ≠ 0 := (Finset.card_pos.mpr
    ⟨⟨s(u₀, w₀), huw₀⟩, by
      simp [mem_resolvingEdgeFinset_iff, left_mem_localResolvingNeighborhood huw₀.ne]⟩).ne'
  rwa [div_self (by exact_mod_cast hpos), one_mul] at h

end ClassicalBounds

/-! ### 5. Vertex blowups and distance / resolving preservation -/

section Blowup

variable {V : Type*}

/-- The independent-set vertex blowup `G.blowup m` on `(v : V) × Fin (m v)` where `(u, i)` and
`(v, j)` are adjacent iff `G.Adj u v`. -/
def blowup (G : SimpleGraph V) (m : V → ℕ) : SimpleGraph ((v : V) × Fin (m v)) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h⟩

/-- Definitional adjacency characterization for `SimpleGraph.blowup`. -/
@[simp, grind =] theorem blowup_adj {G : SimpleGraph V} {m : V → ℕ}
    {x y : (v : V) × Fin (m v)} : (G.blowup m).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

private lemma blowup_walk_map {G : SimpleGraph V} {m : V → ℕ}
    {x y : (v : V) × Fin (m v)} (p : (G.blowup m).Walk x y) :
    ∃ q : G.Walk x.1 y.1, q.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨Walk.cons (show G.Adj a.1 b.1 from hab) q,
      by rw [Walk.length_cons, Walk.length_cons, hq]⟩

private lemma walk_lift_blowup {G : SimpleGraph V} {m : V → ℕ} (hm : ∀ v : V, 0 < m v)
    {u v : V} (q : G.Walk u v) (i : Fin (m u)) (j : Fin (m v)) (hq : 0 < q.length) :
    ∃ p : (G.blowup m).Walk ⟨u, i⟩ ⟨v, j⟩, p.length = q.length := by
  induction q with
  | nil => simp at hq
  | @cons a b c hab q ih =>
    cases q with
    | nil =>
      exact ⟨Walk.cons (show (G.blowup m).Adj ⟨a, i⟩ ⟨b, j⟩ from hab) Walk.nil, rfl⟩
    | cons hbd q' =>
      have hlen : 0 < (Walk.cons hbd q').length := by simp
      obtain ⟨p', hp'⟩ := ih ⟨0, hm b⟩ j hlen
      exact ⟨Walk.cons (show (G.blowup m).Adj ⟨a, i⟩ ⟨b, ⟨0, hm b⟩⟩ from hab) p',
        by simp [hp']⟩

/-- If `G` is connected with at least two vertices and `∀ v, 0 < m v`, then `G.blowup m` is
connected. -/
theorem Connected.blowup {G : SimpleGraph V} (hconn : G.Connected) [Nontrivial V]
    {m : V → ℕ} (hm : ∀ v : V, 0 < m v) : (G.blowup m).Connected := by
  refine { nonempty := hconn.nonempty.elim fun v ↦ ⟨⟨v, ⟨0, hm v⟩⟩⟩, preconnected := ?_ }
  intro ⟨u, i⟩ ⟨v, j⟩
  by_cases huv : u = v
  · subst huv
    by_cases hij : i = j
    · subst hij; exact Reachable.refl _
    · obtain ⟨w, hw⟩ := exists_ne u
      obtain ⟨q, hq⟩ := (hconn u w).exists_walk_length_eq_dist
      have hqpos : 0 < q.length := hq.symm ▸ hconn.pos_dist_of_ne hw.symm
      cases q with
      | nil => simp at hqpos
      | @cons _ b _ hab _ =>
        have h1 : (G.blowup m).Adj ⟨u, i⟩ ⟨b, ⟨0, hm b⟩⟩ := hab
        have h2 : (G.blowup m).Adj ⟨b, ⟨0, hm b⟩⟩ ⟨u, j⟩ := hab.symm
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩
  · obtain ⟨q, hq⟩ := (hconn u v).exists_walk_length_eq_dist
    have hqpos : 0 < q.length := hq.symm ▸ hconn.pos_dist_of_ne huv
    obtain ⟨p, _⟩ := walk_lift_blowup hm q i j hqpos
    exact ⟨p⟩

/-- Exact shortest-path distance in `G.blowup m` between vertices in distinct fibers (`u ≠ v`). -/
theorem Connected.dist_blowup_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    {m : V → ℕ} (hm : ∀ v : V, 0 < m v) {u v : V} (huv : u ≠ v)
    (i : Fin (m u)) (j : Fin (m v)) :
    (G.blowup m).dist ⟨u, i⟩ ⟨v, j⟩ = G.dist u v := by
  have : Nonempty V := ⟨u⟩
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hcb := hconn.blowup hm
  apply le_antisymm
  · obtain ⟨q, hq⟩ := (hconn u v).exists_walk_length_eq_dist
    have hqpos : 0 < q.length := hq.symm ▸ hconn.pos_dist_of_ne huv
    obtain ⟨p, hp⟩ := walk_lift_blowup hm q i j hqpos
    exact (dist_le p).trans_eq (hp.trans hq)
  · obtain ⟨p, hp⟩ := (hcb ⟨u, i⟩ ⟨v, j⟩).exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := blowup_walk_map p
    exact (dist_le q).trans_eq (hq.trans hp)

/-- Exact shortest-path distance in `G.blowup m` between distinct twins in the same fiber. -/
theorem Connected.dist_blowup_same_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    [Nontrivial V] {m : V → ℕ} (hm : ∀ v : V, 0 < m v) (u : V) {i j : Fin (m u)}
    (hij : i ≠ j) :
    (G.blowup m).dist ⟨u, i⟩ ⟨u, j⟩ = 2 := by
  have hcb := hconn.blowup hm
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_ne u
    obtain ⟨q, hq⟩ := (hconn u w).exists_walk_length_eq_dist
    have hqpos : 0 < q.length := hq.symm ▸ hconn.pos_dist_of_ne hw.symm
    cases q with
    | nil => simp at hqpos
    | @cons _ b _ hab _ =>
      let p : (G.blowup m).Walk ⟨u, i⟩ ⟨u, j⟩ :=
        Walk.cons (show (G.blowup m).Adj ⟨u, i⟩ ⟨b, ⟨0, hm b⟩⟩ from hab)
          (Walk.cons (show (G.blowup m).Adj ⟨b, ⟨0, hm b⟩⟩ ⟨u, j⟩ from hab.symm) Walk.nil)
      exact (dist_le p).trans_eq rfl
  · have hpos : 0 < (G.blowup m).dist ⟨u, i⟩ ⟨u, j⟩ :=
      hcb.pos_dist_of_ne fun h ↦ hij (by cases h; rfl)
    have hne1 : (G.blowup m).dist ⟨u, i⟩ ⟨u, j⟩ ≠ 1 := by
      intro h1
      have hadj := (dist_eq_one_iff_adj).mp h1
      exact G.loopless.irrefl u hadj
    omega

/-- In `G.blowup m` (with `G.Connected`, `[Nontrivial V]`, `∀ v, 0 < m v`), the local resolving
neighborhood of an edge `s(⟨u, i⟩, ⟨v, j⟩)` is the full fiber preimage of
`G.localResolvingNeighborhood u v`. -/
theorem Connected.mem_localResolvingNeighborhood_blowup_iff {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] {m : V → ℕ} (hm : ∀ v : V, 0 < m v)
    {u v : V} (huv : G.Adj u v) (i : Fin (m u)) (j : Fin (m v))
    (x : (w : V) × Fin (m w)) :
    x ∈ (G.blowup m).localResolvingNeighborhood ⟨u, i⟩ ⟨v, j⟩ ↔
      x.1 ∈ G.localResolvingNeighborhood u v := by
  rcases x with ⟨w, k⟩
  have hcb := hconn.blowup hm
  rw [hcb.mem_localResolvingNeighborhood_iff_dist, hconn.mem_localResolvingNeighborhood_iff_dist]
  by_cases hwu : w = u
  · subst hwu
    have h1 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr huv
    have h2 : (G.blowup m).dist ⟨w, k⟩ ⟨v, j⟩ = 1 := dist_eq_one_iff_adj.mpr huv
    by_cases hki : k = i
    · subst hki; simp [h1, h2]
    · rw [hconn.dist_blowup_same_of_ne hm w hki, h1, h2, dist_self]
      simp
  · by_cases hwv : w = v
    · subst hwv
      have h1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr huv.symm
      have h2 : (G.blowup m).dist ⟨w, k⟩ ⟨u, i⟩ = 1 := dist_eq_one_iff_adj.mpr huv.symm
      by_cases hkj : k = j
      · subst hkj; simp [h1, h2]
      · rw [hconn.dist_blowup_same_of_ne hm w hkj, h1, h2, dist_self]
        simp
    · rw [hconn.dist_blowup_of_ne hm hwu k i, hconn.dist_blowup_of_ne hm hwv k j]

/-- Exact cardinality of the local resolving finset of an edge in `G.blowup m`. -/
theorem Connected.localResolvingCard_blowup [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    [Nontrivial V] {m : V → ℕ} (hm : ∀ v : V, 0 < m v)
    {u v : V} (huv : G.Adj u v) (i : Fin (m u)) (j : Fin (m v)) :
    (G.blowup m).localResolvingCard s(⟨u, i⟩, ⟨v, j⟩) =
      ∑ w ∈ G.localResolvingFinset s(u, v), m w := by
  classical
  rw [localResolvingCard_def]
  have heq : (G.blowup m).localResolvingFinset s(⟨u, i⟩, ⟨v, j⟩) =
      (G.localResolvingFinset s(u, v)).sigma fun w ↦ Finset.univ := by
    ext ⟨w, k⟩
    simp [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk,
      hconn.mem_localResolvingNeighborhood_blowup_iff hm huv i j ⟨w, k⟩]
  rw [heq, Finset.card_sigma]
  simp

/-- Lifting a local resolving function to one representative per fiber proves
`(G.blowup m).localFracMetricDim ≤ G.localFracMetricDim`. -/
theorem Connected.localFracMetricDim_blowup_le [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] {m : V → ℕ} (hm : ∀ v : V, 0 < m v) :
    (G.blowup m).localFracMetricDim ≤ G.localFracMetricDim := by
  classical
  obtain ⟨ζ, hζ, hsum⟩ := G.exists_isLocalResolvingFun_sum_eq_localFracMetricDim
  let ζ' : ((v : V) × Fin (m v)) → ℝ := fun x ↦ if x.2.val = 0 then ζ x.1 else 0
  let ι : V ↪ ((v : V) × Fin (m v)) :=
    ⟨fun w ↦ ⟨w, ⟨0, hm w⟩⟩, fun _ _ h ↦ by cases h; rfl⟩
  have hζ'_eval : ∀ w : V, ζ' (ι w) = ζ w := fun _ ↦ rfl
  have hζ' : (G.blowup m).IsLocalResolvingFun ζ' := by
    refine ⟨fun x ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · dsimp [ζ']
      split_ifs
      · exact hζ.1 x.1
      · exact ⟨le_rfl, zero_le_one⟩
    · induction s using Sym2.ind with
      | _ x y =>
        rcases x with ⟨u, i⟩; rcases y with ⟨v, j⟩
        have huv : G.Adj u v := G.mem_edgeSet.mp hs
        have hsub : (G.localResolvingFinset s(u, v)).map ι ⊆
            (G.blowup m).localResolvingFinset s(⟨u, i⟩, ⟨v, j⟩) := by
          intro z hz
          rw [Finset.mem_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          simp only [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk] at hw ⊢
          exact (hconn.mem_localResolvingNeighborhood_blowup_iff hm huv i j (ι w)).mpr hw
        have h1 : (1 : ℝ) ≤ ∑ w ∈ G.localResolvingFinset s(u, v), ζ w :=
          hζ.one_le_sum ⟨s(u, v), huv⟩
        calc
          (1 : ℝ) ≤ ∑ w ∈ G.localResolvingFinset s(u, v), ζ w := h1
          _ = ∑ z ∈ (G.localResolvingFinset s(u, v)).map ι, ζ' z := by
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun w _ ↦ (hζ'_eval w).symm
          _ ≤ ∑ z ∈ (G.blowup m).localResolvingFinset s(⟨u, i⟩, ⟨v, j⟩), ζ' z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
              dsimp [ζ']
              split_ifs
              · exact hζ.nonneg z.1
              · exact le_rfl
  have htot : ∑ x : (v : V) × Fin (m v), ζ' x = ∑ v : V, ζ v := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single ⟨0, hm v⟩]
    · simp [ζ']
    · intro k _ hkne
      have hval : k.val ≠ 0 := fun h0 ↦ hkne (Fin.ext h0)
      simp [ζ', hval]
    · intro hnot; exact absurd (Finset.mem_univ (⟨0, hm v⟩ : Fin (m v))) hnot
  calc
    (G.blowup m).localFracMetricDim ≤ ∑ x : (v : V) × Fin (m v), ζ' x :=
      (G.blowup m).localFracMetricDim_le_of_isLocalResolvingFun hζ'
    _ = ∑ v : V, ζ v := htot
    _ = G.localFracMetricDim := hsum

end Blowup

/-! ### 6. Concrete non-vacuity and separation witnesses -/

section Witnesses

private lemma top_fin3_dist_ne_iff (u w v : Fin 3) (huw : u ≠ w) :
    ((⊤ : SimpleGraph (Fin 3)).dist v u ≠ (⊤ : SimpleGraph (Fin 3)).dist v w) ↔
      v = u ∨ v = w := by
  have hd (a b : Fin 3) : (⊤ : SimpleGraph (Fin 3)).dist a b = if a = b then 0 else 1 := by
    by_cases h : a = b <;> simp [h]
  rw [hd, hd]
  fin_cases u <;> fin_cases w <;> fin_cases v <;> simp_all

private lemma starGraph_fin3_connected : (starGraph (0 : Fin 3)).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h01 : (starGraph (0 : Fin 3)).Reachable 0 1 :=
    Adj.reachable (starGraph_center_adj (by decide))
  have h02 : (starGraph (0 : Fin 3)).Reachable 0 2 :=
    Adj.reachable (starGraph_center_adj (by decide))
  fin_cases u <;> fin_cases v
  · exact Reachable.refl 0
  · exact h01
  · exact h02
  · exact h01.symm
  · exact Reachable.refl 1
  · exact h01.symm.trans h02
  · exact h02.symm
  · exact h02.symm.trans h01
  · exact Reachable.refl 2

/-- On `⊤ : SimpleGraph (Fin 3)`, the constant function `1 / 2` is a local resolving function. -/
theorem isLocalResolvingFun_top_fin3_half :
    Nontrivial (Fin 3) ∧
      (⊤ : SimpleGraph (Fin 3)).IsLocalResolvingFun (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := by
  refine ⟨inferInstance, (isLocalResolvingFun_iff _ _).mpr ⟨fun _ ↦ by norm_num, fun u w huw ↦ ?_⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have heq : (⊤ : SimpleGraph (Fin 3)).localResolvingFinset s(u, w) = {u, w} := by
    ext v
    rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk,
      hconn.mem_localResolvingNeighborhood_iff_dist, top_fin3_dist_ne_iff u w v huw.ne]
    simp
  rw [heq, Finset.sum_pair huw.ne]
  norm_num

/-- On `⊤ : SimpleGraph (Fin 3)`, the constant function `1 / 3` fails to be a local resolving
function on `s(0, 1)`. -/
theorem not_isLocalResolvingFun_top_fin3_third :
    Nontrivial (Fin 3) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsLocalResolvingFun (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have h1 : (1 : ℝ) ≤
      ∑ v ∈ (⊤ : SimpleGraph (Fin 3)).localResolvingFinset s(0, 1), (1 / 3 : ℝ) :=
    h.one_le_sum ⟨s(0, 1), by decide⟩
  have heq :
      (⊤ : SimpleGraph (Fin 3)).localResolvingFinset s(0, 1) = ({0, 1} : Finset (Fin 3)) := by
    ext v
    rw [mem_localResolvingFinset_iff, edgeLocalResolvingNeighborhood_mk,
      hconn.mem_localResolvingNeighborhood_iff_dist, top_fin3_dist_ne_iff 0 1 v (by decide)]
    simp
  rw [heq, Finset.sum_pair (by decide)] at h1
  norm_num at h1

/-- Exact local fractional metric dimension of the triangle `⊤ : SimpleGraph (Fin 3)`: `3 / 2`. -/
theorem localFracMetricDim_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).localFracMetricDim = 3 / 2 := by
  have hub := (⊤ : SimpleGraph (Fin 3)).localFracMetricDim_le_of_isLocalResolvingFun
    isLocalResolvingFun_top_fin3_half.2
  norm_num at hub
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  let y : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℝ := fun _ ↦ 1 / 2
  have hy : (⊤ : SimpleGraph (Fin 3)).IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by norm_num, fun v ↦ ?_⟩
    have hsum : ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).resolvingEdgeFinset v, y e =
        ∑ _ ∈ (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ v ∈ e.val),
          (1 / 2 : ℝ) := by
      refine Finset.sum_congr (by
        ext e
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ u w =>
          simp only [mem_resolvingEdgeFinset_iff, edgeLocalResolvingNeighborhood_mk,
            hconn.mem_localResolvingNeighborhood_iff_dist, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rw [top_fin3_dist_ne_iff u w v ((⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp hs).ne,
            Sym2.mem_iff]) fun _ _ ↦ rfl
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ w : Fin 3, (Finset.univ.filter
        fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ w ∈ e.val).card = 2 := by
      intro w; fin_cases w <;> decide
    rw [hcard v]
    norm_num
  have hlb := (⊤ : SimpleGraph (Fin 3)).le_localFracMetricDim_of_isLocalResolvingDual hy
  have hecard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by decide
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hecard] at hlb
  norm_num at hlb
  linarith

/-- On `starGraph (0 : Fin 3)`, `{0}` is a local metric generator, whereas `∅` is not. -/
theorem isLocalMetricGenerator_starGraph_fin3_zero :
    Nontrivial (Fin 3) ∧ (starGraph (0 : Fin 3)).IsLocalMetricGenerator ({0} : Set (Fin 3)) ∧
      ¬ (starGraph (0 : Fin 3)).IsLocalMetricGenerator (∅ : Set (Fin 3)) := by
  refine ⟨inferInstance, ?_, fun h ↦ ?_⟩
  · rw [starGraph_fin3_connected.isLocalMetricGenerator_iff_dist]
    intro u w huw
    refine ⟨0, rfl, ?_⟩
    have hd (a : Fin 3) : (starGraph (0 : Fin 3)).dist 0 a = if a = 0 then 0 else 1 := by
      fin_cases a <;> simp [starGraph_adj]
    rw [hd, hd]
    fin_cases u <;> fin_cases w <;> simp_all [starGraph_adj]
  · obtain ⟨v, hv, _⟩ := h (u := (0 : Fin 3)) (w := 1) (starGraph_center_adj (by decide))
    exact hv

/-- Exact local fractional metric dimension of the `3`-vertex star `starGraph (0 : Fin 3)`: `1`. -/
theorem localFracMetricDim_starGraph_fin3 :
    (starGraph (0 : Fin 3)).localFracMetricDim = 1 := by
  rw [starGraph_fin3_connected.localFracMetricDim_eq_one_iff_isBipartite (by simp)]
  refine ⟨Coloring.mk (fun i : Fin 3 ↦ if i = 0 then (0 : Fin 2) else 1) fun {u v} huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [starGraph_adj]

end Witnesses

end SimpleGraph
