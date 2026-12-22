/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Sachs.Subgraphs
public import PaperLib.Combinatorics.SkewSpectrum.OddCycleCospectral

/-!
# Transposition and Directed-Cycle Permutation Bridges

This module relates non-diagonal unordered vertex pairs (`Sym2 V`) to transpositions (`Equiv.swap`)
and oriented directed cycle permutations (`PaperLib.SimpleGraph.Sachs.IsDicycle`, as well as
`SimpleGraph.IsEvenDicycle`) along edges of a simple graph `G` to unoriented simple cycles
(`SimpleGraph.SimpleCycle G`), closed cycle walks (`G.Walk u u`), and the two-to-one orientation
fiber over each simple cycle of length at least `3`.

## Main definitions

* `PaperLib.SimpleGraph.Sachs.swapOfEdge`: transposition swapping the endpoints of `e : Sym2 V`.
* `PaperLib.SimpleGraph.Sachs.IsDicycle`: directed cycle permutation of length at least `3` along
  edges of `G`.
* `PaperLib.SimpleGraph.Sachs.cyclePermEdges`: undirected edge set traced by a cycle permutation.
* `PaperLib.SimpleGraph.Sachs.toSimpleCycle`: unoriented `SimpleCycle G` induced by a directed
  cycle permutation.
* `PaperLib.SimpleGraph.IsEvenDicycle.isDicycle`,
  `PaperLib.SimpleGraph.IsEvenDicycle.toSimpleCycle`: lift of an even dicycle to a directed cycle
  and canonical induced unoriented `SimpleCycle G`.

## Main results

* `PaperLib.SimpleGraph.Sachs.support_swapOfEdge`, `PaperLib.SimpleGraph.Sachs.isCycle_swapOfEdge`,
  `PaperLib.SimpleGraph.Sachs.card_support_swapOfEdge`,
  `PaperLib.SimpleGraph.Sachs.adj_swapOfEdge`, `PaperLib.SimpleGraph.Sachs.sym2_eq_of_toFinset_eq`,
  `PaperLib.SimpleGraph.Sachs.eq_swap_of_card_support_eq_two`: bijective bridge between
  non-diagonal `Sym2 V` pairs and `2`-cycles.
* `PaperLib.SimpleGraph.Sachs.IsDicycle.inv`, `PaperLib.SimpleGraph.Sachs.IsDicycle.inv_ne_self`,
  `PaperLib.SimpleGraph.Sachs.IsDicycle.apply_apply_ne_self`,
  `PaperLib.SimpleGraph.Sachs.cyclePermEdges_eq_dicycleEdges`,
  `PaperLib.SimpleGraph.Sachs.isSimpleCycleEdgeSet_cyclePermEdges`,
  `PaperLib.SimpleGraph.Sachs.toSimpleCycle_inv`,
  `PaperLib.SimpleGraph.Sachs.IsDicycle.eq_or_eq_inv_of_toSimpleCycle_eq`,
  `PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle`: inversion, simple-cycle
  realization, and the two-to-one orientation fiber over `SimpleCycle G`.
* `PaperLib.SimpleGraph.exists_isCycle_of_permCycle`,
  `PaperLib.SimpleGraph.Walk.IsCycle.exists_permCycle`,
  `PaperLib.SimpleGraph.SimpleCycle.exists_permCycle`,
  `PaperLib.SimpleGraph.SimpleCycle.exists_isEvenDicycle_of_even`: bidirectional walk-cycle and
  even-dicycle correspondence, together with concrete `C₄` witnesses.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen **11** (1964), 119–134.
* D. M. Cvetković, M. Doob, and H. Sachs, *Spectra of Graphs: Theory and Applications*,
  Academic Press, 1980.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, 2014.
* Y. Hou and T.-G. Lei, *Characteristic polynomials of skew-adjacency matrices of oriented graphs*,
  Electron. J. Combin. **18** (2011), #P156, `doi:10.37236/643`.
* M. Cavers, S. M. Cioabă, S. Fallat, D. A. Gregory, W. H. Haemers, S. Kirkland, J. J. McDonald,
  and M. J. Tsatsomeros, *Skew-adjacency matrices of graphs*, Linear Algebra Appl. **436** (2012),
  4512–4529, `doi:10.1016/j.laa.2012.01.019`.
* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  EMS Press, 2018, `doi:10.4171/188`.
* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.SimpleGraph
open scoped Finset

namespace PaperLib.SimpleGraph

section WalkCycleHelpers

private theorem walk_support_eq_cons {V : Type*} {G : _root_.SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    w.support = u :: w.support.tail := by
  cases w <;> rfl

private theorem mem_edges_of_support_getElem {V : Type*} {G : _root_.SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (i : ℕ) (hi : i + 1 < w.support.length),
      s(w.support[i]'(by omega), w.support[i + 1]'hi) ∈ w.edges
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons (v := y) _ q, 0, _ => by
    have hq : q.support[0]'(by simp) = y := by cases q <;> rfl
    simp [Walk.edges_cons, Walk.support_cons, hq]
  | _, _, .cons _ q, i + 1, hi => by
    simp only [Walk.edges_cons, List.mem_cons, Walk.support_cons, List.getElem_cons_succ]
    exact Or.inr (mem_edges_of_support_getElem q i (by simpa [Walk.support_cons] using hi))

private def permWalk {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) :
    ∀ (k : ℕ) (x : V), x ∈ c.supportFinset → G.Walk x ((c ^ k) x)
  | 0, _, _ => Walk.nil
  | k + 1, x, hx => Walk.cons (hadj x hx)
      ((permWalk hadj k (c x) (Equiv.Perm.apply_mem_supportFinset.mpr hx)).copy rfl
        (by rw [← Equiv.Perm.mul_apply, ← pow_succ]))

private theorem length_permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.supportFinset) :
    (permWalk hadj k x hx).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [permWalk, Walk.length_cons, Walk.length_copy, ih]

private theorem support_tail_permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.supportFinset) :
    (permWalk hadj k x hx).support.tail = (List.range k).map (fun i ↦ (c ^ (i + 1)) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.support_cons, List.tail_cons, Walk.support_copy,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    rw [walk_support_eq_cons, ih (c x) (Equiv.Perm.apply_mem_supportFinset.mpr hx)]
    exact congrArg (c x :: ·) <|
      List.map_congr_left fun i _ ↦ by rw [← Equiv.Perm.mul_apply, ← pow_succ]

private theorem edges_permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.supportFinset) :
    (permWalk hadj k x hx).edges =
      (List.range k).map (fun i ↦ s((c ^ i) x, (c ^ (i + 1)) x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.edges_cons, Walk.edges_copy, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [ih (c x) (Equiv.Perm.apply_mem_supportFinset.mpr hx)]
    exact congrArg (s(x, c x) :: ·) <|
      List.map_congr_left fun i _ ↦ by simp only [← Equiv.Perm.mul_apply, ← pow_succ]

end WalkCycleHelpers

namespace Sachs

variable {V : Type*}

section EdgeSwapHelpers

/-- The transposition swapping the two endpoints of an unordered pair `e : Sym2 V`
(equal to `1` on diagonal pairs). -/
def swapOfEdge [DecidableEq V] (e : Sym2 V) : Equiv.Perm V :=
  Sym2.lift ⟨Equiv.swap, fun _ _ ↦ Equiv.swap_comm _ _⟩ e

/-- Definitional unfolding of `PaperLib.SimpleGraph.Sachs.swapOfEdge`. -/
theorem swapOfEdge_def [DecidableEq V] (e : Sym2 V) :
    swapOfEdge e = Sym2.lift ⟨Equiv.swap, fun _ _ ↦ Equiv.swap_comm _ _⟩ e := by
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.Sachs.swapOfEdge` on an unordered pair `s(u, v)`. -/
@[simp]
theorem swapOfEdge_mk [DecidableEq V] (u v : V) :
    swapOfEdge s(u, v) = Equiv.swap u v := by rfl

/-- The support of `swapOfEdge e` for a non-diagonal pair `e` equals `e.toFinset`. -/
theorem support_swapOfEdge [Fintype V] [DecidableEq V] {e : Sym2 V} (hne : ¬ e.IsDiag) :
    (swapOfEdge e).supportFinset = e.toFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hne
    rw [swapOfEdge_mk, Equiv.Perm.supportFinset_swap huv]
    ext x; simp

/-- For any non-diagonal unordered pair `e`, `swapOfEdge e` is a single cycle permutation. -/
theorem isCycle_swapOfEdge [DecidableEq V] {e : Sym2 V} (hne : ¬ e.IsDiag) :
    (swapOfEdge e).IsCycle := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hne
    exact Equiv.Perm.isCycle_swap huv

/-- For any non-diagonal unordered pair `e`, `swapOfEdge e` has support of cardinality `2`. -/
theorem card_support_swapOfEdge [Fintype V] [DecidableEq V] {e : Sym2 V}
    (hne : ¬ e.IsDiag) : #(swapOfEdge e).supportFinset = 2 := by
  rw [support_swapOfEdge hne, Sym2.card_toFinset_of_not_isDiag e hne]

/-- Every vertex in the support of `swapOfEdge e` for an edge `e ∈ G.edgeSet` is adjacent in `G`
to its image under `swapOfEdge e`. -/
theorem adj_swapOfEdge [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) {u : V} (hu : u ∈ (swapOfEdge e).supportFinset) :
    G.Adj u (swapOfEdge e u) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    have hu' : u ∈ ({a, b} : Finset V) := by
      rw [support_swapOfEdge (G.not_isDiag_of_mem_edgeSet he), Sym2.toFinset_mk_eq] at hu
      exact hu
    rcases Finset.mem_insert.mp hu' with rfl | hb
    · simpa [swapOfEdge_mk] using hab
    · rw [Finset.mem_singleton.mp hb, swapOfEdge_mk, Equiv.swap_apply_right]
      exact hab.symm

/-- Two non-diagonal unordered pairs with equal endpoint finsets are equal. -/
theorem sym2_eq_of_toFinset_eq [DecidableEq V] {e₁ e₂ : Sym2 V}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h₁
      have hcd : c ≠ d := by simpa [Sym2.mk_isDiag_iff] using h₂
      have ha : a ∈ ({c, d} : Finset V) := by
        have := congrArg (a ∈ ·) heq; simpa using this
      have hb : b ∈ ({c, d} : Finset V) := by
        have := congrArg (b ∈ ·) heq; simpa using this
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · rw [Finset.mem_singleton.mp hb']
      · rw [Finset.mem_singleton.mp ha', Sym2.eq_swap]
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
        exact (hab rfl).elim

/-- Any permutation whose support has cardinality `2` equals the transposition swapping `u` and
`c u` for any `u ∈ c.support`. -/
theorem eq_swap_of_card_support_eq_two [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hcard : #c.supportFinset = 2) {u : V} (hu : u ∈ c.supportFinset) :
    c = Equiv.swap u (c u) := by
  have hcu_ne : c u ≠ u := Equiv.Perm.mem_supportFinset_iff.mp hu
  have hcu_supp : c u ∈ c.supportFinset := Equiv.Perm.apply_mem_supportFinset.mpr hu
  have hpair : c.supportFinset = {u, c u} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hcu_supp⟩)
      (by rw [Finset.card_pair hcu_ne.symm, hcard])).symm
  have hccu_in : c (c u) ∈ ({u, c u} : Finset V) :=
    hpair ▸ Equiv.Perm.apply_mem_supportFinset.mpr hcu_supp
  have hccu_ne : c (c u) ≠ c u := fun h ↦ hcu_ne (c.injective h)
  have hccu : c (c u) = u := by
    rcases Finset.mem_insert.mp hccu_in with h | h
    · exact h
    · exact (hccu_ne (Finset.mem_singleton.mp h)).elim
  ext x
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hxcu : x = c u
    · subst hxcu; rw [hccu, Equiv.swap_apply_right]
    · have hxnot : x ∉ c.supportFinset := by rw [hpair]; simp [hxu, hxcu]
      rw [Equiv.Perm.notMem_supportFinset_iff.mp hxnot, Equiv.swap_apply_of_ne_of_ne hxu hxcu]

end EdgeSwapHelpers

section DicycleBridge

/-- Predicate asserting that `c : Equiv.Perm V` is a single directed cycle of length at least
`3` along edges of `G`. -/
@[expose] def IsDicycle [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    (c : Equiv.Perm V) : Prop :=
  c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u)

/-- Definitional unfolding of `PaperLib.SimpleGraph.Sachs.IsDicycle`. -/
theorem isDicycle_def [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    (c : Equiv.Perm V) :
    IsDicycle G c = (c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u)) := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.Sachs.IsDicycle`. -/
@[grind =]
theorem isDicycle_iff [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} :
    IsDicycle G c ↔ c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u) := by
  exact Iff.rfl

/-- A directed cycle permutation `c` is a single cycle in `Equiv.Perm V`. -/
theorem IsDicycle.isCycle [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) : c.IsCycle :=
  hc.1

/-- A directed cycle permutation `c` has support of cardinality at least `3`. -/
theorem IsDicycle.three_le_card_support [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) : 3 ≤ #c.supportFinset :=
  hc.2.1

/-- Every vertex in the support of a directed cycle permutation `c` is adjacent in `G` to `c u`. -/
theorem IsDicycle.adj [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : IsDicycle G c) {u : V} (hu : u ∈ c.supportFinset) : G.Adj u (c u) :=
  hc.2.2 u hu

/-- The inverse of a directed cycle permutation on `G` is again a directed cycle permutation on
`G`. -/
theorem IsDicycle.inv [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : IsDicycle G c) : IsDicycle G c⁻¹ := by
  refine ⟨hc.1.inv, by simpa [Equiv.Perm.supportFinset_inv] using hc.2.1, fun u hu ↦ ?_⟩
  have hcu : c⁻¹ u ∈ c.supportFinset :=
      Equiv.Perm.supportFinset_inv c ▸ Equiv.Perm.apply_mem_supportFinset.mpr hu
  have hadj := hc.2.2 (c⁻¹ u) hcu
  simpa using hadj.symm

/-- A directed cycle permutation of length at least `3` is distinct from its inverse. -/
theorem IsDicycle.inv_ne_self [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) : c⁻¹ ≠ c := fun h ↦ by
  have h3 := hc.2.1
  have hle : #c.supportFinset ≤ 2 := hc.1.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel c))
  omega

/-- No vertex in the support of a directed cycle permutation is mapped back to itself in two
steps. -/
theorem IsDicycle.apply_apply_ne_self [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c : Equiv.Perm V} (hc : IsDicycle G c) {u : V}
    (hu : u ∈ c.supportFinset) : c (c u) ≠ u := fun h ↦ by
  have h3 := hc.2.1
  have hle : #c.supportFinset ≤ 2 := hc.1.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one <| (hc.1.pow_eq_one_iff'
        (Equiv.Perm.mem_supportFinset_iff.mp hu)).mpr
      (by simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply] using h))
  omega

/-- The finite set of undirected edges `{s(u, c u) | u ∈ c.support}` traced by a cycle
permutation `c`. -/
def cyclePermEdges [Fintype V] [DecidableEq V] (c : Equiv.Perm V) : Finset (Sym2 V) :=
  c.supportFinset.image (fun u ↦ s(u, c u))

/-- Definitional unfolding of `PaperLib.SimpleGraph.Sachs.cyclePermEdges`. -/
theorem cyclePermEdges_def [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    cyclePermEdges c = c.supportFinset.image (fun u ↦ s(u, c u)) := by
  rfl

/-- `PaperLib.SimpleGraph.Sachs.cyclePermEdges` coincides with `SimpleGraph.dicycleEdges`. -/
theorem cyclePermEdges_eq_dicycleEdges [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    cyclePermEdges c = _root_.SimpleGraph.dicycleEdges c := by
  rw [cyclePermEdges_def, dicycleEdges_def]

/-- Membership characterization for `PaperLib.SimpleGraph.Sachs.cyclePermEdges`. -/
@[grind =]
theorem mem_cyclePermEdges_iff [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    {e : Sym2 V} : e ∈ cyclePermEdges c ↔ ∃ u ∈ c.supportFinset, s(u, c u) = e :=
  Finset.mem_image

/-- Inverting a permutation preserves its set of traced undirected edges. -/
@[simp]
theorem cyclePermEdges_inv [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    cyclePermEdges c⁻¹ = cyclePermEdges c := by
  ext e
  simp only [mem_cyclePermEdges_iff]
  refine ⟨fun ⟨u, hu, hEq⟩ ↦ ?_, fun ⟨u, hu, hEq⟩ ↦ ?_⟩
  · refine ⟨c⁻¹ u, ?_, ?_⟩
    · have hu' : u ∈ c⁻¹.supportFinset := hu
      rw [← Equiv.Perm.supportFinset_inv c]
      exact Equiv.Perm.apply_mem_supportFinset.mpr hu'
    · rw [show c (c⁻¹ u) = u by simp, Sym2.eq_swap, hEq]
  · refine ⟨c u, ?_, ?_⟩
    · rw [Equiv.Perm.supportFinset_inv]
      exact Equiv.Perm.apply_mem_supportFinset.mpr hu
    · rw [show c⁻¹ (c u) = u by simp, Sym2.eq_swap, hEq]

private theorem mem_support_iff_exists_mem_cyclePermEdges [Fintype V] [DecidableEq V]
    {c : Equiv.Perm V} {u : V} : u ∈ c.supportFinset ↔ ∃ e ∈ cyclePermEdges c, u ∈ e := by
  refine ⟨fun hu ↦ ⟨s(u, c u), mem_cyclePermEdges_iff.mpr ⟨u, hu, rfl⟩, by simp⟩, ?_⟩
  rintro ⟨e, he, hu⟩
  obtain ⟨x, hx, rfl⟩ := mem_cyclePermEdges_iff.mp he
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact hx
  · exact Equiv.Perm.apply_mem_supportFinset.mpr hx

private theorem exists_walk_isCycle_of_isDicycle [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c : Equiv.Perm V} (hc : IsDicycle G c) :
    ∃ (u : V) (w : G.Walk u u),
      w.IsCycle ∧ w.length = #c.supportFinset ∧ w.edges.toFinset = cyclePermEdges c := by
  have h3supp : 3 ≤ #c.supportFinset := hc.2.1
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
  have hord : orderOf c = #c.supportFinset := hc.1.orderOf
  have hend : (c ^ #c.supportFinset) u = u := by
    rw [← hord, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  let w : G.Walk u u := (permWalk hc.2.2 #c.supportFinset u hu).copy rfl hend
  have hsub : ∀ a b, a ≤ b → b < #c.supportFinset → (c ^ a) u = (c ^ b) u → a = b := by
    intro a b hab hb hEq
    have hba : (c ^ (b - a)) u = u := (c ^ a).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
    have hdvd : #c.supportFinset ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one
      ((hc.1.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.mp hu)).mpr hba)
    have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hinj : ∀ i < #c.supportFinset, ∀ j < #c.supportFinset, (c ^ i) u = (c ^ j) u → i = j :=
    fun i hi j hj hij ↦ (le_total i j).elim (fun h ↦ hsub i j h hj hij)
      (fun h ↦ (hsub j i h hi hij.symm).symm)
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, fun hnil ↦ by
      have : w.length = 0 := by rw [hnil]; rfl
      rw [Walk.length_copy, length_permWalk] at this; omega, ?_⟩
    · rw [Walk.edges_copy, edges_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj i hi j hj h1
      · have h1' : (c ^ i) u = c ((c ^ j) u) := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h1
        have h2' : c ((c ^ i) u) = (c ^ j) u := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h2
        exact (hc.apply_apply_ne_self (Equiv.Perm.pow_apply_mem_supportFinset.mpr hu)
            (h1' ▸ h2')).elim
    · rw [Walk.support_copy, support_tail_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      exact hinj i hi j hj (c.injective (by
        simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using heq))
  refine ⟨u, w, hw_cyc, by rw [Walk.length_copy, length_permWalk], ?_⟩
  ext e
  rw [List.mem_toFinset, Walk.edges_copy, edges_permWalk, mem_cyclePermEdges_iff, List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, rfl⟩
    refine ⟨(c ^ i) u, Equiv.Perm.pow_apply_mem_supportFinset.mpr hu, ?_⟩
    simp only [← Equiv.Perm.mul_apply, ← pow_succ']
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hc.1.sameCycle (Equiv.Perm.mem_supportFinset_iff.mp hu)
      (Equiv.Perm.mem_supportFinset_iff.mp hx)
    have hn_nat : ∃ i < #c.supportFinset, (c ^ i) u = x := by
      let m := (n % (#c.supportFinset : ℤ)).toNat
      have hm_lt : m < #c.supportFinset := by
        have hpos : (0 : ℤ) < (#c.supportFinset : ℤ) := Int.natCast_pos.mpr (by omega)
        have hmod := Int.emod_lt_of_pos n hpos
        have _ := Int.emod_nonneg n (ne_of_gt hpos)
        omega
      refine ⟨m, hm_lt, ?_⟩
      have hpow_mod : c ^ (m : ℤ) = c ^ n := by
        have hpos : (0 : ℤ) < (#c.supportFinset : ℤ) := Int.natCast_pos.mpr (by omega)
        have hmod_nn := Int.emod_nonneg n (ne_of_gt hpos)
        rw [show (m : ℤ) = n % (#c.supportFinset : ℤ) from Int.toNat_of_nonneg hmod_nn,
          ← hord, zpow_mod_orderOf]
      simpa [← zpow_natCast, hpow_mod] using hn
    obtain ⟨i, hi, rfl⟩ := hn_nat
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [← Equiv.Perm.mul_apply, ← pow_succ']

/-- The undirected edge set `cyclePermEdges c` of any directed cycle permutation
`hc : IsDicycle G c` is the edge set of a simple cycle walk in `G`. -/
theorem isSimpleCycleEdgeSet_cyclePermEdges [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c : Equiv.Perm V} (hc : IsDicycle G c) :
    G.IsSimpleCycleEdgeSet (cyclePermEdges c) := by
  obtain ⟨u, w, hw_cyc, _, hw_edges⟩ := exists_walk_isCycle_of_isDicycle hc
  exact (isSimpleCycleEdgeSet_iff_exists_toFinset G (cyclePermEdges c)).mpr
    ⟨u, w, hw_cyc, hw_edges⟩

/-- The unoriented simple cycle `SimpleCycle G` underlying a directed cycle permutation
`hc : IsDicycle G c`. -/
noncomputable def toSimpleCycle [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) : SimpleCycle G :=
  ⟨cyclePermEdges c, isSimpleCycleEdgeSet_cyclePermEdges hc⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.Sachs.toSimpleCycle`. -/
theorem toSimpleCycle_def [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) :
    toSimpleCycle hc = ⟨cyclePermEdges c, isSimpleCycleEdgeSet_cyclePermEdges hc⟩ := by
  rfl

/-- The edge set of `toSimpleCycle hc` equals `cyclePermEdges c`. -/
@[simp]
theorem edges_toSimpleCycle [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) :
    (toSimpleCycle hc).edges = cyclePermEdges c := by
  rfl

/-- The vertex set of `toSimpleCycle hc` equals the permutation support `c.support`. -/
@[simp]
theorem verts_toSimpleCycle [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) :
    (toSimpleCycle hc).verts = c.supportFinset := by
  ext v
  rw [_root_.SimpleGraph.SimpleCycle.mem_verts_iff, edges_toSimpleCycle,
    mem_support_iff_exists_mem_cyclePermEdges]

/-- The length of `toSimpleCycle hc` equals `#c.support`. -/
@[simp]
theorem length_toSimpleCycle [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) :
    (toSimpleCycle hc).length = #c.supportFinset := by
  rw [← _root_.SimpleGraph.SimpleCycle.card_verts_eq_length, verts_toSimpleCycle]

/-- A directed cycle permutation and its inverse induce the same unoriented simple cycle. -/
@[simp]
theorem toSimpleCycle_inv [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    {c : Equiv.Perm V} (hc : IsDicycle G c) :
    toSimpleCycle hc.inv = toSimpleCycle hc :=
  _root_.SimpleGraph.SimpleCycle.ext (cyclePermEdges_inv c)

private theorem eq_apply_or_eq_inv_apply_of_mem_cyclePermEdges [Fintype V] [DecidableEq V]
    {c : Equiv.Perm V} {u v : V} (huv : s(u, v) ∈ cyclePermEdges c) :
    v = c u ∨ v = c⁻¹ u := by
  obtain ⟨x, _, hEq⟩ := mem_cyclePermEdges_iff.mp huv
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl rfl
  · right; rw [h1]; simp

private theorem eq_of_cyclePermEdges_eq_of_apply_eq [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c₁ c₂ : Equiv.Perm V} (hc₁ : IsDicycle G c₁)
    (hc₂ : IsDicycle G c₂) (hE : cyclePermEdges c₁ = cyclePermEdges c₂) {u₀ : V}
    (hu₀ : u₀ ∈ c₁.supportFinset) (hstep : c₂ u₀ = c₁ u₀) : c₁ = c₂ := by
  have hsupp : c₁.supportFinset = c₂.supportFinset := by
    ext x
    rw [mem_support_iff_exists_mem_cyclePermEdges, mem_support_iff_exists_mem_cyclePermEdges, hE]
  have hpow :
      ∀ n : ℕ, (c₂ ^ n) u₀ = (c₁ ^ n) u₀ ∧ (c₂ ^ (n + 1)) u₀ = (c₁ ^ (n + 1)) u₀ := fun n ↦ by
    induction n with
    | zero => simpa using hstep
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      let x : V := (c₁ ^ n) u₀
      let y : V := (c₁ ^ (n + 1)) u₀
      have hx₁ : x ∈ c₁.supportFinset := Equiv.Perm.pow_apply_mem_supportFinset.mpr hu₀
      have hx₂ : x ∈ c₂.supportFinset := hsupp ▸ hx₁
      have hy₂ : y ∈ c₂.supportFinset := hsupp ▸ Equiv.Perm.pow_apply_mem_supportFinset.mpr hu₀
      have hcy : c₂ y = (c₂ ^ (n + 2)) u₀ := by
        dsimp only [y]; rw [← ih.2, ← Equiv.Perm.mul_apply, ← pow_succ']
      have hc₁y : c₁ y = (c₁ ^ (n + 2)) u₀ := by
        dsimp only [y]; rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hc₂x : c₂ x = y := by
        dsimp only [x, y]; rw [← ih.1, ← Equiv.Perm.mul_apply, ← pow_succ', ih.2]
      have hinv : c₁⁻¹ y = x := by
        dsimp only [x, y]; rw [pow_succ', Equiv.Perm.mul_apply]; simp
      have hmem : s(y, c₂ y) ∈ cyclePermEdges c₁ :=
        hE ▸ mem_cyclePermEdges_iff.mpr ⟨y, hy₂, rfl⟩
      rcases eq_apply_or_eq_inv_apply_of_mem_cyclePermEdges hmem with h1 | h2
      · rw [← hcy, h1, hc₁y]
      · rw [hinv] at h2
        exact (hc₂.apply_apply_ne_self hx₂ (hc₂x.symm ▸ h2)).elim
  ext v
  by_cases hv : v ∈ c₁.supportFinset
  · obtain ⟨n, hn⟩ := hc₁.1.exists_pow_eq
      (Equiv.Perm.mem_supportFinset_iff.mp hu₀) (Equiv.Perm.mem_supportFinset_iff.mp hv)
    have h1 : c₁ v = (c₁ ^ (n + 1)) u₀ := by
      rw [← hn, ← Equiv.Perm.mul_apply, ← pow_succ']
    have h2 : c₂ v = (c₂ ^ (n + 1)) u₀ := by
      rw [← hn, ← (hpow n).1, ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [h1, h2, (hpow n).2]
  · have hv₂ : v ∉ c₂.supportFinset := hsupp ▸ hv
    rw [Equiv.Perm.notMem_supportFinset_iff.mp hv, Equiv.Perm.notMem_supportFinset_iff.mp hv₂]

/-- Two directed cycle permutations inducing the same unoriented simple cycle are either equal or
inverses of one another. -/
theorem IsDicycle.eq_or_eq_inv_of_toSimpleCycle_eq [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {c₁ c₂ : Equiv.Perm V} (hc₁ : IsDicycle G c₁)
    (hc₂ : IsDicycle G c₂) (hγ : toSimpleCycle hc₁ = toSimpleCycle hc₂) :
    c₁ = c₂ ∨ c₁ = c₂⁻¹ := by
  have h3 := hc₁.2.1
  have hE : cyclePermEdges c₁ = cyclePermEdges c₂ := congrArg SimpleCycle.edges hγ
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #c₁.supportFinset)
  have hu₀₂ : u₀ ∈ c₂.supportFinset := by
    rw [mem_support_iff_exists_mem_cyclePermEdges, ← hE]
    exact mem_support_iff_exists_mem_cyclePermEdges.mp hu₀
  have hmem : s(u₀, c₂ u₀) ∈ cyclePermEdges c₁ :=
    hE ▸ mem_cyclePermEdges_iff.mpr ⟨u₀, hu₀₂, rfl⟩
  rcases eq_apply_or_eq_inv_apply_of_mem_cyclePermEdges hmem with h1 | h2
  · exact Or.inl (eq_of_cyclePermEdges_eq_of_apply_eq hc₁ hc₂ hE hu₀ h1)
  · right
    have hinv_eq : c₁⁻¹ = c₂ :=
      eq_of_cyclePermEdges_eq_of_apply_eq hc₁.inv hc₂ (by simpa [cyclePermEdges_inv] using hE)
        (by simpa [Equiv.Perm.supportFinset_inv] using hu₀) h2
    exact inv_eq_iff_eq_inv.mp hinv_eq

end DicycleBridge

end Sachs

section WalkCycleBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every cycle permutation of length `≥ 3` whose arcs lie in `G` traces a closed cycle walk
`w : G.Walk u u` of length `#c.support` with undirected edge set `dicycleEdges c`. -/
theorem exists_isCycle_of_permCycle {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : c.IsCycle) (h3 : 3 ≤ #c.supportFinset) (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) :
    ∃ (u : V) (w : G.Walk u u),
      w.IsCycle ∧ w.length = #c.supportFinset ∧ w.edges.toFinset = dicycleEdges c :=
  Sachs.exists_walk_isCycle_of_isDicycle ⟨hc, h3, hadj⟩

/-- Every closed cycle walk `w : G.Walk u u` is traversed by a cycle permutation `c : Equiv.Perm V`
of order `w.length` whose arcs all lie in `G` and whose undirected edge set equals
`w.edges.toFinset`. -/
theorem Walk.IsCycle.exists_permCycle {G : _root_.SimpleGraph V} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) :
    ∃ c : Equiv.Perm V, c.IsCycle ∧ #c.supportFinset = w.length ∧
      (∀ x ∈ c.supportFinset, G.Adj x (c x)) ∧ dicycleEdges c = w.edges.toFinset := by
  let L : List V := w.support.tail
  have hnodup : L.Nodup := hw.support_nodup
  have hlen : L.length = w.length := by simp [L, Walk.length_support]
  have h3 : 3 ≤ L.length := hlen ▸ hw.three_le_length
  have hws : w.support = u :: L := walk_support_eq_cons w
  have hcard : #L.formPerm.supportFinset = L.length := by
    rw [List.supportFinset_formPerm_of_nodup L hnodup fun x hx ↦ by
      have : L.length = 1 := hx ▸ rfl; omega, List.toFinset_card_of_nodup hnodup]
  have hgl : L[L.length - 1]'(by omega) = u := by
    have hgetLast : w.support.getLast (Walk.support_ne_nil w) = u := Walk.getLast_support w
    have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hglL : L.getLast hneL = u := by
      simpa [hws, List.getLast_cons hneL] using hgetLast
    rwa [List.getLast_eq_getElem] at hglL
  have hadj : ∀ x ∈ L.formPerm.supportFinset, G.Adj x (L.formPerm x) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ :=
      List.getElem_of_mem (List.mem_of_formPerm_apply_ne (Equiv.Perm.mem_supportFinset_iff.mp hx))
    rw [List.formPerm_apply_getElem L hnodup i hi]
    have hchain : (u :: L).IsChain G.Adj := hws ▸ Walk.isChain_adj_support w
    by_cases hlt : i + 1 < L.length
    · have hmod : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlt := by
        simp [Nat.mod_eq_of_lt hlt]
      rw [hmod]
      exact (List.isChain_iff_getElem.mp hchain) (i + 1) (by simp; omega)
    · have hilast : i + 1 = L.length := by omega
      have hmod0 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
        simp [hilast]
      have hidxeq : L[i]'hi = u := by
        rw [← hgl]
        simp [show i = L.length - 1 by omega]
      rw [hmod0, hidxeq]
      exact (List.isChain_iff_getElem.mp hchain) 0 (by simp; omega)
  have hcyc_perm : L.formPerm.IsCycle := List.isCycle_formPerm hnodup (by omega)
  refine ⟨L.formPerm, hcyc_perm, hcard.trans hlen, hadj, ?_⟩
  have hsub : dicycleEdges L.formPerm ⊆ w.edges.toFinset := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_dicycleEdges_iff.mp he
    have hxL : x ∈ L := by
      rw [List.supportFinset_formPerm_of_nodup L hnodup fun _ h ↦ by
        have : L.length = 1 := h ▸ rfl; omega, List.mem_toFinset] at hx
      exact hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
    rw [List.formPerm_apply_getElem L hnodup i hi, List.mem_toFinset]
    by_cases hlt : i + 1 < L.length
    · have hmod : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlt := by
        simp [Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have hm := mem_edges_of_support_getElem w (i + 1) (by rw [hws]; simp; omega)
      simpa [hws] using hm
    · have hilast : i + 1 = L.length := by omega
      have hmod0 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
        simp [hilast]
      have hidxeq : L[i]'hi = u := by
        rw [← hgl]
        simp [show i = L.length - 1 by omega]
      rw [hmod0, hidxeq]
      have hm := mem_edges_of_support_getElem w 0 (by rw [hws]; simp; omega)
      have hm' : s(u, L[0]'(by omega)) ∈ w.edges := by simpa [hws] using hm
      exact (Sym2.eq_swap : s(L[0]'(by omega), u) = s(u, L[0]'(by omega))) ▸ hm'
  have hinj : Set.InjOn (fun x ↦ s(x, L.formPerm x)) (L.formPerm.supportFinset : Set V) := by
    intro x hx y _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨hxy, _⟩ | ⟨hxy, hyx⟩
    · exact hxy
    · have hpow2 : (L.formPerm ^ 2) x = x := by
        simpa only [pow_two, Equiv.Perm.mul_apply] using (congrArg L.formPerm hyx).trans hxy.symm
      have hdvd : L.formPerm.supportFinset.card ∣ 2 := hcyc_perm.orderOf ▸ orderOf_dvd_of_pow_eq_one
        ((hcyc_perm.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.mp hx)).mpr hpow2)
      have hle2 : L.formPerm.supportFinset.card ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  have hcard_eq : w.edges.toFinset.card ≤ #(dicycleEdges L.formPerm) := by
    rw [dicycleEdges_def, Finset.card_image_of_injOn hinj, hcard,
      List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges, hlen]
  exact Finset.eq_of_subset_of_card_le hsub hcard_eq

/-- Every `SimpleCycle G` is traversed by a cycle permutation `c : Equiv.Perm V` of order
`γ.length` whose arcs all lie in `G` and whose undirected edge set equals `γ.edges`. -/
theorem SimpleCycle.exists_permCycle {G : _root_.SimpleGraph V} (γ : SimpleCycle G) :
    ∃ c : Equiv.Perm V, c.IsCycle ∧ #c.supportFinset = γ.length ∧
      (∀ x ∈ c.supportFinset, G.Adj x (c x)) ∧ dicycleEdges c = γ.edges := by
  obtain ⟨u, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  obtain ⟨c, hc_cyc, hc_len, hc_adj, hc_edges⟩ := Walk.IsCycle.exists_permCycle hw
  exact ⟨c, hc_cyc, by simpa using hc_len, hc_adj,
    hc_edges.trans (_root_.SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset w hw).symm⟩

/-- Every even-length `SimpleCycle G` admits an even dicycle with the same undirected edge set. -/
theorem SimpleCycle.exists_isEvenDicycle_of_even {G : _root_.SimpleGraph V} (γ : SimpleCycle G)
    (heven : Even γ.length) :
    ∃ c : Equiv.Perm V, G.IsEvenDicycle c ∧ dicycleEdges c = γ.edges := by
  obtain ⟨c, hc_cyc, hc_len, hc_adj, hc_edges⟩ := SimpleCycle.exists_permCycle γ
  have h4 : 4 ≤ #c.supportFinset := by
    have h3 := γ.three_le_length
    rcases heven with ⟨m, hm⟩
    omega
  exact ⟨c, ⟨hc_cyc, h4, hc_len ▸ heven, hc_adj⟩, hc_edges⟩

/-- Every unoriented simple cycle `γ : SimpleCycle G` arises from at least one directed cycle
permutation `c : Equiv.Perm V` on `G`. -/
theorem Sachs.exists_isDicycle_of_simpleCycle {G : _root_.SimpleGraph V} (γ : SimpleCycle G) :
    ∃ c : Equiv.Perm V, ∃ hc : Sachs.IsDicycle G c, Sachs.toSimpleCycle hc = γ := by
  obtain ⟨c, hc_cyc, hc_len, hc_adj, hc_edges⟩ := SimpleCycle.exists_permCycle γ
  have h3 : 3 ≤ #c.supportFinset := hc_len.symm ▸ γ.three_le_length
  let hc : Sachs.IsDicycle G c := ⟨hc_cyc, h3, hc_adj⟩
  exact ⟨c, hc, _root_.SimpleGraph.SimpleCycle.ext hc_edges⟩

/-- Every even dicycle `c` of `G` is a directed cycle permutation in the sense of
`PaperLib.SimpleGraph.Sachs.IsDicycle`. -/
theorem IsEvenDicycle.isDicycle {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) : Sachs.IsDicycle G c :=
  ⟨hc.isCycle, by linarith [hc.four_le_card_support], fun _ hx ↦ hc.adj_apply hx⟩

/-- Every even dicycle `c` of `G` induces an unoriented `SimpleCycle G` with edge set
`dicycleEdges c` and even length `#c.support`. -/
noncomputable def IsEvenDicycle.toSimpleCycle {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) : SimpleCycle G :=
  Sachs.toSimpleCycle (IsEvenDicycle.isDicycle hc)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsEvenDicycle.toSimpleCycle`. -/
theorem IsEvenDicycle.toSimpleCycle_def {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    IsEvenDicycle.toSimpleCycle hc = Sachs.toSimpleCycle (IsEvenDicycle.isDicycle hc) := by
  rfl

/-- The edge set of `IsEvenDicycle.toSimpleCycle hc` coincides with `dicycleEdges c`. -/
@[simp]
theorem IsEvenDicycle.edges_toSimpleCycle {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    (IsEvenDicycle.toSimpleCycle hc).edges = dicycleEdges c :=
  Sachs.edges_toSimpleCycle (IsEvenDicycle.isDicycle hc)

/-- The vertex set of `IsEvenDicycle.toSimpleCycle hc` equals the permutation support
`c.support`. -/
@[simp]
theorem IsEvenDicycle.verts_toSimpleCycle {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    (IsEvenDicycle.toSimpleCycle hc).verts = c.supportFinset :=
  Sachs.verts_toSimpleCycle (IsEvenDicycle.isDicycle hc)

/-- The length of `IsEvenDicycle.toSimpleCycle hc` equals `#c.support`. -/
@[simp]
theorem IsEvenDicycle.length_toSimpleCycle {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    (IsEvenDicycle.toSimpleCycle hc).length = #c.supportFinset :=
  Sachs.length_toSimpleCycle (IsEvenDicycle.isDicycle hc)

/-- An even dicycle and its inverse induce the same unoriented simple cycle. -/
@[simp]
theorem IsEvenDicycle.toSimpleCycle_inv {G : _root_.SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    IsEvenDicycle.toSimpleCycle hc.inv = IsEvenDicycle.toSimpleCycle hc :=
  _root_.SimpleGraph.SimpleCycle.ext (dicycleEdges_inv c)

end WalkCycleBridge

section Witnesses

/-- Concrete edge-set witness on `C₄`: `IsEvenDicycle.toSimpleCycle isEvenDicycle_finRotate_four`
has edges `dicycleEdges (finRotate 4)`. -/
theorem edges_toSimpleCycle_finRotate_four :
    (IsEvenDicycle.toSimpleCycle isEvenDicycle_finRotate_four).edges =
      dicycleEdges (finRotate 4) :=
  IsEvenDicycle.edges_toSimpleCycle isEvenDicycle_finRotate_four

/-- Concrete length witness on `C₄`: `IsEvenDicycle.toSimpleCycle isEvenDicycle_finRotate_four`
has length `4`. -/
theorem length_toSimpleCycle_finRotate_four :
    (IsEvenDicycle.toSimpleCycle isEvenDicycle_finRotate_four).length = 4 := by
  simp [supportFinset_finRotate]

/-- Reverse bridge witness: the induced `SimpleCycle` of `finRotate 4` admits an even dicycle in
`cycleGraph 4` with the same undirected edge set. -/
theorem exists_isEvenDicycle_of_even_cycleGraph_four :
    ∃ c : Equiv.Perm (Fin 4),
      (cycleGraph 4).IsEvenDicycle c ∧
        dicycleEdges c = (IsEvenDicycle.toSimpleCycle isEvenDicycle_finRotate_four).edges :=
  SimpleCycle.exists_isEvenDicycle_of_even
    (IsEvenDicycle.toSimpleCycle isEvenDicycle_finRotate_four)
    (by rw [length_toSimpleCycle_finRotate_four]; exact ⟨2, rfl⟩)

end Witnesses

end PaperLib.SimpleGraph
