/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bapat's Laplacian–Distance Identity and Goubko's Bilinear Characterization of Trees

This module develops Bapat's Laplacian–distance matrix identity for finite trees, Goubko's
bilinear matrix characterization of trees (without assuming arborescent degree sum or symmetry),
arborescent degree sequences, and the internal-vertex upper bound on tree distances.

1. **Arborescent degree sequences (`SimpleGraph.IsArborescent`)**:
   degree-sum predicate `∑ v, d v = 2 * (|V| - 1)` characterizing trees among finite connected
   graphs (`SimpleGraph.isTree_of_connected_of_isArborescent`) and among nonempty finite acyclic
   graphs (`SimpleGraph.isTree_of_isAcyclic_of_isArborescent`).
2. **Bapat's forward Laplacian–distance identity**:
   for a tree `T`, every pair `i ≠ j` admits a unique neighbor `q` of `i` strictly closer to `j`
   (`SimpleGraph.IsTree.existsUnique_neighbor_dist_add_one`), yielding the off-diagonal neighbor-sum
   identity (`SimpleGraph.IsTree.sum_neighbor_dist_sub_degree_mul_dist`) and the full matrix
   identity `L(T) * D(T) + 2 • I = (2 - deg_T(i))` over any commutative ring `R`
   (`SimpleGraph.IsTree.lapMatrix_mul_distanceMatrix_add_two_one`).
3. **Goubko's bilinear converse characterization of trees**:
   on any nonempty finite graph `G`, any matrix `D : V → V → ℝ` vanishing on the diagonal, at least
   `1` on edges, and satisfying `(D * A(G) - Deg(G) * D) i j = deg_G(i) - 2` for `i ≠ j` forces
   `G.IsTree` and `D i j = G.dist i j` identically
   (`SimpleGraph.isAcyclic_and_eq_one_of_laplacian_dist_eq`,
   `SimpleGraph.isTree_and_eq_dist_of_laplacian_dist_eq`).
4. **Tree diameter upper bounds**:
   for any tree `T` and vertices `u, v`, `T.dist u v ≤ #{w | 1 < T.degree w} + 1`
   (`SimpleGraph.IsTree.dist_le_card_internal_add_one`,
   `SimpleGraph.IsTree.dist_le_card_internal_add_two`).
5. **Concrete witnesses and sharpness counterexamples**:
   explicit path witness on `Fin 3` (`SimpleGraph.bapat_pathGraph_three_witness`,
   `SimpleGraph.goubko_pathGraph_three_witness`), impossibility on `K₃` with `1 ≤ D i j`
   (`SimpleGraph.not_exists_laplacian_dist_eq_top_fin_three`), and sharpness of `1 ≤ D i j` via
   `D = 0` on `K₃` (`SimpleGraph.laplacian_dist_eq_zero_top_fin_three`).

## Main declarations

- `SimpleGraph.IsArborescent`, `SimpleGraph.isArborescent_def`, `SimpleGraph.isArborescent_iff`,
  `SimpleGraph.isArborescent_comp_equiv`, `SimpleGraph.IsTree.isArborescent_degree`,
  `SimpleGraph.isTree_of_connected_of_isArborescent`,
  `SimpleGraph.isTree_of_isAcyclic_of_isArborescent`,
  `SimpleGraph.isTree_iff_connected_and_isArborescent`,
  `SimpleGraph.isTree_iff_isAcyclic_and_isArborescent`
- `SimpleGraph.IsTree.existsUnique_neighbor_dist_add_one`,
  `SimpleGraph.IsTree.sum_neighbor_dist_sub_degree_mul_dist`,
  `SimpleGraph.IsTree.lapMatrix_mul_distanceMatrix_apply_of_ne`,
  `SimpleGraph.IsTree.lapMatrix_mul_distanceMatrix_apply_self`,
  `SimpleGraph.IsTree.lapMatrix_mul_distanceMatrix_add_two_one`
- `SimpleGraph.isAcyclic_and_eq_one_of_laplacian_dist_eq`,
  `SimpleGraph.isTree_and_eq_dist_of_laplacian_dist_eq`
- `SimpleGraph.IsTree.dist_le_card_internal_add_one`,
  `SimpleGraph.IsTree.dist_le_card_internal_add_two`
- `SimpleGraph.isArborescent_degree_pathGraph`,
  `SimpleGraph.not_isArborescent_degree_top_fin_three`,
  `SimpleGraph.bapat_pathGraph_three_witness`, `SimpleGraph.goubko_pathGraph_three_witness`,
  `SimpleGraph.dist_pathGraph_three_zero_two`,
  `SimpleGraph.not_exists_laplacian_dist_eq_top_fin_three`,
  `SimpleGraph.laplacian_dist_eq_zero_top_fin_three`

## References

* Alexander Veremyev, Mikhail Goubko, *Mixed-Integer Approaches to Constrained Optimum
  Communication Spanning Tree Problem*, arXiv:2101.03872 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Arborescent Degree Sequences -/

section Arborescent

/-- A sequence `d : V → ℕ` on a finite vertex type is *arborescent* if its entries sum to
`2 * (Fintype.card V - 1)`. -/
def IsArborescent {V : Type*} [Fintype V] (d : V → ℕ) : Prop :=
  ∑ v : V, d v = 2 * (Fintype.card V - 1)

theorem isArborescent_def {V : Type*} [Fintype V] (d : V → ℕ) :
    IsArborescent d = (∑ v : V, d v = 2 * (Fintype.card V - 1)) := rfl

@[simp, grind =]
theorem isArborescent_iff {V : Type*} [Fintype V] (d : V → ℕ) :
    IsArborescent d ↔ ∑ v : V, d v = 2 * (Fintype.card V - 1) := Iff.rfl

/-- Arborescence of a degree sequence is invariant under vertex relabeling. -/
theorem isArborescent_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (d : W → ℕ) : IsArborescent (d ∘ e) ↔ IsArborescent d := by
  simp only [isArborescent_iff, Function.comp_apply, Fintype.card_congr e]
  rw [Fintype.sum_equiv e (fun v ↦ d (e v)) d fun _ ↦ rfl]

/-- The degree sequence of any finite tree is arborescent. -/
theorem IsTree.isArborescent_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) : IsArborescent (fun v ↦ G.degree v) := by
  classical
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hcard := hG.card_edgeFinset
  rw [isArborescent_iff, hdeg]
  omega

/-- A connected finite graph with an arborescent degree sequence is a tree. -/
theorem isTree_of_connected_of_isArborescent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (harb : IsArborescent (fun v ↦ G.degree v)) :
    G.IsTree := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hdeg := G.sum_degrees_eq_twice_card_edges
  rw [isArborescent_iff] at harb
  have hcard : G.edgeFinset.card + 1 = Fintype.card V := by omega
  refine isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  simpa only [Nat.card_eq_fintype_card, ← G.edgeFinset_card] using hcard

/-- An acyclic graph on a nonempty finite vertex type with an arborescent degree sequence is a
tree. -/
theorem isTree_of_isAcyclic_of_isArborescent {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hacyc : G.IsAcyclic)
    (harb : IsArborescent (fun v ↦ G.degree v)) : G.IsTree := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdeg := G.sum_degrees_eq_twice_card_edges
  rw [isArborescent_iff] at harb
  have hcard : G.edgeFinset.card + 1 = Fintype.card V := by omega
  refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hacyc, ?_⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  exact hcard

/-- A finite graph is a tree iff it is connected and its degree sequence is arborescent. -/
theorem isTree_iff_connected_and_isArborescent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.IsTree ↔ G.Connected ∧ IsArborescent (fun v ↦ G.degree v) :=
  ⟨fun h ↦ ⟨h.connected, h.isArborescent_degree⟩,
   fun ⟨hconn, harb⟩ ↦ isTree_of_connected_of_isArborescent hconn harb⟩

/-- A graph on a nonempty finite vertex type is a tree iff it is acyclic and its degree sequence is
arborescent. -/
theorem isTree_iff_isAcyclic_and_isArborescent {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTree ↔ G.IsAcyclic ∧ IsArborescent (fun v ↦ G.degree v) :=
  ⟨fun h ↦ ⟨h.isAcyclic, h.isArborescent_degree⟩,
   fun ⟨hacyc, harb⟩ ↦ isTree_of_isAcyclic_of_isArborescent hacyc harb⟩

end Arborescent

/-! ### 2. Bapat's Forward Laplacian–Distance Identity for Trees -/

section BapatIdentity

private lemma IsTree.dist_eq_length_of_isPath_aux {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) : T.dist u v = p.length := by
  obtain ⟨r, hr, hlen⟩ := hT.connected.exists_path_of_dist u v
  have heq : (⟨r, hr⟩ : T.Path u v) = ⟨p, hp⟩ := (hT.isAcyclic.subsingleton_path u v).elim _ _
  exact hlen.symm.trans (congrArg (fun q : T.Path u v ↦ q.val.length) heq)

/-- In a finite tree `T`, for any distinct vertices `i ≠ j`, there is a unique neighbor `q` of `i`
satisfying `T.dist q j + 1 = T.dist i j`, and every other neighbor `k ≠ q` of `i` satisfies
`T.dist k j = T.dist i j + 1`. -/
theorem IsTree.existsUnique_neighbor_dist_add_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {i j : V} (hij : i ≠ j) :
    ∃! q, q ∈ T.neighborFinset i ∧ T.dist q j + 1 = T.dist i j ∧
      ∀ k ∈ T.neighborFinset i, k ≠ q → T.dist k j = T.dist i j + 1 := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist i j
  have hp_not_nil : ¬p.Nil := Walk.not_nil_of_ne hij
  let q : V := p.snd
  have hadj_iq : T.Adj i q := p.adj_snd hp_not_nil
  have hq_mem : q ∈ T.neighborFinset i := (T.mem_neighborFinset i q).mpr hadj_iq
  have hq_dist : T.dist q j + 1 = T.dist i j := by
    have htail_len : p.tail.length + 1 = p.length := p.length_tail_add_one hp_not_nil
    have htail_dist : T.dist q j = p.tail.length := hT.dist_eq_length_of_isPath_aux hp.tail
    omega
  have hrest : ∀ k ∈ T.neighborFinset i, k ≠ q → T.dist k j = T.dist i j + 1 := by
    intro k hk hkq
    have hadj_ik : T.Adj i k := (T.mem_neighborFinset i k).mp hk
    have hd := hT.dist_eq_dist_add_one_of_adj j hadj_ik
    rw [T.dist_comm (u := j) (v := i), T.dist_comm (u := j) (v := k)] at hd
    rcases hd with hminus | hplus
    · exfalso
      obtain ⟨r, hr, hrlen⟩ := hT.connected.exists_path_of_dist k j
      let w : T.Walk i j := Walk.cons hadj_ik r
      have hw_len : w.length = T.dist i j := by
        rw [Walk.length_cons, hrlen, ← hminus]
      have hw_path : w.IsPath := w.isPath_of_length_eq_dist hw_len
      have heq_path : (⟨w, hw_path⟩ : T.Path i j) = ⟨p, hp⟩ :=
        (hT.isAcyclic.subsingleton_path i j).elim _ _
      have hsnd : w.snd = p.snd := congrArg (fun s : T.Path i j ↦ s.val.snd) heq_path
      rw [Walk.snd_cons] at hsnd
      exact hkq hsnd
    · exact hplus
  refine ⟨q, ⟨hq_mem, hq_dist, hrest⟩, ?_⟩
  rintro q' ⟨hq'_mem, hq'_dist, -⟩
  by_contra hne
  have := hrest q' hq'_mem hne
  omega

/-- Over any commutative ring `R`, the neighbor-distance sum at `i ≠ j` in a finite tree `T`
satisfies
`∑ k ∈ T.neighborFinset i, (T.dist k j : R) - (T.degree i : R) * (T.dist i j : R) =
  (T.degree i : R) - 2`. -/
theorem IsTree.sum_neighbor_dist_sub_degree_mul_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (R : Type*) [CommRing R] {i j : V} (hij : i ≠ j) :
    ∑ k ∈ T.neighborFinset i, (T.dist k j : R) - (T.degree i : R) * (T.dist i j : R) =
      (T.degree i : R) - 2 := by
  classical
  obtain ⟨q, ⟨hq_mem, hq_dist, hrest⟩, -⟩ := hT.existsUnique_neighbor_dist_add_one hij
  have hdeg_pos : 1 ≤ T.degree i := by
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨q, hq_mem⟩
  have hsplit : ∑ k ∈ T.neighborFinset i, (T.dist k j : R) =
      (T.dist q j : R) + ∑ k ∈ (T.neighborFinset i).erase q, (T.dist k j : R) :=
    (Finset.add_sum_erase (T.neighborFinset i) (fun k ↦ (T.dist k j : R)) hq_mem).symm
  have hq_cast : (T.dist q j : R) = (T.dist i j : R) - 1 := by
    apply eq_sub_of_add_eq
    rw [← Nat.cast_one, ← Nat.cast_add, hq_dist]
  have herase_sum : ∑ k ∈ (T.neighborFinset i).erase q, (T.dist k j : R) =
      ((T.degree i : R) - 1) * ((T.dist i j : R) + 1) := by
    have hcongr : ∑ k ∈ (T.neighborFinset i).erase q, (T.dist k j : R) =
        ∑ _k ∈ (T.neighborFinset i).erase q, ((T.dist i j : R) + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_erase] at hk
      rw [hrest k hk.2 hk.1, Nat.cast_add, Nat.cast_one]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hq_mem, T.card_neighborFinset_eq_degree,
      nsmul_eq_mul, Nat.cast_sub hdeg_pos, Nat.cast_one]
  rw [hsplit, hq_cast, herase_sum]
  ring

private lemma lapMatrix_mul_distanceMatrix_apply_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (G.lapMatrix R * G.distanceMatrix R) i j =
      (G.degree i : R) * (G.dist i j : R) - ∑ k ∈ G.neighborFinset i, (G.dist k j : R) := by
  have hmul : (G.lapMatrix R * G.distanceMatrix R) i j =
      (G.lapMatrix R *ᵥ fun k ↦ G.distanceMatrix R k j) i := rfl
  rw [hmul, SimpleGraph.lapMatrix_mulVec_apply]
  simp only [distanceMatrix_apply]

/-- For distinct vertices `i ≠ j` in a finite tree `T`, entry `(i, j)` of
`T.lapMatrix R * T.distanceMatrix R` equals `2 - (T.degree i : R)`. -/
theorem IsTree.lapMatrix_mul_distanceMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (R : Type*) [CommRing R] {i j : V}
    (hij : i ≠ j) : (T.lapMatrix R * T.distanceMatrix R) i j = 2 - (T.degree i : R) := by
  rw [lapMatrix_mul_distanceMatrix_apply_eq]
  have hsum := hT.sum_neighbor_dist_sub_degree_mul_dist R hij
  rw [← neg_sub (∑ k ∈ T.neighborFinset i, (T.dist k j : R)) ((T.degree i : R) * (T.dist i j : R)),
    hsum, neg_sub]

/-- For every vertex `i` of a finite tree `T`, the diagonal entry `(i, i)` of
`T.lapMatrix R * T.distanceMatrix R` equals `-(T.degree i : R)`. -/
theorem IsTree.lapMatrix_mul_distanceMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (R : Type*) [CommRing R] (i : V) :
    (T.lapMatrix R * T.distanceMatrix R) i i = -(T.degree i : R) := by
  rw [lapMatrix_mul_distanceMatrix_apply_eq]
  have hdiag : T.dist i i = 0 := hT.connected.dist_eq_zero_iff.mpr rfl
  have hnbr : ∑ k ∈ T.neighborFinset i, (T.dist k i : R) = (T.degree i : R) := by
    have hcongr : ∑ k ∈ T.neighborFinset i, (T.dist k i : R) =
        ∑ _k ∈ T.neighborFinset i, (1 : R) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hadj : T.Adj k i := ((T.mem_neighborFinset i k).mp hk).symm
      rw [dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
    rw [hcongr, Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  rw [hdiag, Nat.cast_zero, mul_zero, zero_sub, hnbr]

/-- **Bapat's Laplacian–distance matrix identity for trees**: over any commutative ring `R`,
`T.lapMatrix R * T.distanceMatrix R + 2 • 1 = Matrix.of (fun i _ ↦ 2 - (T.degree i : R))`. -/
theorem IsTree.lapMatrix_mul_distanceMatrix_add_two_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (R : Type*) [CommRing R] :
    T.lapMatrix R * T.distanceMatrix R + 2 • (1 : Matrix V V R) =
      Matrix.of (fun i _ ↦ 2 - (T.degree i : R)) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hT.lapMatrix_mul_distanceMatrix_apply_self, two_nsmul]
    ring
  · simp only [hij, ↓reduceIte, smul_zero, add_zero,
      hT.lapMatrix_mul_distanceMatrix_apply_of_ne R hij]

end BapatIdentity

/-! ### 3. Goubko's Bilinear Converse Characterization of Trees -/

section GoubkoConverse

private lemma sum_neighbor_sub_degree_mul_eq_zero_of_closed {V R : Type*} [Fintype V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S) (f : V → R) :
    ∑ i ∈ S, (∑ k ∈ G.neighborFinset i, f k - (G.degree i : R) * f i) = 0 := by
  classical
  rw [Finset.sum_sub_distrib]
  have hswap : ∑ i ∈ S, ∑ k ∈ G.neighborFinset i, f k = ∑ k ∈ S, (G.degree k : R) * f k := by
    calc ∑ i ∈ S, ∑ k ∈ G.neighborFinset i, f k
        = ∑ i ∈ S, ∑ k ∈ S, if G.Adj i k then f k else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
          simp only [Finset.mem_filter, mem_neighborFinset]
          exact ⟨fun h ↦ ⟨hclosed i hi k h, h⟩, And.right⟩
      _ = ∑ k ∈ S, ∑ i ∈ S, if G.Adj i k then f k else 0 := Finset.sum_comm
      _ = ∑ k ∈ S, (G.degree k : R) * f k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hset : S.filter (fun i ↦ G.Adj i k) = G.neighborFinset k := by
            ext i
            simp only [Finset.mem_filter, mem_neighborFinset]
            exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hclosed k hk i h, h.symm⟩⟩
          rw [← Finset.sum_filter, hset, Finset.sum_const, G.card_neighborFinset_eq_degree,
            nsmul_eq_mul]
  rw [hswap, sub_self]

private lemma sum_degree_supp_toFinset_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [DecidablePred (· ∈ C.supp)] :
    ∑ i ∈ C.supp.toFinset, G.degree i = 2 * C.toSimpleGraph.edgeSet.ncard := by
  classical
  have hdeg_eq : ∀ x : C, C.toSimpleGraph.degree x = G.degree x.val := fun x ↦ by
    rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.val)
      (fun y hy ↦ (G.mem_neighborFinset _ _).mpr ((C.toSimpleGraph.mem_neighborFinset _ _).mp hy))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
    have hadj : G.Adj x.val u := (G.mem_neighborFinset _ _).mp hu
    have huC : u ∈ C.supp := C.mem_supp_of_adj_mem_supp x.property hadj
    exact ⟨⟨u, huC⟩, (C.toSimpleGraph.mem_neighborFinset _ _).mpr hadj, rfl⟩
  have hbij : ∑ i ∈ C.supp.toFinset, G.degree i = ∑ x : C, C.toSimpleGraph.degree x := by
    symm
    refine Finset.sum_bij (fun (x : C) _ ↦ x.val)
      (fun x _ ↦ Set.mem_toFinset.mpr x.property)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, Set.mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ hdeg_eq x)
  rw [hbij, C.toSimpleGraph.sum_degrees_eq_twice_card_edges,
    ← C.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma card_supp_toFinset_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) [DecidablePred (· ∈ C.supp)] :
    C.supp.toFinset.card = Nat.card C := by
  rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma connectedComponent_isAcyclic_and_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : V → V → ℝ}
    (hdiag : ∀ i, D i i = 0)
    (hge : ∀ i j, G.Adj i j → 1 ≤ D i j)
    (heq : ∀ i j, i ≠ j →
      ∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j = (G.degree i : ℝ) - 2)
    (C : G.ConnectedComponent) :
    C.toSimpleGraph.IsAcyclic ∧
      ∀ j ∈ C.supp, ∀ k ∈ G.neighborFinset j, D k j = 1 := by
  classical
  let S : Finset V := C.supp.toFinset
  have hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S := fun i hi k hik ↦
    Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hik)
  have hm_pos : 1 ≤ S.card := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact Finset.card_pos.mpr ⟨v, Set.mem_toFinset.mpr hv⟩
  have hcard_S : S.card = Nat.card C := card_supp_toFinset_eq G C
  have hm_le : S.card ≤ C.toSimpleGraph.edgeSet.ncard + 1 := by
    have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [← hcard_S, Nat.card_coe_set_eq] at hconn
    exact hconn
  have hdeg_sum : ∑ i ∈ S, (G.degree i : ℝ) = 2 * (C.toSimpleGraph.edgeSet.ncard : ℝ) := by
    have hnat : ∑ i ∈ S, G.degree i = 2 * C.toSimpleGraph.edgeSet.ncard :=
      sum_degree_supp_toFinset_eq G C
    exact_mod_cast hnat
  have hrow : ∀ j ∈ S, ∑ k ∈ G.neighborFinset j, D k j +
      ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) = 0 := by
    intro j hj
    have hzero := sum_neighbor_sub_degree_mul_eq_zero_of_closed G S hclosed (fun i ↦ D i j)
    rw [← Finset.add_sum_erase S _ hj, hdiag j, mul_zero, sub_zero] at hzero
    have hcongr : ∑ i ∈ S.erase j, (∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j) =
        ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact heq i j (Finset.mem_erase.mp hi).1
    rw [← hcongr, hzero]
  have htot := Finset.sum_congr (s₁ := S) rfl hrow
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at htot
  have hsecond : ∑ j ∈ S, ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) =
      ((S.card : ℝ) - 1) * (2 * (C.toSimpleGraph.edgeSet.ncard : ℝ) - 2 * (S.card : ℝ)) := by
    have hcongr : ∑ j ∈ S, ∑ i ∈ S.erase j, ((G.degree i : ℝ) - 2) =
        ∑ j ∈ S, ((∑ i ∈ S, ((G.degree i : ℝ) - 2)) - ((G.degree j : ℝ) - 2)) :=
      Finset.sum_congr rfl fun j hj ↦
        eq_sub_of_add_eq' (Finset.add_sum_erase S (fun i ↦ (G.degree i : ℝ) - 2) hj)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hdeg_sum]
    ring
  have hones : ∑ j ∈ S, ∑ _k ∈ G.neighborFinset j, (1 : ℝ) =
      2 * (C.toSimpleGraph.edgeSet.ncard : ℝ) := by
    simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    exact hdeg_sum
  have hge_sum : 2 * (C.toSimpleGraph.edgeSet.ncard : ℝ) ≤
      ∑ j ∈ S, ∑ k ∈ G.neighborFinset j, D k j := by
    rw [← hones]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
    exact hge k j ((G.mem_neighborFinset j k).mp hk).symm
  rw [hsecond] at htot
  have hm_real : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hm_pos
  have hdiff_nonneg : (0 : ℝ) ≤
      (C.toSimpleGraph.edgeSet.ncard : ℝ) - ((S.card : ℝ) - 1) := by
    have hm_le_real : (S.card : ℝ) ≤ (C.toSimpleGraph.edgeSet.ncard : ℝ) + 1 := by
      exact_mod_cast hm_le
    linarith
  have hprod_le : 2 * (S.card : ℝ) *
      ((C.toSimpleGraph.edgeSet.ncard : ℝ) - ((S.card : ℝ) - 1)) ≤ 0 := by
    linarith
  have hprod_eq : (C.toSimpleGraph.edgeSet.ncard : ℝ) - ((S.card : ℝ) - 1) = 0 := by
    nlinarith
  have hcard_edge : C.toSimpleGraph.edgeSet.ncard + 1 = S.card := by
    have heq_real : (C.toSimpleGraph.edgeSet.ncard : ℝ) + 1 = (S.card : ℝ) := by linarith
    exact_mod_cast heq_real
  have htree : C.toSimpleGraph.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨C.connected_toSimpleGraph, ?_⟩
    rw [← hcard_S, Nat.card_coe_set_eq]
    exact hcard_edge
  have hsum_diff : ∑ j ∈ S, ∑ k ∈ G.neighborFinset j, (D k j - 1) = 0 := by
    have hsub : ∑ j ∈ S, ∑ k ∈ G.neighborFinset j, (D k j - 1) =
        (∑ j ∈ S, ∑ k ∈ G.neighborFinset j, D k j) - 2 * (C.toSimpleGraph.edgeSet.ncard : ℝ) := by
      simp only [Finset.sum_sub_distrib, hones]
    have he_eq : (C.toSimpleGraph.edgeSet.ncard : ℝ) = (S.card : ℝ) - 1 := sub_eq_zero.mp hprod_eq
    rw [hsub]
    nlinarith [htot, he_eq]
  have hnonneg : ∀ j ∈ S, 0 ≤ ∑ k ∈ G.neighborFinset j, (D k j - 1) := fun j _ ↦
    Finset.sum_nonneg fun k hk ↦
      sub_nonneg.mpr (hge k j ((G.mem_neighborFinset j k).mp hk).symm)
  refine ⟨htree.isAcyclic, fun j hj k hk ↦ ?_⟩
  have hjS : j ∈ S := Set.mem_toFinset.mpr hj
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_diff j hjS
  have hk_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k' hk' ↦
    sub_nonneg.mpr (hge k' j ((G.mem_neighborFinset j k').mp hk').symm)).mp hj_zero k hk
  linarith

/-- **Goubko's acyclicity and edge-unit theorem**: if `D : V → V → ℝ` vanishes on the diagonal,
is at least `1` on all edges, and satisfies `(D * A(G) - Deg(G) * D) i j = deg_G(i) - 2` for all
`i ≠ j`, then `G` is acyclic and `D i j = 1` on every edge of `G`. -/
theorem isAcyclic_and_eq_one_of_laplacian_dist_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : V → V → ℝ}
    (hdiag : ∀ i, D i i = 0)
    (hge : ∀ i j, G.Adj i j → 1 ≤ D i j)
    (heq : ∀ i j, i ≠ j →
      ∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j = (G.degree i : ℝ) - 2) :
    G.IsAcyclic ∧ ∀ i j, G.Adj i j → D i j = 1 := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph.IsAcyclic ∧ ∀ j ∈ C.supp, ∀ k ∈ G.neighborFinset j, D k j = 1 :=
    fun C ↦ connectedComponent_isAcyclic_and_eq_one hdiag hge heq C
  refine ⟨fun v c hc ↦ ?_, fun i j hij ↦ ?_⟩
  · let C := G.connectedComponentMk v
    have hsub : ∀ x ∈ c.support, x ∈ C.supp := fun x hx ↦
      ConnectedComponent.sound (c.takeUntil x hx).reachable.symm
    have hc' : (c.induce C.supp hsub).IsCycle :=
      Walk.IsCycle.of_map (f := (Embedding.induce C.supp).toHom)
        (by simpa [Walk.map_induce] using hc)
    exact (hcomp C).1 (c.induce C.supp hsub) hc'
  · exact (hcomp (G.connectedComponentMk j)).2 j ConnectedComponent.connectedComponentMk_mem
      i ((G.mem_neighborFinset j i).mpr hij.symm)

/-- **Goubko's bilinear converse characterization of trees**: on a nonempty finite vertex type,
if `D : V → V → ℝ` vanishes on the diagonal, satisfies `1 ≤ D i j` on all edges, and satisfies
`∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j = (G.degree i : ℝ) - 2` for all
`i ≠ j` (with neither symmetry of `D` nor an arborescent degree-sum assumption), then `G` is a
tree and `D i j = (G.dist i j : ℝ)` for all vertices `i, j`. -/
theorem isTree_and_eq_dist_of_laplacian_dist_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : V → V → ℝ}
    (hdiag : ∀ i, D i i = 0)
    (hge : ∀ i j, G.Adj i j → 1 ≤ D i j)
    (heq : ∀ i j, i ≠ j →
      ∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j = (G.degree i : ℝ) - 2) :
    G.IsTree ∧ ∀ i j : V, D i j = (G.dist i j : ℝ) := by
  classical
  obtain ⟨hacyc, -⟩ := isAcyclic_and_eq_one_of_laplacian_dist_eq hdiag hge heq
  have hpre : G.Preconnected := by
    let u : V := Classical.arbitrary V
    let C := G.connectedComponentMk u
    let S : Finset V := C.supp.toFinset
    have hclosed : ∀ i ∈ S, ∀ k, G.Adj i k → k ∈ S := fun i hi k hik ↦
      Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hik)
    have hC_tree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
    have hdeg_sum : ∑ i ∈ S, (G.degree i : ℝ) = 2 * ((S.card : ℝ) - 1) := by
      have hcard_S : S.card = Nat.card C := card_supp_toFinset_eq G C
      have hnat : ∑ i ∈ S, G.degree i = 2 * C.toSimpleGraph.edgeSet.ncard :=
        sum_degree_supp_toFinset_eq G C
      have hce := hC_tree.ncard_edgeSet_add_one
      rw [← hcard_S] at hce
      have hm_pos : 1 ≤ S.card :=
        Finset.card_pos.mpr ⟨u, Set.mem_toFinset.mpr ConnectedComponent.connectedComponentMk_mem⟩
      have hnat' : ∑ i ∈ S, G.degree i = 2 * (S.card - 1) := by omega
      have hreal : (∑ i ∈ S, (G.degree i : ℝ)) = 2 * ((S.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat'
      rw [hreal, Nat.cast_sub hm_pos, Nat.cast_one]
    have hall : ∀ j : V, G.Reachable u j := by
      intro j
      by_contra hnot
      have hj_not : j ∉ S := fun hj ↦ by
        rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hj
        exact hnot (ConnectedComponent.exact hj.symm)
      have hne : ∀ i ∈ S, i ≠ j := fun i hi hij ↦ hj_not (hij ▸ hi)
      have hzero := sum_neighbor_sub_degree_mul_eq_zero_of_closed G S hclosed (fun i ↦ D i j)
      have hcongr : ∑ i ∈ S, (∑ k ∈ G.neighborFinset i, D k j - (G.degree i : ℝ) * D i j) =
          ∑ i ∈ S, ((G.degree i : ℝ) - 2) :=
        Finset.sum_congr rfl fun i hi ↦ heq i j (hne i hi)
      rw [hzero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hdeg_sum] at hcongr
      linarith
    intro a b
    exact (hall a).symm.trans (hall b)
  have hT : G.IsTree := ⟨⟨hpre⟩, hacyc⟩
  refine ⟨hT, fun i j ↦ ?_⟩
  let x : V → ℝ := fun k ↦ D k j - (G.dist k j : ℝ)
  have hLx_ne : ∀ k : V, k ≠ j → (G.lapMatrix ℝ *ᵥ x) k = 0 := fun k hkj ↦ by
    rw [G.lapMatrix_mulVec_apply]
    simp only [x, mul_sub, Finset.sum_sub_distrib]
    have hD := heq k j hkj
    have hd := hT.sum_neighbor_dist_sub_degree_mul_dist ℝ hkj
    linarith
  have hLx_sum : ∑ k : V, (G.lapMatrix ℝ *ᵥ x) k = 0 := by
    have hcongr : ∑ k : V, (G.lapMatrix ℝ *ᵥ x) k =
        ∑ k : V, ((G.degree k : ℝ) * x k - ∑ r ∈ G.neighborFinset k, x r) :=
      Finset.sum_congr rfl fun k _ ↦ G.lapMatrix_mulVec_apply k x
    rw [hcongr]
    have hneg := sum_neighbor_sub_degree_mul_eq_zero_of_closed G Finset.univ
      (fun _ _ k _ ↦ Finset.mem_univ k) x
    have hswap : ∑ k : V, ((G.degree k : ℝ) * x k - ∑ r ∈ G.neighborFinset k, x r) =
        -(∑ k : V, (∑ r ∈ G.neighborFinset k, x r - (G.degree k : ℝ) * x k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, hneg, neg_zero]
  have hLx_self : (G.lapMatrix ℝ *ᵥ x) j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hLx_sum
    have hrest : ∑ k ∈ Finset.univ.erase j, (G.lapMatrix ℝ *ᵥ x) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hLx_ne k (Finset.mem_erase.mp hk).1
    linarith
  have hLx : G.lapMatrix ℝ *ᵥ x = 0 := by
    ext k
    by_cases hkj : k = j
    · subst hkj; exact hLx_self
    · exact hLx_ne k hkj
  have hx_eq : x i = x j :=
    (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hLx) i j (hT.connected i j)
  have hxj : x j = 0 := by simp [x, hdiag j]
  have hxi : x i = 0 := hx_eq.trans hxj
  exact sub_eq_zero.mp hxi

end GoubkoConverse

/-! ### 4. Tree Diameter Upper Bound in Terms of Internal Vertices -/

section TreeDiameterBound

/-- In any finite tree `T`, the distance between any two vertices `u` and `v` is at most one plus
the number of internal vertices (vertices of degree at least `2`). -/
theorem IsTree.dist_le_card_internal_add_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (u v : V) :
    T.dist u v ≤ (Finset.univ.filter (fun w : V ↦ 1 < T.degree w)).card + 1 := by
  classical
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  rw [← hlen]
  by_cases hp0 : p.length = 0
  · rw [hp0]; exact Nat.zero_le _
  have hcard : p.length - 1 ≤ (Finset.univ.filter (fun w : V ↦ 1 < T.degree w)).card := by
    rw [← Fintype.card_fin (p.length - 1)]
    refine Finset.card_le_card_of_injOn (fun k : Fin (p.length - 1) ↦ p.getVert (k.val + 1))
      (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      let w := p.getVert (k.val + 1)
      let a := p.getVert k.val
      let b := p.getVert (k.val + 2)
      have ha : T.Adj w a := (p.adj_getVert_succ (by omega : k.val < p.length)).symm
      have hb : T.Adj w b := p.adj_getVert_succ (by omega : k.val + 1 < p.length)
      have hab : a ≠ b := fun h ↦ by
        have hidx := hp.getVert_injOn (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) h
        omega
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr
        ⟨a, (T.mem_neighborFinset w a).mpr ha, b, (T.mem_neighborFinset w b).mpr hb, hab⟩
    · have hidx := hp.getVert_injOn (Set.mem_Iic.mpr (by omega))
        (Set.mem_Iic.mpr (by omega)) heq
      exact Fin.ext (by omega)
  omega

/-- Weakened form of `IsTree.dist_le_card_internal_add_one`: in any finite tree `T`,
`T.dist u v ≤ (Finset.univ.filter (fun w : V ↦ 1 < T.degree w)).card + 2`. -/
theorem IsTree.dist_le_card_internal_add_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (u v : V) :
    T.dist u v ≤ (Finset.univ.filter (fun w : V ↦ 1 < T.degree w)).card + 2 :=
  (hT.dist_le_card_internal_add_one u v).trans (Nat.le_succ _)

end TreeDiameterBound

/-! ### 5. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Every nonempty finite path graph `pathGraph (n + 1)` has an arborescent degree sequence. -/
theorem isArborescent_degree_pathGraph (n : ℕ) :
    IsArborescent (fun v ↦ (pathGraph (n + 1)).degree v) :=
  (isTree_pathGraph_add_one n).isArborescent_degree

/-- The complete graph `K₃` on `Fin 3` does not have an arborescent degree sequence
(degree sum `6 ≠ 4`). -/
theorem not_isArborescent_degree_top_fin_three :
    ¬ IsArborescent (fun v ↦ (⊤ : SimpleGraph (Fin 3)).degree v) := by
  rw [isArborescent_iff]
  have hsum : ∑ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 6 := by
    simp only [complete_graph_degree, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hsum, Fintype.card_fin]
  decide

/-- Concrete witness for Bapat's forward identity on the 3-vertex path `pathGraph 3`. -/
theorem bapat_pathGraph_three_witness :
    (pathGraph 3).lapMatrix ℝ * (pathGraph 3).distanceMatrix ℝ +
        2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of (fun i _ ↦ 2 - ((pathGraph 3).degree i : ℝ)) :=
  (isTree_pathGraph_add_one 2).lapMatrix_mul_distanceMatrix_add_two_one ℝ

/-- Concrete witness for Goubko's converse on the 3-vertex path `pathGraph 3`, verifying that
`D i j := |i - j|` satisfies all hypotheses and recovers `(pathGraph 3).IsTree` and
`D i j = (pathGraph 3).dist i j`. -/
theorem goubko_pathGraph_three_witness :
    let D : Fin 3 → Fin 3 → ℝ := fun i j ↦ (((i : ℤ) - (j : ℤ)).natAbs : ℝ)
    (pathGraph 3).IsTree ∧ ∀ i j : Fin 3, D i j = ((pathGraph 3).dist i j : ℝ) := by
  let D : Fin 3 → Fin 3 → ℝ := fun i j ↦ (((i : ℤ) - (j : ℤ)).natAbs : ℝ)
  refine isTree_and_eq_dist_of_laplacian_dist_eq (D := D) ?_ ?_ ?_
  · intro i; simp [D]
  · intro i j hij
    rw [pathGraph_adj] at hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [D]
  · intro i j hij
    have hnbr0 : (pathGraph 3).neighborFinset 0 = {1} := by
      ext k; fin_cases k <;> simp [mem_neighborFinset, pathGraph_adj]
    have hnbr1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by
      ext k; fin_cases k <;> simp [mem_neighborFinset, pathGraph_adj]
    have hnbr2 : (pathGraph 3).neighborFinset 2 = {1} := by
      ext k; fin_cases k <;> simp [mem_neighborFinset, pathGraph_adj]
    have hdeg0 : (pathGraph 3).degree 0 = 1 := by
      rw [← card_neighborFinset_eq_degree, hnbr0, Finset.card_singleton]
    have hdeg1 : (pathGraph 3).degree 1 = 2 := by
      rw [← card_neighborFinset_eq_degree, hnbr1, Finset.card_pair (by decide)]
    have hdeg2 : (pathGraph 3).degree 2 = 1 := by
      rw [← card_neighborFinset_eq_degree, hnbr2, Finset.card_singleton]
    have hpair : (0 : Fin 3) ≠ 2 := by decide
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.isValue, hnbr0, Finset.sum_singleton, hdeg0, D]
      norm_num
    · simp only [Fin.zero_eta, Fin.isValue, hnbr0, Finset.sum_singleton, hdeg0, D]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, hnbr1, Finset.sum_pair hpair, hdeg1, D]
      norm_num
    · exact absurd rfl hij
    · simp only [Fin.mk_one, Fin.isValue, hnbr1, Finset.sum_pair hpair, hdeg1, D]
      norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue, hnbr2, Finset.sum_singleton, hdeg2, D]
      norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue, hnbr2, Finset.sum_singleton, hdeg2, D]
      norm_num
    · exact absurd rfl hij

/-- Concrete distance witness on `pathGraph 3`: `dist 0 2 = 2`, attaining equality in
`IsTree.dist_le_card_internal_add_one` (with unique internal vertex `1`). -/
theorem dist_pathGraph_three_zero_two : (pathGraph 3).dist 0 2 = 2 := by
  have hD := (goubko_pathGraph_three_witness).2 0 2
  dsimp only at hD
  norm_num at hD
  exact_mod_cast hD.symm

private lemma not_isAcyclic_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  intro hacyc
  have hfree : (⊤ : SimpleGraph (Fin 3)).CliqueFree 3 := hacyc.cliqueFree_three
  exact hfree {0, 1, 2} ⟨by intro a ha b hb hab; exact hab, by decide⟩

/-- Sharpness counterexample: `K₃` on `Fin 3` admits no matrix `D` satisfying Goubko's diagonal,
edge lower-bound, and off-diagonal bilinear equations. -/
theorem not_exists_laplacian_dist_eq_top_fin_three :
    ¬ ∃ D : Fin 3 → Fin 3 → ℝ,
      (∀ i, D i i = 0) ∧
      (∀ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j → 1 ≤ D i j) ∧
      (∀ i j, i ≠ j →
        ∑ k ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset i, D k j -
          ((⊤ : SimpleGraph (Fin 3)).degree i : ℝ) * D i j =
          ((⊤ : SimpleGraph (Fin 3)).degree i : ℝ) - 2) := by
  rintro ⟨D, hdiag, hge, heq⟩
  exact not_isAcyclic_top_fin_three (isAcyclic_and_eq_one_of_laplacian_dist_eq hdiag hge heq).1

/-- Sharpness of the edge lower bound `1 ≤ D i j` in Goubko's characterization: on `K₃`, the zero
matrix `D = 0` satisfies both `hdiag` and the off-diagonal bilinear equation `heq`, yet `K₃` is not
acyclic. -/
theorem laplacian_dist_eq_zero_top_fin_three :
    let D : Fin 3 → Fin 3 → ℝ := 0
    (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j →
        ∑ k ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset i, D k j -
          ((⊤ : SimpleGraph (Fin 3)).degree i : ℝ) * D i j =
          ((⊤ : SimpleGraph (Fin 3)).degree i : ℝ) - 2) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  refine ⟨fun _ ↦ rfl, fun i j _ ↦ ?_, not_isAcyclic_top_fin_three⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero, complete_graph_degree,
    Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
