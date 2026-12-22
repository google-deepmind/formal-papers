/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weighted Graph Metrics and the Discrete Hopf–Rinow Theorem

This module develops intrinsic walk metrics on locally finite connected graphs equipped with
positive symmetric edge weights, culminating in the discrete Hopf–Rinow theorem characterizing
metric completeness via finiteness of closed balls and divergence of all injective rays.

## Main declarations

- `SimpleGraph.IsPosEdgeWeight`, `SimpleGraph.IsBoundedDegree`, `SimpleGraph.IsInjectiveRay`:
  positive symmetric edge weights, uniformly bounded vertex degrees, and injective infinite rays.
- `SimpleGraph.natRayGraph`, `SimpleGraph.unboundedSpineGraph`,
  `SimpleGraph.unboundedSpineGraph_infinite`: standard locally finite connected infinite graph
  constructions witnessing bounded and unbounded vertex degree respectively.
- `SimpleGraph.Walk.weight`, `SimpleGraph.weightedDist`, `SimpleGraph.WeightedMetric`,
  `SimpleGraph.toWeightedMetric`: walk lengths, weighted walk distance, and the induced discrete
  metric space structure on the vertex type.
- `SimpleGraph.completeSpace_weightedMetric_tfae`,
  `SimpleGraph.completeSpace_weightedMetric_iff_forall_closedBall_finite`,
  `SimpleGraph.completeSpace_weightedMetric_iff_forall_ray_not_summable`: discrete Hopf–Rinow
  equivalences on locally finite connected graphs.
- `SimpleGraph.exists_isPath_weight_eq_weightedDist_of_complete`: attainment of `weightedDist` by
  a geodesic simple path when the weighted metric space is complete.
- `SimpleGraph.weightedDist_natRayGraph`,
  `SimpleGraph.completeSpace_weightedMetric_natRayGraph_iff`: exact walk distance and completeness
  criterion on `SimpleGraph.natRayGraph`, together with concrete positive (constant weight `1`)
  and negative (geometric weight `(1 / 2) ^ min m n`) witnesses.

## References

- M. Keller, D. Lenz, R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*, Grundlehren
  der mathematischen Wissenschaften 358, Springer, 2021.
- X. Huang, M. Keller, J. Masamune, R. K. Wojciechowski, *A note on self-adjoint extensions of the
  Laplacian on weighted graphs*, J. Funct. Anal. 265 (2013), 1556–1578.
* Anqi Dong, Amirhossein Taghvaei, Tryphon T. Georgiou, *Lasso formulation of the shortest path
  problem*, arXiv:2005.09152 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section EdgeWeightsAndGraphs

variable {V : Type*}

/-- A function `w : V → V → ℝ` is a positive symmetric edge weight on `G` if `0 < w x y` on
every edge `G.Adj x y` and `w x y = w y x` for all `x, y : V`. -/
def IsPosEdgeWeight (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  (∀ x y, G.Adj x y → 0 < w x y) ∧ (∀ x y, w x y = w y x)

lemma isPosEdgeWeight_def (G : SimpleGraph V) (w : V → V → ℝ) :
    G.IsPosEdgeWeight w = ((∀ x y, G.Adj x y → 0 < w x y) ∧ (∀ x y, w x y = w y x)) := rfl

lemma isPosEdgeWeight_iff (G : SimpleGraph V) (w : V → V → ℝ) :
    G.IsPosEdgeWeight w ↔
      (∀ x y, G.Adj x y → 0 < w x y) ∧ (∀ x y, w x y = w y x) := Iff.rfl

lemma IsPosEdgeWeight.pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {x y : V} (h : G.Adj x y) : 0 < w x y :=
  hw.1 x y h

lemma IsPosEdgeWeight.symm {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (x y : V) : w x y = w y x :=
  hw.2 x y

lemma IsPosEdgeWeight.nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {x y : V} (h : G.Adj x y) : 0 ≤ w x y :=
  (hw.pos h).le

/-- Any strictly positive constant defines a positive symmetric edge weight on `G`. -/
theorem isPosEdgeWeight_const (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) :
    G.IsPosEdgeWeight (fun _ _ ↦ c) :=
  ⟨fun _ _ _ ↦ hc, fun _ _ ↦ rfl⟩

/-- A locally finite simple graph `G` has bounded degree if there exists a uniform upper bound
`M : ℕ` on `G.degree x` over all `x : V`. -/
def IsBoundedDegree (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ M : ℕ, ∀ x : V, G.degree x ≤ M

lemma isBoundedDegree_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsBoundedDegree = ∃ M : ℕ, ∀ x : V, G.degree x ≤ M := rfl

lemma isBoundedDegree_iff (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsBoundedDegree ↔ ∃ M : ℕ, ∀ x : V, G.degree x ≤ M := Iff.rfl

/-- An injective ray in `G` is an injective sequence `γ : ℕ → V` of pairwise-adjacent
consecutive vertices `G.Adj (γ n) (γ (n + 1))`. -/
def IsInjectiveRay (G : SimpleGraph V) (γ : ℕ → V) : Prop :=
  Function.Injective γ ∧ ∀ n, G.Adj (γ n) (γ (n + 1))

lemma isInjectiveRay_def (G : SimpleGraph V) (γ : ℕ → V) :
    G.IsInjectiveRay γ = (Function.Injective γ ∧ ∀ n, G.Adj (γ n) (γ (n + 1))) := rfl

lemma isInjectiveRay_iff (G : SimpleGraph V) (γ : ℕ → V) :
    G.IsInjectiveRay γ ↔ Function.Injective γ ∧ ∀ n, G.Adj (γ n) (γ (n + 1)) := Iff.rfl

lemma IsInjectiveRay.injective {G : SimpleGraph V} {γ : ℕ → V}
    (hγ : G.IsInjectiveRay γ) : Function.Injective γ :=
  hγ.1

lemma IsInjectiveRay.adj {G : SimpleGraph V} {γ : ℕ → V}
    (hγ : G.IsInjectiveRay γ) (n : ℕ) : G.Adj (γ n) (γ (n + 1)) :=
  hγ.2 n

/-- The canonical infinite half-line (ray) graph on `ℕ` with edges `n ~ n + 1`. -/
def natRayGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
lemma natRayGraph_adj (m n : ℕ) : natRayGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.natRayGraph`. -/
instance instDecidableRelNatRayGraphAdj : DecidableRel natRayGraph.Adj := fun m n ↦
  inferInstanceAs (Decidable (m + 1 = n ∨ n + 1 = m))

/-- Local finiteness of `SimpleGraph.natRayGraph`. -/
instance instLocallyFiniteNatRayGraph : natRayGraph.LocallyFinite := fun n ↦
  Fintype.ofFinset (if n = 0 then {1} else {n - 1, n + 1}) fun m ↦ by
    split_ifs with h
    · subst h
      simp only [Finset.mem_singleton, mem_neighborSet, natRayGraph_adj]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborSet, natRayGraph_adj]
      omega

/-- Exact neighbor finset of a vertex in `SimpleGraph.natRayGraph`. -/
theorem natRayGraph_neighborFinset (n : ℕ) :
    natRayGraph.neighborFinset n = if n = 0 then {1} else {n - 1, n + 1} := by
  ext m
  simp only [mem_neighborFinset, natRayGraph_adj]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

@[simp, grind =]
lemma natRayGraph_neighborFinset_zero : natRayGraph.neighborFinset 0 = {1} := by
  simp [natRayGraph_neighborFinset]

@[simp, grind =]
lemma natRayGraph_neighborFinset_succ (n : ℕ) :
    natRayGraph.neighborFinset (n + 1) = {n, n + 2} := by
  simp [natRayGraph_neighborFinset]

@[simp, grind =]
theorem natRayGraph_degree_zero : natRayGraph.degree 0 = 1 := by
  rw [← card_neighborFinset_eq_degree, natRayGraph_neighborFinset_zero, Finset.card_singleton]

@[simp, grind =]
theorem natRayGraph_degree_succ (n : ℕ) : natRayGraph.degree (n + 1) = 2 := by
  rw [← card_neighborFinset_eq_degree, natRayGraph_neighborFinset_succ,
    Finset.card_pair (by omega)]

/-- `SimpleGraph.natRayGraph` has bounded degree with uniform bound `2`. -/
theorem isBoundedDegree_natRayGraph : natRayGraph.IsBoundedDegree :=
  ⟨2, fun n ↦ by cases n <;> simp⟩

private lemma natRayGraph_reachable_zero : ∀ n : ℕ, natRayGraph.Reachable 0 n
  | 0 => Reachable.rfl
  | n + 1 => (natRayGraph_reachable_zero n).trans (Adj.reachable (Or.inl rfl))

/-- `SimpleGraph.natRayGraph` is connected. -/
theorem natRayGraph_connected : natRayGraph.Connected :=
  Connected.mk fun m n ↦ (natRayGraph_reachable_zero m).symm.trans (natRayGraph_reachable_zero n)

/-- The edge set of `SimpleGraph.natRayGraph` consists of all pairs `s(n, n + 1)`. -/
theorem natRayGraph_edgeSet_eq :
    natRayGraph.edgeSet = {e : Sym2 ℕ | ∃ n : ℕ, e = s(n, n + 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ m n =>
    simp only [mem_edgeSet, natRayGraph_adj, Set.mem_ofPred_eq, Sym2.eq_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨m, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨n, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Every injective ray in `SimpleGraph.natRayGraph` advances strictly upward by `+ 1` at each
step: `γ n = γ 0 + n`. -/
theorem IsInjectiveRay.natRayGraph_eq_add {γ : ℕ → ℕ}
    (hγ : natRayGraph.IsInjectiveRay γ) : ∀ n : ℕ, γ n = γ 0 + n := by
  have hstep : ∀ n : ℕ, γ (n + 1) = γ n + 1 := by
    intro n
    rcases (natRayGraph_adj _ _).mp (hγ.adj n) with hup | hdn
    · exact hup.symm
    · exfalso
      have hdesc : ∀ k : ℕ, γ (n + k) + k = γ n ∧ γ (n + (k + 1)) + (k + 1) = γ n := by
        intro k
        induction k with
        | zero => exact ⟨by simp, by simpa using hdn⟩
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have h1 : n + (k + 1) + 1 = n + (k + 2) := by omega
          have h2 : n + (k + 1 + 1) = n + (k + 2) := by omega
          rcases (natRayGraph_adj _ _).mp (hγ.adj (n + (k + 1))) with hup' | hdn'
          · exfalso
            have heq : γ (n + (k + 2)) = γ (n + k) := by rw [← h1, ← hup']; omega
            have hidx := hγ.injective heq
            omega
          · rw [h1] at hdn'; rw [h2]; omega
      have hcontra := (hdesc (γ n)).2
      omega
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [hstep n, ih]; omega

/-- The infinite spine graph on `Σ n : ℕ, Fin (n + 1)` with spine `⟨n, 0⟩ ~ ⟨n + 1, 0⟩`
and `n` leaves `⟨n, k⟩ ~ ⟨n, 0⟩` (`k ≠ 0`) attached at each `n`. -/
def unboundedSpineGraph : SimpleGraph (Σ n : ℕ, Fin (n + 1)) where
  Adj x y :=
    (x.2 = 0 ∧ y.2 = 0 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨
    (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 ≠ 0) ∨ (x.2 ≠ 0 ∧ y.2 = 0)))
  symm := ⟨by
    rintro ⟨nx, kx⟩ ⟨ny, ky⟩ (⟨hx, hy, h⟩ | ⟨hn, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr ⟨hn.symm, Or.inr ⟨h2, h1⟩⟩
    · exact Or.inr ⟨hn.symm, Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨by
    rintro ⟨n, k⟩ (⟨_, _, h⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · omega
    · exact h2 h1
    · exact h1 h2⟩

@[simp, grind =]
lemma unboundedSpineGraph_adj (x y : Σ n : ℕ, Fin (n + 1)) :
    unboundedSpineGraph.Adj x y ↔
      (x.2 = 0 ∧ y.2 = 0 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨
      (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 ≠ 0) ∨ (x.2 ≠ 0 ∧ y.2 = 0))) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.unboundedSpineGraph`. -/
instance instDecidableRelUnboundedSpineGraphAdj : DecidableRel unboundedSpineGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((x.2 = 0 ∧ y.2 = 0 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨
     (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 ≠ 0) ∨ (x.2 ≠ 0 ∧ y.2 = 0)))))

/-- Local finiteness of `SimpleGraph.unboundedSpineGraph`. -/
instance instLocallyFiniteUnboundedSpineGraph : unboundedSpineGraph.LocallyFinite :=
  fun ⟨n, k⟩ ↦
    let cand : Finset (Σ m : ℕ, Fin (m + 1)) :=
      insert ⟨n - 1, 0⟩ (insert ⟨n + 1, 0⟩
        ((Finset.univ : Finset (Fin (n + 1))).map
          ⟨fun j ↦ ⟨n, j⟩, fun _ _ h ↦ by simpa using h⟩))
    Fintype.ofFinset (cand.filter (unboundedSpineGraph.Adj ⟨n, k⟩)) fun ⟨m, j⟩ ↦ by
      rw [Finset.mem_filter, mem_neighborSet]
      refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨?_, hadj⟩⟩
      simp only [cand, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
        Sigma.mk.inj_iff]
      rcases (unboundedSpineGraph_adj ⟨n, k⟩ ⟨m, j⟩).mp hadj with
        ⟨_, hj, h | h⟩ | ⟨hn, _⟩
      · dsimp only at hj h; subst h
        exact Or.inr (Or.inl ⟨rfl, by simpa using hj⟩)
      · dsimp only at hj h
        have hm : m = n - 1 := by omega
        subst hm
        exact Or.inl ⟨rfl, by simpa using hj⟩
      · dsimp only at hn; subst hn
        exact Or.inr (Or.inr ⟨j, rfl⟩)

private lemma unboundedSpineGraph_reachable_spine :
    ∀ n : ℕ, unboundedSpineGraph.Reachable ⟨0, 0⟩ ⟨n, 0⟩
  | 0 => Reachable.rfl
  | n + 1 =>
    (unboundedSpineGraph_reachable_spine n).trans
      (Adj.reachable (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))

private lemma unboundedSpineGraph_reachable_zero :
    ∀ x : Σ n : ℕ, Fin (n + 1), unboundedSpineGraph.Reachable ⟨0, 0⟩ x
  | ⟨n, k⟩ => by
    by_cases hk : k = 0
    · subst hk; exact unboundedSpineGraph_reachable_spine n
    · exact (unboundedSpineGraph_reachable_spine n).trans
        (Adj.reachable (Or.inr ⟨rfl, Or.inl ⟨rfl, hk⟩⟩))

/-- `SimpleGraph.unboundedSpineGraph` is connected. -/
theorem unboundedSpineGraph_connected : unboundedSpineGraph.Connected :=
  Connected.mk fun x y ↦
    (unboundedSpineGraph_reachable_zero x).symm.trans (unboundedSpineGraph_reachable_zero y)

/-- The vertex type of `SimpleGraph.unboundedSpineGraph` is infinite. -/
theorem unboundedSpineGraph_infinite : Infinite (Σ n : ℕ, Fin (n + 1)) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n, 0⟩ : Σ m : ℕ, Fin (m + 1))) fun _ _ h ↦ by
    simpa using congrArg Sigma.fst h

/-- `SimpleGraph.unboundedSpineGraph` does not have bounded degree, since vertex `⟨n, 0⟩` has at
least `n` leaf neighbors. -/
theorem not_isBoundedDegree_unboundedSpineGraph : ¬ unboundedSpineGraph.IsBoundedDegree := by
  rintro ⟨M, hM⟩
  let leaves : Finset (Σ m : ℕ, Fin (m + 1)) :=
    (Finset.univ.erase (0 : Fin (M + 2))).map
      ⟨fun j ↦ ⟨M + 1, j⟩, fun _ _ h ↦ by simpa using h⟩
  have hsub : leaves ⊆ unboundedSpineGraph.neighborFinset ⟨M + 1, 0⟩ := by
    intro y hy
    simp only [leaves, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true] at hy
    rcases hy with ⟨j, hj, rfl⟩
    rw [mem_neighborFinset, unboundedSpineGraph_adj]
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, hj⟩⟩
  have hcard : M + 1 ≤ unboundedSpineGraph.degree ⟨M + 1, 0⟩ := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans ?_ (Finset.card_le_card hsub)
    simp [leaves]
  have hle := hM ⟨M + 1, 0⟩
  omega

end EdgeWeightsAndGraphs

section WalkWeightAndMetric

variable {V : Type*}

/-- Total edge weight of a walk `p : G.Walk u v` under weight function `w : V → V → ℝ`. -/
def Walk.weight {G : SimpleGraph V} (w : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + p.weight w

@[simp, grind =]
lemma Walk.weight_nil {G : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    (Walk.nil : G.Walk u u).weight w = 0 := rfl

@[simp, grind =]
lemma Walk.weight_cons {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    (Walk.cons h p).weight w = w u v + p.weight w := rfl

@[simp, grind =]
lemma Walk.weight_append {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

@[simp, grind =]
lemma Walk.weight_concat {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) :
    (p.concat h).weight w = p.weight w + w v z := by
  rw [Walk.concat_eq_append, Walk.weight_append, Walk.weight_cons, Walk.weight_nil, add_zero]

@[simp]
lemma Walk.weight_reverse {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    p.reverse.weight w = p.weight w := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, Walk.weight_append, ih, Walk.weight_cons, Walk.weight_nil, add_zero,
      Walk.weight_cons, hw, add_comm]

/-- A walk has nonnegative weight when all edge weights are nonnegative. -/
theorem Walk.weight_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    0 ≤ p.weight w := by
  induction p with
  | nil => simp
  | cons h p ih => exact add_nonneg (hw h) ih

/-- Any walk between distinct vertices has strictly positive weight when edge weights are
strictly positive. -/
theorem Walk.weight_pos_of_ne {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y) {u v : V} (h : u ≠ v) (p : G.Walk u v) :
    0 < p.weight w := by
  cases p with
  | nil => exact absurd rfl h
  | cons hadj q =>
    exact add_pos_of_pos_of_nonneg (hw hadj) (q.weight_nonneg fun _ _ h' ↦ (hw h').le)

private lemma Walk.weight_dropUntil_le [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v z : V}
    (p : G.Walk u v) (hz : z ∈ p.support) :
    (p.dropUntil z hz).weight w ≤ p.weight w := by
  have hsplit := congrArg (Walk.weight w) (p.take_spec hz)
  rw [Walk.weight_append] at hsplit
  linarith [(p.takeUntil z hz).weight_nonneg hw]

/-- Removing cycles via `SimpleGraph.Walk.bypass` does not increase walk weight under nonnegative
edge weights. -/
theorem Walk.weight_bypass_le [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    p.bypass.weight w ≤ p.weight w := by
  induction p with
  | nil => simp [Walk.bypass]
  | cons h p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · exact ((p.bypass.weight_dropUntil_le hw hs).trans ih).trans (le_add_of_nonneg_left (hw h))
    · exact add_le_add_right ih (w _ _)

/-- Weighted walk distance `G.weightedDist w u v = inf { p.weight w | p : G.Walk u v }` between
vertices `u` and `v` in `G`. -/
noncomputable def weightedDist (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ p : G.Walk u v, p.weight w = r}

lemma weightedDist_def (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) :
    G.weightedDist w u v = sInf {r : ℝ | ∃ p : G.Walk u v, p.weight w = r} := rfl

private lemma bddBelow_walkWeight_set {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (u v : V) :
    BddBelow {r : ℝ | ∃ p : G.Walk u v, p.weight w = r} :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact p.weight_nonneg hw⟩

/-- The weighted distance between endpoints of a walk is at most the weight of that walk. -/
theorem weightedDist_le_weight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    G.weightedDist w u v ≤ p.weight w :=
  csInf_le (bddBelow_walkWeight_set hw u v) ⟨p, rfl⟩

/-- Weighted distance is nonnegative when edge weights are nonnegative. -/
theorem weightedDist_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (u v : V) :
    0 ≤ G.weightedDist w u v :=
  Real.sInf_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ p.weight_nonneg hw

/-- Weighted distance from a vertex to itself is `0` under nonnegative edge weights. -/
@[simp, grind =]
theorem weightedDist_self {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (u : V) :
    G.weightedDist w u u = 0 :=
  le_antisymm ((weightedDist_le_weight hw (Walk.nil : G.Walk u u)).trans_eq (Walk.weight_nil w u))
    (weightedDist_nonneg hw u u)

/-- Weighted distance along a single edge is at most its edge weight. -/
theorem weightedDist_adj_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v : V} (h : G.Adj u v) :
    G.weightedDist w u v ≤ w u v := by
  simpa using weightedDist_le_weight hw (Walk.cons h Walk.nil)

/-- Weighted distance is symmetric when `w` is symmetric. -/
theorem weightedDist_symm {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) (u v : V) :
    G.weightedDist w u v = G.weightedDist w v u := by
  rw [weightedDist_def, weightedDist_def]
  congr 1
  ext r
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp ▸ p.weight_reverse hw⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp ▸ p.weight_reverse hw⟩⟩

/-- Triangle inequality for `SimpleGraph.weightedDist` on a connected graph with nonnegative edge
weights. -/
theorem weightedDist_triangle {G : SimpleGraph V} (hG : G.Connected) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (u v z : V) :
    G.weightedDist w u z ≤ G.weightedDist w u v + G.weightedDist w v z := by
  have hne_uv : {r : ℝ | ∃ p : G.Walk u v, p.weight w = r}.Nonempty :=
    let ⟨p⟩ := hG u v; ⟨p.weight w, p, rfl⟩
  have hne_vz : {r : ℝ | ∃ q : G.Walk v z, q.weight w = r}.Nonempty :=
    let ⟨q⟩ := hG v z; ⟨q.weight w, q, rfl⟩
  have hstep1 : ∀ p : G.Walk u v, G.weightedDist w u z - p.weight w ≤ G.weightedDist w v z := by
    intro p
    refine le_csInf hne_vz ?_
    rintro _ ⟨q, rfl⟩
    have hle := weightedDist_le_weight hw (p.append q)
    rw [Walk.weight_append] at hle
    linarith
  have hstep2 : G.weightedDist w u z - G.weightedDist w v z ≤ G.weightedDist w u v := by
    refine le_csInf hne_uv ?_
    rintro _ ⟨p, rfl⟩
    linarith [hstep1 p]
  linarith

private lemma exists_pos_le_weightedDist_of_ne {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y) (u : V) :
    ∃ r > 0, ∀ v : V, u ≠ v → r ≤ G.weightedDist w u v := by
  by_cases hnb : (G.neighborFinset u).Nonempty
  · let r : ℝ := (G.neighborFinset u).inf' hnb (fun y ↦ w u y)
    refine ⟨r, (Finset.lt_inf'_iff hnb).mpr fun y hy ↦ hw ((G.mem_neighborFinset u y).mp hy),
      fun v huv ↦ ?_⟩
    have hne : {t : ℝ | ∃ p : G.Walk u v, p.weight w = t}.Nonempty :=
      let ⟨p⟩ := hG u v; ⟨p.weight w, p, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj q =>
      have hr : r ≤ w u _ :=
        Finset.inf'_le (fun y ↦ w u y) ((G.mem_neighborFinset u _).mpr hadj)
      have hq : 0 ≤ q.weight w := q.weight_nonneg fun _ _ h' ↦ (hw h').le
      rw [Walk.weight_cons]
      linarith
  · refine ⟨1, one_pos, fun v huv ↦ ?_⟩
    obtain ⟨p⟩ := hG u v
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ =>
      exact absurd ⟨_, (G.mem_neighborFinset u _).mpr hadj⟩ hnb

/-- On a locally finite connected graph with strictly positive edge weights, distinct vertices have
strictly positive weighted distance. -/
theorem weightedDist_pos_of_ne {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y)
    {u v : V} (h : u ≠ v) : 0 < G.weightedDist w u v := by
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_le_weightedDist_of_ne hG hw u
  exact hr_pos.trans_le (hr_le v h)

/-- On a locally finite connected graph with strictly positive edge weights, `weightedDist`
vanishes if and only if the two vertices coincide. -/
theorem weightedDist_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y)
    {u v : V} : G.weightedDist w u v = 0 ↔ u = v := by
  constructor
  · intro h0
    by_contra hne
    exact (weightedDist_pos_of_ne hG hw hne).ne' h0
  · rintro rfl
    exact weightedDist_self (fun _ _ h ↦ (hw h).le) u

/-- Reverse triangle inequality for `SimpleGraph.weightedDist`. -/
theorem abs_weightedDist_sub_le {G : SimpleGraph V} (hG : G.Connected) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (u x y : V) :
    |G.weightedDist w u x - G.weightedDist w u y| ≤ G.weightedDist w x y := by
  have h1 := weightedDist_triangle hG (fun _ _ h ↦ hw.nonneg h) u y x
  have h2 := weightedDist_triangle hG (fun _ _ h ↦ hw.nonneg h) u x y
  rw [weightedDist_symm hw.symm y x] at h1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Type wrapper equipping the vertex set `V` of a connected simple graph `G` with the intrinsic
metric `G.weightedDist w` induced by a positive symmetric edge weight `w`. -/
@[ext]
structure WeightedMetric (G : SimpleGraph V) (w : V → V → ℝ)
    (hG : G.Connected) (hw : G.IsPosEdgeWeight w) where
  /-- The underlying vertex of `G`. -/
  val : V

/-- Canonical equivalence between `V` and `G.WeightedMetric w hG hw`. -/
def toWeightedMetric (G : SimpleGraph V) (w : V → V → ℝ)
    (hG : G.Connected) (hw : G.IsPosEdgeWeight w) : V ≃ G.WeightedMetric w hG hw where
  toFun := WeightedMetric.mk
  invFun := WeightedMetric.val
  left_inv _ := rfl
  right_inv _ := rfl

lemma toWeightedMetric_def (G : SimpleGraph V) (w : V → V → ℝ)
    (hG : G.Connected) (hw : G.IsPosEdgeWeight w) (x : V) :
    G.toWeightedMetric w hG hw x = ⟨x⟩ := rfl

@[simp, grind =]
lemma toWeightedMetric_val (G : SimpleGraph V) (w : V → V → ℝ)
    (hG : G.Connected) (hw : G.IsPosEdgeWeight w) (x : V) :
    (G.toWeightedMetric w hG hw x).val = x := rfl

@[simp, grind =]
lemma toWeightedMetric_symm_apply (G : SimpleGraph V) (w : V → V → ℝ)
    (hG : G.Connected) (hw : G.IsPosEdgeWeight w) (x : G.WeightedMetric w hG hw) :
    (G.toWeightedMetric w hG hw).symm x = x.val := rfl

/-- Metric space structure on `G.WeightedMetric w hG hw` with distance `G.weightedDist w`. -/
noncomputable instance instMetricSpaceWeightedMetric {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {hG : G.Connected} {hw : G.IsPosEdgeWeight w} :
    MetricSpace (G.WeightedMetric w hG hw) where
  dist x y := G.weightedDist w x.val y.val
  dist_self x := weightedDist_self (fun _ _ h ↦ hw.nonneg h) x.val
  dist_comm x y := weightedDist_symm hw.symm x.val y.val
  dist_triangle x y z :=
    weightedDist_triangle hG (fun _ _ h ↦ hw.nonneg h) x.val y.val z.val
  eq_of_dist_eq_zero h :=
    WeightedMetric.ext ((weightedDist_eq_zero_iff hG (fun _ _ h' ↦ hw.pos h')).mp h)

@[simp, grind =]
lemma dist_toWeightedMetric {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {hG : G.Connected} {hw : G.IsPosEdgeWeight w} (u v : V) :
    dist (G.toWeightedMetric w hG hw u) (G.toWeightedMetric w hG hw v) =
      G.weightedDist w u v := rfl

lemma WeightedMetric.dist_eq {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {hG : G.Connected} {hw : G.IsPosEdgeWeight w}
    (x y : G.WeightedMetric w hG hw) :
    dist x y = G.weightedDist w x.val y.val := rfl

/-- The weighted walk metric topology on a locally finite connected graph is discrete. -/
instance instDiscreteTopologyWeightedMetric {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {hG : G.Connected} {hw : G.IsPosEdgeWeight w} :
    DiscreteTopology (G.WeightedMetric w hG hw) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨u⟩
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_le_weightedDist_of_ne hG (fun _ _ h ↦ hw.pos h) u
  have hball : Metric.ball (⟨u⟩ : G.WeightedMetric w hG hw) r = {⟨u⟩} := by
    ext ⟨v⟩
    simp only [Metric.mem_ball, WeightedMetric.dist_eq, Set.mem_singleton_iff,
      WeightedMetric.ext_iff]
    constructor
    · intro hlt
      by_contra hne
      have hle := hr_le v (Ne.symm hne)
      rw [weightedDist_symm hw.symm v u] at hlt
      linarith
    · rintro rfl
      simpa [weightedDist_self (fun _ _ h ↦ hw.nonneg h)] using hr_pos
  rw [← hball]
  exact Metric.isOpen_ball

end WalkWeightAndMetric

section DiscreteHopfRinow

variable {V : Type*}

private lemma exists_isPath_weight_lt_of_weightedDist_lt {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {u v : V} {R : ℝ} (hR : G.weightedDist w u v < R) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.weight w < R := by
  classical
  have hne : {r : ℝ | ∃ p : G.Walk u v, p.weight w = r}.Nonempty :=
    let ⟨p⟩ := hG u v; ⟨p.weight w, p, rfl⟩
  obtain ⟨_, ⟨q, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt hne hR
  exact ⟨q.bypass, q.bypass_isPath,
    (q.weight_bypass_le fun _ _ h ↦ hw.nonneg h).trans_lt hq_lt⟩

private lemma isPath_of_append_left {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} {q : G.Walk v z} (hpq : (p.append q).IsPath) : p.IsPath := by
  rw [Walk.isPath_def] at hpq ⊢
  have hsub : List.Sublist p.support (p.append q).support := by
    rw [Walk.support_append]
    exact List.sublist_append_left p.support q.support.tail
  exact hpq.sublist hsub

private lemma completeSpace_of_forall_closedBall_finite {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w)
    (hfin : ∀ (x₀ : V) (R : ℝ), {y : V | G.weightedDist w x₀ y ≤ R}.Finite) :
    CompleteSpace (G.WeightedMetric w hG hw) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  let B : Set V := {y : V | G.weightedDist w (u N).val y ≤ 1}
  have hB_finite : Finite B := (hfin (u N).val 1).to_subtype
  let f : ℕ → B := fun k ↦
    ⟨(u (N + k)).val, by
      have hlt : dist (u (N + k)) (u N) < 1 := hN (N + k) (Nat.le_add_right N k) N le_rfl
      rw [WeightedMetric.dist_eq, weightedDist_symm hw.symm] at hlt
      exact hlt.le⟩
  obtain ⟨z, hz_inf⟩ := Finite.exists_infinite_fiber f
  refine ⟨G.toWeightedMetric w hG hw z.val, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
  have h_unbdd : ∃ k ≥ K, f k = z := by
    by_contra! hle
    have hsub : f ⁻¹' {z} ⊆ (Finset.range K : Set ℕ) := fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hle k (Nat.le_of_not_lt hge) (Set.mem_singleton_iff.mp hk)
    exact (Set.infinite_coe_iff.mp hz_inf) ((Finset.finite_toSet _).subset hsub)
  obtain ⟨k, hk, hfk⟩ := h_unbdd
  refine ⟨K, fun n hn ↦ ?_⟩
  have huz : u (N + k) = G.toWeightedMetric w hG hw z.val :=
    WeightedMetric.ext (congrArg Subtype.val hfk)
  rw [← huz]
  exact hK n hn (N + k) (hk.trans (Nat.le_add_left k N))

private lemma not_summable_of_completeSpace {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w)
    (hcomp : CompleteSpace (G.WeightedMetric w hG hw))
    {γ : ℕ → V} (hγ : G.IsInjectiveRay γ) :
    ¬ Summable (fun n ↦ w (γ n) (γ (n + 1))) := by
  intro hsum
  let u : ℕ → G.WeightedMetric w hG hw := fun n ↦ G.toWeightedMetric w hG hw (γ n)
  have hcauchy : CauchySeq u :=
    cauchySeq_of_dist_le_of_summable (fun n ↦ w (γ n) (γ (n + 1)))
      (fun n ↦ weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) (hγ.adj n)) hsum
  obtain ⟨z, hz⟩ := hcomp.complete hcauchy
  have hz' : Filter.Tendsto u Filter.atTop (pure z) := by simpa [nhds_discrete] using hz
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_pure.mp hz')
  have h1 : γ N = z.val := congrArg WeightedMetric.val (hN N le_rfl)
  have h2 : γ (N + 1) = z.val := congrArg WeightedMetric.val (hN (N + 1) (Nat.le_succ N))
  have hidx := hγ.injective (h1.trans h2.symm)
  omega

private lemma forall_closedBall_finite_of_forall_ray_not_summable {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w)
    (hray : ∀ γ : ℕ → V, G.IsInjectiveRay γ →
      ¬ Summable (fun n ↦ w (γ n) (γ (n + 1)))) :
    ∀ (x₀ : V) (R : ℝ), {y : V | G.weightedDist w x₀ y ≤ R}.Finite := by
  classical
  intro x₀ R
  by_contra hinf
  have hB_inf : {y : V | G.weightedDist w x₀ y ≤ R}.Infinite := hinf
  let Ext : ∀ {v : V}, G.Walk x₀ v → Set V := fun p ↦
    {y : V | ∃ q : G.Walk _ y, (p.append q).IsPath ∧ (p.append q).weight w ≤ R + 1}
  have hbase : (Ext (Walk.nil : G.Walk x₀ x₀)).Infinite := by
    refine hB_inf.mono fun y hy ↦ ?_
    obtain ⟨q, hq_path, hq_lt⟩ := exists_isPath_weight_lt_of_weightedDist_lt hG hw
      (lt_of_le_of_lt hy (lt_add_one R))
    exact ⟨q, hq_path, hq_lt.le⟩
  have hstep : ∀ {v : V} (p : G.Walk x₀ v), p.IsPath → (Ext p).Infinite →
      ∃ u : V, ∃ hadj : G.Adj v u,
        (p.concat hadj).IsPath ∧ (Ext (p.concat hadj)).Infinite := by
    intro v p _ hp_inf
    have hdiff_inf : (Ext p \ {v}).Infinite := hp_inf.sdiff (Set.finite_singleton v)
    have hsub : Ext p \ {v} ⊆
        ⋃ u : G.neighborFinset v,
          Ext (p.concat ((G.mem_neighborFinset v u.val).mp u.property)) := by
      rintro y ⟨⟨q, hq_path, hq_le⟩, hyv⟩
      cases q with
      | nil => exact absurd rfl hyv
      | cons hadj q' =>
        rename_i u
        refine Set.mem_iUnion.mpr
          ⟨⟨u, (G.mem_neighborFinset v u).mpr hadj⟩, ⟨q', ?_, ?_⟩⟩
        · rw [Walk.concat_eq_append, ← Walk.append_assoc]
          exact hq_path
        · rw [Walk.concat_eq_append, ← Walk.append_assoc]
          exact hq_le
    have hunion_inf :
        (⋃ u : G.neighborFinset v,
          Ext (p.concat ((G.mem_neighborFinset v u.val).mp u.property))).Infinite :=
      hdiff_inf.mono hsub
    obtain ⟨u, hu_inf⟩ : ∃ u : G.neighborFinset v,
        (Ext (p.concat ((G.mem_neighborFinset v u.val).mp u.property))).Infinite := by
      by_contra! hall
      exact hunion_inf (Set.finite_iUnion hall)
    have hadj : G.Adj v u.val := (G.mem_neighborFinset v u.val).mp u.property
    obtain ⟨_, q', hq'_path, _⟩ := hu_inf.nonempty
    exact ⟨u.val, hadj, isPath_of_append_left hq'_path, hu_inf⟩
  let State := {s : Σ v : V, G.Walk x₀ v // s.2.IsPath ∧ (Ext s.2).Infinite}
  let nextVert (s : State) : V := (hstep s.val.2 s.property.1 s.property.2).choose
  let nextAdj (s : State) : G.Adj s.val.1 (nextVert s) :=
    (hstep s.val.2 s.property.1 s.property.2).choose_spec.choose
  let next (s : State) : State :=
    ⟨⟨nextVert s, s.val.2.concat (nextAdj s)⟩,
      (hstep s.val.2 s.property.1 s.property.2).choose_spec.choose_spec⟩
  let seq : ℕ → State :=
    Nat.rec ⟨⟨x₀, Walk.nil⟩, Walk.IsPath.nil, hbase⟩ fun _ s ↦ next s
  let γ : ℕ → V := fun n ↦ (seq n).val.1
  have hsupport_step : ∀ n : ℕ,
      (seq (n + 1)).val.2.support = (seq n).val.2.support ++ [γ (n + 1)] := fun n ↦
    Walk.support_concat (seq n).val.2 (nextAdj (seq n))
  have hmem_support : ∀ {m n : ℕ}, m ≤ n → γ m ∈ (seq n).val.2.support := by
    intro m n hmn
    induction n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      exact Walk.end_mem_support _
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Walk.end_mem_support _
      · rw [hsupport_step n]
        exact List.mem_append_left _ (ih (Nat.lt_succ_iff.mp hlt))
  have hnot_mem_support : ∀ n : ℕ, γ (n + 1) ∉ (seq n).val.2.support := fun n ↦ by
    have hnd : (seq (n + 1)).val.2.support.Nodup := (seq (n + 1)).property.1.support_nodup
    rw [hsupport_step n, List.nodup_append] at hnd
    intro hmem
    exact hnd.2.2 (γ (n + 1)) hmem (γ (n + 1)) (List.mem_singleton_self _) rfl
  have hlt_ne : ∀ {a b : ℕ}, a < b → γ a ≠ γ b := by
    intro a b hab h
    cases b with
    | zero => omega
    | succ b => exact hnot_mem_support b (h ▸ hmem_support (Nat.lt_succ_iff.mp hab))
  have hγ_ray : G.IsInjectiveRay γ :=
    ⟨fun _ _ hij ↦ lt_trichotomy _ _ |>.elim (fun h ↦ absurd hij (hlt_ne h))
      (fun h ↦ h.elim id fun h ↦ absurd hij.symm (hlt_ne h)), fun n ↦ nextAdj (seq n)⟩
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, w (γ k) (γ (k + 1))) = (seq n).val.2.weight w := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact (Walk.weight_concat w (seq n).val.2 (nextAdj (seq n))).symm
  have hsum_le : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, w (γ k) (γ (k + 1))) ≤ R + 1 := fun n ↦ by
    rw [hsum_eq n]
    obtain ⟨_, q, _, hq_le⟩ := (seq n).property.2.nonempty
    rw [Walk.weight_append] at hq_le
    linarith [q.weight_nonneg fun _ _ h ↦ hw.nonneg h]
  exact hray γ hγ_ray (summable_of_sum_range_le (fun n ↦ hw.nonneg (hγ_ray.adj n)) hsum_le)

/-- **Discrete Hopf–Rinow Theorem**: on a locally finite connected graph `G` with positive
symmetric edge weight `w`, the following four conditions are equivalent:
1. `G.WeightedMetric w hG hw` is a complete metric space;
2. every closed ball `{y : V | G.weightedDist w x₀ y ≤ R}` is finite;
3. there exists a base vertex `x₀ : V` whose closed balls are all finite;
4. every injective ray `γ : ℕ → V` in `G` has divergent total edge weight. -/
theorem completeSpace_weightedMetric_tfae {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w) :
    List.TFAE [
      CompleteSpace (G.WeightedMetric w hG hw),
      ∀ (x₀ : V) (R : ℝ), {y : V | G.weightedDist w x₀ y ≤ R}.Finite,
      ∃ x₀ : V, ∀ R : ℝ, {y : V | G.weightedDist w x₀ y ≤ R}.Finite,
      ∀ γ : ℕ → V, G.IsInjectiveRay γ → ¬ Summable (fun n ↦ w (γ n) (γ (n + 1)))
    ] := by
  tfae_have 1 → 4 := fun hcomp γ hγ ↦ not_summable_of_completeSpace hG hw hcomp hγ
  tfae_have 4 → 2 := forall_closedBall_finite_of_forall_ray_not_summable hG hw
  tfae_have 2 → 3 := fun hfin ↦ let ⟨x₀⟩ := hG.nonempty; ⟨x₀, hfin x₀⟩
  tfae_have 3 → 2 := by
    rintro ⟨x₀, hfin⟩ x R
    refine (hfin (G.weightedDist w x₀ x + R)).subset fun y hy ↦ ?_
    exact (weightedDist_triangle hG (fun _ _ h ↦ hw.nonneg h) x₀ x y).trans
      (add_le_add le_rfl hy)
  tfae_have 2 → 1 := completeSpace_of_forall_closedBall_finite hG hw
  tfae_finish

/-- Completeness of `G.WeightedMetric w hG hw` is equivalent to finiteness of all closed balls. -/
theorem completeSpace_weightedMetric_iff_forall_closedBall_finite {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w) :
    CompleteSpace (G.WeightedMetric w hG hw) ↔
      ∀ (x₀ : V) (R : ℝ), {y : V | G.weightedDist w x₀ y ≤ R}.Finite :=
  (completeSpace_weightedMetric_tfae hG hw).out 1 2

/-- Completeness of `G.WeightedMetric w hG hw` is equivalent to divergence of all injective rays. -/
theorem completeSpace_weightedMetric_iff_forall_ray_not_summable {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w) :
    CompleteSpace (G.WeightedMetric w hG hw) ↔
      ∀ γ : ℕ → V, G.IsInjectiveRay γ → ¬ Summable (fun n ↦ w (γ n) (γ (n + 1))) :=
  (completeSpace_weightedMetric_tfae hG hw).out 1 4

private lemma finite_nodup_lists_in_set {B : Set V} (hB : B.Finite) :
    {l : List V | l.Nodup ∧ ∀ z ∈ l, z ∈ B}.Finite := by
  classical
  let _ : Fintype B := hB.fintype
  refine (Set.finite_range fun l : {l : List B // l.Nodup} ↦ l.val.map Subtype.val).subset ?_
  rintro l ⟨hnd, hsub⟩
  refine ⟨⟨l.attach.map fun p ↦ ⟨p.val, hsub p.val p.property⟩, ?_⟩, by simp [List.map_map]⟩
  refine (List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)).mpr fun a _ b _ h ↦ ?_
  exact Subtype.ext (congrArg (Subtype.val : B → V) h)

/-- **Geodesic Path Attainment**: when `G.WeightedMetric w hG hw` is complete, every pair of
vertices `u, v : V` is joined by a simple path `p : G.Walk u v` whose weight attains
`G.weightedDist w u v`. -/
theorem exists_isPath_weight_eq_weightedDist_of_complete {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hG : G.Connected) (hw : G.IsPosEdgeWeight w)
    (hcomp : CompleteSpace (G.WeightedMetric w hG hw)) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.weight w = G.weightedDist w u v := by
  classical
  have hfin := (completeSpace_weightedMetric_iff_forall_closedBall_finite hG hw).mp hcomp
  let p₀ : G.Walk u v := ((hG u v).some).bypass
  let R : ℝ := p₀.weight w
  let P : Set (G.Walk u v) := {p : G.Walk u v | p.IsPath ∧ p.weight w ≤ R}
  have hp₀ : p₀ ∈ P := ⟨Walk.bypass_isPath _, le_rfl⟩
  have hP_fin : P.Finite := by
    let B : Set V := {z : V | G.weightedDist w u z ≤ R}
    have hmaps : ∀ p ∈ P, p.support ∈ {l : List V | l.Nodup ∧ ∀ z ∈ l, z ∈ B} := by
      rintro p ⟨hp_path, hp_wt⟩
      refine ⟨hp_path.support_nodup, fun z hz ↦ ?_⟩
      have hsplit := congrArg (Walk.weight w) (p.take_spec hz)
      rw [Walk.weight_append] at hsplit
      have htake_le : (p.takeUntil z hz).weight w ≤ R := by
        linarith [(p.dropUntil z hz).weight_nonneg fun _ _ h ↦ hw.nonneg h]
      exact (weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (p.takeUntil z hz)).trans htake_le
    exact ((finite_nodup_lists_in_set (hfin u R)).preimage
      Walk.support_injective.injOn).subset hmaps
  let W_fin : Finset ℝ := (hP_fin.image (Walk.weight w)).toFinset
  have hW_ne : W_fin.Nonempty :=
    ⟨p₀.weight w, (hP_fin.image _).mem_toFinset.mpr ⟨p₀, hp₀, rfl⟩⟩
  obtain ⟨p_min, hp_min, hp_min_eq⟩ :=
    (hP_fin.image (Walk.weight w)).mem_toFinset.mp (W_fin.min'_mem hW_ne)
  refine ⟨p_min, hp_min.1, le_antisymm ?_
    (weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) p_min)⟩
  refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  have hle_byp := q.weight_bypass_le fun _ _ h ↦ hw.nonneg h
  by_cases hqR : q.bypass.weight w ≤ R
  · have hmem : q.bypass.weight w ∈ W_fin :=
      (hP_fin.image _).mem_toFinset.mpr ⟨q.bypass, ⟨q.bypass_isPath, hqR⟩, rfl⟩
    exact (show p_min.weight w ≤ q.bypass.weight w from
      hp_min_eq ▸ W_fin.min'_le _ hmem).trans hle_byp
  · push Not at hqR
    exact (hp_min.2.trans hqR.le).trans hle_byp

end DiscreteHopfRinow

section NatRayGraphMetric

private def natRayWalk (m : ℕ) : ∀ d : ℕ, natRayGraph.Walk m (m + d)
  | 0 => Walk.nil
  | d + 1 =>
    (natRayWalk m d).concat (show natRayGraph.Adj (m + d) (m + (d + 1)) from Or.inl rfl)

private lemma natRayWalk_weight (w : ℕ → ℕ → ℝ) (m d : ℕ) :
    (natRayWalk m d).weight w = ∑ k ∈ Finset.Ico m (m + d), w k (k + 1) := by
  induction d with
  | zero => simp [natRayWalk]
  | succ d ih =>
    rw [natRayWalk, Walk.weight_concat, ih, ← Nat.add_assoc,
      Finset.sum_Ico_succ_top (Nat.le_add_right m d)]

/-- Exact weighted distance on `SimpleGraph.natRayGraph`: for `m ≤ n`, the weighted distance
equals `∑ k ∈ Finset.Ico m n, w k (k + 1)`. -/
theorem weightedDist_natRayGraph {w : ℕ → ℕ → ℝ} (hw : natRayGraph.IsPosEdgeWeight w)
    {m n : ℕ} (hmn : m ≤ n) :
    natRayGraph.weightedDist w m n = ∑ k ∈ Finset.Ico m n, w k (k + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (natRayWalk m d)).trans_eq
      (natRayWalk_weight w m d)
  · let φ : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, w j (j + 1)
    have hpot : ∀ {a b : ℕ} (p : natRayGraph.Walk a b), φ b - φ a ≤ p.weight w := by
      intro a b p
      induction p with
      | nil => simp
      | @cons u v z hadj q ih =>
        have hstep : φ v - φ u ≤ w u v := by
          rcases (natRayGraph_adj u v).mp hadj with rfl | rfl
          · simp [φ, Finset.sum_range_succ]
          · have hnonneg : 0 ≤ w v (v + 1) := hw.nonneg (Or.inl rfl)
            simp only [φ, Finset.sum_range_succ, hw.symm (v + 1) v]
            linarith
        rw [Walk.weight_cons]
        linarith
    have hne : {r : ℝ | ∃ p : natRayGraph.Walk m n, p.weight w = r}.Nonempty :=
      let ⟨p⟩ := natRayGraph_connected m n; ⟨p.weight w, p, rfl⟩
    have hdiff : ∑ k ∈ Finset.Ico m n, w k (k + 1) = φ n - φ m := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ w k (k + 1)) hmn
      linarith
    rw [hdiff]
    refine le_csInf hne ?_
    rintro _ ⟨p, rfl⟩
    exact hpot p

/-- Completeness criterion on `SimpleGraph.natRayGraph`: the weighted metric space is complete if
and only if the edge weights `w n (n + 1)` are not summable. -/
theorem completeSpace_weightedMetric_natRayGraph_iff {w : ℕ → ℕ → ℝ}
    (hw : natRayGraph.IsPosEdgeWeight w) :
    CompleteSpace (natRayGraph.WeightedMetric w natRayGraph_connected hw) ↔
      ¬ Summable (fun n ↦ w n (n + 1)) := by
  rw [completeSpace_weightedMetric_iff_forall_ray_not_summable natRayGraph_connected hw]
  constructor
  · intro h
    exact h id ⟨Function.injective_id, fun _ ↦ Or.inl rfl⟩
  · intro hnot γ hγ hsum
    have heq :
        (fun n ↦ w (γ n) (γ (n + 1))) = fun n ↦ (fun k ↦ w k (k + 1)) (n + γ 0) := by
      funext n
      rw [hγ.natRayGraph_eq_add n, hγ.natRayGraph_eq_add (n + 1)]
      congr 1 <;> omega
    rw [heq] at hsum
    exact hnot ((summable_nat_add_iff (γ 0)).mp hsum)

end NatRayGraphMetric

section Witnesses

/-- Positive witness for `SimpleGraph.IsPosEdgeWeight`: the constant weight `1` on
`SimpleGraph.natRayGraph`. -/
theorem isPosEdgeWeight_natRayGraph_one :
    natRayGraph.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) :=
  isPosEdgeWeight_const natRayGraph one_pos

/-- Negative witness for `SimpleGraph.IsPosEdgeWeight`: the zero weight on
`SimpleGraph.natRayGraph` is not a positive edge weight. -/
theorem not_isPosEdgeWeight_natRayGraph_zero :
    ¬ natRayGraph.IsPosEdgeWeight (fun _ _ ↦ (0 : ℝ)) := fun h ↦
  lt_irrefl (0 : ℝ) (h.pos (show natRayGraph.Adj 0 1 from Or.inl rfl))

/-- Positive witness for `SimpleGraph.IsInjectiveRay`: the identity map `id : ℕ → ℕ` on
`SimpleGraph.natRayGraph`. -/
theorem isInjectiveRay_natRayGraph_id : natRayGraph.IsInjectiveRay id :=
  ⟨Function.injective_id, fun _ ↦ Or.inl rfl⟩

/-- Negative witness for `SimpleGraph.IsInjectiveRay`: the constant sequence `0` on
`SimpleGraph.natRayGraph` is not an injective ray. -/
theorem not_isInjectiveRay_natRayGraph_const :
    ¬ natRayGraph.IsInjectiveRay (fun _ : ℕ ↦ 0) := fun h ↦
  Nat.zero_ne_one (h.injective rfl)

/-- Positive witness for `CompleteSpace` of `SimpleGraph.WeightedMetric`: `natRayGraph` with
constant edge weight `1` is metrically complete. -/
theorem completeSpace_weightedMetric_natRayGraph_one :
    CompleteSpace
      (natRayGraph.WeightedMetric (fun _ _ ↦ (1 : ℝ))
        natRayGraph_connected isPosEdgeWeight_natRayGraph_one) := by
  rw [completeSpace_weightedMetric_natRayGraph_iff]
  intro hsum
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- The geometric edge weight `(1 / 2 : ℝ) ^ min m n` is a positive symmetric edge weight on
`SimpleGraph.natRayGraph`. -/
theorem isPosEdgeWeight_natRayGraph_geom :
    natRayGraph.IsPosEdgeWeight (fun m n ↦ (1 / 2 : ℝ) ^ (min m n)) :=
  ⟨fun _ _ _ ↦ by positivity, fun m n ↦ by dsimp only; rw [min_comm]⟩

/-- Negative witness for `CompleteSpace` of `SimpleGraph.WeightedMetric`: `natRayGraph` with
geometric edge weight `(1 / 2 : ℝ) ^ min m n` is not metrically complete. -/
theorem not_completeSpace_weightedMetric_natRayGraph_geom :
    ¬ CompleteSpace
      (natRayGraph.WeightedMetric (fun m n ↦ (1 / 2 : ℝ) ^ (min m n))
        natRayGraph_connected isPosEdgeWeight_natRayGraph_geom) := by
  rw [completeSpace_weightedMetric_natRayGraph_iff, not_not]
  simpa [Nat.min_eq_left (Nat.le_succ _)] using summable_geometric_two

end Witnesses

end SimpleGraph
