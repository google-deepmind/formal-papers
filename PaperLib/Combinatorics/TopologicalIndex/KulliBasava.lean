/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.Chebyshev

/-!
# Kulli-Basava Topological Indices and Zagreb Bounds

This module defines the edge neighborhood degree and the Kulli-Basava topological indices of a
finite simple graph (Basavanagoud--Jakkannavar 2019; Kulli 2019), proves the fundamental sum
identity relating edge neighborhood degrees to the first Zagreb index, and establishes two
classical bounds on the first Zagreb index: Zhou's upper bound for triangle- and quadrangle-free
graphs (2006) and Filipovski's lower bound in terms of the clique number (2021).

## Main definitions

* `SimpleGraph.edgeNeighborhoodDegree`: edge neighborhood degree
  $S_e(v) = \sum_{u \sim v} (d(u) + d(v) - 2)$ of a vertex $v$.
* `SimpleGraph.minEdgeNeighborhoodDegree`, `SimpleGraph.maxEdgeNeighborhoodDegree`: minimum and
  maximum edge neighborhood degrees over all vertices.
* `SimpleGraph.edgeNeighborhoodDegreeCount`: number $n_i$ of vertices with edge neighborhood
  degree $i$.
* `SimpleGraph.modifiedFirstKulliBasavaIndex`: modified first Kulli-Basava index
  $KB_1^*(G) = \sum_{v \in V} S_e(v)^2$.
* `SimpleGraph.generalKulliBasavaIndex`: general Kulli-Basava index
  $KB^a(G) = \sum_{v \in V} S_e(v)^a$.
* `SimpleGraph.generalMulKulliBasavaIndex`: general multiplicative Kulli-Basava index
  $KB^a\Pi(G) = \prod_{v \in V} S_e(v)^a$.

## Main theorems

* `SimpleGraph.sum_edgeNeighborhoodDegree_eq`:
  $\sum_{v \in V} S_e(v) = 2 M_1(G) - 4 |E(G)|$ (Basavanagoud--Jakkannavar 2019, Lemma 2.2(iii)).
* `SimpleGraph.Connected.one_le_edgeNeighborhoodDegree`: every vertex of a connected graph on at
  least $3$ vertices has edge neighborhood degree at least $1$.
* `SimpleGraph.firstZagrebIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`:
  Zhou's bound $M_1(G) \le n(n - 1)$ for triangle- and quadrangle-free graphs.
* `SimpleGraph.filipovski_firstZagrebIndex_ge` and `SimpleGraph.filipovski_firstZagrebIndex_eq_iff`:
  Filipovski's bound $M_1(G) \ge 4mn + n^3/w^2 - n^3$ and its exact equality characterization.

## References

* Sanju Vaidya, Jeff Chang, *Sharp Bounds for Kulli-Basava Indices of Graphs*, arXiv:2609.28143
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section KulliBasavaDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **edge neighborhood degree** of a vertex $v$ in a finite simple graph $G$:
the sum of the edge degrees $d_G(uv) = d(u) + d(v) - 2$ over all edges $uv$ incident to $v$. -/
def edgeNeighborhoodDegree (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, (G.degree u + G.degree v - 2)

/-- Definitional unfolding of `SimpleGraph.edgeNeighborhoodDegree`. -/
theorem edgeNeighborhoodDegree_def (v : V) :
    G.edgeNeighborhoodDegree v = ∑ u ∈ G.neighborFinset v, (G.degree u + G.degree v - 2) := by
  rfl

/-- The minimum edge neighborhood degree of all vertices of `G` (and `0` if `V` is empty). -/
def minEdgeNeighborhoodDegree : ℕ :=
  WithTop.untopD 0 (univ.image fun v ↦ G.edgeNeighborhoodDegree v).min

/-- Definitional unfolding of `SimpleGraph.minEdgeNeighborhoodDegree`. -/
theorem minEdgeNeighborhoodDegree_def :
    G.minEdgeNeighborhoodDegree =
      WithTop.untopD 0 (univ.image fun v ↦ G.edgeNeighborhoodDegree v).min := by
  rfl

/-- The maximum edge neighborhood degree of all vertices of `G` (and `0` if `V` is empty). -/
def maxEdgeNeighborhoodDegree : ℕ :=
  WithBot.unbotD 0 (univ.image fun v ↦ G.edgeNeighborhoodDegree v).max

/-- Definitional unfolding of `SimpleGraph.maxEdgeNeighborhoodDegree`. -/
theorem maxEdgeNeighborhoodDegree_def :
    G.maxEdgeNeighborhoodDegree =
      WithBot.unbotD 0 (univ.image fun v ↦ G.edgeNeighborhoodDegree v).max := by
  rfl

/-- The number $n_i$ of vertices of `G` having edge neighborhood degree `i`. -/
def edgeNeighborhoodDegreeCount (i : ℕ) : ℕ :=
  #(univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = i)

/-- Definitional unfolding of `SimpleGraph.edgeNeighborhoodDegreeCount`. -/
theorem edgeNeighborhoodDegreeCount_def (i : ℕ) :
    G.edgeNeighborhoodDegreeCount i =
      #(univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = i) := by
  rfl

/-- The **modified first Kulli-Basava index** $KB_1^*(G) = \sum_{v \in V} S_e(v)^2$. -/
def modifiedFirstKulliBasavaIndex : ℝ :=
  ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ 2

/-- Definitional unfolding of `SimpleGraph.modifiedFirstKulliBasavaIndex`. -/
theorem modifiedFirstKulliBasavaIndex_def :
    G.modifiedFirstKulliBasavaIndex = ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ 2 := by
  rfl

/-- The **general Kulli-Basava index** $KB^a(G) = \sum_{v \in V} S_e(v)^a$. -/
noncomputable def generalKulliBasavaIndex (a : ℝ) : ℝ :=
  ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ a

/-- Definitional unfolding of `SimpleGraph.generalKulliBasavaIndex`. -/
theorem generalKulliBasavaIndex_def (a : ℝ) :
    G.generalKulliBasavaIndex a = ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ a := by
  rfl

/-- The **general multiplicative Kulli-Basava index** $KB^a\Pi(G) = \prod_{v \in V} S_e(v)^a$. -/
noncomputable def generalMulKulliBasavaIndex (a : ℝ) : ℝ :=
  ∏ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ a

/-- Definitional unfolding of `SimpleGraph.generalMulKulliBasavaIndex`. -/
theorem generalMulKulliBasavaIndex_def (a : ℝ) :
    G.generalMulKulliBasavaIndex a = ∏ v : V, (G.edgeNeighborhoodDegree v : ℝ) ^ a := by
  rfl

@[simp, grind =]
theorem edgeNeighborhoodDegree_bot (v : V) : (⊥ : SimpleGraph V).edgeNeighborhoodDegree v = 0 := by
  simp [edgeNeighborhoodDegree_def]

@[simp, grind =]
theorem modifiedFirstKulliBasavaIndex_bot :
    (⊥ : SimpleGraph V).modifiedFirstKulliBasavaIndex = 0 := by
  simp [modifiedFirstKulliBasavaIndex_def]

theorem modifiedFirstKulliBasavaIndex_nonneg : 0 ≤ G.modifiedFirstKulliBasavaIndex :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem generalKulliBasavaIndex_nonneg (a : ℝ) : 0 ≤ G.generalKulliBasavaIndex a :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) a

theorem generalMulKulliBasavaIndex_nonneg (a : ℝ) : 0 ≤ G.generalMulKulliBasavaIndex a :=
  prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) a

/-- The general Kulli-Basava index at $a = 2$ equals the modified first Kulli-Basava index. -/
theorem generalKulliBasavaIndex_two_eq_modifiedFirstKulliBasavaIndex :
    G.generalKulliBasavaIndex 2 = G.modifiedFirstKulliBasavaIndex := by
  rw [generalKulliBasavaIndex_def, modifiedFirstKulliBasavaIndex_def]
  exact sum_congr rfl fun v _ ↦ Real.rpow_two _

/-- Real-cast expansion of the edge neighborhood degree (without natural subtraction). -/
theorem edgeNeighborhoodDegree_cast_real (v : V) :
    (G.edgeNeighborhoodDegree v : ℝ) =
      ∑ u ∈ G.neighborFinset v, ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) := by
  rw [edgeNeighborhoodDegree_def, Nat.cast_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have hdv : 1 ≤ G.degree v := Finset.card_pos.mpr ⟨u, hu⟩
  have hdu : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj.symm⟩
  have h2 : 2 ≤ G.degree u + G.degree v := by omega
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_ofNat]

/-- There exists a vertex attaining the minimum edge neighborhood degree. -/
theorem exists_minEdgeNeighborhoodDegree_vertex [Nonempty V] :
    ∃ v : V, G.minEdgeNeighborhoodDegree = G.edgeNeighborhoodDegree v := by
  have hne : (univ.image fun v ↦ G.edgeNeighborhoodDegree v).Nonempty :=
    univ_nonempty.image _
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hmem : m ∈ univ.image fun v ↦ G.edgeNeighborhoodDegree v := Finset.mem_of_min hm
  obtain ⟨v, -, rfl⟩ := mem_image.mp hmem
  exact ⟨v, by rw [minEdgeNeighborhoodDegree_def, hm, WithTop.untopD_coe]⟩

/-- The minimum edge neighborhood degree is at most the edge neighborhood degree of any vertex. -/
theorem minEdgeNeighborhoodDegree_le (v : V) :
    G.minEdgeNeighborhoodDegree ≤ G.edgeNeighborhoodDegree v :=
  WithTop.untopD_le <| Finset.min_le <| mem_image_of_mem _ <| mem_univ v

/-- If `k` bounds every vertex's edge neighborhood degree from below, then `k ≤ δ`. -/
theorem le_minEdgeNeighborhoodDegree_of_forall_le [Nonempty V] (k : ℕ)
    (h : ∀ v : V, k ≤ G.edgeNeighborhoodDegree v) : k ≤ G.minEdgeNeighborhoodDegree := by
  obtain ⟨v, hv⟩ := G.exists_minEdgeNeighborhoodDegree_vertex
  rw [hv]
  exact h v

/-- There exists a vertex attaining the maximum edge neighborhood degree. -/
theorem exists_maxEdgeNeighborhoodDegree_vertex [Nonempty V] :
    ∃ v : V, G.maxEdgeNeighborhoodDegree = G.edgeNeighborhoodDegree v := by
  have hne : (univ.image fun v ↦ G.edgeNeighborhoodDegree v).Nonempty :=
    univ_nonempty.image _
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  have hmem : m ∈ univ.image fun v ↦ G.edgeNeighborhoodDegree v := Finset.mem_of_max hm
  obtain ⟨v, -, rfl⟩ := mem_image.mp hmem
  exact ⟨v, by rw [maxEdgeNeighborhoodDegree_def, hm, WithBot.unbotD_coe]⟩

/-- The maximum edge neighborhood degree is at least the edge neighborhood degree of any vertex. -/
theorem le_maxEdgeNeighborhoodDegree (v : V) :
    G.edgeNeighborhoodDegree v ≤ G.maxEdgeNeighborhoodDegree :=
  WithBot.le_unbotD <| Finset.le_max <| mem_image_of_mem _ <| mem_univ v

/-- If `k` bounds every vertex's edge neighborhood degree from above, then `Δ ≤ k`. -/
theorem maxEdgeNeighborhoodDegree_le_of_forall_le (k : ℕ)
    (h : ∀ v : V, G.edgeNeighborhoodDegree v ≤ k) : G.maxEdgeNeighborhoodDegree ≤ k := by
  cases isEmpty_or_nonempty V
  · simp [maxEdgeNeighborhoodDegree_def]
  · obtain ⟨v, hv⟩ := G.exists_maxEdgeNeighborhoodDegree_vertex
    rw [hv]
    exact h v

/-- The minimum edge neighborhood degree is at most the maximum edge neighborhood degree. -/
theorem minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree [Nonempty V] :
    G.minEdgeNeighborhoodDegree ≤ G.maxEdgeNeighborhoodDegree := by
  obtain ⟨v, hv⟩ := G.exists_minEdgeNeighborhoodDegree_vertex
  rw [hv]
  exact G.le_maxEdgeNeighborhoodDegree v

/-- Every vertex's edge neighborhood degree lies in `[δ, Δ]`. -/
theorem edgeNeighborhoodDegree_mem_Icc (v : V) :
    G.edgeNeighborhoodDegree v ∈
      Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree :=
  mem_Icc.mpr ⟨G.minEdgeNeighborhoodDegree_le v, G.le_maxEdgeNeighborhoodDegree v⟩

/-- Grouping any function of the edge neighborhood degree by the counts $n_i$. -/
theorem sum_edgeNeighborhoodDegree_eq_sum_count {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ v : V, f (G.edgeNeighborhoodDegree v) =
      ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
        G.edgeNeighborhoodDegreeCount i • f i := by
  have hmaps : ∀ v ∈ (univ : Finset V),
      G.edgeNeighborhoodDegree v ∈
        Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree :=
    fun v _ ↦ G.edgeNeighborhoodDegree_mem_Icc v
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [edgeNeighborhoodDegreeCount_def]
  calc ∑ v ∈ univ.filter (fun v : V ↦ G.edgeNeighborhoodDegree v = i),
          f (G.edgeNeighborhoodDegree v)
      = ∑ _v ∈ univ.filter (fun v : V ↦ G.edgeNeighborhoodDegree v = i), f i :=
        sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
    _ = #(univ.filter fun v : V ↦ G.edgeNeighborhoodDegree v = i) • f i := sum_const _

/-- The sum of the edge neighborhood degree counts $n_i$ over $[\delta, \Delta]$ equals $n$. -/
theorem sum_edgeNeighborhoodDegreeCount_eq_card :
    ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
      G.edgeNeighborhoodDegreeCount i = Fintype.card V := by
  have h := G.sum_edgeNeighborhoodDegree_eq_sum_count (fun _ ↦ (1 : ℕ))
  simpa using h.symm

/-- Expressing `generalKulliBasavaIndex` via the counts $n_i$. -/
theorem generalKulliBasavaIndex_eq_sum_count (a : ℝ) :
    G.generalKulliBasavaIndex a =
      ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
        (G.edgeNeighborhoodDegreeCount i : ℝ) * (i : ℝ) ^ a := by
  rw [generalKulliBasavaIndex_def,
    G.sum_edgeNeighborhoodDegree_eq_sum_count (fun i ↦ (i : ℝ) ^ a)]
  exact sum_congr rfl fun i _ ↦ nsmul_eq_mul _ _

/-- Expressing the logarithm of `generalMulKulliBasavaIndex` via the counts $n_i$ when
every vertex has positive edge neighborhood degree. -/
theorem log_generalMulKulliBasavaIndex_eq_sum_count (a : ℝ)
    (hpos : ∀ v : V, 0 < G.edgeNeighborhoodDegree v) :
    Real.log (G.generalMulKulliBasavaIndex a) =
      a * ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
        (G.edgeNeighborhoodDegreeCount i : ℝ) * Real.log (i : ℝ) := by
  rw [generalMulKulliBasavaIndex_def, Real.log_prod]
  · calc ∑ v : V, Real.log ((G.edgeNeighborhoodDegree v : ℝ) ^ a)
        = ∑ v : V, a * Real.log (G.edgeNeighborhoodDegree v : ℝ) := by
          refine sum_congr rfl fun v _ ↦ ?_
          rw [Real.log_rpow (Nat.cast_pos.mpr (hpos v)), mul_comm]
      _ = a * ∑ v : V, Real.log (G.edgeNeighborhoodDegree v : ℝ) := (mul_sum _ _ _).symm
      _ = a * ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
            (G.edgeNeighborhoodDegreeCount i : ℝ) * Real.log (i : ℝ) := by
          rw [G.sum_edgeNeighborhoodDegree_eq_sum_count (fun i ↦ Real.log (i : ℝ))]
          congr 1
          exact sum_congr rfl fun i _ ↦ nsmul_eq_mul _ _
  · intro v _
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hpos v)) a).ne'

/-- **Basavanagoud--Jakkannavar (2019), Lemma 2.2(iii)**:
The sum of edge neighborhood degrees equals $2 M_1(G) - 4 |E(G)|$. -/
theorem sum_edgeNeighborhoodDegree_eq :
    ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ) =
      2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsym : ∑ v : V, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    calc ∑ v : V, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)
        = ∑ v : V, ∑ u : V, if G.Adj v u then (G.degree u : ℝ) else 0 := by
          refine sum_congr rfl fun v _ ↦ ?_
          rw [G.neighborFinset_eq_filter, sum_filter]
      _ = ∑ u : V, ∑ v : V, if G.Adj v u then (G.degree u : ℝ) else 0 := sum_comm
      _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
          refine sum_congr rfl fun u _ ↦ ?_
          rw [G.neighborFinset_eq_filter, sum_filter]
          exact sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
      _ = ∑ u : V, (G.degree u : ℝ) ^ 2 := by
          refine sum_congr rfl fun u _ ↦ ?_
          rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, sq]
  calc ∑ v : V, (G.edgeNeighborhoodDegree v : ℝ)
      = ∑ v : V, ∑ u ∈ G.neighborFinset v, ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) :=
        sum_congr rfl fun v _ ↦ G.edgeNeighborhoodDegree_cast_real v
    _ = (∑ v : V, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) +
        (∑ v : V, ∑ _u ∈ G.neighborFinset v, (G.degree v : ℝ)) -
        (∑ v : V, ∑ _u ∈ G.neighborFinset v, (2 : ℝ)) := by
        simp_rw [sum_sub_distrib, sum_add_distrib]
    _ = (∑ u : V, (G.degree u : ℝ) ^ 2) +
        (∑ v : V, (G.degree v : ℝ) ^ 2) - 2 * ∑ v : V, (G.degree v : ℝ) := by
        rw [hsym]
        congr 1
        · congr 1
          refine sum_congr rfl fun v _ ↦ ?_
          rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, sq]
        · rw [mul_sum]
          refine sum_congr rfl fun v _ ↦ ?_
          rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_comm]
    _ = 2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
        rw [G.firstZagrebIndex_eq_sum_degree_sq, hsum_deg]
        ring

/-- Count-form of the Basavanagoud--Jakkannavar sum identity:
$\sum_{i=\delta}^{\Delta} i n_i = 2 M_1(G) - 4 |E(G)|$. -/
theorem sum_mul_edgeNeighborhoodDegreeCount_eq :
    ∑ i ∈ Icc G.minEdgeNeighborhoodDegree G.maxEdgeNeighborhoodDegree,
      (G.edgeNeighborhoodDegreeCount i : ℝ) * (i : ℝ) =
        2 * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) := by
  have h := G.sum_edgeNeighborhoodDegree_eq_sum_count (fun i ↦ (i : ℝ))
  simp_rw [nsmul_eq_mul] at h
  rw [← h, G.sum_edgeNeighborhoodDegree_eq]

end KulliBasavaDefs

section KulliBasavaProps

variable {V : Type*} [Fintype V]

/-- In a connected simple graph on at least $3$ vertices, every edge has degree at least $1$,
hence every vertex has edge neighborhood degree at least $1$. -/
theorem Connected.one_le_edgeNeighborhoodDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (v : V) :
    1 ≤ G.edgeNeighborhoodDegree v := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ : ∃ u, G.Adj v u := by
    obtain ⟨w, hvw⟩ := exists_ne v
    have hreach : G.Reachable v w := hconn.preconnected v w
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  have h1 : 1 ≤ G.degree u + G.degree v - 2 := by
    by_contra hlt
    have hle : G.degree u + G.degree v ≤ 2 := by omega
    have hdv : 1 ≤ G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hu⟩
    have hdu : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hu.symm⟩
    have hdv1 : G.degree v = 1 := by omega
    have hdu1 : G.degree u = 1 := by omega
    have hcard_pair : #({v, u} : Finset V) ≤ 2 := card_le_two
    have hex : ∃ w : V, w ∉ ({v, u} : Finset V) := by
      by_contra hall
      push Not at hall
      have hsub : (univ : Finset V) ⊆ {v, u} := fun x _ ↦ hall x
      have := Finset.card_le_card hsub
      rw [card_univ] at this
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨p⟩ := hconn.preconnected v w
    have hstep : ∀ x : V, G.Adj v x → x = u := by
      intro x hx
      have hle1 : #(G.neighborFinset v) = 1 := by
        rw [G.card_neighborFinset_eq_degree, hdv1]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hle1
      have hu' : u ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset v u).mpr hu
      have hx' : x ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset v x).mpr hx
      rw [mem_singleton] at hu' hx'
      exact hx'.trans hu'.symm
    have hstep_u : ∀ x : V, G.Adj u x → x = v := by
      intro x hx
      have hle1 : #(G.neighborFinset u) = 1 := by
        rw [G.card_neighborFinset_eq_degree, hdu1]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hle1
      have hv' : v ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset u v).mpr hu.symm
      have hx' : x ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset u x).mpr hx
      rw [mem_singleton] at hv' hx'
      exact hx'.trans hv'.symm
    have hmem : ∀ {a b : V} (q : G.Walk a b), a ∈ ({v, u} : Finset V) →
        b ∈ ({v, u} : Finset V) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        apply ih
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr (hstep y hxy)
        · exact Or.inl (hstep_u y hxy)
    exact hw (hmem p (by simp))
  rw [edgeNeighborhoodDegree_def]
  exact h1.trans (Finset.single_le_sum (f := fun x ↦ G.degree x + G.degree v - 2)
    (fun _ _ ↦ Nat.zero_le _) ((G.mem_neighborFinset v u).mpr hu))

/-- In a connected simple graph on at least $3$ vertices, the minimum edge neighborhood degree
is at least $1$. -/
theorem Connected.one_le_minEdgeNeighborhoodDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    1 ≤ G.minEdgeNeighborhoodDegree := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact G.le_minEdgeNeighborhoodDegree_of_forall_le 1
    (fun v ↦ hconn.one_le_edgeNeighborhoodDegree hn v)

/-- In a $k$-regular graph, every vertex has edge neighborhood degree $k (2k - 2)$. -/
theorem IsRegularOfDegree.edgeNeighborhoodDegree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (v : V) :
    G.edgeNeighborhoodDegree v = k * (2 * k - 2) := by
  rw [edgeNeighborhoodDegree_def]
  calc ∑ u ∈ G.neighborFinset v, (G.degree u + G.degree v - 2)
      = ∑ _u ∈ G.neighborFinset v, (2 * k - 2) :=
        sum_congr rfl fun u _ ↦ by rw [hreg u, hreg v, two_mul]
    _ = #(G.neighborFinset v) * (2 * k - 2) := by rw [sum_const, smul_eq_mul]
    _ = k * (2 * k - 2) := by rw [G.card_neighborFinset_eq_degree, hreg v]

/-- In a regular graph, the minimum and maximum edge neighborhood degrees coincide. -/
theorem IsRegular.minEdgeNeighborhoodDegree_eq_maxEdgeNeighborhoodDegree
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular) :
    G.minEdgeNeighborhoodDegree = G.maxEdgeNeighborhoodDegree := by
  cases isEmpty_or_nonempty V
  · simp [minEdgeNeighborhoodDegree_def, maxEdgeNeighborhoodDegree_def]
  · obtain ⟨k, hk⟩ := hreg
    apply le_antisymm G.minEdgeNeighborhoodDegree_le_maxEdgeNeighborhoodDegree
    have hmax : G.maxEdgeNeighborhoodDegree ≤ k * (2 * k - 2) :=
      G.maxEdgeNeighborhoodDegree_le_of_forall_le _ fun v ↦ (hk.edgeNeighborhoodDegree_eq v).le
    have hmin : k * (2 * k - 2) ≤ G.minEdgeNeighborhoodDegree :=
      G.le_minEdgeNeighborhoodDegree_of_forall_le _ fun v ↦ (hk.edgeNeighborhoodDegree_eq v).ge
    exact hmax.trans hmin

/-- Graph isomorphisms preserve edge neighborhood degree. -/
theorem Iso.edgeNeighborhoodDegree_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.edgeNeighborhoodDegree (e v) = G.edgeNeighborhoodDegree v := by
  rw [edgeNeighborhoodDegree_def, edgeNeighborhoodDegree_def]
  refine Finset.sum_nbij (fun w ↦ e.symm w) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    have : H.Adj (e v) (e (e.symm w)) := by simpa using hw
    exact e.map_rel_iff.mp this
  · intro w₁ _ w₂ _ h
    exact e.symm.injective h
  · intro u hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    rw [mem_coe, mem_neighborFinset] at hu ⊢
    exact e.map_rel_iff.mpr hu
  · intro w _
    have hd : G.degree (e.symm w) = H.degree w := by
      have hdeg := e.degree_eq (e.symm w)
      rw [e.apply_symm_apply] at hdeg
      exact hdeg.symm
    rw [hd, e.degree_eq v]

/-- Graph isomorphisms preserve the general Kulli-Basava index. -/
theorem Iso.generalKulliBasavaIndex_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ) :
    H.generalKulliBasavaIndex a = G.generalKulliBasavaIndex a := by
  rw [generalKulliBasavaIndex_def, generalKulliBasavaIndex_def]
  exact Fintype.sum_equiv e.symm _ _ fun w ↦ by
    have := e.edgeNeighborhoodDegree_eq (e.symm w)
    simpa using congrArg (fun k : ℕ ↦ (k : ℝ) ^ a) this

/-- Graph isomorphisms preserve the general multiplicative Kulli-Basava index. -/
theorem Iso.generalMulKulliBasavaIndex_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (a : ℝ) :
    H.generalMulKulliBasavaIndex a = G.generalMulKulliBasavaIndex a := by
  rw [generalMulKulliBasavaIndex_def, generalMulKulliBasavaIndex_def]
  exact Fintype.prod_equiv e.symm _ _ fun w ↦ by
    have := e.edgeNeighborhoodDegree_eq (e.symm w)
    simpa using congrArg (fun k : ℕ ↦ (k : ℝ) ^ a) this

/-- In a star graph on `V` centered at `r`, the center has edge neighborhood degree
$(|V| - 1)(|V| - 2)$. -/
theorem edgeNeighborhoodDegree_starGraph_center [DecidableEq V] (r : V) :
    (starGraph r).edgeNeighborhoodDegree r = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  rw [edgeNeighborhoodDegree_def]
  have h1 : ∀ u ∈ (starGraph r).neighborFinset r,
      (starGraph r).degree u + (starGraph r).degree r - 2 = Fintype.card V - 2 := by
    intro u hu
    have hne : u ≠ r := ((starGraph r).mem_neighborFinset r u).mp hu |>.ne.symm
    rw [degree_starGraph_of_ne_center hne, degree_starGraph_center]
    omega
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_neighborFinset_eq_degree,
    degree_starGraph_center]

/-- In a star graph on `V` centered at `r`, every leaf `v ≠ r` has edge neighborhood degree
$|V| - 2$. -/
theorem edgeNeighborhoodDegree_starGraph_of_ne_center [DecidableEq V] {r v : V} (h : v ≠ r) :
    (starGraph r).edgeNeighborhoodDegree v = Fintype.card V - 2 := by
  rw [edgeNeighborhoodDegree_def]
  have hnb : (starGraph r).neighborFinset v = {r} := by
    ext u
    simp only [mem_neighborFinset, starGraph_adj, mem_singleton]
    exact ⟨fun ⟨hvu, hvr⟩ ↦ hvr.resolve_left h, fun hur ↦ ⟨hur ▸ h, Or.inr hur⟩⟩
  rw [hnb, sum_singleton, degree_starGraph_center, degree_starGraph_of_ne_center h]
  omega

/-- The minimum edge neighborhood degree of a star graph on $|V| \ge 3$ vertices is $|V| - 2$. -/
theorem minEdgeNeighborhoodDegree_starGraph [DecidableEq V] (r : V) (hn : 3 ≤ Fintype.card V) :
    (starGraph r).minEdgeNeighborhoodDegree = Fintype.card V - 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne r
  apply le_antisymm
  · calc (starGraph r).minEdgeNeighborhoodDegree
        ≤ (starGraph r).edgeNeighborhoodDegree v :=
          (starGraph r).minEdgeNeighborhoodDegree_le v
      _ = Fintype.card V - 2 := edgeNeighborhoodDegree_starGraph_of_ne_center hv
  · apply (starGraph r).le_minEdgeNeighborhoodDegree_of_forall_le
    intro u
    by_cases hur : u = r
    · subst hur
      rw [edgeNeighborhoodDegree_starGraph_center]
      have : 1 ≤ Fintype.card V - 1 := by omega
      exact Nat.le_mul_of_pos_left _ this
    · rw [edgeNeighborhoodDegree_starGraph_of_ne_center hur]

/-- The maximum edge neighborhood degree of a star graph on $|V| \ge 3$ vertices is
$(|V| - 1)(|V| - 2)$. -/
theorem maxEdgeNeighborhoodDegree_starGraph [DecidableEq V] (r : V) (hn : 3 ≤ Fintype.card V) :
    (starGraph r).maxEdgeNeighborhoodDegree = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  apply le_antisymm
  · apply (starGraph r).maxEdgeNeighborhoodDegree_le_of_forall_le
    intro u
    by_cases hur : u = r
    · subst hur
      rw [edgeNeighborhoodDegree_starGraph_center]
    · rw [edgeNeighborhoodDegree_starGraph_of_ne_center hur]
      have : 1 ≤ Fintype.card V - 1 := by omega
      exact Nat.le_mul_of_pos_left _ this
  · calc (Fintype.card V - 1) * (Fintype.card V - 2)
        = (starGraph r).edgeNeighborhoodDegree r := (edgeNeighborhoodDegree_starGraph_center r).symm
      _ ≤ (starGraph r).maxEdgeNeighborhoodDegree :=
          (starGraph r).le_maxEdgeNeighborhoodDegree r

end KulliBasavaProps

section ClassicalZagrebBounds

/-- Auxiliary lemma: in a quadrangle-free graph, two distinct neighbors of `v` cannot share a
common neighbor `w ≠ v`. -/
private lemma not_common_neighbor_of_cycleGraph_four_free {V : Type*} (G : SimpleGraph V)
    (h4 : (cycleGraph 4).Free G) {v u₁ u₂ w : V}
    (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (h12 : u₁ ≠ u₂)
    (hw₁ : G.Adj u₁ w) (hw₂ : G.Adj u₂ w) (hwv : w ≠ v) : False := by
  let f : Fin 4 → V := ![v, u₁, w, u₂]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hv1 : v ≠ u₁ := hu₁.ne
    have hv2 : v ≠ u₂ := hu₂.ne
    have hw1 : w ≠ u₁ := hw₁.ne.symm
    have hw2 : w ≠ u₂ := hw₂.ne.symm
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    · exact absurd hij hv1
    · exact absurd hij hwv.symm
    · exact absurd hij hv2
    · exact absurd hij.symm hv1
    · exact absurd hij hw1.symm
    · exact absurd hij h12
    · exact absurd hij hwv
    · exact absurd hij hw1
    · exact absurd hij hw2
    · exact absurd hij.symm hv2
    · exact absurd hij.symm h12
    · exact absurd hij.symm hw2
  have hcopy : cycleGraph 4 ⊑ G := ⟨{
    toHom := {
      toFun := f
      map_rel' := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd hij (by decide)
          | exact hu₁
          | exact hu₂
          | exact hu₁.symm
          | exact hw₁
          | exact hw₁.symm
          | exact hw₂.symm
          | exact hu₂.symm
          | exact hw₂
    }
    injective' := hf_inj
  }⟩
  exact h4 hcopy

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Zhou (2006)**: The first Zagreb index of a triangle- and quadrangle-free graph on $n$
vertices satisfies $M_1(G) \le n(n - 1)$. -/
theorem firstZagrebIndex_le_of_cliqueFree_three_of_cycleGraph_four_free
    (h3 : G.CliqueFree 3) (h4 : (cycleGraph 4).Free G) :
    G.firstZagrebIndex ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  have hvertex : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V - 1 := by
    intro v
    have hdisj : Set.PairwiseDisjoint (↑(G.neighborFinset v) : Set V)
        (fun u ↦ (G.neighborFinset u).erase v) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint ((G.neighborFinset u₁).erase v) ((G.neighborFinset u₂).erase v)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hw₁' := mem_erase.mp hw₁
      have hw₂' := mem_erase.mp hw₂
      exact not_common_neighbor_of_cycleGraph_four_free G h4
        ((G.mem_neighborFinset v u₁).mp hu₁)
        ((G.mem_neighborFinset v u₂).mp hu₂)
        hne
        ((G.mem_neighborFinset u₁ w).mp hw₁'.2)
        ((G.mem_neighborFinset u₂ w).mp hw₂'.2)
        hw₁'.1
    have hsub : (G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v) ⊆
        (univ.erase v) \ G.neighborFinset v := by
      intro w hw
      obtain ⟨u, hu, hwu⟩ := mem_biUnion.mp hw
      have hwu' := mem_erase.mp hwu
      rw [mem_sdiff, mem_erase, mem_neighborFinset]
      refine ⟨⟨hwu'.1, mem_univ w⟩, fun hvw ↦ ?_⟩
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hwu'.2
      have htri : G.IsNClique 3 {v, u, w} :=
        is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩
      exact h3 {v, u, w} htri
    have hcard_bi : ∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v) ≤
        #((univ.erase v) \ G.neighborFinset v) := by
      rw [← card_biUnion hdisj]
      exact card_le_card hsub
    have hsub_nv : G.neighborFinset v ⊆ univ.erase v := by
      intro u hu
      exact mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, mem_univ u⟩
    have hcard_sdiff : #((univ.erase v) \ G.neighborFinset v) =
        Fintype.card V - 1 - G.degree v := by
      rw [card_sdiff_of_subset hsub_nv, card_erase_of_mem (mem_univ v), card_univ,
        G.card_neighborFinset_eq_degree]
    have hlhs : ∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v) =
        (∑ u ∈ G.neighborFinset v, G.degree u) - G.degree v := by
      have h1 : ∀ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v) + 1 = G.degree u := by
        intro u hu
        have hv_mem : v ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
        rw [card_erase_add_one hv_mem, G.card_neighborFinset_eq_degree]
      have hsum_add : (∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v)) + G.degree v =
          ∑ u ∈ G.neighborFinset v, G.degree u := by
        calc (∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v)) + G.degree v
            = ∑ u ∈ G.neighborFinset v, (#((G.neighborFinset u).erase v) + 1) := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one,
                G.card_neighborFinset_eq_degree]
          _ = ∑ u ∈ G.neighborFinset v, G.degree u := sum_congr rfl h1
      omega
    have hdv_le : G.degree v ≤ Fintype.card V - 1 := by
      have := G.degree_lt_card_verts v
      omega
    omega
  have hsum_nat : ∑ u : V, G.degree u ^ 2 ≤ Fintype.card V * (Fintype.card V - 1) := by
    have hswap : ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u : V, G.degree u ^ 2 := by
      calc ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u
          = ∑ v : V, ∑ u : V, if G.Adj v u then G.degree u else 0 := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [G.neighborFinset_eq_filter, sum_filter]
        _ = ∑ u : V, ∑ v : V, if G.Adj v u then G.degree u else 0 := sum_comm
        _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [G.neighborFinset_eq_filter, sum_filter]
            exact sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
        _ = ∑ u : V, G.degree u ^ 2 := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, sq]
    rw [← hswap]
    calc ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u
        ≤ ∑ _v : V, (Fintype.card V - 1) := sum_le_sum fun v _ ↦ hvertex v
      _ = Fintype.card V * (Fintype.card V - 1) := by rw [sum_const, card_univ, smul_eq_mul]
  rw [G.firstZagrebIndex_eq_sum_degree_sq]
  cases isEmpty_or_nonempty V
  · simp
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hcast : (∑ u : V, (G.degree u : ℝ) ^ 2) ≤
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rwa [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast

/-- Auxiliary: Cauchy-Schwarz lower bound $n M_1(G) \ge (2m)^2$. -/
private lemma card_mul_firstZagrebIndex_ge_sq_twice_edges :
    (2 * (#G.edgeFinset : ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) * G.firstZagrebIndex := by
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [G.firstZagrebIndex_eq_sum_degree_sq, ← hsum]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
    (f := fun v : V ↦ (G.degree v : ℝ))
  simpa [card_univ] using hcs

/-- Auxiliary: equality in Cauchy-Schwarz for degrees holds iff `G` is regular. -/
private lemma card_mul_firstZagrebIndex_eq_sq_twice_edges_iff [Nonempty V] :
    (Fintype.card V : ℝ) * G.firstZagrebIndex = (2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∃ k : ℕ, G.IsRegularOfDegree k := by
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hident :
      (Fintype.card V : ℝ) * G.firstZagrebIndex - (2 * (#G.edgeFinset : ℝ)) ^ 2 =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, ← hsum]
    have h1 : ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
        2 * (Fintype.card V : ℝ) * (∑ u : V, (G.degree u : ℝ) ^ 2) -
          2 * (∑ u : V, (G.degree u : ℝ)) ^ 2 := by
      have hexp : ∀ u v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
          (G.degree u : ℝ) ^ 2 - 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) +
            (G.degree v : ℝ) ^ 2 := fun u v ↦ by ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
      rw [← sum_mul]
      have hsq : ∑ x : V, (Fintype.card V : ℝ) * (G.degree x : ℝ) ^ 2 =
          (Fintype.card V : ℝ) * ∑ x : V, (G.degree x : ℝ) ^ 2 := (mul_sum _ _ _).symm
      rw [hsq]
      ring
    linarith
  constructor
  · intro heq
    have hzero : ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0 := by
      linarith
    have hpair : ∀ u v : V, (G.degree u : ℝ) = (G.degree v : ℝ) := by
      intro u v
      have hu0 : ∑ w : V, ((G.degree u : ℝ) - (G.degree w : ℝ)) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun x _ ↦
          sum_nonneg fun y _ ↦ sq_nonneg _).mp hzero u (mem_univ u)
      have huv0 : ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp hu0 v (mem_univ v)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp huv0)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun u ↦ ?_⟩
    exact Nat.cast_injective (hpair u v₀)
  · rintro ⟨k, hk⟩
    have hzero : ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0 := by
      refine sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
      rw [hk u, hk v, sub_self, zero_pow two_ne_zero]
    linarith

/-- Auxiliary: Turán's bound in real form, $n^2 / w \le n^2 - 2m$. -/
private lemma turan_real_bound [Nonempty V] :
    (Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ) := by
  have hw_pos : 0 < G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hw_rpos : (0 : ℝ) < (G.cliqueNum : ℝ) := Nat.cast_pos.mpr hw_pos
  have hcf : G.CliqueFree (G.cliqueNum + 1) := by
    intro t ht
    have hle := ht.isClique.card_le_cliqueNum
    have hcard := ht.card_eq
    omega
  have hm_le : #G.edgeFinset ≤ turanNumber (Fintype.card V) G.cliqueNum :=
    hcf.card_edgeFinset_le
  have htur : 2 * G.cliqueNum * turanNumber (Fintype.card V) G.cliqueNum ≤
      (G.cliqueNum - 1) * Fintype.card V ^ 2 := mul_turanNumber_le
  have hnat : 2 * G.cliqueNum * #G.edgeFinset ≤ (G.cliqueNum - 1) * Fintype.card V ^ 2 :=
    (Nat.mul_le_mul_left (2 * G.cliqueNum) hm_le).trans htur
  have hreal : 2 * (G.cliqueNum : ℝ) * (#G.edgeFinset : ℝ) ≤
      ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
    have hcast : ((2 * G.cliqueNum * #G.edgeFinset : ℕ) : ℝ) ≤
        (((G.cliqueNum - 1) * Fintype.card V ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hw_pos,
      Nat.cast_one, Nat.cast_pow] at hcast
  rw [div_le_iff₀ hw_rpos]
  nlinarith

/-- **Filipovski (2021), Theorem 2.8**: For any nonempty finite simple graph $G$ with $n$ vertices,
$m$ edges, and clique number $w$,
$$M_1(G) \ge 4mn + \frac{n^3}{w^2} - n^3.$$ -/
theorem filipovski_firstZagrebIndex_ge [Nonempty V] :
    4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3 ≤
      G.firstZagrebIndex := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (0 : ℝ) < (G.cliqueNum : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
  have hcs := card_mul_firstZagrebIndex_ge_sq_twice_edges G
  have htur := turan_real_bound G
  have hpos_lhs : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ) := by positivity
  have hsq : ((Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ)) ^ 2 ≤
      ((Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) htur
  have hdiv : ((Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) ^ 4 / (G.cliqueNum : ℝ) ^ 2 := by ring
  have hmul : (Fintype.card V : ℝ) *
      (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3) ≤
      (2 * (#G.edgeFinset : ℝ)) ^ 2 := by
    have hdiff : (2 * (#G.edgeFinset : ℝ)) ^ 2 -
        (Fintype.card V : ℝ) *
          (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3) =
        ((Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)) ^ 2 -
          ((Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ)) ^ 2 := by
      field_simp [hw.ne']
      ring
    linarith
  exact le_of_mul_le_mul_left (hmul.trans hcs) hn

/-- Equality characterization in **Filipovski (2021), Theorem 2.8**:
$M_1(G) = 4mn + n^3/w^2 - n^3$ if and only if $G$ is $k$-regular and $w = n / (n - k)$. -/
theorem filipovski_firstZagrebIndex_eq_iff [Nonempty V] :
    G.firstZagrebIndex =
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3 ↔
      ∃ k : ℕ, G.IsRegularOfDegree k ∧
        (G.cliqueNum : ℝ) = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (0 : ℝ) < (G.cliqueNum : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
  have hcs := card_mul_firstZagrebIndex_ge_sq_twice_edges G
  have htur := turan_real_bound G
  have hpos_lhs : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ) := by positivity
  have hdiff : (2 * (#G.edgeFinset : ℝ)) ^ 2 -
      (Fintype.card V : ℝ) *
        (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3) =
      ((Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)) ^ 2 -
        ((Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ)) ^ 2 := by
    field_simp [hw.ne']
    ring
  constructor
  · intro heq
    have hsq_ge : ((Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ)) ^ 2 ≤
        ((Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) htur
    have hcs_eq : (Fintype.card V : ℝ) * G.firstZagrebIndex = (2 * (#G.edgeFinset : ℝ)) ^ 2 := by
      have hmul_eq : (Fintype.card V : ℝ) * G.firstZagrebIndex =
          (Fintype.card V : ℝ) *
            (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
              (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3) := by
        rw [heq]
      linarith
    have hsq_eq : ((Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)) ^ 2 =
        ((Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ)) ^ 2 := by
      have hmul_eq : (Fintype.card V : ℝ) * G.firstZagrebIndex =
          (Fintype.card V : ℝ) *
            (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
              (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3) := by
        rw [heq]
      linarith
    have hlin_eq : (Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ) =
        (Fintype.card V : ℝ) ^ 2 / (G.cliqueNum : ℝ) := by
      nlinarith
    obtain ⟨k, hk⟩ := (card_mul_firstZagrebIndex_eq_sq_twice_edges_iff G).mp hcs_eq
    refine ⟨k, hk, ?_⟩
    have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
      have hnat : 2 * #G.edgeFinset = Fintype.card V * k := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc ∑ v : V, G.degree v = ∑ _v : V, k := sum_congr rfl fun v _ ↦ hk v
          _ = Fintype.card V * k := by rw [sum_const, card_univ, smul_eq_mul]
      exact_mod_cast hnat
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hk_lt : k < Fintype.card V := by
      rw [← hk v₀]
      exact G.degree_lt_card_verts v₀
    have hnk_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hk_lt
      linarith
    rw [eq_div_iff hnk_pos.ne']
    have hprod : ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) * (k : ℝ)) *
        (G.cliqueNum : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
      rw [← h2m, hlin_eq, div_mul_cancel₀ _ hw.ne']
    nlinarith
  · rintro ⟨k, hk, hw_eq⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hk_lt : k < Fintype.card V := by
      rw [← hk v₀]
      exact G.degree_lt_card_verts v₀
    have hnk_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hk_lt
      linarith
    have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
      have hnat : 2 * #G.edgeFinset = Fintype.card V * k := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc ∑ v : V, G.degree v = ∑ _v : V, k := sum_congr rfl fun v _ ↦ hk v
          _ = Fintype.card V * k := by rw [sum_const, card_univ, smul_eq_mul]
      exact_mod_cast hnat
    have hM1 : G.firstZagrebIndex = (Fintype.card V : ℝ) * (k : ℝ) ^ 2 := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq]
      calc ∑ v : V, (G.degree v : ℝ) ^ 2 = ∑ _v : V, (k : ℝ) ^ 2 :=
            sum_congr rfl fun v _ ↦ by rw [hk v]
        _ = (Fintype.card V : ℝ) * (k : ℝ) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [hM1, hw_eq]
    have hm : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) / 2 := by linarith
    rw [hm]
    field_simp [hn.ne', hnk_pos.ne']
    ring

end ClassicalZagrebBounds

end SimpleGraph
