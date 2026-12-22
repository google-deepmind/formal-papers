module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Degree Statistics, Jensen Log-Degree Bound, and Symmetric Multi-Star Graphs

This module develops real-valued degree statistics on finite simple graphs, a concave Jensen
inequality for logarithmic degree potentials, the symmetric multi-star graph $K_m \ltimes q$,
exact degree and neighbor-average-degree evaluations, center/peripheral graph automorphisms, and
a neighborhood linear-program upper bound:

1. **Degree statistics (`SimpleGraph.avgDegree`, `SimpleGraph.neighborAvgDegree`)**:
   Average vertex degree $\bar d(G) = \frac{1}{|V|}\sum_v \deg_G(v)$ and average neighbor degree
   $\bar d_{\mathcal{N}}(G, v) = \frac{1}{\deg_G(v)}\sum_{w \in N_G(v)} \deg_G(w)$, with
   isomorphism invariance, handshaking bridge, regular-graph reductions, and evaluations on `⊥`
   and `⊤`.
2. **Jensen log-degree bound (`SimpleGraph.sum_log_one_add_le_card_mul_log_one_add_avg`,
   `SimpleGraph.sum_log_one_add_degree_le`)**: Concave Jensen bound
   $\sum_i \log(1 + d_i) \le |\iota| \log(1 + \frac{1}{|\iota|}\sum_i d_i)$ for sequences
   satisfying $-1 < d_i$, specialized to graph degrees $\sum_v \log(1 + \deg_G(v)) \le
   |V|\log(1 + \bar d(G))$.
3. **Symmetric multi-star graphs (`SimpleGraph.multiStarGraph`, `SimpleGraph.centerFinset`,
   `SimpleGraph.peripheralFinset`, `SimpleGraph.periphNeighborsOfCenter`)**: Total construction
   on `Fin K` with $m$-clique center `{0, ..., m - 1}` and $K - m$ degree-1 peripherals routed
   cyclically modulo $m$, exact neighbor finsets, degrees, neighbor-average degrees, relative
   degree-neighbor gap identities, star ($m = 1$) and complete-graph ($m = K$) specializations,
   and irregularity for $1 \le m < K$ with $2 < K$ and $m \mid (K - m)$.
4. **Vertex transitivity within parts (`SimpleGraph.multiStarCenterPermIso`,
   `SimpleGraph.multiStarPeripheralSwapIso`)**: Explicit graph automorphisms showing that all
   centers are interchangeable and all peripherals are interchangeable under $1 \le m \le K$ and
   $m \mid (K - m)$.
5. **Multi-star neighborhood LP bound (`SimpleGraph.sum_le_multiStar_lp_bound`,
   `SimpleGraph.sum_le_multiStar_lp_bound_uniform`)**: Aggregated peripheral and center
   inequalities and sharp linear-program upper bounds on $\sum_k x_k$ under
   $x_k + p \sum_{j \in N(k)} x_j \le \eta_k$.

## Main declarations

- `SimpleGraph.avgDegree`, `SimpleGraph.avgDegree_def`, `SimpleGraph.avgDegree_nonneg`,
  `SimpleGraph.card_mul_avgDegree`, `SimpleGraph.avgDegree_eq_two_mul_card_edgeFinset_div`,
  `SimpleGraph.Iso.avgDegree_eq`, `SimpleGraph.avgDegree_eq_const_of_isRegularOfDegree`,
  `SimpleGraph.avgDegree_bot`, `SimpleGraph.avgDegree_top`
- `SimpleGraph.neighborAvgDegree`, `SimpleGraph.neighborAvgDegree_def`,
  `SimpleGraph.neighborAvgDegree_nonneg`, `SimpleGraph.degree_mul_neighborAvgDegree`,
  `SimpleGraph.Iso.neighborAvgDegree_eq`, `SimpleGraph.neighborAvgDegree_eq_of_isRegularOfDegree`,
  `SimpleGraph.neighborAvgDegree_bot`, `SimpleGraph.neighborAvgDegree_top`
- `SimpleGraph.one_add_sum_div_card_pos`,
  `SimpleGraph.sum_log_one_add_le_card_mul_log_one_add_avg`,
  `SimpleGraph.sum_log_one_add_le_card_mul_log_one_add_avg_of_nonneg`,
  `SimpleGraph.one_add_avgDegree_pos`, `SimpleGraph.sum_log_one_add_degree_le`
- `SimpleGraph.centerFinset`, `SimpleGraph.peripheralFinset`, `SimpleGraph.multiStarCenter`,
  `SimpleGraph.periphNeighborsOfCenter`, `SimpleGraph.multiStarGraph`,
  `SimpleGraph.instDecidableRelMultiStarGraphAdj`
- `SimpleGraph.multiStarCenterDegree`, `SimpleGraph.multiStarCenterNeighborAvgDegree`,
  `SimpleGraph.avgDegree_multiStarGraph`,
  `SimpleGraph.neighborAvgDegree_multiStarGraph_of_mem_centerFinset`,
  `SimpleGraph.neighborAvgDegree_multiStarGraph_of_mem_peripheralFinset`,
  `SimpleGraph.not_exists_isRegularOfDegree_multiStarGraph`
- `SimpleGraph.multiStarCenterPermFun`, `SimpleGraph.multiStarCenterPermIso`,
  `SimpleGraph.multiStarPeripheralSwapIso`,
  `SimpleGraph.exists_iso_multiStarGraph_of_mem_centerFinset`,
  `SimpleGraph.exists_iso_multiStarGraph_of_mem_peripheralFinset`
- `SimpleGraph.sum_peripheralFinset_add_mul_sum_centerFinset_le`,
  `SimpleGraph.mul_sum_centerFinset_add_mul_sum_peripheralFinset_le`,
  `SimpleGraph.sum_le_multiStar_lp_bound`, `SimpleGraph.sum_le_multiStar_lp_bound_uniform`

## References

* Zhiwei Guo, Haixing Zhao, Hong-Jian Lai, Yaping Mao, *On the regular k-independence number of
  graphs*, arXiv:1505.04867 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Degree Statistics on Finite Simple Graphs -/

section DegreeStatistics

variable {V : Type*} [Fintype V]

/-- The average vertex degree `(∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)` of a finite
simple graph `G : SimpleGraph V`. Evaluates to `0` on an empty vertex type. -/
noncomputable def avgDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.avgDegree`. -/
theorem avgDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.avgDegree = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- The average vertex degree of a finite simple graph is nonnegative. -/
theorem avgDegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ G.avgDegree := by
  rw [avgDegree_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Multiplying the average degree of `G` by the vertex count recovers the sum of vertex degrees. -/
theorem card_mul_avgDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * G.avgDegree = ∑ v : V, (G.degree v : ℝ) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · rw [avgDegree_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hV)]

/-- Handshaking formula for `SimpleGraph.avgDegree`: the average degree equals twice the number of
edges divided by the number of vertices. -/
theorem avgDegree_eq_two_mul_card_edgeFinset_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.avgDegree = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [avgDegree_def]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Graph isomorphisms preserve the average vertex degree. -/
theorem Iso.avgDegree_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : G.avgDegree = H.avgDegree := by
  rw [avgDegree_def, avgDegree_def, Fintype.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq]

/-- On a nonempty regular graph of degree `d`, the average degree equals `d`. -/
theorem avgDegree_eq_const_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) : G.avgDegree = d := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgDegree_def]
  simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ (d : ℝ) hcard

/-- The average degree of the edgeless graph `⊥` is `0`. -/
@[simp] theorem avgDegree_bot : (⊥ : SimpleGraph V).avgDegree = 0 := by
  simp [avgDegree_def]

/-- On a nonempty finite type `V`, the average degree of the complete graph `⊤` is
`(Fintype.card V : ℝ) - 1`. -/
@[simp] theorem avgDegree_top [DecidableEq V] [Nonempty V] :
    (⊤ : SimpleGraph V).avgDegree = (Fintype.card V : ℝ) - 1 := by
  rw [avgDegree_eq_const_of_isRegularOfDegree IsRegularOfDegree.top,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- The average neighbor degree `(∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (G.degree v : ℝ)`
of a vertex `v` in a finite simple graph `G : SimpleGraph V`. Evaluates to `0` at isolated
vertices. -/
noncomputable def neighborAvgDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ :=
  (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (G.degree v : ℝ)

/-- Definitional expansion of `SimpleGraph.neighborAvgDegree`. -/
theorem neighborAvgDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.neighborAvgDegree v = (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (G.degree v : ℝ) := rfl

/-- The average neighbor degree of any vertex is nonnegative. -/
theorem neighborAvgDegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 ≤ G.neighborAvgDegree v := by
  rw [neighborAvgDegree_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Multiplying `G.neighborAvgDegree v` by `G.degree v` recovers the sum of neighbor degrees. -/
theorem degree_mul_neighborAvgDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.degree v : ℝ) * G.neighborAvgDegree v = ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) := by
  by_cases hv : G.degree v = 0
  · have hnil : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree, hv]
    simp [hv, hnil]
  · rw [neighborAvgDegree_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hv)]

/-- Graph isomorphisms preserve the average neighbor degree at corresponding vertices. -/
@[simp] theorem Iso.neighborAvgDegree_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.neighborAvgDegree (e v) = G.neighborAvgDegree v := by
  rw [neighborAvgDegree_def, neighborAvgDegree_def, e.degree_eq v,
    ← e.sum_neighborFinset_comp v (fun w ↦ (H.degree w : ℝ))]
  simp only [e.degree_eq]

/-- In any `d`-regular finite graph, every vertex has average neighbor degree `d`. -/
theorem neighborAvgDegree_eq_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) : G.neighborAvgDegree v = d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hv : G.degree v = 0 := hd.degree_eq v
    have hnil : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree, hv]
    simp [neighborAvgDegree_def, hv, hnil]
  · rw [neighborAvgDegree_def]
    have hsum : ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) = (d : ℝ) * (d : ℝ) := by
      simp [hd.degree_eq, card_neighborFinset_eq_degree]
    rw [hsum, hd.degree_eq v, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hd0)]

/-- Every vertex in the edgeless graph `⊥` has average neighbor degree `0`. -/
@[simp] theorem neighborAvgDegree_bot (v : V) : (⊥ : SimpleGraph V).neighborAvgDegree v = 0 := by
  simpa using neighborAvgDegree_eq_of_isRegularOfDegree (G := (⊥ : SimpleGraph V))
    IsRegularOfDegree.bot v

/-- Every vertex in the complete graph `⊤` on a finite type `V` has average neighbor degree
`(Fintype.card V : ℝ) - 1`. -/
@[simp] theorem neighborAvgDegree_top [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).neighborAvgDegree v = (Fintype.card V : ℝ) - 1 := by
  have : Nonempty V := ⟨v⟩
  rw [neighborAvgDegree_eq_of_isRegularOfDegree IsRegularOfDegree.top v,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end DegreeStatistics

/-! ### 2. Concave Jensen Inequality for `log (1 + d)` -/

section LogJensen

/-- For any finite nonempty family `d : ι → ℝ` with `∀ i, -1 < d i`, the shifted average
`1 + (∑ i, d i) / Fintype.card ι` is strictly positive. -/
theorem one_add_sum_div_card_pos {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ)
    (hd : ∀ i, -1 < d i) : 0 < 1 + (∑ i : ι, d i) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ i : ι, (1 + d i) :=
    Finset.sum_pos (fun i _ ↦ by linarith [hd i]) Finset.univ_nonempty
  have heq : 1 + (∑ i : ι, d i) / (Fintype.card ι : ℝ) =
      (∑ i : ι, (1 + d i)) / (Fintype.card ι : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one, add_div,
      div_self hcard.ne']
  rw [heq]
  exact div_pos hsum hcard

/-- Concave Jensen inequality for `Real.log (1 + ·)` over a finite nonempty index type `ι` with
entries `d i > -1`. -/
theorem sum_log_one_add_le_card_mul_log_one_add_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) (hd : ∀ i, -1 < d i) :
    ∑ i : ι, Real.log (1 + d i) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (∑ i : ι, d i) / (Fintype.card ι : ℝ)) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
    (t := (Finset.univ : Finset ι))
    (w := fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := fun i ↦ 1 + d i)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le)
    (by simp [hcard.ne'])
    (fun i _ ↦ Set.mem_Ioi.mpr (by linarith [hd i]))
  have hlhs : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ • Real.log (1 + d i) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (1 + d i) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
  have hrhs : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ • (1 + d i) =
      1 + (∑ i : ι, d i) / (Fintype.card ι : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_one]
    field_simp [hcard.ne']
  rw [hlhs, hrhs] at hjensen
  exact (inv_mul_le_iff₀ hcard).mp hjensen

/-- Concave Jensen inequality for `Real.log (1 + ·)` specialized to nonnegative sequences
`d : ι → ℝ`. -/
theorem sum_log_one_add_le_card_mul_log_one_add_avg_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i : ι, Real.log (1 + d i) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (∑ i : ι, d i) / (Fintype.card ι : ℝ)) :=
  sum_log_one_add_le_card_mul_log_one_add_avg d fun i ↦ by linarith [hd i]

/-- For any finite simple graph `G`, `1 + G.avgDegree` is strictly positive. -/
theorem one_add_avgDegree_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < 1 + G.avgDegree := by
  linarith [G.avgDegree_nonneg]

/-- Concave Jensen upper bound for vertex degrees in a nonempty finite simple graph:
`∑ v : V, Real.log (1 + (G.degree v : ℝ)) ≤ (Fintype.card V : ℝ) * Real.log (1 + G.avgDegree)`. -/
theorem sum_log_one_add_degree_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, Real.log (1 + (G.degree v : ℝ)) ≤
      (Fintype.card V : ℝ) * Real.log (1 + G.avgDegree) := by
  simpa only [← avgDegree_def] using
    sum_log_one_add_le_card_mul_log_one_add_avg_of_nonneg
      (fun v : V ↦ (G.degree v : ℝ)) (fun _ ↦ Nat.cast_nonneg _)

end LogJensen

/-! ### 3. Symmetric Multi-Star Graphs -/

section MultiStarDef

/-- Finset of center vertices `{u : Fin K | u.val < m}` in a multi-star graph on `Fin K` with `m`
centers. -/
def centerFinset (K m : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun u : Fin K ↦ u.val < m

/-- Definitional expansion of `SimpleGraph.centerFinset`. -/
theorem centerFinset_def (K m : ℕ) :
    centerFinset K m = Finset.univ.filter fun u : Fin K ↦ u.val < m := rfl

/-- A vertex `u : Fin K` belongs to `centerFinset K m` if and only if `u.val < m`. -/
@[simp, grind =] theorem mem_centerFinset_iff {K m : ℕ} {u : Fin K} :
    u ∈ centerFinset K m ↔ u.val < m := by
  simp [centerFinset]

/-- Finset of peripheral vertices `{v : Fin K | m ≤ v.val}` in a multi-star graph on `Fin K` with
`m` centers. -/
def peripheralFinset (K m : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun v : Fin K ↦ m ≤ v.val

/-- Definitional expansion of `SimpleGraph.peripheralFinset`. -/
theorem peripheralFinset_def (K m : ℕ) :
    peripheralFinset K m = Finset.univ.filter fun v : Fin K ↦ m ≤ v.val := rfl

/-- A vertex `v : Fin K` belongs to `peripheralFinset K m` if and only if `m ≤ v.val`. -/
@[simp, grind =] theorem mem_peripheralFinset_iff {K m : ℕ} {v : Fin K} :
    v ∈ peripheralFinset K m ↔ m ≤ v.val := by
  simp [peripheralFinset]

/-- The center and peripheral vertex finsets are disjoint. -/
theorem disjoint_centerFinset_peripheralFinset (K m : ℕ) :
    Disjoint (centerFinset K m) (peripheralFinset K m) :=
  Finset.disjoint_left.mpr fun _ hu hv ↦
    not_le_of_gt (mem_centerFinset_iff.mp hu) (mem_peripheralFinset_iff.mp hv)

/-- The center and peripheral vertex finsets partition `Finset.univ : Finset (Fin K)`. -/
@[simp] theorem centerFinset_union_peripheralFinset (K m : ℕ) :
    centerFinset K m ∪ peripheralFinset K m = Finset.univ := by
  ext u
  simp only [Finset.mem_union, mem_centerFinset_iff, mem_peripheralFinset_iff, Finset.mem_univ,
    iff_true]
  exact lt_or_ge u.val m

/-- When `m ≤ K`, `centerFinset K m` has cardinality `m`. -/
theorem card_centerFinset {K m : ℕ} (hK : m ≤ K) : (centerFinset K m).card = m := by
  refine Finset.card_eq_of_equiv_fin (by
    refine ⟨fun u ↦ ⟨u.val.val, mem_centerFinset_iff.mp u.property⟩,
      fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hK⟩, mem_centerFinset_iff.mpr i.isLt⟩, ?_, ?_⟩
    · intro ⟨u, hu⟩; rfl
    · intro ⟨i, hi⟩; rfl)

/-- For any `K m : ℕ`, `peripheralFinset K m` has cardinality `K - m`. -/
theorem card_peripheralFinset (K m : ℕ) : (peripheralFinset K m).card = K - m := by
  by_cases hK : m ≤ K
  · have hsum := Finset.card_union_of_disjoint (disjoint_centerFinset_peripheralFinset K m)
    rw [centerFinset_union_peripheralFinset, Finset.card_univ, Fintype.card_fin,
      card_centerFinset hK] at hsum
    omega
  · have hempty : peripheralFinset K m = ∅ := by
      ext v
      simp only [mem_peripheralFinset_iff, Finset.notMem_empty, iff_false, not_le]
      exact lt_of_lt_of_le v.isLt (Nat.le_of_not_ge hK)
    rw [hempty, Finset.card_empty]
    omega

/-- Splitting a sum over `Fin K` into the sum over `centerFinset K m` plus the sum over
`peripheralFinset K m`. -/
theorem sum_univ_eq_sum_centerFinset_add_sum_peripheralFinset {K m : ℕ} {M : Type*}
    [AddCommMonoid M] (f : Fin K → M) :
    ∑ k : Fin K, f k =
      (∑ u ∈ centerFinset K m, f u) + (∑ v ∈ peripheralFinset K m, f v) := by
  rw [← Finset.sum_union (disjoint_centerFinset_peripheralFinset K m),
    centerFinset_union_peripheralFinset]

/-- The unique center assigned to vertex `v : Fin K` in the symmetric multi-star graph:
index `(v.val - m) % m` when `1 ≤ m ≤ K`, and `v` otherwise so the map is total. -/
def multiStarCenter (K m : ℕ) (v : Fin K) : Fin K :=
  if h : 1 ≤ m ∧ m ≤ K then
    ⟨(v.val - m) % m, lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2⟩
  else v

/-- Definitional expansion of `SimpleGraph.multiStarCenter`. -/
theorem multiStarCenter_def (K m : ℕ) (v : Fin K) :
    multiStarCenter K m v =
      if h : 1 ≤ m ∧ m ≤ K then
        ⟨(v.val - m) % m, lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2⟩
      else v := rfl

/-- When `1 ≤ m ≤ K`, the value of `multiStarCenter K m v` is `(v.val - m) % m`. -/
@[simp] theorem multiStarCenter_val {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (v : Fin K) :
    (multiStarCenter K m v).val = (v.val - m) % m := by
  simp [multiStarCenter, hm, hK]

/-- When `1 ≤ m ≤ K`, `multiStarCenter K m v` lies in `centerFinset K m`. -/
theorem multiStarCenter_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (v : Fin K) :
    multiStarCenter K m v ∈ centerFinset K m := by
  rw [mem_centerFinset_iff, multiStarCenter_val hm hK]
  exact Nat.mod_lt _ hm

/-- The finset of peripheral vertices attached to a given vertex `u : Fin K`. -/
def periphNeighborsOfCenter (K m : ℕ) (u : Fin K) : Finset (Fin K) :=
  (peripheralFinset K m).filter fun v ↦ multiStarCenter K m v = u

/-- Definitional expansion of `SimpleGraph.periphNeighborsOfCenter`. -/
theorem periphNeighborsOfCenter_def (K m : ℕ) (u : Fin K) :
    periphNeighborsOfCenter K m u =
      (peripheralFinset K m).filter fun v ↦ multiStarCenter K m v = u := rfl

/-- Membership characterization for `SimpleGraph.periphNeighborsOfCenter`. -/
@[simp, grind =] theorem mem_periphNeighborsOfCenter_iff {K m : ℕ} {u v : Fin K} :
    v ∈ periphNeighborsOfCenter K m u ↔ m ≤ v.val ∧ multiStarCenter K m v = u := by
  simp [periphNeighborsOfCenter]

/-- Every vertex in `periphNeighborsOfCenter K m u` lies in `peripheralFinset K m`. -/
theorem periphNeighborsOfCenter_subset_peripheralFinset (K m : ℕ) (u : Fin K) :
    periphNeighborsOfCenter K m u ⊆ peripheralFinset K m :=
  Finset.filter_subset _ _

/-- `centerFinset K m` and `periphNeighborsOfCenter K m u` are disjoint. -/
theorem disjoint_centerFinset_periphNeighborsOfCenter (K m : ℕ) (u : Fin K) :
    Disjoint (centerFinset K m) (periphNeighborsOfCenter K m u) :=
  (disjoint_centerFinset_peripheralFinset K m).mono_right
    (periphNeighborsOfCenter_subset_peripheralFinset K m u)

/-- The peripheral fibers attached to distinct vertices are pairwise disjoint. -/
theorem pairwiseDisjoint_periphNeighborsOfCenter (K m : ℕ) :
    (centerFinset K m : Set (Fin K)).PairwiseDisjoint (periphNeighborsOfCenter K m) := by
  intro u₁ _ u₂ _ hne
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
  exact (mem_periphNeighborsOfCenter_iff.mp hv₁).2.symm.trans
    (mem_periphNeighborsOfCenter_iff.mp hv₂).2

/-- When `1 ≤ m ≤ K`, the peripheral fibers over `centerFinset K m` partition
`peripheralFinset K m`. -/
theorem biUnion_centerFinset_periphNeighborsOfCenter {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) :
    (centerFinset K m).biUnion (periphNeighborsOfCenter K m) = peripheralFinset K m := by
  ext v
  simp only [Finset.mem_biUnion, mem_centerFinset_iff, mem_periphNeighborsOfCenter_iff,
    mem_peripheralFinset_iff]
  refine ⟨fun ⟨_, _, hv⟩ ↦ hv.1, fun hv ↦ ?_⟩
  refine ⟨multiStarCenter K m v, ?_, hv, rfl⟩
  rw [multiStarCenter_val hm hK]
  exact Nat.mod_lt _ hm

/-- Summing a function over `peripheralFinset K m` decomposes as the double sum over centers
`u ∈ centerFinset K m` and their peripheral fibers `periphNeighborsOfCenter K m u`. -/
theorem sum_peripheralFinset_eq_sum_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {M : Type*} [AddCommMonoid M] (f : Fin K → M) :
    ∑ v ∈ peripheralFinset K m, f v =
      ∑ u ∈ centerFinset K m, ∑ v ∈ periphNeighborsOfCenter K m u, f v := by
  rw [← biUnion_centerFinset_periphNeighborsOfCenter hm hK,
    Finset.sum_biUnion (pairwiseDisjoint_periphNeighborsOfCenter K m)]

/-- When `1 ≤ m ≤ K` and `m ∣ K - m`, every center `u ∈ centerFinset K m` has exactly
`(K - m) / m` peripheral neighbors. -/
theorem card_periphNeighborsOfCenter {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    {u : Fin K} (hu : u ∈ centerFinset K m) :
    (periphNeighborsOfCenter K m u).card = (K - m) / m := by
  have hu_lt : u.val < m := mem_centerFinset_iff.mp hu
  have hmul : m * ((K - m) / m) = K - m := Nat.mul_div_cancel' hdvd
  symm
  rw [← Fintype.card_fin ((K - m) / m), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (j : Fin ((K - m) / m)) _ ↦ (⟨m + (m * j.val + u.val), ?_⟩ : Fin K)) ?_ ?_ ?_
  · have hj1 : j.val + 1 ≤ (K - m) / m := j.isLt
    have hlt : m * j.val + u.val < K - m := calc
      m * j.val + u.val < m * j.val + m := Nat.add_lt_add_left hu_lt _
      _ = m * (j.val + 1) := by ring
      _ ≤ m * ((K - m) / m) := Nat.mul_le_mul_left m hj1
      _ = K - m := hmul
    omega
  · intro j _
    rw [mem_periphNeighborsOfCenter_iff]
    refine ⟨Nat.le_add_right m _, Fin.ext ?_⟩
    rw [multiStarCenter_val hm hK]
    simp only [Nat.add_sub_cancel_left]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
  · intro j₁ _ j₂ _ hij
    have hval : m * j₁.val + u.val = m * j₂.val + u.val := by
      have := congrArg Fin.val hij
      dsimp only at this
      omega
    have hmul_eq : m * j₁.val = m * j₂.val := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm hmul_eq)
  · intro v hv
    rw [mem_periphNeighborsOfCenter_iff] at hv
    have hv_lt : v.val - m < m * ((K - m) / m) := by
      rw [hmul]
      omega
    refine ⟨⟨(v.val - m) / m, Nat.div_lt_of_lt_mul hv_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    have hctr : (v.val - m) % m = u.val := by
      rw [← multiStarCenter_val hm hK v, hv.2]
    dsimp only
    rw [← hctr, Nat.div_add_mod (v.val - m) m]
    exact Nat.add_sub_of_le hv.1

/-- The symmetric multi-star graph on `Fin K` with `m` centers (`u.val < m`) forming a clique $K_m$
and `K - m` degree-1 peripherals (`m ≤ v.val`) distributed cyclically across the `m` centers. When
`m = 0` or `K < m`, the graph is edgeless (`⊥`). -/
def multiStarGraph (K m : ℕ) : SimpleGraph (Fin K) where
  Adj u v :=
    1 ≤ m ∧ m ≤ K ∧
      ((u ≠ v ∧ u.val < m ∧ v.val < m) ∨
       (u.val < m ∧ m ≤ v.val ∧ u = multiStarCenter K m v) ∨
       (m ≤ u.val ∧ v.val < m ∧ v = multiStarCenter K m u))
  symm := ⟨by
    intro u v ⟨hm, hK, h⟩
    refine ⟨hm, hK, ?_⟩
    rcases h with ⟨hne, hu, hv⟩ | ⟨hu, hv, heq⟩ | ⟨hu, hv, heq⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr ⟨hv, hu, heq⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, heq⟩)⟩
  loopless := ⟨by
    intro u ⟨_, _, h⟩
    rcases h with ⟨hne, _, _⟩ | ⟨hu, hu', _⟩ | ⟨hu, hu', _⟩
    · exact hne rfl
    · exact not_le_of_gt hu hu'
    · exact not_le_of_gt hu' hu⟩

/-- Definitional expansion of `SimpleGraph.multiStarGraph`. -/
theorem multiStarGraph_def (K m : ℕ) :
    (multiStarGraph K m).Adj = fun u v ↦
      1 ≤ m ∧ m ≤ K ∧
        ((u ≠ v ∧ u.val < m ∧ v.val < m) ∨
         (u.val < m ∧ m ≤ v.val ∧ u = multiStarCenter K m v) ∨
         (m ≤ u.val ∧ v.val < m ∧ v = multiStarCenter K m u)) := rfl

/-- Adjacency characterization for `SimpleGraph.multiStarGraph`. -/
@[simp, grind =] theorem multiStarGraph_adj {K m : ℕ} {u v : Fin K} :
    (multiStarGraph K m).Adj u v ↔
      1 ≤ m ∧ m ≤ K ∧
        ((u ≠ v ∧ u.val < m ∧ v.val < m) ∨
         (u.val < m ∧ m ≤ v.val ∧ u = multiStarCenter K m v) ∨
         (m ≤ u.val ∧ v.val < m ∧ v = multiStarCenter K m u)) := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.multiStarGraph`. -/
instance instDecidableRelMultiStarGraphAdj (K m : ℕ) :
    DecidableRel (multiStarGraph K m).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    (1 ≤ m ∧ m ≤ K ∧
      ((u ≠ v ∧ u.val < m ∧ v.val < m) ∨
       (u.val < m ∧ m ≤ v.val ∧ u = multiStarCenter K m v) ∨
       (m ≤ u.val ∧ v.val < m ∧ v = multiStarCenter K m u)))

/-- Two centers in `centerFinset K m` are adjacent in `multiStarGraph K m` if and only if they
are distinct (assuming `1 ≤ m ≤ K`). -/
theorem multiStarGraph_adj_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {u v : Fin K} (hu : u ∈ centerFinset K m) (hv : v ∈ centerFinset K m) :
    (multiStarGraph K m).Adj u v ↔ u ≠ v := by
  rw [mem_centerFinset_iff] at hu hv
  rw [multiStarGraph_adj]
  constructor
  · rintro ⟨_, _, ⟨hne, _, _⟩ | ⟨_, hle, _⟩ | ⟨hle, _, _⟩⟩
    · exact hne
    · exact absurd hle (not_le_of_gt hv)
    · exact absurd hle (not_le_of_gt hu)
  · intro hne
    exact ⟨hm, hK, Or.inl ⟨hne, hu, hv⟩⟩

/-- A center `u` and peripheral `v` are adjacent in `multiStarGraph K m` if and only if
`u = multiStarCenter K m v` (assuming `1 ≤ m ≤ K`). -/
theorem multiStarGraph_adj_of_mem_centerFinset_of_mem_peripheralFinset {K m : ℕ} (hm : 1 ≤ m)
    (hK : m ≤ K) {u v : Fin K} (hu : u ∈ centerFinset K m) (hv : v ∈ peripheralFinset K m) :
    (multiStarGraph K m).Adj u v ↔ u = multiStarCenter K m v := by
  rw [mem_centerFinset_iff] at hu
  rw [mem_peripheralFinset_iff] at hv
  rw [multiStarGraph_adj]
  constructor
  · rintro ⟨_, _, ⟨_, _, hlt⟩ | ⟨_, _, heq⟩ | ⟨hle, _, _⟩⟩
    · exact absurd hv (not_le_of_gt hlt)
    · exact heq
    · exact absurd hle (not_le_of_gt hu)
  · intro heq
    exact ⟨hm, hK, Or.inr (Or.inl ⟨hu, hv, heq⟩)⟩

/-- A peripheral `v` and center `u` are adjacent in `multiStarGraph K m` if and only if
`u = multiStarCenter K m v` (assuming `1 ≤ m ≤ K`). -/
theorem multiStarGraph_adj_of_mem_peripheralFinset_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m)
    (hK : m ≤ K) {v u : Fin K} (hv : v ∈ peripheralFinset K m) (hu : u ∈ centerFinset K m) :
    (multiStarGraph K m).Adj v u ↔ u = multiStarCenter K m v := by
  rw [adj_comm]
  exact multiStarGraph_adj_of_mem_centerFinset_of_mem_peripheralFinset hm hK hu hv

/-- No two peripheral vertices are adjacent in `multiStarGraph K m`. -/
theorem not_multiStarGraph_adj_of_mem_peripheralFinset {K m : ℕ} {v₁ v₂ : Fin K}
    (hv₁ : v₁ ∈ peripheralFinset K m) (hv₂ : v₂ ∈ peripheralFinset K m) :
    ¬ (multiStarGraph K m).Adj v₁ v₂ := by
  rw [mem_peripheralFinset_iff] at hv₁ hv₂
  rintro ⟨_, _, ⟨_, hlt, _⟩ | ⟨hlt, _, _⟩ | ⟨_, hlt, _⟩⟩ <;> omega

/-- When `m = 0`, `multiStarGraph K 0` is the edgeless graph `⊥`. -/
@[simp] theorem multiStarGraph_eq_bot_of_zero (K : ℕ) : multiStarGraph K 0 = ⊥ := by
  ext u v
  simp

/-- When `K < m`, `multiStarGraph K m` is the edgeless graph `⊥`. -/
theorem multiStarGraph_eq_bot_of_lt {K m : ℕ} (hmK : K < m) : multiStarGraph K m = ⊥ := by
  ext u v
  simp [not_le_of_gt hmK]

/-- When `m = K`, `multiStarGraph K K` coincides with the complete graph `⊤` on `Fin K`. -/
@[simp] theorem multiStarGraph_self (K : ℕ) : multiStarGraph K K = ⊤ := by
  ext u v
  simp only [multiStarGraph_adj, top_adj]
  constructor
  · rintro ⟨_, _, ⟨hne, _⟩ | ⟨_, hv, _⟩ | ⟨hu, _⟩⟩
    · exact hne
    · exact absurd hv (not_le_of_gt v.isLt)
    · exact absurd hu (not_le_of_gt u.isLt)
  · intro hne
    have hK : 1 ≤ K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact u.elim0
    exact ⟨hK, le_rfl, Or.inl ⟨hne, u.isLt, v.isLt⟩⟩

end MultiStarDef

/-! ### 4. Degrees, Average Neighbor Degrees, Inequalities, and Specializations -/

section MultiStarDegrees

/-- When `1 ≤ m ≤ K`, every peripheral vertex `v ∈ peripheralFinset K m` has singleton neighbor
finset `{multiStarCenter K m v}`. -/
theorem neighborFinset_multiStarGraph_of_mem_peripheralFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {v : Fin K} (hv : v ∈ peripheralFinset K m) :
    (multiStarGraph K m).neighborFinset v = {multiStarCenter K m v} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_singleton]
  by_cases hw : w ∈ centerFinset K m
  · exact multiStarGraph_adj_of_mem_peripheralFinset_of_mem_centerFinset hm hK hv hw
  · have hw' : w ∈ peripheralFinset K m := by
      have huniv : w ∈ centerFinset K m ∪ peripheralFinset K m := by simp
      exact (Finset.mem_union.mp huniv).resolve_left hw
    refine ⟨fun hadj ↦ absurd hadj (not_multiStarGraph_adj_of_mem_peripheralFinset hv hw'), ?_⟩
    rintro rfl
    exact absurd (multiStarCenter_mem_centerFinset hm hK v) hw

/-- When `1 ≤ m ≤ K`, the neighbor finset of a center `u ∈ centerFinset K m` is the union of the
other centers `(centerFinset K m).erase u` and its peripheral fiber
`periphNeighborsOfCenter K m u`. -/
theorem neighborFinset_multiStarGraph_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {u : Fin K} (hu : u ∈ centerFinset K m) :
    (multiStarGraph K m).neighborFinset u =
      (centerFinset K m).erase u ∪ periphNeighborsOfCenter K m u := by
  ext w
  rw [mem_neighborFinset, Finset.mem_union, Finset.mem_erase, mem_periphNeighborsOfCenter_iff]
  by_cases hw : w ∈ centerFinset K m
  · have hw_lt : w.val < m := mem_centerFinset_iff.mp hw
    rw [multiStarGraph_adj_of_mem_centerFinset hm hK hu hw]
    simp [hw, not_le_of_gt hw_lt, ne_comm]
  · have hw' : w ∈ peripheralFinset K m := by
      have huniv : w ∈ centerFinset K m ∪ peripheralFinset K m := by simp
      exact (Finset.mem_union.mp huniv).resolve_left hw
    rw [multiStarGraph_adj_of_mem_centerFinset_of_mem_peripheralFinset hm hK hu hw']
    simp [hw, mem_peripheralFinset_iff.mp hw', eq_comm]

/-- When `1 ≤ m ≤ K`, every peripheral vertex has degree `1` in `multiStarGraph K m`. -/
theorem degree_multiStarGraph_of_mem_peripheralFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {v : Fin K} (hv : v ∈ peripheralFinset K m) : (multiStarGraph K m).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree,
    neighborFinset_multiStarGraph_of_mem_peripheralFinset hm hK hv, Finset.card_singleton]

/-- When `1 ≤ m ≤ K` and `m ∣ K - m`, every center vertex has degree `(K - m) / m + (m - 1)` in
`multiStarGraph K m`. -/
theorem degree_multiStarGraph_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) {u : Fin K} (hu : u ∈ centerFinset K m) :
    (multiStarGraph K m).degree u = (K - m) / m + (m - 1) := by
  have hdisj : Disjoint ((centerFinset K m).erase u) (periphNeighborsOfCenter K m u) :=
    (disjoint_centerFinset_periphNeighborsOfCenter K m u).mono_left (Finset.erase_subset u _)
  rw [← card_neighborFinset_eq_degree,
    neighborFinset_multiStarGraph_of_mem_centerFinset hm hK hu,
    Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hu, card_centerFinset hK,
    card_periphNeighborsOfCenter hm hK hdvd hu, add_comm]

/-- Closed-form real expression `((K : ℝ) - (m : ℝ)) / (m : ℝ) + ((m : ℝ) - 1)` for the center
degree of a symmetric multi-star graph. -/
noncomputable def multiStarCenterDegree (K m : ℕ) : ℝ :=
  ((K : ℝ) - (m : ℝ)) / (m : ℝ) + ((m : ℝ) - 1)

/-- Definitional expansion of `SimpleGraph.multiStarCenterDegree`. -/
theorem multiStarCenterDegree_def (K m : ℕ) :
    multiStarCenterDegree K m = ((K : ℝ) - (m : ℝ)) / (m : ℝ) + ((m : ℝ) - 1) := rfl

/-- Closed-form real expression for the average neighbor degree of a center vertex in a symmetric
multi-star graph. -/
noncomputable def multiStarCenterNeighborAvgDegree (K m : ℕ) : ℝ :=
  (((m : ℝ) - 1) * multiStarCenterDegree K m + ((K : ℝ) - (m : ℝ)) / (m : ℝ)) /
    multiStarCenterDegree K m

/-- Definitional expansion of `SimpleGraph.multiStarCenterNeighborAvgDegree`. -/
theorem multiStarCenterNeighborAvgDegree_def (K m : ℕ) :
    multiStarCenterNeighborAvgDegree K m =
      (((m : ℝ) - 1) * multiStarCenterDegree K m + ((K : ℝ) - (m : ℝ)) / (m : ℝ)) /
        multiStarCenterDegree K m := rfl

/-- Real cast of a center degree in `multiStarGraph K m`. -/
theorem coe_degree_multiStarGraph_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) {u : Fin K} (hu : u ∈ centerFinset K m) :
    ((multiStarGraph K m).degree u : ℝ) = multiStarCenterDegree K m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [degree_multiStarGraph_of_mem_centerFinset hm hK hdvd hu, multiStarCenterDegree_def,
    Nat.cast_add, Nat.cast_div hdvd hm_ne, Nat.cast_sub hK, Nat.cast_sub hm, Nat.cast_one]

/-- Real cast of a peripheral degree in `multiStarGraph K m`. -/
theorem coe_degree_multiStarGraph_of_mem_peripheralFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {v : Fin K} (hv : v ∈ peripheralFinset K m) :
    ((multiStarGraph K m).degree v : ℝ) = 1 := by
  rw [degree_multiStarGraph_of_mem_peripheralFinset hm hK hv, Nat.cast_one]

/-- Exact average degree of `multiStarGraph K m` when `1 ≤ m ≤ K` and `m ∣ K - m`. -/
theorem avgDegree_multiStarGraph {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m) :
    (multiStarGraph K m).avgDegree =
      ((m : ℝ) * multiStarCenterDegree K m + ((K : ℝ) - (m : ℝ))) / (K : ℝ) := by
  have hC : ∑ u ∈ centerFinset K m, ((multiStarGraph K m).degree u : ℝ) =
      (m : ℝ) * multiStarCenterDegree K m := by
    rw [Finset.sum_congr rfl fun u hu ↦
      coe_degree_multiStarGraph_of_mem_centerFinset hm hK hdvd hu]
    simp [card_centerFinset hK]
  have hP : ∑ v ∈ peripheralFinset K m, ((multiStarGraph K m).degree v : ℝ) =
      (K : ℝ) - (m : ℝ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ coe_degree_multiStarGraph_of_mem_peripheralFinset hm hK hv]
    simp [card_peripheralFinset, Nat.cast_sub hK]
  rw [avgDegree_def, Fintype.card_fin,
    sum_univ_eq_sum_centerFinset_add_sum_peripheralFinset (m := m), hC, hP]

/-- Exact average neighbor degree of any center vertex `u ∈ centerFinset K m`. -/
theorem neighborAvgDegree_multiStarGraph_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) {u : Fin K} (hu : u ∈ centerFinset K m) :
    (multiStarGraph K m).neighborAvgDegree u = multiStarCenterNeighborAvgDegree K m := by
  have hdisj : Disjoint ((centerFinset K m).erase u) (periphNeighborsOfCenter K m u) :=
    (disjoint_centerFinset_periphNeighborsOfCenter K m u).mono_left (Finset.erase_subset u _)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [neighborAvgDegree_def, neighborFinset_multiStarGraph_of_mem_centerFinset hm hK hu,
    Finset.sum_union hdisj]
  have hC : ∑ w ∈ (centerFinset K m).erase u, ((multiStarGraph K m).degree w : ℝ) =
      ((m : ℝ) - 1) * multiStarCenterDegree K m := by
    have hsub : ∀ w ∈ (centerFinset K m).erase u,
        ((multiStarGraph K m).degree w : ℝ) = multiStarCenterDegree K m := fun w hw ↦
      coe_degree_multiStarGraph_of_mem_centerFinset hm hK hdvd (Finset.mem_of_mem_erase hw)
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_erase_of_mem hu,
      card_centerFinset hK, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
  have hP : ∑ v ∈ periphNeighborsOfCenter K m u, ((multiStarGraph K m).degree v : ℝ) =
      ((K : ℝ) - (m : ℝ)) / (m : ℝ) := by
    have hsub : ∀ v ∈ periphNeighborsOfCenter K m u, ((multiStarGraph K m).degree v : ℝ) = 1 :=
      fun v hv ↦ coe_degree_multiStarGraph_of_mem_peripheralFinset hm hK
        (periphNeighborsOfCenter_subset_peripheralFinset K m u hv)
    rw [Finset.sum_congr rfl hsub, Finset.sum_const,
      card_periphNeighborsOfCenter hm hK hdvd hu, nsmul_one, Nat.cast_div hdvd hm_ne,
      Nat.cast_sub hK]
  rw [hC, hP, coe_degree_multiStarGraph_of_mem_centerFinset hm hK hdvd hu,
    multiStarCenterNeighborAvgDegree_def]

/-- Exact average neighbor degree of any peripheral vertex `v ∈ peripheralFinset K m`. -/
theorem neighborAvgDegree_multiStarGraph_of_mem_peripheralFinset {K m : ℕ} (hm : 1 ≤ m)
    (hK : m ≤ K) (hdvd : m ∣ K - m) {v : Fin K} (hv : v ∈ peripheralFinset K m) :
    (multiStarGraph K m).neighborAvgDegree v = multiStarCenterDegree K m := by
  rw [neighborAvgDegree_def, neighborFinset_multiStarGraph_of_mem_peripheralFinset hm hK hv,
    Finset.sum_singleton, coe_degree_multiStarGraph_of_mem_peripheralFinset hm hK hv, div_one]
  exact coe_degree_multiStarGraph_of_mem_centerFinset hm hK hdvd
    (multiStarCenter_mem_centerFinset hm hK v)

/-- For `1 ≤ m ≤ K` and `2 ≤ K`, the multi-star center degree is at least `1`. -/
theorem one_le_multiStarCenterDegree {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hK2 : 2 ≤ K) :
    1 ≤ multiStarCenterDegree K m := by
  rw [multiStarCenterDegree_def]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    simp only [Nat.cast_one, div_one, sub_self, add_zero]
    linarith
  · have hq : 0 ≤ ((K : ℝ) - (m : ℝ)) / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hle : (m : ℝ) ≤ K := by exact_mod_cast hK
      exact div_nonneg (sub_nonneg.mpr hle) hm_pos.le
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith

/-- For `1 ≤ m ≤ K` and `2 ≤ K`, the multi-star center degree is strictly positive. -/
theorem multiStarCenterDegree_pos {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hK2 : 2 ≤ K) :
    0 < multiStarCenterDegree K m := by
  linarith [one_le_multiStarCenterDegree hm hK hK2]

/-- For `1 ≤ m < K` and `2 < K`, the multi-star center degree is strictly greater than `1`. -/
theorem one_lt_multiStarCenterDegree {K m : ℕ} (hm : 1 ≤ m) (hK : m < K) (hK2 : 2 < K) :
    1 < multiStarCenterDegree K m := by
  rw [multiStarCenterDegree_def]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hK2' : (2 : ℝ) < K := by exact_mod_cast hK2
    simp only [Nat.cast_one, div_one, sub_self, add_zero]
    linarith
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlt : (m : ℝ) < K := by exact_mod_cast hK
    have hq : 0 < ((K : ℝ) - (m : ℝ)) / (m : ℝ) := div_pos (sub_pos.mpr hlt) hm_pos
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith

/-- Exact algebraic factorization of the relative degree-minus-neighbor-average-degree gap at a
multi-star center when `multiStarCenterDegree K m ≠ 0`. -/
theorem multiStarCenterDegree_sub_neighborAvgDegree_div {K m : ℕ}
    (hD : multiStarCenterDegree K m ≠ 0) :
    (multiStarCenterDegree K m - multiStarCenterNeighborAvgDegree K m) /
        multiStarCenterDegree K m =
      (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * (multiStarCenterDegree K m - 1) /
        (multiStarCenterDegree K m) ^ 2 := by
  rw [multiStarCenterNeighborAvgDegree_def, multiStarCenterDegree_def]
  rw [multiStarCenterDegree_def] at hD
  field_simp [hD]
  ring

/-- For `1 ≤ m ≤ K` and `2 ≤ K`, the relative center gap is nonnegative. -/
theorem multiStarCenterDegree_sub_neighborAvgDegree_div_nonneg {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hK2 : 2 ≤ K) :
    0 ≤ (multiStarCenterDegree K m - multiStarCenterNeighborAvgDegree K m) /
      multiStarCenterDegree K m := by
  have hD_pos := multiStarCenterDegree_pos hm hK hK2
  have hD_ge := one_le_multiStarCenterDegree hm hK hK2
  rw [multiStarCenterDegree_sub_neighborAvgDegree_div hD_pos.ne']
  have hq : 0 ≤ ((K : ℝ) - (m : ℝ)) / (m : ℝ) := by
    have hle : (m : ℝ) ≤ K := by exact_mod_cast hK
    exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg m)
  exact div_nonneg (mul_nonneg hq (sub_nonneg.mpr hD_ge)) (sq_nonneg _)

/-- For `1 ≤ m ≤ K` and `2 ≤ K`, every center vertex has average neighbor degree at most its own
degree. -/
theorem multiStarCenterNeighborAvgDegree_le_multiStarCenterDegree {K m : ℕ} (hm : 1 ≤ m)
    (hK : m ≤ K) (hK2 : 2 ≤ K) :
    multiStarCenterNeighborAvgDegree K m ≤ multiStarCenterDegree K m := by
  have hD_pos := multiStarCenterDegree_pos hm hK hK2
  have hnonneg := multiStarCenterDegree_sub_neighborAvgDegree_div_nonneg hm hK hK2
  have hdiff : 0 ≤ multiStarCenterDegree K m - multiStarCenterNeighborAvgDegree K m := by
    rw [div_nonneg_iff] at hnonneg
    exact hnonneg.elim (fun h ↦ h.1) (fun h ↦ absurd hD_pos (not_lt.mpr h.2))
  linarith

/-- Specialization to a single star ($m = 1$): the center degree is `K - 1`. -/
@[simp] theorem multiStarCenterDegree_one (K : ℕ) :
    multiStarCenterDegree K 1 = (K : ℝ) - 1 := by
  simp [multiStarCenterDegree_def]

/-- Specialization to a single star ($m = 1$, $K \ge 2$): the center neighbor average degree is `1`.
-/
@[simp] theorem multiStarCenterNeighborAvgDegree_one {K : ℕ} (hK : 2 ≤ K) :
    multiStarCenterNeighborAvgDegree K 1 = 1 := by
  have hK' : (K : ℝ) - 1 ≠ 0 := by
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [multiStarCenterNeighborAvgDegree_def, multiStarCenterDegree_one]
  simp [hK']

/-- Relative center degree gap for a single star ($m = 1$, $K \ge 2$). -/
theorem multiStarCenterDegree_sub_neighborAvgDegree_div_one {K : ℕ} (hK : 2 ≤ K) :
    (multiStarCenterDegree K 1 - multiStarCenterNeighborAvgDegree K 1) /
        multiStarCenterDegree K 1 =
      ((K : ℝ) - 2) / ((K : ℝ) - 1) := by
  rw [multiStarCenterDegree_one, multiStarCenterNeighborAvgDegree_one hK]
  ring

/-- Complete-graph specialization ($m = K$): `multiStarGraph K K` is `(K - 1)`-regular. -/
theorem isRegularOfDegree_multiStarGraph_self (K : ℕ) :
    (multiStarGraph K K).IsRegularOfDegree (K - 1) := by
  intro v
  have hcard : ((multiStarGraph K K).neighborFinset v).card =
      ((⊤ : SimpleGraph (Fin K)).neighborFinset v).card := by
    congr 1
    ext w
    simp [multiStarGraph_self, ne_comm]
  rw [← card_neighborFinset_eq_degree, hcard, card_neighborFinset_eq_degree,
    complete_graph_degree, Fintype.card_fin]

/-- Complete-graph specialization ($m = K$): center degree equals `K - 1`. -/
@[simp] theorem multiStarCenterDegree_self (K : ℕ) :
    multiStarCenterDegree K K = (K : ℝ) - 1 := by
  simp [multiStarCenterDegree_def]

/-- Complete-graph specialization ($m = K \ge 1$): center neighbor average degree equals `K - 1`. -/
@[simp] theorem multiStarCenterNeighborAvgDegree_self {K : ℕ} (hK : 1 ≤ K) :
    multiStarCenterNeighborAvgDegree K K = (K : ℝ) - 1 := by
  rw [multiStarCenterNeighborAvgDegree_def, multiStarCenterDegree_self, sub_self, zero_div,
    add_zero]
  by_cases hK1 : K = 1
  · subst hK1
    simp
  · have hne : (K : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
      linarith
    exact mul_div_cancel_right₀ _ hne

/-- In the complete-graph specialization ($m = K$), the relative center gap vanishes identically. -/
theorem multiStarCenterDegree_sub_neighborAvgDegree_div_self (K : ℕ) :
    (multiStarCenterDegree K K - multiStarCenterNeighborAvgDegree K K) /
        multiStarCenterDegree K K = 0 := by
  by_cases hK : 1 ≤ K
  · rw [multiStarCenterDegree_self, multiStarCenterNeighborAvgDegree_self hK, sub_self,
      zero_div]
  · have hK0 : K = 0 := by omega
    subst hK0
    simp [multiStarCenterNeighborAvgDegree_def]

/-- When `1 ≤ m < K`, `2 < K`, and `m ∣ K - m`, `multiStarGraph K m` is not regular of any degree.
-/
theorem not_exists_isRegularOfDegree_multiStarGraph {K m : ℕ} (hm : 1 ≤ m) (hK : m < K)
    (hK2 : 2 < K) (hdvd : m ∣ K - m) :
    ¬ ∃ d, (multiStarGraph K m).IsRegularOfDegree d := by
  rintro ⟨d, hd⟩
  let u₀ : Fin K := ⟨0, by omega⟩
  let v₀ : Fin K := ⟨m, hK⟩
  have hu₀ : u₀ ∈ centerFinset K m := mem_centerFinset_iff.mpr hm
  have hv₀ : v₀ ∈ peripheralFinset K m := mem_peripheralFinset_iff.mpr le_rfl
  have hdu := (hd.degree_eq u₀).symm.trans
    (degree_multiStarGraph_of_mem_centerFinset hm hK.le hdvd hu₀)
  have hdv := (hd.degree_eq v₀).symm.trans
    (degree_multiStarGraph_of_mem_peripheralFinset hm hK.le hv₀)
  have hq : 1 ≤ (K - m) / m := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hK) hdvd) hm
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.div_one, Nat.sub_self, add_zero] at hdu
    omega
  · omega

end MultiStarDegrees

/-! ### 5. Automorphisms and Vertex Interchangeability -/

section MultiStarAutomorphisms

/-- Underlying bijection on `Fin K` lifting a center permutation `σ : Equiv.Perm (Fin m)` to
`multiStarGraph K m` by permuting centers and their attached peripheral fibers in lockstep. -/
def multiStarCenterPermFun (K m : ℕ) (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    (σ : Equiv.Perm (Fin m)) (x : Fin K) : Fin K :=
  if hx : x.val < m then
    ⟨(σ ⟨x.val, hx⟩).val, lt_of_lt_of_le (σ ⟨x.val, hx⟩).isLt hK⟩
  else
    ⟨m + (m * ((x.val - m) / m) + (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val), by
      have hmul : m * ((K - m) / m) = K - m := Nat.mul_div_cancel' hdvd
      have hx_lt : x.val - m < m * ((K - m) / m) := by rw [hmul]; omega
      have hq : (x.val - m) / m + 1 ≤ (K - m) / m := Nat.div_lt_of_lt_mul hx_lt
      have hr : (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val < m := Fin.isLt _
      have hlt : m * ((x.val - m) / m) + (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val < K - m :=
        calc
          m * ((x.val - m) / m) + (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val
              < m * ((x.val - m) / m) + m := Nat.add_lt_add_left hr _
          _ = m * ((x.val - m) / m + 1) := by ring
          _ ≤ m * ((K - m) / m) := Nat.mul_le_mul_left m hq
          _ = K - m := hmul
      omega⟩

private lemma multiStarCenterPermFun_val_of_lt {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) (σ : Equiv.Perm (Fin m)) {x : Fin K} (hx : x.val < m) :
    (multiStarCenterPermFun K m hm hK hdvd σ x).val = (σ ⟨x.val, hx⟩).val := by
  unfold multiStarCenterPermFun
  rw [dite_eq_left hx]

private lemma multiStarCenterPermFun_val_of_le {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) (σ : Equiv.Perm (Fin m)) {x : Fin K} (hx : m ≤ x.val) :
    (multiStarCenterPermFun K m hm hK hdvd σ x).val =
      m + (m * ((x.val - m) / m) + (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val) := by
  unfold multiStarCenterPermFun
  rw [dite_eq_right (not_lt.mpr hx)]

/-- `multiStarCenterPermFun` for `σ.symm` is left-inverse to `multiStarCenterPermFun` for `σ`. -/
private lemma multiStarCenterPermFun_left_inv {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) (σ : Equiv.Perm (Fin m)) (x : Fin K) :
    multiStarCenterPermFun K m hm hK hdvd σ.symm
      (multiStarCenterPermFun K m hm hK hdvd σ x) = x := by
  by_cases hx : x.val < m
  · have hval1 : (multiStarCenterPermFun K m hm hK hdvd σ x).val = (σ ⟨x.val, hx⟩).val :=
      multiStarCenterPermFun_val_of_lt hm hK hdvd σ hx
    have hlt1 : (multiStarCenterPermFun K m hm hK hdvd σ x).val < m := by
      rw [hval1]; exact Fin.isLt _
    ext
    rw [multiStarCenterPermFun_val_of_lt hm hK hdvd σ.symm hlt1]
    have hfin : (⟨(multiStarCenterPermFun K m hm hK hdvd σ x).val, hlt1⟩ : Fin m) =
        σ ⟨x.val, hx⟩ := Fin.ext hval1
    rw [hfin, Equiv.symm_apply_apply]
  · have hx_le : m ≤ x.val := not_lt.mp hx
    have hval1 : (multiStarCenterPermFun K m hm hK hdvd σ x).val =
        m + (m * ((x.val - m) / m) + (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val) :=
      multiStarCenterPermFun_val_of_le hm hK hdvd σ hx_le
    have hle1 : m ≤ (multiStarCenterPermFun K m hm hK hdvd σ x).val := by
      rw [hval1]; exact Nat.le_add_right m _
    ext
    rw [multiStarCenterPermFun_val_of_le hm hK hdvd σ.symm hle1]
    have hsub : (multiStarCenterPermFun K m hm hK hdvd σ x).val - m =
        m * ((x.val - m) / m) + (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val := by
      rw [hval1, Nat.add_sub_cancel_left]
    have hr : (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val < m := Fin.isLt _
    have hdiv : ((multiStarCenterPermFun K m hm hK hdvd σ x).val - m) / m = (x.val - m) / m := by
      rw [hsub, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
    have hmod : ((multiStarCenterPermFun K m hm hK hdvd σ x).val - m) % m =
        (σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩).val := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hfin :
        (⟨((multiStarCenterPermFun K m hm hK hdvd σ x).val - m) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          σ ⟨(x.val - m) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
    rw [hdiv, hfin, Equiv.symm_apply_apply]
    simp only [Nat.div_add_mod]
    exact Nat.add_sub_of_le hx_le

private lemma multiStarCenterPermFun_lt_iff {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    (σ : Equiv.Perm (Fin m)) (x : Fin K) :
    (multiStarCenterPermFun K m hm hK hdvd σ x).val < m ↔ x.val < m := by
  by_cases hx : x.val < m
  · rw [multiStarCenterPermFun_val_of_lt hm hK hdvd σ hx]
    exact iff_of_true (Fin.isLt _) hx
  · have hx_le : m ≤ x.val := not_lt.mp hx
    rw [multiStarCenterPermFun_val_of_le hm hK hdvd σ hx_le]
    exact iff_of_false (not_lt.mpr (Nat.le_add_right m _)) hx

private lemma multiStarCenterPermFun_center {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    (σ : Equiv.Perm (Fin m)) {v : Fin K} (hv : m ≤ v.val) :
    multiStarCenter K m (multiStarCenterPermFun K m hm hK hdvd σ v) =
      multiStarCenterPermFun K m hm hK hdvd σ (multiStarCenter K m v) := by
  have hctr : (multiStarCenter K m v).val < m := by
    rw [multiStarCenter_val hm hK]
    exact Nat.mod_lt _ hm
  ext
  rw [multiStarCenter_val hm hK, multiStarCenterPermFun_val_of_le hm hK hdvd σ hv,
    multiStarCenterPermFun_val_of_lt hm hK hdvd σ hctr, Nat.add_sub_cancel_left]
  have hr : (σ ⟨(v.val - m) % m, Nat.mod_lt _ hm⟩).val < m := Fin.isLt _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hfin : (⟨(v.val - m) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(multiStarCenter K m v).val, hctr⟩ :=
    Fin.ext (multiStarCenter_val hm hK v).symm
  rw [hfin]

/-- Any permutation `σ : Equiv.Perm (Fin m)` of the `m` centers lifts to an explicit graph
automorphism `multiStarGraph K m ≃g multiStarGraph K m` permuting the attached peripheral stars
in lockstep (assuming `1 ≤ m ≤ K` and `m ∣ K - m`). -/
def multiStarCenterPermIso {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    (σ : Equiv.Perm (Fin m)) : multiStarGraph K m ≃g multiStarGraph K m where
  toFun := multiStarCenterPermFun K m hm hK hdvd σ
  invFun := multiStarCenterPermFun K m hm hK hdvd σ.symm
  left_inv x := by exact multiStarCenterPermFun_left_inv hm hK hdvd σ x
  right_inv x := by
    simpa only [Equiv.symm_symm] using multiStarCenterPermFun_left_inv hm hK hdvd σ.symm x
  map_rel_iff' := by
    intro u v
    let e : Fin K ≃ Fin K :=
      { toFun := multiStarCenterPermFun K m hm hK hdvd σ
        invFun := multiStarCenterPermFun K m hm hK hdvd σ.symm
        left_inv := multiStarCenterPermFun_left_inv hm hK hdvd σ
        right_inv := fun x ↦ by
          simpa only [Equiv.symm_symm] using multiStarCenterPermFun_left_inv hm hK hdvd σ.symm x }
    have hctr_e : ∀ {x : Fin K}, m ≤ x.val →
        multiStarCenter K m (e x) = e (multiStarCenter K m x) :=
      fun hx ↦ multiStarCenterPermFun_center hm hK hdvd σ hx
    change (multiStarGraph K m).Adj (e u) (e v) ↔ (multiStarGraph K m).Adj u v
    simp only [multiStarGraph_adj, hm, hK, true_and, e.injective.ne_iff]
    have hu_lt : (e u).val < m ↔ u.val < m := multiStarCenterPermFun_lt_iff hm hK hdvd σ u
    have hv_lt : (e v).val < m ↔ v.val < m := multiStarCenterPermFun_lt_iff hm hK hdvd σ v
    have hu_le : m ≤ (e u).val ↔ m ≤ u.val := by rw [← not_lt, ← not_lt, hu_lt]
    have hv_le : m ≤ (e v).val ↔ m ≤ v.val := by rw [← not_lt, ← not_lt, hv_lt]
    constructor
    · rintro (⟨hne, hu', hv'⟩ | ⟨hu', hv', heq⟩ | ⟨hu', hv', heq⟩)
      · exact Or.inl ⟨hne, hu_lt.mp hu', hv_lt.mp hv'⟩
      · have hvm : m ≤ v.val := hv_le.mp hv'
        rw [hctr_e hvm] at heq
        exact Or.inr (Or.inl ⟨hu_lt.mp hu', hvm, e.injective heq⟩)
      · have hum : m ≤ u.val := hu_le.mp hu'
        rw [hctr_e hum] at heq
        exact Or.inr (Or.inr ⟨hum, hv_lt.mp hv', e.injective heq⟩)
    · rintro (⟨hne, hu', hv'⟩ | ⟨hu', hv', heq⟩ | ⟨hu', hv', heq⟩)
      · exact Or.inl ⟨hne, hu_lt.mpr hu', hv_lt.mpr hv'⟩
      · refine Or.inr (Or.inl ⟨hu_lt.mpr hu', hv_le.mpr hv', ?_⟩)
        rw [hctr_e hv', heq]
      · refine Or.inr (Or.inr ⟨hu_le.mpr hu', hv_lt.mpr hv', ?_⟩)
        rw [hctr_e hu', heq]

/-- Evaluation of `SimpleGraph.multiStarCenterPermIso` on a center vertex `u` (`u.val < m`). -/
@[simp] theorem multiStarCenterPermIso_apply_of_lt {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) (σ : Equiv.Perm (Fin m)) {u : Fin K} (hu : u.val < m) :
    (multiStarCenterPermIso hm hK hdvd σ u).val = (σ ⟨u.val, hu⟩).val :=
  multiStarCenterPermFun_val_of_lt hm hK hdvd σ hu

/-- Evaluation of `SimpleGraph.multiStarCenterPermIso` on a peripheral vertex `v` (`m ≤ v.val`). -/
@[simp] theorem multiStarCenterPermIso_apply_of_le {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) (σ : Equiv.Perm (Fin m)) {v : Fin K} (hv : m ≤ v.val) :
    (multiStarCenterPermIso hm hK hdvd σ v).val =
      m + (m * ((v.val - m) / m) + (σ ⟨(v.val - m) % m, Nat.mod_lt _ hm⟩).val) :=
  multiStarCenterPermFun_val_of_le hm hK hdvd σ hv

/-- Swapping two peripheral vertices `v₁, v₂ ∈ peripheralFinset K m` attached to the same center
yields an explicit automorphism of `multiStarGraph K m`. -/
def multiStarPeripheralSwapIso {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) {v₁ v₂ : Fin K}
    (hv₁ : v₁ ∈ peripheralFinset K m) (hv₂ : v₂ ∈ peripheralFinset K m)
    (hctr : multiStarCenter K m v₁ = multiStarCenter K m v₂) :
    multiStarGraph K m ≃g multiStarGraph K m where
  toEquiv := Equiv.swap v₁ v₂
  map_rel_iff' := by
    intro u v
    have hm₁ : m ≤ v₁.val := mem_peripheralFinset_iff.mp hv₁
    have hm₂ : m ≤ v₂.val := mem_peripheralFinset_iff.mp hv₂
    have hlt_iff : ∀ x : Fin K, (Equiv.swap v₁ v₂ x).val < m ↔ x.val < m := by
      intro x
      by_cases hx1 : x = v₁
      · subst hx1
        simp only [Equiv.swap_apply_left]
        exact iff_of_false (not_lt.mpr hm₂) (not_lt.mpr hm₁)
      · by_cases hx2 : x = v₂
        · subst hx2
          simp only [Equiv.swap_apply_right]
          exact iff_of_false (not_lt.mpr hm₁) (not_lt.mpr hm₂)
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    have hctr_swap : ∀ x : Fin K,
        multiStarCenter K m (Equiv.swap v₁ v₂ x) = multiStarCenter K m x := by
      intro x
      by_cases hx1 : x = v₁
      · subst hx1; simp [hctr]
      · by_cases hx2 : x = v₂
        · subst hx2; simp [hctr]
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    have hfix_lt : ∀ x : Fin K, x.val < m → Equiv.swap v₁ v₂ x = x := by
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ absurd (h ▸ hx) (not_lt.mpr hm₁))
        (fun h ↦ absurd (h ▸ hx) (not_lt.mpr hm₂))
    simp only [multiStarGraph_adj, hm, hK, true_and, (Equiv.swap v₁ v₂).injective.ne_iff]
    constructor
    · rintro (⟨hne, hu', hv'⟩ | ⟨hu', hv', heq⟩ | ⟨hu', hv', heq⟩)
      · exact Or.inl ⟨hne, (hlt_iff u).mp hu', (hlt_iff v).mp hv'⟩
      · have hu'' : u.val < m := (hlt_iff u).mp hu'
        have hv'' : m ≤ v.val := not_lt.mp (fun h ↦ not_lt.mpr hv' ((hlt_iff v).mpr h))
        rw [hfix_lt u hu'', hctr_swap v] at heq
        exact Or.inr (Or.inl ⟨hu'', hv'', heq⟩)
      · have hu'' : m ≤ u.val := not_lt.mp (fun h ↦ not_lt.mpr hu' ((hlt_iff u).mpr h))
        have hv'' : v.val < m := (hlt_iff v).mp hv'
        rw [hfix_lt v hv'', hctr_swap u] at heq
        exact Or.inr (Or.inr ⟨hu'', hv'', heq⟩)
    · rintro (⟨hne, hu', hv'⟩ | ⟨hu', hv', heq⟩ | ⟨hu', hv', heq⟩)
      · exact Or.inl ⟨hne, (hlt_iff u).mpr hu', (hlt_iff v).mpr hv'⟩
      · have hv'' : m ≤ (Equiv.swap v₁ v₂ v).val :=
          not_lt.mp (fun h ↦ not_lt.mpr hv' ((hlt_iff v).mp h))
        refine Or.inr (Or.inl ⟨(hlt_iff u).mpr hu', hv'', ?_⟩)
        rw [hfix_lt u hu', hctr_swap v, heq]
      · have hu'' : m ≤ (Equiv.swap v₁ v₂ u).val :=
          not_lt.mp (fun h ↦ not_lt.mpr hu' ((hlt_iff u).mp h))
        refine Or.inr (Or.inr ⟨hu'', (hlt_iff v).mpr hv', ?_⟩)
        rw [hfix_lt v hv', hctr_swap u, heq]

/-- Evaluation of `SimpleGraph.multiStarPeripheralSwapIso`. -/
@[simp] theorem multiStarPeripheralSwapIso_apply {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {v₁ v₂ : Fin K} (hv₁ : v₁ ∈ peripheralFinset K m) (hv₂ : v₂ ∈ peripheralFinset K m)
    (hctr : multiStarCenter K m v₁ = multiStarCenter K m v₂) (x : Fin K) :
    multiStarPeripheralSwapIso hm hK hv₁ hv₂ hctr x = Equiv.swap v₁ v₂ x := rfl

/-- Any two center vertices of `multiStarGraph K m` are related by a graph automorphism when
`1 ≤ m ≤ K` and `m ∣ K - m`. -/
theorem exists_iso_multiStarGraph_of_mem_centerFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) {u₁ u₂ : Fin K} (hu₁ : u₁ ∈ centerFinset K m)
    (hu₂ : u₂ ∈ centerFinset K m) :
    ∃ e : multiStarGraph K m ≃g multiStarGraph K m, e u₁ = u₂ := by
  have h1 : u₁.val < m := mem_centerFinset_iff.mp hu₁
  have h2 : u₂.val < m := mem_centerFinset_iff.mp hu₂
  refine ⟨multiStarCenterPermIso hm hK hdvd (Equiv.swap ⟨u₁.val, h1⟩ ⟨u₂.val, h2⟩), Fin.ext ?_⟩
  rw [multiStarCenterPermIso_apply_of_lt hm hK hdvd _ h1, Equiv.swap_apply_left]

/-- Any two peripheral vertices of `multiStarGraph K m` are related by a graph automorphism when
`1 ≤ m ≤ K` and `m ∣ K - m`. -/
theorem exists_iso_multiStarGraph_of_mem_peripheralFinset {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) {v₁ v₂ : Fin K} (hv₁ : v₁ ∈ peripheralFinset K m)
    (hv₂ : v₂ ∈ peripheralFinset K m) :
    ∃ e : multiStarGraph K m ≃g multiStarGraph K m, e v₁ = v₂ := by
  let c₁ : Fin K := multiStarCenter K m v₁
  let c₂ : Fin K := multiStarCenter K m v₂
  have hc₁ : c₁.val < m := mem_centerFinset_iff.mp (multiStarCenter_mem_centerFinset hm hK v₁)
  have hc₂ : c₂.val < m := mem_centerFinset_iff.mp (multiStarCenter_mem_centerFinset hm hK v₂)
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨c₁.val, hc₁⟩ ⟨c₂.val, hc₂⟩
  let e₁ : multiStarGraph K m ≃g multiStarGraph K m := multiStarCenterPermIso hm hK hdvd σ
  let v₁' : Fin K := e₁ v₁
  have hv₁_le : m ≤ v₁.val := mem_peripheralFinset_iff.mp hv₁
  have hv₁' : v₁' ∈ peripheralFinset K m := by
    rw [mem_peripheralFinset_iff]
    change m ≤ (multiStarCenterPermIso hm hK hdvd σ v₁).val
    rw [multiStarCenterPermIso_apply_of_le hm hK hdvd σ hv₁_le]
    exact Nat.le_add_right m _
  have hctr : multiStarCenter K m v₁' = multiStarCenter K m v₂ := by
    ext
    rw [multiStarCenter_val hm hK]
    change ((multiStarCenterPermIso hm hK hdvd σ v₁).val - m) % m = (multiStarCenter K m v₂).val
    rw [multiStarCenterPermIso_apply_of_le hm hK hdvd σ hv₁_le, Nat.add_sub_cancel_left]
    have hr : (σ ⟨(v₁.val - m) % m, Nat.mod_lt _ hm⟩).val < m := Fin.isLt _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hidx : (⟨(v₁.val - m) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨c₁.val, hc₁⟩ := by
      ext; exact (multiStarCenter_val hm hK v₁).symm
    rw [hidx]
    simp [σ, c₂]
  let e₂ : multiStarGraph K m ≃g multiStarGraph K m :=
    multiStarPeripheralSwapIso hm hK hv₁' hv₂ hctr
  refine ⟨e₂.comp e₁, ?_⟩
  simp [v₁', e₂]

end MultiStarAutomorphisms

/-! ### 6. Multi-Star Neighborhood Linear Program Upper Bound -/

section MultiStarLP

/-- Aggregated peripheral inequality for the multi-star neighborhood linear program:
`(∑ v ∈ peripheralFinset K m, x v) + p * ((K - m : ℝ) / m) * (∑ u ∈ centerFinset K m, x u) ≤
∑ v ∈ peripheralFinset K m, η v`. -/
theorem sum_peripheralFinset_add_mul_sum_centerFinset_le {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    (hdvd : m ∣ K - m) {p : ℝ} {x η : Fin K → ℝ}
    (hη : ∀ k : Fin K, x k + p * ∑ j ∈ (multiStarGraph K m).neighborFinset k, x j ≤ η k) :
    (∑ v ∈ peripheralFinset K m, x v) +
        p * (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * (∑ u ∈ centerFinset K m, x u) ≤
      ∑ v ∈ peripheralFinset K m, η v := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := Finset.sum_le_sum fun v (hv : v ∈ peripheralFinset K m) ↦ hη v
  have hnb : ∀ v ∈ peripheralFinset K m,
      ∑ j ∈ (multiStarGraph K m).neighborFinset v, x j = x (multiStarCenter K m v) := fun v hv ↦ by
    rw [neighborFinset_multiStarGraph_of_mem_peripheralFinset hm hK hv, Finset.sum_singleton]
  have hfib : ∑ v ∈ peripheralFinset K m, x (multiStarCenter K m v) =
      (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * (∑ u ∈ centerFinset K m, x u) := by
    rw [sum_peripheralFinset_eq_sum_centerFinset hm hK]
    have hfib_u : ∀ u ∈ centerFinset K m,
        ∑ v ∈ periphNeighborsOfCenter K m u, x (multiStarCenter K m v) =
          (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * x u := fun u hu ↦ by
      have hconst : ∀ v ∈ periphNeighborsOfCenter K m u, x (multiStarCenter K m v) = x u :=
        fun v hv ↦ by rw [(mem_periphNeighborsOfCenter_iff.mp hv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_periphNeighborsOfCenter hm hK hdvd hu, nsmul_eq_mul, Nat.cast_div hdvd hm_ne,
        Nat.cast_sub hK]
    rw [Finset.sum_congr rfl hfib_u, ← Finset.mul_sum]
  calc
    (∑ v ∈ peripheralFinset K m, x v) +
        p * (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * (∑ u ∈ centerFinset K m, x u)
      = (∑ v ∈ peripheralFinset K m, x v) +
          p * ∑ v ∈ peripheralFinset K m, x (multiStarCenter K m v) := by rw [hfib]; ring
    _ = ∑ v ∈ peripheralFinset K m,
          (x v + p * ∑ j ∈ (multiStarGraph K m).neighborFinset v, x j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [hnb v hv]
    _ ≤ ∑ v ∈ peripheralFinset K m, η v := hsum

/-- Aggregated center inequality for the multi-star neighborhood linear program:
`(1 + p * ((m : ℝ) - 1)) * (∑ u ∈ centerFinset K m, x u) + p * (∑ v ∈ peripheralFinset K m, x v) ≤
∑ u ∈ centerFinset K m, η u`. -/
theorem mul_sum_centerFinset_add_mul_sum_peripheralFinset_le {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K)
    {p : ℝ} {x η : Fin K → ℝ}
    (hη : ∀ k : Fin K, x k + p * ∑ j ∈ (multiStarGraph K m).neighborFinset k, x j ≤ η k) :
    (1 + p * ((m : ℝ) - 1)) * (∑ u ∈ centerFinset K m, x u) +
        p * (∑ v ∈ peripheralFinset K m, x v) ≤
      ∑ u ∈ centerFinset K m, η u := by
  have hsum := Finset.sum_le_sum fun u (hu : u ∈ centerFinset K m) ↦ hη u
  have hnb : ∑ u ∈ centerFinset K m, ∑ j ∈ (multiStarGraph K m).neighborFinset u, x j =
      ((m : ℝ) - 1) * (∑ u ∈ centerFinset K m, x u) + ∑ v ∈ peripheralFinset K m, x v := by
    have hsplit : ∀ u ∈ centerFinset K m,
        ∑ j ∈ (multiStarGraph K m).neighborFinset u, x j =
          ((∑ w ∈ centerFinset K m, x w) - x u) + ∑ v ∈ periphNeighborsOfCenter K m u, x v := by
      intro u hu
      have hdisj : Disjoint ((centerFinset K m).erase u) (periphNeighborsOfCenter K m u) :=
        (disjoint_centerFinset_periphNeighborsOfCenter K m u).mono_left (Finset.erase_subset u _)
      rw [neighborFinset_multiStarGraph_of_mem_centerFinset hm hK hu, Finset.sum_union hdisj,
        Finset.sum_erase_eq_sub hu]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, card_centerFinset hK, nsmul_eq_mul,
      ← sum_peripheralFinset_eq_sum_centerFinset hm hK]
    ring
  calc
    (1 + p * ((m : ℝ) - 1)) * (∑ u ∈ centerFinset K m, x u) +
        p * (∑ v ∈ peripheralFinset K m, x v)
      = (∑ u ∈ centerFinset K m, x u) +
          p * (((m : ℝ) - 1) * (∑ u ∈ centerFinset K m, x u) +
            ∑ v ∈ peripheralFinset K m, x v) := by ring
    _ = ∑ u ∈ centerFinset K m,
          (x u + p * ∑ j ∈ (multiStarGraph K m).neighborFinset u, x j) := by
        rw [← hnb, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ u ∈ centerFinset K m, η u := hsum

/-- General heterogeneous linear-program upper bound on `∑ k : Fin K, x k` over a symmetric
multi-star graph `multiStarGraph K m` (`1 ≤ m ≤ K`, `m ∣ K - m`) under neighborhood constraints
`x k + p * ∑ j ∈ (multiStarGraph K m).neighborFinset k, x j ≤ η k` with `0 ≤ p` and `0 ≤ x k`. -/
theorem sum_le_multiStar_lp_bound {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    {p : ℝ} (hp : 0 ≤ p) {x η : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hη : ∀ k : Fin K, x k + p * ∑ j ∈ (multiStarGraph K m).neighborFinset k, x j ≤ η k) :
    ∑ k : Fin K, x k ≤
      (∑ v ∈ peripheralFinset K m, η v) +
        (1 / (1 + p * ((m : ℝ) - 1))) * max (1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ))) 0 *
          (∑ u ∈ centerFinset K m, η u) := by
  have hP_ineq := sum_peripheralFinset_add_mul_sum_centerFinset_le hm hK hdvd hη
  have hC_ineq := mul_sum_centerFinset_add_mul_sum_peripheralFinset_le hm hK hη
  have hS_C_nonneg : 0 ≤ ∑ u ∈ centerFinset K m, x u := Finset.sum_nonneg fun u _ ↦ hx u
  have hS_P_nonneg : 0 ≤ ∑ v ∈ peripheralFinset K m, x v := Finset.sum_nonneg fun v _ ↦ hx v
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hD₀ : 0 < 1 + p * ((m : ℝ) - 1) := by linarith [mul_nonneg hp hm1_nonneg]
  rw [sum_univ_eq_sum_centerFinset_add_sum_peripheralFinset (m := m)]
  by_cases hq : 1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ)) ≤ 0
  · rw [max_eq_right hq, mul_zero, zero_mul, add_zero]
    have hmul : ∑ u ∈ centerFinset K m, x u ≤
        p * (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * (∑ u ∈ centerFinset K m, x u) :=
      le_mul_of_one_le_left hS_C_nonneg (by linarith)
    linarith
  · push Not at hq
    rw [max_eq_left hq.le]
    let c : ℝ := (1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ))) / (1 + p * ((m : ℝ) - 1))
    have hc : 0 ≤ c := div_nonneg hq.le hD₀.le
    have hC_scaled := mul_le_mul_of_nonneg_left hC_ineq hc
    have hcD : c * (1 + p * ((m : ℝ) - 1)) = 1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ)) := by
      dsimp [c]
      exact div_mul_cancel₀ _ hD₀.ne'
    have hcomb : (∑ u ∈ centerFinset K m, x u) + (1 + c * p) * (∑ v ∈ peripheralFinset K m, x v) ≤
        (∑ v ∈ peripheralFinset K m, η v) + c * (∑ u ∈ centerFinset K m, η u) := by
      calc
        (∑ u ∈ centerFinset K m, x u) + (1 + c * p) * (∑ v ∈ peripheralFinset K m, x v)
          = ((∑ v ∈ peripheralFinset K m, x v) +
              p * (((K : ℝ) - (m : ℝ)) / (m : ℝ)) * (∑ u ∈ centerFinset K m, x u)) +
              (c * ((1 + p * ((m : ℝ) - 1)) * (∑ u ∈ centerFinset K m, x u) +
                p * (∑ v ∈ peripheralFinset K m, x v))) := by
            linear_combination -(∑ u ∈ centerFinset K m, x u) * hcD
        _ ≤ (∑ v ∈ peripheralFinset K m, η v) + c * (∑ u ∈ centerFinset K m, η u) :=
            add_le_add hP_ineq hC_scaled
    have hdrop : ∑ v ∈ peripheralFinset K m, x v ≤
        (1 + c * p) * (∑ v ∈ peripheralFinset K m, x v) :=
      le_mul_of_one_le_left hS_P_nonneg (by linarith [mul_nonneg hc hp])
    have hc_eq : c * (∑ u ∈ centerFinset K m, η u) =
        (1 / (1 + p * ((m : ℝ) - 1))) * (1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ))) *
          (∑ u ∈ centerFinset K m, η u) := by
      dsimp [c]
      ring
    linarith [hcomb, hdrop, hc_eq]

/-- Uniform specialization of `SimpleGraph.sum_le_multiStar_lp_bound` when peripheral budgets equal
`η₀` and center budgets equal `(1 + α) * η₀`. -/
theorem sum_le_multiStar_lp_bound_uniform {K m : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) (hdvd : m ∣ K - m)
    {p η₀ α : ℝ} (hp : 0 ≤ p) {x η : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hη : ∀ k : Fin K, x k + p * ∑ j ∈ (multiStarGraph K m).neighborFinset k, x j ≤ η k)
    (hη_periph : ∀ v ∈ peripheralFinset K m, η v = η₀)
    (hη_center : ∀ u ∈ centerFinset K m, η u = (1 + α) * η₀) :
    ∑ k : Fin K, x k ≤
      ((K : ℝ) - (m : ℝ)) * η₀ +
        ((m : ℝ) / (1 + p * ((m : ℝ) - 1))) *
          max (1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ))) 0 * (1 + α) * η₀ := by
  have hP : ∑ v ∈ peripheralFinset K m, η v = ((K : ℝ) - (m : ℝ)) * η₀ := by
    rw [Finset.sum_congr rfl hη_periph, Finset.sum_const, card_peripheralFinset, nsmul_eq_mul,
      Nat.cast_sub hK]
  have hC : ∑ u ∈ centerFinset K m, η u = (m : ℝ) * ((1 + α) * η₀) := by
    rw [Finset.sum_congr rfl hη_center, Finset.sum_const, card_centerFinset hK, nsmul_eq_mul]
  have hbound := sum_le_multiStar_lp_bound hm hK hdvd hp hx hη
  rw [hP, hC] at hbound
  linarith [show (1 / (1 + p * ((m : ℝ) - 1))) *
      max (1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ))) 0 * ((m : ℝ) * ((1 + α) * η₀)) =
      ((m : ℝ) / (1 + p * ((m : ℝ) - 1))) *
        max (1 - p * (((K : ℝ) - (m : ℝ)) / (m : ℝ))) 0 * (1 + α) * η₀ by ring]

end MultiStarLP

/-! ### 7. Nontrivial Concrete Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete irregularity witness on `Fin 3`: the 3-vertex star `multiStarGraph 3 1` ($K_{1,2}$)
is not regular of any degree. -/
theorem not_exists_isRegularOfDegree_multiStarGraph_three_one :
    ¬ ∃ d, (multiStarGraph 3 1).IsRegularOfDegree d :=
  not_exists_isRegularOfDegree_multiStarGraph (K := 3) (m := 1) le_rfl (by omega) (by omega)
    (one_dvd _)

/-- Concrete regularity witness on `Fin 3`: `multiStarGraph 3 3 = ⊤` is `2`-regular. -/
theorem isRegularOfDegree_multiStarGraph_three_three :
    (multiStarGraph 3 3).IsRegularOfDegree 2 :=
  isRegularOfDegree_multiStarGraph_self 3

/-- Concrete Friendship-paradox separation on `multiStarGraph 3 1` ($K_{1,2}$): at center vertex
`0`, the average neighbor degree `1` is strictly smaller than the vertex degree `2`. -/
theorem neighborAvgDegree_lt_degree_multiStarGraph_three_one_zero :
    (multiStarGraph 3 1).neighborAvgDegree 0 < ((multiStarGraph 3 1).degree 0 : ℝ) := by
  have h0 : (0 : Fin 3) ∈ centerFinset 3 1 := mem_centerFinset_iff.mpr (by decide)
  rw [neighborAvgDegree_multiStarGraph_of_mem_centerFinset (K := 3) (m := 1) le_rfl (by omega)
      (one_dvd _) h0,
    coe_degree_multiStarGraph_of_mem_centerFinset (K := 3) (m := 1) le_rfl (by omega) (one_dvd _)
      h0,
    multiStarCenterNeighborAvgDegree_one (by omega), multiStarCenterDegree_one]
  norm_num

/-- Non-vacuity witness for regularity on a nontrivial vertex type (`Fin 3`). -/
theorem exists_nontrivial_regular_multiStarGraph :
    ∃ (K m d : ℕ), Nontrivial (Fin K) ∧ (multiStarGraph K m).IsRegularOfDegree d :=
  ⟨3, 3, 2, inferInstance, isRegularOfDegree_multiStarGraph_three_three⟩

/-- Non-tautology witness for irregularity on a nontrivial vertex type (`Fin 3`). -/
theorem exists_nontrivial_irregular_multiStarGraph :
    ∃ (K m : ℕ), Nontrivial (Fin K) ∧ ¬ ∃ d, (multiStarGraph K m).IsRegularOfDegree d :=
  ⟨3, 1, inferInstance, not_exists_isRegularOfDegree_multiStarGraph_three_one⟩

end Witnesses

end SimpleGraph
