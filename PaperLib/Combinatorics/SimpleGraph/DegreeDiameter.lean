/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Degree/Diameter Problem and the Moore Diameter Upper Bound

This module develops the general **Moore diameter upper bound** and the **degree/diameter extremal
function** $N(\Delta, D)$ on canonical `SimpleGraph` carriers under standard Lean axioms.

In any locally finite simple graph `G : SimpleGraph V` of maximum vertex degree at most `Δ`, the
metric sphere `G.metricSphere x k` of radius `k ≥ 1` has at most `Δ * (Δ - 1) ^ (k - 1)` vertices,
and the closed metric ball `G.metricBall x D` of radius `D` has at most
`SimpleGraph.mooreBoundOdd Δ D` vertices. Consequently, every finite connected simple graph of
maximum degree at most `Δ` and diameter at most `D` has at most `mooreBoundOdd Δ D` vertices.

We establish closed-form geometric-series formulas for `mooreBoundOdd Δ D` across all degree
regimes (`Δ = 0`, `Δ = 1`, `Δ = 2`, and `Δ ≥ 3`), define the achievable order set
`SimpleGraph.degreeDiameterOrderSet Δ D` and the extremal order
`SimpleGraph.degreeDiameterMaxOrder Δ D` ($N(\Delta, D)$), prove universe-polymorphic transfer
from arbitrary finite vertex types `V : Type*` to `Fin (Fintype.card V)`, and establish exact
sharpness benchmarks at $\Delta = 0$, $D = 0$, $D = 1$ (attained by $K_{\Delta + 1}$), and
$(\Delta, D) = (2, 2)$ (attained by the $5$-cycle $C_5$, a Moore graph of diameter $2$).

## Main declarations

- **Metric sphere & ball layer bounds**:
  `SimpleGraph.metricSphere_one`, `SimpleGraph.ncard_metricSphere_one_eq_degree`,
  `SimpleGraph.ncard_metricSphere_one_le`, `SimpleGraph.ncard_metricSphere_succ_le`,
  `SimpleGraph.ncard_metricSphere_le_mul_pow`,
  `SimpleGraph.metricBall_succ_eq_union_metricSphere`,
  `SimpleGraph.disjoint_metricBall_metricSphere_succ`, `SimpleGraph.ncard_metricBall_succ`,
  `SimpleGraph.ncard_metricBall_le_mooreBoundOdd`.
- **Moore diameter upper bound on finite graphs**:
  `SimpleGraph.card_le_mooreBoundOdd_of_ediam_le`,
  `SimpleGraph.card_le_mooreBoundOdd_of_diam_le`,
  `SimpleGraph.card_le_mooreBoundOdd_of_isRegularOfDegree`.
- **Closed-form geometric-series formulas & evaluations**:
  `SimpleGraph.mooreBoundOdd_one_left`, `SimpleGraph.mooreBoundOdd_two_left`,
  `SimpleGraph.mooreBoundOdd_mul_sub_two`, `SimpleGraph.dvd_mul_pow_sub_two`,
  `SimpleGraph.mooreBoundOdd_eq_div`, `SimpleGraph.mooreBoundOdd_two_two`,
  `SimpleGraph.mooreBoundOdd_twelve_four`, `SimpleGraph.mooreBoundOdd_sixteen_four`,
  `SimpleGraph.mooreBoundOdd_twelve_five`, `SimpleGraph.mooreBoundOdd_sixteen_five`.
- **Degree/diameter extremal function $N(\Delta, D)$**:
  `SimpleGraph.degreeDiameterOrderSet`, `SimpleGraph.degreeDiameterMaxOrder`,
  `SimpleGraph.one_mem_degreeDiameterOrderSet`, `SimpleGraph.degreeDiameterOrderSet_nonempty`,
  `SimpleGraph.bddAbove_degreeDiameterOrderSet`, `SimpleGraph.degreeDiameterMaxOrder_mem`,
  `SimpleGraph.degreeDiameterMaxOrder_le_mooreBoundOdd`,
  `SimpleGraph.card_mem_degreeDiameterOrderSet`, `SimpleGraph.card_le_degreeDiameterMaxOrder`,
  `SimpleGraph.card_le_degreeDiameterMaxOrder_of_isRegularOfDegree`.
- **Exact small-parameter benchmarks**:
  `SimpleGraph.degreeDiameterMaxOrder_eq_one_of_zero_left`,
  `SimpleGraph.degreeDiameterMaxOrder_eq_one_of_zero_right`,
  `SimpleGraph.degreeDiameterMaxOrder_eq_add_one_of_diam_one`,
  `SimpleGraph.degreeDiameterMaxOrder_two_two`.

## Source correspondence

- A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
  Develop. 4 (1960), 497–504.
- M. Miller and J. Širáň, *Moore graphs and beyond: A survey of the degree/diameter problem*,
  Electron. J. Combin., Dynamic Survey DS14 (2013).
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer (1998).

## References

* Ryosuke Mizuno, *New lower bounds for the degree/diameter problem via interaction with a
  browser-accessible LLM*, arXiv:2606.15860 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Metric Sphere and Ball Layer Bounds -/

section MetricSphereBounds

variable {V : Type*}

/-- The combinatorial metric sphere of radius `1` around `x` is the neighbor set of `x`. -/
theorem metricSphere_one (G : SimpleGraph V) (x : V) :
    G.metricSphere x 1 = G.neighborSet x := by
  ext y
  simp [mem_metricSphere_iff, mem_neighborSet, edist_eq_one_iff_adj]

/-- In a locally finite simple graph, the cardinality of the unit metric sphere around `x` equals
the degree of `x`. -/
theorem ncard_metricSphere_one_eq_degree (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    (G.metricSphere x 1).ncard = G.degree x := by
  rw [metricSphere_one, ← G.coe_neighborFinset x, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree]

/-- In a locally finite simple graph of maximum degree at most `Δ`, every unit metric sphere has
cardinality at most `Δ`. -/
theorem ncard_metricSphere_one_le (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (x : V) :
    (G.metricSphere x 1).ncard ≤ Δ := by
  rw [ncard_metricSphere_one_eq_degree]
  exact hΔ x

/-- Step recurrence bound for metric spheres: for `k ≥ 1` in a locally finite simple graph of
maximum degree at most `Δ`, every vertex at distance `k + 1` from `x` is adjacent to a predecessor
at distance `k` from `x` via one of at most `Δ - 1` forward edges (excluding an incoming edge from
distance at most `k - 1`), so `(G.metricSphere x (k + 1)).ncard ≤ (Δ - 1) *
(G.metricSphere x k).ncard`. -/
theorem ncard_metricSphere_succ_le (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (x : V) {k : ℕ} (hk : 1 ≤ k) :
    (G.metricSphere x (k + 1)).ncard ≤ (Δ - 1) * (G.metricSphere x k).ncard := by
  classical
  let Sk : Finset V := (G.finite_metricSphere x k).toFinset
  let Sk1 : Finset V := (G.finite_metricSphere x (k + 1)).toFinset
  have hcard_k : (G.metricSphere x k).ncard = Sk.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard_k1 : (G.metricSphere x (k + 1)).ncard = Sk1.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hex_walk : ∀ y ∈ Sk, ∃ p : G.Walk x y, p.length = k := fun y hy ↦ by
    have hed : G.edist x y = k :=
      mem_metricSphere_iff.mp ((G.finite_metricSphere x k).mem_toFinset.mp hy)
    exact exists_walk_of_edist_eq_coe hed
  let fwd : V → Finset V := fun y ↦
    if hy : y ∈ Sk then
      (G.neighborFinset y).erase (Classical.choose (hex_walk y hy)).penultimate
    else ∅
  have hsub : Sk1 ⊆ Sk.biUnion fwd := by
    intro z hz
    have hedz : G.edist x z = (k + 1 : ℕ) :=
      mem_metricSphere_iff.mp ((G.finite_metricSphere x (k + 1)).mem_toFinset.mp hz)
    obtain ⟨q, hql⟩ := exists_walk_of_edist_eq_coe hedz
    have hnq : ¬ q.Nil := fun hn ↦ by
      have hz0 := Walk.Nil.length_eq_zero hn
      omega
    set y := q.penultimate
    have hadj_yz : G.Adj y z := q.adj_penultimate hnq
    have hed_xy_le : G.edist x y ≤ (k : ℕ) := by
      have hdl : q.dropLast.length = k := by
        have h := Walk.length_dropLast q
        omega
      exact q.dropLast.edist_le.trans (by rw [hdl])
    have hed_xy_ne_top : G.edist x y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed_xy_le
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hed_xy_ne_top
    have hm_le : m ≤ k := Nat.cast_le.mp (hm ▸ hed_xy_le)
    have hm_ge : k + 1 ≤ m + 1 := by
      have htri : G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
      rw [hedz, ← hm, edist_eq_one_iff_adj.mpr hadj_yz] at htri
      exact_mod_cast htri
    have hmk : m = k := by omega
    have hed_xy : G.edist x y = k := by rw [← hm, hmk]
    have hy : y ∈ Sk :=
      (G.finite_metricSphere x k).mem_toFinset.mpr (mem_metricSphere_iff.mpr hed_xy)
    refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
    simp only [fwd, hy, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset]
    refine ⟨?_, hadj_yz⟩
    set p := Classical.choose (hex_walk y hy)
    have hpl : p.length = k := Classical.choose_spec (hex_walk y hy)
    intro hzw
    have hed_xw : G.edist x p.penultimate ≤ ((k - 1 : ℕ) : ℕ∞) := by
      have hdl : p.dropLast.length = k - 1 := by
        have h := Walk.length_dropLast p
        omega
      exact p.dropLast.edist_le.trans (by rw [hdl])
    rw [← hzw, hedz] at hed_xw
    have hbad : k + 1 ≤ k - 1 := Nat.cast_le.mp hed_xw
    omega
  have hcard_fwd : ∀ y ∈ Sk, (fwd y).card ≤ Δ - 1 := fun y hy ↦ by
    simp only [fwd, hy, ↓reduceDIte]
    set p := Classical.choose (hex_walk y hy)
    have hpl : p.length = k := Classical.choose_spec (hex_walk y hy)
    have hnp : ¬ p.Nil := fun hn ↦ by
      have hz0 := Walk.Nil.length_eq_zero hn
      omega
    have hadj_wy : G.Adj y p.penultimate := (p.adj_penultimate hnp).symm
    have hmem_wy : p.penultimate ∈ G.neighborFinset y :=
      (G.mem_neighborFinset y p.penultimate).mpr hadj_wy
    rw [Finset.card_erase_of_mem hmem_wy, G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hΔ y) 1
  rw [hcard_k1, hcard_k]
  calc Sk1.card
      ≤ (Sk.biUnion fwd).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Sk, (fwd y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Sk, (Δ - 1) := Finset.sum_le_sum hcard_fwd
    _ = (Δ - 1) * Sk.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Geometric bound on metric sphere cardinalities: for `k ≥ 1` in a locally finite simple graph
of maximum degree at most `Δ`, `(G.metricSphere x k).ncard ≤ Δ * (Δ - 1) ^ (k - 1)`. -/
theorem ncard_metricSphere_le_mul_pow (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (x : V) {k : ℕ} (hk : 1 ≤ k) :
    (G.metricSphere x k).ncard ≤ Δ * (Δ - 1) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    exact G.ncard_metricSphere_one_le hΔ x
  | succ n ih =>
    calc (G.metricSphere x (n + 1 + 1)).ncard
        ≤ (Δ - 1) * (G.metricSphere x (n + 1)).ncard :=
          G.ncard_metricSphere_succ_le hΔ x (Nat.succ_pos n)
      _ ≤ (Δ - 1) * (Δ * (Δ - 1) ^ n) := Nat.mul_le_mul_left (Δ - 1) (ih (Nat.succ_pos n))
      _ = Δ * (Δ - 1) ^ (n + 1) := by rw [pow_succ']; ring

/-- The closed metric ball of radius `r + 1` decomposes as the union of the closed metric ball of
radius `r` and the metric sphere of radius `r + 1`. -/
theorem metricBall_succ_eq_union_metricSphere (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricBall x (r + 1) = G.metricBall x r ∪ G.metricSphere x (r + 1) := by
  ext y
  simp only [Set.mem_union, mem_metricBall_iff, mem_metricSphere_iff]
  constructor
  · intro hy
    have hne : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hy
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm] at hy ⊢
    have hmr : m ≤ r + 1 := Nat.cast_le.mp hy
    rcases Nat.of_le_succ hmr with hle | rfl
    · exact Or.inl (Nat.cast_le.mpr hle)
    · exact Or.inr rfl
  · rintro (hle | heq)
    · exact hle.trans (Nat.cast_le.mpr (Nat.le_succ r))
    · exact heq.le

/-- The closed metric ball of radius `r` is disjoint from the metric sphere of radius `r + 1`. -/
theorem disjoint_metricBall_metricSphere_succ (G : SimpleGraph V) (x : V) (r : ℕ) :
    Disjoint (G.metricBall x r) (G.metricSphere x (r + 1)) := by
  rw [Set.disjoint_left]
  intro y hyb hys
  rw [mem_metricBall_iff] at hyb
  rw [mem_metricSphere_iff] at hys
  rw [hys] at hyb
  have hbad : r + 1 ≤ r := Nat.cast_le.mp hyb
  omega

/-- Step identity for closed metric ball cardinalities in locally finite simple graphs. -/
theorem ncard_metricBall_succ (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r : ℕ) :
    (G.metricBall x (r + 1)).ncard =
      (G.metricBall x r).ncard + (G.metricSphere x (r + 1)).ncard := by
  rw [metricBall_succ_eq_union_metricSphere,
    Set.ncard_union_eq (G.disjoint_metricBall_metricSphere_succ x r)
      (G.finite_metricBall x r) (G.finite_metricSphere x (r + 1))]

/-- **Moore ball cardinality bound**: in any locally finite simple graph of maximum degree at most
`Δ`, the closed metric ball `G.metricBall x D` of radius `D` around `x` has at most
`mooreBoundOdd Δ D` vertices. -/
theorem ncard_metricBall_le_mooreBoundOdd (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (x : V) (D : ℕ) :
    (G.metricBall x D).ncard ≤ mooreBoundOdd Δ D := by
  induction D with
  | zero =>
    rw [metricBall_zero, Set.ncard_singleton, mooreBoundOdd_zero_right]
  | succ d ih =>
    rw [ncard_metricBall_succ, mooreBoundOdd_succ]
    exact Nat.add_le_add ih (G.ncard_metricSphere_le_mul_pow hΔ x (Nat.succ_pos d))

end MetricSphereBounds

/-! ### 2. Moore Diameter Upper Bound on Finite Graphs -/

section MooreDiameterBound

/-- **Moore extended-diameter upper bound**: every nonempty finite simple graph of maximum degree
at most `Δ` and extended diameter `G.ediam ≤ D` has at most `mooreBoundOdd Δ D` vertices. -/
theorem card_le_mooreBoundOdd_of_ediam_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ D : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hD : G.ediam ≤ D) :
    Fintype.card V ≤ mooreBoundOdd Δ D := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hball : G.metricBall x D = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ mem_metricBall_iff.mpr (G.edist_le_ediam.trans hD)
  have hcard : (G.metricBall x D).ncard = Fintype.card V := by
    rw [hball, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact hcard ▸ G.ncard_metricBall_le_mooreBoundOdd hΔ x D

/-- **Moore diameter upper bound**: every finite connected simple graph of maximum degree at most
`Δ` and diameter `G.diam ≤ D` has at most `mooreBoundOdd Δ D` vertices. Connectedness guards
`SimpleGraph.diam` against its disconnected default value `0`. -/
theorem card_le_mooreBoundOdd_of_diam_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {Δ D : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hD : G.diam ≤ D) :
    Fintype.card V ≤ mooreBoundOdd Δ D := by
  have _ : Nonempty V := hconn.nonempty
  have hne_top : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hediam : G.ediam ≤ D := by
    rw [← G.natCast_diam_eq_ediam_iff.mpr hne_top]
    exact Nat.cast_le.mpr hD
  exact card_le_mooreBoundOdd_of_ediam_le G hΔ hediam

/-- **Moore diameter upper bound for regular graphs**: every finite connected `ρ`-regular simple
graph with `ρ ≤ Δ` and diameter `G.diam ≤ D` has at most `mooreBoundOdd Δ D` vertices. -/
theorem card_le_mooreBoundOdd_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {ρ Δ D : ℕ}
    (hreg : G.IsRegularOfDegree ρ) (hρ : ρ ≤ Δ) (hD : G.diam ≤ D) :
    Fintype.card V ≤ mooreBoundOdd Δ D :=
  card_le_mooreBoundOdd_of_diam_le G hconn (fun v ↦ (hreg v).le.trans hρ) hD

end MooreDiameterBound

/-! ### 3. Closed-Form Geometric-Series Formula for `mooreBoundOdd` -/

section ClosedForm

/-- Closed form of `SimpleGraph.mooreBoundOdd` at degree `Δ = 1` for positive diameter `1 ≤ D`:
$M_{\mathrm{odd}}(1, D) = 2$. -/
theorem mooreBoundOdd_one_left {D : ℕ} (hD : 1 ≤ D) :
    mooreBoundOdd 1 D = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  induction m with
  | zero => simp [mooreBoundOdd_one_right]
  | succ n ih =>
    rw [mooreBoundOdd_succ, ih (Nat.succ_pos n)]
    simp

/-- Closed form of `SimpleGraph.mooreBoundOdd` at degree `Δ = 2`:
$M_{\mathrm{odd}}(2, D) = 2 D + 1$. -/
theorem mooreBoundOdd_two_left (D : ℕ) :
    mooreBoundOdd 2 D = 2 * D + 1 := by
  induction D with
  | zero => simp [mooreBoundOdd_zero_right]
  | succ d ih =>
    rw [mooreBoundOdd_succ, ih]
    norm_num
    omega

/-- Clearing-denominators geometric-series identity for `SimpleGraph.mooreBoundOdd` when `3 ≤ Δ`:
$M_{\mathrm{odd}}(\Delta, D) \cdot (\Delta - 2) = \Delta (\Delta - 1)^D - 2$. -/
theorem mooreBoundOdd_mul_sub_two {Δ D : ℕ} (hΔ : 3 ≤ Δ) :
    mooreBoundOdd Δ D * (Δ - 2) = Δ * (Δ - 1) ^ D - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, Δ = m + 3 := ⟨Δ - 3, by omega⟩
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  rw [hsub2, hsub1]
  induction D with
  | zero =>
    rw [mooreBoundOdd_zero_right, one_mul, pow_zero, mul_one]
    omega
  | succ d ih =>
    rw [mooreBoundOdd_succ, hsub1, add_mul, ih]
    have hpow_pos : 1 ≤ (m + 2) ^ d := Nat.one_le_pow d (m + 2) (by omega)
    have hge2 : 2 ≤ (m + 3) * (m + 2) ^ d := by
      calc 2 ≤ (m + 3) * 1 := by omega
        _ ≤ (m + 3) * (m + 2) ^ d := Nat.mul_le_mul_left (m + 3) hpow_pos
    rw [← Nat.sub_add_comm hge2]
    congr 1
    rw [pow_succ]
    ring

/-- Divisibility `(Δ - 2) ∣ (Δ * (Δ - 1) ^ D - 2)` for `3 ≤ Δ`. -/
theorem dvd_mul_pow_sub_two {Δ D : ℕ} (hΔ : 3 ≤ Δ) :
    (Δ - 2) ∣ (Δ * (Δ - 1) ^ D - 2) :=
  ⟨mooreBoundOdd Δ D, by rw [← mooreBoundOdd_mul_sub_two hΔ, mul_comm]⟩

/-- Exact integer-division closed form for `SimpleGraph.mooreBoundOdd` when `3 ≤ Δ`:
$M_{\mathrm{odd}}(\Delta, D) = \frac{\Delta (\Delta - 1)^D - 2}{\Delta - 2}$. -/
theorem mooreBoundOdd_eq_div {Δ D : ℕ} (hΔ : 3 ≤ Δ) :
    mooreBoundOdd Δ D = (Δ * (Δ - 1) ^ D - 2) / (Δ - 2) := by
  rw [← mooreBoundOdd_mul_sub_two hΔ, Nat.mul_div_cancel _ (by omega)]

/-- Concrete Moore bound evaluation $M_{\mathrm{odd}}(2, 2) = 5$ (attained by $C_5$). -/
theorem mooreBoundOdd_two_two : mooreBoundOdd 2 2 = 5 := by
  rw [mooreBoundOdd_two_left]

/-- Concrete Moore bound evaluation $M_{\mathrm{odd}}(12, 4) = 17569$. -/
theorem mooreBoundOdd_twelve_four : mooreBoundOdd 12 4 = 17569 := by
  rw [mooreBoundOdd_eq_div (by omega)]
  norm_num

/-- Concrete Moore bound evaluation $M_{\mathrm{odd}}(16, 4) = 57857$. -/
theorem mooreBoundOdd_sixteen_four : mooreBoundOdd 16 4 = 57857 := by
  rw [mooreBoundOdd_eq_div (by omega)]
  norm_num

/-- Concrete Moore bound evaluation $M_{\mathrm{odd}}(12, 5) = 193261$. -/
theorem mooreBoundOdd_twelve_five : mooreBoundOdd 12 5 = 193261 := by
  rw [mooreBoundOdd_eq_div (by omega)]
  norm_num

/-- Concrete Moore bound evaluation $M_{\mathrm{odd}}(16, 5) = 867857$. -/
theorem mooreBoundOdd_sixteen_five : mooreBoundOdd 16 5 = 867857 := by
  rw [mooreBoundOdd_eq_div (by omega)]
  norm_num

end ClosedForm

/-! ### 4. Canonical Degree/Diameter Extremal Function $N(\Delta, D)$ -/

section ExtremalFunction

private lemma iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  refine le_antisymm ?_ ?_
  · exact ediam_le_iff.mpr fun u v ↦ (e.edist_eq u v).symm.trans_le H.edist_le_ediam
  · exact ediam_le_iff.mpr fun u v ↦ (e.symm.edist_eq u v).symm.trans_le G.edist_le_ediam

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  simp only [diam, iso_ediam_eq e]

/-- Set of vertex counts `n : ℕ` realized by a connected simple graph on `Fin n` with maximum
degree at most `Δ` and diameter at most `D`. -/
def degreeDiameterOrderSet (Δ D : ℕ) : Set ℕ :=
  {n : ℕ | ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ (∀ v : Fin n, (G.neighborSet v).ncard ≤ Δ) ∧ G.diam ≤ D}

/-- Definitional expansion of `SimpleGraph.degreeDiameterOrderSet`. -/
theorem degreeDiameterOrderSet_def (Δ D : ℕ) :
    degreeDiameterOrderSet Δ D =
      {n : ℕ | ∃ G : SimpleGraph (Fin n),
        G.Connected ∧ (∀ v : Fin n, (G.neighborSet v).ncard ≤ Δ) ∧ G.diam ≤ D} := by
  rfl

/-- Membership characterization for `SimpleGraph.degreeDiameterOrderSet`. -/
theorem mem_degreeDiameterOrderSet_iff {Δ D n : ℕ} :
    n ∈ degreeDiameterOrderSet Δ D ↔
      ∃ G : SimpleGraph (Fin n),
        G.Connected ∧ (∀ v : Fin n, (G.neighborSet v).ncard ≤ Δ) ∧ G.diam ≤ D := by
  rfl

/-- Characterization of `SimpleGraph.degreeDiameterOrderSet` via `SimpleGraph.degree` on decidable
adjacency relations. -/
theorem mem_degreeDiameterOrderSet_iff_exists_degree_le {Δ D n : ℕ} :
    n ∈ degreeDiameterOrderSet Δ D ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ (∀ v : Fin n, G.degree v ≤ Δ) ∧ G.diam ≤ D := by
  rw [mem_degreeDiameterOrderSet_iff]
  constructor
  · rintro ⟨G, hconn, hdeg, hdiam⟩
    classical
    refine ⟨G, inferInstance, hconn, fun v ↦ ?_, hdiam⟩
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    exact hdeg v
  · rintro ⟨G, _, hconn, hdeg, hdiam⟩
    refine ⟨G, hconn, fun v ↦ ?_, hdiam⟩
    rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
    exact hdeg v

/-- **Degree/diameter extremal function** $N(\Delta, D)$: the maximum order of a finite connected
simple graph with maximum degree at most `Δ` and diameter at most `D`. -/
noncomputable def degreeDiameterMaxOrder (Δ D : ℕ) : ℕ :=
  sSup (degreeDiameterOrderSet Δ D)

/-- Definitional expansion of `SimpleGraph.degreeDiameterMaxOrder`. -/
theorem degreeDiameterMaxOrder_def (Δ D : ℕ) :
    degreeDiameterMaxOrder Δ D = sSup (degreeDiameterOrderSet Δ D) := by
  rfl

/-- Every achievable order in `SimpleGraph.degreeDiameterOrderSet Δ D` is strictly positive, since
connected graphs are nonempty by definition. -/
theorem pos_of_mem_degreeDiameterOrderSet {Δ D n : ℕ}
    (hn : n ∈ degreeDiameterOrderSet Δ D) : 0 < n := by
  obtain ⟨G, hconn, -, -⟩ := hn
  obtain ⟨v⟩ := hconn.nonempty
  exact v.pos

/-- Zero is never an achievable order in `SimpleGraph.degreeDiameterOrderSet Δ D`. -/
theorem zero_notMem_degreeDiameterOrderSet (Δ D : ℕ) :
    0 ∉ degreeDiameterOrderSet Δ D :=
  fun h ↦ Nat.lt_irrefl 0 (pos_of_mem_degreeDiameterOrderSet h)

/-- The singleton edgeless graph on `Fin 1` realizes order `1` for every `(Δ, D)`. -/
theorem one_mem_degreeDiameterOrderSet (Δ D : ℕ) :
    1 ∈ degreeDiameterOrderSet Δ D := by
  refine ⟨⊥, ⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩, fun v ↦ ?_, ?_⟩
  · simp
  · simp

/-- `SimpleGraph.degreeDiameterOrderSet Δ D` is nonempty for all `(Δ, D)`. -/
theorem degreeDiameterOrderSet_nonempty (Δ D : ℕ) :
    (degreeDiameterOrderSet Δ D).Nonempty :=
  ⟨1, one_mem_degreeDiameterOrderSet Δ D⟩

/-- Monotonicity of `SimpleGraph.degreeDiameterOrderSet` in both `Δ` and `D`. -/
theorem degreeDiameterOrderSet_mono {Δ₁ Δ₂ D₁ D₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂) (hD : D₁ ≤ D₂) :
    degreeDiameterOrderSet Δ₁ D₁ ⊆ degreeDiameterOrderSet Δ₂ D₂ := by
  rintro n ⟨G, hconn, hdeg, hdiam⟩
  exact ⟨G, hconn, fun v ↦ (hdeg v).trans hΔ, hdiam.trans hD⟩

/-- Every achievable order in `SimpleGraph.degreeDiameterOrderSet Δ D` is bounded above by the
Moore number `mooreBoundOdd Δ D`. -/
theorem le_mooreBoundOdd_of_mem_degreeDiameterOrderSet {Δ D n : ℕ}
    (hn : n ∈ degreeDiameterOrderSet Δ D) :
    n ≤ mooreBoundOdd Δ D := by
  obtain ⟨G, _, hconn, hdeg, hdiam⟩ := mem_degreeDiameterOrderSet_iff_exists_degree_le.mp hn
  simpa only [Fintype.card_fin] using card_le_mooreBoundOdd_of_diam_le G hconn hdeg hdiam

/-- `SimpleGraph.degreeDiameterOrderSet Δ D` is bounded above in `ℕ` for all `(Δ, D)` (guarding
`sSup` against its unbounded default `0`). -/
theorem bddAbove_degreeDiameterOrderSet (Δ D : ℕ) :
    BddAbove (degreeDiameterOrderSet Δ D) :=
  ⟨mooreBoundOdd Δ D, fun _ hn ↦ le_mooreBoundOdd_of_mem_degreeDiameterOrderSet hn⟩

/-- The supremum `degreeDiameterMaxOrder Δ D` is attained by a connected simple graph on
`Fin (degreeDiameterMaxOrder Δ D)` of maximum degree at most `Δ` and diameter at most `D`. -/
theorem degreeDiameterMaxOrder_mem (Δ D : ℕ) :
    degreeDiameterMaxOrder Δ D ∈ degreeDiameterOrderSet Δ D :=
  Nat.sSup_mem (degreeDiameterOrderSet_nonempty Δ D) (bddAbove_degreeDiameterOrderSet Δ D)

/-- Upper-bound property of `SimpleGraph.degreeDiameterMaxOrder` on achievable orders. -/
theorem le_degreeDiameterMaxOrder_of_mem {Δ D n : ℕ}
    (hn : n ∈ degreeDiameterOrderSet Δ D) :
    n ≤ degreeDiameterMaxOrder Δ D :=
  le_csSup (bddAbove_degreeDiameterOrderSet Δ D) hn

/-- `degreeDiameterMaxOrder Δ D` is always at least `1`. -/
theorem one_le_degreeDiameterMaxOrder (Δ D : ℕ) :
    1 ≤ degreeDiameterMaxOrder Δ D :=
  le_degreeDiameterMaxOrder_of_mem (one_mem_degreeDiameterOrderSet Δ D)

/-- `degreeDiameterMaxOrder Δ D` is strictly positive for all `(Δ, D)`. -/
theorem degreeDiameterMaxOrder_pos (Δ D : ℕ) :
    0 < degreeDiameterMaxOrder Δ D :=
  Nat.lt_of_lt_of_le Nat.one_pos (one_le_degreeDiameterMaxOrder Δ D)

/-- Monotonicity of `SimpleGraph.degreeDiameterMaxOrder` in both `Δ` and `D`. -/
theorem degreeDiameterMaxOrder_mono {Δ₁ Δ₂ D₁ D₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂) (hD : D₁ ≤ D₂) :
    degreeDiameterMaxOrder Δ₁ D₁ ≤ degreeDiameterMaxOrder Δ₂ D₂ :=
  le_degreeDiameterMaxOrder_of_mem
    (degreeDiameterOrderSet_mono hΔ hD (degreeDiameterMaxOrder_mem Δ₁ D₁))

/-- **Moore upper bound on $N(\Delta, D)$**: `degreeDiameterMaxOrder Δ D ≤ mooreBoundOdd Δ D` for
all `(Δ, D)`. -/
theorem degreeDiameterMaxOrder_le_mooreBoundOdd (Δ D : ℕ) :
    degreeDiameterMaxOrder Δ D ≤ mooreBoundOdd Δ D :=
  le_mooreBoundOdd_of_mem_degreeDiameterOrderSet (degreeDiameterMaxOrder_mem Δ D)

/-- **Universe-polymorphic order transfer**: for any finite vertex type `V : Type*`, if `G` is a
connected simple graph on `V` with maximum degree at most `Δ` and diameter at most `D`, then
`Fintype.card V ∈ degreeDiameterOrderSet Δ D`. -/
theorem card_mem_degreeDiameterOrderSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ D : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hD : G.diam ≤ D) :
    Fintype.card V ∈ degreeDiameterOrderSet Δ D := by
  let φ : G ≃g G.overFin rfl := G.overFinIso rfl
  refine ⟨G.overFin rfl, φ.connected_iff.mp hconn, fun w ↦ ?_, ?_⟩
  · have hncard : ((G.overFin rfl).neighborSet w).ncard =
        (G.neighborSet (φ.symm w)).ncard :=
      Nat.card_congr (φ.symm.mapNeighborSet w)
    rw [hncard, ← G.coe_neighborFinset (φ.symm w), Set.ncard_coe_finset,
      G.card_neighborFinset_eq_degree]
    exact hΔ (φ.symm w)
  · rw [← iso_diam_eq φ]
    exact hD

/-- **Universe-polymorphic extremal lower bound for $N(\Delta, D)$**: every finite connected
simple graph `G : SimpleGraph V` on an arbitrary type `V : Type*` with maximum degree at most `Δ`
and diameter at most `D` satisfies `Fintype.card V ≤ degreeDiameterMaxOrder Δ D`. -/
theorem card_le_degreeDiameterMaxOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ D : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hD : G.diam ≤ D) :
    Fintype.card V ≤ degreeDiameterMaxOrder Δ D :=
  le_degreeDiameterMaxOrder_of_mem (card_mem_degreeDiameterOrderSet G hconn hΔ hD)

/-- **Regular-graph lower bound for $N(\Delta, D)$**: every finite connected `ρ`-regular simple
graph `G : SimpleGraph V` with `ρ ≤ Δ` and diameter `G.diam ≤ D` satisfies
`Fintype.card V ≤ degreeDiameterMaxOrder Δ D`. -/
theorem card_le_degreeDiameterMaxOrder_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {ρ Δ D : ℕ}
    (hreg : G.IsRegularOfDegree ρ) (hρ : ρ ≤ Δ) (hD : G.diam ≤ D) :
    Fintype.card V ≤ degreeDiameterMaxOrder Δ D :=
  card_le_degreeDiameterMaxOrder G hconn (fun v ↦ (hreg v).le.trans hρ) hD

end ExtremalFunction

/-! ### 5. Exact Small-Parameter Benchmarks and Moore Graph Witnesses -/

section SharpnessBenchmarks

/-- At maximum degree `Δ = 0`, any connected simple graph has a single vertex, so
$N(0, D) = 1$. -/
@[simp]
theorem degreeDiameterMaxOrder_eq_one_of_zero_left (D : ℕ) :
    degreeDiameterMaxOrder 0 D = 1 :=
  le_antisymm
    ((degreeDiameterMaxOrder_le_mooreBoundOdd 0 D).trans_eq (mooreBoundOdd_zero_left D))
    (one_le_degreeDiameterMaxOrder 0 D)

/-- At diameter `D = 0`, any connected simple graph has a single vertex, so
$N(\Delta, 0) = 1$. -/
@[simp]
theorem degreeDiameterMaxOrder_eq_one_of_zero_right (Δ : ℕ) :
    degreeDiameterMaxOrder Δ 0 = 1 :=
  le_antisymm
    ((degreeDiameterMaxOrder_le_mooreBoundOdd Δ 0).trans_eq (mooreBoundOdd_zero_right Δ))
    (one_le_degreeDiameterMaxOrder Δ 0)

/-- At diameter `D = 1`, the complete graph $K_{\Delta + 1}$ (`⊤ : SimpleGraph (Fin (Δ + 1))`)
attains the Moore bound $M_{\mathrm{odd}}(\Delta, 1) = \Delta + 1$, giving
$N(\Delta, 1) = \Delta + 1$. -/
@[simp]
theorem degreeDiameterMaxOrder_eq_add_one_of_diam_one {Δ : ℕ} :
    degreeDiameterMaxOrder Δ 1 = Δ + 1 := by
  refine le_antisymm ?_ ?_
  · exact (degreeDiameterMaxOrder_le_mooreBoundOdd Δ 1).trans_eq
      ((mooreBoundOdd_one_right Δ).trans (Nat.add_comm 1 Δ))
  · have hconn : (⊤ : SimpleGraph (Fin (Δ + 1))).Connected :=
      ⟨fun u v ↦ by
        by_cases h : u = v
        · subst h; exact Reachable.refl u
        · exact Adj.reachable h⟩
    have hdeg : ∀ v : Fin (Δ + 1), (⊤ : SimpleGraph (Fin (Δ + 1))).degree v ≤ Δ := fun v ↦ by
      simp
    have hdiam : (⊤ : SimpleGraph (Fin (Δ + 1))).diam ≤ 1 := by
      rcases subsingleton_or_nontrivial (Fin (Δ + 1)) with hsub | hnt
      · rw [diam_eq_zero.mpr (Or.inr hsub)]
        omega
      · rw [diam_top]
    simpa only [Fintype.card_fin] using
      card_le_degreeDiameterMaxOrder (⊤ : SimpleGraph (Fin (Δ + 1))) hconn hdeg hdiam

private lemma edist_cycleGraph_five_le_two (u v : Fin 5) :
    (cycleGraph 5).edist u v ≤ 2 := by
  have hcases :
      u = v ∨ (cycleGraph 5).Adj u v ∨
        ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by
    revert u v
    decide
  rcases hcases with rfl | hadj | ⟨w, h1, h2⟩
  · simp
  · rw [edist_eq_one_iff_adj.mpr hadj]
    decide
  · exact (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le

private lemma diam_cycleGraph_five_le_two : (cycleGraph 5).diam ≤ 2 := by
  have hed : (cycleGraph 5).ediam ≤ 2 :=
    ediam_le_iff.mpr fun u v ↦ edist_cycleGraph_five_le_two u v
  have h2 : ((2 : ℕ∞).toNat : ℕ) = 2 := rfl
  exact h2 ▸ ENat.toNat_le_toNat hed (by simp)

/-- **Moore graph benchmark at $(\Delta, D) = (2, 2)$**: the $5$-cycle `cycleGraph 5` is
connected, $2$-regular, and has diameter $2$, attaining the Moore bound
$M_{\mathrm{odd}}(2, 2) = 5$ and proving $N(2, 2) = 5$. -/
theorem degreeDiameterMaxOrder_two_two :
    degreeDiameterMaxOrder 2 2 = 5 := by
  refine le_antisymm ?_ ?_
  · exact (degreeDiameterMaxOrder_le_mooreBoundOdd 2 2).trans_eq mooreBoundOdd_two_two
  · have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
    have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦
      cycleGraph_degree_three_le (n := 2) (v := v)
    simpa only [Fintype.card_fin] using
      card_le_degreeDiameterMaxOrder_of_isRegularOfDegree (cycleGraph 5) hconn hreg le_rfl
        diam_cycleGraph_five_le_two

end SharpnessBenchmarks

end SimpleGraph
