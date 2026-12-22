module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.MeanDistance
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Weighted Wiener Index, Weighted Mean Distance, and Path Extremality

This module develops vertex-weighted graph distance invariants on finite simple graphs: the
weighted transmission `SimpleGraph.weightedTransmission`, the weighted Wiener index
`SimpleGraph.weightedWienerIndex`, and the weighted mean distance `SimpleGraph.weightedMeanDist`,
building on `SimpleGraph.transmission`, `SimpleGraph.meanDist`, `SimpleGraph.IsTree`, and
`SimpleGraph.pathGraph`.

Using leaf-pruning induction via bridge reachability decompositions, we establish sharp upper
bounds for weighted transmissions and the weighted Wiener index on finite trees with weights
bounded below by `k > 0`, characterize equality uniquely via `pathGraph` and constant weights
`c ≡ k`, deduce the sharp weighted average distance bound for connected graphs with `k ∣ N` and
total weight `∑ v, c v ≤ N`, and recover the unweighted upper bound `G.meanDist ≤ (|V| + 1) / 3`
with equality for `|V| ≥ 2` iff `G ≃g pathGraph |V|`.

## Main declarations

* **Definitions & basic API**: `SimpleGraph.weightedTransmission`,
  `SimpleGraph.weightedTransmission_def`, `SimpleGraph.weightedWienerIndex`,
  `SimpleGraph.weightedWienerIndex_def`, `SimpleGraph.weightedMeanDist`,
  `SimpleGraph.weightedMeanDist_def`, `SimpleGraph.weightedTransmission_bot`,
  `SimpleGraph.weightedWienerIndex_bot`, `SimpleGraph.weightedMeanDist_bot`,
  `SimpleGraph.weightedTransmission_of_subsingleton`,
  `SimpleGraph.weightedWienerIndex_of_subsingleton`, `SimpleGraph.weightedMeanDist_of_subsingleton`,
  `SimpleGraph.weightedTransmission_const_zero`, `SimpleGraph.weightedWienerIndex_const_zero`,
  `SimpleGraph.weightedMeanDist_const_zero`, `SimpleGraph.weightedTransmission_const_one`,
  `SimpleGraph.weightedWienerIndex_const_one`, `SimpleGraph.weightedMeanDist_const_one`,
  `SimpleGraph.weightedWienerIndex_eq_half_sum_weightedTransmission`,
  `SimpleGraph.weightedWienerIndex_eq_sum_sym2`, `SimpleGraph.weightedMeanDist_eq_sum_univ_div`,
  `SimpleGraph.weightedTransmission_nonneg`, `SimpleGraph.weightedWienerIndex_nonneg`,
  `SimpleGraph.weightedMeanDist_nonneg`, `SimpleGraph.weightedMeanDist_nonneg_of_one_le`,
  `SimpleGraph.Iso.weightedTransmission_eq`, `SimpleGraph.Iso.weightedWienerIndex_eq`,
  `SimpleGraph.Iso.weightedMeanDist_eq`, `SimpleGraph.weightedTransmission_le_of_le`,
  `SimpleGraph.weightedWienerIndex_le_of_le`, `SimpleGraph.weightedMeanDist_le_of_le`,
  `SimpleGraph.weightedWienerIndex_lt_of_lt`, `SimpleGraph.weightedMeanDist_lt_of_lt`.
* **Path graph evaluations**: `SimpleGraph.dist_pathGraph_eq`,
  `SimpleGraph.weightedTransmission_pathGraph_zero`,
  `SimpleGraph.weightedTransmission_pathGraph_last`, `SimpleGraph.sum_transmission_pathGraph`,
  `SimpleGraph.weightedWienerIndex_pathGraph_const`, `SimpleGraph.meanDist_pathGraph`.
* **Weighted tree extremality**: `SimpleGraph.IsTree.weightedTransmission_le`,
  `SimpleGraph.IsTree.weightedWienerIndex_le`, `SimpleGraph.IsTree.weightedWienerIndex_eq_iff`.
* **Weighted and unweighted mean-distance bounds**:
  `SimpleGraph.Connected.weightedMeanDist_le`, `SimpleGraph.Connected.weightedMeanDist_eq_iff`,
  `SimpleGraph.Connected.meanDist_le_card_add_one_div_three`,
  `SimpleGraph.Connected.meanDist_eq_card_add_one_div_three_iff`.
* **Concrete witnesses**: `SimpleGraph.meanDist_pathGraph_four_witness`,
  `SimpleGraph.meanDist_cycleGraph_four_lt_witness`,
  `SimpleGraph.weightedMeanDist_pathGraph_two_strict_sum_witness`,
  `SimpleGraph.weightedMeanDist_pathGraph_two_nonconst_weight_witness`,
  `SimpleGraph.not_meanDist_pathGraph_one_eq_card_add_one_div_three`.

## References

* Peter Dankelmann, Alex Alochukwu, *Wiener index in graphs with given minimum degree and
  maximum degree*, arXiv:2011.13970 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definitions, Basic API, and Path Graph Evaluations -/

section WeightedDistanceBasic

variable {V W : Type*}

/-- The *weighted transmission* of a vertex `u` in a finite simple graph `G` with vertex weights
`c : V → ℝ`, defined as `∑ v : V, c v * (G.dist u v : ℝ)`. -/
noncomputable def weightedTransmission (G : SimpleGraph V) [Fintype V] (c : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, c v * (G.dist u v : ℝ)

/-- Definitional expansion of `SimpleGraph.weightedTransmission`. -/
theorem weightedTransmission_def (G : SimpleGraph V) [Fintype V] (c : V → ℝ) (u : V) :
    G.weightedTransmission c u = ∑ v : V, c v * (G.dist u v : ℝ) := rfl

/-- The *weighted Wiener index* of a finite simple graph `G` with vertex weights `c : V → ℝ`,
defined as half the double sum `∑ u : V, ∑ v : V, c u * c v * (G.dist u v : ℝ)`. -/
noncomputable def weightedWienerIndex (G : SimpleGraph V) [Fintype V] (c : V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, c u * c v * (G.dist u v : ℝ)) / 2

/-- Definitional expansion of `SimpleGraph.weightedWienerIndex`. -/
theorem weightedWienerIndex_def (G : SimpleGraph V) [Fintype V] (c : V → ℝ) :
    G.weightedWienerIndex c = (∑ u : V, ∑ v : V, c u * c v * (G.dist u v : ℝ)) / 2 := rfl

/-- The *weighted mean distance* of a finite simple graph `G` with vertex weights `c : V → ℝ`,
defined as `G.weightedWienerIndex c / ((∑ v, c v) * ((∑ v, c v) - 1) / 2)` (totalized to `0`
when the denominator vanishes). -/
noncomputable def weightedMeanDist (G : SimpleGraph V) [Fintype V] (c : V → ℝ) : ℝ :=
  G.weightedWienerIndex c / ((∑ v : V, c v) * ((∑ v : V, c v) - 1) / 2)

/-- Definitional expansion of `SimpleGraph.weightedMeanDist`. -/
theorem weightedMeanDist_def (G : SimpleGraph V) [Fintype V] (c : V → ℝ) :
    G.weightedMeanDist c =
      G.weightedWienerIndex c / ((∑ v : V, c v) * ((∑ v : V, c v) - 1) / 2) := rfl

/-- In the edgeless graph `⊥`, every vertex has weighted transmission `0`. -/
@[simp] theorem weightedTransmission_bot [Fintype V] (c : V → ℝ) (u : V) :
    (⊥ : SimpleGraph V).weightedTransmission c u = 0 := by
  simp [weightedTransmission_def]

/-- The edgeless graph `⊥` has weighted Wiener index `0`. -/
@[simp] theorem weightedWienerIndex_bot [Fintype V] (c : V → ℝ) :
    (⊥ : SimpleGraph V).weightedWienerIndex c = 0 := by
  simp [weightedWienerIndex_def]

/-- The edgeless graph `⊥` has weighted mean distance `0`. -/
@[simp] theorem weightedMeanDist_bot [Fintype V] (c : V → ℝ) :
    (⊥ : SimpleGraph V).weightedMeanDist c = 0 := by
  simp [weightedMeanDist_def]

/-- On a subsingleton vertex type (`|V| ≤ 1`), every vertex has weighted transmission `0`. -/
@[simp] theorem weightedTransmission_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (c : V → ℝ) (u : V) :
    G.weightedTransmission c u = 0 := by
  rw [weightedTransmission_def]
  exact Finset.sum_eq_zero fun v _ ↦ by obtain rfl := Subsingleton.elim u v; simp

/-- On a subsingleton vertex type (`|V| ≤ 1`), `G.weightedWienerIndex c = 0`. -/
@[simp] theorem weightedWienerIndex_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (c : V → ℝ) :
    G.weightedWienerIndex c = 0 := by
  rw [weightedWienerIndex_def]
  have hsum : ∑ u : V, ∑ v : V, c u * c v * (G.dist u v : ℝ) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      obtain rfl := Subsingleton.elim u v; simp
  rw [hsum, zero_div]

/-- On a subsingleton vertex type (`|V| ≤ 1`), `G.weightedMeanDist c = 0`. -/
@[simp] theorem weightedMeanDist_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (c : V → ℝ) :
    G.weightedMeanDist c = 0 := by
  rw [weightedMeanDist_def, weightedWienerIndex_of_subsingleton, zero_div]

/-- Under identically zero vertex weights, every vertex has weighted transmission `0`. -/
@[simp] theorem weightedTransmission_const_zero [Fintype V] (G : SimpleGraph V) (u : V) :
    G.weightedTransmission (fun _ ↦ 0) u = 0 := by
  simp [weightedTransmission_def]

/-- Under identically zero vertex weights, `G.weightedWienerIndex` equals `0`. -/
@[simp] theorem weightedWienerIndex_const_zero [Fintype V] (G : SimpleGraph V) :
    G.weightedWienerIndex (fun _ ↦ 0) = 0 := by
  simp [weightedWienerIndex_def]

/-- Under identically zero vertex weights, `G.weightedMeanDist` equals `0`. -/
@[simp] theorem weightedMeanDist_const_zero [Fintype V] (G : SimpleGraph V) :
    G.weightedMeanDist (fun _ ↦ 0) = 0 := by
  simp [weightedMeanDist_def]

/-- Under constant unit weights `fun _ ↦ 1`, `weightedTransmission` recovers `transmission`. -/
@[simp] theorem weightedTransmission_const_one [Fintype V] (G : SimpleGraph V) (u : V) :
    G.weightedTransmission (fun _ ↦ 1) u = (G.transmission u : ℝ) := by
  simp [weightedTransmission_def, transmission_def]

/-- Under constant unit weights `fun _ ↦ 1`, `weightedWienerIndex` equals half the sum of
vertex transmissions. -/
@[simp] theorem weightedWienerIndex_const_one [Fintype V] (G : SimpleGraph V) :
    G.weightedWienerIndex (fun _ ↦ 1) = (∑ u : V, (G.transmission u : ℝ)) / 2 := by
  simp [weightedWienerIndex_def, transmission_def]

/-- Under constant unit weights `fun _ ↦ 1`, `weightedMeanDist` recovers `meanDist`. -/
@[simp] theorem weightedMeanDist_const_one [Fintype V] (G : SimpleGraph V) :
    G.weightedMeanDist (fun _ ↦ 1) = G.meanDist := by
  rw [weightedMeanDist_def, weightedWienerIndex_def, div_div_div_cancel_right₀ two_ne_zero,
    meanDist_eq_sum_univ_div]
  simp

/-- Half the `c`-weighted sum of vertex weighted transmissions equals `G.weightedWienerIndex c`. -/
theorem weightedWienerIndex_eq_half_sum_weightedTransmission [Fintype V] (G : SimpleGraph V)
    (c : V → ℝ) :
    G.weightedWienerIndex c = (∑ u : V, c u * G.weightedTransmission c u) / 2 := by
  rw [weightedWienerIndex_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [weightedTransmission_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Unordered-pair formulation of `SimpleGraph.weightedWienerIndex` over non-diagonal pairs in
`Sym2 V`. -/
theorem weightedWienerIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℝ) :
    G.weightedWienerIndex c =
      ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag),
        Sym2.lift ⟨fun u v ↦ c u * c v * (G.dist u v : ℝ),
          fun u v ↦ by dsimp only; rw [mul_comm (c u) (c v), G.dist_comm]⟩ s := by
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ c u * c v * (G.dist u v : ℝ),
    fun u v ↦ by dsimp only; rw [mul_comm (c u) (c v), G.dist_comm]⟩
  let P := (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag)
  have hoff_eq : ∑ p ∈ (Finset.univ : Finset V).offDiag, f s(p.1, p.2) =
      ∑ u : V, ∑ v : V, c u * c v * (G.dist u v : ℝ) := by
    have hoff : (Finset.univ : Finset V).offDiag =
        ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
          (fun p ↦ p.1 ≠ p.2) := by ext p; simp
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases huv : u = v <;> simp [huv, f]
  have hfib : ∑ p ∈ (Finset.univ : Finset V).offDiag, f s(p.1, p.2) =
      ∑ s ∈ P, ∑ p ∈ ((Finset.univ : Finset V).offDiag).filter (fun p ↦ s(p.1, p.2) = s),
        f s(p.1, p.2) :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact (Finset.mem_offDiag.mp hp).2.2) _).symm
  have hinner : ∀ s ∈ P,
      ∑ p ∈ ((Finset.univ : Finset V).offDiag).filter (fun p ↦ s(p.1, p.2) = s),
        f s(p.1, p.2) = 2 * f s := fun s hs ↦ by
    induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [P, Sym2.mk_isDiag_iff] using hs
      have hset : ((Finset.univ : Finset V).offDiag).filter (fun p ↦ s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1 ▸ h1.2 ▸ huv, Or.inl h1⟩)
          fun h2 ↦ ⟨h2.1 ▸ h2.2 ▸ huv.symm, Or.inr h2⟩⟩
      rw [hset, Finset.sum_pair (by simp [huv]), congrArg f Sym2.eq_swap, two_mul]
  rw [weightedWienerIndex_def, ← hoff_eq, hfib, Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- Double-sum formulation of `SimpleGraph.weightedMeanDist` without factors of `2`. -/
theorem weightedMeanDist_eq_sum_univ_div [Fintype V] (G : SimpleGraph V) (c : V → ℝ) :
    G.weightedMeanDist c =
      (∑ u : V, ∑ v : V, c u * c v * (G.dist u v : ℝ)) /
        ((∑ v : V, c v) * ((∑ v : V, c v) - 1)) := by
  rw [weightedMeanDist_def, weightedWienerIndex_def, div_div_div_cancel_right₀ two_ne_zero]

/-- Nonnegativity of `SimpleGraph.weightedTransmission` when vertex weights are nonnegative. -/
theorem weightedTransmission_nonneg [Fintype V] (G : SimpleGraph V) {c : V → ℝ}
    (hc : ∀ v : V, 0 ≤ c v) (u : V) :
    0 ≤ G.weightedTransmission c u :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (hc v) (Nat.cast_nonneg _)

/-- Nonnegativity of `SimpleGraph.weightedWienerIndex` when vertex weights are nonnegative. -/
theorem weightedWienerIndex_nonneg [Fintype V] (G : SimpleGraph V) {c : V → ℝ}
    (hc : ∀ v : V, 0 ≤ c v) :
    0 ≤ G.weightedWienerIndex c :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (mul_nonneg (hc u) (hc v)) (Nat.cast_nonneg _)) (by norm_num)

/-- Nonnegativity of `SimpleGraph.weightedMeanDist` when vertex weights are nonnegative and either
total weight is `0` or at least `1`. -/
theorem weightedMeanDist_nonneg [Fintype V] (G : SimpleGraph V) {c : V → ℝ}
    (hc : ∀ v : V, 0 ≤ c v) (hsum : ∑ v : V, c v = 0 ∨ 1 ≤ ∑ v : V, c v) :
    0 ≤ G.weightedMeanDist c := by
  rw [weightedMeanDist_def]
  rcases hsum with h0 | h1
  · simp [h0]
  · refine div_nonneg (G.weightedWienerIndex_nonneg hc) ?_
    have hmul : 0 ≤ (∑ v : V, c v) * ((∑ v : V, c v) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Nonnegativity of `SimpleGraph.weightedMeanDist` whenever every vertex weight is at least `1`.
-/
theorem weightedMeanDist_nonneg_of_one_le [Fintype V] (G : SimpleGraph V) {c : V → ℝ}
    (hc : ∀ v : V, 1 ≤ c v) :
    0 ≤ G.weightedMeanDist c := by
  refine G.weightedMeanDist_nonneg (fun v ↦ by linarith [hc v]) ?_
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · left; simp
  · right
    exact (hc v₀).trans (Finset.single_le_sum (f := c) (fun v _ ↦ by linarith [hc v])
      (Finset.mem_univ v₀))

/-- Graph isomorphisms preserve `SimpleGraph.weightedTransmission`. -/
theorem Iso.weightedTransmission_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : W → ℝ) (u : V) :
    H.weightedTransmission c (e u) = G.weightedTransmission (c ∘ e) u := by
  rw [weightedTransmission_def, weightedTransmission_def]
  exact (Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
    change c (e v) * (G.dist u v : ℝ) = c (e v) * (H.dist (e u) (e v) : ℝ)
    rw [e.dist_eq u v]).symm

/-- Graph isomorphisms preserve `SimpleGraph.weightedWienerIndex`. -/
theorem Iso.weightedWienerIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : W → ℝ) :
    H.weightedWienerIndex c = G.weightedWienerIndex (c ∘ e) := by
  rw [weightedWienerIndex_def, weightedWienerIndex_def]
  congr 1
  exact (Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
      change c (e u) * c (e v) * (G.dist u v : ℝ) =
        c (e u) * c (e v) * (H.dist (e u) (e v) : ℝ)
      rw [e.dist_eq u v]).symm

/-- Graph isomorphisms preserve `SimpleGraph.weightedMeanDist`. -/
theorem Iso.weightedMeanDist_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : W → ℝ) :
    H.weightedMeanDist c = G.weightedMeanDist (c ∘ e) := by
  rw [weightedMeanDist_def, weightedMeanDist_def, e.weightedWienerIndex_eq c]
  have hsum : ∑ w : W, c w = ∑ v : V, (c ∘ e) v :=
    (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
  rw [hsum]

/-- Passing to a connected spanning subgraph `T ≤ G` does not decrease weighted vertex
transmissions when vertex weights are nonnegative. -/
theorem weightedTransmission_le_of_le [Fintype V] {T G : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Connected) {c : V → ℝ} (hc : ∀ v : V, 0 ≤ c v) (u : V) :
    G.weightedTransmission c u ≤ T.weightedTransmission c u :=
  Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((hT u v).dist_anti hTG)) (hc v)

/-- Passing to a connected spanning subgraph `T ≤ G` does not decrease the weighted Wiener index
when vertex weights are nonnegative. -/
theorem weightedWienerIndex_le_of_le [Fintype V] {T G : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Connected) {c : V → ℝ} (hc : ∀ v : V, 0 ≤ c v) :
    G.weightedWienerIndex c ≤ T.weightedWienerIndex c := by
  rw [weightedWienerIndex_def, weightedWienerIndex_def]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((hT u v).dist_anti hTG)) (mul_nonneg (hc u) (hc v))

/-- Passing to a connected spanning subgraph `T ≤ G` does not decrease the weighted mean distance
when vertex weights are nonnegative and either total weight is `0` or at least `1`. -/
theorem weightedMeanDist_le_of_le [Fintype V] {T G : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Connected) {c : V → ℝ} (hc : ∀ v : V, 0 ≤ c v)
    (hsum : ∑ v : V, c v = 0 ∨ 1 ≤ ∑ v : V, c v) :
    G.weightedMeanDist c ≤ T.weightedMeanDist c := by
  rw [weightedMeanDist_def, weightedMeanDist_def]
  rcases hsum with h0 | h1
  · simp [h0]
  · refine div_le_div_of_nonneg_right (weightedWienerIndex_le_of_le hTG hT hc) ?_
    have hmul : 0 ≤ (∑ v : V, c v) * ((∑ v : V, c v) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Adding an edge strictly decreases the weighted Wiener index of a connected spanning subgraph
whenever all vertex weights are strictly positive. -/
theorem weightedWienerIndex_lt_of_lt [Fintype V] {T G : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Connected) (hstrict : ∃ u v : V, G.Adj u v ∧ ¬ T.Adj u v) {c : V → ℝ}
    (hc : ∀ v : V, 0 < c v) :
    G.weightedWienerIndex c < T.weightedWienerIndex c := by
  obtain ⟨u₀, v₀, hadjG, hnadjT⟩ := hstrict
  have hdG : G.dist u₀ v₀ = 1 := dist_eq_one_iff_adj.mpr hadjG
  have hdT : 1 < T.dist u₀ v₀ := hT.one_lt_dist_of_ne_of_not_adj hadjG.ne hnadjT
  have hlt_term : c u₀ * c v₀ * (G.dist u₀ v₀ : ℝ) < c u₀ * c v₀ * (T.dist u₀ v₀ : ℝ) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) (mul_pos (hc u₀) (hc v₀))
  have hle_row : ∀ u : V,
      ∑ v : V, c u * c v * (G.dist u v : ℝ) ≤ ∑ v : V, c u * c v * (T.dist u v : ℝ) := fun u ↦
    Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((hT u v).dist_anti hTG)) (mul_nonneg (hc u).le (hc v).le)
  have hlt_row : ∑ v : V, c u₀ * c v * (G.dist u₀ v : ℝ) <
      ∑ v : V, c u₀ * c v * (T.dist u₀ v : ℝ) :=
    Finset.sum_lt_sum (fun v _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((hT u₀ v).dist_anti hTG)) (mul_nonneg (hc u₀).le (hc v).le))
      ⟨v₀, Finset.mem_univ v₀, hlt_term⟩
  rw [weightedWienerIndex_def, weightedWienerIndex_def]
  exact div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun u _ ↦ hle_row u) ⟨u₀, Finset.mem_univ u₀, hlt_row⟩) (by norm_num)

/-- Adding an edge strictly decreases the weighted mean distance of a connected spanning subgraph
whenever all vertex weights are strictly positive and their sum exceeds `1`. -/
theorem weightedMeanDist_lt_of_lt [Fintype V] {T G : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Connected) (hstrict : ∃ u v : V, G.Adj u v ∧ ¬ T.Adj u v) {c : V → ℝ}
    (hc : ∀ v : V, 0 < c v) (hsum : 1 < ∑ v : V, c v) :
    G.weightedMeanDist c < T.weightedMeanDist c := by
  rw [weightedMeanDist_def, weightedMeanDist_def]
  have hden : 0 < (∑ v : V, c v) * ((∑ v : V, c v) - 1) / 2 := by
    have h1 : 0 < (∑ v : V, c v) - 1 := by linarith
    have h0 : 0 < ∑ v : V, c v := by linarith
    positivity
  exact div_lt_div_of_pos_right (weightedWienerIndex_lt_of_lt hTG hT hstrict hc) hden

/-- Exact shortest-path distance in `SimpleGraph.pathGraph n` via `Nat.dist`. -/
theorem dist_pathGraph_eq {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = Nat.dist i.val j.val := by
  rw [dist_pathGraph, Nat.dist]
  omega

private lemma two_mul_sum_range_sub (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (m - i) = m * (m + 1) := by
  have href : ∑ i ∈ Finset.range m, (m - i) = ∑ k ∈ Finset.range m, (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k ↦ k + 1) m]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; omega
  rw [href, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  cases m with
  | zero => simp
  | succ r =>
    have hid := Finset.sum_range_id_mul_two (r + 1)
    zify at hid ⊢
    rw [Nat.add_sub_cancel] at hid
    linarith

private lemma two_mul_sum_range_natDist (m : ℕ) {a : ℕ} (ha : a < m) :
    2 * ∑ j ∈ Finset.range m, Nat.dist a j + 2 * a * (m - 1 - a) = m * (m - 1) := by
  have hm : m = a + (m - a) := by omega
  conv_lhs => lhs; rhs; rw [hm, Finset.sum_range_add]
  have hleft : 2 * ∑ j ∈ Finset.range a, Nat.dist a j = a * (a + 1) := by
    have hcongr : ∑ j ∈ Finset.range a, Nat.dist a j = ∑ j ∈ Finset.range a, (a - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [Nat.dist_comm]; exact Nat.dist_eq_sub_of_le (by omega)
    rw [hcongr, two_mul_sum_range_sub a]
  have hright : 2 * ∑ d ∈ Finset.range (m - a), Nat.dist a (a + d) = (m - a) * (m - a - 1) := by
    have hcongr : ∑ d ∈ Finset.range (m - a), Nat.dist a (a + d) =
        ∑ d ∈ Finset.range (m - a), d :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [Nat.dist_eq_sub_of_le (Nat.le_add_right a d), Nat.add_sub_cancel_left]
    rw [hcongr, mul_comm, Finset.sum_range_id_mul_two]
  rw [mul_add, hleft, hright]
  have ha1 : 1 ≤ m := by omega
  have ha2 : a ≤ m - 1 := by omega
  have ha3 : a ≤ m := by omega
  have hma : 1 ≤ m - a := by omega
  zify [ha1, ha2, ha3, hma]
  ring

private lemma transmission_pathGraph_zero {n : ℕ} (hn : 0 < n) :
    (pathGraph n).transmission ⟨0, hn⟩ = n * (n - 1) / 2 := by
  have hsum : 2 * (pathGraph n).transmission ⟨0, hn⟩ = n * (n - 1) := by
    rw [transmission_def]
    simp_rw [dist_pathGraph_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.dist 0 j) n]
    simpa using two_mul_sum_range_natDist n hn
  omega

/-- Under constant weight `k`, the weighted transmission of endpoint `0` in `pathGraph n`
(`0 < n`) equals `k * (n * (n - 1) / 2)`. -/
theorem weightedTransmission_pathGraph_zero {n : ℕ} (hn : 0 < n) (k : ℝ) :
    (pathGraph n).weightedTransmission (fun _ ↦ k) ⟨0, hn⟩ =
      k * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have h2 : 2 * (pathGraph n).transmission ⟨0, hn⟩ = n * (n - 1) := by
    rw [transmission_pathGraph_zero hn]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2r : ((2 * (pathGraph n).transmission ⟨0, hn⟩ : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
    congrArg Nat.cast h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at h2r
  push_cast at h2r
  rw [weightedTransmission_def, ← Finset.mul_sum]
  have htr : ((pathGraph n).transmission ⟨0, hn⟩ : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
  simpa [transmission_def] using congrArg (k * ·) htr

/-- Under constant weight `k`, the weighted transmission of endpoint `n - 1` in `pathGraph n`
(`0 < n`) equals `k * (n * (n - 1) / 2)`. -/
theorem weightedTransmission_pathGraph_last {n : ℕ} (hn : 0 < n) (k : ℝ) :
    (pathGraph n).weightedTransmission (fun _ ↦ k) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      k * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hrev : (TauCeti.pathGraphRevIso n) ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext; simp [Fin.val_rev]
  have heq := (TauCeti.pathGraphRevIso n).weightedTransmission_eq (fun _ ↦ k) ⟨0, hn⟩
  rw [hrev] at heq
  exact heq.trans (weightedTransmission_pathGraph_zero hn k)

private lemma three_mul_sum_range_natDist (n : ℕ) :
    3 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Nat.dist i j = (n - 1) * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), Nat.dist i j =
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, Nat.dist i j) + m * (m + 1) := by
      rw [Finset.sum_range_succ]
      have hrow : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), Nat.dist i j =
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, Nat.dist i j) +
            ∑ i ∈ Finset.range m, Nat.dist i m := by
        simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      have hlast : ∑ j ∈ Finset.range (m + 1), Nat.dist m j =
          ∑ j ∈ Finset.range m, Nat.dist j m := by
        rw [Finset.sum_range_succ, Nat.dist_self, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.dist_comm m j
      have hcol : 2 * ∑ i ∈ Finset.range m, Nat.dist i m = m * (m + 1) := by
        have hcongr : ∑ i ∈ Finset.range m, Nat.dist i m = ∑ i ∈ Finset.range m, (m - i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_range] at hi; exact Nat.dist_eq_sub_of_le (by omega)
        rw [hcongr, two_mul_sum_range_sub m]
      linarith [hrow, hlast, hcol]
    rw [hstep, mul_add, ih]
    cases m with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring

/-- Three times the sum of vertex transmissions in `pathGraph n` equals `(n - 1) * n * (n + 1)`.
-/
theorem sum_transmission_pathGraph (n : ℕ) :
    3 * ∑ i : Fin n, (pathGraph n).transmission i = (n - 1) * n * (n + 1) := by
  simp_rw [transmission_def, dist_pathGraph_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin n, Nat.dist i j) n]
  have hinner : ∑ i ∈ Finset.range n, ∑ j : Fin n, Nat.dist i j.val =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Nat.dist i j :=
    Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ Nat.dist i j) n
  rw [hinner]
  exact three_mul_sum_range_natDist n

/-- Under constant weight `k`, the weighted Wiener index of `pathGraph n` equals
`k ^ 2 * ((n - 1) * n * (n + 1) / 6)`. -/
theorem weightedWienerIndex_pathGraph_const (n : ℕ) (k : ℝ) :
    (pathGraph n).weightedWienerIndex (fun _ ↦ k) =
      k ^ 2 * (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6) := by
  have h3 := sum_transmission_pathGraph n
  have h3r : (3 : ℝ) * ∑ i : Fin n, ((pathGraph n).transmission i : ℝ) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by
    have hcast : ((3 * ∑ i : Fin n, (pathGraph n).transmission i : ℕ) : ℝ) =
        (((n - 1) * n * (n + 1) : ℕ) : ℝ) := congrArg Nat.cast h3
    cases n with
    | zero => simp at hcast ⊢
    | succ m =>
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
      simpa using hcast
  have hw : (pathGraph n).weightedWienerIndex (fun _ ↦ k) =
      k ^ 2 * ((∑ i : Fin n, ((pathGraph n).transmission i : ℝ)) / 2) := by
    rw [weightedWienerIndex_def, ← weightedWienerIndex_const_one (pathGraph n),
      weightedWienerIndex_const_one]
    have hmul : ∑ u : Fin n, ∑ v : Fin n, k * k * ((pathGraph n).dist u v : ℝ) =
        k ^ 2 * ∑ u : Fin n, ∑ v : Fin n, ((pathGraph n).dist u v : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hmul, mul_div_assoc]
    simp [transmission_def]
  have hsum_r : ∑ i : Fin n, ((pathGraph n).transmission i : ℝ) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 3 := by linarith
  rw [hw, hsum_r]
  ring

/-- For `2 ≤ n`, the mean distance of `pathGraph n` equals `(n + 1 : ℝ) / 3`. -/
theorem meanDist_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).meanDist = ((n : ℝ) + 1) / 3 := by
  rw [← weightedMeanDist_const_one, weightedMeanDist_def, weightedWienerIndex_pathGraph_const]
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : ∑ _v : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  rw [hsum]
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

end WeightedDistanceBasic

/-! ### 2. Weighted Tree Transmission and Wiener Index Extremality -/

section TreeExtremality

private lemma bridgeReachSet_leaf_compl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z z' : V} (hzz' : T.Adj z z') (huniq : ∀ w : V, T.Adj z w → w = z') :
    T.bridgeReachSet z' z = ({z}ᶜ : Set V) := by
  have hbr := hT.isBridge_of_adj hzz'
  have heq : T.bridgeReachSet z z' = {z} := by
    rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hzz']
    have hempty : T.neighborSet z \ {z'} = ∅ := by
      ext w; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]; exact huniq w
    simp [hempty]
  rw [← hT.connected.preconnected.compl_bridgeReachSet hbr, heq]

private noncomputable def isoInduceComplLeaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z z' : V} (hzz' : T.Adj z z') (huniq : ∀ w : V, T.Adj z w → w = z') :
    (T.induce (T.bridgeReachSet z' z)) ≃g (T.induce ({z}ᶜ : Set V)) where
  toFun x := ⟨x.val, (Set.ext_iff.mp (bridgeReachSet_leaf_compl hT hzz' huniq) _).mp x.property⟩
  invFun y := ⟨y.val, (Set.ext_iff.mp (bridgeReachSet_leaf_compl hT hzz' huniq) _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isTree_induce_compl_leaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z z' : V} (hzz' : T.Adj z z') (huniq : ∀ w : V, T.Adj z w → w = z') :
    (T.induce ({z}ᶜ : Set V)).IsTree :=
  (isoInduceComplLeaf hT hzz' huniq).isTree_iff.mp (hT.isTree_induce_bridgeReachSet z' z)

private lemma dist_induce_compl_leaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z z' : V} (hzz' : T.Adj z z') (huniq : ∀ w : V, T.Adj z w → w = z')
    (a b : ({z}ᶜ : Set V)) :
    (T.induce ({z}ᶜ : Set V)).dist a b = T.dist a.val b.val := by
  let e := isoInduceComplLeaf hT hzz' huniq
  have hd := (hT.isBridge_of_adj hzz'.symm).dist_induce_bridgeReachSet (e.symm a) (e.symm b)
  exact (e.symm.dist_eq a b).symm.trans hd

private lemma dist_leaf_eq_one_add_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z z' : V} (hzz' : T.Adj z z') (huniq : ∀ w : V, T.Adj z w → w = z')
    (x : ({z}ᶜ : Set V)) :
    T.dist z x.val = 1 + (T.induce ({z}ᶜ : Set V)).dist ⟨z', hzz'.ne.symm⟩ x := by
  have heq := bridgeReachSet_leaf_compl hT hzz' huniq
  have hd := (hT.isBridge_of_adj hzz').dist_eq_add_one_add_of_adj hzz'
    (T.self_mem_bridgeReachSet z z') ((Set.ext_iff.mp heq _).mpr x.property)
  rw [dist_self, zero_add] at hd
  rw [hd, dist_induce_compl_leaf hT hzz' huniq]

private lemma sum_eq_add_sum_compl {V : Type*} [Fintype V] [DecidableEq V] (z : V) (f : V → ℝ) :
    ∑ v : V, f v = f z + ∑ x : ({z}ᶜ : Set V), f x.val := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ z)]
  congr 1
  exact (Finset.sum_bij (fun (x : ({z}ᶜ : Set V)) _ ↦ x.val)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma card_compl_singleton_add_one {V : Type*} [Fintype V] [DecidableEq V] (z : V) :
    Fintype.card ({z}ᶜ : Set V) + 1 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun v : V ↦ v = z)
  have h1 : Fintype.card {v : V // v = z} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
  change Fintype.card ({z}ᶜ : Set V) = Fintype.card V - Fintype.card {v : V // v = z} at h
  rw [h1] at h
  omega

private lemma isTree_dist_le_card_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) :
    T.dist u v + 1 ≤ Fintype.card V := by
  rw [← hT.uniquePath_length_eq_dist u v, ← (hT.uniquePath u v).length_support]
  exact (hT.uniquePath_isPath u v).support_nodup.length_le_card

private lemma weightedTransmission_prune_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {z z' w : V} (hzz' : T.Adj z z')
    (huniq : ∀ y : V, T.Adj z y → y = z') (hzw : z ≠ w) {k : ℝ} (hk : 0 < k) {c : V → ℝ}
    (hc : ∀ v : V, k ≤ c v)
    (hih : (T.induce ({z}ᶜ : Set V)).weightedTransmission (fun x ↦ c x.val) ⟨w, hzw.symm⟩ ≤
      (∑ x : ({z}ᶜ : Set V), c x.val) * ((∑ x : ({z}ᶜ : Set V), c x.val) - k) / (2 * k)) :
    T.weightedTransmission c w ≤ (∑ v : V, c v) * ((∑ v : V, c v) - k) / (2 * k) := by
  set S' : ℝ := ∑ x : ({z}ᶜ : Set V), c x.val
  have hS : ∑ v : V, c v = S' + c z := by rw [sum_eq_add_sum_compl z c]; ring
  have htr_split : T.weightedTransmission c w = c z * (T.dist w z : ℝ) +
      (T.induce ({z}ᶜ : Set V)).weightedTransmission (fun x ↦ c x.val) ⟨w, hzw.symm⟩ := by
    rw [weightedTransmission_def, sum_eq_add_sum_compl z (fun v ↦ c v * (T.dist w v : ℝ)),
      weightedTransmission_def]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [dist_induce_compl_leaf hT hzz' huniq ⟨w, hzw.symm⟩ x]
  have hd_le_card : T.dist w z ≤ Fintype.card ({z}ᶜ : Set V) := by
    have := isTree_dist_le_card_sub_one hT w z
    have := card_compl_singleton_add_one z
    omega
  have hS'_ge : (Fintype.card ({z}ᶜ : Set V) : ℝ) * k ≤ S' := by
    calc (Fintype.card ({z}ᶜ : Set V) : ℝ) * k = ∑ _x : ({z}ᶜ : Set V), k := by simp
      _ ≤ S' := Finset.sum_le_sum fun x _ ↦ hc x.val
  have hdist_le : (T.dist w z : ℝ) ≤ S' / k := by
    rw [le_div_iff₀ hk]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le_card) hk.le).trans hS'_ge
  have hcz0 : 0 ≤ c z := hk.le.trans (hc z)
  have hstep : T.weightedTransmission c w ≤ c z * (S' / k) + S' * (S' - k) / (2 * k) := by
    rw [htr_split]
    exact add_le_add (mul_le_mul_of_nonneg_left hdist_le hcz0) hih
  have hgap : (S' + c z) * (S' + c z - k) / (2 * k) -
      (c z * (S' / k) + S' * (S' - k) / (2 * k)) = c z * (c z - k) / (2 * k) := by
    field_simp; ring
  have hczk : 0 ≤ c z - k := sub_nonneg.mpr (hc z)
  have hgap_nonneg : 0 ≤ c z * (c z - k) / (2 * k) := by positivity
  rw [hS]
  linarith

private lemma weightedTransmission_le_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      ∀ {k : ℝ}, 0 < k → ∀ {c : V → ℝ}, (∀ v : V, k ≤ c v) →
      ∀ w : V, T.weightedTransmission c w ≤ (∑ v : V, c v) * ((∑ v : V, c v) - k) / (2 * k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT hcard k hk c hc w
    by_cases hle1 : Fintype.card V ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
      rw [T.weightedTransmission_of_subsingleton]
      have hcw : k ≤ ∑ v : V, c v := (hc w).trans (Finset.single_le_sum (f := c)
        (fun v _ ↦ hk.le.trans (hc v)) (Finset.mem_univ w))
      have hsub : 0 ≤ (∑ v : V, c v) - k := by linarith
      have hsum0 : 0 ≤ ∑ v : V, c v := by linarith
      positivity
    · have hge2 : 2 ≤ Fintype.card V := by omega
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨z, -, hz_max⟩ :=
        Finset.exists_max_image Finset.univ (fun v : V ↦ T.dist w v) Finset.univ_nonempty
      have hzw : z ≠ w := by
        obtain ⟨x, hxw⟩ := exists_ne w
        have hpos : 0 < T.dist w x := hT.connected.pos_dist_of_ne hxw.symm
        have hxle := hz_max x (Finset.mem_univ x)
        intro heq; rw [heq, dist_self] at hxle; omega
      let z' := hT.treeParent w z
      have hzz' : T.Adj z z' := (hT.adj_treeParent hzw).symm
      have huniq : ∀ y : V, T.Adj z y → y = z' := fun y hy ↦ by
        rcases (hT.adj_iff_isChild_or_isChild (o := w)).mp hy with hch | hpar
        · have hdy := (hT.isChild_iff_adj_and_dist_eq.mp hch).2
          have hle := hz_max y (Finset.mem_univ y); omega
        · exact ((hT.treeParent_eq_iff hzw).mpr hpar).symm
      have hcard' := card_compl_singleton_add_one z
      have hT' := isTree_induce_compl_leaf hT hzz' huniq
      exact weightedTransmission_prune_step hT hzz' huniq hzw hk hc
        (ih (Fintype.card ({z}ᶜ : Set V)) (by omega) hT' rfl hk (fun x ↦ hc x.val) ⟨w, hzw.symm⟩)

/-- **Weighted transmission upper bound for trees**: in a finite tree `T` with vertex weights
`c v ≥ k > 0` and total weight `S = ∑ v, c v`, every vertex `w` satisfies
`T.weightedTransmission c w ≤ S * (S - k) / (2 * k)`. -/
theorem IsTree.weightedTransmission_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℝ} (hk : 0 < k) {c : V → ℝ} (hc : ∀ v : V, k ≤ c v) (w : V) :
    T.weightedTransmission c w ≤ (∑ v : V, c v) * ((∑ v : V, c v) - k) / (2 * k) :=
  weightedTransmission_le_aux (Fintype.card V) hT rfl hk hc w

private lemma weightedWienerIndex_prune_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {z z' : V} (hzz' : T.Adj z z')
    (huniq : ∀ w : V, T.Adj z w → w = z') (c : V → ℝ) :
    T.weightedWienerIndex c =
      (T.induce ({z}ᶜ : Set V)).weightedWienerIndex (fun x ↦ c x.val) +
        c z * ((∑ x : ({z}ᶜ : Set V), c x.val) +
          (T.induce ({z}ᶜ : Set V)).weightedTransmission (fun x ↦ c x.val) ⟨z', hzz'.ne.symm⟩) := by
  let V' := ({z}ᶜ : Set V)
  let T' := T.induce V'
  let c' : V' → ℝ := fun x ↦ c x.val
  have hsplit_u := sum_eq_add_sum_compl z (fun u ↦ ∑ v : V, c u * c v * (T.dist u v : ℝ))
  have hrow_z : ∑ v : V, c z * c v * (T.dist z v : ℝ) =
      c z * ((∑ x : V', c' x) + T'.weightedTransmission c' ⟨z', hzz'.ne.symm⟩) := by
    rw [sum_eq_add_sum_compl z (fun v ↦ c z * c v * (T.dist z v : ℝ))]
    simp only [dist_self, Nat.cast_zero, mul_zero, zero_add]
    rw [weightedTransmission_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dist_leaf_eq_one_add_dist hT hzz' huniq x]
    push_cast; dsimp only [c']; ring
  have hrow_rest : ∑ x : V', ∑ v : V, c x.val * c v * (T.dist x.val v : ℝ) =
      (∑ x : V', c' x * c z * (T.dist x.val z : ℝ)) +
        ∑ x : V', ∑ y : V', c' x * c' y * (T'.dist x y : ℝ) := by
    simp_rw [sum_eq_add_sum_compl z (fun v ↦ c _ * c v * (T.dist _ v : ℝ)),
      Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [dist_induce_compl_leaf hT hzz' huniq x y]
  have hcol_z : ∑ x : V', c' x * c z * (T.dist x.val z : ℝ) =
      c z * ((∑ x : V', c' x) + T'.weightedTransmission c' ⟨z', hzz'.ne.symm⟩) := by
    rw [← hrow_z, sum_eq_add_sum_compl z (fun v ↦ c z * c v * (T.dist z v : ℝ))]
    simp only [dist_self, Nat.cast_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [T.dist_comm (u := x.val) (v := z)]; dsimp only [c']; ring
  rw [weightedWienerIndex_def, weightedWienerIndex_def, hsplit_u, hrow_z, hrow_rest, hcol_z]
  ring

private lemma weightedWienerIndex_prune_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {z z' : V} (hzz' : T.Adj z z')
    (huniq : ∀ w : V, T.Adj z w → w = z') {k : ℝ} (hk : 0 < k) {c : V → ℝ} (hc : ∀ v : V, k ≤ c v)
    (hih : (T.induce ({z}ᶜ : Set V)).weightedWienerIndex (fun x ↦ c x.val) ≤
      (∑ x : ({z}ᶜ : Set V), c x.val) * ((∑ x : ({z}ᶜ : Set V), c x.val) ^ 2 - k ^ 2) / (6 * k)) :
    T.weightedWienerIndex c ≤ (∑ v : V, c v) * ((∑ v : V, c v) ^ 2 - k ^ 2) / (6 * k) ∧
    (T.weightedWienerIndex c = (∑ v : V, c v) * ((∑ v : V, c v) ^ 2 - k ^ 2) / (6 * k) →
      c z = k ∧
      (T.induce ({z}ᶜ : Set V)).weightedWienerIndex (fun x ↦ c x.val) =
        (∑ x : ({z}ᶜ : Set V), c x.val) *
          ((∑ x : ({z}ᶜ : Set V), c x.val) ^ 2 - k ^ 2) / (6 * k) ∧
      (T.induce ({z}ᶜ : Set V)).weightedTransmission (fun x ↦ c x.val) ⟨z', hzz'.ne.symm⟩ =
        (∑ x : ({z}ᶜ : Set V), c x.val) * ((∑ x : ({z}ᶜ : Set V), c x.val) - k) / (2 * k)) := by
  let T' := T.induce ({z}ᶜ : Set V)
  let c' : ({z}ᶜ : Set V) → ℝ := fun x ↦ c x.val
  have hT' : T'.IsTree := isTree_induce_compl_leaf hT hzz' huniq
  have hprune := weightedWienerIndex_prune_leaf hT hzz' huniq c
  have htr := hT'.weightedTransmission_le hk (fun x ↦ hc x.val) ⟨z', hzz'.ne.symm⟩
  set S' : ℝ := ∑ x : ({z}ᶜ : Set V), c' x
  have hS : ∑ v : V, c v = S' + c z := by rw [sum_eq_add_sum_compl z c]; ring
  have hS'_pos : 0 < S' := hk.trans_le ((hc z').trans
    (Finset.single_le_sum (f := c') (fun x _ ↦ hk.le.trans (hc x.val))
      (Finset.mem_univ ⟨z', hzz'.ne.symm⟩)))
  have hcz_pos : 0 < c z := hk.trans_le (hc z)
  have hgap : (S' + c z) * ((S' + c z) ^ 2 - k ^ 2) / (6 * k) -
      (S' * (S' ^ 2 - k ^ 2) / (6 * k) + c z * (S' + S' * (S' - k) / (2 * k))) =
      c z * (3 * S' * (c z - k) + (c z - k) * (c z + k)) / (6 * k) := by
    field_simp; ring
  have hczk : 0 ≤ c z - k := sub_nonneg.mpr (hc z)
  have hczpk : 0 < c z + k := by linarith
  have hgap_nonneg :
      0 ≤ c z * (3 * S' * (c z - k) + (c z - k) * (c z + k)) / (6 * k) := by positivity
  have hbound : T.weightedWienerIndex c ≤
      S' * (S' ^ 2 - k ^ 2) / (6 * k) + c z * (S' + S' * (S' - k) / (2 * k)) := by
    rw [hprune]
    exact add_le_add hih (mul_le_mul_of_nonneg_left (add_le_add_right htr S') hcz_pos.le)
  refine ⟨by rw [hS]; linarith, fun heq ↦ ?_⟩
  rw [hprune, hS] at heq
  have htr_term : c z * (S' + T'.weightedTransmission c' ⟨z', hzz'.ne.symm⟩) ≤
      c z * (S' + S' * (S' - k) / (2 * k)) :=
    mul_le_mul_of_nonneg_left (add_le_add_right htr S') hcz_pos.le
  have hgap0 : c z * (3 * S' * (c z - k) + (c z - k) * (c z + k)) / (6 * k) = 0 := by linarith
  have hcz_eq : c z = k := by
    have h6k : (6 * k : ℝ) ≠ 0 := by positivity
    have hnum := (div_eq_zero_iff.mp hgap0).resolve_right h6k
    have hfac := (mul_eq_zero.mp hnum).resolve_left hcz_pos.ne'
    have hfac2 : (c z - k) * (3 * S' + (c z + k)) = 0 := by linarith
    have hsub0 := (mul_eq_zero.mp hfac2).resolve_right (by linarith : 3 * S' + (c z + k) ≠ 0)
    linarith
  have hwi_eq : T'.weightedWienerIndex c' = S' * (S' ^ 2 - k ^ 2) / (6 * k) := by linarith
  have hmul_eq : c z * (S' + T'.weightedTransmission c' ⟨z', hzz'.ne.symm⟩) =
      c z * (S' + S' * (S' - k) / (2 * k)) := by linarith
  have htr_eq : T'.weightedTransmission c' ⟨z', hzz'.ne.symm⟩ = S' * (S' - k) / (2 * k) := by
    have := mul_left_cancel₀ hcz_pos.ne' hmul_eq; linarith
  exact ⟨hcz_eq, hwi_eq, htr_eq⟩

private lemma weightedWienerIndex_le_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      ∀ {k : ℝ}, 0 < k → ∀ {c : V → ℝ}, (∀ v : V, k ≤ c v) →
      T.weightedWienerIndex c ≤
        (∑ v : V, c v) * ((∑ v : V, c v) ^ 2 - k ^ 2) / (6 * k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT hcard k hk c hc
    by_cases hle1 : Fintype.card V ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
      rw [T.weightedWienerIndex_of_subsingleton]
      obtain ⟨v₀⟩ := hT.connected.nonempty
      have hcw : k ≤ ∑ v : V, c v := (hc v₀).trans (Finset.single_le_sum (f := c)
        (fun v _ ↦ hk.le.trans (hc v)) (Finset.mem_univ v₀))
      have hsq : 0 ≤ (∑ v : V, c v) ^ 2 - k ^ 2 := by nlinarith
      have hsum0 : 0 ≤ ∑ v : V, c v := by linarith
      positivity
    · have hge2 : 2 ≤ Fintype.card V := by omega
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨z, hdeg_z⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨z', hzz', huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_z
      have hcard' := card_compl_singleton_add_one z
      have hT' := isTree_induce_compl_leaf hT hzz' huniq
      exact (weightedWienerIndex_prune_step hT hzz' huniq hk hc
        (ih (Fintype.card ({z}ᶜ : Set V)) (by omega) hT' rfl hk (fun x ↦ hc x.val))).1

/-- **Weighted Wiener index upper bound for trees**: in a finite tree `T` with vertex weights
`c v ≥ k > 0` and total weight `S = ∑ v, c v`,
`T.weightedWienerIndex c ≤ S * (S ^ 2 - k ^ 2) / (6 * k)`. -/
theorem IsTree.weightedWienerIndex_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℝ} (hk : 0 < k) {c : V → ℝ} (hc : ∀ v : V, k ≤ c v) :
    T.weightedWienerIndex c ≤ (∑ v : V, c v) * ((∑ v : V, c v) ^ 2 - k ^ 2) / (6 * k) :=
  weightedWienerIndex_le_aux (Fintype.card V) hT rfl hk hc

private lemma pathGraph_degree_le_two (m : ℕ) (i : Fin m) : (pathGraph m).degree i ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsplit : (pathGraph m).neighborFinset i =
      ((pathGraph m).neighborFinset i).filter (fun j : Fin m ↦ j.val < i.val) ∪
      ((pathGraph m).neighborFinset i).filter (fun j : Fin m ↦ i.val < j.val) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
    constructor
    · intro hadj
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact (hadj.ne (Fin.ext heq.symm)).elim
      · exact Or.inr ⟨hadj, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hle1 : (((pathGraph m).neighborFinset i).filter (fun j : Fin m ↦ j.val < i.val)).card ≤
      1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, mem_neighborFinset, pathGraph_adj] at ha hb; ext; omega
  have hle2 : (((pathGraph m).neighborFinset i).filter (fun j : Fin m ↦ i.val < j.val)).card ≤
      1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, mem_neighborFinset, pathGraph_adj] at ha hb; ext; omega
  rw [hsplit]
  exact (Finset.card_union_le _ _).trans (by omega)

private lemma pathGraph_degree_endpoint_le_one {m : ℕ} (i : Fin m)
    (hi : i.val = 0 ∨ i.val = m - 1) : (pathGraph m).degree i ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [mem_neighborFinset, pathGraph_adj] at ha hb
  have ha_lt := a.isLt; have hb_lt := b.isLt
  ext; rcases hi with h0 | hlast <;> omega

private lemma degree_induce_compl_leaf_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {z z' : V} (hzz' : T.Adj z z')
    (huniq : ∀ w : V, T.Adj z w → w = z') (v : ({z}ᶜ : Set V)) :
    T.degree v.val = (T.induce ({z}ᶜ : Set V)).degree v + if v.val = z' then 1 else 0 := by
  let T' := T.induce ({z}ᶜ : Set V)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  split_ifs with hv
  · have hz_mem : z ∈ T.neighborFinset v.val := (mem_neighborFinset T v.val z).mpr (hv ▸ hzz'.symm)
    rw [← Finset.card_erase_add_one hz_mem]
    congr 1
    exact Finset.card_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun u hu ↦ (mem_neighborFinset T' v _).mpr
        ((mem_neighborFinset T v.val u).mp (Finset.mem_erase.mp hu).2))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.val, Finset.mem_erase.mpr ⟨w.property,
        (mem_neighborFinset T v.val w.val).mpr ((mem_neighborFinset T' v w).mp hw)⟩, rfl⟩)
  · rw [add_zero]
    exact Finset.card_bij (fun w hw ↦ ⟨w, fun heq ↦ hv (huniq v.val ((heq ▸
        (mem_neighborFinset T v.val w).mp hw).symm))⟩)
      (fun w hw ↦ (mem_neighborFinset T' v _).mpr ((mem_neighborFinset T v.val w).mp hw))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.val, (mem_neighborFinset T v.val w.val).mpr
          ((mem_neighborFinset T' v w).mp hw),
        rfl⟩)

private lemma weightedWienerIndex_eq_imp_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      ∀ {k : ℝ}, 0 < k → ∀ {c : V → ℝ}, (∀ v : V, k ≤ c v) →
      T.weightedWienerIndex c = (∑ v : V, c v) * ((∑ v : V, c v) ^ 2 - k ^ 2) / (6 * k) →
      Nonempty (T ≃g pathGraph (Fintype.card V)) ∧ ∀ v : V, c v = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT hcard k hk c hc heq
    by_cases hle1 : Fintype.card V ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hcard1 : Fintype.card V = 1 := by
        have := Fintype.card_pos_iff.mpr hT.connected.nonempty; omega
      obtain ⟨v₀⟩ := hT.connected.nonempty
      have hcw : ∑ v : V, c v = c v₀ := by
        rw [Finset.sum_eq_single v₀]
        · intro v _ hv; exact absurd (Subsingleton.elim v v₀) hv
        · intro h; exact absurd (Finset.mem_univ v₀) h
      rw [T.weightedWienerIndex_of_subsingleton, hcw] at heq
      have hnum0 : c v₀ * (c v₀ ^ 2 - k ^ 2) = 0 := by
        rw [eq_comm, div_eq_zero_iff] at heq
        exact heq.resolve_right (by positivity : 6 * k ≠ 0)
      have h1 : c v₀ ^ 2 - k ^ 2 = 0 :=
        (mul_eq_zero.mp hnum0).resolve_left (hk.trans_le (hc v₀)).ne'
      have hck : c v₀ = k := by nlinarith [hc v₀]
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      have : Subsingleton (Fin (Fintype.card V)) := by rw [hcard1]; infer_instance
      exact ⟨⟨⟨e, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩⟩,
        fun v ↦ (Subsingleton.elim v v₀).symm ▸ hck⟩
    · have hge2 : 2 ≤ Fintype.card V := by omega
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨z, hdeg_z⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨z', hzz', huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_z
      have hT' := isTree_induce_compl_leaf hT hzz' huniq
      have hcard' := card_compl_singleton_add_one z
      obtain ⟨hcz_eq, hwi_eq, htr_eq⟩ := (weightedWienerIndex_prune_step hT hzz' huniq hk hc
        (hT'.weightedWienerIndex_le hk (fun x ↦ hc x.val))).2 heq
      obtain ⟨⟨e'⟩, hc'⟩ := ih (Fintype.card ({z}ᶜ : Set V)) (by omega) hT' rfl hk
        (fun x ↦ hc x.val) hwi_eq
      have hconst : ∀ v : V, c v = k := fun v ↦ by
        by_cases hv : v = z
        · exact hv ▸ hcz_eq
        · exact hc' ⟨v, hv⟩
      refine ⟨?_, hconst⟩
      let m := Fintype.card ({z}ᶜ : Set V)
      let i₀ : Fin m := e' ⟨z', hzz'.ne.symm⟩
      have hS'_eq : ∑ x : ({z}ᶜ : Set V), c x.val = (m : ℝ) * k := by
        calc ∑ x : ({z}ᶜ : Set V), c x.val = ∑ _x : ({z}ᶜ : Set V), k :=
              Finset.sum_congr rfl fun x _ ↦ hc' x
          _ = (m : ℝ) * k := by simp [m]
      have htr_path : k * ∑ j : Fin m, ((pathGraph m).dist i₀ j : ℝ) =
          k * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by
        have he_tr := (e'.symm.weightedTransmission_eq (fun x ↦ c x.val) i₀).symm
        simp only [i₀, e'.symm_apply_apply] at he_tr
        have hcomp : (fun x : ({z}ᶜ : Set V) ↦ c x.val) ∘ e'.symm = fun _ : Fin m ↦ k :=
          funext fun j ↦ hc' (e'.symm j)
        rw [hcomp] at he_tr
        conv_lhs at he_tr => rw [weightedTransmission_def, ← Finset.mul_sum]
        rw [he_tr, htr_eq, hS'_eq]
        have hk0 : k ≠ 0 := hk.ne'
        field_simp
      have hsum_nat : 2 * ∑ j : Fin m, (pathGraph m).dist i₀ j = m * (m - 1) := by
        have hsum_r : ∑ j : Fin m, ((pathGraph m).dist i₀ j : ℝ) =
            (m : ℝ) * ((m : ℝ) - 1) / 2 := mul_left_cancel₀ hk.ne' htr_path
        have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr hT'.connected.nonempty
        have h2r : (2 : ℝ) * ((∑ j : Fin m, (pathGraph m).dist i₀ j : ℕ) : ℝ) =
            ((m * (m - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hm1]; push_cast; linarith
        exact_mod_cast h2r
      have hdist_eq := hsum_nat
      simp_rw [dist_pathGraph_eq] at hdist_eq
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.dist i₀.val j) m] at hdist_eq
      have hrem := two_mul_sum_range_natDist m i₀.isLt
      have hprod0 : 2 * i₀.val * (m - 1 - i₀.val) = 0 := by omega
      have hi₀_end : i₀.val = 0 ∨ i₀.val = m - 1 := by
        have hlt : i₀.val < m := i₀.isLt
        rcases mul_eq_zero.mp hprod0 with h0 | h1 <;> [left; right] <;> omega
      have hdeg_z' : (T.induce ({z}ᶜ : Set V)).degree ⟨z', hzz'.ne.symm⟩ ≤ 1 := by
        rw [← e'.degree_eq ⟨z', hzz'.ne.symm⟩]
        exact pathGraph_degree_endpoint_le_one i₀ hi₀_end
      have hdeg_le_two : ∀ v : V, T.degree v ≤ 2 := fun v ↦ by
        by_cases hv : v = z
        · subst hv; omega
        · rw [degree_induce_compl_leaf_eq hzz' huniq ⟨v, hv⟩]
          split_ifs with hv'
          · rw [show (⟨v, hv⟩ : ({z}ᶜ : Set V)) = ⟨z', hzz'.ne.symm⟩ from Subtype.ext hv']
            omega
          · rw [add_zero, ← e'.degree_eq ⟨v, hv⟩]
            exact pathGraph_degree_le_two m (e' ⟨v, hv⟩)
      exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg_le_two

/-- **Equality characterization for weighted tree Wiener index**: in a finite tree `T` with
vertex weights `c v ≥ k > 0` and total weight `S = ∑ v, c v`, equality
`T.weightedWienerIndex c = S * (S ^ 2 - k ^ 2) / (6 * k)` holds if and only if `T` is isomorphic
to `pathGraph (Fintype.card V)` and `c v = k` for every vertex `v`. -/
theorem IsTree.weightedWienerIndex_eq_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℝ} (hk : 0 < k) {c : V → ℝ} (hc : ∀ v : V, k ≤ c v) :
    T.weightedWienerIndex c = (∑ v : V, c v) * ((∑ v : V, c v) ^ 2 - k ^ 2) / (6 * k) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) ∧ ∀ v : V, c v = k := by
  refine ⟨weightedWienerIndex_eq_imp_aux (Fintype.card V) hT rfl hk hc, ?_⟩
  rintro ⟨⟨e⟩, hconst⟩
  have hcomp : c ∘ e.symm = fun _ : Fin (Fintype.card V) ↦ k := funext fun j ↦ hconst (e.symm j)
  have heq := e.symm.weightedWienerIndex_eq c
  rw [hcomp, weightedWienerIndex_pathGraph_const] at heq
  have hS : ∑ v : V, c v = (Fintype.card V : ℝ) * k := by
    calc ∑ v : V, c v = ∑ _v : V, k := Finset.sum_congr rfl fun v _ ↦ hconst v
      _ = (Fintype.card V : ℝ) * k := by simp
  rw [heq, hS]
  have hk0 : k ≠ 0 := hk.ne'
  field_simp; ring

end TreeExtremality

/-! ### 3. Weighted and Unweighted Mean Distance Bounds for Connected Graphs -/

section ConnectedBounds

private lemma weightedMeanDist_bound_gap {k N S : ℝ} (hk : 1 ≤ k) (hS1 : 1 < S) (hSN : S ≤ N) :
    (S ^ 2 - k ^ 2) / (3 * k * (S - 1)) ≤
      (N - k) / (N - 1) * ((N + k) / (3 * k)) ∧
    ((S ^ 2 - k ^ 2) / (3 * k * (S - 1)) =
      (N - k) / (N - 1) * ((N + k) / (3 * k)) ↔ S = N) := by
  have hk0 : 0 < k := by linarith
  have hS_sub : 0 < S - 1 := by linarith
  have hN_sub : 0 < N - 1 := by linarith
  have hdiff : (N - k) / (N - 1) * ((N + k) / (3 * k)) - (S ^ 2 - k ^ 2) / (3 * k * (S - 1)) =
      (N - S) * ((N - 1) * (S - 1) + (k ^ 2 - 1)) / (3 * k * (N - 1) * (S - 1)) := by
    field_simp; ring
  have hfac_pos : 0 < (N - 1) * (S - 1) + (k ^ 2 - 1) := by
    have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith
    have hns : 0 < (N - 1) * (S - 1) := mul_pos hN_sub hS_sub
    linarith
  have hden_pos : 0 < 3 * k * (N - 1) * (S - 1) := by positivity
  refine ⟨?_, ?_⟩
  · have hns0 : 0 ≤ N - S := sub_nonneg.mpr hSN
    have hnonneg :
        0 ≤ (N - S) * ((N - 1) * (S - 1) + (k ^ 2 - 1)) / (3 * k * (N - 1) * (S - 1)) := by
      positivity
    linarith
  · constructor
    · intro heq
      have h0 : (N - S) * ((N - 1) * (S - 1) + (k ^ 2 - 1)) / (3 * k * (N - 1) * (S - 1)) = 0 :=
        by linarith
      have hnum0 := (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      have hns0 : N - S = 0 := (mul_eq_zero.mp hnum0).resolve_right hfac_pos.ne'
      linarith
    · intro hEq; subst hEq; field_simp; ring

/-- **Weighted mean distance upper bound**: for any finite connected simple graph `G`, positive
integers `k, N : ℕ` with `k ∣ N`, and vertex weights `c : V → ℝ` satisfying `k ≤ c v` for all
`v` and `∑ v, c v ≤ N`,
`G.weightedMeanDist c ≤ ((N : ℝ) - k) / (N - 1) * ((N + k) / (3 * k))`. -/
theorem Connected.weightedMeanDist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (hdvd : k ∣ N)
    {c : V → ℝ} (hc_ge : ∀ v : V, (k : ℝ) ≤ c v) (hsum_le : ∑ v : V, c v ≤ (N : ℝ)) :
    G.weightedMeanDist c ≤
      ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) * (((N : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) := by
  have hk_le_N : k ≤ N := Nat.le_of_dvd hN hdvd
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkN_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le_N
  set S : ℝ := ∑ v : V, c v
  by_cases hS1 : S ≤ 1
  · have hcard_mul : (Fintype.card V : ℝ) * (k : ℝ) ≤ S := by
      calc (Fintype.card V : ℝ) * (k : ℝ) = ∑ _v : V, (k : ℝ) := by simp
        _ ≤ ∑ v : V, c v := Finset.sum_le_sum fun v _ ↦ hc_ge v
    have hcard_le1 : Fintype.card V ≤ 1 := by
      have hcard_r : (Fintype.card V : ℝ) ≤ 1 := by nlinarith
      exact_mod_cast hcard_r
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard_le1
    rw [G.weightedMeanDist_of_subsingleton]
    rcases eq_or_lt_of_le (show 1 ≤ N from hN) with hN1 | hN2
    · subst hN1; have hk1' : k = 1 := by omega
      subst hk1'; simp
    · have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hsub1 : 0 ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr hkN_r
      have hsub2 : 0 < (N : ℝ) - 1 := by linarith
      have hadd : 0 < (N : ℝ) + (k : ℝ) := by linarith
      positivity
  · push Not at hS1
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hc0 : ∀ v : V, 0 ≤ c v := fun v ↦ by linarith [hc_ge v]
    have hle_T : G.weightedMeanDist c ≤ T.weightedMeanDist c :=
      weightedMeanDist_le_of_le hTG hT.connected hc0 (Or.inr hS1.le)
    have hW_le := hT.weightedWienerIndex_le hk_pos hc_ge
    have hden_pos : 0 < S * (S - 1) / 2 := by
      have : 0 < S - 1 := by linarith
      have : 0 < S := by linarith
      positivity
    have hT_le_S : T.weightedMeanDist c ≤ (S ^ 2 - (k : ℝ) ^ 2) / (3 * (k : ℝ) * (S - 1)) := by
      rw [weightedMeanDist_def, div_le_iff₀ hden_pos]
      refine hW_le.trans_eq ?_
      have hS0 : S ≠ 0 := by linarith
      have hS1' : S - 1 ≠ 0 := by linarith
      field_simp; ring
    exact hle_T.trans (hT_le_S.trans (weightedMeanDist_bound_gap hk1 hS1 hsum_le).1)

/-- **Equality characterization for weighted mean distance**: under the hypotheses of
`SimpleGraph.Connected.weightedMeanDist_le` together with `1 < ∑ v, c v`, equality holds if and
only if `G` is isomorphic to `pathGraph (Fintype.card V)`, every weight equals `k`, and the total
weight equals `N`. -/
theorem Connected.weightedMeanDist_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (hdvd : k ∣ N)
    {c : V → ℝ} (hc_ge : ∀ v : V, (k : ℝ) ≤ c v) (hsum_le : ∑ v : V, c v ≤ (N : ℝ))
    (hsum_gt : 1 < ∑ v : V, c v) :
    G.weightedMeanDist c =
        ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) * (((N : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∧
        (∀ v : V, c v = (k : ℝ)) ∧ ∑ v : V, c v = (N : ℝ) := by
  have hk_le_N : k ≤ N := Nat.le_of_dvd hN hdvd
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set S : ℝ := ∑ v : V, c v
  have hS0 : 0 < S := by linarith
  have hS1_sub : 0 < S - 1 := by linarith
  have hden_pos : 0 < S * (S - 1) / 2 := by positivity
  constructor
  · intro heq
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hc0 : ∀ v : V, 0 ≤ c v := fun v ↦ by linarith [hc_ge v]
    have hle_T : G.weightedMeanDist c ≤ T.weightedMeanDist c :=
      weightedMeanDist_le_of_le hTG hT.connected hc0 (Or.inr hsum_gt.le)
    have hW_le := hT.weightedWienerIndex_le hk_pos hc_ge
    have hT_le_S : T.weightedMeanDist c ≤ (S ^ 2 - (k : ℝ) ^ 2) / (3 * (k : ℝ) * (S - 1)) := by
      rw [weightedMeanDist_def, div_le_iff₀ hden_pos]
      refine hW_le.trans_eq ?_; field_simp; ring
    have hgap := weightedMeanDist_bound_gap hk1 hsum_gt hsum_le
    have hS_eq_N : S = (N : ℝ) := hgap.2.mp (le_antisymm hgap.1 (by linarith))
    have hT_eq_S : T.weightedMeanDist c = (S ^ 2 - (k : ℝ) ^ 2) / (3 * (k : ℝ) * (S - 1)) := by
      linarith
    have hW_eq : T.weightedWienerIndex c = S * (S ^ 2 - (k : ℝ) ^ 2) / (6 * (k : ℝ)) := by
      have heq_mul := congrArg (· * (S * (S - 1) / 2)) hT_eq_S
      rw [weightedMeanDist_def, div_mul_cancel₀ _ hden_pos.ne'] at heq_mul
      rw [heq_mul]; field_simp; ring
    obtain ⟨⟨e⟩, hc_eq⟩ := (hT.weightedWienerIndex_eq_iff hk_pos hc_ge).mp hW_eq
    have hTG_eq : T = G := by
      by_contra hne
      have hstrict : ∃ u v : V, G.Adj u v ∧ ¬ T.Adj u v := by
        by_contra hno; push Not at hno
        exact hne (le_antisymm hTG (fun u v huv ↦ hno u v huv))
      have hc_pos : ∀ v : V, 0 < c v := fun v ↦ by linarith [hc_ge v]
      have hlt := weightedMeanDist_lt_of_lt hTG hT.connected hstrict hc_pos hsum_gt
      linarith
    exact ⟨⟨hTG_eq ▸ e⟩, hc_eq, hS_eq_N⟩
  · rintro ⟨⟨e⟩, hc_eq, hS_eq_N⟩
    have hcomp : c ∘ e.symm = fun _ : Fin (Fintype.card V) ↦ (k : ℝ) :=
      funext fun j ↦ hc_eq (e.symm j)
    have heq := e.symm.weightedMeanDist_eq c
    rw [hcomp] at heq
    have hN_eq : (N : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
      calc (N : ℝ) = ∑ v : V, c v := hS_eq_N.symm
        _ = ∑ _v : V, (k : ℝ) := Finset.sum_congr rfl fun v _ ↦ hc_eq v
        _ = (Fintype.card V : ℝ) * (k : ℝ) := by simp
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := hS_eq_N ▸ hsum_gt
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    rw [heq, weightedMeanDist_def, weightedWienerIndex_pathGraph_const]
    have hsum_path : ∑ _i : Fin (Fintype.card V), (k : ℝ) = (N : ℝ) := by simpa using hN_eq.symm
    rw [hsum_path, show (Fintype.card V : ℝ) = (N : ℝ) / (k : ℝ) from by field_simp; linarith]
    field_simp; ring

/-- **Upper bound on unweighted mean distance**: every finite connected simple
graph `G` on `V` satisfies `G.meanDist ≤ (Fintype.card V + 1 : ℝ) / 3`. -/
theorem Connected.meanDist_le_card_add_one_div_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.meanDist ≤ (Fintype.card V + 1 : ℝ) / 3 := by
  by_cases hle1 : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    rw [G.meanDist_of_subsingleton]; positivity
  · have hge2 : 2 ≤ Fintype.card V := by omega
    have h := hG.weightedMeanDist_le (k := 1) (N := Fintype.card V) Nat.one_pos
      (by omega) (one_dvd _) (c := fun _ ↦ 1) (fun _ ↦ by norm_num) (by simp)
    rw [weightedMeanDist_const_one] at h
    have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hge2
      linarith
    refine h.trans_eq ?_
    push_cast; field_simp

/-- **Equality characterization for unweighted mean distance**: a finite connected simple graph `G`
on `|V| ≥ 2` vertices satisfies `G.meanDist = (Fintype.card V + 1 : ℝ) / 3` if and only if `G`
is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem Connected.meanDist_eq_card_add_one_div_three_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.meanDist = (Fintype.card V + 1 : ℝ) / 3 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have hgt1 : (1 : ℝ) < ∑ _v : V, (1 : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    simpa using (by linarith : (1 : ℝ) < (Fintype.card V : ℝ))
  have hiff := hG.weightedMeanDist_eq_iff (k := 1) (N := Fintype.card V) Nat.one_pos
    (by omega) (one_dvd _) (c := fun _ ↦ 1) (fun _ ↦ by norm_num) (by simp) hgt1
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hrhs : ((Fintype.card V : ℝ) - ((1 : ℕ) : ℝ)) / ((Fintype.card V : ℝ) - 1) *
      (((Fintype.card V : ℝ) + ((1 : ℕ) : ℝ)) / (3 * ((1 : ℕ) : ℝ))) =
      (Fintype.card V + 1 : ℝ) / 3 := by
    push_cast; field_simp
  rw [weightedMeanDist_const_one, hrhs] at hiff
  simpa using hiff

end ConnectedBounds

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive equality witness for `Connected.meanDist_eq_card_add_one_div_three_iff`:
`pathGraph 4` is connected with `meanDist = 5 / 3 = (4 + 1) / 3`. -/
theorem meanDist_pathGraph_four_witness :
    (pathGraph 4).Connected ∧ (pathGraph 4).meanDist = 5 / 3 ∧
      (pathGraph 4).meanDist = (Fintype.card (Fin 4) + 1 : ℝ) / 3 := by
  have hmean : (pathGraph 4).meanDist = 5 / 3 := by
    rw [meanDist_pathGraph (by decide)]; norm_num
  refine ⟨connected_pathGraph_add_one 3, hmean, ?_⟩
  rw [hmean, Fintype.card_fin]; norm_num

/-- Strict-inequality witness: `cycleGraph 4` is connected with `meanDist = 4 / 3 < 5 / 3` and is
not isomorphic to `pathGraph 4`. -/
theorem meanDist_cycleGraph_four_lt_witness :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).meanDist = 4 / 3 ∧
      (cycleGraph 4).meanDist < (Fintype.card (Fin 4) + 1 : ℝ) / 3 ∧
      ¬ Nonempty (cycleGraph 4 ≃g pathGraph (Fintype.card (Fin 4))) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hmean : (cycleGraph 4).meanDist = 4 / 3 := meanDist_cycleGraph_four
  have hlt : (cycleGraph 4).meanDist < (Fintype.card (Fin 4) + 1 : ℝ) / 3 := by
    rw [hmean, Fintype.card_fin]; norm_num
  have hniso : ¬ Nonempty (cycleGraph 4 ≃g pathGraph (Fintype.card (Fin 4))) := fun hiso ↦ by
    have heq := (hconn.meanDist_eq_card_add_one_div_three_iff (by simp)).mpr hiso
    linarith
  exact ⟨hconn, hmean, hlt, hniso⟩

/-- Sharpness witness for `∑ v, c v = N` in `Connected.weightedMeanDist_eq_iff`: on `pathGraph 2`
with `k = 1`, `N = 3`, and constant weights `c ≡ 1`, we have `1 < ∑ c < 3`, `c ≡ k`, and
`pathGraph 2 ≃g pathGraph 2`, yet `weightedMeanDist = 1 < 4 / 3`. -/
theorem weightedMeanDist_pathGraph_two_strict_sum_witness :
    let c : Fin 2 → ℝ := fun _ ↦ 1
    (pathGraph 2).Connected ∧ 0 < 1 ∧ 0 < 3 ∧ 1 ∣ 3 ∧ (∀ v : Fin 2, (1 : ℝ) ≤ c v) ∧
      ∑ v : Fin 2, c v < (3 : ℝ) ∧ 1 < ∑ v : Fin 2, c v ∧
      Nonempty (pathGraph 2 ≃g pathGraph (Fintype.card (Fin 2))) ∧ (∀ v : Fin 2, c v = 1) ∧
      (pathGraph 2).weightedMeanDist c = 1 ∧
      (pathGraph 2).weightedMeanDist c <
        ((3 : ℝ) - 1) / ((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 * 1)) := by
  intro c
  have hmean : (pathGraph 2).weightedMeanDist c = 1 := by
    dsimp only [c]
    rw [weightedMeanDist_const_one, meanDist_pathGraph (by decide)]
    norm_num
  refine ⟨connected_pathGraph_add_one 1, Nat.one_pos, by decide, one_dvd 3,
    fun _ ↦ le_rfl, ?_, ?_, ⟨Iso.refl⟩, fun _ ↦ rfl, hmean, ?_⟩ <;>
    simp [c, hmean] <;> norm_num

/-- Sharpness witness for `∀ v, c v = k` in `Connected.weightedMeanDist_eq_iff`: on `pathGraph 2`
with `k = 1`, `N = 3`, and non-constant weights `c 0 = 1`, `c 1 = 2`, we have `∑ c = 3 = N`, yet
`weightedMeanDist = 2 / 3 < 4 / 3`. -/
theorem weightedMeanDist_pathGraph_two_nonconst_weight_witness :
    let c : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 else 2
    (pathGraph 2).Connected ∧ 0 < 1 ∧ 0 < 3 ∧ 1 ∣ 3 ∧ (∀ v : Fin 2, (1 : ℝ) ≤ c v) ∧
      ∑ v : Fin 2, c v = 3 ∧ 1 < ∑ v : Fin 2, c v ∧
      Nonempty (pathGraph 2 ≃g pathGraph (Fintype.card (Fin 2))) ∧ ¬ (∀ v : Fin 2, c v = 1) ∧
      (pathGraph 2).weightedMeanDist c = 2 / 3 ∧
      (pathGraph 2).weightedMeanDist c <
        ((3 : ℝ) - 1) / ((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 * 1)) := by
  intro c
  have hge : ∀ v : Fin 2, (1 : ℝ) ≤ c v := fun v ↦ by fin_cases v <;> simp [c]
  have hsum : ∑ v : Fin 2, c v = 3 := by rw [Fin.sum_univ_two]; norm_num [c]
  have hwi : (pathGraph 2).weightedWienerIndex c = 2 := by
    rw [weightedWienerIndex_def]
    simp only [Fin.sum_univ_two, dist_pathGraph_eq]
    norm_num [c, Nat.dist]
  have hmean : (pathGraph 2).weightedMeanDist c = 2 / 3 := by
    rw [weightedMeanDist_def, hwi, hsum]; norm_num
  have hnot : ¬ (∀ v : Fin 2, c v = 1) := fun h ↦ by
    have h1 := h 1; norm_num [c] at h1
  refine ⟨connected_pathGraph_add_one 1, Nat.one_pos, by decide, one_dvd 3, hge, hsum,
    by linarith, ⟨Iso.refl⟩, hnot, hmean, ?_⟩
  rw [hmean]; norm_num

/-- Sharpness witness for `2 ≤ Fintype.card V` in
`Connected.meanDist_eq_card_add_one_div_three_iff`: `pathGraph 1` is connected and isomorphic to
`pathGraph 1`, yet has `meanDist = 0 ≠ (1 + 1) / 3`. -/
theorem not_meanDist_pathGraph_one_eq_card_add_one_div_three :
    Fintype.card (Fin 1) = 1 ∧ (pathGraph 1).Connected ∧
      (pathGraph 1).meanDist = 0 ∧
      (pathGraph 1).meanDist ≠ (Fintype.card (Fin 1) + 1 : ℝ) / 3 := by
  refine ⟨Fintype.card_fin 1, connected_pathGraph_add_one 0,
    (pathGraph 1).meanDist_of_subsingleton, ?_⟩
  rw [(pathGraph 1).meanDist_of_subsingleton, Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
