module

public import PaperLib.Combinatorics.EdgeColoring.BalancedMatching
public import PaperLib.Combinatorics.SimpleGraph.HFactor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Field

/-!
# Factor Deviation and Balanced $K_2$-Factor Formulations

This module builds on the canonical colour-balanced edge-labeling and matching-discrepancy
framework in `PaperLib.Combinatorics.EdgeColoring.BalancedMatching` (which provides
`SimpleGraph.EdgeLabeling.subgraphColorCount`, `SimpleGraph.EdgeLabeling.IsEdgeCountBalanced`,
and `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`), develops the $L^1$ color-count factor
deviation `SimpleGraph.EdgeLabeling.factorDeviation`, bridges `1`-factors / $K_2$-factors with
`SimpleGraph.Subgraph.IsPerfectMatching` and `matchingDiscrepancy`, derives the $1$-factor and
$K_2$-factor equivalences of the Pardey–Rautenbach conjecture, and establishes $1$-color and
$K_4$ exact-balance witnesses.

## Main declarations

- **Factor deviation & matching-discrepancy bridge**:
  `SimpleGraph.EdgeLabeling.factorDeviation`,
  `SimpleGraph.EdgeLabeling.factorDeviation_def`,
  `SimpleGraph.EdgeLabeling.factorDeviation_nonneg`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_zero_iff`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_of_isSpanningHFactor`,
  `SimpleGraph.EdgeLabeling.factorDeviation_spanningCoe_eq_matchingDiscrepancy`.
- **`1`-factor / perfect-matching bridge**:
  `SimpleGraph.Subgraph.IsPerfectMatching.isKFactor_one_spanningCoe`,
  `SimpleGraph.isKFactor_one_iff_exists_isPerfectMatching`.
- **Conjecture & witnesses**: `SimpleGraph.BalancedPerfectMatchingConjecture` (consolidated onto
  `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`; Pardey & Rautenbach,
  *Discrete Math.* 345 (2022), 112701),
  `SimpleGraph.balancedPerfectMatchingConjecture_iff_pardeyRautenbachConjecture`,
  `SimpleGraph.balancedPerfectMatchingConjecture_def`,
  `SimpleGraph.balancedPerfectMatchingConjecture_iff`,
  `SimpleGraph.balancedPerfectMatchingConjecture_iff_isSpanningHFactor`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_zero_of_unique`,
  `SimpleGraph.EdgeLabeling.factorDeviation_eq_zero_of_isSpanningHFactor_fin_one`,
  `SimpleGraph.exists_isKFactor_one_factorDeviation_eq_zero_fin_one`,
  `SimpleGraph.witness_balanced_top_fin_four`.

## References

- J. Pardey and D. Rautenbach, *Almost color-balanced perfect matchings in color-balanced complete
  graphs*, Discrete Math. 345 (2022), no. 2, 112701.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 3rd ed., Wiley, 2008.
* Agnijo Banerjee, Lawrence Hollom, *Uniformly balanced $H$-factors in multicoloured complete
  graphs*, arXiv:2601.18789 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

namespace EdgeLabeling

section FactorDeviation

variable {V W K : Type*} {G : SimpleGraph V}

/-- The $L^1$ color-count deviation of a subgraph `F : SimpleGraph V` under a finite-palette edge
labeling `C : G.EdgeLabeling K`. -/
noncomputable def factorDeviation [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) : ℝ :=
  ∑ i : K, |(C.subgraphColorCount F i : ℝ) - (F.edgeSet.ncard : ℝ) / Fintype.card K|

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.factorDeviation`. -/
theorem factorDeviation_def [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) :
    C.factorDeviation F =
      ∑ i : K, |(C.subgraphColorCount F i : ℝ) - (F.edgeSet.ncard : ℝ) / Fintype.card K| := by
  rfl

/-- `EdgeLabeling.factorDeviation` is nonnegative. -/
theorem factorDeviation_nonneg [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) :
    0 ≤ C.factorDeviation F :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Exact zero `factorDeviation` means every color meets `F` in `F.edgeSet.ncard / |K|` edges. -/
theorem factorDeviation_eq_zero_iff [Fintype K] (C : G.EdgeLabeling K) (F : SimpleGraph V) :
    C.factorDeviation F = 0 ↔
      ∀ i : K, (C.subgraphColorCount F i : ℝ) = (F.edgeSet.ncard : ℝ) / Fintype.card K := by
  rw [factorDeviation_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Rewriting `factorDeviation` of an `H`-factor `F` on finite vertex types in terms of the host
order, pattern order, pattern edge count, and palette size. -/
theorem factorDeviation_eq_of_isSpanningHFactor [Fintype V] [Fintype W] [Fintype K]
    {G F : SimpleGraph V} {H : SimpleGraph W}
    (C : G.EdgeLabeling K) (hF : G.IsSpanningHFactor F H) :
    C.factorDeviation F =
      ∑ i : K, |(C.subgraphColorCount F i : ℝ) -
        ((Fintype.card V : ℝ) * H.edgeSet.ncard) / (Fintype.card W * Fintype.card K)| := by
  rw [factorDeviation_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [ncard_edgeSet_eq_of_isSpanningHFactor hF]
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    have hHbot : H = ⊥ := Subsingleton.elim _ _
    simp [hHbot]
  · have hdvd : Fintype.card W ∣ Fintype.card V := hF.card_dvd_card
    rw [Nat.cast_mul, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hWpos.ne')]
    ring

/-- For a perfect matching `M` of a finite graph of order `2 * k * n` under a `k`-element palette
(`0 < k`), the `L¹` factor deviation `C.factorDeviation M.spanningCoe` equals the real-cast
matching discrepancy `(C.matchingDiscrepancy M n : ℝ)`. -/
theorem factorDeviation_spanningCoe_eq_matchingDiscrepancy [Fintype V] [DecidableRel G.Adj]
    [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K) {M : G.Subgraph} [DecidableRel M.Adj]
    {k n : ℕ} (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k) (hk : 0 < k)
    (hM : M.IsPerfectMatching) :
    C.factorDeviation M.spanningCoe = (C.matchingDiscrepancy M n : ℝ) := by
  have hcard : 2 * #M.spanningCoe.edgeFinset = Fintype.card V :=
    card_edgeFinset_spanningCoe_of_isPerfectMatching hM
  rw [hV, mul_assoc] at hcard
  have hedge : M.spanningCoe.edgeSet.ncard = k * n := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hdiv : (M.spanningCoe.edgeSet.ncard : ℝ) / Fintype.card K = (n : ℝ) := by
    rw [hedge, hK, Nat.cast_mul]
    exact mul_div_cancel_left₀ (n : ℝ) (Nat.cast_ne_zero.mpr hk.ne')
  rw [factorDeviation_def, matchingDiscrepancy_cast_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subgraphColorCount_spanningCoe_eq_subgraphEdgeCount, hdiv]

end FactorDeviation

end EdgeLabeling

section Conjecture

open scoped SimpleGraph.EdgeLabeling

/-- A perfect matching `M : G.Subgraph` induces a `1`-factor `M.spanningCoe` of `G`. -/
theorem Subgraph.IsPerfectMatching.isKFactor_one_spanningCoe {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    G.IsKFactor M.spanningCoe 1 := by
  rw [isKFactor_iff]
  refine ⟨M.spanningCoe_le, fun v ↦ ?_⟩
  obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
  have hns : M.spanningCoe.neighborSet v = {w} := by
    ext u
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hw⟩
  rw [hns, Set.encard_singleton, Nat.cast_one]

/-- A spanning subgraph `F` is a `1`-factor of `G` if and only if `F = M.spanningCoe` for some
perfect matching `M : G.Subgraph`. -/
theorem isKFactor_one_iff_exists_isPerfectMatching {V : Type*} {G F : SimpleGraph V} :
    G.IsKFactor F 1 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.spanningCoe = F := by
  constructor
  · intro hF
    rw [isKFactor_iff] at hF
    let M : G.Subgraph :=
      { verts := Set.univ
        Adj := F.Adj
        adj_sub := fun h ↦ hF.1 h
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := F.symm }
    refine ⟨M, ?_, by ext u v; exact Iff.rfl⟩
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw⟩ := Set.encard_eq_one.mp (hF.2 v)
    refine ⟨w, ?_, fun u hu ↦ ?_⟩
    · have hmem : w ∈ F.neighborSet v := hw ▸ Set.mem_singleton w
      exact (mem_neighborSet F v w).mp hmem
    · have hmem : u ∈ F.neighborSet v := (mem_neighborSet F v u).mpr hu
      rw [hw, Set.mem_singleton_iff] at hmem
      exact hmem
  · rintro ⟨M, hM, rfl⟩
    exact hM.isKFactor_one_spanningCoe

/-- **Pardey–Rautenbach Balanced Perfect Matching Conjecture** (Pardey & Rautenbach,
*Discrete Math.* 345 (2022), 112701): there exists a constant `C ≥ 0` such that for all positive
integers `k, n` and every balanced `k`-edge-labeling `c` of the complete graph on `2 * k * n`
vertices, there exists a `1`-factor `M` of `K_{2kn}` with `c.factorDeviation M ≤ C * k ^ 2`.

Consolidated onto `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`. -/
def BalancedPerfectMatchingConjecture : Prop :=
  EdgeLabeling.PardeyRautenbachConjecture.{0, 0}

/-- `SimpleGraph.BalancedPerfectMatchingConjecture` is equivalent to the universe-polymorphic
`SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture.{u, v}`. -/
theorem balancedPerfectMatchingConjecture_iff_pardeyRautenbachConjecture.{u, v} :
    BalancedPerfectMatchingConjecture ↔ EdgeLabeling.PardeyRautenbachConjecture.{u, v} := by
  rw [BalancedPerfectMatchingConjecture,
    EdgeLabeling.pardeyRautenbachConjecture_iff_fin.{0, 0},
    EdgeLabeling.pardeyRautenbachConjecture_iff_fin.{u, v}]

/-- Logical characterization of `SimpleGraph.BalancedPerfectMatchingConjecture`. -/
@[simp, grind =]
theorem balancedPerfectMatchingConjecture_iff :
    BalancedPerfectMatchingConjecture ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
        ∃ M : SimpleGraph (Fin (2 * k * n)),
          (⊤ : SimpleGraph (Fin (2 * k * n))).IsKFactor M 1 ∧
          c.factorDeviation M ≤ C * (k : ℝ) ^ 2 := by
  classical
  rw [BalancedPerfectMatchingConjecture, EdgeLabeling.pardeyRautenbachConjecture_iff_fin.{0, 0}]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(C : ℝ), Nat.cast_nonneg C, fun k n hk hn c hc ↦ ?_⟩
    obtain ⟨M, hM, hdisc⟩ := hC n k hn hk c
      ((EdgeLabeling.isColorBalanced_iff_isEdgeCountBalanced c).mpr hc)
    refine ⟨M.spanningCoe, hM.isKFactor_one_spanningCoe, ?_⟩
    rw [EdgeLabeling.factorDeviation_spanningCoe_eq_matchingDiscrepancy c
      (Fintype.card_fin _) (Fintype.card_fin _) hk hM]
    exact_mod_cast hdisc
  · rintro ⟨C, _, hC⟩
    refine ⟨Nat.ceil C, fun n k hn hk c hc ↦ ?_⟩
    obtain ⟨F, hF, hdev⟩ := hC k n hk hn c
      ((EdgeLabeling.isColorBalanced_iff_isEdgeCountBalanced c).mp hc)
    obtain ⟨M, hM, rfl⟩ := isKFactor_one_iff_exists_isPerfectMatching.mp hF
    refine ⟨M, hM, fun [DecidableRel M.Adj] ↦ ?_⟩
    have hreal : (c.matchingDiscrepancy M n : ℝ) ≤ ((Nat.ceil C * k ^ 2 : ℕ) : ℝ) := by
      calc (c.matchingDiscrepancy M n : ℝ)
          = c.factorDeviation M.spanningCoe :=
            (EdgeLabeling.factorDeviation_spanningCoe_eq_matchingDiscrepancy c
              (Fintype.card_fin _) (Fintype.card_fin _) hk hM).symm
        _ ≤ C * (k : ℝ) ^ 2 := hdev
        _ ≤ (Nat.ceil C : ℝ) * (k : ℝ) ^ 2 := by gcongr; exact Nat.le_ceil C
        _ = ((Nat.ceil C * k ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hreal

/-- Definitional expansion of `SimpleGraph.BalancedPerfectMatchingConjecture`. -/
theorem balancedPerfectMatchingConjecture_def :
    BalancedPerfectMatchingConjecture =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
        ∃ M : SimpleGraph (Fin (2 * k * n)),
          (⊤ : SimpleGraph (Fin (2 * k * n))).IsKFactor M 1 ∧
          c.factorDeviation M ≤ C * (k : ℝ) ^ 2) :=
  propext balancedPerfectMatchingConjecture_iff

/-- `K₂`-factor formulation of `SimpleGraph.BalancedPerfectMatchingConjecture`, using
`SimpleGraph.IsSpanningHFactor` instead of `SimpleGraph.IsKFactor _ 1`. -/
theorem balancedPerfectMatchingConjecture_iff_isSpanningHFactor :
    BalancedPerfectMatchingConjecture ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → 0 < n →
        ∀ c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k), c.IsEdgeCountBalanced →
        ∃ M : SimpleGraph (Fin (2 * k * n)),
          (⊤ : SimpleGraph (Fin (2 * k * n))).IsSpanningHFactor M (⊤ : SimpleGraph (Fin 2)) ∧
          c.factorDeviation M ≤ C * (k : ℝ) ^ 2 := by
  simp_rw [balancedPerfectMatchingConjecture_iff, isSpanningHFactor_top_fin_two_iff_isKFactor_one]

end Conjecture

section Witnesses

open scoped SimpleGraph.EdgeLabeling

/-- Under any `1`-color edge labeling (`[Unique K]`), every spanning subgraph `F ≤ G` has exact
zero `factorDeviation`. -/
theorem EdgeLabeling.factorDeviation_eq_zero_of_unique {V K : Type*} [Finite V] [Unique K]
    {G : SimpleGraph V} (C : G.EdgeLabeling K) {F : SimpleGraph V} (hFG : F ≤ G) :
    C.factorDeviation F = 0 := by
  rw [EdgeLabeling.factorDeviation_eq_zero_iff]
  intro i
  have hsum := C.sum_subgraphColorCount_eq_ncard hFG
  rw [Fintype.sum_unique] at hsum
  have hcard : Fintype.card K = 1 := Fintype.card_unique
  rw [Unique.eq_default i, hsum, hcard, Nat.cast_one, div_one]

/-- Base case `k = 1`: every `H`-factor `F` under a `Fin 1` edge labeling has zero
`factorDeviation`. -/
theorem EdgeLabeling.factorDeviation_eq_zero_of_isSpanningHFactor_fin_one {V W : Type*} [Finite V]
    {G F : SimpleGraph V} {H : SimpleGraph W}
    (C : G.EdgeLabeling (Fin 1)) (hF : G.IsSpanningHFactor F H) :
    C.factorDeviation F = 0 :=
  C.factorDeviation_eq_zero_of_unique hF.le

/-- Unconditional `k = 1` case of the balanced perfect matching conjecture: for every `n > 0` and
every `1`-edge-labeling `c` of `K_{2n}`, some `1`-factor `M` has `c.factorDeviation M = 0`. -/
theorem exists_isKFactor_one_factorDeviation_eq_zero_fin_one (n : ℕ) (hn : 0 < n)
    (c : TopEdgeLabeling (Fin (2 * 1 * n)) (Fin 1)) :
    ∃ M : SimpleGraph (Fin (2 * 1 * n)),
      (⊤ : SimpleGraph (Fin (2 * 1 * n))).IsKFactor M 1 ∧ c.factorDeviation M = 0 := by
  have heven : Even (Fintype.card (Fin (2 * 1 * n))) := by
    rw [Fintype.card_fin]
    exact ⟨n, by ring⟩
  obtain ⟨H, hH⟩ := exists_isKFactorization_top_of_even_card heven
  have hpos : 0 < Fintype.card (Fin (2 * 1 * n)) - 1 := by
    rw [Fintype.card_fin]
    omega
  let M := H ⟨0, hpos⟩
  have hM : (⊤ : SimpleGraph (Fin (2 * 1 * n))).IsKFactor M 1 := hH.isKFactor ⟨0, hpos⟩
  exact ⟨M, hM, c.factorDeviation_eq_zero_of_unique hM.le⟩

/-- Positive balanced witness on `K₄`: `k4BalancedLabeling` and `k4BalancedMatching.spanningCoe`
yield a balanced `2`-coloring admitting a `K₂`-factor with exact zero deviation. -/
theorem witness_balanced_top_fin_four :
    ∃ (c : TopEdgeLabeling (Fin 4) (Fin 2)) (M : SimpleGraph (Fin 4)),
      c.IsEdgeCountBalanced ∧
      (⊤ : SimpleGraph (Fin 4)).IsSpanningHFactor M (⊤ : SimpleGraph (Fin 2)) ∧
      c.factorDeviation M = 0 := by
  obtain ⟨_, hbal, -, hpm, hdisc, -⟩ := witness_k4_colorBalanced_perfectMatching
  refine ⟨k4BalancedLabeling, k4BalancedMatching.spanningCoe,
    (EdgeLabeling.isColorBalanced_iff_isEdgeCountBalanced _).mp hbal,
    isSpanningHFactor_top_fin_two_iff_isKFactor_one.mpr hpm.isKFactor_one_spanningCoe, ?_⟩
  rw [EdgeLabeling.factorDeviation_spanningCoe_eq_matchingDiscrepancy k4BalancedLabeling
    (k := 2) (n := 1) (by decide) (by decide) (by decide) hpm, hdisc, Nat.cast_zero]

end Witnesses

end SimpleGraph
