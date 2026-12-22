/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.Combinatorics.TopologicalIndex.Operations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complementary Second Zagreb Index

Unified (under standard Lean axioms) theory of the **complementary second Zagreb index**
$cM_2(G) = \sum_{uv \in E(G)} |d_u^2 - d_v^2|$ on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Definition, basic API, and factorizations**: `SimpleGraph.complementarySecondZagrebIndex`
   via `SimpleGraph.edgeDegreeSum`, definitional unfolding `complementarySecondZagrebIndex_def`,
   edge-finset expansion `complementarySecondZagrebIndex_eq_sum_edgeFinset`, factored weight
   representation $cM_2(G) = \sum_{uv \in E(G)} (d_u + d_v)|d_u - d_v|$, bridge to
   `SimpleGraph.degreeTopologicalIndex`, `DecidableRel` congruence, nonnegativity, and `⊥`
   vanishing.
2. **Regularity, completeness, and isomorphism laws**: vanishing on regular, complete (`⊤`), and
   subsingleton graphs, isomorphism invariance `Iso.complementarySecondZagrebIndex_eq`, edgewise
   zero/positivity characterizations (`complementarySecondZagrebIndex_eq_zero_iff`,
   `complementarySecondZagrebIndex_pos_iff`), equivalence with Albertson irregularity vanishing,
   and connected regularity characterization
   `Connected.complementarySecondZagrebIndex_eq_zero_iff_isRegular`.
3. **Comparison and degree-extremal bounds**: Albertson comparisons
   ($2\,\mathrm{irr}(G) \le 3\,\mathrm{irr}(G) \le cM_2(G)$,
   $2\delta(G)\,\mathrm{irr}(G) \le cM_2(G) \le 2\Delta(G)\,\mathrm{irr}(G)$), quadratic
   irregularity comparison $\sigma(G) \le cM_2(G)$, forgotten-index domination
   $cM_2(G) + 2|E(G)| \le F(G)$, `[δ, Δ]` edge and pair bounds, and quartic bound
   $cM_2(G) \le |V|^4$.
4. **Join decompositions, complete-split graphs, and paths**: general and regular join formulas
   (`complementarySecondZagrebIndex_join`,
   `IsRegularOfDegree.complementarySecondZagrebIndex_join`), closed form on complete-split graphs
   `(⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin k))` (`K_m + \overline{K}_k`), and
   unconditional path-graph evaluations (`0` for $n \le 2$, `6` for $n \ge 3$).
5. **Concrete `Fin 3` and `Fin 4` witnesses**: explicit evaluations on `⊤ : SimpleGraph (Fin 3)`,
   `⊥ : SimpleGraph (Fin 3)`, `(⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))`,
   `pathGraph 3`, and the disconnected zero-index non-regular witness `(starGraph (0 : Fin 4))ᶜ`.

## Main declarations

- `SimpleGraph.complementarySecondZagrebIndex`, `SimpleGraph.complementarySecondZagrebIndex_def`,
  `SimpleGraph.complementarySecondZagrebIndex_eq_sum_edgeFinset`,
  `SimpleGraph.complementarySecondZagrebIndex_eq_edgeDegreeSum_add_mul_abs_sub`,
  `SimpleGraph.complementarySecondZagrebIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.complementarySecondZagrebIndex_congr_decidable`,
  `SimpleGraph.complementarySecondZagrebIndex_nonneg`,
  `SimpleGraph.complementarySecondZagrebIndex_bot`.
- `SimpleGraph.IsRegularOfDegree.complementarySecondZagrebIndex_eq_zero`,
  `SimpleGraph.IsRegular.complementarySecondZagrebIndex_eq_zero`,
  `SimpleGraph.complementarySecondZagrebIndex_top`,
  `SimpleGraph.complementarySecondZagrebIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.Iso.complementarySecondZagrebIndex_eq`,
  `SimpleGraph.complementarySecondZagrebIndex_eq_zero_iff`,
  `SimpleGraph.complementarySecondZagrebIndex_eq_zero_iff_albertsonIrregularity_eq_zero`,
  `SimpleGraph.complementarySecondZagrebIndex_pos_iff`,
  `SimpleGraph.Connected.complementarySecondZagrebIndex_eq_zero_iff_isRegular`,
  `SimpleGraph.Connected.complementarySecondZagrebIndex_pos_iff_not_isRegular`.
- `SimpleGraph.two_mul_albertsonIrregularity_le_complementarySecondZagrebIndex`,
  `SimpleGraph.three_mul_albertsonIrregularity_le_complementarySecondZagrebIndex`,
  `SimpleGraph.two_mul_minDegree_mul_albertsonIrregularity_le_complementarySecondZagrebIndex`,
  `SimpleGraph.complementarySecondZagrebIndex_le_two_mul_maxDegree_mul_albertsonIrregularity`,
  `SimpleGraph.sigmaIrregularity_le_complementarySecondZagrebIndex`,
  `SimpleGraph.complementarySecondZagrebIndex_add_two_mul_card_edgeFinset_le_forgottenIndex`,
  `SimpleGraph.complementarySecondZagrebIndex_le_forgottenIndex`,
  `SimpleGraph.complementarySecondZagrebIndex_le_card_mul_maxDegree_sq_sub`,
  `SimpleGraph.complementarySecondZagrebIndex_le_choose_two_mul_sq_sub`,
  `SimpleGraph.complementarySecondZagrebIndex_le_card_pow_four`.
- `SimpleGraph.complementarySecondZagrebIndex_join`,
  `SimpleGraph.IsRegularOfDegree.complementarySecondZagrebIndex_join`,
  `SimpleGraph.complementarySecondZagrebIndex_top_join_bot`,
  `SimpleGraph.complementarySecondZagrebIndex_top_join_bot_of_pos`,
  `SimpleGraph.complementarySecondZagrebIndex_pathGraph_of_le_two`,
  `SimpleGraph.complementarySecondZagrebIndex_pathGraph_of_three_le`.
- `SimpleGraph.complementarySecondZagrebIndex_top_fin_three`,
  `SimpleGraph.complementarySecondZagrebIndex_bot_fin_three`,
  `SimpleGraph.complementarySecondZagrebIndex_top_one_join_bot_two`,
  `SimpleGraph.complementarySecondZagrebIndex_pathGraph_three`,
  `SimpleGraph.complementarySecondZagrebIndex_compl_starGraph_fin_four`,
  `SimpleGraph.exists_disconnected_complementarySecondZagrebIndex_eq_zero_fin_four`.

## References

* Hui Gao, *Extremal graphs with maximum complementary second Zagreb index*, arXiv:2503.01343
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Private Helpers -/

section ComplementaryZagrebHelpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma abs_sq_sub_sq_eq (x y : ℕ) :
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| = ((x : ℝ) + (y : ℝ)) * |(x : ℝ) - (y : ℝ)| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y))]

private lemma sq_sub_le_abs_sq_sub_sq (x y : ℕ) :
    ((x : ℝ) - (y : ℝ)) ^ 2 ≤ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| := by
  rw [abs_sq_sub_sq_eq, ← sq_abs, sq]
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

private lemma abs_sq_sub_sq_add_two_le_sq_add_sq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| + 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  have hx1 : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hx
  have hy1 : (1 : ℝ) ≤ y := Nat.one_le_cast.mpr hy
  rcases abs_choice ((x : ℝ) ^ 2 - (y : ℝ) ^ 2) with h | h <;> rw [h] <;> nlinarith

private lemma abs_sq_sub_sq_eq_zero_iff (x y : ℕ) :
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| = 0 ↔ x = y := by
  rw [abs_eq_zero, sub_eq_zero, sq_eq_sq₀ (Nat.cast_nonneg x) (Nat.cast_nonneg y), Nat.cast_inj]

private lemma three_mul_abs_sub_le_abs_sq_sub_sq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    3 * |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| := by
  rw [abs_sq_sub_sq_eq]
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hsum : (3 : ℝ) ≤ (x : ℝ) + (y : ℝ) := by exact_mod_cast (by omega : 3 ≤ x + y)
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma edgeDegreeSum_eq_zero_iff_forall_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hnn : ∀ x y, 0 ≤ w x y) (hzero : ∀ x y, w x y = 0 ↔ x = y) :
    G.edgeDegreeSum w hw = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [edgeDegreeSum_def, edgeWeightSum_def,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact hnn _ _]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · exact (hzero _ _).mp (h s(u, v) (G.mem_edgeFinset.mpr huv))
  · induction e using Sym2.ind with
    | _ u v => exact (hzero _ _).mpr (h u v (G.mem_edgeFinset.mp he))

private lemma isRegular_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) : (pathGraph n).IsRegular := by
  interval_cases n
  · exact ((pathGraph 0).isRegular_iff).mpr ⟨0, IsRegularOfDegree.of_isEmpty⟩
  · exact ((pathGraph 1).isRegular_iff).mpr ⟨0, fun u ↦ by fin_cases u; decide⟩
  · exact ((pathGraph 2).isRegular_iff).mpr ⟨1, fun u ↦ by fin_cases u <;> decide⟩

end ComplementaryZagrebHelpers

/-! ### 1. Definition, Basic API, and Factorizations -/

section Basic
variable {V W : Type*}

/-- The **complementary second Zagreb index**
$cM_2(G) = \sum_{uv \in E(G)} |d_u^2 - d_v^2|$ of a finite simple graph `G`. -/
noncomputable def complementarySecondZagrebIndex [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|) (fun _ _ ↦ abs_sub_comm _ _)

/-- Definitional unfolding of `SimpleGraph.complementarySecondZagrebIndex`. -/
theorem complementarySecondZagrebIndex_def [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex =
      G.edgeDegreeSum (fun x y ↦ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|) (fun _ _ ↦ abs_sub_comm _ _) := by
  rfl

/-- Edge-finset sum formula for `SimpleGraph.complementarySecondZagrebIndex`. -/
theorem complementarySecondZagrebIndex_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2|,
          fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  rw [complementarySecondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]

/-- Factored form $cM_2(G) = \sum_{uv \in E(G)} (d_u + d_v) |d_u - d_v|$. -/
theorem complementarySecondZagrebIndex_eq_edgeDegreeSum_add_mul_abs_sub [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) * |(x : ℝ) - (y : ℝ)|)
        (fun _ _ ↦ by rw [add_comm, abs_sub_comm]) := by
  rw [complementarySecondZagrebIndex_def]
  exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ abs_sq_sub_sq_eq _ _

/-- Bridge between `SimpleGraph.complementarySecondZagrebIndex` and
`SimpleGraph.degreeTopologicalIndex`. -/
theorem complementarySecondZagrebIndex_eq_degreeTopologicalIndex [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex = G.degreeTopologicalIndex (fun x y ↦ |x ^ 2 - y ^ 2|) := by
  rw [complementarySecondZagrebIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ |x ^ 2 - y ^ 2|)
      (fun _ _ ↦ abs_sub_comm _ _)]

/-- Independence of `SimpleGraph.complementarySecondZagrebIndex` from the `DecidableRel` instance.
-/
theorem complementarySecondZagrebIndex_congr_decidable [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @complementarySecondZagrebIndex V _ G inst₁ =
      @complementarySecondZagrebIndex V _ G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

/-- Nonnegativity of `SimpleGraph.complementarySecondZagrebIndex`. -/
theorem complementarySecondZagrebIndex_nonneg [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 ≤ G.complementarySecondZagrebIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ abs_nonneg _

/-- The complementary second Zagreb index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =] theorem complementarySecondZagrebIndex_bot [Fintype V] :
    (⊥ : SimpleGraph V).complementarySecondZagrebIndex = 0 :=
  edgeDegreeSum_bot _ _

end Basic

/-! ### 2. Regularity, Completeness, Isomorphism, and Zero Characterizations -/

section RegularityAndZero
variable {V W : Type*}

/-- Every `d`-regular finite simple graph has `complementarySecondZagrebIndex = 0`. -/
theorem IsRegularOfDegree.complementarySecondZagrebIndex_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.complementarySecondZagrebIndex = 0 := by
  rw [complementarySecondZagrebIndex_def, h.edgeDegreeSum_eq, sub_self, abs_zero, mul_zero]

/-- Every regular finite simple graph has `complementarySecondZagrebIndex = 0`. -/
theorem IsRegular.complementarySecondZagrebIndex_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : G.complementarySecondZagrebIndex = 0 :=
  let ⟨_, hd⟩ := (G.isRegular_iff).mp h
  hd.complementarySecondZagrebIndex_eq_zero

/-- The complementary second Zagreb index of the complete graph `⊤` is `0`. -/
@[simp] theorem complementarySecondZagrebIndex_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).complementarySecondZagrebIndex = 0 :=
  IsRegularOfDegree.top.complementarySecondZagrebIndex_eq_zero

/-- Every graph on a subsingleton vertex type has `complementarySecondZagrebIndex = 0`. -/
theorem complementarySecondZagrebIndex_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex = 0 :=
  G.edgeDegreeSum_eq_zero_of_subsingleton _ _

/-- Graph isomorphisms preserve `SimpleGraph.complementarySecondZagrebIndex`. -/
theorem Iso.complementarySecondZagrebIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.complementarySecondZagrebIndex = H.complementarySecondZagrebIndex :=
  e.edgeDegreeSum_eq _ _

/-- `G.complementarySecondZagrebIndex = 0` holds iff every pair of adjacent vertices has equal
degree. -/
theorem complementarySecondZagrebIndex_eq_zero_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [complementarySecondZagrebIndex_def]
  exact G.edgeDegreeSum_eq_zero_iff_forall_adj _ (fun _ _ ↦ abs_nonneg _)
    abs_sq_sub_sq_eq_zero_iff

/-- `G.complementarySecondZagrebIndex` vanishes iff `G.albertsonIrregularity` vanishes. -/
theorem complementarySecondZagrebIndex_eq_zero_iff_albertsonIrregularity_eq_zero [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.complementarySecondZagrebIndex = 0 ↔ G.albertsonIrregularity = 0 := by
  rw [complementarySecondZagrebIndex_eq_zero_iff, albertsonIrregularity_eq_zero_iff]

/-- `0 < G.complementarySecondZagrebIndex` iff some edge joins vertices of unequal degree. -/
theorem complementarySecondZagrebIndex_pos_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 < G.complementarySecondZagrebIndex ↔ ∃ u v, G.Adj u v ∧ G.degree u ≠ G.degree v := by
  rw [lt_iff_le_and_ne, and_iff_right G.complementarySecondZagrebIndex_nonneg, ne_comm, ne_eq,
    complementarySecondZagrebIndex_eq_zero_iff]
  push Not
  rfl

/-- On a connected finite simple graph, `G.complementarySecondZagrebIndex = 0` iff `G` is
regular. -/
theorem Connected.complementarySecondZagrebIndex_eq_zero_iff_isRegular [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.complementarySecondZagrebIndex = 0 ↔ G.IsRegular := by
  rw [complementarySecondZagrebIndex_eq_zero_iff_albertsonIrregularity_eq_zero,
    hG.albertsonIrregularity_eq_zero_iff_isRegular]

/-- On a connected finite simple graph, `0 < G.complementarySecondZagrebIndex` iff `G` is not
regular. -/
theorem Connected.complementarySecondZagrebIndex_pos_iff_not_isRegular [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.complementarySecondZagrebIndex ↔ ¬G.IsRegular := by
  rw [lt_iff_le_and_ne, and_iff_right G.complementarySecondZagrebIndex_nonneg, ne_comm, ne_eq,
    hG.complementarySecondZagrebIndex_eq_zero_iff_isRegular]

end RegularityAndZero

/-! ### 3. Comparison and Degree-Extremal Bounds -/

section Bounds
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp lower bound $3\,\mathrm{irr}(G) \le cM_2(G)$ (attained on all paths $P_n$, $n \ge 3$).
-/
theorem three_mul_albertsonIrregularity_le_complementarySecondZagrebIndex :
    3 * G.albertsonIrregularity ≤ G.complementarySecondZagrebIndex := by
  rw [albertsonIrregularity_def, complementarySecondZagrebIndex_def, ← G.edgeDegreeSum_mul_left 3]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦
    three_mul_abs_sub_le_abs_sq_sub_sq (G.one_le_degree_of_adj huv)
      (G.one_le_degree_of_adj huv.symm)

/-- Lower comparison bound $2\,\mathrm{irr}(G) \le cM_2(G)$. -/
theorem two_mul_albertsonIrregularity_le_complementarySecondZagrebIndex :
    2 * G.albertsonIrregularity ≤ G.complementarySecondZagrebIndex := by
  linarith [G.albertsonIrregularity_nonneg,
    G.three_mul_albertsonIrregularity_le_complementarySecondZagrebIndex]

/-- Minimum-degree lower comparison $2\delta(G)\,\mathrm{irr}(G) \le cM_2(G)$. -/
theorem two_mul_minDegree_mul_albertsonIrregularity_le_complementarySecondZagrebIndex :
    2 * (G.minDegree : ℝ) * G.albertsonIrregularity ≤ G.complementarySecondZagrebIndex := by
  rw [albertsonIrregularity_def, complementarySecondZagrebIndex_eq_edgeDegreeSum_add_mul_abs_sub,
    ← G.edgeDegreeSum_mul_left (2 * (G.minDegree : ℝ))]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  have hu : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
  have hv : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Maximum-degree upper comparison $cM_2(G) \le 2\Delta(G)\,\mathrm{irr}(G)$. -/
theorem complementarySecondZagrebIndex_le_two_mul_maxDegree_mul_albertsonIrregularity :
    G.complementarySecondZagrebIndex ≤ 2 * (G.maxDegree : ℝ) * G.albertsonIrregularity := by
  rw [albertsonIrregularity_def, complementarySecondZagrebIndex_eq_edgeDegreeSum_add_mul_abs_sub,
    ← G.edgeDegreeSum_mul_left (2 * (G.maxDegree : ℝ))]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  have hu : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
  have hv : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Global comparison $\sigma(G) \le cM_2(G)$. -/
theorem sigmaIrregularity_le_complementarySecondZagrebIndex :
    G.sigmaIrregularity ≤ G.complementarySecondZagrebIndex := by
  rw [sigmaIrregularity_def, complementarySecondZagrebIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦
    sq_sub_le_abs_sq_sub_sq (G.degree u) (G.degree v)

/-- Strict gap bound relative to the forgotten topological index:
$cM_2(G) + 2|E(G)| \le F(G)$. -/
theorem complementarySecondZagrebIndex_add_two_mul_card_edgeFinset_le_forgottenIndex :
    G.complementarySecondZagrebIndex + 2 * (#G.edgeFinset : ℝ) ≤ G.forgottenIndex := by
  have hsum : G.edgeDegreeSum (fun x y ↦ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| + 2)
      (fun _ _ ↦ by rw [abs_sub_comm]) ≤ G.forgottenIndex := by
    rw [forgottenIndex_def]
    exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦
      abs_sq_sub_sq_add_two_le_sq_add_sq (G.one_le_degree_of_adj huv)
        (G.one_le_degree_of_adj huv.symm)
  rw [G.edgeDegreeSum_add (fun _ _ ↦ abs_sub_comm _ _) (fun _ _ ↦ rfl), edgeDegreeSum_const,
    ← complementarySecondZagrebIndex_def] at hsum
  linarith

/-- Global domination by the forgotten topological index: $cM_2(G) \le F(G)$. -/
theorem complementarySecondZagrebIndex_le_forgottenIndex :
    G.complementarySecondZagrebIndex ≤ G.forgottenIndex := by
  have h0 : (0 : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by positivity
  linarith [G.complementarySecondZagrebIndex_add_two_mul_card_edgeFinset_le_forgottenIndex]

/-- Edge-count and degree-spread bound $cM_2(G) \le |E(G)|\,(\Delta(G)^2 - \delta(G)^2)$. -/
theorem complementarySecondZagrebIndex_le_card_mul_maxDegree_sq_sub :
    G.complementarySecondZagrebIndex ≤
      (#G.edgeFinset : ℝ) * ((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) := by
  rw [complementarySecondZagrebIndex_def]
  refine G.edgeDegreeSum_le_card_mul _ fun u v _ ↦ ?_
  have hu₁ : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
  have hu₂ : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
  have hv₁ : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
  have hv₂ : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
  have hu0 : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
  have hv0 : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
  have hmin0 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
  have hmax0 : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Global vertex-pair bound $cM_2(G) \le \binom{|V|}{2}(\Delta(G)^2 - \delta(G)^2)$. -/
theorem complementarySecondZagrebIndex_le_choose_two_mul_sq_sub :
    G.complementarySecondZagrebIndex ≤
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        ((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) := by
  cases isEmpty_or_nonempty V
  · simp [Fintype.card_eq_zero, G.complementarySecondZagrebIndex_eq_zero_of_subsingleton]
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    have hdelta : (G.minDegree : ℝ) ≤ G.maxDegree :=
      Nat.cast_le.mpr ((G.minDegree_le_degree u₀).trans (G.degree_le_maxDegree u₀))
    have hdiff : (0 : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
      nlinarith
    have hcard : (#G.edgeFinset : ℝ) ≤ ((Fintype.card V).choose 2 : ℕ) :=
      Nat.cast_le.mpr G.card_edgeFinset_le_card_choose_two
    exact G.complementarySecondZagrebIndex_le_card_mul_maxDegree_sq_sub.trans
      (mul_le_mul_of_nonneg_right hcard hdiff)

/-- Global quartic bound $cM_2(G) \le |V|^4$. -/
theorem complementarySecondZagrebIndex_le_card_pow_four :
    G.complementarySecondZagrebIndex ≤ (Fintype.card V : ℝ) ^ 4 :=
  G.complementarySecondZagrebIndex_le_forgottenIndex.trans G.forgottenIndex_le_card_pow_four

end Bounds

/-! ### 4. Join Decompositions, Complete-Split Graphs, and Path Graphs -/

section JoinAndPaths
variable {V W : Type*}

/-- General join decomposition of `SimpleGraph.complementarySecondZagrebIndex`. -/
theorem complementarySecondZagrebIndex_join [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.join H).complementarySecondZagrebIndex =
      G.edgeDegreeSum
          (fun x y ↦ |((x + Fintype.card W : ℕ) : ℝ) ^ 2 - ((y + Fintype.card W : ℕ) : ℝ) ^ 2|)
          (fun _ _ ↦ abs_sub_comm _ _) +
        H.edgeDegreeSum
          (fun x y ↦ |((x + Fintype.card V : ℕ) : ℝ) ^ 2 - ((y + Fintype.card V : ℕ) : ℝ) ^ 2|)
          (fun _ _ ↦ abs_sub_comm _ _) +
        ∑ u : V, ∑ v : W,
          |((G.degree u + Fintype.card W : ℕ) : ℝ) ^ 2 -
            ((H.degree v + Fintype.card V : ℕ) : ℝ) ^ 2| := by
  rw [complementarySecondZagrebIndex_def, edgeDegreeSum_join]

/-- Exact join formula for `SimpleGraph.complementarySecondZagrebIndex` when `G` is `d₁`-regular
and `H` is `d₂`-regular. -/
theorem IsRegularOfDegree.complementarySecondZagrebIndex_join [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {d₁ d₂ : ℕ} (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.join H).complementarySecondZagrebIndex =
      (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
        |((d₁ + Fintype.card W : ℕ) : ℝ) ^ 2 - ((d₂ + Fintype.card V : ℕ) : ℝ) ^ 2| := by
  rw [complementarySecondZagrebIndex_def, hG.edgeDegreeSum_join hH]
  simp only [sub_self, abs_zero, mul_zero, add_zero, zero_add]

/-- Closed-form evaluation on the complete-split graph
`(⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin k))` ($K_m + \overline{K}_k$). -/
theorem complementarySecondZagrebIndex_top_join_bot (m k : ℕ) :
    ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin k))).complementarySecondZagrebIndex =
      if m = 0 ∨ k = 0 then 0
      else (m : ℝ) * (k : ℝ) * (((m + k - 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  have htop : (⊤ : SimpleGraph (Fin m)).IsRegularOfDegree (m - 1) := by
    simpa using (IsRegularOfDegree.top (V := Fin m))
  have hbot : (⊥ : SimpleGraph (Fin k)).IsRegularOfDegree 0 := IsRegularOfDegree.bot
  rw [htop.complementarySecondZagrebIndex_join hbot]
  simp only [Fintype.card_fin, zero_add]
  split_ifs with hmk
  · rcases hmk with rfl | rfl <;> simp
  · have hm : 1 ≤ m := by omega
    have hk : 1 ≤ k := by omega
    have hsum : m - 1 + k = m + k - 1 := by omega
    have hle : (m : ℝ) ≤ ((m + k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hsq : (m : ℝ) ^ 2 ≤ ((m + k - 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hle 2
    rw [hsum, abs_of_nonneg (sub_nonneg.mpr hsq)]

/-- Positive-parameter specialization ($m, k \ge 1$) of
`SimpleGraph.complementarySecondZagrebIndex_top_join_bot`. -/
theorem complementarySecondZagrebIndex_top_join_bot_of_pos {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin k))).complementarySecondZagrebIndex =
      (m : ℝ) * (k : ℝ) * (((m + k - 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  rw [complementarySecondZagrebIndex_top_join_bot]
  split_ifs with hmk
  · omega
  · rfl

/-- Exact evaluation on $P_n$ for $n \le 2$: `(pathGraph n).complementarySecondZagrebIndex = 0`.
-/
theorem complementarySecondZagrebIndex_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    (pathGraph n).complementarySecondZagrebIndex = 0 :=
  (isRegular_pathGraph_of_le_two hn).complementarySecondZagrebIndex_eq_zero

/-- Exact evaluation on $P_n$ for $n \ge 3$: `(pathGraph n).complementarySecondZagrebIndex = 6`.
-/
theorem complementarySecondZagrebIndex_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).complementarySecondZagrebIndex = 6 := by
  rw [complementarySecondZagrebIndex_def, edgeDegreeSum_pathGraph_of_three_le hn]
  norm_num

end JoinAndPaths

/-! ### 5. Concrete `Fin 3` and `Fin 4` Witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness: `cM_2(K_3) = 0`. -/
theorem complementarySecondZagrebIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).complementarySecondZagrebIndex = 0 :=
  complementarySecondZagrebIndex_top

/-- Concrete `Fin 3` witness: `cM_2(\overline{K}_3) = 0`. -/
theorem complementarySecondZagrebIndex_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).complementarySecondZagrebIndex = 0 :=
  complementarySecondZagrebIndex_bot

/-- Concrete `Fin 3`-order witness: `cM_2(K_1 + \overline{K}_2) = 6`. -/
theorem complementarySecondZagrebIndex_top_one_join_bot_two :
    ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))).complementarySecondZagrebIndex =
      6 := by
  rw [complementarySecondZagrebIndex_top_join_bot_of_pos (by decide) (by decide)]
  norm_num

/-- Concrete `Fin 3` path witness: `cM_2(P_3) = 6`. -/
theorem complementarySecondZagrebIndex_pathGraph_three :
    (pathGraph 3).complementarySecondZagrebIndex = 6 :=
  complementarySecondZagrebIndex_pathGraph_of_three_le (by decide)

/-- Concrete `Fin 4` complement-of-star witness: `cM_2((starGraph (0 : Fin 4))ᶜ) = 0`. -/
theorem complementarySecondZagrebIndex_compl_starGraph_fin_four :
    (starGraph (0 : Fin 4))ᶜ.complementarySecondZagrebIndex = 0 := by
  rw [complementarySecondZagrebIndex_eq_zero_iff_albertsonIrregularity_eq_zero]
  exact albertsonIrregularity_compl_starGraph_fin_four

/-- Existential separation witness on `Fin 4`: connectedness is essential in
`Connected.complementarySecondZagrebIndex_eq_zero_iff_isRegular`. -/
theorem exists_disconnected_complementarySecondZagrebIndex_eq_zero_fin_four :
    ∃ G : SimpleGraph (Fin 4), ∀ [DecidableRel G.Adj],
      ¬G.Connected ∧ ¬G.IsRegular ∧ G.complementarySecondZagrebIndex = 0 := by
  let d₀ : DecidableRel (starGraph (0 : Fin 4))ᶜ.Adj := inferInstance
  refine ⟨(starGraph (0 : Fin 4))ᶜ, fun {hDec} ↦ ?_⟩
  obtain rfl : hDec = d₀ := Subsingleton.elim _ _
  exact ⟨not_connected_compl_starGraph_fin_four, not_isRegular_compl_starGraph_fin_four,
    complementarySecondZagrebIndex_compl_starGraph_fin_four⟩

end Witnesses

end SimpleGraph
