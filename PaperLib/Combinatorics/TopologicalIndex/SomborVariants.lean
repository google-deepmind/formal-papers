/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Tactic.Positivity

/-!
# Elliptic Sombor and Euler Sombor Topological Indices

Theory (under standard Lean axioms) of the elliptic Sombor weight
`SimpleGraph.ellipticSomborWeight`,
the Euler Sombor weight `SimpleGraph.eulerSomborWeight`, and the corresponding degree-based
topological indices `SimpleGraph.ellipticSomborIndex` ($ESO(G)$) and
`SimpleGraph.eulerSomborIndex` ($EU(G)$) on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Elliptic Sombor and Euler Sombor degree weights**: symmetry, diagonal evaluations
   ($\phi_{ESO}(d, d) = 2\sqrt{2}\,d^2$, $\phi_{EU}(d, d) = \sqrt{3}\,d$), positivity,
   monotonicity on `ℕ`, and sharp weight comparisons against `firstZagrebWeight` and
   `somborWeight`.
2. **Elliptic Sombor and Euler Sombor indices**: definitions via `SimpleGraph.edgeDegreeSum`,
   bridges to `SimpleGraph.degreeTopologicalIndex`, `⊥` vanishing, positivity on graphs with
   at least one edge, `[δ, Δ]` bounds, comparisons ($F \le ESO \le HM_1 \le \sqrt{2}\,ESO$,
   $SO \le EU \le M_1$, $EU \le \sqrt{3/2}\,SO$), regular/`⊤`/monotonicity/`Iso` laws.
3. **Cycle and path evaluations and concrete witnesses**: closed-form evaluations on `cycleGraph m`
   (`3 ≤ m`) and `pathGraph l` (`l ≤ 1`, `l = 2`, `3 ≤ l`), plus concrete `Fin 3` witnesses on
   `⊤ : SimpleGraph (Fin 3)` ($K_3$), `pathGraph 3` ($P_3$), and `⊥ : SimpleGraph (Fin 3)`.

## Main declarations

- **Weights**: `SimpleGraph.ellipticSomborWeight`, `SimpleGraph.ellipticSomborWeight_def`,
  `SimpleGraph.ellipticSomborWeight_comm`, `SimpleGraph.ellipticSomborWeight_self`,
  `SimpleGraph.eulerSomborWeight`, `SimpleGraph.eulerSomborWeight_def`,
  `SimpleGraph.eulerSomborWeight_comm`, `SimpleGraph.eulerSomborWeight_self`,
  `SimpleGraph.somborWeight_le_eulerSomborWeight`,
  `SimpleGraph.eulerSomborWeight_le_firstZagrebWeight`,
  `SimpleGraph.eulerSomborWeight_le_sqrt_three_halves_mul_somborWeight`,
  `SimpleGraph.sq_somborWeight_le_ellipticSomborWeight`,
  `SimpleGraph.ellipticSomborWeight_le_sq_firstZagrebWeight`,
  `SimpleGraph.sq_firstZagrebWeight_le_sqrt_two_mul_ellipticSomborWeight`.
- **Indices**: `SimpleGraph.ellipticSomborIndex`, `SimpleGraph.ellipticSomborIndex_def`,
  `SimpleGraph.eulerSomborIndex`, `SimpleGraph.eulerSomborIndex_def`,
  `SimpleGraph.ellipticSomborIndex_bot`, `SimpleGraph.eulerSomborIndex_bot`,
  `SimpleGraph.ellipticSomborIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.eulerSomborIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.ellipticSomborIndex_pos`, `SimpleGraph.eulerSomborIndex_pos`,
  `SimpleGraph.forgottenIndex_le_ellipticSomborIndex`,
  `SimpleGraph.ellipticSomborIndex_le_firstHyperZagrebIndex`,
  `SimpleGraph.firstHyperZagrebIndex_le_sqrt_two_mul_ellipticSomborIndex`,
  `SimpleGraph.somborIndex_le_eulerSomborIndex`, `SimpleGraph.eulerSomborIndex_le_firstZagrebIndex`,
  `SimpleGraph.eulerSomborIndex_le_sqrt_three_halves_mul_somborIndex`,
  `SimpleGraph.IsRegularOfDegree.ellipticSomborIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.eulerSomborIndex_eq`,
  `SimpleGraph.ellipticSomborIndex_top`, `SimpleGraph.eulerSomborIndex_top`,
  `SimpleGraph.ellipticSomborIndex_mono`, `SimpleGraph.eulerSomborIndex_mono`,
  `SimpleGraph.Iso.ellipticSomborIndex_eq`, `SimpleGraph.Iso.eulerSomborIndex_eq`.
- **Cycle, path, and `Fin 3` evaluations**: `SimpleGraph.ellipticSomborIndex_cycleGraph`,
  `SimpleGraph.eulerSomborIndex_cycleGraph`, `SimpleGraph.ellipticSomborIndex_pathGraph_of_le_one`,
  `SimpleGraph.eulerSomborIndex_pathGraph_of_le_one`,
  `SimpleGraph.ellipticSomborIndex_pathGraph_two`, `SimpleGraph.eulerSomborIndex_pathGraph_two`,
  `SimpleGraph.ellipticSomborIndex_pathGraph`, `SimpleGraph.eulerSomborIndex_pathGraph`,
  `SimpleGraph.ellipticSomborIndex_top_fin_three`, `SimpleGraph.eulerSomborIndex_top_fin_three`,
  `SimpleGraph.ellipticSomborIndex_pathGraph_three`, `SimpleGraph.eulerSomborIndex_pathGraph_three`,
  `SimpleGraph.somborVariants_bot_fin_three`.

## References

* B. Kirana, M. C. Shanmukha, A. Usha, *On the Elliptic Sombor and Euler Sombor indices of
  Corona product of certain graphs*, arXiv:2406.15861 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Elliptic Sombor and Euler Sombor Degree Weights -/

section SomborWeights

/-- The **elliptic Sombor degree weight** $\phi_{ESO}(x, y) = (x + y)\sqrt{x^2 + y^2}$. -/
noncomputable def ellipticSomborWeight (x y : ℝ) : ℝ :=
  (x + y) * Real.sqrt (x ^ 2 + y ^ 2)

/-- Definitional expansion of `SimpleGraph.ellipticSomborWeight`. -/
theorem ellipticSomborWeight_def (x y : ℝ) :
    ellipticSomborWeight x y = (x + y) * Real.sqrt (x ^ 2 + y ^ 2) := rfl

/-- The **Euler Sombor degree weight** $\phi_{EU}(x, y) = \sqrt{x^2 + y^2 + xy}$. -/
noncomputable def eulerSomborWeight (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 + x * y)

/-- Definitional expansion of `SimpleGraph.eulerSomborWeight`. -/
theorem eulerSomborWeight_def (x y : ℝ) :
    eulerSomborWeight x y = Real.sqrt (x ^ 2 + y ^ 2 + x * y) := rfl

/-- Symmetry of `SimpleGraph.ellipticSomborWeight`. -/
theorem ellipticSomborWeight_comm (x y : ℝ) :
    ellipticSomborWeight x y = ellipticSomborWeight y x := by
  rw [ellipticSomborWeight_def, ellipticSomborWeight_def, add_comm x y, add_comm (x ^ 2) (y ^ 2)]

/-- Symmetry of `SimpleGraph.eulerSomborWeight`. -/
theorem eulerSomborWeight_comm (x y : ℝ) :
    eulerSomborWeight x y = eulerSomborWeight y x := by
  rw [eulerSomborWeight_def, eulerSomborWeight_def, add_comm (x ^ 2) (y ^ 2), mul_comm x y]

/-- Factorization $\phi_{ESO}(x, y) = \phi_{M_1}(x, y)\,\phi_S(x, y)$. -/
theorem ellipticSomborWeight_eq_firstZagrebWeight_mul_somborWeight (x y : ℝ) :
    ellipticSomborWeight x y = firstZagrebWeight x y * somborWeight x y := rfl

/-- Diagonal evaluation of `SimpleGraph.ellipticSomborWeight` for `0 ≤ d`:
$\phi_{ESO}(d, d) = 2\sqrt{2}\,d^2$. -/
@[simp] theorem ellipticSomborWeight_self {d : ℝ} (hd : 0 ≤ d) :
    ellipticSomborWeight d d = 2 * Real.sqrt 2 * d ^ 2 := by
  rw [ellipticSomborWeight_def, show d + d = 2 * d by ring,
    show d ^ 2 + d ^ 2 = 2 * d ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd]
  ring

/-- Diagonal evaluation of `SimpleGraph.eulerSomborWeight` for `0 ≤ d`:
$\phi_{EU}(d, d) = \sqrt{3}\,d$. -/
@[simp] theorem eulerSomborWeight_self {d : ℝ} (hd : 0 ≤ d) :
    eulerSomborWeight d d = Real.sqrt 3 * d := by
  rw [eulerSomborWeight_def, show d ^ 2 + d ^ 2 + d * d = 3 * d ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hd]

/-- Nonnegativity of `SimpleGraph.ellipticSomborWeight` on nonnegative reals. -/
theorem ellipticSomborWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ ellipticSomborWeight x y := by
  rw [ellipticSomborWeight_def]
  exact mul_nonneg (add_nonneg hx hy) (Real.sqrt_nonneg _)

/-- Strict positivity of `SimpleGraph.ellipticSomborWeight` on positive reals. -/
theorem ellipticSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < ellipticSomborWeight x y := by
  rw [ellipticSomborWeight_def]
  exact mul_pos (add_pos hx hy) (Real.sqrt_pos.mpr (by positivity))

/-- Unconditional nonnegativity of `SimpleGraph.eulerSomborWeight`. -/
theorem eulerSomborWeight_nonneg (x y : ℝ) : 0 ≤ eulerSomborWeight x y :=
  Real.sqrt_nonneg _

/-- Strict positivity of `SimpleGraph.eulerSomborWeight` on positive reals. -/
theorem eulerSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < eulerSomborWeight x y := by
  rw [eulerSomborWeight_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma mono_ellipticSomborWeight (x : ℕ) :
    Monotone fun y : ℕ ↦ ellipticSomborWeight (x : ℝ) (y : ℝ) := by
  intro a b hab
  dsimp only
  rw [ellipticSomborWeight_def, ellipticSomborWeight_def]
  have ha : (x : ℝ) + (a : ℝ) ≤ (x : ℝ) + (b : ℝ) :=
    add_le_add_right (Nat.cast_le.mpr hab) _
  have hsq : (x : ℝ) ^ 2 + (a : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (b : ℝ) ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2) _
  exact mul_le_mul ha (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _) (by positivity)

private lemma mono_eulerSomborWeight (x : ℕ) :
    Monotone fun y : ℕ ↦ eulerSomborWeight (x : ℝ) (y : ℝ) := by
  intro a b hab
  dsimp only
  rw [eulerSomborWeight_def, eulerSomborWeight_def]
  have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  refine Real.sqrt_le_sqrt ?_
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith

/-- Lower bound $\phi_S(x, y) \le \phi_{EU}(x, y)$ for $x, y \ge 0$. -/
theorem somborWeight_le_eulerSomborWeight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    somborWeight x y ≤ eulerSomborWeight x y := by
  rw [somborWeight_def, eulerSomborWeight_def]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Upper bound $\phi_{EU}(x, y) \le \phi_{M_1}(x, y)$ for $x, y \ge 0$. -/
theorem eulerSomborWeight_le_firstZagrebWeight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    eulerSomborWeight x y ≤ firstZagrebWeight x y := by
  rw [eulerSomborWeight_def, firstZagrebWeight_def, ← Real.sqrt_sq (add_nonneg hx hy)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Sharp Sombor upper bound $\phi_{EU}(x, y) \le \sqrt{3/2}\,\phi_S(x, y)$ for all
$x, y \in \mathbb{R}$. -/
theorem eulerSomborWeight_le_sqrt_three_halves_mul_somborWeight (x y : ℝ) :
    eulerSomborWeight x y ≤ Real.sqrt (3 / 2) * somborWeight x y := by
  rw [eulerSomborWeight_def, somborWeight_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])

/-- Lower bound $x^2 + y^2 \le \phi_{ESO}(x, y)$ for $x, y \ge 0$. -/
theorem sq_somborWeight_le_ellipticSomborWeight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    somborWeight x y ^ 2 ≤ ellipticSomborWeight x y := by
  rw [somborWeight_def, ellipticSomborWeight_def, sq]
  exact mul_le_mul_of_nonneg_right
    (by
      rw [← Real.sqrt_sq (add_nonneg hx hy)]
      exact Real.sqrt_le_sqrt (by nlinarith))
    (Real.sqrt_nonneg _)

/-- Upper bound $\phi_{ESO}(x, y) \le (x + y)^2$ for $x, y \ge 0$. -/
theorem ellipticSomborWeight_le_sq_firstZagrebWeight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ellipticSomborWeight x y ≤ firstZagrebWeight x y ^ 2 := by
  rw [ellipticSomborWeight_def, firstZagrebWeight_def, sq (x + y)]
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg hx hy)
  rw [← Real.sqrt_sq (add_nonneg hx hy)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Reverse Cauchy–Schwarz comparison $(x + y)^2 \le \sqrt{2}\,\phi_{ESO}(x, y)$ for
$x, y \ge 0$. -/
theorem sq_firstZagrebWeight_le_sqrt_two_mul_ellipticSomborWeight {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    firstZagrebWeight x y ^ 2 ≤ Real.sqrt 2 * ellipticSomborWeight x y := by
  have hcs := firstZagrebWeight_le_sqrt_two_mul_somborWeight hx hy
  rw [ellipticSomborWeight_eq_firstZagrebWeight_mul_somborWeight, sq]
  have h0 : 0 ≤ firstZagrebWeight x y := add_nonneg hx hy
  calc firstZagrebWeight x y * firstZagrebWeight x y
      ≤ firstZagrebWeight x y * (Real.sqrt 2 * somborWeight x y) :=
        mul_le_mul_of_nonneg_left hcs h0
    _ = Real.sqrt 2 * (firstZagrebWeight x y * somborWeight x y) := by ring

end SomborWeights

/-! ### 2. Elliptic Sombor and Euler Sombor Indices -/

section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **elliptic Sombor index**
$ESO(G) = \sum_{\{u, v\} \in E(G)} (d_u + d_v)\sqrt{d_u^2 + d_v^2}$. -/
noncomputable def ellipticSomborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ellipticSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ ellipticSomborWeight_comm _ _)

/-- Definitional expansion of `SimpleGraph.ellipticSomborIndex` via
`SimpleGraph.edgeDegreeSum`. -/
theorem ellipticSomborIndex_def :
    G.ellipticSomborIndex =
      G.edgeDegreeSum (fun x y ↦ ellipticSomborWeight (x : ℝ) (y : ℝ))
        (fun _ _ ↦ ellipticSomborWeight_comm _ _) := rfl

/-- The **Euler Sombor index**
$EU(G) = \sum_{\{u, v\} \in E(G)} \sqrt{d_u^2 + d_v^2 + d_u d_v}$. -/
noncomputable def eulerSomborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ eulerSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ eulerSomborWeight_comm _ _)

/-- Definitional expansion of `SimpleGraph.eulerSomborIndex` via `SimpleGraph.edgeDegreeSum`. -/
theorem eulerSomborIndex_def :
    G.eulerSomborIndex =
      G.edgeDegreeSum (fun x y ↦ eulerSomborWeight (x : ℝ) (y : ℝ))
        (fun _ _ ↦ eulerSomborWeight_comm _ _) := rfl

/-- Bridge expressing `SimpleGraph.ellipticSomborIndex` via
`SimpleGraph.degreeTopologicalIndex`. -/
theorem ellipticSomborIndex_eq_degreeTopologicalIndex :
    G.ellipticSomborIndex = G.degreeTopologicalIndex ellipticSomborWeight := by
  rw [ellipticSomborIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum ellipticSomborWeight ellipticSomborWeight_comm]

/-- Bridge expressing `SimpleGraph.eulerSomborIndex` via `SimpleGraph.degreeTopologicalIndex`. -/
theorem eulerSomborIndex_eq_degreeTopologicalIndex :
    G.eulerSomborIndex = G.degreeTopologicalIndex eulerSomborWeight := by
  rw [eulerSomborIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum eulerSomborWeight eulerSomborWeight_comm]

/-- The elliptic Sombor index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =] theorem ellipticSomborIndex_bot :
    (⊥ : SimpleGraph V).ellipticSomborIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- The Euler Sombor index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =] theorem eulerSomborIndex_bot :
    (⊥ : SimpleGraph V).eulerSomborIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- The elliptic Sombor index of any finite simple graph is nonnegative. -/
theorem ellipticSomborIndex_nonneg : 0 ≤ G.ellipticSomborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦
    ellipticSomborWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The Euler Sombor index of any finite simple graph is nonnegative. -/
theorem eulerSomborIndex_nonneg : 0 ≤ G.eulerSomborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ eulerSomborWeight_nonneg _ _

private lemma one_le_degree_of_adj' {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Every finite simple graph with at least one edge has strictly positive elliptic Sombor index. -/
theorem ellipticSomborIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.ellipticSomborIndex :=
  G.edgeDegreeSum_pos _ hne fun u v huv ↦ ellipticSomborWeight_pos
    (by exact_mod_cast G.one_le_degree_of_adj' huv)
    (by exact_mod_cast G.one_le_degree_of_adj' huv.symm)

/-- Every finite simple graph with at least one edge has strictly positive Euler Sombor index. -/
theorem eulerSomborIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.eulerSomborIndex :=
  G.edgeDegreeSum_pos _ hne fun u v huv ↦ eulerSomborWeight_pos
    (by exact_mod_cast G.one_le_degree_of_adj' huv)
    (by exact_mod_cast G.one_le_degree_of_adj' huv.symm)

/-- On any subsingleton vertex type, `G.ellipticSomborIndex = 0`. -/
theorem ellipticSomborIndex_eq_zero_of_subsingleton [Subsingleton V] :
    G.ellipticSomborIndex = 0 := by
  rw [ellipticSomborIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- On any subsingleton vertex type, `G.eulerSomborIndex = 0`. -/
theorem eulerSomborIndex_eq_zero_of_subsingleton [Subsingleton V] :
    G.eulerSomborIndex = 0 := by
  rw [eulerSomborIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

/-- Minimum-degree lower bound $2\sqrt{2}\,|E(G)|\,\delta(G)^2 \le ESO(G)$. -/
theorem card_mul_two_mul_sqrt_two_mul_minDegree_sq_le_ellipticSomborIndex :
    (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) ≤ G.ellipticSomborIndex := by
  have h := G.card_mul_minDegree_le_edgeDegreeSum_of_monotone
    (fun _ _ ↦ ellipticSomborWeight_comm _ _) mono_ellipticSomborWeight
  rwa [← ellipticSomborIndex_def, ellipticSomborWeight_self (Nat.cast_nonneg _)] at h

/-- Maximum-degree upper bound $ESO(G) \le 2\sqrt{2}\,|E(G)|\,\Delta(G)^2$. -/
theorem ellipticSomborIndex_le_card_mul_two_mul_sqrt_two_mul_maxDegree_sq :
    G.ellipticSomborIndex ≤ (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) := by
  have h := G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone
    (fun _ _ ↦ ellipticSomborWeight_comm _ _) mono_ellipticSomborWeight
  rwa [← ellipticSomborIndex_def, ellipticSomborWeight_self (Nat.cast_nonneg _)] at h

/-- Minimum-degree lower bound $\sqrt{3}\,|E(G)|\,\delta(G) \le EU(G)$. -/
theorem card_mul_sqrt_three_mul_minDegree_le_eulerSomborIndex :
    (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (G.minDegree : ℝ)) ≤ G.eulerSomborIndex := by
  have h := G.card_mul_minDegree_le_edgeDegreeSum_of_monotone
    (fun _ _ ↦ eulerSomborWeight_comm _ _) mono_eulerSomborWeight
  rwa [← eulerSomborIndex_def, eulerSomborWeight_self (Nat.cast_nonneg _)] at h

/-- Maximum-degree upper bound $EU(G) \le \sqrt{3}\,|E(G)|\,\Delta(G)$. -/
theorem eulerSomborIndex_le_card_mul_sqrt_three_mul_maxDegree :
    G.eulerSomborIndex ≤ (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (G.maxDegree : ℝ)) := by
  have h := G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone
    (fun _ _ ↦ eulerSomborWeight_comm _ _) mono_eulerSomborWeight
  rwa [← eulerSomborIndex_def, eulerSomborWeight_self (Nat.cast_nonneg _)] at h

/-- Global comparison $F(G) \le ESO(G)$ with the forgotten topological index. -/
theorem forgottenIndex_le_ellipticSomborIndex : G.forgottenIndex ≤ G.ellipticSomborIndex := by
  rw [forgottenIndex_def, ellipticSomborIndex_def]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  have h := sq_somborWeight_le_ellipticSomborWeight
    (Nat.cast_nonneg (G.degree u)) (Nat.cast_nonneg (G.degree v))
  rwa [somborWeight_def, Real.sq_sqrt (by positivity)] at h

/-- Global comparison $ESO(G) \le HM_1(G)$ with the first hyper-Zagreb index. -/
theorem ellipticSomborIndex_le_firstHyperZagrebIndex :
    G.ellipticSomborIndex ≤ G.firstHyperZagrebIndex := by
  rw [ellipticSomborIndex_def, firstHyperZagrebIndex_def]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  simpa [firstZagrebWeight_def] using ellipticSomborWeight_le_sq_firstZagrebWeight
    (Nat.cast_nonneg (G.degree u)) (Nat.cast_nonneg (G.degree v))

/-- Global reverse comparison $HM_1(G) \le \sqrt{2}\,ESO(G)$. -/
theorem firstHyperZagrebIndex_le_sqrt_two_mul_ellipticSomborIndex :
    G.firstHyperZagrebIndex ≤ Real.sqrt 2 * G.ellipticSomborIndex := by
  rw [firstHyperZagrebIndex_def, ellipticSomborIndex_def, ← G.edgeDegreeSum_mul_left (Real.sqrt 2)]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  simpa [firstZagrebWeight_def] using sq_firstZagrebWeight_le_sqrt_two_mul_ellipticSomborWeight
    (Nat.cast_nonneg (G.degree u)) (Nat.cast_nonneg (G.degree v))

/-- Unconditional quartic upper bound $ESO(G) \le 4|V|^4$. -/
theorem ellipticSomborIndex_le_four_mul_card_pow_four :
    G.ellipticSomborIndex ≤ 4 * (Fintype.card V : ℝ) ^ 4 :=
  G.ellipticSomborIndex_le_firstHyperZagrebIndex.trans
    G.firstHyperZagrebIndex_le_four_mul_card_pow_four

/-- Global comparison $SO(G) \le EU(G)$ with the Sombor index. -/
theorem somborIndex_le_eulerSomborIndex : G.somborIndex ≤ G.eulerSomborIndex := by
  rw [somborIndex_def, eulerSomborIndex_def]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  simpa [somborWeight_def] using somborWeight_le_eulerSomborWeight
    (Nat.cast_nonneg (G.degree u)) (Nat.cast_nonneg (G.degree v))

/-- Global comparison $EU(G) \le M_1(G)$ with the first Zagreb index. -/
theorem eulerSomborIndex_le_firstZagrebIndex : G.eulerSomborIndex ≤ G.firstZagrebIndex := by
  rw [eulerSomborIndex_def, firstZagrebIndex_def]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  simpa [firstZagrebWeight_def] using eulerSomborWeight_le_firstZagrebWeight
    (Nat.cast_nonneg (G.degree u)) (Nat.cast_nonneg (G.degree v))

/-- Sharp global comparison $EU(G) \le \sqrt{3/2}\,SO(G)$. -/
theorem eulerSomborIndex_le_sqrt_three_halves_mul_somborIndex :
    G.eulerSomborIndex ≤ Real.sqrt (3 / 2) * G.somborIndex := by
  rw [eulerSomborIndex_def, somborIndex_def, ← G.edgeDegreeSum_mul_left (Real.sqrt (3 / 2))]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  simpa [somborWeight_def] using
    eulerSomborWeight_le_sqrt_three_halves_mul_somborWeight (G.degree u) (G.degree v)

/-- Unconditional cubic upper bound $EU(G) \le |V|^3$. -/
theorem eulerSomborIndex_le_card_cube : G.eulerSomborIndex ≤ (Fintype.card V : ℝ) ^ 3 :=
  G.eulerSomborIndex_le_firstZagrebIndex.trans G.firstZagrebIndex_le_card_cube

end Defs

section RegularMonoIso
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a `d`-regular finite simple graph, $ESO(G) = |E(G)|\,(2\sqrt{2}\,d^2)$. -/
theorem IsRegularOfDegree.ellipticSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.ellipticSomborIndex = (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (d : ℝ) ^ 2) := by
  rw [ellipticSomborIndex_def, h.edgeDegreeSum_eq, ellipticSomborWeight_self (Nat.cast_nonneg d)]

/-- On any regular finite simple graph, $ESO(G) = |E(G)|\,(2\sqrt{2}\,\delta(G)^2)$. -/
theorem IsRegular.ellipticSomborIndex_eq_minDegree (h : G.IsRegular) :
    G.ellipticSomborIndex =
      (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) :=
  h.isRegularOfDegree_minDegree.ellipticSomborIndex_eq

/-- On a `d`-regular finite simple graph, $EU(G) = |E(G)|\,(\sqrt{3}\,d)$. -/
theorem IsRegularOfDegree.eulerSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.eulerSomborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (d : ℝ)) := by
  rw [eulerSomborIndex_def, h.edgeDegreeSum_eq, eulerSomborWeight_self (Nat.cast_nonneg d)]

/-- On any regular finite simple graph, $EU(G) = |E(G)|\,(\sqrt{3}\,\delta(G))$. -/
theorem IsRegular.eulerSomborIndex_eq_minDegree (h : G.IsRegular) :
    G.eulerSomborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (G.minDegree : ℝ)) :=
  h.isRegularOfDegree_minDegree.eulerSomborIndex_eq

/-- Exact elliptic Sombor index of the complete graph `⊤` on `V`. -/
theorem ellipticSomborIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).ellipticSomborIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        (2 * Real.sqrt 2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) := by
  rw [IsRegularOfDegree.top.ellipticSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Exact Euler Sombor index of the complete graph `⊤` on `V`. -/
theorem eulerSomborIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).eulerSomborIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        (Real.sqrt 3 * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [IsRegularOfDegree.top.eulerSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Spanning-subgraph monotonicity of `SimpleGraph.ellipticSomborIndex`. -/
theorem ellipticSomborIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.ellipticSomborIndex ≤ G.ellipticSomborIndex :=
  edgeDegreeSum_mono hHG _ mono_ellipticSomborWeight fun _ _ _ ↦
    ellipticSomborWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Spanning-subgraph monotonicity of `SimpleGraph.eulerSomborIndex`. -/
theorem eulerSomborIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.eulerSomborIndex ≤ G.eulerSomborIndex :=
  edgeDegreeSum_mono hHG _ mono_eulerSomborWeight fun _ _ _ ↦ eulerSomborWeight_nonneg _ _

/-- Graph isomorphisms preserve `SimpleGraph.ellipticSomborIndex`. -/
theorem Iso.ellipticSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.ellipticSomborIndex = H.ellipticSomborIndex :=
  e.edgeDegreeSum_eq _ _

/-- Graph isomorphisms preserve `SimpleGraph.eulerSomborIndex`. -/
theorem Iso.eulerSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.eulerSomborIndex = H.eulerSomborIndex :=
  e.edgeDegreeSum_eq _ _

end RegularMonoIso

/-! ### 3. Cycle and Path Evaluations -/

section CycleAndPathEvaluations

private lemma isRegularOfDegree_cycleGraph' {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `3 ≤ m`, the elliptic Sombor index of `cycleGraph m` is `8 * Real.sqrt 2 * m`. -/
theorem ellipticSomborIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).ellipticSomborIndex = 8 * Real.sqrt 2 * (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph' hm).ellipticSomborIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

/-- For `3 ≤ m`, the Euler Sombor index of `cycleGraph m` is `2 * Real.sqrt 3 * m`. -/
theorem eulerSomborIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).eulerSomborIndex = 2 * Real.sqrt 3 * (m : ℝ) := by
  rw [(isRegularOfDegree_cycleGraph' hm).eulerSomborIndex_eq, card_edgeFinset_cycleGraph hm]
  ring

/-- For `l ≤ 1`, the elliptic Sombor index of `pathGraph l` vanishes. -/
theorem ellipticSomborIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).ellipticSomborIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  exact ellipticSomborIndex_eq_zero_of_subsingleton _

/-- For `l ≤ 1`, the Euler Sombor index of `pathGraph l` vanishes. -/
theorem eulerSomborIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).eulerSomborIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  exact eulerSomborIndex_eq_zero_of_subsingleton _

private def pathGraphTwoIsoTop' : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by simp [pathGraph_two_eq_top]

/-- Boundary evaluation on `pathGraph 2`: $ESO(P_2) = 2\sqrt{2}$. -/
theorem ellipticSomborIndex_pathGraph_two :
    (pathGraph 2).ellipticSomborIndex = 2 * Real.sqrt 2 := by
  rw [pathGraphTwoIsoTop'.ellipticSomborIndex_eq, ellipticSomborIndex_top]
  norm_num

/-- Boundary evaluation on `pathGraph 2`: $EU(P_2) = \sqrt{3}$. -/
theorem eulerSomborIndex_pathGraph_two :
    (pathGraph 2).eulerSomborIndex = Real.sqrt 3 := by
  rw [pathGraphTwoIsoTop'.eulerSomborIndex_eq, eulerSomborIndex_top]
  norm_num

private lemma sum_fin_add_two' {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (k + 2) → α) :
    ∑ i : Fin (k + 2), f i =
      f ⟨0, by omega⟩ + (∑ j : Fin k, f ⟨j.val + 1, by omega⟩) + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

private lemma edgeDegreeSum_pathGraph {l : ℕ} (hl : 3 ≤ l) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (pathGraph l).edgeDegreeSum w hw =
      2 * w 1 2 + ((l : ℝ) - 3) * w 2 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  have hk2 : 2 ≤ k + 3 := by omega
  rw [edgeDegreeSum_def, edgeWeightSum_def, edgeFinset_pathGraph, Finset.sum_map]
  have hsimp : ∑ i : Fin (k + 3 - 1),
      Sym2.lift ⟨fun u v ↦ w ((pathGraph (k + 3)).degree u) ((pathGraph (k + 3)).degree v),
        fun _ _ ↦ hw _ _⟩ (pathGraphEdgeEmb (k + 3) i) =
      ∑ i : Fin (k + 2),
        w ((pathGraph (k + 3)).degree ⟨i.val, by omega⟩)
          ((pathGraph (k + 3)).degree ⟨i.val + 1, by omega⟩) := rfl
  rw [hsimp, sum_fin_add_two', degree_pathGraph_zero hk2,
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨1, by omega⟩)
      (show 0 < 1 by omega) (show 1 + 1 < k + 3 by omega),
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨k + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega),
    show (⟨k + 1 + 1, by omega⟩ : Fin (k + 3)) = ⟨k + 3 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (i := ⟨j.val + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        degree_pathGraph_of_interior (i := ⟨j.val + 1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw 2 1]
  push_cast
  ring

/-- For `3 ≤ l`, the elliptic Sombor index of `pathGraph l` is
$6\sqrt{5} + 8\sqrt{2}\,(l - 3)$. -/
theorem ellipticSomborIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).ellipticSomborIndex =
      6 * Real.sqrt 5 + 8 * Real.sqrt 2 * ((l : ℝ) - 3) := by
  rw [ellipticSomborIndex_def, edgeDegreeSum_pathGraph hl, ellipticSomborWeight_def,
    ellipticSomborWeight_self (by norm_num)]
  norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]
  ring

/-- For `3 ≤ l`, the Euler Sombor index of `pathGraph l` is
$2\sqrt{7} + 2\sqrt{3}\,(l - 3)$. -/
theorem eulerSomborIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).eulerSomborIndex =
      2 * Real.sqrt 7 + 2 * Real.sqrt 3 * ((l : ℝ) - 3) := by
  rw [eulerSomborIndex_def, edgeDegreeSum_pathGraph hl, eulerSomborWeight_def,
    eulerSomborWeight_self (by norm_num)]
  norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 + 1 * 2 = 7 by norm_num]
  ring

end CycleAndPathEvaluations

/-! ### 4. Concrete Nontrivial Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete witness: $ESO(K_3) = 24\sqrt{2}$. -/
theorem ellipticSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).ellipticSomborIndex = 24 * Real.sqrt 2 := by
  rw [ellipticSomborIndex_top]
  norm_num
  ring

/-- Concrete witness: $EU(K_3) = 6\sqrt{3}$. -/
theorem eulerSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).eulerSomborIndex = 6 * Real.sqrt 3 := by
  rw [eulerSomborIndex_top]
  norm_num
  ring

/-- Concrete witness: $ESO(P_3) = 6\sqrt{5}$. -/
theorem ellipticSomborIndex_pathGraph_three :
    (pathGraph 3).ellipticSomborIndex = 6 * Real.sqrt 5 := by
  rw [ellipticSomborIndex_pathGraph (by decide)]
  norm_num

/-- Concrete witness: $EU(P_3) = 2\sqrt{7}$. -/
theorem eulerSomborIndex_pathGraph_three :
    (pathGraph 3).eulerSomborIndex = 2 * Real.sqrt 7 := by
  rw [eulerSomborIndex_pathGraph (by decide)]
  norm_num

/-- Edgeless `Fin 3` witnesses for `ellipticSomborIndex` and `eulerSomborIndex`. -/
theorem somborVariants_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).ellipticSomborIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).eulerSomborIndex = 0 := by
  simp

end Witnesses

end SimpleGraph
