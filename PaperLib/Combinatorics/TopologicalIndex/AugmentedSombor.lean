/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Sombor Index of Finite Simple Graphs

Theory of the **augmented Sombor ratio**
$h(x, y) = \frac{x^2 + y^2}{x + y - 2}$, **augmented Sombor weight**
$\sqrt{h(x, y)} = \sqrt{\frac{x^2 + y^2}{x + y - 2}}$, **augmented Sombor edge weight**, and
**augmented Sombor index** $\mathrm{ASO}(G)$ on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Augmented Sombor ratio**: `SimpleGraph.augmentedSomborRatio`
   $$h(x, y) = \frac{x^2 + y^2}{x + y - 2},$$
   with definitional unfolding, symmetry, nonnegativity and positivity for $x + y > 2$,
   diagonal evaluation $h(a, a) = a + 1 + \frac{1}{a - 1}$ for $a > 1$, exact value $h(2, 2) = 4$,
   and bridge to `SimpleGraph.somborWeight`.
2. **Augmented Sombor weight and edge weight**: `SimpleGraph.augmentedSomborWeight` and
   `SimpleGraph.augmentedSomborEdgeWeight`, with definitional unfolding, symmetry, unconditional
   nonnegativity, strict positivity on $x + y > 2$ and on adjacent vertices of graphs with no
   isolated edge (`SimpleGraph.HasNoIsolatedEdge`), squaring identity, exact value `2` at
   `(2, 2)`, and ratio-monotonicity lemmas.
3. **Augmented Sombor index**: `SimpleGraph.augmentedSomborIndex` via
   `SimpleGraph.degreeTopologicalIndex`, with bridges to `degreeTopologicalIndex` and
   `G.edgeFinset` sums, unconditional nonnegativity, strict positivity on nonempty graphs with no
   isolated edge, vanishing on `⊥` and subsingleton vertex types, `SimpleGraph.Iso` invariance,
   regular-graph evaluation, closed-form formulas on complete graphs `⊤` ($n \ge 3$) and cycle
   graphs `cycleGraph n` ($n \ge 3$), and concrete evaluations on `Fin 3`.

## Main declarations

- **Ratio**: `SimpleGraph.augmentedSomborRatio`, `SimpleGraph.augmentedSomborRatio_def`,
  `SimpleGraph.augmentedSomborRatio_comm`,
  `SimpleGraph.augmentedSomborRatio_eq_somborWeight_sq_div`,
  `SimpleGraph.augmentedSomborRatio_nonneg`, `SimpleGraph.augmentedSomborRatio_pos`,
  `SimpleGraph.augmentedSomborRatio_pos_of_one_le`, `SimpleGraph.augmentedSomborRatio_self`,
  `SimpleGraph.augmentedSomborRatio_two_two`.
- **Real weight**: `SimpleGraph.augmentedSomborWeight`, `SimpleGraph.augmentedSomborWeight_def`,
  `SimpleGraph.augmentedSomborWeight_comm`, `SimpleGraph.augmentedSomborWeight_nonneg`,
  `SimpleGraph.augmentedSomborWeight_pos`, `SimpleGraph.augmentedSomborWeight_pos_of_one_le`,
  `SimpleGraph.sq_augmentedSomborWeight`, `SimpleGraph.augmentedSomborWeight_two_two`,
  `SimpleGraph.augmentedSomborWeight_le_of_ratio_le`,
  `SimpleGraph.augmentedSomborWeight_lt_of_ratio_lt`.
- **Graph edge weight**: `SimpleGraph.augmentedSomborEdgeWeight`,
  `SimpleGraph.augmentedSomborEdgeWeight_def`, `SimpleGraph.augmentedSomborEdgeWeight_comm`,
  `SimpleGraph.augmentedSomborEdgeWeight_nonneg`, `SimpleGraph.augmentedSomborEdgeWeight_pos`.
- **Graph index**: `SimpleGraph.augmentedSomborIndex`, `SimpleGraph.augmentedSomborIndex_def`,
  `SimpleGraph.augmentedSomborIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.augmentedSomborIndex_eq_sum_edgeFinset`,
  `SimpleGraph.augmentedSomborIndex_congr_decidable`,
  `SimpleGraph.augmentedSomborIndex_nonneg`, `SimpleGraph.augmentedSomborIndex_pos`,
  `SimpleGraph.augmentedSomborIndex_bot`,
  `SimpleGraph.augmentedSomborIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.Iso.augmentedSomborIndex_eq`,
  `SimpleGraph.augmentedSomborIndex_of_isRegularOfDegree`,
  `SimpleGraph.augmentedSomborIndex_top`, `SimpleGraph.augmentedSomborIndex_cycleGraph`,
  `SimpleGraph.augmentedSomborIndex_top_fin_three`,
  `SimpleGraph.augmentedSomborIndex_cycleGraph_three`,
  `SimpleGraph.augmentedSomborIndex_bot_fin_three`.

## References

* Kinkar Chandra Das, Akbar Ali, *On the Augmented Sombor Index of Graphs*, arXiv:2512.00618
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

universe u v

/-! ### 1. Augmented Sombor Ratio and Weight -/

section RatioAndWeight

/-- The **augmented Sombor ratio**
$h(x, y) = \frac{x^2 + y^2}{x + y - 2}$ on real degree parameters. -/
@[expose] noncomputable def augmentedSomborRatio (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / (x + y - 2)

/-- Definitional unfolding of `SimpleGraph.augmentedSomborRatio`. -/
theorem augmentedSomborRatio_def (x y : ℝ) :
    augmentedSomborRatio x y = (x ^ 2 + y ^ 2) / (x + y - 2) := rfl

/-- Symmetry of `SimpleGraph.augmentedSomborRatio`. -/
theorem augmentedSomborRatio_comm (x y : ℝ) :
    augmentedSomborRatio x y = augmentedSomborRatio y x := by
  rw [augmentedSomborRatio_def, augmentedSomborRatio_def, add_comm (x ^ 2), add_comm x y]

/-- Bridge expressing `SimpleGraph.augmentedSomborRatio` via `SimpleGraph.somborWeight ^ 2`. -/
theorem augmentedSomborRatio_eq_somborWeight_sq_div (x y : ℝ) :
    augmentedSomborRatio x y = somborWeight x y ^ 2 / (x + y - 2) := by
  rw [augmentedSomborRatio_def, somborWeight_def, Real.sq_sqrt (by positivity)]

/-- Nonnegativity of `SimpleGraph.augmentedSomborRatio` whenever `2 < x + y`. -/
theorem augmentedSomborRatio_nonneg {x y : ℝ} (hxy : 2 < x + y) :
    0 ≤ augmentedSomborRatio x y := by
  rw [augmentedSomborRatio_def]
  exact div_nonneg (by positivity) (by linarith)

/-- Strict positivity of `SimpleGraph.augmentedSomborRatio` when `2 < x + y` and `x ≠ 0 ∨ y ≠ 0`. -/
theorem augmentedSomborRatio_pos {x y : ℝ} (hxy : 2 < x + y) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < augmentedSomborRatio x y := by
  rw [augmentedSomborRatio_def]
  refine div_pos ?_ (by linarith)
  rcases hne with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

/-- Strict positivity of `SimpleGraph.augmentedSomborRatio` when `1 ≤ x` and `2 < x + y`. -/
theorem augmentedSomborRatio_pos_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hxy : 2 < x + y) :
    0 < augmentedSomborRatio x y :=
  augmentedSomborRatio_pos hxy (Or.inl (by linarith))

/-- Diagonal evaluation of `SimpleGraph.augmentedSomborRatio` for `1 < a`:
$h(a, a) = a + 1 + \frac{1}{a - 1}$. -/
theorem augmentedSomborRatio_self {a : ℝ} (ha : 1 < a) :
    augmentedSomborRatio a a = a + 1 + 1 / (a - 1) := by
  rw [augmentedSomborRatio_def]
  have ha1 : a - 1 ≠ 0 := by linarith
  have hden : a + a - 2 ≠ 0 := by linarith
  rw [div_eq_iff hden, add_mul, ← mul_div_cancel_right₀ ((a + 1) * (a + a - 2)) ha1,
    div_mul_eq_mul_div, ← add_div, eq_div_iff ha1]
  ring

/-- Exact evaluation `SimpleGraph.augmentedSomborRatio 2 2 = 4`. -/
theorem augmentedSomborRatio_two_two :
    augmentedSomborRatio 2 2 = 4 := by
  rw [augmentedSomborRatio_def]
  norm_num

/-- The **augmented Sombor weight**
$\sqrt{h(x, y)} = \sqrt{\frac{x^2 + y^2}{x + y - 2}}$ on real degree parameters. -/
@[expose] noncomputable def augmentedSomborWeight (x y : ℝ) : ℝ :=
  Real.sqrt (augmentedSomborRatio x y)

/-- Definitional unfolding of `SimpleGraph.augmentedSomborWeight`. -/
theorem augmentedSomborWeight_def (x y : ℝ) :
    augmentedSomborWeight x y = Real.sqrt (augmentedSomborRatio x y) := rfl

/-- Symmetry of `SimpleGraph.augmentedSomborWeight`. -/
theorem augmentedSomborWeight_comm (x y : ℝ) :
    augmentedSomborWeight x y = augmentedSomborWeight y x := by
  rw [augmentedSomborWeight_def, augmentedSomborWeight_def, augmentedSomborRatio_comm]

/-- Nonnegativity of `SimpleGraph.augmentedSomborWeight`. -/
theorem augmentedSomborWeight_nonneg (x y : ℝ) : 0 ≤ augmentedSomborWeight x y :=
  Real.sqrt_nonneg _

/-- Strict positivity of `SimpleGraph.augmentedSomborWeight` when `2 < x + y` and
`x ≠ 0 ∨ y ≠ 0`. -/
theorem augmentedSomborWeight_pos {x y : ℝ} (hxy : 2 < x + y) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < augmentedSomborWeight x y :=
  Real.sqrt_pos.mpr (augmentedSomborRatio_pos hxy hne)

/-- Strict positivity of `SimpleGraph.augmentedSomborWeight` when `1 ≤ x` and `2 < x + y`. -/
theorem augmentedSomborWeight_pos_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hxy : 2 < x + y) :
    0 < augmentedSomborWeight x y :=
  Real.sqrt_pos.mpr (augmentedSomborRatio_pos_of_one_le hx hxy)

/-- Squaring identity `augmentedSomborWeight x y ^ 2 = augmentedSomborRatio x y` under
`2 < x + y`. -/
theorem sq_augmentedSomborWeight {x y : ℝ} (hxy : 2 < x + y) :
    augmentedSomborWeight x y ^ 2 = augmentedSomborRatio x y :=
  Real.sq_sqrt (augmentedSomborRatio_nonneg hxy)

/-- Exact evaluation `SimpleGraph.augmentedSomborWeight 2 2 = 2`. -/
theorem augmentedSomborWeight_two_two : augmentedSomborWeight 2 2 = 2 := by
  rw [augmentedSomborWeight_def, augmentedSomborRatio_two_two,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Monotonicity of `SimpleGraph.augmentedSomborWeight` from `SimpleGraph.augmentedSomborRatio`. -/
theorem augmentedSomborWeight_le_of_ratio_le {x₁ y₁ x₂ y₂ : ℝ}
    (h : augmentedSomborRatio x₁ y₁ ≤ augmentedSomborRatio x₂ y₂) :
    augmentedSomborWeight x₁ y₁ ≤ augmentedSomborWeight x₂ y₂ :=
  Real.sqrt_le_sqrt h

/-- Strict monotonicity of `SimpleGraph.augmentedSomborWeight` from
`SimpleGraph.augmentedSomborRatio` under positive upper bound. -/
theorem augmentedSomborWeight_lt_of_ratio_lt {x₁ y₁ x₂ y₂ : ℝ}
    (hpos : 0 < augmentedSomborRatio x₂ y₂)
    (h : augmentedSomborRatio x₁ y₁ < augmentedSomborRatio x₂ y₂) :
    augmentedSomborWeight x₁ y₁ < augmentedSomborWeight x₂ y₂ := by
  rw [augmentedSomborWeight_def, augmentedSomborWeight_def,
    Real.sqrt_lt' (Real.sqrt_pos.mpr hpos), Real.sq_sqrt hpos.le]
  exact h

end RatioAndWeight

/-! ### 2. Augmented Sombor Edge Weight -/

section EdgeWeight

/-- The **augmented Sombor edge weight** of a locally finite simple graph `G` on `(u, v)`,
defined as `augmentedSomborWeight (G.degree u) (G.degree v)`. -/
@[expose] noncomputable def augmentedSomborEdgeWeight {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (u v : V) : ℝ :=
  augmentedSomborWeight (G.degree u) (G.degree v)

/-- Definitional unfolding of `SimpleGraph.augmentedSomborEdgeWeight`. -/
theorem augmentedSomborEdgeWeight_def {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (u v : V) :
    G.augmentedSomborEdgeWeight u v = augmentedSomborWeight (G.degree u) (G.degree v) := rfl

/-- Symmetry of `SimpleGraph.augmentedSomborEdgeWeight`. -/
theorem augmentedSomborEdgeWeight_comm {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (u v : V) :
    G.augmentedSomborEdgeWeight u v = G.augmentedSomborEdgeWeight v u :=
  augmentedSomborWeight_comm _ _

/-- Unconditional nonnegativity of `SimpleGraph.augmentedSomborEdgeWeight`. -/
theorem augmentedSomborEdgeWeight_nonneg {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (u v : V) : 0 ≤ G.augmentedSomborEdgeWeight u v :=
  augmentedSomborWeight_nonneg _ _

/-- Strict positivity of `SimpleGraph.augmentedSomborEdgeWeight` on adjacent vertices of a graph
with no isolated edge. -/
theorem augmentedSomborEdgeWeight_pos {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hno : G.HasNoIsolatedEdge) {u v : V} (huv : G.Adj u v) :
    0 < G.augmentedSomborEdgeWeight u v := by
  rw [augmentedSomborEdgeWeight_def]
  have hdu : 1 ≤ G.degree u := huv.degree_pos_left
  have hdv : 1 ≤ G.degree v := huv.degree_pos_right
  have hlt : 2 < G.degree u + G.degree v := by
    rcases (hasNoIsolatedEdge_iff_forall_adj_exists_other_adj G).mp hno u v huv with
      ⟨w, hne, huw⟩ | ⟨w, hne, hvw⟩
    · have hdu2 : 2 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨w, (G.mem_neighborFinset u w).mpr huw, v, (G.mem_neighborFinset u v).mpr huv, hne⟩
      omega
    · have hdv2 : 2 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨w, (G.mem_neighborFinset v w).mpr hvw, u, (G.mem_neighborFinset v u).mpr huv.symm, hne⟩
      omega
  exact augmentedSomborWeight_pos_of_one_le (by exact_mod_cast hdu) (by exact_mod_cast hlt)

end EdgeWeight

/-! ### 3. Augmented Sombor Index -/

section Index

/-- The **augmented Sombor index**
$\mathrm{ASO}(G) = \sum_{\{u, v\} \in E(G)} \sqrt{\frac{d_u^2 + d_v^2}{d_u + d_v - 2}}$
of a finite simple graph `G`. -/
@[expose] noncomputable def augmentedSomborIndex {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.degreeTopologicalIndex augmentedSomborWeight

/-- Definitional unfolding of `SimpleGraph.augmentedSomborIndex`. -/
theorem augmentedSomborIndex_def {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.augmentedSomborIndex = G.degreeTopologicalIndex augmentedSomborWeight := rfl

/-- Bridge expressing `SimpleGraph.augmentedSomborIndex` via
`SimpleGraph.degreeTopologicalIndex`. -/
theorem augmentedSomborIndex_eq_degreeTopologicalIndex {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.augmentedSomborIndex = G.degreeTopologicalIndex augmentedSomborWeight := rfl

/-- Unordered edge-finset expansion of `SimpleGraph.augmentedSomborIndex`. -/
theorem augmentedSomborIndex_eq_sum_edgeFinset {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.augmentedSomborIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨G.augmentedSomborEdgeWeight, G.augmentedSomborEdgeWeight_comm⟩ e := by
  rw [augmentedSomborIndex_def,
    G.degreeTopologicalIndex_eq_sum_edgeFinset _ augmentedSomborWeight_comm]
  rfl

/-- `SimpleGraph.augmentedSomborIndex` is independent of the choice of `DecidableRel G.Adj`. -/
theorem augmentedSomborIndex_congr_decidable {V : Type u} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @augmentedSomborIndex V _ G d₁ = @augmentedSomborIndex V _ G d₂ := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

/-- Unconditional nonnegativity of `SimpleGraph.augmentedSomborIndex` on finite simple graphs. -/
theorem augmentedSomborIndex_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 ≤ G.augmentedSomborIndex := by
  rw [augmentedSomborIndex_eq_sum_edgeFinset]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact G.augmentedSomborEdgeWeight_nonneg u v

/-- Strict positivity of `SimpleGraph.augmentedSomborIndex` for nonempty graphs with no isolated
edge. -/
theorem augmentedSomborIndex_pos {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hno : G.HasNoIsolatedEdge) (hne : G.edgeFinset.Nonempty) :
    0 < G.augmentedSomborIndex := by
  rw [augmentedSomborIndex_eq_sum_edgeFinset]
  refine Finset.sum_pos (fun e he ↦ ?_) hne
  induction e using Sym2.ind with
  | _ u v => exact G.augmentedSomborEdgeWeight_pos hno (G.mem_edgeFinset.mp he)

/-- Vanishing of `SimpleGraph.augmentedSomborIndex` on the edgeless graph `⊥`. -/
@[simp, grind =]
theorem augmentedSomborIndex_bot {V : Type u} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).augmentedSomborIndex = 0 := by
  rw [augmentedSomborIndex_def, degreeTopologicalIndex_bot]

/-- Vanishing of `SimpleGraph.augmentedSomborIndex` on subsingleton vertex types. -/
theorem augmentedSomborIndex_eq_zero_of_subsingleton {V : Type u} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.augmentedSomborIndex = 0 := by
  rw [augmentedSomborIndex_eq_sum_edgeFinset]
  have hedge : G.edgeFinset = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [Subsingleton.elim u v]
  simp [hedge]

/-- Graph isomorphisms preserve `SimpleGraph.augmentedSomborIndex`. -/
theorem Iso.augmentedSomborIndex_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.augmentedSomborIndex = H.augmentedSomborIndex := by
  rw [augmentedSomborIndex_eq_sum_edgeFinset, augmentedSomborIndex_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by
      induction a using Sym2.ind with
      | _ u v => simp [augmentedSomborEdgeWeight_def, e.degree_eq])

/-- Exact evaluation of `SimpleGraph.augmentedSomborIndex` on a `k`-regular graph. -/
theorem augmentedSomborIndex_of_isRegularOfDegree {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.augmentedSomborIndex = (G.edgeFinset.card : ℝ) * augmentedSomborWeight k k := by
  rw [augmentedSomborIndex_def,
    G.degreeTopologicalIndex_eq_card_edgeFinset_mul_of_isRegularOfDegree _ hreg]

/-- Closed-form augmented Sombor index of the complete graph `⊤` on `n ≥ 3` vertices:
$$\mathrm{ASO}(K_n) = \binom{n}{2}\sqrt{n + \frac{1}{n - 2}}.$$ -/
theorem augmentedSomborIndex_top {V : Type u} [Fintype V] [DecidableEq V]
    (hCard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).augmentedSomborIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) := by
  rw [augmentedSomborIndex_of_isRegularOfDegree IsRegularOfDegree.top,
    card_edgeFinset_top_eq_card_choose_two, augmentedSomborWeight_def]
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hgt : (1 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    rw [← hcast]
    exact_mod_cast (by omega : 1 < Fintype.card V - 1)
  rw [hcast, augmentedSomborRatio_self hgt,
    show ((Fintype.card V : ℝ) - 1) + 1 + 1 / (((Fintype.card V : ℝ) - 1) - 1) =
      (Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2) by ring]

/-- Closed-form augmented Sombor index of the cycle graph `cycleGraph n` for `3 ≤ n`:
$$\mathrm{ASO}(C_n) = 2n.$$ -/
theorem augmentedSomborIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).augmentedSomborIndex = 2 * (n : ℝ) := by
  rw [augmentedSomborIndex_of_isRegularOfDegree (isRegularOfDegree_cycleGraph hn),
    card_edgeFinset_cycleGraph hn, Nat.cast_ofNat, augmentedSomborWeight_two_two, mul_comm]

end Index

/-! ### 4. Concrete Evaluations on `Fin 3` -/

section Examples

/-- Concrete evaluation on $K_3$: `(⊤ : SimpleGraph (Fin 3)).augmentedSomborIndex = 6`. -/
theorem augmentedSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).augmentedSomborIndex = 6 := by
  rw [augmentedSomborIndex_top (by decide)]
  have hch : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
  have hc : Fintype.card (Fin 3) = 3 := by decide
  rw [hch, hc]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete evaluation on $C_3$: `(cycleGraph 3).augmentedSomborIndex = 6`. -/
theorem augmentedSomborIndex_cycleGraph_three :
    (cycleGraph 3).augmentedSomborIndex = 6 := by
  rw [augmentedSomborIndex_cycleGraph (by decide)]
  norm_num

/-- Concrete evaluation on $\overline{K}_3$:
`(⊥ : SimpleGraph (Fin 3)).augmentedSomborIndex = 0`. -/
theorem augmentedSomborIndex_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).augmentedSomborIndex = 0 := by
  simp

end Examples

end SimpleGraph
