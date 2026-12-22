/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Second Sombor Index and Extremal Graph and Tree Bounds

Theory (under standard Lean axioms) of Gutman's second Sombor index
$SO_2(G) = \sum_{uv \in E(G)} \frac{|d_u^2 - d_v^2|}{d_u^2 + d_v^2}$ on finite simple graphs
`G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Second Sombor weight and index (`SimpleGraph.secondSomborWeight`,
   `SimpleGraph.secondSomborIndex`)**: algebraic symmetries, `[0, 1]` bounds, ratio-monotonicity,
   bridge to `SimpleGraph.degreeTopologicalIndex`, `⊥`/`⊤`/regular evaluations, and isomorphism
   invariance.
2. **Tree leaf-edge vanishing (`SimpleGraph.edgeDegreeCount_one_one_eq_zero_of_isTree`)**:
   absence of adjacent leaves ($m_{11}(T) = 0$) in finite trees on at least three vertices,
   expressed on `PaperLib.SimpleGraph.edgeDegreeCount` from
   `PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree`.
3. **General graph bounds**:
   $0 \le SO_2(G) \le |E(G)| \frac{\Delta^2 - \delta^2}{\Delta^2 + \delta^2}$,
   componentwise regularity characterization of $SO_2(G) = 0$, and both cleared-denominator and
   $\delta > 0$ ratio equality characterizations of the upper bound.
4. **Canonical trees and extremal tree bounds**: exact evaluations on `SimpleGraph.pathGraph`
   ($0$ on $P_2$, $6/5$ on $P_n$ for $n \ge 3$) and `SimpleGraph.starGraph` ($n \ge 2$), sharp
   upper bound on all trees with $n \ge 2$ vertices (attained iff $T \simeqg S_n$), and sharp lower
   bound $6/5 \le SO_2(T)$ on all trees with $n \ge 3$ vertices (attained iff $T \simeqg P_n$).
5. **Concrete witnesses**: `pathGraph 2`, `pathGraph 3`, `pathGraph 4`, `starGraph (0 : Fin 4)`,
   and the disconnected 3-vertex witness $K_2 \sqcup K_1$.

## Main declarations

- `SimpleGraph.secondSomborWeight`, `SimpleGraph.secondSomborWeight_def`,
  `SimpleGraph.secondSomborWeight_comm`, `SimpleGraph.secondSomborWeight_nonneg`,
  `SimpleGraph.secondSomborWeight_self`, `SimpleGraph.secondSomborWeight_lt_one`,
  `SimpleGraph.secondSomborWeight_le_of_ratio_le`,
  `SimpleGraph.secondSomborWeight_one_le_of_two_le`.
- `SimpleGraph.secondSomborIndex`, `SimpleGraph.secondSomborIndex_def`,
  `SimpleGraph.secondSomborIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.secondSomborIndex_bot`, `SimpleGraph.secondSomborIndex_nonneg`,
  `SimpleGraph.secondSomborIndex_le_card_edgeFinset`,
  `SimpleGraph.Iso.secondSomborIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.secondSomborIndex_eq_zero`,
  `SimpleGraph.IsRegular.secondSomborIndex_eq_zero`, `SimpleGraph.secondSomborIndex_top`.
- `SimpleGraph.edgeDegreeCount_one_one_eq_zero_of_isTree`.
- `SimpleGraph.secondSomborIndex_eq_zero_iff_forall_adj_degree_eq`,
  `SimpleGraph.secondSomborIndex_eq_zero_iff_connectedComponent_isRegular`,
  `SimpleGraph.secondSomborIndex_le_card_mul_maxDegree_minDegree`,
  `SimpleGraph.secondSomborIndex_eq_upper_iff_mul`,
  `SimpleGraph.secondSomborIndex_eq_upper_iff`.
- `SimpleGraph.secondSomborIndex_pathGraph_two`, `SimpleGraph.secondSomborIndex_pathGraph`,
  `SimpleGraph.secondSomborIndex_starGraph`,
  `SimpleGraph.six_fifths_le_secondSomborIndex_of_isTree`,
  `SimpleGraph.secondSomborIndex_eq_six_fifths_iff_iso_pathGraph`,
  `SimpleGraph.secondSomborIndex_le_star_bound_of_isTree`,
  `SimpleGraph.secondSomborIndex_eq_star_bound_iff_exists_eq_starGraph`,
  `SimpleGraph.secondSomborIndex_eq_star_bound_iff_iso_starGraph`.
- `SimpleGraph.secondSomborIndex_pathGraph_three`,
  `SimpleGraph.secondSomborIndex_pathGraph_four`,
  `SimpleGraph.secondSomborIndex_starGraph_four`,
  `SimpleGraph.secondSomborIndex_disconnected_fin_three`.

## References

* Zikai Tang, Hanyuan Deng, *Molecular trees with extremal values of the second Sombor index*,
  arXiv:2208.09154 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Second Sombor Weight -/

section SecondSomborWeight

/-- The **second Sombor weight** $|x^2 - y^2| / (x^2 + y^2)$. -/
noncomputable def secondSomborWeight (x y : ℝ) : ℝ :=
  |x ^ 2 - y ^ 2| / (x ^ 2 + y ^ 2)

/-- Definitional expansion of `SimpleGraph.secondSomborWeight`. -/
theorem secondSomborWeight_def (x y : ℝ) :
    secondSomborWeight x y = |x ^ 2 - y ^ 2| / (x ^ 2 + y ^ 2) := rfl

/-- Symmetry of `SimpleGraph.secondSomborWeight`. -/
theorem secondSomborWeight_comm (x y : ℝ) :
    secondSomborWeight x y = secondSomborWeight y x := by
  rw [secondSomborWeight_def, secondSomborWeight_def, abs_sub_comm, add_comm]

/-- Nonnegativity of `SimpleGraph.secondSomborWeight`. -/
theorem secondSomborWeight_nonneg (x y : ℝ) : 0 ≤ secondSomborWeight x y := by
  rw [secondSomborWeight_def]; positivity

/-- Diagonal vanishing of `SimpleGraph.secondSomborWeight`. -/
@[simp] theorem secondSomborWeight_self (x : ℝ) : secondSomborWeight x x = 0 := by
  simp [secondSomborWeight_def]

/-- Ordered formula for `SimpleGraph.secondSomborWeight` when `x ^ 2 ≤ y ^ 2`. -/
theorem secondSomborWeight_eq_of_le {x y : ℝ} (hxy : x ^ 2 ≤ y ^ 2) :
    secondSomborWeight x y = (y ^ 2 - x ^ 2) / (y ^ 2 + x ^ 2) := by
  rw [secondSomborWeight_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), add_comm]

/-- For nonnegative reals `x, y` not both zero, `secondSomborWeight x y = 0` iff `x = y`. -/
theorem secondSomborWeight_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpos : x ≠ 0 ∨ y ≠ 0) : secondSomborWeight x y = 0 ↔ x = y := by
  have hden : 0 < x ^ 2 + y ^ 2 := by rcases hpos with h | h <;> positivity
  rw [secondSomborWeight_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have hsq : x ^ 2 = y ^ 2 := sub_eq_zero.mp (abs_eq_zero.mp h)
      nlinarith
    · linarith
  · rintro rfl; left; simp

/-- Unconditional upper bound `secondSomborWeight x y ≤ 1`. -/
theorem secondSomborWeight_le_one (x y : ℝ) : secondSomborWeight x y ≤ 1 := by
  rw [secondSomborWeight_def]
  by_cases h : x ^ 2 + y ^ 2 = 0
  · rw [h, div_zero]; exact zero_le_one
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    rcases le_total (x ^ 2) (y ^ 2) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [sq_nonneg x]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [sq_nonneg y]

/-- Strict upper bound `secondSomborWeight x y < 1` when `x ≠ 0` and `y ≠ 0`. -/
theorem secondSomborWeight_lt_one {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    secondSomborWeight x y < 1 := by
  have hden : 0 < x ^ 2 + y ^ 2 := by positivity
  rw [secondSomborWeight_def, div_lt_one hden]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  rcases le_total (x ^ 2) (y ^ 2) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

/-- Ratio monotonicity of `SimpleGraph.secondSomborWeight`: for `0 < a ≤ b` and `0 < c ≤ d`,
`b * c ≤ d * a` implies `secondSomborWeight a b ≤ secondSomborWeight c d`. -/
theorem secondSomborWeight_le_of_ratio_le {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) (hrat : b * c ≤ d * a) :
    secondSomborWeight a b ≤ secondSomborWeight c d := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  rw [secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hab),
      secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hcd),
      div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (b * c) ^ 2 ≤ (d * a) ^ 2 := sq_le_sq' (by nlinarith) hrat
  nlinarith

/-- Ratio equality criterion for `SimpleGraph.secondSomborWeight` on `0 < a ≤ b` and `0 < c ≤ d`. -/
theorem secondSomborWeight_eq_of_ratio_le_iff {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) :
    secondSomborWeight a b = secondSomborWeight c d ↔ b * c = d * a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  rw [secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hab),
      secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hcd),
      div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have hmul : (b * c - d * a) * (b * c + d * a) = 0 := by nlinarith
    have hpos : b * c + d * a ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos)
  · intro h
    have hsq : (b * c) ^ 2 = (d * a) ^ 2 := by rw [h]
    nlinarith

/-- Exact evaluation `secondSomborWeight 1 2 = 3 / 5`. -/
theorem secondSomborWeight_one_two : secondSomborWeight 1 2 = 3 / 5 := by
  rw [secondSomborWeight_def]; norm_num

/-- For every integer `d ≥ 2`, `3 / 5 ≤ secondSomborWeight 1 d`. -/
theorem secondSomborWeight_one_le_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (3 / 5 : ℝ) ≤ secondSomborWeight 1 (d : ℝ) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← secondSomborWeight_one_two]
  apply secondSomborWeight_le_of_ratio_le zero_lt_one zero_lt_one
  · norm_num
  · linarith
  · linarith

/-- For `d ≥ 2`, `secondSomborWeight 1 d = 3 / 5` iff `d = 2`. -/
theorem secondSomborWeight_one_eq_three_fifths_iff {d : ℕ} (hd : 2 ≤ d) :
    secondSomborWeight 1 (d : ℝ) = 3 / 5 ↔ d = 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← secondSomborWeight_one_two, secondSomborWeight_eq_of_ratio_le_iff zero_lt_one zero_lt_one
    (Nat.one_le_cast.mpr (by omega)) (by norm_num)]
  constructor
  · intro h; exact_mod_cast (by linarith : (d : ℝ) = 2)
  · rintro rfl; norm_num

private lemma secondSomborWeight_min_max (a b : ℕ) :
    secondSomborWeight (a : ℝ) (b : ℝ) =
      secondSomborWeight ((min a b : ℕ) : ℝ) ((max a b : ℕ) : ℝ) := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, secondSomborWeight_comm]

end SecondSomborWeight

/-! ### 2. The Second Sombor Index `SimpleGraph.secondSomborIndex` -/

section SecondSomborDefs

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **second Sombor index**
$SO_2(G) = \sum_{uv \in E(G)} \frac{|d_G(u)^2 - d_G(v)^2|}{d_G(u)^2 + d_G(v)^2}$. -/
noncomputable def secondSomborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ secondSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ secondSomborWeight_comm _ _)

/-- Definitional expansion of `SimpleGraph.secondSomborIndex`. -/
theorem secondSomborIndex_def :
    G.secondSomborIndex =
      G.edgeDegreeSum (fun x y ↦ secondSomborWeight (x : ℝ) (y : ℝ))
        (fun _ _ ↦ secondSomborWeight_comm _ _) := rfl

/-- Bridge from `SimpleGraph.secondSomborIndex` to `SimpleGraph.degreeTopologicalIndex`. -/
theorem secondSomborIndex_eq_degreeTopologicalIndex :
    G.secondSomborIndex = G.degreeTopologicalIndex secondSomborWeight := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum secondSomborWeight secondSomborWeight_comm]
  rfl

/-- Vanishing of `SimpleGraph.secondSomborIndex` on the edgeless graph `⊥`. -/
@[simp, grind =] theorem secondSomborIndex_bot : (⊥ : SimpleGraph V).secondSomborIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- Nonnegativity of `SimpleGraph.secondSomborIndex`. -/
theorem secondSomborIndex_nonneg : 0 ≤ G.secondSomborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ secondSomborWeight_nonneg _ _

/-- Upper bound `G.secondSomborIndex ≤ #G.edgeFinset`. -/
theorem secondSomborIndex_le_card_edgeFinset :
    G.secondSomborIndex ≤ (#G.edgeFinset : ℝ) := by
  rw [secondSomborIndex_def, ← mul_one (#G.edgeFinset : ℝ)]
  exact G.edgeDegreeSum_le_card_mul _ fun _ _ _ ↦ secondSomborWeight_le_one _ _

/-- Strict upper bound `G.secondSomborIndex < #G.edgeFinset` when `G.edgeFinset` is nonempty. -/
theorem secondSomborIndex_lt_card_edgeFinset (hne : G.edgeFinset.Nonempty) :
    G.secondSomborIndex < (#G.edgeFinset : ℝ) := by
  rw [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  have hlt : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ),
        fun _ _ ↦ secondSomborWeight_comm _ _⟩ e < (1 : ℝ) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : (G.degree u : ℝ) ≠ 0 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩)
    have hv : (G.degree v : ℝ) ≠ 0 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Nat.cast_ne_zero.mpr
        (Finset.card_ne_zero.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩)
    exact secondSomborWeight_lt_one hu hv
  calc ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ secondSomborWeight_comm _ _⟩ e
      < ∑ _e ∈ G.edgeFinset, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne hlt
    _ = (#G.edgeFinset : ℝ) := by simp

/-- Graph isomorphisms preserve `SimpleGraph.secondSomborIndex`. -/
theorem Iso.secondSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.secondSomborIndex = H.secondSomborIndex :=
  e.edgeDegreeSum_eq _ _

/-- Every `d`-regular finite simple graph has `secondSomborIndex = 0`. -/
theorem IsRegularOfDegree.secondSomborIndex_eq_zero {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.secondSomborIndex = 0 := by
  rw [secondSomborIndex_def, h.edgeDegreeSum_eq, secondSomborWeight_self, mul_zero]

/-- Every regular finite simple graph has `secondSomborIndex = 0`. -/
theorem IsRegular.secondSomborIndex_eq_zero (h : G.IsRegular) : G.secondSomborIndex = 0 :=
  h.isRegularOfDegree_minDegree.secondSomborIndex_eq_zero

/-- Vanishing of `SimpleGraph.secondSomborIndex` on the complete graph `⊤`. -/
@[simp] theorem secondSomborIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).secondSomborIndex = 0 :=
  IsRegularOfDegree.top.secondSomborIndex_eq_zero

end SecondSomborDefs

/-! ### 3. Tree Leaf-Edge Vanishing -/

section LeafEdgeHelpers

variable {V : Type*} [Fintype V]

private lemma one_le_degree_of_mem_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : s(u, v) ∈ G.edgeFinset) :
    1 ≤ G.degree u ∧ 1 ≤ G.degree v := by
  have huv := G.mem_edgeFinset.mp h
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  exact ⟨Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩,
    Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩⟩

private lemma two_le_degree_of_adj_of_degree_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (huv : G.Adj u v) (hu : G.degree u = 1) : 2 ≤ G.degree v := by
  classical
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card :=
    Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨p, hp⟩ := hconn.exists_isPath v w
  have hpne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hw.2)
  have hsnd : G.Adj v p.snd := p.adj_snd hpne
  have hsnd_ne : p.snd ≠ u := by
    intro hpu
    have htne : ¬p.tail.Nil := Walk.not_nil_of_ne (hpu ▸ Ne.symm hw.1)
    have htsnd : G.Adj u p.tail.snd := hpu ▸ p.tail.adj_snd htne
    obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    have heq_v : p.tail.snd = v := (huniq p.tail.snd htsnd).trans (huniq v huv).symm
    have hnodup := hp.support_nodup
    rw [← Walk.cons_tail_eq p hpne, Walk.support_cons, List.nodup_cons] at hnodup
    have hmem : p.tail.snd ∈ p.tail.support := p.tail.getVert_mem_support 1
    rw [heq_v] at hmem
    exact hnodup.1 hmem
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_pair hsnd_ne.symm).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
  rcases Finset.mem_insert.mp hz with hzu | hz
  · rw [hzu]; exact (G.mem_neighborFinset v u).mpr huv.symm
  · rw [Finset.mem_singleton.mp hz]; exact (G.mem_neighborFinset v p.snd).mpr hsnd

/-- In a finite tree with at least three vertices, no edge connects two leaves ($m_{11}(T) = 0$).
-/
theorem edgeDegreeCount_one_one_eq_zero_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    PaperLib.SimpleGraph.edgeDegreeCount T 1 1 = 0 := by
  rw [PaperLib.SimpleGraph.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  have huv : T.Adj u v := T.mem_edgeFinset.mp he
  change Sym2.map (fun w ↦ T.degree w) s(u, v) = s(1, 1) → False
  rw [Sym2.map_mk, Sym2.eq_iff]
  rintro (⟨hu, _⟩ | ⟨_, hv⟩)
  · have := two_le_degree_of_adj_of_degree_eq_one hT.connected hn huv hu; omega
  · have := two_le_degree_of_adj_of_degree_eq_one hT.connected hn huv.symm hv; omega

end LeafEdgeHelpers

/-! ### 4. General Graph Bounds and Component Regularity -/

section GraphBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vanishing criterion: `G.secondSomborIndex = 0` iff adjacent vertices have equal degree. -/
theorem secondSomborIndex_eq_zero_iff_forall_adj_degree_eq :
    G.secondSomborIndex = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact secondSomborWeight_nonneg _ _]
  constructor
  · intro h u v huv
    have he := h s(u, v) (G.mem_edgeFinset.mpr huv)
    rw [Sym2.lift_mk] at he
    have hu1 : (G.degree u : ℝ) ≠ 0 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩)
    exact_mod_cast (secondSomborWeight_eq_zero_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Or.inl hu1)).mp he
  · intro h e he
    induction e using Sym2.ind with | _ u v =>
    change secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) = 0
    rw [h u v (G.mem_edgeFinset.mp he), secondSomborWeight_self]

private lemma degree_connectedComponent_toSimpleGraph_eq
    (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj] (x : c) :
    c.toSimpleGraph.degree x = G.degree x.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.val)
    (fun y hy ↦ (G.mem_neighborFinset x.val y.val).mpr
        ((SimpleGraph.mem_neighborFinset _ x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ?_)
  have hxz : G.Adj x.val z := (G.mem_neighborFinset x.val z).mp hz
  have hzc : z ∈ c.supp := c.mem_supp_of_adj_mem_supp x.property hxz
  exact ⟨⟨z, hzc⟩, (SimpleGraph.mem_neighborFinset _ x ⟨z, hzc⟩).mpr hxz, rfl⟩

/-- Componentwise regularity criterion: `G.secondSomborIndex = 0` iff every connected component
of `G` is regular. -/
theorem secondSomborIndex_eq_zero_iff_connectedComponent_isRegular :
    G.secondSomborIndex = 0 ↔
      ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
        c.toSimpleGraph.IsRegular := by
  rw [secondSomborIndex_eq_zero_iff_forall_adj_degree_eq]
  constructor
  · intro hadj c _ _
    obtain ⟨u, hu⟩ := c.nonempty_supp
    refine ⟨G.degree u, fun x ↦ ?_⟩
    rw [degree_connectedComponent_toSimpleGraph_eq]
    have hwalk : ∀ {y z : V}, G.Walk y z → G.degree y = G.degree z := by
      intro y z p
      induction p with
      | nil => rfl
      | @cons a b _ hab _ ih => exact (hadj a b hab).trans ih
    exact hwalk (c.reachable_of_mem_supp x.property hu).some
  · intro hreg u v huv
    let c := G.connectedComponentMk u
    let _ : Fintype c := Fintype.ofFinite c
    let _ : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
    obtain ⟨d, hd⟩ := hreg c
    have hu : u ∈ c.supp := (c.mem_supp_iff u).mpr rfl
    have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huv
    rw [← degree_connectedComponent_toSimpleGraph_eq G c ⟨u, hu⟩, hd ⟨u, hu⟩,
      ← degree_connectedComponent_toSimpleGraph_eq G c ⟨v, hv⟩, hd ⟨v, hv⟩]

private lemma weight_le_minDegree_maxDegree (hδ : 0 < G.minDegree) {u v : V} (huv : G.Adj u v) :
    secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      secondSomborWeight (G.minDegree : ℝ) (G.maxDegree : ℝ) := by
  obtain ⟨hu1, hv1⟩ := G.one_le_degree_of_mem_edgeFinset (G.mem_edgeFinset.mpr huv)
  have ha : (0 : ℝ) < ((min (G.degree u) (G.degree v) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min hu1 hv1)
  have hδpos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
  rw [secondSomborWeight_min_max]
  apply secondSomborWeight_le_of_ratio_le ha hδpos (Nat.cast_le.mpr min_le_max)
    (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  have hmin : (G.minDegree : ℝ) ≤ ((min (G.degree u) (G.degree v) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_min (G.minDegree_le_degree u) (G.minDegree_le_degree v))
  have hmax : ((max (G.degree u) (G.degree v) : ℕ) : ℝ) ≤ G.maxDegree :=
    Nat.cast_le.mpr (max_le (G.degree_le_maxDegree u) (G.degree_le_maxDegree v))
  exact mul_le_mul hmax hmin hδpos.le (Nat.cast_nonneg _)

/-- Sharp `[δ, Δ]` upper bound:
$SO_2(G) \le |E(G)| (\Delta^2 - \delta^2) / (\Delta^2 + \delta^2)$. -/
theorem secondSomborIndex_le_card_mul_maxDegree_minDegree :
    G.secondSomborIndex ≤
      (#G.edgeFinset : ℝ) *
        (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) := by
  rw [secondSomborIndex_def]
  apply G.edgeDegreeSum_le_card_mul
  intro u v huv
  by_cases hδ : G.minDegree = 0
  · have hΔ : (0 : ℝ) < (G.maxDegree : ℝ) ^ 2 := by
      have h1 : 1 ≤ G.degree u :=
        (G.one_le_degree_of_mem_edgeFinset (G.mem_edgeFinset.mpr huv)).1
      have h2 : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast h1.trans (G.degree_le_maxDegree u)
      positivity
    simp only [hδ, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, add_zero, div_self hΔ.ne']
    exact secondSomborWeight_le_one _ _
  · have hδpos : 0 < G.minDegree := Nat.pos_of_ne_zero hδ
    have hδ0 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
    have hΔle : (G.minDegree : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr G.minDegree_le_maxDegree
    rw [← secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hΔle)]
    exact G.weight_le_minDegree_maxDegree hδpos huv

/-- Unconditional cleared-denominator equality characterization of the `[δ, Δ]` upper bound on
`SimpleGraph.secondSomborIndex`. -/
theorem secondSomborIndex_eq_upper_iff_mul :
    G.secondSomborIndex =
      (#G.edgeFinset : ℝ) *
        (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) ↔
      ∀ u v, G.Adj u v →
        max (G.degree u) (G.degree v) * G.minDegree =
          G.maxDegree * min (G.degree u) (G.degree v) := by
  by_cases hE : G.edgeFinset = ∅
  · have hE' : ∀ u v, ¬G.Adj u v := fun u v huv ↦ by
      have : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
      rw [hE] at this; exact Finset.notMem_empty _ this
    simp [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE, hE']
  obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hE
  have hEne : G.edgeFinset.Nonempty := ⟨e₀, he₀⟩
  have hΔpos : 0 < G.maxDegree := by
    induction e₀ using Sym2.ind with | _ u v =>
    exact lt_of_lt_of_le (G.one_le_degree_of_mem_edgeFinset he₀).1 (G.degree_le_maxDegree u)
  by_cases hδ : G.minDegree = 0
  · constructor
    · intro h
      have hlt : G.secondSomborIndex < (#G.edgeFinset : ℝ) :=
        G.secondSomborIndex_lt_card_edgeFinset hEne
      have hΔR : (0 : ℝ) < (G.maxDegree : ℝ) ^ 2 := by exact_mod_cast Nat.pow_pos hΔpos
      simp only [hδ, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, add_zero, div_self hΔR.ne', mul_one] at h
      exact absurd h hlt.ne
    · intro h
      exfalso
      induction e₀ using Sym2.ind with | _ u₀ v₀ =>
      have heq := h u₀ v₀ (G.mem_edgeFinset.mp he₀)
      rw [hδ, mul_zero] at heq
      obtain ⟨hu1, hv1⟩ := G.one_le_degree_of_mem_edgeFinset he₀
      exact (Nat.mul_ne_zero hΔpos.ne' (lt_min hu1 hv1).ne') heq.symm
  · have hδpos_nat : 0 < G.minDegree := Nat.pos_of_ne_zero hδ
    have hδpos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδpos_nat
    have hΔle : (G.minDegree : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr G.minDegree_le_maxDegree
    let C : ℝ := secondSomborWeight (G.minDegree : ℝ) (G.maxDegree : ℝ)
    let f : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ),
        fun _ _ ↦ secondSomborWeight_comm _ _⟩
    have hC : C = (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
        ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) :=
      secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hΔle)
    have hindex : G.secondSomborIndex = ∑ e ∈ G.edgeFinset, f e := rfl
    have hle : ∀ e ∈ G.edgeFinset, f e ≤ C := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v => exact G.weight_le_minDegree_maxDegree hδpos_nat (G.mem_edgeFinset.mp he)
    have hiff_sum : G.secondSomborIndex = (#G.edgeFinset : ℝ) * C ↔
        ∀ e ∈ G.edgeFinset, f e = C := by
      rw [hindex]
      have hconst : (#G.edgeFinset : ℝ) * C = ∑ _e ∈ G.edgeFinset, C := by simp
      rw [hconst, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_eq_zero_iff_of_nonneg (fun e he ↦ sub_nonneg.mpr (hle e he))]
      exact forall₂_congr fun _ _ ↦ sub_eq_zero.trans eq_comm
    rw [← hC, hiff_sum]
    constructor
    · intro h u v huv
      have he : secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) = C :=
        h s(u, v) (G.mem_edgeFinset.mpr huv)
      rw [secondSomborWeight_min_max] at he
      obtain ⟨hu1, hv1⟩ := G.one_le_degree_of_mem_edgeFinset (G.mem_edgeFinset.mpr huv)
      have ha : (0 : ℝ) < ((min (G.degree u) (G.degree v) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_min hu1 hv1)
      have hr := (secondSomborWeight_eq_of_ratio_le_iff ha hδpos
        (Nat.cast_le.mpr min_le_max) hΔle).mp he
      exact_mod_cast hr
    · intro h e he
      induction e using Sym2.ind with | _ u v =>
      change secondSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) = C
      rw [secondSomborWeight_min_max]
      obtain ⟨hu1, hv1⟩ := G.one_le_degree_of_mem_edgeFinset he
      have ha : (0 : ℝ) < ((min (G.degree u) (G.degree v) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_min hu1 hv1)
      refine (secondSomborWeight_eq_of_ratio_le_iff ha hδpos
        (Nat.cast_le.mpr min_le_max) hΔle).mpr ?_
      exact_mod_cast h u v (G.mem_edgeFinset.mp he)

/-- Ratio equality characterization of the `[δ, Δ]` upper bound when `0 < G.minDegree`. -/
theorem secondSomborIndex_eq_upper_iff (hδ : 0 < G.minDegree) :
    G.secondSomborIndex =
      (#G.edgeFinset : ℝ) *
        (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) ↔
      ∀ u v, G.Adj u v →
        (max (G.degree u) (G.degree v) : ℝ) / (min (G.degree u) (G.degree v) : ℝ) =
          (G.maxDegree : ℝ) / (G.minDegree : ℝ) := by
  rw [secondSomborIndex_eq_upper_iff_mul]
  refine forall₃_congr fun u v huv ↦ ?_
  have hδR : (G.minDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ.ne'
  obtain ⟨hu1, hv1⟩ := G.one_le_degree_of_mem_edgeFinset (G.mem_edgeFinset.mpr huv)
  have hmin_cast : (min (G.degree u) (G.degree v) : ℝ) =
      ((min (G.degree u) (G.degree v) : ℕ) : ℝ) := by norm_cast
  have hmax_cast : (max (G.degree u) (G.degree v) : ℝ) =
      ((max (G.degree u) (G.degree v) : ℕ) : ℝ) := by norm_cast
  have hminR : ((min (G.degree u) (G.degree v) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_min hu1 hv1).ne'
  rw [hmin_cast, hmax_cast, div_eq_div_iff hminR hδR]
  norm_cast

end GraphBounds

/-! ### 5. Canonical Trees (`pathGraph`, `starGraph`) -/

section CanonicalTrees

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨1, by omega⟩, ?_, fun w hw ↦ ?_⟩
  · simp [pathGraph_adj]
  · dsimp only at hw
    rw [pathGraph_adj] at hw
    ext; dsimp at hw ⊢; omega

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨n - 2, by omega⟩, ?_, fun w hw ↦ ?_⟩
  · change (pathGraph n).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
    rw [pathGraph_adj]; right; dsimp; omega
  · dsimp only at hw
    rw [pathGraph_adj] at hw
    ext; dsimp at hw ⊢; omega

private lemma degree_pathGraph_interior {n k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < n) :
    (pathGraph n).degree ⟨k, by omega⟩ = 2 := by
  have hnbr : (pathGraph n).neighborFinset ⟨k, by omega⟩ =
      ({⟨k - 1, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin n)) := by
    ext w
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair]
  simp [Fin.ext_iff]

private noncomputable def pathGraphEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (pathGraph n).edgeFinset :=
  Equiv.ofBijective
    (fun k : Fin (n - 1) ↦ ⟨s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩), by
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; left; rfl⟩)
    ⟨fun i j hij ↦ by
      have h := Sym2.eq_iff.mp (congrArg Subtype.val hij)
      ext
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.mk.inj h1
      · have hi1 : i.val = j.val + 1 := Fin.mk.inj h1
        have hj1 : i.val + 1 = j.val := Fin.mk.inj h2
        omega,
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hadj : (pathGraph n).Adj u v := (pathGraph n).mem_edgeFinset.mp he
      rw [pathGraph_adj] at hadj
      rcases hadj with h | h
      · refine ⟨⟨u.val, by omega⟩, Subtype.ext ?_⟩
        have hv : (⟨u.val + 1, by omega⟩ : Fin n) = v := Fin.ext h
        change s(u, ⟨u.val + 1, by omega⟩) = s(u, v)
        rw [hv]
      · refine ⟨⟨v.val, by omega⟩, Subtype.ext ?_⟩
        have hu : (⟨v.val + 1, by omega⟩ : Fin n) = u := Fin.ext h
        change s(v, ⟨v.val + 1, by omega⟩) = s(u, v)
        rw [hu, Sym2.eq_swap]⟩

/-- On the 2-vertex path `pathGraph 2`, `secondSomborIndex` vanishes. -/
@[simp] theorem secondSomborIndex_pathGraph_two : (pathGraph 2).secondSomborIndex = 0 := by
  have hreg : (pathGraph 2).IsRegularOfDegree 1 := fun v ↦ by
    fin_cases v
    · exact degree_pathGraph_zero le_rfl
    · exact degree_pathGraph_last le_rfl
  exact hreg.secondSomborIndex_eq_zero

/-- For every `n ≥ 3`, `(pathGraph n).secondSomborIndex = 6 / 5`. -/
theorem secondSomborIndex_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).secondSomborIndex = 6 / 5 := by
  rw [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  have hsum : ∑ e ∈ (pathGraph n).edgeFinset,
      Sym2.lift ⟨fun u v ↦ secondSomborWeight ((pathGraph n).degree u : ℝ)
        ((pathGraph n).degree v : ℝ), fun _ _ ↦ secondSomborWeight_comm _ _⟩ e =
      ∑ k : Fin (n - 1), secondSomborWeight ((pathGraph n).degree ⟨k.val, by omega⟩ : ℝ)
        ((pathGraph n).degree ⟨k.val + 1, by omega⟩ : ℝ) := by
    rw [← Finset.sum_coe_sort (pathGraph n).edgeFinset,
      ← Equiv.sum_comp (pathGraphEdgeEquiv n)]
    rfl
  rw [hsum]
  have hterm : ∀ k : Fin (n - 1),
      secondSomborWeight ((pathGraph n).degree ⟨k.val, by omega⟩ : ℝ)
        ((pathGraph n).degree ⟨k.val + 1, by omega⟩ : ℝ) =
      (if k.val = 0 then (3 / 5 : ℝ) else 0) + (if k.val = n - 2 then (3 / 5 : ℝ) else 0) := by
    intro k
    by_cases hk0 : k.val = 0
    · have hu : (pathGraph n).degree ⟨k.val, by omega⟩ = 1 := by
        convert degree_pathGraph_zero (n := n) (by omega) using 2; ext; exact hk0
      have hv : (pathGraph n).degree ⟨k.val + 1, by omega⟩ = 2 :=
        degree_pathGraph_interior (n := n) (by omega) (by omega)
      have hne0 : (0 : ℕ) ≠ n - 2 := by omega
      rw [hu, hv, Nat.cast_one, Nat.cast_ofNat, secondSomborWeight_one_two, ite_eq_left hk0,
        ite_eq_right (hk0 ▸ hne0), add_zero]
    · by_cases hkl : k.val = n - 2
      · have hu : (pathGraph n).degree ⟨k.val, by omega⟩ = 2 :=
          degree_pathGraph_interior (n := n) (by omega) (by omega)
        have hv : (pathGraph n).degree ⟨k.val + 1, by omega⟩ = 1 := by
          convert degree_pathGraph_last (n := n) (by omega) using 2; ext; dsimp; omega
        rw [hu, hv, Nat.cast_ofNat, Nat.cast_one, secondSomborWeight_comm,
          secondSomborWeight_one_two, ite_eq_right hk0, ite_eq_left hkl, zero_add]
      · have hu : (pathGraph n).degree ⟨k.val, by omega⟩ = 2 :=
          degree_pathGraph_interior (n := n) (by omega) (by omega)
        have hv : (pathGraph n).degree ⟨k.val + 1, by omega⟩ = 2 :=
          degree_pathGraph_interior (n := n) (by omega) (by omega)
        rw [hu, hv, secondSomborWeight_self, ite_eq_right hk0, ite_eq_right hkl, add_zero]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_add_distrib]
  have hz : ∑ k : Fin (n - 1), (if k.val = 0 then (3 / 5 : ℝ) else 0) = 3 / 5 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hk; simp [Fin.ext_iff] at hk; simp [hk]
    · simp
  have hl : ∑ k : Fin (n - 1), (if k.val = n - 2 then (3 / 5 : ℝ) else 0) = 3 / 5 := by
    rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
    · simp
    · intro k _ hk; simp [Fin.ext_iff] at hk; simp [hk]
    · simp
  rw [hz, hl]; norm_num

private noncomputable def starGraphEdgeEquiv {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    {v : V // v ≠ r} ≃ (starGraph r).edgeFinset :=
  Equiv.ofBijective
    (fun v : {v : V // v ≠ r} ↦ ⟨s(r, v.val), by
      rw [mem_edgeFinset, mem_edgeSet, starGraph_adj]; exact ⟨v.property.symm, Or.inl rfl⟩⟩)
    ⟨fun a b hab ↦ by
      have h := Sym2.eq_iff.mp (congrArg Subtype.val hab)
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · exact (b.property h1.symm).elim,
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hadj : (starGraph r).Adj u v := (starGraph r).mem_edgeFinset.mp he
      rw [starGraph_adj] at hadj
      rcases hadj.2 with rfl | rfl
      · exact ⟨⟨v, hadj.1.symm⟩, rfl⟩
      · exact ⟨⟨u, hadj.1⟩, Subtype.ext Sym2.eq_swap⟩⟩

/-- Closed-form `secondSomborIndex` of the star graph `starGraph r` on `2 ≤ Fintype.card V`
vertices. -/
theorem secondSomborIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    (hn : 2 ≤ Fintype.card V) :
    (starGraph r).secondSomborIndex =
      (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) - 1)) /
        ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) := by
  rw [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_coe_sort (starGraph r).edgeFinset,
    ← Equiv.sum_comp (starGraphEdgeEquiv r)]
  have hterm : ∀ v : {v : V // v ≠ r},
      secondSomborWeight ((starGraph r).degree r : ℝ) ((starGraph r).degree v.val : ℝ) =
        ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) /
          ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) := by
    intro v
    rw [degree_starGraph_center, degree_starGraph_of_ne_center v.property, secondSomborWeight_comm,
      Nat.cast_one]
    have h1 : (1 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1)
    rw [secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) h1),
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    congr 1 <;> ring
  have hsum : ∑ v : {v : V // v ≠ r},
      Sym2.lift ⟨fun u w ↦ secondSomborWeight ((starGraph r).degree u : ℝ)
        ((starGraph r).degree w : ℝ), fun _ _ ↦ secondSomborWeight_comm _ _⟩
        ((starGraphEdgeEquiv r v).val) =
      ∑ _v : {v : V // v ≠ r},
        ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) /
          ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) :=
    Finset.sum_congr rfl fun v _ ↦ hterm v
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  ring

end CanonicalTrees

/-! ### 6. Extremal Tree Bounds -/

section TreeBounds

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

private def pendantEdges (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (G.degree u = 1 ∨ G.degree v = 1),
      fun u v ↦ by simp [or_comm]⟩ e

private lemma leaves_card_eq_pendantEdges_card (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    T.leaves.card = (pendantEdges T).card := by
  classical
  have hf : ∀ v ∈ T.leaves, ∃ u, T.Adj v u := fun v hv ↦ by
    obtain ⟨u, huv, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_leaves_iff.mp hv)
    exact ⟨u, huv⟩
  choose g hg using hf
  refine Finset.card_bij (fun v hv ↦ s(v, g v hv)) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr (hg v hv)), ?_⟩
    rw [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl (mem_leaves_iff.mp hv)
  · have hv₁d : T.degree v₁ = 1 := mem_leaves_iff.mp hv₁
    have hg₂d : 2 ≤ T.degree (g v₂ hv₂) :=
      two_le_degree_of_adj_of_degree_eq_one hT.connected hn (hg v₂ hv₂) (mem_leaves_iff.mp hv₂)
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · rw [h1] at hv₁d; omega
  · obtain ⟨heE, hep⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
    rw [Sym2.lift_mk, decide_eq_true_eq] at hep
    have hab : T.Adj a b := T.mem_edgeFinset.mp heE
    rcases hep with ha | hb
    · have haL : a ∈ T.leaves := mem_leaves_iff.mpr ha
      obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
      have hgb : g a haL = b := (huniq _ (hg a haL)).trans (huniq b hab).symm
      exact ⟨a, haL, by rw [hgb]⟩
    · have hbL : b ∈ T.leaves := mem_leaves_iff.mpr hb
      obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hb
      have hga : g b hbL = a := (huniq _ (hg b hbL)).trans (huniq a hab.symm).symm
      exact ⟨b, hbL, by rw [hga, Sym2.eq_swap]⟩

private lemma pendant_weight_ge_three_fifths (hT : T.IsTree) (hn : 3 ≤ Fintype.card V)
    {e : Sym2 V} (he : e ∈ pendantEdges T) :
    (3 / 5 : ℝ) ≤ Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
      fun _ _ ↦ secondSomborWeight_comm _ _⟩ e := by
  obtain ⟨heE, hep⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.lift_mk, decide_eq_true_eq] at hep
  change (3 / 5 : ℝ) ≤ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ)
  have huv := T.mem_edgeFinset.mp heE
  rcases hep with hu | hv
  · have hdv := two_le_degree_of_adj_of_degree_eq_one hT.connected hn huv hu
    simpa [hu] using secondSomborWeight_one_le_of_two_le hdv
  · have hdu := two_le_degree_of_adj_of_degree_eq_one hT.connected hn huv.symm hv
    rw [secondSomborWeight_comm]
    simpa [hv] using secondSomborWeight_one_le_of_two_le hdu

private lemma sum_pendantEdges_ge_card_mul (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    ((pendantEdges T).card : ℝ) * (3 / 5 : ℝ) ≤
      ∑ e ∈ pendantEdges T,
        Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
          fun _ _ ↦ secondSomborWeight_comm _ _⟩ e := by
  calc ((pendantEdges T).card : ℝ) * (3 / 5 : ℝ)
      = ∑ _e ∈ pendantEdges T, (3 / 5 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun e he ↦ pendant_weight_ge_three_fifths hT hn he

/-- Sharp lower bound `6 / 5 ≤ T.secondSomborIndex` for any finite tree on at least three
vertices. -/
theorem six_fifths_le_secondSomborIndex_of_isTree (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (6 / 5 : ℝ) ≤ T.secondSomborIndex := by
  classical
  have hsub : pendantEdges T ⊆ T.edgeFinset := Finset.filter_subset _ T.edgeFinset
  rw [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, ← Finset.sum_sdiff hsub]
  have hcard : (2 : ℝ) ≤ (pendantEdges T).card := by
    rw [← leaves_card_eq_pendantEdges_card hT hn]
    exact_mod_cast hT.two_le_card_leaves (by omega)
  have h1 : (6 / 5 : ℝ) ≤ ∑ e ∈ pendantEdges T,
      Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
        fun _ _ ↦ secondSomborWeight_comm _ _⟩ e := by
    have h65 : (6 / 5 : ℝ) ≤ ((pendantEdges T).card : ℝ) * (3 / 5 : ℝ) := by linarith
    exact h65.trans (sum_pendantEdges_ge_card_mul hT hn)
  have h2 : 0 ≤ ∑ e ∈ T.edgeFinset \ pendantEdges T,
      Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
        fun _ _ ↦ secondSomborWeight_comm _ _⟩ e :=
    Finset.sum_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact secondSomborWeight_nonneg _ _
  linarith

/-- On a finite tree `T` with `3 ≤ Fintype.card V`, `T.secondSomborIndex = 6 / 5` iff `T` is
isomorphic to `pathGraph (Fintype.card V)`. -/
theorem secondSomborIndex_eq_six_fifths_iff_iso_pathGraph (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) :
    T.secondSomborIndex = 6 / 5 ↔ Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  constructor
  · intro h
    have hsub : pendantEdges T ⊆ T.edgeFinset := Finset.filter_subset _ T.edgeFinset
    have hr_ge : 0 ≤ ∑ e ∈ T.edgeFinset \ pendantEdges T,
        Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
          fun _ _ ↦ secondSomborWeight_comm _ _⟩ e :=
      Finset.sum_nonneg fun e _ ↦ by
        induction e using Sym2.ind with | _ u v => exact secondSomborWeight_nonneg _ _
    rw [secondSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, ← Finset.sum_sdiff hsub] at h
    have hp_le : ∑ e ∈ pendantEdges T,
        Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
          fun _ _ ↦ secondSomborWeight_comm _ _⟩ e ≤ 6 / 5 := by linarith
    have hcard_le : (pendantEdges T).card ≤ 2 := by
      by_contra hgt
      have h3 : (3 : ℝ) ≤ (pendantEdges T).card := by
        exact_mod_cast (by omega : 3 ≤ (pendantEdges T).card)
      have h9 : (9 / 5 : ℝ) ≤ ((pendantEdges T).card : ℝ) * (3 / 5 : ℝ) := by linarith
      linarith [h9.trans (sum_pendantEdges_ge_card_mul hT hn)]
    have hleaves_eq : T.leaves.card = 2 := by
      have hge := hT.two_le_card_leaves (by omega)
      have hpe := leaves_card_eq_pendantEdges_card hT hn
      omega
    have hdeg_le_two : ∀ v : V, T.degree v ≤ 2 := by
      have hsum_deg := T.sum_degrees_eq_twice_card_edges
      have hcardE := hT.card_edgeFinset
      have hsplit_sum : ∑ v : V, T.degree v =
          (∑ v ∈ T.leaves, T.degree v) + ∑ v ∈ Finset.univ \ T.leaves, T.degree v := by
        rw [← Finset.sum_sdiff (Finset.subset_univ T.leaves)]; ring
      have hL : ∑ v ∈ T.leaves, T.degree v = 2 := by
        rw [Finset.sum_congr rfl (fun v hv ↦ mem_leaves_iff.mp hv), Finset.sum_const, hleaves_eq]
        rfl
      have hI_ge : ∀ v ∈ Finset.univ \ T.leaves, 2 ≤ T.degree v := fun v hv ↦
        (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (by rw [internalNodes_eq_sdiff]; exact hv)
      have hI_card : (Finset.univ \ T.leaves).card = Fintype.card V - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hleaves_eq]
      have hI_sum_eq : ∑ v ∈ Finset.univ \ T.leaves, T.degree v = 2 * (Fintype.card V - 2) := by
        have hlo : 2 * (Fintype.card V - 2) ≤ ∑ v ∈ Finset.univ \ T.leaves, T.degree v := by
          calc 2 * (Fintype.card V - 2) = ∑ _v ∈ Finset.univ \ T.leaves, 2 := by
                rw [Finset.sum_const, hI_card, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum hI_ge
        omega
      have hI_eq : ∀ v ∈ Finset.univ \ T.leaves, T.degree v = 2 := by
        have hsub0 : ∑ v ∈ Finset.univ \ T.leaves, (T.degree v - 2) = 0 := by
          have : ∑ v ∈ Finset.univ \ T.leaves, (T.degree v - 2) +
              ∑ _v ∈ Finset.univ \ T.leaves, 2 = ∑ v ∈ Finset.univ \ T.leaves, T.degree v := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hI_ge v hv)
          rw [Finset.sum_const, hI_card, smul_eq_mul, hI_sum_eq] at this; omega
        intro v hv
        have := (Finset.sum_eq_zero_iff.mp hsub0) v hv
        have := hI_ge v hv; omega
      intro v
      by_cases hv : v ∈ T.leaves
      · have := mem_leaves_iff.mp hv; omega
      · have := hI_eq v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩); omega
    exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg_le_two
  · rintro ⟨e⟩; rw [e.secondSomborIndex_eq, secondSomborIndex_pathGraph hn]

private lemma weight_le_star_bound (hn : 2 ≤ Fintype.card V)
    {u v : V} (huv : T.Adj u v) :
    secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ) ≤
      secondSomborWeight 1 ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨hu1, hv1⟩ := T.one_le_degree_of_mem_edgeFinset (T.mem_edgeFinset.mpr huv)
  have ha : (0 : ℝ) < ((min (T.degree u) (T.degree v) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min hu1 hv1)
  have hnR : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by linarith
  rw [secondSomborWeight_min_max]
  apply secondSomborWeight_le_of_ratio_le ha zero_lt_one (Nat.cast_le.mpr min_le_max) hn1
  have hmax_nat : max (T.degree u) (T.degree v) ≤ Fintype.card V - 1 :=
    max_le (Nat.le_sub_one_of_lt (T.degree_lt_card_verts u))
      (Nat.le_sub_one_of_lt (T.degree_lt_card_verts v))
  have hmax : ((max (T.degree u) (T.degree v) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    exact Nat.cast_le.mpr hmax_nat
  have hmin : (1 : ℝ) ≤ ((min (T.degree u) (T.degree v) : ℕ) : ℝ) := by
    exact_mod_cast le_min hu1 hv1
  nlinarith

private lemma secondSomborWeight_one_card_sub_one (n : ℕ) (hn : 2 ≤ n) :
    secondSomborWeight 1 ((n : ℝ) - 1) =
      ((n : ℝ) ^ 2 - 2 * (n : ℝ)) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  rw [secondSomborWeight_eq_of_le (sq_le_sq' (by linarith) hn1)]
  congr 1 <;> ring

/-- Sharp star upper bound on `T.secondSomborIndex` for any finite tree with
`2 ≤ Fintype.card V`. -/
theorem secondSomborIndex_le_star_bound_of_isTree (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.secondSomborIndex ≤
      (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) - 1)) /
        ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) := by
  have hcardE_nat : #T.edgeFinset = Fintype.card V - 1 := by have := hT.card_edgeFinset; omega
  have hcardE : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [hcardE_nat, Nat.cast_sub (by omega), Nat.cast_one]
  rw [secondSomborIndex_def, show (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) *
      ((Fintype.card V : ℝ) - 1)) /
      ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) =
      (#T.edgeFinset : ℝ) * secondSomborWeight 1 ((Fintype.card V : ℝ) - 1) by
      rw [hcardE, secondSomborWeight_one_card_sub_one (Fintype.card V) hn]; ring]
  exact T.edgeDegreeSum_le_card_mul _ fun u v huv ↦ weight_le_star_bound hn huv

/-- On a finite tree `T` with `2 ≤ Fintype.card V`, `T.secondSomborIndex` attains the star upper
bound iff `T = starGraph r` for some center `r : V`. -/
theorem secondSomborIndex_eq_star_bound_iff_exists_eq_starGraph
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.secondSomborIndex =
      (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) - 1)) /
        ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) ↔
      ∃ r : V, T = starGraph r := by
  classical
  constructor
  · intro h
    by_cases hn2 : Fintype.card V = 2
    · obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      refine ⟨u, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun w hwu ↦ ?_)
        hT.isAcyclic.cliqueFree_three⟩
      have hpair : (Finset.univ : Finset V) = {u, v} := by
        symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair huv, Finset.card_univ, hn2]
      have hwuv : w ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ w
      rcases Finset.mem_insert.mp hwuv with rfl | hwv
      · exact (hwu rfl).elim
      · rw [Finset.mem_singleton.mp hwv]
        obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
        have hlen : p.length < 2 := hn2 ▸ hp.length_lt
        have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
        have hlen1 : p.length = 1 := by omega
        exact (hlen1 ▸ Walk.getVert_length p) ▸ p.adj_snd (Walk.not_nil_of_ne huv)
    · have hn3 : 3 ≤ Fintype.card V := by omega
      have hcardE_nat : #T.edgeFinset = Fintype.card V - 1 := by have := hT.card_edgeFinset; omega
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #T.edgeFinset)
      let U : ℝ := secondSomborWeight 1 ((Fintype.card V : ℝ) - 1)
      have hcardE_R : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [hcardE_nat, Nat.cast_sub (by omega), Nat.cast_one]
      have hU_eq : U * (#T.edgeFinset : ℝ) =
          (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) - 1)) /
            ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) := by
        dsimp [U]; rw [secondSomborWeight_one_card_sub_one (Fintype.card V) hn, hcardE_R]; ring
      have hsum_eq : ∑ e ∈ T.edgeFinset, (U -
          Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
            fun _ _ ↦ secondSomborWeight_comm _ _⟩ e) = 0 := by
        have hsum_index : ∑ e ∈ T.edgeFinset,
            Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
              fun _ _ ↦ secondSomborWeight_comm _ _⟩ e = T.secondSomborIndex := rfl
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_index, h, ← hU_eq]; ring
      have he0_eq : Sym2.lift ⟨fun u v ↦ secondSomborWeight (T.degree u : ℝ) (T.degree v : ℝ),
          fun _ _ ↦ secondSomborWeight_comm _ _⟩ e₀ = U := by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun e he ↦ sub_nonneg.mpr (by
          induction e using Sym2.ind with
          | _ u v => exact weight_le_star_bound hn (T.mem_edgeFinset.mp he))).mp
          hsum_eq e₀ he₀
        linarith
      induction e₀ using Sym2.ind with | _ u₀ v₀ =>
      have he0_w : secondSomborWeight (T.degree u₀ : ℝ) (T.degree v₀ : ℝ) = U := he0_eq
      obtain ⟨hu1, hv1⟩ := T.one_le_degree_of_mem_edgeFinset he₀
      have ha : (0 : ℝ) < ((min (T.degree u₀) (T.degree v₀) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_min hu1 hv1)
      have hn3R : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
      have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by linarith
      rw [secondSomborWeight_min_max] at he0_w
      have hrat := (secondSomborWeight_eq_of_ratio_le_iff ha zero_lt_one
        (Nat.cast_le.mpr min_le_max) hn1).mp he0_w
      have hmaxR : ((max (T.degree u₀) (T.degree v₀) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
        exact Nat.cast_le.mpr (max_le (Nat.le_sub_one_of_lt (T.degree_lt_card_verts u₀))
          (Nat.le_sub_one_of_lt (T.degree_lt_card_verts v₀)))
      have hminR : (1 : ℝ) ≤ ((min (T.degree u₀) (T.degree v₀) : ℕ) : ℝ) := by
        exact_mod_cast le_min hu1 hv1
      have hmin_eq1 : ((min (T.degree u₀) (T.degree v₀) : ℕ) : ℝ) = 1 := by nlinarith
      have hmax_eq : ((max (T.degree u₀) (T.degree v₀) : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
        nlinarith [hrat, hmin_eq1]
      have hmax_nat : max (T.degree u₀) (T.degree v₀) = Fintype.card V - 1 := by
        have : ((max (T.degree u₀) (T.degree v₀) : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]; exact hmax_eq
        exact_mod_cast this
      have hex_center : ∃ r : V, T.degree r = Fintype.card V - 1 := by
        rcases le_total (T.degree u₀) (T.degree v₀) with h' | h'
        · exact ⟨v₀, by rwa [max_eq_right h'] at hmax_nat⟩
        · exact ⟨u₀, by rwa [max_eq_left h'] at hmax_nat⟩
      obtain ⟨r, hr⟩ := hex_center
      refine ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun w hwr ↦ ?_)
        hT.isAcyclic.cliqueFree_three⟩
      have hsub : T.neighborFinset r ⊆ Finset.univ.erase r := fun z hz ↦
        Finset.mem_erase.mpr ⟨((T.mem_neighborFinset r z).mp hz).ne', Finset.mem_univ _⟩
      have hcard_eq : (T.neighborFinset r).card = (Finset.univ.erase r).card := by
        rw [T.card_neighborFinset_eq_degree, hr, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
      have heq_set := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      exact (T.mem_neighborFinset r w).mp
        (heq_set ▸ Finset.mem_erase.mpr ⟨hwr.symm, Finset.mem_univ _⟩)
  · rintro ⟨r, rfl⟩
    convert secondSomborIndex_starGraph r hn

/-- On a finite tree `T` with `2 ≤ Fintype.card V`, `T.secondSomborIndex` attains the star upper
bound iff `T` is isomorphic to `starGraph 0` on `Fin (Fintype.card V)`. -/
theorem secondSomborIndex_eq_star_bound_iff_iso_starGraph
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.secondSomborIndex =
      (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) - 1)) /
        ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) ↔
      Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  classical
  rw [secondSomborIndex_eq_star_bound_iff_exists_eq_starGraph hT hn]
  constructor
  · rintro ⟨r, rfl⟩
    let e0 := Fintype.equivFin V
    let sw := Equiv.swap (e0 r) (⟨0, by omega⟩ : Fin (Fintype.card V))
    let f : V ≃ Fin (Fintype.card V) := e0.trans sw
    have hfr : f r = ⟨0, by omega⟩ := by simp [f, sw]
    refine ⟨⟨f, fun {x y} ↦ ?_⟩⟩
    simp only [starGraph_adj, f.injective.ne_iff]
    constructor
    · rintro ⟨hxy, hx | hy⟩
      · exact ⟨hxy, Or.inl (f.injective (hx.trans hfr.symm))⟩
      · exact ⟨hxy, Or.inr (f.injective (hy.trans hfr.symm))⟩
    · rintro ⟨hxy, rfl | rfl⟩
      · exact ⟨hxy, Or.inl hfr⟩
      · exact ⟨hxy, Or.inr hfr⟩
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, by omega⟩, ?_⟩
    ext x y
    rw [← e.map_rel_iff, starGraph_adj, starGraph_adj, e.injective.ne_iff]
    constructor
    · rintro ⟨hxy, hx | hy⟩
      · exact ⟨hxy, Or.inl (e.eq_symm_apply.mpr hx)⟩
      · exact ⟨hxy, Or.inr (e.eq_symm_apply.mpr hy)⟩
    · rintro ⟨hxy, rfl | rfl⟩
      · exact ⟨hxy, Or.inl (e.apply_symm_apply _)⟩
      · exact ⟨hxy, Or.inr (e.apply_symm_apply _)⟩

end TreeBounds

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete evaluation `(pathGraph 3).secondSomborIndex = 6 / 5`. -/
theorem secondSomborIndex_pathGraph_three : (pathGraph 3).secondSomborIndex = 6 / 5 :=
  secondSomborIndex_pathGraph le_rfl

/-- Concrete evaluation `(pathGraph 4).secondSomborIndex = 6 / 5`. -/
theorem secondSomborIndex_pathGraph_four : (pathGraph 4).secondSomborIndex = 6 / 5 :=
  secondSomborIndex_pathGraph (by omega)

/-- Concrete evaluation `(starGraph (0 : Fin 4)).secondSomborIndex = 12 / 5`. -/
theorem secondSomborIndex_starGraph_four :
    (starGraph (0 : Fin 4)).secondSomborIndex = 12 / 5 := by
  rw [secondSomborIndex_starGraph (0 : Fin 4) (by simp)]
  norm_num

private def singleEdgeFinThree : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

private instance instDecidableRelSingleEdgeFinThreeAdj :
    DecidableRel singleEdgeFinThree.Adj := fun u v ↦ by
  dsimp [singleEdgeFinThree]; infer_instance

/-- Concrete 3-vertex disconnected witness $K_2 \sqcup K_1$: every component is regular,
$SO_2(G) = 0$, yet $G$ itself is not regular (since vertex `2` has degree `0` while `0, 1`
have degree `1`). -/
theorem secondSomborIndex_disconnected_fin_three :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.secondSomborIndex = 0 ∧ ¬G.IsRegular ∧
      ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
        c.toSimpleGraph.IsRegular := by
  have hzero : singleEdgeFinThree.secondSomborIndex = 0 := by
    rw [secondSomborIndex_eq_zero_iff_forall_adj_degree_eq]
    intro u v huv
    revert huv
    fin_cases u <;> fin_cases v <;> decide
  refine ⟨singleEdgeFinThree, inferInstance, hzero, ?_,
    (secondSomborIndex_eq_zero_iff_connectedComponent_isRegular singleEdgeFinThree).mp hzero⟩
  rintro ⟨d, hd⟩
  have e0 : singleEdgeFinThree.degree 0 = d := hd 0
  have e2 : singleEdgeFinThree.degree 2 = d := hd 2
  have h0 : singleEdgeFinThree.degree 0 = 1 := by decide
  have h2 : singleEdgeFinThree.degree 2 = 0 := by decide
  omega

end Witnesses

end SimpleGraph
