/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.TopologicalIndex.Operations
import PaperLib.Combinatorics.TopologicalIndex.Parametric
import Mathlib.Tactic.Positivity

/-!
# Hyperbolic Sombor, Complementary Diminished Sombor, and Diminished Sombor Indices

Theory (under standard Lean axioms) of the hyperbolic Sombor weight
`SimpleGraph.hyperbolicSomborWeight`, the complementary diminished Sombor weight
`SimpleGraph.complementaryDiminishedSomborWeight`, the diminished Sombor weight
`SimpleGraph.diminishedSomborWeight`, and the corresponding degree-based topological indices
`SimpleGraph.hyperbolicSomborIndex` ($HSO$), `SimpleGraph.complementaryDiminishedSomborIndex`
($CDSO$), and `SimpleGraph.diminishedSomborIndex` ($DSO$) on finite simple graphs:

1. **Weights and comparisons**: symmetry, zero/diagonal formulas, positivity, $\sqrt{2}$ extrema
   with equality iff $x = y$, and the pointwise chain $\phi_{DSO} \le \phi_{CDSO} \le \phi_{HSO}$.
2. **Indices and evaluations**: `edgeDegreeSum` definitions, `degreeTopologicalIndex` bridges,
   `⊥`/subsingleton vanishing, nonnegativity, positivity, regular/`⊤`/`Iso`/`⊕g` laws, and exact
   `cycleGraph`, `pathGraph`, and `starGraph` formulas.
3. **Global comparisons, rigidity, and witnesses**: $DSO \le CDSO \le \sqrt{2}|E| \le HSO$,
   `SimpleGraph.IsComponentRegular` and connected `SimpleGraph.IsRegular` rigidity, and concrete
   finite witnesses on $K_3$, $P_3$, $\overline{K}_3$, and $K_2 \sqcup K_3$.

## References

* Abeer M. Albalahi, Shibsankar Das, Akbar Ali, Jayjit Barman, Amjad E. Hamza, *On the
  Hyperbolic Sombor Index and Its Counterpart*, arXiv:2510.24809 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Hyperbolic, Complementary Diminished, and Diminished Sombor Weights -/

section Weights

private lemma sqrt_sq_add_sq_hso {d : ℝ} (hd : 0 < d) :
    Real.sqrt (d ^ 2 + d ^ 2) = Real.sqrt 2 * d := by
  rw [show d ^ 2 + d ^ 2 = 2 * d ^ 2 by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq hd.le]

private lemma eq_of_sq_add_sq_eq_two_mul_sq_hso {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z = x ∨ z = y) (h : x ^ 2 + y ^ 2 = 2 * z ^ 2) : x = y := by
  rcases hz with rfl | rfl <;> exact (sq_eq_sq₀ hx hy).mp (by linarith)

/-- The **hyperbolic Sombor degree weight**
$\phi_{HSO}(x, y) = \frac{\sqrt{x^2 + y^2}}{\min(x, y)}$. -/
noncomputable def hyperbolicSomborWeight (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2) / min x y

theorem hyperbolicSomborWeight_def (x y : ℝ) :
    hyperbolicSomborWeight x y = Real.sqrt (x ^ 2 + y ^ 2) / min x y := by rfl

theorem hyperbolicSomborWeight_comm (x y : ℝ) :
    hyperbolicSomborWeight x y = hyperbolicSomborWeight y x := by
  rw [hyperbolicSomborWeight_def, hyperbolicSomborWeight_def, add_comm (x ^ 2), min_comm]

@[simp] theorem hyperbolicSomborWeight_zero_left {y : ℝ} (hy : 0 ≤ y) :
    hyperbolicSomborWeight 0 y = 0 := by rw [hyperbolicSomborWeight_def, min_eq_left hy, div_zero]

@[simp] theorem hyperbolicSomborWeight_zero_right {x : ℝ} (hx : 0 ≤ x) :
    hyperbolicSomborWeight x 0 = 0 := by
  rw [hyperbolicSomborWeight_comm, hyperbolicSomborWeight_zero_left hx]

@[simp] theorem hyperbolicSomborWeight_self {d : ℝ} (hd : 0 < d) :
    hyperbolicSomborWeight d d = Real.sqrt 2 := by
  rw [hyperbolicSomborWeight_def, min_self, sqrt_sq_add_sq_hso hd, mul_div_cancel_right₀ _ hd.ne']

theorem hyperbolicSomborWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ hyperbolicSomborWeight x y := div_nonneg (Real.sqrt_nonneg _) (le_min hx hy)

theorem hyperbolicSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < hyperbolicSomborWeight x y := div_pos (Real.sqrt_pos.mpr (by positivity)) (lt_min hx hy)

/-- Lower bound $\sqrt{2} \le \phi_{HSO}(x, y)$ on positive reals. -/
theorem sqrt_two_le_hyperbolicSomborWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt 2 ≤ hyperbolicSomborWeight x y := by
  rw [hyperbolicSomborWeight_def, le_div_iff₀ (lt_min hx hy)]
  refine Real.le_sqrt_of_sq_le ?_
  have hm0 : 0 ≤ min x y := (lt_min hx hy).le
  have hmx : min x y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hm0 (min_le_left x y) 2
  have hmy : min x y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hm0 (min_le_right x y) 2
  calc (Real.sqrt 2 * min x y) ^ 2 = 2 * min x y ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
    _ ≤ x ^ 2 + y ^ 2 := by linarith

/-- Equality $\phi_{HSO}(x, y) = \sqrt{2}$ holds on positive reals if and only if $x = y$. -/
theorem hyperbolicSomborWeight_eq_sqrt_two_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    hyperbolicSomborWeight x y = Real.sqrt 2 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hyperbolicSomborWeight_self hy]⟩
  rw [hyperbolicSomborWeight_def, div_eq_iff (lt_min hx hy).ne'] at h
  have hsq : x ^ 2 + y ^ 2 = 2 * min x y ^ 2 := by
    have := congrArg (· ^ 2) h
    rwa [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at this
  exact eq_of_sq_add_sq_eq_two_mul_sq_hso hx.le hy.le (min_choice x y) hsq

/-- The **complementary diminished Sombor degree weight**
$\phi_{CDSO}(x, y) = \frac{\sqrt{x^2 + y^2}}{\max(x, y)}$. -/
noncomputable def complementaryDiminishedSomborWeight (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2) / max x y

theorem complementaryDiminishedSomborWeight_def (x y : ℝ) :
    complementaryDiminishedSomborWeight x y = Real.sqrt (x ^ 2 + y ^ 2) / max x y := by rfl

theorem complementaryDiminishedSomborWeight_comm (x y : ℝ) :
    complementaryDiminishedSomborWeight x y = complementaryDiminishedSomborWeight y x := by
  rw [complementaryDiminishedSomborWeight_def, complementaryDiminishedSomborWeight_def,
    add_comm (x ^ 2), max_comm]

@[simp] theorem complementaryDiminishedSomborWeight_zero_self :
    complementaryDiminishedSomborWeight 0 0 = 0 := by
  simp [complementaryDiminishedSomborWeight_def]

@[simp] theorem complementaryDiminishedSomborWeight_self {d : ℝ} (hd : 0 < d) :
    complementaryDiminishedSomborWeight d d = Real.sqrt 2 := by
  rw [complementaryDiminishedSomborWeight_def, max_self, sqrt_sq_add_sq_hso hd,
    mul_div_cancel_right₀ _ hd.ne']

theorem complementaryDiminishedSomborWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ complementaryDiminishedSomborWeight x y := by
  rw [complementaryDiminishedSomborWeight_def]
  rcases le_total x y with _ | _
  · exact div_nonneg (Real.sqrt_nonneg _) (le_max_of_le_right hy)
  · exact div_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left hx)

theorem complementaryDiminishedSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < complementaryDiminishedSomborWeight x y :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (lt_max_of_lt_left hx)

/-- Upper bound $\phi_{CDSO}(x, y) \le \sqrt{2}$ on positive reals. -/
theorem complementaryDiminishedSomborWeight_le_sqrt_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    complementaryDiminishedSomborWeight x y ≤ Real.sqrt 2 := by
  rw [complementaryDiminishedSomborWeight_def, div_le_iff₀ (lt_max_of_lt_left hx)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hxm : x ^ 2 ≤ max x y ^ 2 := pow_le_pow_left₀ hx.le (le_max_left x y) 2
  have hym : y ^ 2 ≤ max x y ^ 2 := pow_le_pow_left₀ hy.le (le_max_right x y) 2
  calc x ^ 2 + y ^ 2 ≤ 2 * max x y ^ 2 := by linarith
    _ = (Real.sqrt 2 * max x y) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Equality $\phi_{CDSO}(x, y) = \sqrt{2}$ holds on positive reals if and only if $x = y$. -/
theorem complementaryDiminishedSomborWeight_eq_sqrt_two_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    complementaryDiminishedSomborWeight x y = Real.sqrt 2 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, complementaryDiminishedSomborWeight_self hy]⟩
  rw [complementaryDiminishedSomborWeight_def, div_eq_iff (lt_max_of_lt_left hx).ne'] at h
  have hsq : x ^ 2 + y ^ 2 = 2 * max x y ^ 2 := by
    have := congrArg (· ^ 2) h
    rwa [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at this
  exact eq_of_sq_add_sq_eq_two_mul_sq_hso hx.le hy.le (max_choice x y) hsq

/-- The **diminished Sombor degree weight**
$\phi_{DSO}(x, y) = \frac{\sqrt{x^2 + y^2}}{x + y}$. -/
noncomputable def diminishedSomborWeight (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2) / (x + y)

theorem diminishedSomborWeight_def (x y : ℝ) :
    diminishedSomborWeight x y = Real.sqrt (x ^ 2 + y ^ 2) / (x + y) := by rfl

theorem diminishedSomborWeight_comm (x y : ℝ) :
    diminishedSomborWeight x y = diminishedSomborWeight y x := by
  rw [diminishedSomborWeight_def, diminishedSomborWeight_def, add_comm (x ^ 2), add_comm x y]

@[simp] theorem diminishedSomborWeight_zero_self : diminishedSomborWeight 0 0 = 0 := by
  simp [diminishedSomborWeight_def]

@[simp] theorem diminishedSomborWeight_self {d : ℝ} (hd : 0 < d) :
    diminishedSomborWeight d d = Real.sqrt 2 / 2 := by
  rw [diminishedSomborWeight_def, sqrt_sq_add_sq_hso hd, show d + d = 2 * d by ring]
  have hd0 : d ≠ 0 := hd.ne'; field_simp [hd0]

theorem diminishedSomborWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ diminishedSomborWeight x y := div_nonneg (Real.sqrt_nonneg _) (add_nonneg hx hy)

theorem diminishedSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < diminishedSomborWeight x y := div_pos (Real.sqrt_pos.mpr (by positivity)) (add_pos hx hy)

/-- Pointwise comparison $\phi_{CDSO}(x, y) \le \phi_{HSO}(x, y)$ on positive reals. -/
theorem complementaryDiminishedSomborWeight_le_hyperbolicSomborWeight {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    complementaryDiminishedSomborWeight x y ≤ hyperbolicSomborWeight x y :=
  (complementaryDiminishedSomborWeight_le_sqrt_two hx hy).trans
    (sqrt_two_le_hyperbolicSomborWeight hx hy)

/-- Equality $\phi_{CDSO}(x, y) = \phi_{HSO}(x, y)$ on positive reals holds iff $x = y$. -/
theorem complementaryDiminishedSomborWeight_eq_hyperbolicSomborWeight_iff {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    complementaryDiminishedSomborWeight x y = hyperbolicSomborWeight x y ↔ x = y := by
  refine ⟨fun h ↦ (hyperbolicSomborWeight_eq_sqrt_two_iff hx hy).mp
      (le_antisymm (h ▸ complementaryDiminishedSomborWeight_le_sqrt_two hx hy)
        (sqrt_two_le_hyperbolicSomborWeight hx hy)),
    fun h ↦ by
      rw [h, complementaryDiminishedSomborWeight_self hy, hyperbolicSomborWeight_self hy]⟩

/-- Pointwise comparison $\phi_{DSO}(x, y) \le \phi_{CDSO}(x, y)$ on positive reals. -/
theorem diminishedSomborWeight_le_complementaryDiminishedSomborWeight {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    diminishedSomborWeight x y ≤ complementaryDiminishedSomborWeight x y := by
  rw [diminishedSomborWeight_def, complementaryDiminishedSomborWeight_def]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (lt_max_of_lt_left hx)
    (max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx.le))

/-- Pointwise comparison $\phi_{DSO}(x, y) \le \phi_{HSO}(x, y)$ on positive reals. -/
theorem diminishedSomborWeight_le_hyperbolicSomborWeight {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    diminishedSomborWeight x y ≤ hyperbolicSomborWeight x y :=
  (diminishedSomborWeight_le_complementaryDiminishedSomborWeight hx hy).trans
    (complementaryDiminishedSomborWeight_le_hyperbolicSomborWeight hx hy)

end Weights

/-! ### 2. Hyperbolic, Complementary Diminished, and Diminished Sombor Indices -/

section IndexHelpers

private lemma connected_adj_degree_eq_iff_isRegular_hso {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hc : G.Connected) :
    (∀ u v, G.Adj u v → G.degree u = G.degree v) ↔ G.IsRegular := by
  refine ⟨fun hadj ↦ ?_, fun ⟨d, hd⟩ u v _ ↦ by rw [hd u, hd v]⟩
  have hreach := (G.isComponentRegular_iff_reachable_degree_eq).mp
    ((G.isComponentRegular_iff_adj_degree_eq).mpr fun u v huv ↦ hadj u v huv)
  obtain ⟨v₀⟩ := hc.nonempty
  exact ⟨G.degree v₀, fun v ↦ hreach (hc v v₀)⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma adj_degree_pos_hso {u v : V} (h : G.Adj u v) :
    (0 : ℝ) < (G.degree u : ℝ) ∧ (0 : ℝ) < (G.degree v : ℝ) := by
  have hu : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  have hv : 0 < G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
  exact ⟨Nat.cast_pos.mpr hu, Nat.cast_pos.mpr hv⟩

private lemma isRegularOfDegree_edgeDegreeSum_eq_of_pos_hso {d : ℕ} (h : G.IsRegularOfDegree d)
    {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hc : 0 < d → w d d = c) : G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * c := by
  rw [h.edgeDegreeSum_eq w hw]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hbot : G = ⊥ := G.eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ by
      have := (G.adj_degree_pos_hso huv).1
      rw [h u, Nat.cast_zero] at this
      exact lt_irrefl 0 this
    subst hbot; simp
  · rw [hc hd]

private lemma edgeDegreeSum_eq_card_mul_iff_of_le_hso {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    {c : ℝ} (hle : ∀ u v, G.Adj u v → w (G.degree u) (G.degree v) ≤ c)
    (heq_iff : ∀ u v, G.Adj u v →
      (w (G.degree u) (G.degree v) = c ↔ G.degree u = G.degree v)) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * c ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [edgeDegreeSum_def, edgeWeightSum_def, ← G.edgeDegreeSum_const c, edgeDegreeSum_def,
    edgeWeightSum_def, Finset.sum_eq_sum_iff_of_le fun e he ↦ by
      induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)]
  refine ⟨fun h u v huv ↦ (heq_iff u v huv).mp (h s(u, v) (G.mem_edgeFinset.mpr huv)),
    fun h e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact (heq_iff u v (G.mem_edgeFinset.mp he)).mpr (h u v (G.mem_edgeFinset.mp he))

private lemma card_mul_eq_edgeDegreeSum_iff_of_le_hso {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    {c : ℝ} (hle : ∀ u v, G.Adj u v → c ≤ w (G.degree u) (G.degree v))
    (heq_iff : ∀ u v, G.Adj u v →
      (w (G.degree u) (G.degree v) = c ↔ G.degree u = G.degree v)) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * c ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [eq_comm, edgeDegreeSum_def, edgeWeightSum_def, ← G.edgeDegreeSum_const c, edgeDegreeSum_def,
    edgeWeightSum_def, Finset.sum_eq_sum_iff_of_le fun e he ↦ by
      induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)]
  refine ⟨fun h u v huv ↦ (heq_iff u v huv).mp (h s(u, v) (G.mem_edgeFinset.mpr huv)).symm,
    fun h e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
    exact ((heq_iff u v (G.mem_edgeFinset.mp he)).mpr (h u v (G.mem_edgeFinset.mp he))).symm

end IndexHelpers

section Defs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **hyperbolic Sombor index**
$HSO(G) = \sum_{\{u, v\} \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{\min(d_u, d_v)}$. -/
noncomputable def hyperbolicSomborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ hyperbolicSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ hyperbolicSomborWeight_comm _ _)

theorem hyperbolicSomborIndex_def :
    G.hyperbolicSomborIndex = G.edgeDegreeSum (fun x y ↦ hyperbolicSomborWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ hyperbolicSomborWeight_comm _ _) := by rfl

/-- The **complementary diminished Sombor index**
$CDSO(G) = \sum_{\{u, v\} \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{\max(d_u, d_v)}$. -/
noncomputable def complementaryDiminishedSomborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ complementaryDiminishedSomborWeight_comm _ _)

theorem complementaryDiminishedSomborIndex_def :
    G.complementaryDiminishedSomborIndex = G.edgeDegreeSum
      (fun x y ↦ complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ complementaryDiminishedSomborWeight_comm _ _) := by rfl

/-- The **diminished Sombor index**
$DSO(G) = \sum_{\{u, v\} \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{d_u + d_v}$. -/
noncomputable def diminishedSomborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ diminishedSomborWeight_comm _ _)

theorem diminishedSomborIndex_def :
    G.diminishedSomborIndex = G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ diminishedSomborWeight_comm _ _) := by rfl

theorem hyperbolicSomborIndex_eq_degreeTopologicalIndex :
    G.hyperbolicSomborIndex = G.degreeTopologicalIndex hyperbolicSomborWeight := by
  rw [hyperbolicSomborIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum hyperbolicSomborWeight hyperbolicSomborWeight_comm]

theorem complementaryDiminishedSomborIndex_eq_degreeTopologicalIndex :
    G.complementaryDiminishedSomborIndex =
      G.degreeTopologicalIndex complementaryDiminishedSomborWeight := by
  rw [complementaryDiminishedSomborIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum
    complementaryDiminishedSomborWeight complementaryDiminishedSomborWeight_comm]

theorem diminishedSomborIndex_eq_degreeTopologicalIndex :
    G.diminishedSomborIndex = G.degreeTopologicalIndex diminishedSomborWeight := by
  rw [diminishedSomborIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum diminishedSomborWeight diminishedSomborWeight_comm]

@[simp, grind =] theorem hyperbolicSomborIndex_bot :
    (⊥ : SimpleGraph V).hyperbolicSomborIndex = 0 := edgeDegreeSum_bot _ _

@[simp, grind =] theorem complementaryDiminishedSomborIndex_bot :
    (⊥ : SimpleGraph V).complementaryDiminishedSomborIndex = 0 := edgeDegreeSum_bot _ _

@[simp, grind =] theorem diminishedSomborIndex_bot :
    (⊥ : SimpleGraph V).diminishedSomborIndex = 0 := edgeDegreeSum_bot _ _

theorem hyperbolicSomborIndex_eq_zero_of_subsingleton [Subsingleton V] :
    G.hyperbolicSomborIndex = 0 := by
  rw [hyperbolicSomborIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

theorem complementaryDiminishedSomborIndex_eq_zero_of_subsingleton [Subsingleton V] :
    G.complementaryDiminishedSomborIndex = 0 := by
  rw [complementaryDiminishedSomborIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

theorem diminishedSomborIndex_eq_zero_of_subsingleton [Subsingleton V] :
    G.diminishedSomborIndex = 0 := by
  rw [diminishedSomborIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

theorem hyperbolicSomborIndex_nonneg : 0 ≤ G.hyperbolicSomborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦
    hyperbolicSomborWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem complementaryDiminishedSomborIndex_nonneg : 0 ≤ G.complementaryDiminishedSomborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦
    complementaryDiminishedSomborWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem diminishedSomborIndex_nonneg : 0 ≤ G.diminishedSomborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦
    diminishedSomborWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem hyperbolicSomborIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.hyperbolicSomborIndex :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; hyperbolicSomborWeight_pos hu hv

theorem complementaryDiminishedSomborIndex_pos (hne : G.edgeFinset.Nonempty) :
    0 < G.complementaryDiminishedSomborIndex :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; complementaryDiminishedSomborWeight_pos hu hv

theorem diminishedSomborIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.diminishedSomborIndex :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; diminishedSomborWeight_pos hu hv

end Defs

section RegularTopIso

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a `d`-regular finite simple graph, $HSO(G) = \sqrt{2}\,|E(G)|$. -/
theorem IsRegularOfDegree.hyperbolicSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.hyperbolicSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 := by
  rw [hyperbolicSomborIndex_def]
  exact G.isRegularOfDegree_edgeDegreeSum_eq_of_pos_hso h _ fun hd ↦
    hyperbolicSomborWeight_self (Nat.cast_pos.mpr hd)

theorem IsRegular.hyperbolicSomborIndex_eq (h : G.IsRegular) :
    G.hyperbolicSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 :=
  let ⟨_, hd⟩ := h; hd.hyperbolicSomborIndex_eq

/-- On a `d`-regular finite simple graph, $CDSO(G) = \sqrt{2}\,|E(G)|$. -/
theorem IsRegularOfDegree.complementaryDiminishedSomborIndex_eq {d : ℕ}
    (h : G.IsRegularOfDegree d) :
    G.complementaryDiminishedSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 := by
  rw [complementaryDiminishedSomborIndex_def]
  exact G.isRegularOfDegree_edgeDegreeSum_eq_of_pos_hso h _ fun hd ↦
    complementaryDiminishedSomborWeight_self (Nat.cast_pos.mpr hd)

theorem IsRegular.complementaryDiminishedSomborIndex_eq (h : G.IsRegular) :
    G.complementaryDiminishedSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 :=
  let ⟨_, hd⟩ := h; hd.complementaryDiminishedSomborIndex_eq

/-- On a `d`-regular finite simple graph, $DSO(G) = (\sqrt{2}/2)\,|E(G)|$. -/
theorem IsRegularOfDegree.diminishedSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.diminishedSomborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 2 / 2) := by
  rw [diminishedSomborIndex_def]
  exact G.isRegularOfDegree_edgeDegreeSum_eq_of_pos_hso h _ fun hd ↦
    diminishedSomborWeight_self (Nat.cast_pos.mpr hd)

theorem IsRegular.diminishedSomborIndex_eq (h : G.IsRegular) :
    G.diminishedSomborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 2 / 2) :=
  let ⟨_, hd⟩ := h; hd.diminishedSomborIndex_eq

theorem hyperbolicSomborIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).hyperbolicSomborIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * Real.sqrt 2 := by
  rw [IsRegularOfDegree.top.hyperbolicSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem complementaryDiminishedSomborIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).complementaryDiminishedSomborIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * Real.sqrt 2 := by
  rw [IsRegularOfDegree.top.complementaryDiminishedSomborIndex_eq,
    card_edgeFinset_top_eq_card_choose_two]

theorem diminishedSomborIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).diminishedSomborIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (Real.sqrt 2 / 2) := by
  rw [IsRegularOfDegree.top.diminishedSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem Iso.hyperbolicSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.hyperbolicSomborIndex = H.hyperbolicSomborIndex := e.edgeDegreeSum_eq _ _

theorem Iso.complementaryDiminishedSomborIndex_eq [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.complementaryDiminishedSomborIndex = H.complementaryDiminishedSomborIndex :=
  e.edgeDegreeSum_eq _ _

theorem Iso.diminishedSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.diminishedSomborIndex = H.diminishedSomborIndex := e.edgeDegreeSum_eq _ _

end RegularTopIso

section DisjointSum

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel G.Adj] [DecidableRel H.Adj] [hdec : DecidableRel (G ⊕g H).Adj]

theorem hyperbolicSomborIndex_sum :
    (G ⊕g H).hyperbolicSomborIndex = G.hyperbolicSomborIndex + H.hyperbolicSomborIndex := by
  rw [Subsingleton.elim hdec (TauCeti.instDecidableRelSumAdj G H)]
  exact edgeDegreeSum_sum G H _ _

theorem complementaryDiminishedSomborIndex_sum :
    (G ⊕g H).complementaryDiminishedSomborIndex =
      G.complementaryDiminishedSomborIndex + H.complementaryDiminishedSomborIndex := by
  rw [Subsingleton.elim hdec (TauCeti.instDecidableRelSumAdj G H)]
  exact edgeDegreeSum_sum G H _ _

theorem diminishedSomborIndex_sum :
    (G ⊕g H).diminishedSomborIndex = G.diminishedSomborIndex + H.diminishedSomborIndex := by
  rw [Subsingleton.elim hdec (TauCeti.instDecidableRelSumAdj G H)]
  exact edgeDegreeSum_sum G H _ _

end DisjointSum

section FamilyEvaluations

private lemma isRegularOfDegree_cycleGraph_hso {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `3 ≤ m`, $HSO(C_m) = m\sqrt{2}$. -/
theorem hyperbolicSomborIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).hyperbolicSomborIndex = (m : ℝ) * Real.sqrt 2 := by
  rw [(isRegularOfDegree_cycleGraph_hso hm).hyperbolicSomborIndex_eq,
    card_edgeFinset_cycleGraph hm]

/-- For `3 ≤ m`, $CDSO(C_m) = m\sqrt{2}$. -/
theorem complementaryDiminishedSomborIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).complementaryDiminishedSomborIndex = (m : ℝ) * Real.sqrt 2 := by
  rw [(isRegularOfDegree_cycleGraph_hso hm).complementaryDiminishedSomborIndex_eq,
    card_edgeFinset_cycleGraph hm]

/-- For `3 ≤ m`, $DSO(C_m) = m\,(\sqrt{2}/2)$. -/
theorem diminishedSomborIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).diminishedSomborIndex = (m : ℝ) * (Real.sqrt 2 / 2) := by
  rw [(isRegularOfDegree_cycleGraph_hso hm).diminishedSomborIndex_eq,
    card_edgeFinset_cycleGraph hm]

theorem hyperbolicSomborIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).hyperbolicSomborIndex = 0 :=
  let _ : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  hyperbolicSomborIndex_eq_zero_of_subsingleton _

theorem complementaryDiminishedSomborIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).complementaryDiminishedSomborIndex = 0 :=
  let _ : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  complementaryDiminishedSomborIndex_eq_zero_of_subsingleton _

theorem diminishedSomborIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) :
    (pathGraph l).diminishedSomborIndex = 0 :=
  let _ : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  diminishedSomborIndex_eq_zero_of_subsingleton _

theorem hyperbolicSomborIndex_pathGraph_two :
    (pathGraph 2).hyperbolicSomborIndex = Real.sqrt 2 := by
  rw [hyperbolicSomborIndex_def, edgeDegreeSum_pathGraph_two]
  exact hyperbolicSomborWeight_self (by norm_num)

theorem complementaryDiminishedSomborIndex_pathGraph_two :
    (pathGraph 2).complementaryDiminishedSomborIndex = Real.sqrt 2 := by
  rw [complementaryDiminishedSomborIndex_def, edgeDegreeSum_pathGraph_two]
  exact complementaryDiminishedSomborWeight_self (by norm_num)

theorem diminishedSomborIndex_pathGraph_two :
    (pathGraph 2).diminishedSomborIndex = Real.sqrt 2 / 2 := by
  rw [diminishedSomborIndex_def, edgeDegreeSum_pathGraph_two]
  exact diminishedSomborWeight_self (by norm_num)

/-- For `3 ≤ l`, $HSO(P_l) = 2\sqrt{5} + (l - 3)\sqrt{2}$. -/
theorem hyperbolicSomborIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).hyperbolicSomborIndex = 2 * Real.sqrt 5 + ((l : ℝ) - 3) * Real.sqrt 2 := by
  rw [hyperbolicSomborIndex_def, edgeDegreeSum_pathGraph_of_three_le hl,
    hyperbolicSomborWeight_def, hyperbolicSomborWeight_self (by norm_num)]
  norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]

/-- For `3 ≤ l`, $CDSO(P_l) = \sqrt{5} + (l - 3)\sqrt{2}$. -/
theorem complementaryDiminishedSomborIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).complementaryDiminishedSomborIndex =
      Real.sqrt 5 + ((l : ℝ) - 3) * Real.sqrt 2 := by
  rw [complementaryDiminishedSomborIndex_def, edgeDegreeSum_pathGraph_of_three_le hl,
    complementaryDiminishedSomborWeight_def,
    complementaryDiminishedSomborWeight_self (by norm_num)]
  norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]; ring

/-- For `3 ≤ l`, $DSO(P_l) = \frac{2\sqrt{5}}{3} + (l - 3)\frac{\sqrt{2}}{2}$. -/
theorem diminishedSomborIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) :
    (pathGraph l).diminishedSomborIndex =
      2 * Real.sqrt 5 / 3 + ((l : ℝ) - 3) * (Real.sqrt 2 / 2) := by
  rw [diminishedSomborIndex_def, edgeDegreeSum_pathGraph_of_three_le hl,
    diminishedSomborWeight_def, diminishedSomborWeight_self (by norm_num)]
  norm_num [show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]; ring

/-- Exact hyperbolic Sombor index of the star graph `starGraph r` on `V`. -/
theorem hyperbolicSomborIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).hyperbolicSomborIndex =
      ((Fintype.card V - 1 : ℕ) : ℝ) *
        Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 + 1) := by
  rw [hyperbolicSomborIndex_def, edgeDegreeSum_starGraph r, hyperbolicSomborWeight_def]
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hge
  · have hc0 : Fintype.card V - 1 = 0 := by omega
    simp [hc0]
  · have hc1 : (1 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1)
    rw [Nat.cast_one, min_eq_right hc1, div_one, one_pow]

/-- Exact complementary diminished Sombor index of `starGraph r` when `V` is nontrivial. -/
theorem complementaryDiminishedSomborIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (r : V) :
    (starGraph r).complementaryDiminishedSomborIndex =
      Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 + 1) := by
  rw [complementaryDiminishedSomborIndex_def, edgeDegreeSum_starGraph r,
    complementaryDiminishedSomborWeight_def]
  have h1 : 1 < Fintype.card V := Fintype.one_lt_card
  have hc1 : (1 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1)
  have hpos : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_one, max_eq_left hc1, one_pow, mul_div_cancel₀ _ hpos]

/-- Exact diminished Sombor index of the star graph `starGraph r` on `V`. -/
theorem diminishedSomborIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).diminishedSomborIndex =
      ((Fintype.card V - 1 : ℕ) : ℝ) *
        Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 + 1) / (Fintype.card V : ℝ) := by
  rw [diminishedSomborIndex_def, edgeDegreeSum_starGraph r, diminishedSomborWeight_def]
  have hne : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hden : ((Fintype.card V - 1 : ℕ) : ℝ) + (1 : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hne
  rw [Nat.cast_one, one_pow, hden, mul_div_assoc']

end FamilyEvaluations

/-! ### 3. Global Comparisons, Equality Rigidity, and Concrete Witnesses -/

section GlobalComparisons

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge-count lower bound $\sqrt{2}\,|E(G)| \le HSO(G)$. -/
theorem card_edgeFinset_mul_sqrt_two_le_hyperbolicSomborIndex :
    (#G.edgeFinset : ℝ) * Real.sqrt 2 ≤ G.hyperbolicSomborIndex := by
  rw [hyperbolicSomborIndex_def]
  exact G.card_mul_le_edgeDegreeSum _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; sqrt_two_le_hyperbolicSomborWeight hu hv

/-- Equality $HSO(G) = \sqrt{2}\,|E(G)|$ holds iff every edge joins vertices of equal degree. -/
theorem hyperbolicSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff :
    G.hyperbolicSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [hyperbolicSomborIndex_def]
  exact G.card_mul_eq_edgeDegreeSum_iff_of_le_hso _
    (fun _ _ h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; sqrt_two_le_hyperbolicSomborWeight hu hv)
    fun u v h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos_hso h
      (hyperbolicSomborWeight_eq_sqrt_two_iff hu hv).trans Nat.cast_inj

/-- On a connected finite simple graph, $HSO(G) = \sqrt{2}\,|E(G)|$ iff `G` is regular. -/
theorem Connected.hyperbolicSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff (hc : G.Connected) :
    G.hyperbolicSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 ↔ G.IsRegular := by
  rw [G.hyperbolicSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff,
    connected_adj_degree_eq_iff_isRegular_hso hc]

/-- Edge-count upper bound $CDSO(G) \le \sqrt{2}\,|E(G)|$. -/
theorem complementaryDiminishedSomborIndex_le_card_edgeFinset_mul_sqrt_two :
    G.complementaryDiminishedSomborIndex ≤ (#G.edgeFinset : ℝ) * Real.sqrt 2 := by
  rw [complementaryDiminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_card_mul _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; complementaryDiminishedSomborWeight_le_sqrt_two hu hv

/-- Equality $CDSO(G) = \sqrt{2}\,|E(G)|$ holds iff every edge joins vertices of equal degree. -/
theorem complementaryDiminishedSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff :
    G.complementaryDiminishedSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [complementaryDiminishedSomborIndex_def]
  exact G.edgeDegreeSum_eq_card_mul_iff_of_le_hso _
    (fun _ _ h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos_hso h
      complementaryDiminishedSomborWeight_le_sqrt_two hu hv)
    fun u v h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos_hso h
      (complementaryDiminishedSomborWeight_eq_sqrt_two_iff hu hv).trans Nat.cast_inj

/-- On a connected finite simple graph, $CDSO(G) = \sqrt{2}\,|E(G)|$ iff `G` is regular. -/
theorem Connected.complementaryDiminishedSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff
    (hc : G.Connected) :
    G.complementaryDiminishedSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 ↔ G.IsRegular := by
  rw [G.complementaryDiminishedSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff,
    connected_adj_degree_eq_iff_isRegular_hso hc]

/-- Global comparison $CDSO(G) \le HSO(G)$. -/
theorem complementaryDiminishedSomborIndex_le_hyperbolicSomborIndex :
    G.complementaryDiminishedSomborIndex ≤ G.hyperbolicSomborIndex :=
  G.complementaryDiminishedSomborIndex_le_card_edgeFinset_mul_sqrt_two.trans
    G.card_edgeFinset_mul_sqrt_two_le_hyperbolicSomborIndex

/-- Equality $CDSO(G) = HSO(G)$ holds iff every edge joins vertices of equal degree. -/
theorem complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff_adj_degree_eq :
    G.complementaryDiminishedSomborIndex = G.hyperbolicSomborIndex ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [complementaryDiminishedSomborIndex_def, hyperbolicSomborIndex_def,
    edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def, edgeWeightSum_def,
    Finset.sum_eq_sum_iff_of_le fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
        obtain ⟨hu, hv⟩ := G.adj_degree_pos_hso (G.mem_edgeFinset.mp he)
        exact complementaryDiminishedSomborWeight_le_hyperbolicSomborWeight hu hv]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨hu, hv⟩ := G.adj_degree_pos_hso huv
    exact Nat.cast_inj.mp ((complementaryDiminishedSomborWeight_eq_hyperbolicSomborWeight_iff
      hu hv).mp (h s(u, v) (G.mem_edgeFinset.mpr huv)))
  · induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      obtain ⟨hu, hv⟩ := G.adj_degree_pos_hso huv
      exact (complementaryDiminishedSomborWeight_eq_hyperbolicSomborWeight_iff hu hv).mpr
        (congrArg Nat.cast (h u v huv))

/-- Equality $CDSO(G) = HSO(G)$ holds if and only if `G` is component-regular. -/
theorem complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff :
    G.complementaryDiminishedSomborIndex = G.hyperbolicSomborIndex ↔ G.IsComponentRegular := by
  rw [G.complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff_adj_degree_eq,
    G.isComponentRegular_iff_adj_degree_eq]

/-- On a connected finite simple graph, $CDSO(G) = HSO(G)$ if and only if `G` is regular. -/
theorem Connected.complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff
    (hc : G.Connected) :
    G.complementaryDiminishedSomborIndex = G.hyperbolicSomborIndex ↔ G.IsRegular := by
  rw [G.complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff_adj_degree_eq,
    connected_adj_degree_eq_iff_isRegular_hso hc]

/-- Global comparison $DSO(G) \le CDSO(G)$. -/
theorem diminishedSomborIndex_le_complementaryDiminishedSomborIndex :
    G.diminishedSomborIndex ≤ G.complementaryDiminishedSomborIndex := by
  rw [diminishedSomborIndex_def, complementaryDiminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos_hso h
    diminishedSomborWeight_le_complementaryDiminishedSomborWeight hu hv

/-- Global comparison $DSO(G) \le HSO(G)$. -/
theorem diminishedSomborIndex_le_hyperbolicSomborIndex :
    G.diminishedSomborIndex ≤ G.hyperbolicSomborIndex :=
  G.diminishedSomborIndex_le_complementaryDiminishedSomborIndex.trans
    G.complementaryDiminishedSomborIndex_le_hyperbolicSomborIndex

end GlobalComparisons

section Witnesses

theorem hyperbolicSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).hyperbolicSomborIndex = 3 * Real.sqrt 2 := by
  rw [hyperbolicSomborIndex_top]; norm_num

theorem complementaryDiminishedSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).complementaryDiminishedSomborIndex = 3 * Real.sqrt 2 := by
  rw [complementaryDiminishedSomborIndex_top]; norm_num

theorem diminishedSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).diminishedSomborIndex = 3 * (Real.sqrt 2 / 2) := by
  rw [diminishedSomborIndex_top]; norm_num

theorem hyperbolicSomborIndex_pathGraph_three :
    (pathGraph 3).hyperbolicSomborIndex = 2 * Real.sqrt 5 := by
  rw [hyperbolicSomborIndex_pathGraph (by decide)]; norm_num

theorem complementaryDiminishedSomborIndex_pathGraph_three :
    (pathGraph 3).complementaryDiminishedSomborIndex = Real.sqrt 5 := by
  rw [complementaryDiminishedSomborIndex_pathGraph (by decide)]; norm_num

theorem diminishedSomborIndex_pathGraph_three :
    (pathGraph 3).diminishedSomborIndex = 2 * Real.sqrt 5 / 3 := by
  rw [diminishedSomborIndex_pathGraph (by decide)]; norm_num

theorem hyperbolicSombor_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).hyperbolicSomborIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).complementaryDiminishedSomborIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).diminishedSomborIndex = 0 := by simp

theorem hyperbolicSomborIndex_top_fin_two_sum_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).hyperbolicSomborIndex =
      4 * Real.sqrt 2 := by
  rw [hyperbolicSomborIndex_sum, hyperbolicSomborIndex_top, hyperbolicSomborIndex_top]
  norm_num; ring

theorem complementaryDiminishedSomborIndex_top_fin_two_sum_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).complementaryDiminishedSomborIndex =
      4 * Real.sqrt 2 := by
  rw [complementaryDiminishedSomborIndex_sum, complementaryDiminishedSomborIndex_top,
    complementaryDiminishedSomborIndex_top]
  norm_num; ring

theorem diminishedSomborIndex_top_fin_two_sum_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).diminishedSomborIndex =
      2 * Real.sqrt 2 := by
  rw [diminishedSomborIndex_sum, diminishedSomborIndex_top, diminishedSomborIndex_top]
  norm_num; ring

/-- Disconnected separation witness: $K_2 \sqcup K_3$ attains $CDSO = HSO$ and is
component-regular, yet is not globally regular. -/
theorem top_fin_two_sum_top_fin_three_hso_cdso_witness
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))
    G.complementaryDiminishedSomborIndex = G.hyperbolicSomborIndex ∧
      G.IsComponentRegular ∧ ¬ G.IsRegular := by
  refine ⟨?_, isComponentRegular_top_fin_two_sum_top_fin_three,
    not_isRegular_top_fin_two_sum_top_fin_three⟩
  rw [complementaryDiminishedSomborIndex_top_fin_two_sum_top_fin_three,
    hyperbolicSomborIndex_top_fin_two_sum_top_fin_three]

end Witnesses

end SimpleGraph
