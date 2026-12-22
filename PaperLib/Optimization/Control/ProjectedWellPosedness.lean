/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ProjectedLaSalle

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.PerturbedInclusion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Global Existence, Uniqueness, and Hyperrectangle Projection for Projected Flows

This module establishes global existence and uniqueness of Carathéodory projected flow solutions
$\dot{z}(t) = \Pi_P(z(t), F(z(t)))$ on compact convex subsets of finite-dimensional real Hilbert
spaces, together with exact coordinatewise metric and directional vector-field projections onto
closed hyperrectangles (`PaperLib.Optimization.boxSet` and `PaperLib.Optimization.unitBoxSet`) in
`EuclideanSpace ℝ ι`:

1. **Hyperrectangles (`PaperLib.Optimization.boxSet`, `PaperLib.Optimization.unitBoxSet`)**:
   closedness, convexity, compactness, nonemptiness characterization, exact coordinatewise Hilbert
   metric projection `hilbertProjection_boxSet_apply`, scalar interval directional projection
   `PaperLib.Optimization.scalarBoxProj`, coordinatewise directional projection
   `PaperLib.Optimization.boxProj`, identification
   `vectorFieldProj (boxSet l u) x v = boxProj l u x v`, and complementarity equilibrium
   characterization `vectorFieldProj_boxSet_eq_zero_iff`.
2. **Uniqueness of Carathéodory projected flow solutions**:
   `PaperLib.Optimization.eqOn_Ici_of_isProjectedFlowSol` proves forward uniqueness on `[0, ∞)` in
   any complete real Hilbert space whenever `P` is convex and `F` is locally/globally Lipschitz on
   `P`, via the projected-flow variational inequality and the $L^1$ Grönwall inequality.
3. **Global existence on compact convex sets and hyperrectangles**:
   `PaperLib.Optimization.exists_isProjectedFlowSol_of_isCompact_convex` constructs global
   Carathéodory projected flow solutions from any initial state `x₀ ∈ P` for continuous vector
   fields on compact convex subsets of finite-dimensional real Hilbert spaces via projected Euler
   schemes and perturbed Marchaud differential-inclusion limit curves, yielding
   `PaperLib.Optimization.existsUnique_isProjectedFlowSol_of_isCompact_convex` and
   `PaperLib.Optimization.existsUnique_isProjectedFlowSol_boxSet` for Lipschitz fields.
4. **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   boundary/interior hyperrectangle projection witnesses, an explicit boundary-clamping trajectory
   witness, and a negative constant-boundary curve witness.

## Main declarations

- `PaperLib.Optimization.boxSet`, `PaperLib.Optimization.boxSet_def`,
  `PaperLib.Optimization.mem_boxSet_iff`, `PaperLib.Optimization.nonempty_boxSet_iff`,
  `PaperLib.Optimization.convex_boxSet`, `PaperLib.Optimization.isClosed_boxSet`,
  `PaperLib.Optimization.isBounded_boxSet`, `PaperLib.Optimization.isCompact_boxSet`,
  `PaperLib.Optimization.isComplete_boxSet`.
- `PaperLib.Optimization.unitBoxSet`, `PaperLib.Optimization.unitBoxSet_def`,
  `PaperLib.Optimization.mem_unitBoxSet_iff`, `PaperLib.Optimization.zero_mem_unitBoxSet`,
  `PaperLib.Optimization.one_mem_unitBoxSet`, `PaperLib.Optimization.nonempty_unitBoxSet`,
  `PaperLib.Optimization.convex_unitBoxSet`, `PaperLib.Optimization.isClosed_unitBoxSet`,
  `PaperLib.Optimization.isBounded_unitBoxSet`, `PaperLib.Optimization.isCompact_unitBoxSet`,
  `PaperLib.Optimization.isComplete_unitBoxSet`.
- `PaperLib.Optimization.hilbertProjection_boxSet_apply`,
  `PaperLib.Optimization.scalarBoxProj`, `PaperLib.Optimization.scalarBoxProj_def`,
  `PaperLib.Optimization.scalarBoxProj_of_lt_of_lt`,
  `PaperLib.Optimization.scalarBoxProj_of_le_of_neg`,
  `PaperLib.Optimization.scalarBoxProj_of_ge_of_pos`,
  `PaperLib.Optimization.scalarBoxProj_of_lt_of_le_of_nonneg`,
  `PaperLib.Optimization.scalarBoxProj_of_lt_of_ge_of_nonpos`,
  `PaperLib.Optimization.scalarBoxProj_eq_zero_iff`,
  `PaperLib.Optimization.scalarBoxProj_eq_zero_iff_of_lt`,
  `PaperLib.Optimization.boxProj`, `PaperLib.Optimization.boxProj_def`,
  `PaperLib.Optimization.boxProj_apply`, `PaperLib.Optimization.vectorFieldProj_boxSet_eq`,
  `PaperLib.Optimization.vectorFieldProj_boxSet_eq_zero_iff`,
  `PaperLib.Optimization.vectorFieldProj_unitBoxSet_eq_zero_iff`.
- `PaperLib.Optimization.eqOn_Ici_of_isProjectedFlowSol`,
  `PaperLib.Optimization.exists_isProjectedFlowSol_of_isCompact_convex`,
  `PaperLib.Optimization.existsUnique_isProjectedFlowSol_of_isCompact_convex`,
  `PaperLib.Optimization.existsUnique_isProjectedFlowSol_boxSet`.

## References

* Paul Dupuis and Anna Nagurney, *Dynamical systems and variational inequalities*,
  Annals of Operations Research (1993), https://doi.org/10.1007/bf02073589.
* Anna Nagurney and Ding Zhang, *Projected Dynamical Systems and Variational Inequalities with
  Applications*, Springer, 1996, https://doi.org/10.1007/978-1-4615-2301-7.
* M. Vidyasagar, *Nonlinear Systems Analysis*, Society for Industrial and Applied Mathematics,
  2002, https://doi.org/10.1137/1.9780898719185.
* Alexandros Gelastopoulos, *Feedback dynamics in matching networks drive behavioral
  differentiation despite overlapping objectives*, arXiv:2606.31802 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter intervalIntegral MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Hyperrectangles (`boxSet`, `unitBoxSet`) and Vector-Field Projection -/

section BoxSet

/-- The closed hyperrectangle $\{x \in \mathbb{R}^\iota \mid \forall i,\, l_i \le x_i \le u_i\}$
in `EuclideanSpace ℝ ι`. -/
@[expose] def boxSet {ι : Type*} (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

/-- Definitional unfolding of `PaperLib.Optimization.boxSet`. -/
theorem boxSet_def {ι : Type*} (l u : ι → ℝ) :
    boxSet l u = {x : EuclideanSpace ℝ ι | ∀ i, l i ≤ x i ∧ x i ≤ u i} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.boxSet`. -/
@[grind =]
theorem mem_boxSet_iff {ι : Type*} {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i :=
  Iff.rfl

/-- `PaperLib.Optimization.boxSet l u` is nonempty if and only if `l i ≤ u i` for all `i`. -/
theorem nonempty_boxSet_iff {ι : Type*} {l u : ι → ℝ} :
    (boxSet l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- `PaperLib.Optimization.boxSet l u` is convex. -/
theorem convex_boxSet {ι : Type*} (l u : ι → ℝ) : Convex ℝ (boxSet l u) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc l i = (a + b) * l i := by rw [hab, one_mul]
      _ = a * l i + b * l i := add_mul a b (l i)
      _ ≤ a * x i + b * y i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc a * x i + b * y i
        ≤ a * u i + b * u i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = (a + b) * u i := (add_mul a b (u i)).symm
      _ = u i := by rw [hab, one_mul]

/-- `PaperLib.Optimization.boxSet l u` is closed. -/
theorem isClosed_boxSet {ι : Type*} (l u : ι → ℝ) : IsClosed (boxSet l u) := by
  have heq : boxSet l u =
      ⋂ i : ι, ({x : EuclideanSpace ℝ ι | l i ≤ x i} ∩ {x : EuclideanSpace ℝ ι | x i ≤ u i}) := by
    ext x
    simp [boxSet_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

/-- `PaperLib.Optimization.boxSet l u` is bounded for finite index types `ι`. -/
theorem isBounded_boxSet {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    Bornology.IsBounded (boxSet l u) := by
  rcases nonempty_fintype ι with ⟨_⟩
  let R : ℝ := Real.sqrt (∑ i : ι, (max |l i| |u i|) ^ 2)
  refine (Metric.isBounded_closedBall (x := 0) (r := R)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs]
  have habs : |x i| ≤ max |l i| |u i| := by
    rw [abs_le]
    have hli := neg_abs_le (l i)
    have hui := le_abs_self (u i)
    have hmax1 : |l i| ≤ max |l i| |u i| := le_max_left _ _
    have hmax2 : |u i| ≤ max |l i| |u i| := le_max_right _ _
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- `PaperLib.Optimization.boxSet l u` is compact for finite index types `ι`. -/
theorem isCompact_boxSet {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    IsCompact (boxSet l u) := by
  rcases nonempty_fintype ι with ⟨_⟩
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet l u) (isBounded_boxSet l u)

/-- `PaperLib.Optimization.boxSet l u` is complete for any index type `ι`. -/
theorem isComplete_boxSet {ι : Type*} (l u : ι → ℝ) :
    IsComplete (boxSet l u) :=
  (isClosed_boxSet l u).isComplete

/-- The unit hypercube $[0, 1]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def unitBoxSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  boxSet (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `PaperLib.Optimization.unitBoxSet`. -/
theorem unitBoxSet_def (n : ℕ) :
    unitBoxSet n = boxSet (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ 1) :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.unitBoxSet`. -/
@[grind =]
theorem mem_unitBoxSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBoxSet n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  Iff.rfl

/-- The origin belongs to `PaperLib.Optimization.unitBoxSet n`. -/
theorem zero_mem_unitBoxSet (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitBoxSet n :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones vector belongs to `PaperLib.Optimization.unitBoxSet n`. -/
theorem one_mem_unitBoxSet (n : ℕ) : (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) ∈ unitBoxSet n :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- `PaperLib.Optimization.unitBoxSet n` is nonempty. -/
theorem nonempty_unitBoxSet (n : ℕ) : (unitBoxSet n).Nonempty :=
  ⟨0, zero_mem_unitBoxSet n⟩

/-- `PaperLib.Optimization.unitBoxSet n` is convex. -/
theorem convex_unitBoxSet (n : ℕ) : Convex ℝ (unitBoxSet n) :=
  convex_boxSet _ _

/-- `PaperLib.Optimization.unitBoxSet n` is closed. -/
theorem isClosed_unitBoxSet (n : ℕ) : IsClosed (unitBoxSet n) :=
  isClosed_boxSet _ _

/-- `PaperLib.Optimization.unitBoxSet n` is bounded. -/
theorem isBounded_unitBoxSet (n : ℕ) : Bornology.IsBounded (unitBoxSet n) :=
  isBounded_boxSet _ _

/-- `PaperLib.Optimization.unitBoxSet n` is compact. -/
theorem isCompact_unitBoxSet (n : ℕ) : IsCompact (unitBoxSet n) :=
  isCompact_boxSet _ _

/-- `PaperLib.Optimization.unitBoxSet n` is complete. -/
theorem isComplete_unitBoxSet (n : ℕ) : IsComplete (unitBoxSet n) :=
  isComplete_boxSet _ _

/-- Exact coordinatewise formula for `GameTheory.hilbertProjection` onto `boxSet l u`:
`(GameTheory.hilbertProjection (boxSet l u) _ _ _ x) i = max (l i) (min (u i) (x i))`. -/
theorem hilbertProjection_boxSet_apply {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (x : EuclideanSpace ℝ ι) (i : ι) :
    GameTheory.hilbertProjection (boxSet l u) (nonempty_boxSet_iff.mpr hlu)
      (isComplete_boxSet l u) (convex_boxSet l u) x i = max (l i) (min (u i) (x i)) := by
  have heq :
      WithLp.toLp 2 (fun j : ι ↦ max (l j) (min (u j) (x j))) =
        GameTheory.hilbertProjection (boxSet l u) (nonempty_boxSet_iff.mpr hlu)
          (isComplete_boxSet l u) (convex_boxSet l u) x := by
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun j ↦ ⟨le_max_left _ _, max_le (hlu j) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    change (y j - max (l j) (min (u j) (x j))) * (x j - max (l j) (min (u j) (x j))) ≤ 0
    rcases lt_trichotomy (x j) (l j) with hlt | heq_l | hgt
    · rw [min_eq_right (hlt.le.trans (hlu j)), max_eq_left hlt.le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy j).1) (sub_nonpos.mpr hlt.le)
    · rw [heq_l, min_eq_right (hlu j), max_eq_left le_rfl, sub_self, mul_zero]
    · rcases le_total (x j) (u j) with hle_u | hgt_u
      · rw [min_eq_right hle_u, max_eq_right hgt.le, sub_self, mul_zero]
      · rw [min_eq_left hgt_u, max_eq_right (hlu j)]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy j).2) (sub_nonneg.mpr hgt_u)
  rw [← heq]

/-- Scalar interval directional projection onto `[l, u]` at `a`: equals `0` if `a ≤ l` and `v < 0`,
equals `0` if `u ≤ a` and `0 < v`, and equals `v` otherwise. -/
@[expose] noncomputable def scalarBoxProj (l u a v : ℝ) : ℝ :=
  if a ≤ l ∧ v < 0 then 0 else if u ≤ a ∧ 0 < v then 0 else v

/-- Definitional unfolding of `PaperLib.Optimization.scalarBoxProj`. -/
theorem scalarBoxProj_def (l u a v : ℝ) :
    scalarBoxProj l u a v = if a ≤ l ∧ v < 0 then 0 else if u ≤ a ∧ 0 < v then 0 else v :=
  rfl

/-- At an interior point `l < a < u`, `scalarBoxProj l u a v = v`. -/
@[simp]
theorem scalarBoxProj_of_lt_of_lt {l u a : ℝ} (hl : l < a) (hu : a < u) (v : ℝ) :
    scalarBoxProj l u a v = v := by
  rw [scalarBoxProj_def, ite_eq_right (fun h ↦ not_le.mpr hl h.1),
    ite_eq_right (fun h ↦ not_le.mpr hu h.1)]

/-- At or below the lower bound `a ≤ l` with `v < 0`, `scalarBoxProj l u a v = 0`. -/
theorem scalarBoxProj_of_le_of_neg {l u a v : ℝ} (ha : a ≤ l) (hv : v < 0) :
    scalarBoxProj l u a v = 0 :=
  ite_eq_left ⟨ha, hv⟩

/-- At or above the upper bound `u ≤ a` with `0 < v`, `scalarBoxProj l u a v = 0`. -/
theorem scalarBoxProj_of_ge_of_pos {l u a v : ℝ} (ha : u ≤ a) (hv : 0 < v) :
    scalarBoxProj l u a v = 0 := by
  rw [scalarBoxProj_def, ite_eq_right (fun h ↦ not_lt.mpr hv.le h.2), ite_eq_left ⟨ha, hv⟩]

/-- When `l < u`, `a ≤ l`, and `0 ≤ v`, `scalarBoxProj l u a v = v`. -/
@[simp]
theorem scalarBoxProj_of_lt_of_le_of_nonneg {l u a v : ℝ} (hlu : l < u) (ha : a ≤ l) (hv : 0 ≤ v) :
    scalarBoxProj l u a v = v := by
  rw [scalarBoxProj_def, ite_eq_right (fun h ↦ not_lt.mpr hv h.2),
    ite_eq_right (fun h ↦ not_le.mpr (ha.trans_lt hlu) h.1)]

/-- When `l < u`, `u ≤ a`, and `v ≤ 0`, `scalarBoxProj l u a v = v`. -/
@[simp]
theorem scalarBoxProj_of_lt_of_ge_of_nonpos {l u a v : ℝ} (hlu : l < u) (ha : u ≤ a) (hv : v ≤ 0) :
    scalarBoxProj l u a v = v := by
  rw [scalarBoxProj_def, ite_eq_right (fun h ↦ not_le.mpr (hlu.trans_le ha) h.1),
    ite_eq_right (fun h ↦ not_lt.mpr hv h.2)]

/-- Vanishing characterization of `PaperLib.Optimization.scalarBoxProj`. -/
theorem scalarBoxProj_eq_zero_iff (l u a v : ℝ) :
    scalarBoxProj l u a v = 0 ↔ (a ≤ l ∨ 0 ≤ v) ∧ (u ≤ a ∨ v ≤ 0) := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · by_cases ha : a ≤ l <;>
      simp [scalarBoxProj_def, ha, hv, hv.le, hv.ne, not_lt.mpr hv.le, not_le.mpr hv]
  · simp [scalarBoxProj_def]
  · by_cases hu : u ≤ a <;>
      simp [scalarBoxProj_def, hu, hv, hv.le, hv.ne', not_lt.mpr hv.le, not_le.mpr hv]

/-- Specialized vanishing characterization of `scalarBoxProj` when `l < u` and `l ≤ a ≤ u`. -/
theorem scalarBoxProj_eq_zero_iff_of_lt {l u a v : ℝ} (hlu : l < u) (ha : l ≤ a ∧ a ≤ u) :
    scalarBoxProj l u a v = 0 ↔
      (a = l ∧ v ≤ 0) ∨ (l < a ∧ a < u ∧ v = 0) ∨ (a = u ∧ 0 ≤ v) := by
  rw [scalarBoxProj_eq_zero_iff]
  rcases ha.1.eq_or_lt with h_eq | hl_lt
  · have hnot : ¬ (u ≤ a) := not_le.mpr (lt_of_eq_of_lt h_eq.symm hlu)
    constructor
    · rintro ⟨_, hu | hv⟩
      · exact False.elim (hnot hu)
      · exact Or.inl ⟨h_eq.symm, hv⟩
    · rintro (⟨_, hv⟩ | ⟨hlt, _, _⟩ | ⟨h_au, _⟩)
      · exact ⟨Or.inl h_eq.symm.le, Or.inr hv⟩
      · exact False.elim (lt_irrefl a (lt_of_eq_of_lt h_eq.symm hlt))
      · exact False.elim (lt_irrefl u (lt_of_eq_of_lt (h_eq.trans h_au).symm hlu))
  · rcases ha.2.eq_or_lt with h_eq | hu_lt
    · have hnot : ¬ (a ≤ l) := not_le.mpr (lt_of_lt_of_eq hlu h_eq.symm)
      constructor
      · rintro ⟨hl | hv, _⟩
        · exact False.elim (hnot hl)
        · exact Or.inr (Or.inr ⟨h_eq, hv⟩)
      · rintro (⟨h_al, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hv⟩)
        · exact False.elim (lt_irrefl l (lt_of_lt_of_eq hlu (h_eq.symm.trans h_al)))
        · exact False.elim (lt_irrefl a (lt_of_lt_of_eq hlt h_eq.symm))
        · exact ⟨Or.inr hv, Or.inl h_eq.symm.le⟩
    · have hnot_l : ¬ (a ≤ l) := not_le.mpr hl_lt
      have hnot_u : ¬ (u ≤ a) := not_le.mpr hu_lt
      constructor
      · rintro ⟨hl | hv_nn, hu | hv_np⟩
        · exact False.elim (hnot_l hl)
        · exact False.elim (hnot_l hl)
        · exact False.elim (hnot_u hu)
        · exact Or.inr (Or.inl ⟨hl_lt, hu_lt, le_antisymm hv_np hv_nn⟩)
      · rintro (⟨h_al, _⟩ | ⟨_, _, hv0⟩ | ⟨h_au, _⟩)
        · exact False.elim (lt_irrefl l (lt_of_lt_of_eq hl_lt h_al))
        · exact ⟨Or.inr (le_of_eq hv0.symm), Or.inr (le_of_eq hv0)⟩
        · exact False.elim (lt_irrefl u (lt_of_eq_of_lt h_au.symm hu_lt))

/-- Coordinatewise hyperrectangle directional vector-field projection on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def boxProj {ι : Type*} (l u : ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ scalarBoxProj (l i) (u i) (x i) (v i))

/-- Definitional unfolding of `PaperLib.Optimization.boxProj`. -/
theorem boxProj_def {ι : Type*} (l u : ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    boxProj l u x v = WithLp.toLp 2 (fun i ↦ scalarBoxProj (l i) (u i) (x i) (v i)) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.boxProj`. -/
@[simp, grind =]
theorem boxProj_apply {ι : Type*} (l u : ι → ℝ) (x v : EuclideanSpace ℝ ι) (i : ι) :
    boxProj l u x v i = scalarBoxProj (l i) (u i) (x i) (v i) :=
  rfl

/-- For `x ∈ boxSet l u`, `vectorFieldProj (boxSet l u) x v` coincides with `boxProj l u x v`. -/
theorem vectorFieldProj_boxSet_eq {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ boxSet l u) (v : EuclideanSpace ℝ ι) :
    vectorFieldProj (boxSet l u) x v = boxProj l u x v := by
  have hlu : ∀ i, l i ≤ u i := nonempty_boxSet_iff.mp ⟨x, hx⟩
  have hlim := tendsto_vectorFieldProj_nhdsGT_zero (isClosed_boxSet l u) (convex_boxSet l u) hx v
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      boxProj l u x v =
        δ⁻¹ • (GameTheory.hilbertProjection (boxSet l u) (nonempty_boxSet_iff.mpr hlu)
          (isComplete_boxSet l u) (convex_boxSet l u) (x + δ • v) - x) := by
    have hall : ∀ i : ι, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        boxProj l u x v i =
          (δ⁻¹ • (GameTheory.hilbertProjection (boxSet l u) (nonempty_boxSet_iff.mpr hlu)
            (isComplete_boxSet l u) (convex_boxSet l u) (x + δ • v) - x)) i := by
      intro i
      have hcoord : ∀ δ : ℝ,
          (boxProj l u x v i =
            (δ⁻¹ • (GameTheory.hilbertProjection (boxSet l u) (nonempty_boxSet_iff.mpr hlu)
              (isComplete_boxSet l u) (convex_boxSet l u) (x + δ • v) - x)) i) ↔
          (scalarBoxProj (l i) (u i) (x i) (v i) =
            δ⁻¹ * (max (l i) (min (u i) (x i + δ * v i)) - x i)) := fun δ ↦ by
        rw [boxProj_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hproj_i := hilbertProjection_boxSet_apply hlu (x + δ • v) i
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hproj_i
        rw [hproj_i]
      simp_rw [hcoord]
      by_cases h1 : x i ≤ l i ∧ v i < 0
      · filter_upwards [self_mem_nhdsWithin] with δ hδ_pos
        have hδ : 0 < δ := Set.mem_Ioi.mp hδ_pos
        have hxi_eq : x i = l i := le_antisymm h1.1 (hx i).1
        have hlt_l : x i + δ * v i < l i := by
          rw [hxi_eq]; linarith [mul_neg_of_pos_of_neg hδ h1.2]
        rw [scalarBoxProj_of_le_of_neg h1.1 h1.2, min_eq_right (hlt_l.le.trans (hlu i)),
          max_eq_left hlt_l.le, hxi_eq, sub_self, mul_zero]
      · by_cases h2 : u i ≤ x i ∧ 0 < v i
        · filter_upwards [self_mem_nhdsWithin] with δ hδ_pos
          have hδ : 0 < δ := Set.mem_Ioi.mp hδ_pos
          have hxi_eq : x i = u i := le_antisymm (hx i).2 h2.1
          have hgt_u : u i < x i + δ * v i := by
            rw [hxi_eq]; linarith [mul_pos hδ h2.2]
          rw [scalarBoxProj_of_ge_of_pos h2.1 h2.2, min_eq_left hgt_u.le,
            max_eq_right (hlu i), hxi_eq, sub_self, mul_zero]
        · have hev_lo : ∀ᶠ δ : ℝ in 𝓝[>] 0, l i ≤ x i + δ * v i := by
            rcases (hx i).1.eq_or_lt with h_eq | h_lt
            · filter_upwards [self_mem_nhdsWithin] with δ hδ_pos
              have hv_nn : 0 ≤ v i := by
                by_contra hv_neg; push Not at hv_neg
                exact h1 ⟨h_eq.symm.le, hv_neg⟩
              linarith [mul_nonneg (Set.mem_Ioi.mp hδ_pos).le hv_nn]
            · have hcont : ContinuousAt (fun δ : ℝ ↦ x i + δ * v i) 0 :=
                (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
              have hnhds : ∀ᶠ δ : ℝ in 𝓝 0, l i < x i + δ * v i := by
                simpa using hcont.tendsto.eventually (lt_mem_nhds (by simpa using h_lt))
              filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhds] with δ hδ
              exact hδ.le
          have hev_hi : ∀ᶠ δ : ℝ in 𝓝[>] 0, x i + δ * v i ≤ u i := by
            rcases (hx i).2.eq_or_lt with h_eq | h_lt
            · filter_upwards [self_mem_nhdsWithin] with δ hδ_pos
              have hv_np : v i ≤ 0 := by
                by_contra hv_pos; push Not at hv_pos
                exact h2 ⟨h_eq.symm.le, hv_pos⟩
              linarith [mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.mp hδ_pos).le hv_np]
            · have hcont : ContinuousAt (fun δ : ℝ ↦ x i + δ * v i) 0 :=
                (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
              have hnhds : ∀ᶠ δ : ℝ in 𝓝 0, x i + δ * v i < u i := by
                simpa using hcont.tendsto.eventually (gt_mem_nhds (by simpa using h_lt))
              filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhds] with δ hδ
              exact hδ.le
          filter_upwards [self_mem_nhdsWithin, hev_lo, hev_hi] with δ hδ_pos hlo hhi
          have hδ : 0 < δ := Set.mem_Ioi.mp hδ_pos
          rw [scalarBoxProj_def, ite_eq_right h1, ite_eq_right h2, min_eq_right hhi,
            max_eq_right hlo, add_sub_cancel_left, inv_mul_cancel_left₀ hδ.ne']
    filter_upwards [eventually_all.mpr hall] with δ hδ
    ext i
    exact hδ i
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)

/-- Equilibrium characterization of `vectorFieldProj` on `boxSet l u`: for `x ∈ boxSet l u`,
`vectorFieldProj (boxSet l u) x v = 0` iff `(x i ≤ l i ∨ 0 ≤ v i) ∧ (u i ≤ x i ∨ v i ≤ 0)`
for every `i`. -/
theorem vectorFieldProj_boxSet_eq_zero_iff {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ boxSet l u) (v : EuclideanSpace ℝ ι) :
    vectorFieldProj (boxSet l u) x v = 0 ↔
      ∀ i, (x i ≤ l i ∨ 0 ≤ v i) ∧ (u i ≤ x i ∨ v i ≤ 0) := by
  rw [vectorFieldProj_boxSet_eq hx v]
  constructor
  · intro h0 i
    exact (scalarBoxProj_eq_zero_iff (l i) (u i) (x i) (v i)).mp
      (by simpa using congrArg (fun w ↦ w i) h0)
  · intro hall
    ext i
    exact (scalarBoxProj_eq_zero_iff (l i) (u i) (x i) (v i)).mpr (hall i)

/-- Coordinatewise vector-field projection onto `unitBoxSet n`. -/
theorem vectorFieldProj_unitBoxSet_eq {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitBoxSet n) (v : EuclideanSpace ℝ (Fin n)) :
    vectorFieldProj (unitBoxSet n) x v = boxProj (fun _ ↦ 0) (fun _ ↦ 1) x v :=
  vectorFieldProj_boxSet_eq hx v

/-- Equilibrium characterization of `vectorFieldProj` on `unitBoxSet n`: for `x ∈ unitBoxSet n`,
`vectorFieldProj (unitBoxSet n) x v = 0` iff `(x i ≤ 0 ∨ 0 ≤ v i) ∧ (1 ≤ x i ∨ v i ≤ 0)`
for all `i`. -/
theorem vectorFieldProj_unitBoxSet_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitBoxSet n) (v : EuclideanSpace ℝ (Fin n)) :
    vectorFieldProj (unitBoxSet n) x v = 0 ↔
      ∀ i, (x i ≤ 0 ∨ 0 ≤ v i) ∧ (1 ≤ x i ∨ v i ≤ 0) :=
  vectorFieldProj_boxSet_eq_zero_iff hx v

end BoxSet

/-! ### 2. Uniqueness of Carathéodory Projected Flow Solutions -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma hasDerivAt_half_norm_sub_sq_curves {z₁ z₂ : ℝ → E} {v₁ v₂ : E} {t : ℝ}
    (hz₁ : HasDerivAt z₁ v₁ t) (hz₂ : HasDerivAt z₂ v₂ t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖z₁ s - z₂ s‖ ^ 2) ⟪z₁ t - z₂ t, v₁ - v₂⟫_ℝ t := by
  have h1 : HasDerivAt (fun s ↦ ‖z₁ s - z₂ s‖ ^ 2) (2 * ⟪z₁ t - z₂ t, v₁ - v₂⟫_ℝ) t := by
    simpa only [Pi.sub_apply, real_inner_self_eq_norm_sq,
      real_inner_comm (v₁ - v₂) (z₁ t - z₂ t), two_mul] using
      (hz₁.sub hz₂).inner ℝ (hz₁.sub hz₂)
  simpa [mul_assoc] using h1.const_mul (1 / 2 : ℝ)

private lemma inner_vectorFieldProj_sub_le_lipschitz {P : Set E} (hconv : Convex ℝ P)
    {F : E → E} {L : ℝ≥0} (hF : LipschitzOnWith L F P) {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    ⟪x - y, vectorFieldProj P x (F x) - vectorFieldProj P y (F y)⟫_ℝ ≤
      (2 * (L : ℝ)) * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by
  set v₁ := vectorFieldProj P x (F x)
  set v₂ := vectorFieldProj P y (F y)
  have h1 := inner_sub_vectorFieldProj_le_zero' hconv hx hy (F x)
  have h2 := inner_sub_vectorFieldProj_le_zero' hconv hy hx (F y)
  have hsplit : v₁ - v₂ = (v₁ - F x) - (v₂ - F y) + (F x - F y) := by abel
  have hdecomp : ⟪x - y, v₁ - v₂⟫_ℝ =
      ⟪x - y, v₁ - F x⟫_ℝ + ⟪y - x, v₂ - F y⟫_ℝ + ⟪x - y, F x - F y⟫_ℝ := by
    rw [hsplit, inner_add_right, inner_sub_right]
    have hcomm : ⟪x - y, v₂ - F y⟫_ℝ = -⟪y - x, v₂ - F y⟫_ℝ := by
      rw [show x - y = -(y - x) by abel, inner_neg_left]
    linarith
  have hlip : ⟪x - y, F x - F y⟫_ℝ ≤ (L : ℝ) * ‖x - y‖ ^ 2 := by
    calc ⟪x - y, F x - F y⟫_ℝ
        ≤ ‖x - y‖ * ‖F x - F y‖ := real_inner_le_norm _ _
      _ ≤ ‖x - y‖ * ((L : ℝ) * ‖x - y‖) := by
          gcongr
          simpa only [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hF x hx y hy
      _ = (L : ℝ) * ‖x - y‖ ^ 2 := by ring
  have hident : (2 * (L : ℝ)) * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2) = (L : ℝ) * ‖x - y‖ ^ 2 := by ring
  linarith [hident]

/-- **Forward uniqueness for Carathéodory projected flow solutions**: on any convex subset `P`
of a complete real Hilbert space `E`, if `F` is `L`-Lipschitz on `P`, then any two Carathéodory
projected flow solutions `z₁, z₂` with `z₁ 0 = z₂ 0` agree on `[0, ∞)`. -/
theorem eqOn_Ici_of_isProjectedFlowSol {P : Set E} (hconv : Convex ℝ P) {F : E → E} {L : ℝ≥0}
    (hF : LipschitzOnWith L F P) {z₁ z₂ : ℝ → E}
    (hz₁ : IsProjectedFlowSol P F z₁) (hz₂ : IsProjectedFlowSol P F z₂)
    (h0 : z₁ 0 = z₂ 0) :
    ∀ t ≥ 0, z₁ t = z₂ t := by
  intro t ht
  obtain ⟨M₁, hM₁⟩ := hz₁.lipschitzOnWith_Icc hconv hF.continuousOn ht
  obtain ⟨M₂, hM₂⟩ := hz₂.lipschitzOnWith_Icc hconv hF.continuousOn ht
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
    ((hz₁.continuousOn.mono Set.Icc_subset_Ici_self).sub
      (hz₂.continuousOn.mono Set.Icc_subset_Ici_self))).isBounded.exists_norm_le
  let Rnn : ℝ≥0 := ⟨max 0 R, le_max_left 0 R⟩
  have hR_le : ∀ s ∈ Set.Icc 0 t, ‖z₁ s - z₂ s‖ ≤ Rnn := fun s hs ↦
    (hR _ ⟨s, hs, rfl⟩).trans (le_max_right 0 R)
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖z₁ s - z₂ s‖ ^ 2
  have hφ_lip : LipschitzOnWith (Rnn * (M₁ + M₂)) φ (Set.Icc 0 t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs r hr
    have htri : |‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖| ≤ (M₁ + M₂) * dist s r := by
      have hsub_le : ‖(z₁ s - z₂ s) - (z₁ r - z₂ r)‖ ≤ ‖z₁ s - z₁ r‖ + ‖z₂ s - z₂ r‖ := by
        rw [show (z₁ s - z₂ s) - (z₁ r - z₂ r) = (z₁ s - z₁ r) - (z₂ s - z₂ r) by abel]
        exact norm_sub_le _ _
      have hd1 := lipschitzOnWith_iff_dist_le_mul.mp hM₁ s hs r hr
      have hd2 := lipschitzOnWith_iff_dist_le_mul.mp hM₂ s hs r hr
      rw [dist_eq_norm] at hd1 hd2
      calc |‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖|
          ≤ ‖(z₁ s - z₂ s) - (z₁ r - z₂ r)‖ := abs_norm_sub_norm_le _ _
        _ ≤ ‖z₁ s - z₁ r‖ + ‖z₂ s - z₂ r‖ := hsub_le
        _ ≤ (M₁ : ℝ) * dist s r + (M₂ : ℝ) * dist s r := add_le_add hd1 hd2
        _ = ((M₁ + M₂ : ℝ≥0) : ℝ) * dist s r := by simp only [NNReal.coe_add]; ring
    rw [Real.dist_eq, show φ s - φ r = (1 / 2 : ℝ) * ((‖z₁ s - z₂ s‖ + ‖z₁ r - z₂ r‖) *
        (‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖)) by dsimp [φ]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (1 / 2 : ℝ) * ((‖z₁ s - z₂ s‖ + ‖z₁ r - z₂ r‖) * |‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖|)
        ≤ (1 / 2 : ℝ) * ((2 * (Rnn : ℝ)) * (((M₁ + M₂ : ℝ≥0) : ℝ) * dist s r)) := by
          simp only [NNReal.coe_add] at htri ⊢
          gcongr
          linarith [hR_le s hs, hR_le r hr]
      _ = ((Rnn * (M₁ + M₂) : ℝ≥0) : ℝ) * dist s r := by simp only [NNReal.coe_mul]; ring
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t :=
    (by rwa [Set.uIcc_of_le ht] :
      LipschitzOnWith (Rnn * (M₁ + M₂)) φ (Set.uIcc 0 t)).absolutelyContinuousOnInterval
  have hae_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
      deriv φ s ≤ (2 * (L : ℝ)) * φ s := by
    refine ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0) ?_
    filter_upwards [hz₁.2.2, hz₂.2.2, ae_restrict_mem measurableSet_Ici] with s hds₁ hds₂ hs0
    rw [(hasDerivAt_half_norm_sub_sq_curves hds₁ hds₂).deriv]
    exact inner_vectorFieldProj_sub_le_lipschitz hconv hF (hz₁.2.1 s hs0) (hz₂.2.1 s hs0)
  have hgron : ∀ r ∈ Set.Icc 0 t, φ r ≤ 0 + ∫ s in (0 : ℝ)..r, (2 * (L : ℝ)) * φ s := by
    intro r hr
    have hsub : Set.uIcc 0 r ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc_right hr.2
    have hφ_ac_r : AbsolutelyContinuousOnInterval φ 0 r := hφ_ac.mono hsub
    have hae_r : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 r)),
        deriv φ s ≤ (2 * (L : ℝ)) * φ s :=
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hr.2) hae_deriv
    have hφ0 : φ 0 = 0 := by simp [φ, h0]
    have hcont_r : ContinuousOn φ (Set.Icc 0 r) := by
      simpa only [Set.uIcc_of_le hr.1] using hφ_ac_r.continuousOn
    have hint := intervalIntegral.integral_mono_ae_restrict hr.1 hφ_ac_r.intervalIntegrable_deriv
      ((hcont_r.const_mul (2 * (L : ℝ))).intervalIntegrable_of_Icc hr.1) hae_r
    linarith [hφ_ac_r.integral_deriv_eq_sub, hφ0]
  have hcont_t : ContinuousOn φ (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using hφ_ac.continuousOn
  have hle0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (a := 0) (b := t) hcont_t
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (NNReal.coe_nonneg L)) hgron t
    ⟨ht, le_rfl⟩
  rw [zero_mul] at hle0
  have hsq0 : ‖z₁ t - z₂ t‖ ^ 2 ≤ 0 := by
    change (1 / 2 : ℝ) * ‖z₁ t - z₂ t‖ ^ 2 ≤ 0 at hle0
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z₁ t - z₂ t)]))

end Uniqueness

/-! ### 3. Global Existence on Compact Convex Sets and Hyperrectangles -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma mem_tangentConeAt_of_right_deriv {P : Set E} {z : ℝ → E} {v : E} {t : ℝ}
    (ht : 0 ≤ t) (hzP : ∀ s ≥ 0, z s ∈ P) (hdt : HasDerivAt z v t) :
    v ∈ tangentConeAt ℝ≥0 P (z t) := by
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun k : ℕ ↦ z (t + ((k : ℝ) + 1)⁻¹),
    fun k ↦ by positivity, hinv, fun k ↦ hzP _ (add_nonneg ht (by positivity)), ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ t + ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using tendsto_const_nhds.add hinv,
      Eventually.of_forall fun k ↦ ne_of_gt (lt_add_of_pos_right t (by positivity))⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp hdt).comp htend).congr fun k ↦ ?_
  simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left]

private lemma not_summable_const_pos {c : ℝ} (hc : 0 < c) : ¬ Summable (fun _ : ℕ ↦ c) :=
  fun h ↦ hc.ne' (tendsto_nhds_unique (f := fun _ : ℕ ↦ c) (l := atTop)
    h.tendsto_atTop_zero tendsto_const_nhds).symm

/-- **Global existence of Carathéodory projected flow solutions**: on any compact convex subset `P`
of a finite-dimensional real Hilbert space `E`, every continuous vector field `F : E → E` on `P`
admits a global Carathéodory projected flow solution starting at any `x₀ ∈ P`. -/
theorem exists_isProjectedFlowSol_of_isCompact_convex {P : Set E}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) {F : E → E} (hF : ContinuousOn F P)
    {x₀ : E} (hx₀ : x₀ ∈ P) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ IsProjectedFlowSol P F z := by
  have hne : P.Nonempty := ⟨x₀, hx₀⟩
  have hcpl : IsComplete P := hcomp.isComplete
  let projP : E → E := GameTheory.hilbertProjection P hne hcpl hconv
  have hprojP_mem : ∀ x : E, projP x ∈ P := GameTheory.hilbertProjection_mem P hne hcpl hconv
  have hprojP_cont : Continuous projP := GameTheory.continuous_hilbertProjection P hne hcpl hconv
  let F_ext : E → E := fun x ↦ F (projP x)
  have hF_ext_cont : Continuous F_ext := hF.comp_continuous hprojP_cont hprojP_mem
  have hF_ext_eq : ∀ x ∈ P, F_ext x = F x := fun x hx ↦ by
    dsimp [F_ext, projP]
    rw [GameTheory.hilbertProjection_eq_self hne hcpl hconv hx]
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x ∈ P, ‖F x‖ ≤ M₀ := by
    obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hF).isBounded.exists_norm_le
    exact ⟨max 0 M, le_max_left 0 M, fun x hx ↦
      (hM (F x) ⟨x, hx, rfl⟩).trans (le_max_right 0 M)⟩
  have hF_ext_le : ∀ x : E, ‖F_ext x‖ ≤ M₀ := fun x ↦ hM₀ (projP x) (hprojP_mem x)
  let R : ℝ := 2 * M₀ + 1
  have hR_pos : 0 < R := by positivity
  let N₀ : E → Set E := fun x ↦ {u : E | ∀ y ∈ P, ⟪u, y - x⟫_ℝ ≤ 0}
  have hN₀_conv : ∀ x : E, Convex ℝ (N₀ x) := fun x u₁ hu₁ u₂ hu₂ a b ha hb _ y hy ↦ by
    simp only [inner_add_left, real_inner_smul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu₁ y hy))
      (mul_nonpos_of_nonneg_of_nonpos hb (hu₂ y hy))
  have hN₀_graph : ODE.HasClosedGraphSetValued N₀ := by
    have heq : {p : E × E | p.2 ∈ N₀ p.1} =
        ⋂ y ∈ P, {p : E × E | ⟪p.2, y - p.1⟫_ℝ ≤ 0} := by
      ext ⟨x, u⟩
      simp [N₀]
    rw [ODE.hasClosedGraphSetValued_iff, heq]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_snd.inner (continuous_const.sub continuous_fst)) continuous_const
  let H : E → Set E := fun x ↦ (fun u ↦ u + (-F_ext x)) '' (N₀ x ∩ Metric.closedBall 0 R)
  have hH_marchaud : ODE.IsMarchaudMap H :=
    (ODE.isMarchaudMap_inter_closedBall_of_hasClosedGraph hN₀_conv hN₀_graph continuous_const
      fun x ↦ ⟨0, ⟨fun _ _ ↦ by simp, Metric.mem_closedBall_self hR_pos.le⟩⟩).add_continuous
      hF_ext_cont.neg
  let η : ℕ → ℕ → ℝ := fun n _ ↦ 1 / ((n : ℝ) + 1)
  let ε_step : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hη_pos : ∀ n k, 0 < η n k := fun n _ ↦ by positivity
  have hη_div : ∀ n, ¬ Summable (η n) := fun n ↦ not_summable_const_pos (hη_pos n 0)
  have hη_le : ∀ n k, η n k ≤ ε_step n := fun _ _ ↦ le_rfl
  have hε_lim : Tendsto ε_step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let z : ℕ → ℕ → E := fun n k ↦ Nat.rec x₀ (fun _ prev ↦ projP (prev + η n 0 • F_ext prev)) k
  have hz_mem : ∀ n k, z n k ∈ P := fun n k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k _ => exact hprojP_mem _
  let d : ℕ → ℕ → E := fun n k ↦ (η n k)⁻¹ • (z n k - z n (k + 1))
  have hstep : ∀ n k, z n (k + 1) = z n k - η n k • d n k := fun n k ↦ by
    dsimp [d]
    rw [smul_inv_smul₀ (hη_pos n k).ne', sub_sub_cancel]
  have hstep_dist : ∀ n k, dist (z n (k + 1)) (z n k) ≤ M₀ / ((n : ℝ) + 1) := fun n k ↦ by
    rw [dist_eq_norm]
    have hzk : z n k ∈ P := hz_mem n k
    have hproj_zk : projP (z n k) = z n k :=
      GameTheory.hilbertProjection_eq_self hne hcpl hconv hzk
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection P hne hcpl hconv).dist_le_mul
      (z n k + η n 0 • F_ext (z n k)) (z n k)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at h1
    change ‖projP (z n k + η n 0 • F_ext (z n k)) - z n k‖ ≤ M₀ / ((n : ℝ) + 1)
    have hproj_le : ‖projP (z n k + η n 0 • F_ext (z n k)) - z n k‖ ≤
        ‖η n 0 • F_ext (z n k)‖ := by
      calc ‖projP (z n k + η n 0 • F_ext (z n k)) - z n k‖
          = ‖projP (z n k + η n 0 • F_ext (z n k)) - projP (z n k)‖ := by rw [hproj_zk]
        _ ≤ ‖η n 0 • F_ext (z n k)‖ := h1
    calc ‖projP (z n k + η n 0 • F_ext (z n k)) - z n k‖
        ≤ ‖η n 0 • F_ext (z n k)‖ := hproj_le
      _ = (1 / ((n : ℝ) + 1)) * ‖F_ext (z n k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη_pos n 0).le]
      _ ≤ (1 / ((n : ℝ) + 1)) * M₀ :=
          mul_le_mul_of_nonneg_left (hF_ext_le _) (hη_pos n 0).le
      _ = M₀ / ((n : ℝ) + 1) := by ring
  have hd_norm : ∀ n k, ‖d n k‖ ≤ M₀ := fun n k ↦ by
    dsimp [d]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hη_pos n k).le), norm_sub_rev]
    calc (η n k)⁻¹ * ‖z n (k + 1) - z n k‖
        ≤ ((n : ℝ) + 1) * (M₀ / ((n : ℝ) + 1)) := by
          have hinv : (η n k)⁻¹ = (n : ℝ) + 1 := by simp [η]
          rw [hinv, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hstep_dist n k) (by positivity)
      _ = M₀ := by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have huc : UniformContinuousOn F_ext P :=
    hcomp.uniformContinuousOn_of_continuous hF_ext_cont.continuousOn
  let S : ℕ → Set ℝ := fun n ↦
    {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, dist y x ≤ M₀ / ((n : ℝ) + 1) ∧ r = dist (F_ext x) (F_ext y)}
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦
    ⟨0, x₀, hx₀, x₀, hx₀, by simp only [dist_self]; positivity, by simp only [dist_self]⟩
  have hS_bdd : ∀ n, BddAbove (S n) := fun n ↦ ⟨2 * M₀, by
    rintro r ⟨x, _, y, _, _, rfl⟩
    calc dist (F_ext x) (F_ext y)
        ≤ ‖F_ext x‖ + ‖F_ext y‖ := dist_le_norm_add_norm _ _
      _ ≤ M₀ + M₀ := add_le_add (hF_ext_le x) (hF_ext_le y)
      _ = 2 * M₀ := by ring⟩
  have hS_lim : Tendsto (fun n ↦ sSup (S n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hη₀_pos (by positivity : (0 : ℝ) < M₀ + 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnn : 0 ≤ sSup (S n) := le_csSup (hS_bdd n)
      ⟨x₀, hx₀, x₀, hx₀, by simp only [dist_self]; positivity, by simp only [dist_self]⟩
    have hle_half : sSup (S n) ≤ ε / 2 := by
      refine csSup_le (hS_ne n) ?_
      rintro r ⟨x, hx, y, hy, hdist_yx, rfl⟩
      have h1div : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        have hcast : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact one_div_le_one_div_of_le (by positivity) hcast
      have hlt_xy : dist x y < η₀ := by
        rw [dist_comm]
        calc dist y x ≤ M₀ / ((n : ℝ) + 1) := hdist_yx
          _ ≤ (M₀ + 1) * (1 / ((n : ℝ) + 1)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (M₀ + 1) * (1 / ((N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1div (by positivity)
          _ < (M₀ + 1) * (η₀ / (M₀ + 1)) :=
              mul_lt_mul_of_pos_left hN (by positivity)
          _ = η₀ := by field_simp [show M₀ + 1 ≠ 0 by positivity]
      exact (hη₀ x hx y hy hlt_xy).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  let δ : ℕ → ℝ := fun n ↦ max (M₀ / ((n : ℝ) + 1)) (sSup (S n))
  have hM_div_lim : Tendsto (fun n : ℕ ↦ M₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦ M₀ / ((n : ℝ) + 1)) = fun n : ℕ ↦ M₀ * (1 / ((n : ℝ) + 1)) :=
      funext fun n ↦ div_eq_mul_one_div _ _
    rw [h_eq, ← mul_zero M₀]
    exact tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [max_self] using hM_div_lim.max hS_lim
  have hpert : ∀ n k, d n k ∈ ODE.setValuedEnlargement H (δ n) (z n k) := fun n k ↦ by
    let u : E := F_ext (z n k) + d n k
    have hu_norm : u ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖F_ext (z n k) + d n k‖
          ≤ ‖F_ext (z n k)‖ + ‖d n k‖ := norm_add_le _ _
        _ ≤ M₀ + M₀ := add_le_add (hF_ext_le _) (hd_norm n k)
        _ ≤ 2 * M₀ + 1 := by linarith
    have hu_normal : u ∈ N₀ (z n (k + 1)) := by
      intro p hp
      have hproj_in := GameTheory.inner_hilbertProjection_le_zero hne hcpl hconv
        (z n k + η n 0 • F_ext (z n k)) hp
      change ⟪(z n k + η n 0 • F_ext (z n k)) - z n (k + 1), p - z n (k + 1)⟫_ℝ ≤ 0 at hproj_in
      have hvec : (z n k + η n 0 • F_ext (z n k)) - z n (k + 1) = η n 0 • u := by
        have hstep_k : z n k - z n (k + 1) = η n 0 • d n k :=
          sub_eq_iff_eq_add.mpr (by rw [hstep n k]; dsimp [η]; abel)
        calc (z n k + η n 0 • F_ext (z n k)) - z n (k + 1)
            = η n 0 • F_ext (z n k) + (z n k - z n (k + 1)) := by abel
          _ = η n 0 • F_ext (z n k) + η n 0 • d n k := by rw [hstep_k]
          _ = η n 0 • u := (smul_add _ _ _).symm
      rw [hvec, real_inner_smul_left] at hproj_in
      exact nonpos_of_mul_nonpos_right hproj_in (hη_pos n 0)
    refine ⟨z n (k + 1), (hstep_dist n k).trans (le_max_left _ _),
      u + (-F_ext (z n (k + 1))), ⟨u, ⟨hu_normal, hu_norm⟩, rfl⟩, ?_⟩
    have hdiff : dist (d n k) (u + (-F_ext (z n (k + 1)))) =
        dist (F_ext (z n k)) (F_ext (z n (k + 1))) := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm]
      congr 1
      dsimp [u]
      abel
    rw [hdiff]
    exact (le_csSup (hS_bdd n) ⟨z n k, hz_mem n k, z n (k + 1), hz_mem n (k + 1),
      hstep_dist n k, rfl⟩).trans (le_max_right _ _)
  obtain ⟨φ, γ_lim, _, hsol, hlim_mem, hunif⟩ :=
    ODE.exists_subseq_tendstoUniformlyOn_isDiffInclusionSol_of_perturbed hH_marchaud hcomp
      hη_pos hη_div hη_le hε_lim hδ_lim hstep hz_mem hpert
  have hγ0 : γ_lim 0 = x₀ := by
    have ht0 := (hunif 0 le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩
    have hconst : (fun m : ℕ ↦ interpolatedPath (η (φ m)) (z (φ m)) 0) = fun _ ↦ x₀ := by
      ext m
      rw [interpolatedPath_zero]
      rfl
    rw [hconst] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  refine ⟨γ_lim, hγ0, fun T hT ↦ ?_, hlim_mem, ?_⟩
  · rcases hT.eq_or_lt with rfl | hT_pos
    · exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ by
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        simp⟩
    · exact ⟨(hsol.2 T hT_pos).choose, (hsol.2 T hT_pos).choose_spec.1,
        (hsol.2 T hT_pos).choose_spec.2.1⟩
  · have hcover : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) ((n : ℝ) + 1) := by
      ext t
      simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, hn.trans (by linarith)⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcover, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
    have hae_n : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) →
        HasDerivAt γ_lim (vectorFieldProj P (γ_lim t) (F (γ_lim t))) t := fun n ↦ by
      have hae_sol := (ae_restrict_iff' measurableSet_Icc).mp
        (hsol.ae_hasDerivAt_neg_mem (by positivity : (0 : ℝ) < (n : ℝ) + 1))
      have hae_ne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hae_sol, hae_ne0] with t ht ht0 htmem
      obtain ⟨hdt, hneg_mem⟩ := ht htmem
      have ht_pos : 0 < t := lt_of_le_of_ne htmem.1 ht0.symm
      have hγP : γ_lim t ∈ P := hlim_mem t htmem.1
      obtain ⟨u, ⟨hu_norm, _⟩, hu_eq⟩ := hneg_mem
      have hu_val : u = F (γ_lim t) - deriv γ_lim t := by
        rw [← hF_ext_eq (γ_lim t) hγP]
        have h1 : u + -F_ext (γ_lim t) = -deriv γ_lim t := hu_eq
        calc u = (u + -F_ext (γ_lim t)) + F_ext (γ_lim t) := by abel
          _ = -deriv γ_lim t + F_ext (γ_lim t) := by rw [h1]
          _ = F_ext (γ_lim t) - deriv γ_lim t := by abel
      have hnorm : ∀ y ∈ P, ⟪F (γ_lim t) - deriv γ_lim t, y - γ_lim t⟫_ℝ ≤ 0 := by
        rw [← hu_val]
        exact hu_norm
      have horth := ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt ht_pos
        (fun s hs ↦ hlim_mem s hs) hdt hnorm
      have htan := mem_tangentConeAt_of_right_deriv htmem.1 hlim_mem hdt
      rwa [← vectorFieldProj_eq_of_mem_tangentConeAt_of_normal hconv hγP htan hnorm horth]
    filter_upwards [ae_all_iff.mpr hae_n] with t ht hmem
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact ht n hn

/-- **Global well-posedness (existence and uniqueness) on compact convex sets**: on any compact
convex subset `P` of a finite-dimensional real Hilbert space `E`, every Lipschitz vector field `F`
on `P` admits a unique Carathéodory projected flow solution starting at `x₀ ∈ P`. -/
theorem existsUnique_isProjectedFlowSol_of_isCompact_convex {P : Set E}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) {F : E → E} {L : ℝ≥0}
    (hF : LipschitzOnWith L F P) {x₀ : E} (hx₀ : x₀ ∈ P) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ IsProjectedFlowSol P F z ∧
      ∀ w : ℝ → E, w 0 = x₀ → IsProjectedFlowSol P F w → ∀ t ≥ 0, w t = z t := by
  obtain ⟨z, hz0, hz⟩ :=
    exists_isProjectedFlowSol_of_isCompact_convex hcomp hconv hF.continuousOn hx₀
  exact ⟨z, hz0, hz, fun w hw0 hw t ht ↦
    eqOn_Ici_of_isProjectedFlowSol hconv hF hw hz (hw0.trans hz0.symm) t ht⟩

/-- **Global well-posedness on hyperrectangles**: for any finite index type `ι`, any
`x₀ ∈ boxSet l u`, and any Lipschitz vector field `F` on `boxSet l u`, there exists a unique
Carathéodory projected flow solution on `boxSet l u` starting at `x₀`. -/
theorem existsUnique_isProjectedFlowSol_boxSet {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (boxSet l u)) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ boxSet l u) :
    ∃ z : ℝ → EuclideanSpace ℝ ι, z 0 = x₀ ∧ IsProjectedFlowSol (boxSet l u) F z ∧
      ∀ w : ℝ → EuclideanSpace ℝ ι, w 0 = x₀ → IsProjectedFlowSol (boxSet l u) F w →
        ∀ t ≥ 0, w t = z t :=
  existsUnique_isProjectedFlowSol_of_isCompact_convex (isCompact_boxSet l u) (convex_boxSet l u)
    hF hx₀

end Existence

/-! ### 4. Concrete Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- Boundary and mixed-face projection witness on `unitBoxSet 2`: at `x = (0, 1)` with outward
direction `v = (-2, 3)`, both components are clamped to `0`; at `x' = (1/2, 1)` with inward
direction `v' = (-2, -1)`, both components are preserved. -/
private theorem vectorFieldProj_unitBoxSet_boundary_witness :
    vectorFieldProj (unitBoxSet 2)
        (WithLp.toLp 2 (![(0 : ℝ), 1])) (WithLp.toLp 2 (![(-2 : ℝ), 3])) = 0 ∧
      vectorFieldProj (unitBoxSet 2)
        (WithLp.toLp 2 (![(1 / 2 : ℝ), 1])) (WithLp.toLp 2 (![(-2 : ℝ), -1])) =
        WithLp.toLp 2 (![(-2 : ℝ), -1]) := by
  have hx1 : WithLp.toLp 2 (![(0 : ℝ), 1]) ∈ unitBoxSet 2 := by
    intro i; fin_cases i <;> norm_num
  have hx2 : WithLp.toLp 2 (![(1 / 2 : ℝ), 1]) ∈ unitBoxSet 2 := by
    intro i; fin_cases i <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [vectorFieldProj_unitBoxSet_eq hx1]
    ext i; fin_cases i
    · change scalarBoxProj 0 1 0 (-2) = 0
      exact scalarBoxProj_of_le_of_neg le_rfl (by norm_num)
    · change scalarBoxProj 0 1 1 3 = 0
      exact scalarBoxProj_of_ge_of_pos le_rfl (by norm_num)
  · rw [vectorFieldProj_unitBoxSet_eq hx2]
    ext i; fin_cases i
    · change scalarBoxProj 0 1 (1 / 2) (-2) = -2
      exact scalarBoxProj_of_lt_of_lt (by norm_num) (by norm_num) (-2)
    · change scalarBoxProj 0 1 1 (-1) = -1
      exact scalarBoxProj_of_lt_of_ge_of_nonpos zero_lt_one le_rfl (by norm_num)

/-- Boundary-clamping trajectory witness on `boxSet ![0, 0] ![1, 2]`: under constant drift
`F _ = (-1, 1)` starting at `(0, 0)`, the unique Carathéodory projected flow solution is
`z t = (0, min 2 t)`, which sticks at `0` on coordinate `0`, climbs linearly on `[0, 2]`, and
clamps at `2` for `t ≥ 2`. -/
private theorem isProjectedFlowSol_boxSet_uniqueness_witness :
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![1, 2]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 (![(-1 : ℝ), 1])
    let z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 (![(0 : ℝ), min 2 t])
    IsProjectedFlowSol (boxSet l u) F z ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin 2), w 0 = 0 → IsProjectedFlowSol (boxSet l u) F w →
        ∀ t ≥ 0, w t = z t := by
  intro l u F z
  have hzP : ∀ t ≥ 0, z t ∈ boxSet l u := fun t ht i ↦ by
    fin_cases i
    · simp [z, l, u]
    · simp only [z, l, u]
      exact ⟨le_min (by norm_num) ht, min_le_left _ _⟩
  have hz_lip : LipschitzWith 1 z := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    have hsq : ‖z s - z t‖ ^ 2 ≤ |s - t| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [z, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs,
        sq_abs]
      rcases le_total 2 s with hs | hs <;> rcases le_total 2 t with ht | ht
      · rw [min_eq_left hs, min_eq_left ht, sub_self, zero_pow two_ne_zero]; exact sq_nonneg (s - t)
      · rw [min_eq_left hs, min_eq_right ht]; nlinarith
      · rw [min_eq_right hs, min_eq_left ht]; nlinarith
      · rw [min_eq_right hs, min_eq_right ht]
    nlinarith [norm_nonneg (z s - z t), abs_nonneg (s - t)]
  have hz_ac : ∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T := fun T hT ↦ by
    obtain ⟨v, hv_int, hv_rep, -⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT (hz_lip.lipschitzOnWith)
    exact ⟨v, hv_int, hv_rep⟩
  have hae_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      HasDerivAt z (vectorFieldProj (boxSet l u) (z t) (F (z t))) t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have hae_ne : ∀ᵐ t : ℝ, t ≠ 2 := by simp [ae_iff, measure_singleton]
    filter_upwards [hae_ne] with t ht2 ht0
    have hproj_eq : vectorFieldProj (boxSet l u) (z t) (F (z t)) =
        WithLp.toLp 2 (![(0 : ℝ), if t < 2 then 1 else 0]) := by
      rw [vectorFieldProj_boxSet_eq (hzP t ht0)]
      ext i; fin_cases i
      · change scalarBoxProj 0 1 0 (-1) = 0
        exact scalarBoxProj_of_le_of_neg le_rfl (by norm_num)
      · change scalarBoxProj 0 2 (min 2 t) 1 = if t < 2 then 1 else 0
        rcases lt_or_gt_of_ne ht2 with hlt | hgt
        · rw [ite_eq_left hlt, min_eq_right hlt.le]
          by_cases ht_zero : t ≤ 0
          · have rfl_t : t = 0 := le_antisymm ht_zero ht0
            rw [rfl_t]
            exact scalarBoxProj_of_lt_of_le_of_nonneg (by norm_num) le_rfl zero_le_one
          · push Not at ht_zero
            exact scalarBoxProj_of_lt_of_lt ht_zero hlt 1
        · rw [ite_eq_right (not_lt.mpr hgt.le), min_eq_left hgt.le]
          exact scalarBoxProj_of_ge_of_pos le_rfl zero_lt_one
    rw [hproj_eq]
    have hcoord1 : HasDerivAt (fun s : ℝ ↦ min (2 : ℝ) s) (if t < 2 then 1 else 0) t := by
      rcases lt_or_gt_of_ne ht2 with hlt | hgt
      · rw [ite_eq_left hlt]
        exact (hasDerivAt_id t).congr_of_eventuallyEq
          (Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦ min_eq_right (Set.mem_Iio.mp hs).le)
      · rw [ite_eq_right (not_lt.mpr hgt.le)]
        exact (hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ min_eq_left (Set.mem_Ioi.mp hs).le)
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(0 : ℝ), 1])
    have hz_eq : z = fun s : ℝ ↦ (min (2 : ℝ) s) • e₂ := by
      ext s i; fin_cases i <;> simp [z, e₂]
    have hv_eq : ((if t < 2 then (1 : ℝ) else 0) • e₂) =
        WithLp.toLp 2 (![(0 : ℝ), if t < 2 then 1 else 0]) := by
      ext i; fin_cases i <;> by_cases hlt : t < 2 <;> simp [e₂, hlt]
    rw [hz_eq, ← hv_eq]
    exact hcoord1.smul_const e₂
  have hzSol : IsProjectedFlowSol (boxSet l u) F z := ⟨hz_ac, hzP, hae_deriv⟩
  have hz0 : z 0 = 0 := by
    ext i; fin_cases i <;> simp [z]
  exact ⟨hzSol, fun w hw0 hw t ht ↦
    eqOn_Ici_of_isProjectedFlowSol (convex_boxSet l u)
      (LipschitzWith.const _).lipschitzOnWith hw hzSol (hw0.trans hz0.symm) t ht⟩

/-- Negative boundary witness on `unitBoxSet 2`: under inward drift `F _ = (1, -2)`, the constant
corner curve `z _ = (0, 1)` fails to be a Carathéodory projected flow solution. -/
private theorem not_isProjectedFlowSol_unitBoxSet_inward_witness :
    ¬ IsProjectedFlowSol (unitBoxSet 2) (fun _ ↦ WithLp.toLp 2 (![(1 : ℝ), -2]))
        (fun _ ↦ WithLp.toLp 2 (![(0 : ℝ), 1])) := by
  intro hz
  have hx : WithLp.toLp 2 (![(0 : ℝ), 1]) ∈ unitBoxSet 2 := by
    intro i; fin_cases i <;> norm_num
  have h0 := (isProjectedFlowSol_const_iff.mp hz).2
  rw [vectorFieldProj_unitBoxSet_eq hx] at h0
  have hc0 : scalarBoxProj 0 1 0 1 = 0 := by
    simpa using congrArg (fun w ↦ w 0) h0
  rw [scalarBoxProj_of_lt_of_le_of_nonneg zero_lt_one le_rfl zero_le_one] at hc0
  exact one_ne_zero hc0

end ConcreteWitnesses

end PaperLib.Optimization
