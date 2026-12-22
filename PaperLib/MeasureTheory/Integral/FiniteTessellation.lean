/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance

/-!
# Finite Measurable Tessellations, Extended-Real Intervals, and Axis-Aligned Boxes

Develops finite measurable partitions (`MeasureTheory.FiniteTessellation`) of a measurable space
carrying piecewise-constant real values, extended-real half-open intervals
$(l, u] \subseteq \mathbb{R}$ (`MeasureTheory.BoxInterval`), and $D$-dimensional axis-aligned
rectangular boxes (`MeasureTheory.AxisBox`). All results hold under standard Lean axioms.

## Main definitions

* `MeasureTheory.FiniteTessellation`: finite measurable partition of a measurable space equipped
  with constant real values on each tile.
* `MeasureTheory.FiniteTessellation.eval`: piecewise-constant function induced by a tessellation.
* `MeasureTheory.BoxInterval`: extended-real half-open interval $(l, u] \subseteq \mathbb{R}$
  with `BoxInterval.univ`, `BoxInterval.splitLeft`, `BoxInterval.splitRight`,
  `BoxInterval.inter`, `BoxInterval.toSet`, `BoxInterval.evalUpperCdf`,
  `BoxInterval.evalLowerCdf`, `BoxInterval.IsOrdered`, and `BoxInterval.cdfDiff`.
* `MeasureTheory.AxisBox`: $D$-dimensional axis-aligned rectangular box with `AxisBox.univ`,
  `AxisBox.toSet`, `AxisBox.splitLeft`, `AxisBox.splitRight`, and `AxisBox.inter`.

## Main results

* `MeasureTheory.FiniteTessellation.numTiles_pos`,
  `MeasureTheory.FiniteTessellation.eval_eq_of_mem`,
  `MeasureTheory.FiniteTessellation.measurable_eval`,
  `MeasureTheory.FiniteTessellation.exists_bound_abs_eval`,
  `MeasureTheory.FiniteTessellation.memLp_eval`: basic constancy, measurability, boundedness,
  and $L^p$ membership for finite tessellation evaluations.
* `MeasureTheory.FiniteTessellation.integral_comp_eval_eq_sum`,
  `MeasureTheory.FiniteTessellation.integral_eval_eq_sum`,
  `MeasureTheory.FiniteTessellation.variance_eval_eq_sub`: exact finite-sum formulas for
  integrals, expectations, and variances over a finite tessellation.
* `MeasureTheory.BoxInterval.toSet_splitLeft`, `MeasureTheory.BoxInterval.toSet_splitRight`,
  `MeasureTheory.BoxInterval.toSet_inter`, `MeasureTheory.BoxInterval.cdfDiff_eq_sub_of_isOrdered`,
  `MeasureTheory.BoxInterval.measurableSet_toSet`,
  `MeasureTheory.BoxInterval.measureReal_eq_cdfDiff`: set operations, Borel measurability, and
  cumulative distribution increment formula for half-open intervals.
* `MeasureTheory.AxisBox.toSet_splitLeft`, `MeasureTheory.AxisBox.toSet_splitRight`,
  `MeasureTheory.AxisBox.toSet_inter`, `MeasureTheory.AxisBox.measurableSet_toSet`,
  `MeasureTheory.AxisBox.measureReal_pi_eq_prod_cdfDiff`: coordinate splitting, intersection,
  Borel measurability, and product-measure CDF increment formula for axis-aligned boxes.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, Inc.,
  New York, 1999, doi:10.1002/9780470316962, ISBN 0-471-19745-9.
* Matteo Aldeghi, Florian Häse, Riley J. Hickman, Isaac Tamblyn, Alán Aspuru-Guzik, *Golem: An
  algorithm for robust experiment and process optimization*, arXiv:2103.03716 (2021) (source
  licensed under CC BY 4.0).

## Tags

tessellation, simple function, half-open interval, axis-aligned box, cumulative distribution
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Function
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory

private lemma set_pi_update_inter_eq {D : ℕ} {α : Type*} (S : Fin D → Set α) (d : Fin D)
    (T : Set α) :
    Set.univ.pi (Function.update S d (S d ∩ T)) = Set.univ.pi S ∩ {x | x d ∈ T} := by
  ext x
  simp only [Set.mem_univ_pi, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hS, hx⟩ i ↦ ?_⟩
  · by_cases hi : i = d
    · subst hi
      have hd := h i
      simp only [Function.update_self, Set.mem_inter_iff] at hd
      exact hd.1
    · simpa [hi] using h i
  · have hd := h d
    simp only [Function.update_self, Set.mem_inter_iff] at hd
    exact hd.2
  · by_cases hi : i = d
    · subst hi
      simp [hS i, hx]
    · simp [hi, hS i]

/-! ### General finite measurable tessellations -/

/-- A finite measurable tessellation of a measurable space $X$ into $M$ pairwise disjoint
measurable tiles $\{T_m\}_{m \in \mathrm{Fin}\,M}$ covering $X$, equipped with a piecewise-constant
value $f_m \in \mathbb{R}$ on each tile. -/
structure FiniteTessellation (X : Type*) [MeasurableSpace X] where
  /-- Number of tiles $M$. -/
  numTiles : ℕ
  /-- The tiles $T_m \subseteq X$. -/
  tile : Fin numTiles → Set X
  /-- Constant value $f_m$ assigned on tile $T_m$. -/
  val : Fin numTiles → ℝ
  /-- Every tile is measurable. -/
  measurableSet_tile : ∀ m, MeasurableSet (tile m)
  /-- Tiles are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise (Disjoint on tile)
  /-- Tiles cover the entire space $X$. -/
  iUnion_eq_univ : (⋃ m, tile m) = Set.univ

namespace FiniteTessellation

variable {X : Type*} [MeasurableSpace X]

/-- The piecewise-constant function $f(x) = \sum_m f_m \mathbf{1}_{T_m}(x)$ defined by a finite
tessellation. -/
@[expose]
noncomputable def eval (P : FiniteTessellation X) (x : X) : ℝ :=
  ∑ m : Fin P.numTiles, (P.tile m).indicator (fun _ ↦ P.val m) x

/-- Definitional expansion of `FiniteTessellation.eval`. -/
theorem eval_def (P : FiniteTessellation X) (x : X) :
    P.eval x = ∑ m : Fin P.numTiles, (P.tile m).indicator (fun _ ↦ P.val m) x := rfl

/-- Any finite measurable tessellation of a nonempty space has at least one tile. -/
theorem numTiles_pos [Nonempty X] (P : FiniteTessellation X) : 0 < P.numTiles := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ ⋃ m : Fin P.numTiles, P.tile m := by
    rw [P.iUnion_eq_univ]
    exact Set.mem_univ x
  obtain ⟨m, _⟩ := Set.mem_iUnion.mp hx
  exact m.pos

/-- On tile $T_m$, `P.eval` takes the constant value `P.val m`. -/
theorem eval_eq_of_mem (P : FiniteTessellation X) {m : Fin P.numTiles} {x : X}
    (hx : x ∈ P.tile m) : P.eval x = P.val m := by
  rw [eval_def, Finset.sum_eq_single m]
  · simp [Set.indicator_of_mem hx]
  · intro k _ hkm
    have hnot : x ∉ P.tile k := Set.disjoint_left.mp (P.pairwiseDisjoint hkm.symm) hx
    simp [Set.indicator_of_notMem hnot]
  · intro h
    exact absurd (Finset.mem_univ m) h

/-- Every piecewise-constant tessellation function is measurable. -/
theorem measurable_eval (P : FiniteTessellation X) : Measurable P.eval := by
  have heq : P.eval = fun x ↦ ∑ m : Fin P.numTiles, (P.tile m).indicator (fun _ ↦ P.val m) x :=
    funext P.eval_def
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun m _ ↦
    measurable_const.indicator (P.measurableSet_tile m)

/-- Every piecewise-constant tessellation function is globally bounded. -/
theorem exists_bound_abs_eval (P : FiniteTessellation X) :
    ∃ C : ℝ, ∀ x : X, |P.eval x| ≤ C := by
  refine ⟨∑ m : Fin P.numTiles, |P.val m|, fun x ↦ ?_⟩
  rw [eval_def]
  calc
    |∑ m : Fin P.numTiles, (P.tile m).indicator (fun _ ↦ P.val m) x|
        ≤ ∑ m : Fin P.numTiles, |(P.tile m).indicator (fun _ ↦ P.val m) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin P.numTiles, |P.val m| := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hx : x ∈ P.tile m
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]

/-- Every finite tessellation function belongs to $L^p(\mu)$ for any finite measure $\mu$. -/
theorem memLp_eval (P : FiniteTessellation X) (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ≥0∞) :
    MemLp P.eval p μ := by
  obtain ⟨C, hC⟩ := P.exists_bound_abs_eval
  refine MemLp.of_bound P.measurable_eval.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hC x

/-- General expectation formula for $\varphi \circ f$ over any finite measurable tessellation:
$$\int_X \varphi(f(x))\,\mathrm{d}\mu(x) = \sum_{m=1}^{M} \varphi(f_m)\,\mu_{\mathbb{R}}(T_m).$$ -/
theorem integral_comp_eval_eq_sum (P : FiniteTessellation X) (φ : ℝ → ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∫ x, φ (P.eval x) ∂μ = ∑ m : Fin P.numTiles, φ (P.val m) * μ.real (P.tile m) := by
  rw [← setIntegral_univ, ← P.iUnion_eq_univ]
  have hint : ∀ m : Fin P.numTiles, IntegrableOn (fun x ↦ φ (P.eval x)) (P.tile m) μ := fun m ↦
    (integrableOn_const (C := φ (P.val m)) (hs := measure_ne_top μ _)).congr_fun
      (fun x hx ↦ (congrArg φ (P.eval_eq_of_mem hx)).symm) (P.measurableSet_tile m)
  rw [integral_iUnion_fintype P.measurableSet_tile P.pairwiseDisjoint hint]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcongr : Set.EqOn (fun x ↦ φ (P.eval x)) (fun _ ↦ φ (P.val m)) (P.tile m) :=
    fun x hx ↦ congrArg φ (P.eval_eq_of_mem hx)
  rw [setIntegral_congr_fun (P.measurableSet_tile m) hcongr, setIntegral_const, smul_eq_mul,
    mul_comm]

/-- Tile-weighted expectation formula for any finite measurable tessellation:
$\mathbb{E}_\mu[f] = \sum_m f_m \mu_{\mathbb{R}}(T_m)$. -/
theorem integral_eval_eq_sum (P : FiniteTessellation X) (μ : Measure X) [IsFiniteMeasure μ] :
    ∫ x, P.eval x ∂μ = ∑ m : Fin P.numTiles, P.val m * μ.real (P.tile m) :=
  P.integral_comp_eval_eq_sum id μ

/-- Exact variance identity for any finite measurable tessellation under a probability measure:
$\mathrm{Var}_\mu[f]
= \sum_m f_m^2 \mu_{\mathbb{R}}(T_m) - (\sum_m f_m \mu_{\mathbb{R}}(T_m))^2$. -/
theorem variance_eval_eq_sub (P : FiniteTessellation X) (μ : Measure X) [IsProbabilityMeasure μ] :
    Var[P.eval; μ] =
      (∑ m : Fin P.numTiles, P.val m ^ 2 * μ.real (P.tile m)) -
        (∑ m : Fin P.numTiles, P.val m * μ.real (P.tile m)) ^ 2 := by
  rw [variance_eq_sub (P.memLp_eval μ 2), P.integral_eval_eq_sum μ]
  change ∫ x, (P.eval x) ^ 2 ∂μ - _ = _
  rw [P.integral_comp_eval_eq_sum (fun v ↦ v ^ 2) μ]

end FiniteTessellation

/-! ### Extended-real half-open intervals -/

/-- An extended-real half-open interval $(l, u] \subseteq \mathbb{R}$, where `lower = none` denotes
$-\infty$ and `upper = none` denotes $+\infty$. -/
@[ext]
structure BoxInterval where
  /-- Lower bound $l \in \{-\infty\} \cup \mathbb{R}$ (`none` represents $-\infty$). -/
  lower : Option ℝ
  /-- Upper bound $u \in \mathbb{R} \cup \{+\infty\}$ (`none` represents $+\infty$). -/
  upper : Option ℝ

namespace BoxInterval

/-- Full real line $(-\infty, +\infty)$. -/
@[expose] def univ : BoxInterval := ⟨none, none⟩

/-- Definitional expansion of `BoxInterval.univ`. -/
theorem univ_def : univ = ⟨none, none⟩ := rfl

/-- Lower bound of `BoxInterval.univ` is `none` ($-\infty$). -/
@[simp] theorem univ_lower : univ.lower = none := rfl

/-- Upper bound of `BoxInterval.univ` is `none` ($+\infty$). -/
@[simp] theorem univ_upper : univ.upper = none := rfl

/-- Left split of an interval at threshold $t$: intersecting with $(-\infty, t]$. -/
@[expose]
noncomputable def splitLeft (I : BoxInterval) (t : ℝ) : BoxInterval :=
  ⟨I.lower, match I.upper with | none => some t | some u => some (min u t)⟩

/-- Definitional expansion of `BoxInterval.splitLeft`. -/
theorem splitLeft_def (I : BoxInterval) (t : ℝ) :
    I.splitLeft t =
      ⟨I.lower, match I.upper with | none => some t | some u => some (min u t)⟩ := rfl

/-- Right split of an interval at threshold $t$: intersecting with $(t, +\infty)$. -/
@[expose]
noncomputable def splitRight (I : BoxInterval) (t : ℝ) : BoxInterval :=
  ⟨match I.lower with | none => some t | some l => some (max l t), I.upper⟩

/-- Definitional expansion of `BoxInterval.splitRight`. -/
theorem splitRight_def (I : BoxInterval) (t : ℝ) :
    I.splitRight t =
      ⟨match I.lower with | none => some t | some l => some (max l t), I.upper⟩ := rfl

/-- Intersection of two extended-real half-open intervals. -/
@[expose]
noncomputable def inter (I J : BoxInterval) : BoxInterval where
  lower := match I.lower, J.lower with
    | none, l₂ => l₂ | l₁, none => l₁ | some l₁, some l₂ => some (max l₁ l₂)
  upper := match I.upper, J.upper with
    | none, u₂ => u₂ | u₁, none => u₁ | some u₁, some u₂ => some (min u₁ u₂)

/-- Definitional expansion of `BoxInterval.inter`. -/
theorem inter_def (I J : BoxInterval) :
    I.inter J =
      ⟨match I.lower, J.lower with
        | none, l₂ => l₂ | l₁, none => l₁ | some l₁, some l₂ => some (max l₁ l₂),
       match I.upper, J.upper with
        | none, u₂ => u₂ | u₁, none => u₁ | some u₁, some u₂ => some (min u₁ u₂)⟩ := rfl

/-- Left split on an interval with unbounded upper endpoint $(l, +\infty)$. -/
@[simp] theorem splitLeft_none_upper (l : Option ℝ) (t : ℝ) :
    (⟨l, none⟩ : BoxInterval).splitLeft t = ⟨l, some t⟩ := rfl

/-- Left split on an interval with finite upper endpoint $(l, u]$. -/
@[simp] theorem splitLeft_some_upper (l : Option ℝ) (u t : ℝ) :
    (⟨l, some u⟩ : BoxInterval).splitLeft t = ⟨l, some (min u t)⟩ := rfl

/-- Right split on an interval with unbounded lower endpoint $(-\infty, u]$. -/
@[simp] theorem splitRight_none_lower (u : Option ℝ) (t : ℝ) :
    (⟨none, u⟩ : BoxInterval).splitRight t = ⟨some t, u⟩ := rfl

/-- Right split on an interval with finite lower endpoint $(l, u]$. -/
@[simp] theorem splitRight_some_lower (l : ℝ) (u : Option ℝ) (t : ℝ) :
    (⟨some l, u⟩ : BoxInterval).splitRight t = ⟨some (max l t), u⟩ := rfl

/-- Left split of `BoxInterval.univ` at threshold `t`. -/
@[simp] theorem splitLeft_univ (t : ℝ) : univ.splitLeft t = ⟨none, some t⟩ := rfl

/-- Right split of `BoxInterval.univ` at threshold `t`. -/
@[simp] theorem splitRight_univ (t : ℝ) : univ.splitRight t = ⟨some t, none⟩ := rfl

/-- Lower bound of `(⟨none, u₁⟩ : BoxInterval).inter J` equals `J.lower`. -/
@[simp] theorem inter_lower_none_left (u₁ : Option ℝ) (J : BoxInterval) :
    ((⟨none, u₁⟩ : BoxInterval).inter J).lower = J.lower := rfl

/-- Lower bound of `I.inter ⟨none, u₂⟩` equals `I.lower`. -/
@[simp] theorem inter_lower_none_right (I : BoxInterval) (u₂ : Option ℝ) :
    (I.inter ⟨none, u₂⟩).lower = I.lower := by
  cases I with | mk l₁ u₁ => cases l₁ <;> rfl

/-- Lower bound of intersecting two finite-lower-endpoint intervals. -/
@[simp] theorem inter_lower_some_some (l₁ : ℝ) (u₁ : Option ℝ) (l₂ : ℝ) (u₂ : Option ℝ) :
    ((⟨some l₁, u₁⟩ : BoxInterval).inter ⟨some l₂, u₂⟩).lower = some (max l₁ l₂) := rfl

/-- Upper bound of `(⟨l₁, none⟩ : BoxInterval).inter J` equals `J.upper`. -/
@[simp] theorem inter_upper_none_left (l₁ : Option ℝ) (J : BoxInterval) :
    ((⟨l₁, none⟩ : BoxInterval).inter J).upper = J.upper := rfl

/-- Upper bound of `I.inter ⟨l₂, none⟩` equals `I.upper`. -/
@[simp] theorem inter_upper_none_right (I : BoxInterval) (l₂ : Option ℝ) :
    (I.inter ⟨l₂, none⟩).upper = I.upper := by
  cases I with | mk l₁ u₁ => cases u₁ <;> rfl

/-- Upper bound of intersecting two finite-upper-endpoint intervals. -/
@[simp] theorem inter_upper_some_some (l₁ : Option ℝ) (u₁ : ℝ) (l₂ : Option ℝ) (u₂ : ℝ) :
    ((⟨l₁, some u₁⟩ : BoxInterval).inter ⟨l₂, some u₂⟩).upper = some (min u₁ u₂) := rfl

/-- `BoxInterval.univ` is a left identity for `BoxInterval.inter`. -/
@[simp] theorem univ_inter (I : BoxInterval) : univ.inter I = I := by
  rw [univ_def]
  ext <;> simp

/-- `BoxInterval.univ` is a right identity for `BoxInterval.inter`. -/
@[simp] theorem inter_univ (I : BoxInterval) : I.inter univ = I := by
  rw [univ_def]
  ext <;> simp

/-- Set of real numbers belonging to the half-open box interval $(l, u]$. -/
@[expose]
def toSet (I : BoxInterval) : Set ℝ :=
  {x : ℝ | (match I.lower with | none => True | some l => l < x) ∧
           (match I.upper with | none => True | some u => x ≤ u)}

/-- Definitional expansion of `BoxInterval.toSet`. -/
theorem toSet_def (I : BoxInterval) :
    I.toSet = {x : ℝ | (match I.lower with | none => True | some l => l < x) ∧
                       (match I.upper with | none => True | some u => x ≤ u)} := rfl

/-- Membership characterization for `BoxInterval.toSet`. -/
@[simp] theorem mem_toSet_iff (I : BoxInterval) (x : ℝ) :
    x ∈ I.toSet ↔
      (match I.lower with | none => True | some l => l < x) ∧
      (match I.upper with | none => True | some u => x ≤ u) := Iff.rfl

/-- Set realization of $(-\infty, +\infty)$ is `Set.univ`. -/
@[simp] theorem toSet_none_none : (⟨none, none⟩ : BoxInterval).toSet = Set.univ := by ext x; simp

/-- Set realization of `BoxInterval.univ` is `Set.univ`. -/
@[simp] theorem toSet_univ : univ.toSet = Set.univ := by rw [univ_def, toSet_none_none]

/-- Set realization of $(-\infty, u]$ is `Set.Iic u`. -/
@[simp] theorem toSet_none_some (u : ℝ) : (⟨none, some u⟩ : BoxInterval).toSet = Iic u := by
  ext x; simp

/-- Set realization of $(l, +\infty)$ is `Set.Ioi l`. -/
@[simp] theorem toSet_some_none (l : ℝ) : (⟨some l, none⟩ : BoxInterval).toSet = Ioi l := by
  ext x; simp

/-- Set realization of $(l, u]$ is `Set.Ioc l u`. -/
@[simp] theorem toSet_some_some (l u : ℝ) : (⟨some l, some u⟩ : BoxInterval).toSet = Ioc l u := by
  ext x; simp

/-- Left split equals intersection with $(-\infty, t]$. -/
theorem toSet_splitLeft (I : BoxInterval) (t : ℝ) :
    (I.splitLeft t).toSet = I.toSet ∩ Iic t := by
  cases I with | mk l u => ext x; cases l <;> cases u <;> simp [le_min_iff]

/-- Right split equals intersection with $(t, +\infty)$. -/
theorem toSet_splitRight (I : BoxInterval) (t : ℝ) :
    (I.splitRight t).toSet = I.toSet ∩ Ioi t := by
  cases I with | mk l u => ext x; cases l <;> cases u <;> simp [max_lt_iff, and_comm]

/-- Intersection of intervals corresponds to set intersection. -/
theorem toSet_inter (I J : BoxInterval) :
    (I.inter J).toSet = I.toSet ∩ J.toSet := by
  cases I with
  | mk l₁ u₁ =>
    cases J with
    | mk l₂ u₂ =>
      ext x
      cases l₁ <;> cases l₂ <;> cases u₁ <;> cases u₂ <;>
        simp [max_lt_iff, le_min_iff, and_comm, and_left_comm, and_assoc]

/-- Extended CDF evaluation at an upper endpoint: $F(+\infty) = 1$,
and $F(u) = \mathrm{cdf}(\nu)(u)$ for finite $u \in \mathbb{R}$. -/
@[expose]
noncomputable def evalUpperCdf (ν : Measure ℝ) : Option ℝ → ℝ
  | none => 1 | some u => cdf ν u

/-- Definitional expansion of `BoxInterval.evalUpperCdf`. -/
theorem evalUpperCdf_def (ν : Measure ℝ) (u : Option ℝ) :
    evalUpperCdf ν u = match u with | none => 1 | some x => cdf ν x := by cases u <;> rfl

/-- Extended CDF evaluation at a lower endpoint: $F(-\infty) = 0$ and
$F(l) = \mathrm{cdf}(\nu)(l)$ for finite $l \in \mathbb{R}$. -/
@[expose]
noncomputable def evalLowerCdf (ν : Measure ℝ) : Option ℝ → ℝ
  | none => 0 | some l => cdf ν l

/-- Definitional expansion of `BoxInterval.evalLowerCdf`. -/
theorem evalLowerCdf_def (ν : Measure ℝ) (l : Option ℝ) :
    evalLowerCdf ν l = match l with | none => 0 | some x => cdf ν x := by cases l <;> rfl

/-- Upper CDF evaluation at $+\infty$ is `1`. -/
@[simp] theorem evalUpperCdf_none (ν : Measure ℝ) : evalUpperCdf ν none = 1 := rfl

/-- Upper CDF evaluation at finite `u` is `cdf ν u`. -/
@[simp] theorem evalUpperCdf_some (ν : Measure ℝ) (u : ℝ) : evalUpperCdf ν (some u) = cdf ν u := rfl

/-- Lower CDF evaluation at $-\infty$ is `0`. -/
@[simp] theorem evalLowerCdf_none (ν : Measure ℝ) : evalLowerCdf ν none = 0 := rfl

/-- Lower CDF evaluation at finite `l` is `cdf ν l`. -/
@[simp] theorem evalLowerCdf_some (ν : Measure ℝ) (l : ℝ) : evalLowerCdf ν (some l) = cdf ν l := rfl

/-- Whether the box interval has non-inverted bounds ($l \le u$ when both are finite). -/
@[expose]
def IsOrdered (I : BoxInterval) : Prop :=
  match I.lower, I.upper with | some l, some u => l ≤ u | _, _ => True

/-- Definitional expansion of `BoxInterval.IsOrdered`. -/
theorem isOrdered_def (I : BoxInterval) :
    I.IsOrdered = match I.lower, I.upper with
      | some l, some u => l ≤ u | _, _ => True := rfl

/-- Any interval with $-\infty$ lower endpoint is ordered. -/
@[simp] theorem isOrdered_none_left (u : Option ℝ) : (⟨none, u⟩ : BoxInterval).IsOrdered := by
  cases u <;> trivial

/-- Any interval with $+\infty$ upper endpoint is ordered. -/
@[simp] theorem isOrdered_none_right (l : ℝ) : (⟨some l, none⟩ : BoxInterval).IsOrdered := trivial

/-- Ordering characterization for an interval with finite endpoints `l` and `u`. -/
@[simp] theorem isOrdered_some_some (l u : ℝ) :
    (⟨some l, some u⟩ : BoxInterval).IsOrdered ↔ l ≤ u := Iff.rfl

/-- `BoxInterval.univ` is ordered. -/
@[simp] theorem isOrdered_univ : univ.IsOrdered := by
  rw [univ_def]
  exact isOrdered_none_left none

/-- Clamped CDF increment $F(u) - F(l)$ (equal to $0$ when the interval is empty, i.e., $u < l$). -/
@[expose]
noncomputable def cdfDiff (I : BoxInterval) (ν : Measure ℝ) : ℝ :=
  match I.lower, I.upper with
  | some l, some u => if l ≤ u then cdf ν u - cdf ν l else 0
  | _, _ => evalUpperCdf ν I.upper - evalLowerCdf ν I.lower

/-- Definitional expansion of `BoxInterval.cdfDiff`. -/
theorem cdfDiff_def (I : BoxInterval) (ν : Measure ℝ) :
    I.cdfDiff ν = match I.lower, I.upper with
      | some l, some u => if l ≤ u then cdf ν u - cdf ν l else 0
      | _, _ => evalUpperCdf ν I.upper - evalLowerCdf ν I.lower := rfl

/-- CDF increment of $(-\infty, +\infty)$ is `1`. -/
@[simp] theorem cdfDiff_none_none (ν : Measure ℝ) :
    (⟨none, none⟩ : BoxInterval).cdfDiff ν = 1 := by
  rw [cdfDiff_def]
  simp

/-- CDF increment of `BoxInterval.univ` is `1`. -/
@[simp] theorem cdfDiff_univ (ν : Measure ℝ) : univ.cdfDiff ν = 1 := by
  rw [univ_def, cdfDiff_none_none]

/-- CDF increment of $(-\infty, u]$ is `cdf ν u`. -/
@[simp] theorem cdfDiff_none_some (u : ℝ) (ν : Measure ℝ) :
    (⟨none, some u⟩ : BoxInterval).cdfDiff ν = cdf ν u := by
  rw [cdfDiff_def]
  simp

/-- CDF increment of $(l, +\infty)$ is `1 - cdf ν l`. -/
@[simp] theorem cdfDiff_some_none (l : ℝ) (ν : Measure ℝ) :
    (⟨some l, none⟩ : BoxInterval).cdfDiff ν = 1 - cdf ν l := by
  rw [cdfDiff_def]
  simp

/-- CDF increment of $(l, u]$ is `if l ≤ u then cdf ν u - cdf ν l else 0`. -/
@[simp] theorem cdfDiff_some_some (l u : ℝ) (ν : Measure ℝ) :
    (⟨some l, some u⟩ : BoxInterval).cdfDiff ν = if l ≤ u then cdf ν u - cdf ν l else 0 := rfl

/-- When the bounds are ordered ($l \le u$), `cdfDiff` simplifies directly to
$F(u) - F(l)$ without branching. -/
theorem cdfDiff_eq_sub_of_isOrdered {I : BoxInterval} (h : I.IsOrdered) (ν : Measure ℝ) :
    I.cdfDiff ν = evalUpperCdf ν I.upper - evalLowerCdf ν I.lower := by
  cases I with
  | mk l u =>
    cases l <;> cases u
    · simp
    · simp
    · simp
    · simp only [isOrdered_some_some] at h
      simp [h]

/-- Every `BoxInterval.toSet` is Borel measurable. -/
theorem measurableSet_toSet (I : BoxInterval) : MeasurableSet I.toSet := by
  cases I with
  | mk l u =>
    cases l <;> cases u
    · rw [toSet_none_none]; exact MeasurableSet.univ
    · rw [toSet_none_some]; exact measurableSet_Iic
    · rw [toSet_some_none]; exact measurableSet_Ioi
    · rw [toSet_some_some]; exact measurableSet_Ioc

/-- Exact CDF-difference formula: for every real probability measure $\nu$ and every extended
half-open box interval $I = (l, u]$, $\nu_{\mathbb{R}}(I) = F_\nu(u) - F_\nu(l)$ (and $0$ if
$u < l$). -/
theorem measureReal_eq_cdfDiff (I : BoxInterval) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ν.real I.toSet = I.cdfDiff ν := by
  cases I with
  | mk l u =>
    cases l with
    | none =>
      cases u with
      | none => rw [toSet_none_none, probReal_univ, cdfDiff_none_none]
      | some u => rw [toSet_none_some, ← cdf_eq_real, cdfDiff_none_some]
    | some l =>
      cases u with
      | none =>
        rw [toSet_some_none, cdfDiff_some_none, cdf_eq_real]
        have h1 : ν.real (Iic l) + ν.real (Ioi l) = 1 := by
          have hdisj : Disjoint (Iic l) (Ioi l) :=
            Set.disjoint_left.mpr fun _ h₁ h₂ ↦
              not_lt.mpr (Set.mem_Iic.mp h₁) (Set.mem_Ioi.mp h₂)
          have huniv : Iic l ∪ Ioi l = Set.univ := by
            ext x
            simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
            exact le_or_gt x l
          rw [measureReal_def, measureReal_def,
            ← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
            ← measure_union hdisj measurableSet_Ioi, huniv, ← measureReal_def, probReal_univ]
        exact eq_sub_of_add_eq' h1
      | some u =>
        rw [toSet_some_some, cdfDiff_some_some]
        split_ifs with hlu
        · rw [cdf_eq_real, cdf_eq_real]
          have h1 : ν.real (Iic l) + ν.real (Ioc l u) = ν.real (Iic u) := by
            have hdisj : Disjoint (Iic l) (Ioc l u) :=
              Set.disjoint_left.mpr fun _ h₁ h₂ ↦
                not_lt.mpr (Set.mem_Iic.mp h₁) (Set.mem_Ioc.mp h₂).1
            have hunion : Iic l ∪ Ioc l u = Iic u := by
              ext x
              simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
              exact ⟨fun h ↦ h.elim (fun hx ↦ le_trans hx hlu) And.right,
                fun hx ↦ (le_or_gt x l).imp_right fun hlx ↦ ⟨hlx, hx⟩⟩
            rw [measureReal_def, measureReal_def,
              ← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
              ← measure_union hdisj measurableSet_Ioc, hunion, ← measureReal_def]
          exact eq_sub_of_add_eq' h1
        · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hlu)), measureReal_empty]

end BoxInterval

/-! ### Axis-aligned boxes in $\mathbb{R}^D$ -/

/-- A $D$-dimensional axis-aligned rectangular tile $\mathcal{T}^D = \prod_{d=1}^D (l_d, u_d]$ in
$\mathbb{R}^D$. -/
@[ext]
structure AxisBox (D : ℕ) where
  /-- Coordinate intervals along each dimension $d \in \mathrm{Fin}\,D$. -/
  coord : Fin D → BoxInterval

namespace AxisBox

/-- The entire ambient space $\mathbb{R}^D$ viewed as a single axis-aligned box. -/
@[expose] def univ (D : ℕ) : AxisBox D := ⟨fun _ ↦ BoxInterval.univ⟩

/-- Definitional expansion of `AxisBox.univ`. -/
theorem univ_def (D : ℕ) : univ D = ⟨fun _ ↦ BoxInterval.univ⟩ := rfl

/-- Every coordinate of `AxisBox.univ D` is `BoxInterval.univ`. -/
@[simp] theorem coord_univ {D : ℕ} (d : Fin D) : (AxisBox.univ D).coord d = BoxInterval.univ := rfl

/-- Set realization $\mathcal{T}^D = \{x \in \mathbb{R}^D \mid \forall d,\, x_d \in I_d\}$. -/
@[expose]
def toSet {D : ℕ} (B : AxisBox D) : Set (Fin D → ℝ) :=
  Set.univ.pi fun d ↦ (B.coord d).toSet

/-- Definitional expansion of `AxisBox.toSet`. -/
theorem toSet_def {D : ℕ} (B : AxisBox D) :
    B.toSet = Set.univ.pi fun d ↦ (B.coord d).toSet := rfl

/-- Coordinatewise membership characterization for `AxisBox.toSet`. -/
theorem mem_toSet_iff {D : ℕ} (B : AxisBox D) (x : Fin D → ℝ) :
    x ∈ B.toSet ↔ ∀ d : Fin D, x d ∈ (B.coord d).toSet := by simp [toSet_def]

/-- Set realization of `AxisBox.univ D` is `Set.univ`. -/
@[simp] theorem toSet_univ (D : ℕ) : (AxisBox.univ D).toSet = Set.univ := by
  ext x; simp [mem_toSet_iff]

/-- Left half of a box split along coordinate $d$ at threshold $t$:
$B \cap \{x \mid x_d \le t\}$. -/
@[expose]
noncomputable def splitLeft {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) : AxisBox D :=
  ⟨Function.update B.coord d ((B.coord d).splitLeft t)⟩

/-- Definitional expansion of `AxisBox.splitLeft`. -/
theorem splitLeft_def {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) :
    B.splitLeft d t = ⟨Function.update B.coord d ((B.coord d).splitLeft t)⟩ := rfl

/-- Right half of a box split along coordinate $d$ at threshold $t$:
$B \cap \{x \mid t < x_d\}$. -/
@[expose]
noncomputable def splitRight {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) : AxisBox D :=
  ⟨Function.update B.coord d ((B.coord d).splitRight t)⟩

/-- Definitional expansion of `AxisBox.splitRight`. -/
theorem splitRight_def {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) :
    B.splitRight d t = ⟨Function.update B.coord d ((B.coord d).splitRight t)⟩ := rfl

/-- Coordinatewise intersection of two $D$-dimensional axis-aligned boxes. -/
@[expose]
noncomputable def inter {D : ℕ} (B₁ B₂ : AxisBox D) : AxisBox D :=
  ⟨fun d ↦ (B₁.coord d).inter (B₂.coord d)⟩

/-- Definitional expansion of `AxisBox.inter`. -/
theorem inter_def {D : ℕ} (B₁ B₂ : AxisBox D) :
    B₁.inter B₂ = ⟨fun d ↦ (B₁.coord d).inter (B₂.coord d)⟩ := rfl

/-- Splitting coordinate `d` of `B.splitLeft d t` equals `(B.coord d).splitLeft t`. -/
@[simp] theorem coord_splitLeft_self {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) :
    (B.splitLeft d t).coord d = (B.coord d).splitLeft t := by
  simp only [splitLeft_def, Function.update_self]

/-- Non-split coordinates `i ≠ d` are unchanged by `AxisBox.splitLeft`. -/
@[simp] theorem coord_splitLeft_of_ne {D : ℕ} (B : AxisBox D) {d i : Fin D} (h : i ≠ d) (t : ℝ) :
    (B.splitLeft d t).coord i = B.coord i := by
  simp only [splitLeft_def, Function.update_of_ne h]

/-- Splitting coordinate `d` of `B.splitRight d t` equals `(B.coord d).splitRight t`. -/
@[simp] theorem coord_splitRight_self {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) :
    (B.splitRight d t).coord d = (B.coord d).splitRight t := by
  simp only [splitRight_def, Function.update_self]

/-- Non-split coordinates `i ≠ d` are unchanged by `AxisBox.splitRight`. -/
@[simp] theorem coord_splitRight_of_ne {D : ℕ} (B : AxisBox D) {d i : Fin D} (h : i ≠ d) (t : ℝ) :
    (B.splitRight d t).coord i = B.coord i := by
  simp only [splitRight_def, Function.update_of_ne h]

/-- Coordinate `d` of `B₁.inter B₂` is the interval intersection
`(B₁.coord d).inter (B₂.coord d)`. -/
@[simp] theorem coord_inter {D : ℕ} (B₁ B₂ : AxisBox D) (d : Fin D) :
    (B₁.inter B₂).coord d = (B₁.coord d).inter (B₂.coord d) := rfl

/-- `AxisBox.univ D` is a left identity for `AxisBox.inter`. -/
@[simp] theorem univ_inter {D : ℕ} (B : AxisBox D) : (AxisBox.univ D).inter B = B := by
  refine AxisBox.ext (funext fun d ↦ ?_)
  rw [coord_inter, coord_univ, BoxInterval.univ_inter]

/-- `AxisBox.univ D` is a right identity for `AxisBox.inter`. -/
@[simp] theorem inter_univ {D : ℕ} (B : AxisBox D) : B.inter (AxisBox.univ D) = B := by
  refine AxisBox.ext (funext fun d ↦ ?_)
  rw [coord_inter, coord_univ, BoxInterval.inter_univ]

/-- Left axis-aligned box split intersects with $\{x \in \mathbb{R}^D \mid x_d \le t\}$. -/
theorem toSet_splitLeft {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) :
    (B.splitLeft d t).toSet = B.toSet ∩ {x : Fin D → ℝ | x d ≤ t} := by
  have hfn : (fun i ↦ ((B.splitLeft d t).coord i).toSet) =
      Function.update (fun i ↦ (B.coord i).toSet) d ((B.coord d).toSet ∩ Iic t) := by
    funext i
    by_cases hi : i = d
    · subst hi; simp [BoxInterval.toSet_splitLeft]
    · simp [hi]
  rw [toSet_def, hfn, set_pi_update_inter_eq]
  rfl

/-- Right axis-aligned box split intersects with $\{x \in \mathbb{R}^D \mid t < x_d\}$. -/
theorem toSet_splitRight {D : ℕ} (B : AxisBox D) (d : Fin D) (t : ℝ) :
    (B.splitRight d t).toSet = B.toSet ∩ {x : Fin D → ℝ | t < x d} := by
  have hfn : (fun i ↦ ((B.splitRight d t).coord i).toSet) =
      Function.update (fun i ↦ (B.coord i).toSet) d ((B.coord d).toSet ∩ Ioi t) := by
    funext i
    by_cases hi : i = d
    · subst hi; simp [BoxInterval.toSet_splitRight]
    · simp [hi]
  rw [toSet_def, hfn, set_pi_update_inter_eq]
  rfl

/-- Intersection of axis-aligned boxes corresponds to set intersection. -/
theorem toSet_inter {D : ℕ} (B₁ B₂ : AxisBox D) :
    (B₁.inter B₂).toSet = B₁.toSet ∩ B₂.toSet := by
  ext x
  simp only [mem_toSet_iff, coord_inter, BoxInterval.toSet_inter, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩, fun ⟨h₁, h₂⟩ d ↦ ⟨h₁ d, h₂ d⟩⟩

/-- Every axis-aligned box is Borel measurable in $\mathbb{R}^D$. -/
theorem measurableSet_toSet {D : ℕ} (B : AxisBox D) : MeasurableSet B.toSet := by
  rw [toSet_def]
  exact MeasurableSet.univ_pi fun d ↦ (B.coord d).measurableSet_toSet

/-- Closed-form probability of an axis-aligned box under an independent product measure
$\mu = \bigotimes_{d=1}^D \nu_d$:
$\mu_{\mathbb{R}}(B) = \prod_{d=1}^D (F_d(u_d) - F_d(l_d))$. -/
theorem measureReal_pi_eq_prod_cdfDiff {D : ℕ} (B : AxisBox D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    (Measure.pi ν).real B.toSet = ∏ d : Fin D, (B.coord d).cdfDiff (ν d) := by
  rw [measureReal_def, toSet_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← measureReal_def, BoxInterval.measureReal_eq_cdfDiff]

end AxisBox

end MeasureTheory
