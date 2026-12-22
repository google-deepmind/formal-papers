module

public import PaperLib.Topology.FixedPoint.AlmostContraction

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kannan, Ćirić–Reich–Rus, and Chatterjea Contractions

Kannan, Ćirić–Reich–Rus, and Chatterjea generalized contractions on pseudometric and complete
metric spaces, their embeddings into `IsUniqueAlmostContraction`, quantitative Picard iterate
error bounds, discontinuous separating witnesses, and critical threshold $a = 1/2$ counterexamples.

## Main declarations

- `IsKannanContraction`, `IsKannanContraction.fixedPoint`, `kannanDiscontinuousMap`,
  `kannanThresholdSet`, `kannanThresholdMap`: Kannan's fixed-point theorem, orbit error bounds,
  discontinuous witness, and nonempty complete threshold counterexample at $a = 1/2$.
- `IsCiricReichRusContraction`, `IsCiricReichRusContraction.fixedPoint`, `crrDiscontinuousMap`:
  Ćirić–Reich–Rus fixed-point theorem, Banach/Kannan hierarchy bridges, and separating witness.
- `IsChatterjeaContraction`, `IsChatterjeaContraction.fixedPoint`, `chatterjeaDiscontinuousMap`:
  Chatterjea's fixed-point theorem, small-constant bridges, and separating witness.

## References

* Vasile Berinde, Mădălina Păcurar, *Recent developments in the fixed point theory of enriched
  contractive mappings. A survey*, arXiv:2404.04928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section KannanContraction

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Kannan contraction* with parameter
$a \in [0, 1/2)$ if $d(Tx, Ty) \le a \bigl(d(x, Tx) + d(y, Ty)\bigr)$ for all $x, y \in X$. -/
def IsKannanContraction {X : Type*} [PseudoMetricSpace X] (a : ℝ) (T : X → X) : Prop :=
  0 ≤ a ∧ a < 1 / 2 ∧ ∀ x y, dist (T x) (T y) ≤ a * (dist x (T x) + dist y (T y))

/-- Unfolding characterization of `IsKannanContraction a T`. -/
@[grind =]
lemma isKannanContraction_iff {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X} :
    IsKannanContraction a T ↔
      0 ≤ a ∧ a < 1 / 2 ∧ ∀ x y, dist (T x) (T y) ≤ a * (dist x (T x) + dist y (T y)) :=
  Iff.rfl

namespace IsKannanContraction

/-- Every Kannan contraction with parameter $a$ is a Berinde almost contraction with
$(\delta, L) = \bigl(\frac{a}{1 - a}, \frac{2a}{1 - a}\bigr)$. -/
theorem isAlmostContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X}
    (h : IsKannanContraction a T) : IsAlmostContraction (a / (1 - a)) (2 * a / (1 - a)) T := by
  have h1a : 0 < 1 - a := by linarith [h.2.1]
  rw [isAlmostContraction_iff]
  refine ⟨div_nonneg h.1 h1a.le, (div_lt_one h1a).mpr (by linarith [h.2.1]),
    div_nonneg (by linarith [h.1]) h1a.le, fun x y ↦ ?_⟩
  have htx : dist x (T x) ≤ dist x y + dist y (T x) := dist_triangle x y (T x)
  have hty : dist y (T y) ≤ dist y (T x) + dist (T x) (T y) := dist_triangle y (T x) (T y)
  rw [show a / (1 - a) * dist x y + 2 * a / (1 - a) * dist y (T x) =
    (a * dist x y + 2 * a * dist y (T x)) / (1 - a) by ring, le_div_iff₀ h1a]
  nlinarith [h.2.2 x y, h.1]

/-- Every Kannan contraction satisfies `IsUniqueAlmostContraction` with
$\delta = \delta' = \frac{a}{1 - a}$ and $L = L' = \frac{2a}{1 - a}$. -/
theorem isUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X}
    (h : IsKannanContraction a T) :
    IsUniqueAlmostContraction (a / (1 - a)) (2 * a / (1 - a)) (a / (1 - a))
      (2 * a / (1 - a)) T := by
  have h1a : 0 < 1 - a := by linarith [h.2.1]
  rw [isUniqueAlmostContraction_iff_isAlmostContraction]
  refine ⟨h.isAlmostContraction, div_nonneg h.1 h1a.le,
    (div_lt_one h1a).mpr (by linarith [h.2.1]), div_nonneg (by linarith [h.1]) h1a.le,
    fun x y ↦ ?_⟩
  have hty : dist y (T y) ≤ dist x y + dist x (T x) + dist (T x) (T y) := by
    simpa only [dist_comm y x] using dist_triangle4 y x (T x) (T y)
  rw [show a / (1 - a) * dist x y + 2 * a / (1 - a) * dist x (T x) =
    (a * dist x y + 2 * a * dist x (T x)) / (1 - a) by ring, le_div_iff₀ h1a]
  nlinarith [h.2.2 x y, h.1]

/-- Graphic step-contraction inequality $d(Tx, T(Tx)) \le \frac{a}{1 - a} d(x, Tx)$. -/
theorem step_dist_le {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X}
    (h : IsKannanContraction a T) (x : X) : dist (T x) (T (T x)) ≤ a / (1 - a) * dist x (T x) :=
  h.isAlmostContraction.step_dist_le x

/-- Every Picard orbit of a Kannan contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X}
    (h : IsKannanContraction a T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  h.isAlmostContraction.cauchySeq_iterate x₀

variable {X : Type*} [MetricSpace X] {a : ℝ} {T : X → X}

/-- Quasi-contractive estimate $d(Tx, p) \le \frac{a}{1 - a} d(x, p)$ around a fixed point $p$. -/
theorem dist_apply_le_of_isFixedPt (h : IsKannanContraction a T) {p : X} (hp : IsFixedPt T p)
    (x : X) : dist (T x) p ≤ a / (1 - a) * dist x p :=
  h.isUniqueAlmostContraction.dist_apply_le_of_isFixedPt hp x

/-- At most one fixed point exists for a Kannan contraction. -/
theorem eq_of_isFixedPt (h : IsKannanContraction a T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q :=
  h.isUniqueAlmostContraction.eq_of_isFixedPt hp hq

variable [CompleteSpace X] [Nonempty X]

/-- Kannan's fixed-point theorem: every Kannan contraction on a nonempty complete metric space
admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsKannanContraction a T) : ∃! p : X, IsFixedPt T p :=
  h.isUniqueAlmostContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Kannan contraction on a complete metric space. -/
noncomputable def fixedPoint (h : IsKannanContraction a T) : X :=
  h.isUniqueAlmostContraction.fixedPoint

/-- Explicit definition of `IsKannanContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsKannanContraction a T) :
    h.fixedPoint = h.isUniqueAlmostContraction.fixedPoint :=
  rfl

/-- `IsKannanContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsKannanContraction a T) : IsFixedPt T h.fixedPoint :=
  h.isUniqueAlmostContraction.isFixedPt_fixedPoint

/-- Uniqueness characterization of `IsKannanContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsKannanContraction a T) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint :=
  h.isUniqueAlmostContraction.eq_fixedPoint_of_isFixedPt hq

/-- The fixed-point set of a Kannan contraction is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsKannanContraction a T) : fixedPoints T = {h.fixedPoint} :=
  h.isUniqueAlmostContraction.fixedPoints_eq_singleton

/-- Every Picard orbit of a Kannan contraction converges to `IsKannanContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsKannanContraction a T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.isUniqueAlmostContraction.tendsto_iterate x₀

/-- Geometric convergence rate $d(T^{[n]}(x_0), p) \le \bigl(\frac{a}{1 - a}\bigr)^n d(x_0, p)$. -/
theorem dist_iterate_le_pow_mul (h : IsKannanContraction a T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ (a / (1 - a)) ^ n * dist x₀ h.fixedPoint :=
  h.isUniqueAlmostContraction.dist_iterate_le_pow_mul x₀ n

/-- A priori error bound for a Kannan contraction. -/
theorem apriori_dist_iterate_le (h : IsKannanContraction a T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ (a / (1 - a)) ^ n / (1 - a / (1 - a)) * dist x₀ (T x₀) :=
  h.isUniqueAlmostContraction.apriori_dist_iterate_le x₀ n

/-- Subtractive $(n, i)$-step error bound for a Kannan contraction ($i \le n$). -/
theorem dist_iterate_le_of_le (h : IsKannanContraction a T) (x₀ : X) {n i : ℕ} (hi : i ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      (a / (1 - a)) ^ i / (1 - a / (1 - a)) * dist (T^[n - i + 1] x₀) (T^[n - i] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_le_of_le x₀ hi

/-- A posteriori error bound for a Kannan contraction ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le (h : IsKannanContraction a T) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      (a / (1 - a)) / (1 - a / (1 - a)) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.aposteriori_dist_iterate_le x₀ hn

/-- Additive $(n, i)$-step error bound for a Kannan contraction ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le (h : IsKannanContraction a T) (x₀ : X) {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ) :
    dist (T^[n + i - 1] x₀) h.fixedPoint ≤
      (a / (1 - a)) ^ i / (1 - a / (1 - a)) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_add_sub_one_le x₀ hn i

end IsKannanContraction

/-- Discontinuous Kannan contraction $T : \mathbb{R} \to \mathbb{R}$ defined by $T(x) = 0$ for
$x \le 2$ and $T(x) = -1/2$ for $x > 2$. -/
noncomputable def kannanDiscontinuousMap (x : ℝ) : ℝ := if x ≤ 2 then 0 else -1 / 2

/-- Explicit unfolding formula for `kannanDiscontinuousMap`. -/
lemma kannanDiscontinuousMap_def :
    kannanDiscontinuousMap = fun x : ℝ ↦ if x ≤ 2 then 0 else -1 / 2 :=
  rfl

/-- Evaluation formula for `kannanDiscontinuousMap x`. -/
@[simp, grind =]
lemma kannanDiscontinuousMap_apply (x : ℝ) :
    kannanDiscontinuousMap x = if x ≤ 2 then 0 else -1 / 2 :=
  rfl

/-- `kannanDiscontinuousMap` is a Kannan contraction with constant $a = 1/4$. -/
theorem isKannanContraction_kannanDiscontinuousMap :
    IsKannanContraction (1 / 4) kannanDiscontinuousMap := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, kannanDiscontinuousMap_apply]
  split_ifs with hx hy hy
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_of_pos (by linarith : 0 < y - -1 / 2)]; norm_num; linarith [abs_nonneg x]
  · rw [abs_of_pos (by linarith : 0 < x - -1 / 2)]; norm_num; linarith [abs_nonneg y]
  · rw [sub_self, abs_zero]; positivity

/-- `kannanDiscontinuousMap` satisfies the unique $(1/3, 2/3, 1/3, 2/3)$-almost contraction
condition on $\mathbb{R}$. -/
theorem isUniqueAlmostContraction_kannanDiscontinuousMap :
    IsUniqueAlmostContraction (1 / 3) (2 / 3) (1 / 3) (2 / 3) kannanDiscontinuousMap := by
  convert isKannanContraction_kannanDiscontinuousMap.isUniqueAlmostContraction using 1 <;> norm_num

/-- `kannanDiscontinuousMap` is not continuous on $\mathbb{R}$. -/
theorem not_continuous_kannanDiscontinuousMap : ¬ Continuous kannanDiscontinuousMap :=
  not_continuous_of_right_seq_eq (x₀ := 2) (y := -1 / 2)
    (fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [kannanDiscontinuousMap_apply]; split_ifs <;> [linarith; rfl])
    (by norm_num [kannanDiscontinuousMap_apply])

/-- `kannanDiscontinuousMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_kannanDiscontinuousMap (K : ℝ≥0) :
    ¬ ContractingWith K kannanDiscontinuousMap :=
  fun hK ↦ not_continuous_kannanDiscontinuousMap hK.2.continuous

/-- Non-vacuity witness: discontinuous Kannan contraction on a `Nontrivial` complete space. -/
theorem exists_nontrivial_isKannanContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        @IsKannanContraction X m.toPseudoMetricSpace (1 / 4) T :=
  ⟨ℝ, inferInstance, kannanDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_kannanDiscontinuousMap, isKannanContraction_kannanDiscontinuousMap⟩

/-- Non-vacuity witness for `IsUniqueAlmostContraction` by a discontinuous map on a `Nontrivial`
complete metric space. -/
theorem exists_nontrivial_isUniqueAlmostContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        @IsUniqueAlmostContraction X m.toPseudoMetricSpace (1 / 3) (2 / 3) (1 / 3) (2 / 3) T :=
  ⟨ℝ, inferInstance, kannanDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_kannanDiscontinuousMap, isUniqueAlmostContraction_kannanDiscontinuousMap⟩

/-- At the critical threshold $a = 1/2$, the reflection $T(x) = 1 - x$ on $\mathbb{R}$ satisfies
$d(Tx, Ty) \le \frac{1}{2}\bigl(d(x, Tx) + d(y, Ty)\bigr)$ for all $x, y \in \mathbb{R}$. -/
theorem dist_one_sub_le_half_add (x y : ℝ) :
    dist (1 - x) (1 - y) ≤ (1 / 2) * (dist x (1 - x) + dist y (1 - y)) := by
  simp only [Real.dist_eq]
  have heq : (1 - x) - (1 - y) = (1 / 2) * ((y - (1 - y)) - (x - (1 - x))) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_sub_le (y - (1 - y)) 0 (x - (1 - x))
  rw [sub_zero, zero_sub, abs_neg] at htri; linarith

/-- The reflection $T(x) = 1 - x$ on $\mathbb{R}$ is not a Kannan contraction for any $a$. -/
theorem not_isKannanContraction_one_sub (a : ℝ) :
    ¬ IsKannanContraction a (fun x : ℝ ↦ 1 - x) := by
  intro h; have hle := h.2.2 0 (1 / 2)
  simp only [Real.dist_eq] at hle; norm_num at hle; linarith [h.2.1]

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsKannanContraction` for
every parameter $a \in \mathbb{R}$. -/
theorem exists_not_isKannanContraction :
    ∃ T : ℝ → ℝ, ∀ a, ¬ IsKannanContraction a T :=
  ⟨fun x ↦ 1 - x, not_isKannanContraction_one_sub⟩

/-- For $T(x) = 1 - x$ (satisfying Kannan's inequality at $a = 1/2$), Picard iterates starting at
$0$ oscillate and do not converge in $\mathbb{R}$. -/
theorem not_exists_tendsto_iterate_one_sub_zero :
    ¬ ∃ p : ℝ, Tendsto (fun n ↦ ((fun x : ℝ ↦ 1 - x)^[n]) 0) atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  have heven : ∀ k : ℕ, ((fun x : ℝ ↦ 1 - x)^[2 * k]) (0 : ℝ) = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      have hidx : 2 * (m + 1) = 2 + 2 * m := by ring
      rw [hidx, iterate_add_apply, ih]; norm_num
  have hodd : ∀ k : ℕ, ((fun x : ℝ ↦ 1 - x)^[2 * k + 1]) (0 : ℝ) = 1 := fun k ↦ by
    rw [iterate_succ_apply', heven k]; norm_num
  have hp1 : Tendsto (fun n ↦ ((fun x : ℝ ↦ 1 - x)^[n + 1]) 0) atTop (𝓝 p) :=
    (tendsto_add_atTop_iff_nat 1).mpr hp
  have hmul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  have hsub0 : Tendsto (fun k : ℕ ↦ ((fun x : ℝ ↦ 1 - x)^[2 * k]) (0 : ℝ)) atTop (𝓝 p) :=
    hp.comp hmul
  have hsub1 : Tendsto (fun k : ℕ ↦ ((fun x : ℝ ↦ 1 - x)^[2 * k + 1]) (0 : ℝ)) atTop (𝓝 p) :=
    hp1.comp hmul
  simp only [heven, hodd] at hsub0 hsub1
  linarith [tendsto_nhds_unique hsub0 tendsto_const_nhds,
    tendsto_nhds_unique hsub1 tendsto_const_nhds]

/-- Complete two-point subspace $\{-1, 1\} \subseteq \mathbb{R}$ for the fixed-point-free
threshold counterexample at $a = 1/2$. -/
def kannanThresholdSet : Set ℝ := {-1, 1}

/-- Explicit definition of `kannanThresholdSet`. -/
lemma kannanThresholdSet_def : kannanThresholdSet = ({-1, 1} : Set ℝ) := rfl

/-- Membership characterization for `kannanThresholdSet = {-1, 1}`. -/
@[simp, grind =]
lemma mem_kannanThresholdSet_iff {x : ℝ} : x ∈ kannanThresholdSet ↔ x = -1 ∨ x = 1 := by
  simp [kannanThresholdSet_def]

/-- `kannanThresholdSet` is closed in $\mathbb{R}$. -/
theorem isClosed_kannanThresholdSet : IsClosed kannanThresholdSet := by
  rw [kannanThresholdSet_def]
  exact isClosed_singleton.union isClosed_singleton

namespace Topology

/-- `kannanThresholdSet` contains two distinct points $-1$ and $1$. -/
instance instNontrivialKannanThresholdSet : Nontrivial kannanThresholdSet :=
  ⟨⟨-1, by simp⟩, ⟨1, by simp⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩

/-- `kannanThresholdSet` is a complete metric subspace of $\mathbb{R}$. -/
instance instCompleteSpaceKannanThresholdSet : CompleteSpace kannanThresholdSet :=
  isClosed_kannanThresholdSet.completeSpace_coe

end Topology

/-- Antipodal swap $x \mapsto -x$ on `kannanThresholdSet`. -/
def kannanThresholdMap (x : kannanThresholdSet) : kannanThresholdSet :=
  ⟨-x.val, by
    have hx : x.val = -1 ∨ x.val = 1 := mem_kannanThresholdSet_iff.mp x.property
    rcases hx with h | h <;> simp [h]⟩

/-- Underlying real value of `kannanThresholdMap x`. -/
@[simp, grind =]
lemma coe_kannanThresholdMap (x : kannanThresholdSet) : (kannanThresholdMap x : ℝ) = -x.val := rfl

/-- On `kannanThresholdSet`, `kannanThresholdMap` satisfies Kannan's inequality with $a = 1/2$. -/
theorem dist_kannanThresholdMap_le_half (x y : kannanThresholdSet) :
    dist (kannanThresholdMap x) (kannanThresholdMap y) ≤
      (1 / 2) * (dist x (kannanThresholdMap x) + dist y (kannanThresholdMap y)) := by
  rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
  simp only [Subtype.dist_eq, coe_kannanThresholdMap, Real.dist_eq]
  rcases mem_kannanThresholdSet_iff.mp hxv with rfl | rfl <;>
    rcases mem_kannanThresholdSet_iff.mp hyv with rfl | rfl <;> norm_num

/-- `kannanThresholdMap` has no fixed points, showing sharpness of $a < 1/2$ in Kannan's theorem. -/
theorem fixedPoints_kannanThresholdMap_eq_empty : fixedPoints kannanThresholdMap = ∅ := by
  ext ⟨xv, hxv⟩
  simp only [mem_fixedPoints, IsFixedPt, Subtype.ext_iff, coe_kannanThresholdMap,
    mem_empty_iff_false, iff_false]
  rcases mem_kannanThresholdSet_iff.mp hxv with rfl | rfl <;> norm_num

/-- Sharpness of $a < 1/2$ in Kannan's fixed-point theorem: there exists a `Nontrivial` complete
metric space and a fixed-point-free self-map satisfying Kannan's inequality with $a = 1/2$. -/
theorem exists_nontrivial_complete_kannan_half_fixedPt_free :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        (∀ x y, m.dist (T x) (T y) ≤ (1 / 2) * (m.dist x (T x) + m.dist y (T y))) ∧
        fixedPoints T = ∅ :=
  ⟨kannanThresholdSet, inferInstance, kannanThresholdMap, inferInstance, inferInstance,
    dist_kannanThresholdMap_le_half, fixedPoints_kannanThresholdMap_eq_empty⟩

end KannanContraction

section CiricReichRusContraction

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Ćirić–Reich–Rus contraction* with
parameters $a, b \ge 0$ satisfying $a + 2b < 1$ if
$d(Tx, Ty) \le a \, d(x, y) + b \bigl(d(x, Tx) + d(y, Ty)\bigr)$ for all $x, y \in X$. -/
def IsCiricReichRusContraction {X : Type*} [PseudoMetricSpace X] (a b : ℝ) (T : X → X) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + 2 * b < 1 ∧
    ∀ x y, dist (T x) (T y) ≤ a * dist x y + b * (dist x (T x) + dist y (T y))

/-- Unfolding characterization of `IsCiricReichRusContraction a b T`. -/
@[grind =]
lemma isCiricReichRusContraction_iff {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X} :
    IsCiricReichRusContraction a b T ↔
      0 ≤ a ∧ 0 ≤ b ∧ a + 2 * b < 1 ∧
        ∀ x y, dist (T x) (T y) ≤ a * dist x y + b * (dist x (T x) + dist y (T y)) :=
  Iff.rfl

/-- At $b = 0$, `IsCiricReichRusContraction` reduces to the Banach contraction condition. -/
theorem isCiricReichRusContraction_zero_right_iff {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {T : X → X} :
    IsCiricReichRusContraction a 0 T ↔
      0 ≤ a ∧ a < 1 ∧ ∀ x y, dist (T x) (T y) ≤ a * dist x y := by
  simp [isCiricReichRusContraction_iff]

/-- Every Banach `ContractingWith` map is a Ćirić–Reich–Rus contraction with $(K, 0)$. -/
theorem _root_.ContractingWith.isCiricReichRusContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsCiricReichRusContraction K 0 T :=
  isCiricReichRusContraction_zero_right_iff.mpr
    ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hT.1, hT.dist_le_mul⟩

/-- At $a = 0$, `IsCiricReichRusContraction` is equivalent to `IsKannanContraction`. -/
theorem isCiricReichRusContraction_zero_left_iff {X : Type*} [PseudoMetricSpace X] {b : ℝ}
    {T : X → X} : IsCiricReichRusContraction 0 b T ↔ IsKannanContraction b T := by
  rw [isCiricReichRusContraction_iff, isKannanContraction_iff]
  exact ⟨fun ⟨_, hb0, hlt, hT⟩ ↦ ⟨hb0, by linarith, fun x y ↦ by simpa using hT x y⟩,
    fun ⟨hb0, hb1, hT⟩ ↦ ⟨le_rfl, hb0, by linarith, fun x y ↦ by simpa using hT x y⟩⟩

/-- Every Kannan contraction with parameter $b$ is a Ćirić–Reich–Rus contraction with $(0, b)$. -/
theorem IsKannanContraction.isCiricReichRusContraction {X : Type*} [PseudoMetricSpace X] {b : ℝ}
    {T : X → X} (hT : IsKannanContraction b T) : IsCiricReichRusContraction 0 b T :=
  isCiricReichRusContraction_zero_left_iff.mpr hT

namespace IsCiricReichRusContraction

/-- Every Ćirić–Reich–Rus contraction with $(a, b)$ is a Berinde almost contraction with
$(\delta, L) = \bigl(\frac{a + b}{1 - b}, \frac{2b}{1 - b}\bigr)$. -/
theorem isAlmostContraction {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (h : IsCiricReichRusContraction a b T) :
    IsAlmostContraction ((a + b) / (1 - b)) (2 * b / (1 - b)) T := by
  have h1b : 0 < 1 - b := by linarith [h.1, h.2.2.1]
  rw [isAlmostContraction_iff]
  refine ⟨div_nonneg (add_nonneg h.1 h.2.1) h1b.le, (div_lt_one h1b).mpr (by linarith [h.2.2.1]),
    div_nonneg (by linarith [h.2.1]) h1b.le, fun x y ↦ ?_⟩
  have htx : dist x (T x) ≤ dist x y + dist y (T x) := dist_triangle x y (T x)
  have hty : dist y (T y) ≤ dist y (T x) + dist (T x) (T y) := dist_triangle y (T x) (T y)
  rw [show (a + b) / (1 - b) * dist x y + 2 * b / (1 - b) * dist y (T x) =
    ((a + b) * dist x y + 2 * b * dist y (T x)) / (1 - b) by ring, le_div_iff₀ h1b]
  nlinarith [h.2.2.2 x y, h.2.1]

/-- Every Ćirić–Reich–Rus contraction satisfies `IsUniqueAlmostContraction` with
$\delta = \delta' = \frac{a + b}{1 - b}$ and $L = L' = \frac{2b}{1 - b}$. -/
theorem isUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (h : IsCiricReichRusContraction a b T) :
    IsUniqueAlmostContraction ((a + b) / (1 - b)) (2 * b / (1 - b)) ((a + b) / (1 - b))
      (2 * b / (1 - b)) T := by
  have h1b : 0 < 1 - b := by linarith [h.1, h.2.2.1]
  rw [isUniqueAlmostContraction_iff_isAlmostContraction]
  refine ⟨h.isAlmostContraction, div_nonneg (add_nonneg h.1 h.2.1) h1b.le,
    (div_lt_one h1b).mpr (by linarith [h.2.2.1]), div_nonneg (by linarith [h.2.1]) h1b.le,
    fun x y ↦ ?_⟩
  have hty : dist y (T y) ≤ dist x y + dist x (T x) + dist (T x) (T y) := by
    simpa only [dist_comm y x] using dist_triangle4 y x (T x) (T y)
  rw [show (a + b) / (1 - b) * dist x y + 2 * b / (1 - b) * dist x (T x) =
    ((a + b) * dist x y + 2 * b * dist x (T x)) / (1 - b) by ring, le_div_iff₀ h1b]
  nlinarith [h.2.2.2 x y, h.2.1]

/-- Graphic step-contraction inequality $d(Tx, T(Tx)) \le \frac{a + b}{1 - b} d(x, Tx)$. -/
theorem step_dist_le {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (h : IsCiricReichRusContraction a b T) (x : X) :
    dist (T x) (T (T x)) ≤ (a + b) / (1 - b) * dist x (T x) :=
  h.isAlmostContraction.step_dist_le x

/-- Every Picard orbit of a Ćirić–Reich–Rus contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (h : IsCiricReichRusContraction a b T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  h.isAlmostContraction.cauchySeq_iterate x₀

variable {X : Type*} [MetricSpace X] {a b : ℝ} {T : X → X}

/-- At most one fixed point exists for a Ćirić–Reich–Rus contraction. -/
theorem eq_of_isFixedPt (h : IsCiricReichRusContraction a b T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q :=
  h.isUniqueAlmostContraction.eq_of_isFixedPt hp hq

variable [CompleteSpace X] [Nonempty X]

/-- Ćirić–Reich–Rus fixed-point theorem: every Ćirić–Reich–Rus contraction on a nonempty complete
metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsCiricReichRusContraction a b T) : ∃! p : X, IsFixedPt T p :=
  h.isUniqueAlmostContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Ćirić–Reich–Rus contraction on a complete space. -/
noncomputable def fixedPoint (h : IsCiricReichRusContraction a b T) : X :=
  h.isUniqueAlmostContraction.fixedPoint

/-- Explicit definition of `IsCiricReichRusContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsCiricReichRusContraction a b T) :
    h.fixedPoint = h.isUniqueAlmostContraction.fixedPoint :=
  rfl

/-- `IsCiricReichRusContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsCiricReichRusContraction a b T) : IsFixedPt T h.fixedPoint :=
  h.isUniqueAlmostContraction.isFixedPt_fixedPoint

/-- Uniqueness characterization of `IsCiricReichRusContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsCiricReichRusContraction a b T) {q : X}
    (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.isUniqueAlmostContraction.eq_fixedPoint_of_isFixedPt hq

/-- The fixed-point set of a Ćirić–Reich–Rus contraction is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsCiricReichRusContraction a b T) :
    fixedPoints T = {h.fixedPoint} :=
  h.isUniqueAlmostContraction.fixedPoints_eq_singleton

/-- Every Picard orbit of a Ćirić–Reich–Rus contraction converges to
`IsCiricReichRusContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsCiricReichRusContraction a b T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.isUniqueAlmostContraction.tendsto_iterate x₀

/-- Geometric convergence rate
$d(T^{[n]}(x_0), p) \le \bigl(\frac{a + b}{1 - b}\bigr)^n d(x_0, p)$. -/
theorem dist_iterate_le_pow_mul (h : IsCiricReichRusContraction a b T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ ((a + b) / (1 - b)) ^ n * dist x₀ h.fixedPoint :=
  h.isUniqueAlmostContraction.dist_iterate_le_pow_mul x₀ n

/-- A priori error bound for a Ćirić–Reich–Rus contraction. -/
theorem apriori_dist_iterate_le (h : IsCiricReichRusContraction a b T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤
      ((a + b) / (1 - b)) ^ n / (1 - (a + b) / (1 - b)) * dist x₀ (T x₀) :=
  h.isUniqueAlmostContraction.apriori_dist_iterate_le x₀ n

/-- Subtractive $(n, i)$-step error bound for a Ćirić–Reich–Rus contraction ($i \le n$). -/
theorem dist_iterate_le_of_le (h : IsCiricReichRusContraction a b T) (x₀ : X) {n i : ℕ}
    (hi : i ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      ((a + b) / (1 - b)) ^ i / (1 - (a + b) / (1 - b)) *
        dist (T^[n - i + 1] x₀) (T^[n - i] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_le_of_le x₀ hi

/-- A posteriori error bound for a Ćirić–Reich–Rus contraction ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le (h : IsCiricReichRusContraction a b T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      ((a + b) / (1 - b)) / (1 - (a + b) / (1 - b)) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.aposteriori_dist_iterate_le x₀ hn

/-- Additive $(n, i)$-step error bound for a Ćirić–Reich–Rus contraction ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le (h : IsCiricReichRusContraction a b T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    dist (T^[n + i - 1] x₀) h.fixedPoint ≤
      ((a + b) / (1 - b)) ^ i / (1 - (a + b) / (1 - b)) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_add_sub_one_le x₀ hn i

end IsCiricReichRusContraction

/-- Discontinuous Ćirić–Reich–Rus contraction $T : \mathbb{R} \to \mathbb{R}$ given by
$T(x) = \frac{2}{5} x$ on $[0, 1]$ and $T(x) = 0$ outside $[0, 1]$. -/
noncomputable def crrDiscontinuousMap (x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ 1 then (2 / 5) * x else 0

/-- Explicit unfolding formula for `crrDiscontinuousMap`. -/
lemma crrDiscontinuousMap_def :
    crrDiscontinuousMap = fun x : ℝ ↦ if 0 ≤ x ∧ x ≤ 1 then (2 / 5) * x else 0 :=
  rfl

/-- Evaluation formula for `crrDiscontinuousMap x`. -/
@[simp, grind =]
lemma crrDiscontinuousMap_apply (x : ℝ) :
    crrDiscontinuousMap x = if 0 ≤ x ∧ x ≤ 1 then (2 / 5) * x else 0 :=
  rfl

/-- `crrDiscontinuousMap` is a Ćirić–Reich–Rus contraction with $a = 2/5$ and $b = 1/4$. -/
theorem isCiricReichRusContraction_crrDiscontinuousMap :
    IsCiricReichRusContraction (2 / 5) (1 / 4) crrDiscontinuousMap := by
  have hbranch : ∀ u v : ℝ, 0 ≤ u ∧ u ≤ 1 → ¬(0 ≤ v ∧ v ≤ 1) →
      |2 / 5 * u| ≤ 2 / 5 * |u - v| + 1 / 4 * (|u - 2 / 5 * u| + |v|) := by
    rintro u v ⟨hu0, _⟩ hv
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 5 * u),
      show u - 2 / 5 * u = (3 / 5 : ℝ) * u by ring,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 5 * u)]
    rcases lt_or_ge v 0 with hv0 | hv0
    · rw [abs_of_pos (by linarith : 0 < u - v)]; linarith [abs_nonneg v]
    · have hv1 : 1 < v := not_le.mp fun hle ↦ hv ⟨hv0, hle⟩
      rw [abs_of_pos (by linarith : 0 < v)]; linarith [abs_nonneg (u - v)]
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, crrDiscontinuousMap_apply]
  split_ifs with hx hy hy
  · rw [show 2 / 5 * x - 2 / 5 * y = (2 / 5 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith [abs_nonneg (x - 2 / 5 * x), abs_nonneg (y - 2 / 5 * y)]
  · simpa only [sub_zero] using hbranch x y hx hy
  · simpa only [zero_sub, abs_neg, sub_zero, abs_sub_comm y x, add_comm] using hbranch y x hy hx
  · rw [sub_self, abs_zero]; positivity

/-- `crrDiscontinuousMap` is discontinuous on $\mathbb{R}$. -/
theorem not_continuous_crrDiscontinuousMap : ¬ Continuous crrDiscontinuousMap :=
  not_continuous_of_right_seq_eq (x₀ := 1) (y := 0)
    (fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [crrDiscontinuousMap_apply]; split_ifs with hmem <;> [linarith [hmem.2]; rfl])
    (by norm_num [crrDiscontinuousMap_apply])

/-- `crrDiscontinuousMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_crrDiscontinuousMap (K : ℝ≥0) :
    ¬ ContractingWith K crrDiscontinuousMap :=
  fun hK ↦ not_continuous_crrDiscontinuousMap hK.2.continuous

/-- `crrDiscontinuousMap` is not a Kannan contraction for any parameter $a$. -/
theorem not_isKannanContraction_crrDiscontinuousMap (a : ℝ) :
    ¬ IsKannanContraction a crrDiscontinuousMap := by
  intro h; have hle := h.2.2 1 0
  norm_num [crrDiscontinuousMap_apply, Real.dist_eq] at hle; linarith [h.2.1]

/-- Non-vacuity witness: discontinuous Ćirić–Reich–Rus contraction that is not Kannan. -/
theorem exists_nontrivial_isCiricReichRusContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        (∀ a, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
        @IsCiricReichRusContraction X m.toPseudoMetricSpace (2 / 5) (1 / 4) T :=
  ⟨ℝ, inferInstance, crrDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_crrDiscontinuousMap, not_isKannanContraction_crrDiscontinuousMap,
    isCiricReichRusContraction_crrDiscontinuousMap⟩

/-- The identity map on $\mathbb{R}$ is not a Ćirić–Reich–Rus contraction for any $(a, b)$. -/
theorem not_isCiricReichRusContraction_id (a b : ℝ) :
    ¬ IsCiricReichRusContraction a b (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsCiricReichRusContraction`
for all $(a, b)$. -/
theorem exists_not_isCiricReichRusContraction :
    ∃ T : ℝ → ℝ, ∀ a b, ¬ IsCiricReichRusContraction a b T :=
  ⟨id, not_isCiricReichRusContraction_id⟩

end CiricReichRusContraction

section ChatterjeaContraction

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Chatterjea contraction* with
parameter $b \in [0, 1/2)$ if $d(Tx, Ty) \le b \bigl(d(x, Ty) + d(y, Tx)\bigr)$ for all
$x, y \in X$. -/
def IsChatterjeaContraction {X : Type*} [PseudoMetricSpace X] (b : ℝ) (T : X → X) : Prop :=
  0 ≤ b ∧ b < 1 / 2 ∧ ∀ x y, dist (T x) (T y) ≤ b * (dist x (T y) + dist y (T x))

/-- Unfolding characterization of `IsChatterjeaContraction b T`. -/
@[grind =]
lemma isChatterjeaContraction_iff {X : Type*} [PseudoMetricSpace X] {b : ℝ} {T : X → X} :
    IsChatterjeaContraction b T ↔
      0 ≤ b ∧ b < 1 / 2 ∧ ∀ x y, dist (T x) (T y) ≤ b * (dist x (T y) + dist y (T x)) :=
  Iff.rfl

/-- Every Banach contraction with constant $c \in [0, 1/3)$ is a Chatterjea contraction with
parameter $\frac{c}{1 - c} \in [0, 1/2)$. -/
theorem IsChatterjeaContraction.of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    {T : X → X} (hc₀ : 0 ≤ c) (hc₁ : c < 1 / 3) (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) :
    IsChatterjeaContraction (c / (1 - c)) T := by
  have hden : 0 < 1 - c := by linarith
  refine ⟨div_nonneg hc₀ hden.le, (div_lt_iff₀ hden).mpr (by linarith), fun x y ↦ ?_⟩
  have htri : dist x y ≤ dist x (T y) + dist (T x) (T y) + dist y (T x) := by
    simpa only [dist_comm (T y), dist_comm (T x) y] using dist_triangle4 x (T y) (T x) y
  have hle : dist (T x) (T y) * (1 - c) ≤ c * (dist x (T y) + dist y (T x)) := by
    nlinarith [hT x y]
  exact ((le_div_iff₀ hden).mpr hle).trans_eq (by ring)

/-- Every Kannan contraction with parameter $a < 1/4$ is a Chatterjea contraction with parameter
$\frac{a}{1 - 2a} \in [0, 1/2)$. -/
theorem IsKannanContraction.isChatterjeaContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {T : X → X} (h : IsKannanContraction a T) (ha : a < 1 / 4) :
    IsChatterjeaContraction (a / (1 - 2 * a)) T := by
  have hden : 0 < 1 - 2 * a := by linarith
  refine ⟨div_nonneg h.1 hden.le, (div_lt_iff₀ hden).mpr (by linarith), fun x y ↦ ?_⟩
  have htx : dist x (T x) ≤ dist x (T y) + dist (T x) (T y) := by
    simpa only [dist_comm (T y)] using dist_triangle x (T y) (T x)
  have hty : dist y (T y) ≤ dist y (T x) + dist (T x) (T y) := dist_triangle y (T x) (T y)
  have hle : dist (T x) (T y) * (1 - 2 * a) ≤ a * (dist x (T y) + dist y (T x)) := by
    nlinarith [h.2.2 x y, h.1]
  exact ((le_div_iff₀ hden).mpr hle).trans_eq (by ring)

namespace IsChatterjeaContraction

/-- Every Chatterjea contraction with parameter $b$ is a Berinde almost contraction with
$(\delta, L) = \bigl(\frac{b}{1 - b}, \frac{2b}{1 - b}\bigr)$. -/
theorem isAlmostContraction {X : Type*} [PseudoMetricSpace X] {b : ℝ} {T : X → X}
    (h : IsChatterjeaContraction b T) : IsAlmostContraction (b / (1 - b)) (2 * b / (1 - b)) T := by
  have h1b : 0 < 1 - b := by linarith [h.2.1]
  rw [isAlmostContraction_iff]
  refine ⟨div_nonneg h.1 h1b.le, (div_lt_one h1b).mpr (by linarith [h.2.1]),
    div_nonneg (by linarith [h.1]) h1b.le, fun x y ↦ ?_⟩
  have htx : dist x (T y) ≤ dist x y + dist y (T x) + dist (T x) (T y) :=
    dist_triangle4 x y (T x) (T y)
  rw [show b / (1 - b) * dist x y + 2 * b / (1 - b) * dist y (T x) =
    (b * dist x y + 2 * b * dist y (T x)) / (1 - b) by ring, le_div_iff₀ h1b]
  nlinarith [h.2.2 x y, h.1]

/-- Every Chatterjea contraction satisfies `IsUniqueAlmostContraction` with
$\delta = \delta' = \frac{b}{1 - b}$ and $L = L' = \frac{2b}{1 - b}$. -/
theorem isUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] {b : ℝ} {T : X → X}
    (h : IsChatterjeaContraction b T) :
    IsUniqueAlmostContraction (b / (1 - b)) (2 * b / (1 - b)) (b / (1 - b))
      (2 * b / (1 - b)) T := by
  have h1b : 0 < 1 - b := by linarith [h.2.1]
  rw [isUniqueAlmostContraction_iff_isAlmostContraction]
  refine ⟨h.isAlmostContraction, div_nonneg h.1 h1b.le,
    (div_lt_one h1b).mpr (by linarith [h.2.1]), div_nonneg (by linarith [h.1]) h1b.le,
    fun x y ↦ ?_⟩
  have htx : dist x (T y) ≤ dist x (T x) + dist (T x) (T y) := dist_triangle x (T x) (T y)
  have hty : dist y (T x) ≤ dist x y + dist x (T x) := by
    simpa only [dist_comm y x] using dist_triangle y x (T x)
  rw [show b / (1 - b) * dist x y + 2 * b / (1 - b) * dist x (T x) =
    (b * dist x y + 2 * b * dist x (T x)) / (1 - b) by ring, le_div_iff₀ h1b]
  nlinarith [h.2.2 x y, h.1]

/-- Graphic step-contraction inequality $d(Tx, T(Tx)) \le \frac{b}{1 - b} d(x, Tx)$. -/
theorem step_dist_le {X : Type*} [PseudoMetricSpace X] {b : ℝ} {T : X → X}
    (h : IsChatterjeaContraction b T) (x : X) : dist (T x) (T (T x)) ≤ b / (1 - b) * dist x (T x) :=
  h.isAlmostContraction.step_dist_le x

/-- Every Picard orbit of a Chatterjea contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {b : ℝ} {T : X → X}
    (h : IsChatterjeaContraction b T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  h.isAlmostContraction.cauchySeq_iterate x₀

variable {X : Type*} [MetricSpace X] {b : ℝ} {T : X → X}

/-- Quasi-contractive estimate $d(Tx, p) \le \frac{b}{1 - b} d(x, p)$ around a fixed point $p$. -/
theorem dist_apply_le_of_isFixedPt (h : IsChatterjeaContraction b T) {p : X} (hp : IsFixedPt T p)
    (x : X) : dist (T x) p ≤ b / (1 - b) * dist x p :=
  h.isUniqueAlmostContraction.dist_apply_le_of_isFixedPt hp x

/-- At most one fixed point exists for a Chatterjea contraction. -/
theorem eq_of_isFixedPt (h : IsChatterjeaContraction b T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q :=
  h.isUniqueAlmostContraction.eq_of_isFixedPt hp hq

variable [CompleteSpace X] [Nonempty X]

/-- Chatterjea's fixed-point theorem: every Chatterjea contraction on a nonempty complete metric
space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsChatterjeaContraction b T) : ∃! p : X, IsFixedPt T p :=
  h.isUniqueAlmostContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Chatterjea contraction on a complete space. -/
noncomputable def fixedPoint (h : IsChatterjeaContraction b T) : X :=
  h.isUniqueAlmostContraction.fixedPoint

/-- Explicit definition of `IsChatterjeaContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsChatterjeaContraction b T) :
    h.fixedPoint = h.isUniqueAlmostContraction.fixedPoint :=
  rfl

/-- `IsChatterjeaContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsChatterjeaContraction b T) : IsFixedPt T h.fixedPoint :=
  h.isUniqueAlmostContraction.isFixedPt_fixedPoint

/-- Uniqueness characterization of `IsChatterjeaContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsChatterjeaContraction b T) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint :=
  h.isUniqueAlmostContraction.eq_fixedPoint_of_isFixedPt hq

/-- The fixed-point set of a Chatterjea contraction is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsChatterjeaContraction b T) :
    fixedPoints T = {h.fixedPoint} :=
  h.isUniqueAlmostContraction.fixedPoints_eq_singleton

/-- Every Picard orbit of a Chatterjea contraction converges to
`IsChatterjeaContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsChatterjeaContraction b T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.isUniqueAlmostContraction.tendsto_iterate x₀

/-- Geometric convergence rate $d(T^{[n]}(x_0), p) \le \bigl(\frac{b}{1 - b}\bigr)^n d(x_0, p)$. -/
theorem dist_iterate_le_pow_mul (h : IsChatterjeaContraction b T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ (b / (1 - b)) ^ n * dist x₀ h.fixedPoint :=
  h.isUniqueAlmostContraction.dist_iterate_le_pow_mul x₀ n

/-- A priori error bound for a Chatterjea contraction. -/
theorem apriori_dist_iterate_le (h : IsChatterjeaContraction b T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ (b / (1 - b)) ^ n / (1 - b / (1 - b)) * dist x₀ (T x₀) :=
  h.isUniqueAlmostContraction.apriori_dist_iterate_le x₀ n

/-- Subtractive $(n, i)$-step error bound for a Chatterjea contraction ($i \le n$). -/
theorem dist_iterate_le_of_le (h : IsChatterjeaContraction b T) (x₀ : X) {n i : ℕ} (hi : i ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      (b / (1 - b)) ^ i / (1 - b / (1 - b)) * dist (T^[n - i + 1] x₀) (T^[n - i] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_le_of_le x₀ hi

/-- A posteriori error bound for a Chatterjea contraction ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le (h : IsChatterjeaContraction b T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      (b / (1 - b)) / (1 - b / (1 - b)) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.aposteriori_dist_iterate_le x₀ hn

/-- Additive $(n, i)$-step error bound for a Chatterjea contraction ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le (h : IsChatterjeaContraction b T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    dist (T^[n + i - 1] x₀) h.fixedPoint ≤
      (b / (1 - b)) ^ i / (1 - b / (1 - b)) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_add_sub_one_le x₀ hn i

end IsChatterjeaContraction

/-- Point-spike map $T : \mathbb{R} \to \mathbb{R}$ sending $1 \mapsto 2/5$ and all $x \ne 1$ to
$0$, which is a Chatterjea contraction but neither a Banach nor a Kannan contraction. -/
noncomputable def chatterjeaDiscontinuousMap (x : ℝ) : ℝ := if x = 1 then 2 / 5 else 0

/-- Explicit unfolding formula for `chatterjeaDiscontinuousMap`. -/
lemma chatterjeaDiscontinuousMap_def :
    chatterjeaDiscontinuousMap = fun x : ℝ ↦ if x = 1 then 2 / 5 else 0 :=
  rfl

/-- Evaluation formula for `chatterjeaDiscontinuousMap x`. -/
@[simp, grind =]
lemma chatterjeaDiscontinuousMap_apply (x : ℝ) :
    chatterjeaDiscontinuousMap x = if x = 1 then 2 / 5 else 0 :=
  rfl

/-- `chatterjeaDiscontinuousMap` is a Chatterjea contraction with parameter $b = 2/5$. -/
theorem isChatterjeaContraction_chatterjeaDiscontinuousMap :
    IsChatterjeaContraction (2 / 5) chatterjeaDiscontinuousMap := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, chatterjeaDiscontinuousMap_apply]
  split_ifs with hx hy hy
  · rw [sub_self, abs_zero]; positivity
  · subst hx; norm_num
  · subst hy; norm_num
  · rw [sub_self, abs_zero]; positivity

/-- `chatterjeaDiscontinuousMap` is discontinuous on $\mathbb{R}$. -/
theorem not_continuous_chatterjeaDiscontinuousMap : ¬ Continuous chatterjeaDiscontinuousMap :=
  not_continuous_of_right_seq_eq (x₀ := 1) (y := 0)
    (fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [chatterjeaDiscontinuousMap_apply]; split_ifs <;> [linarith; rfl])
    (by norm_num [chatterjeaDiscontinuousMap_apply])

/-- `chatterjeaDiscontinuousMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_chatterjeaDiscontinuousMap (K : ℝ≥0) :
    ¬ ContractingWith K chatterjeaDiscontinuousMap :=
  fun hK ↦ not_continuous_chatterjeaDiscontinuousMap hK.2.continuous

/-- `chatterjeaDiscontinuousMap` is not a Kannan contraction for any parameter $a$. -/
theorem not_isKannanContraction_chatterjeaDiscontinuousMap (a : ℝ) :
    ¬ IsKannanContraction a chatterjeaDiscontinuousMap := by
  intro h; have hle := h.2.2 1 0
  norm_num [chatterjeaDiscontinuousMap_apply, Real.dist_eq] at hle; linarith [h.2.1]

/-- Non-vacuity witness: discontinuous Chatterjea contraction that is neither Banach nor Kannan. -/
theorem exists_nontrivial_isChatterjeaContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        (∀ a, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
        @IsChatterjeaContraction X m.toPseudoMetricSpace (2 / 5) T :=
  ⟨ℝ, inferInstance, chatterjeaDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_chatterjeaDiscontinuousMap, not_isKannanContraction_chatterjeaDiscontinuousMap,
    isChatterjeaContraction_chatterjeaDiscontinuousMap⟩

/-- The identity map on $\mathbb{R}$ is not a Chatterjea contraction for any parameter $b$. -/
theorem not_isChatterjeaContraction_id (b : ℝ) :
    ¬ IsChatterjeaContraction b (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsChatterjeaContraction`
for all parameters $b$. -/
theorem exists_not_isChatterjeaContraction :
    ∃ T : ℝ → ℝ, ∀ b, ¬ IsChatterjeaContraction b T :=
  ⟨id, not_isChatterjeaContraction_id⟩

end ChatterjeaContraction
