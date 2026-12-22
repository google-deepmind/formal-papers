module

public import PaperLib.Topology.FixedPoint.ClassicalContraction

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hardy–Rogers Contractions

Three-parameter and five-parameter Hardy–Rogers generalized contractions on pseudometric and
complete metric spaces, their reduction to `IsUniqueAlmostContraction`, embeddings from Banach,
Kannan, Ćirić–Reich–Rus, and Chatterjea contractions, quantitative Picard iterate error bounds,
a discontinuous separating witness, and threshold sharpness counterexamples.

## Main declarations

- `hardyRogersFactor`, `IsHardyRogersContraction`, `IsHardyRogersFiveContraction`:
  three-parameter and five-parameter Hardy–Rogers contraction predicates, symmetrization
  equivalence, and contraction factor $\frac{k_1 + k_2 + k_3}{1 - k_2 - k_3}$.
- `ContractingWith.isHardyRogersContraction`, `IsKannanContraction.isHardyRogersContraction`,
  `IsCiricReichRusContraction.isHardyRogersContraction`,
  `IsChatterjeaContraction.isHardyRogersContraction`: hierarchy embeddings from classical
  contraction classes.
- `IsHardyRogersContraction.isAlmostContraction`,
  `IsHardyRogersContraction.isUniqueAlmostContraction`, `IsHardyRogersContraction.fixedPoint`:
  reduction to Berinde unique almost contractions, Picard orbit convergence without continuity,
  unique fixed points on complete metric spaces, and quantitative error estimates.
- `hardyRogersDiscontinuousMap`, `exists_nontrivial_isHardyRogersContraction`,
  `not_isHardyRogersContraction_id`, `not_isHardyRogersContraction_one_sub`:
  discontinuous non-Kannan witness and boundary sharpness counterexamples on $\mathbb{R}$.

## References

* Anton Badev, Martin Pavlov, Boyan Zlatanov, *Equilibrium in the Canonical Stackelberg Triopoly
  via Response Functions and Fixed Point Theory*, arXiv:2604.26487 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section HardyRogersContraction

open Set Filter Function
open scoped Topology NNReal

/-- Effective contraction factor $\frac{k_1 + k_2 + k_3}{1 - k_2 - k_3}$ associated with a
three-parameter Hardy–Rogers contraction. -/
noncomputable def hardyRogersFactor (k₁ k₂ k₃ : ℝ) : ℝ :=
  (k₁ + k₂ + k₃) / (1 - k₂ - k₃)

/-- Explicit unfolding formula for `hardyRogersFactor`. -/
lemma hardyRogersFactor_def (k₁ k₂ k₃ : ℝ) :
    hardyRogersFactor k₁ k₂ k₃ = (k₁ + k₂ + k₃) / (1 - k₂ - k₃) :=
  rfl

/-- Under the Hardy–Rogers coefficient hypotheses $k_1 \ge 0$ and $k_1 + 2 k_2 + 2 k_3 < 1$,
the denominator $1 - k_2 - k_3$ is strictly positive. -/
lemma one_sub_add_pos_of_hardyRogers {k₁ k₂ k₃ : ℝ} (hk₁ : 0 ≤ k₁)
    (hlt : k₁ + 2 * k₂ + 2 * k₃ < 1) : 0 < 1 - k₂ - k₃ := by
  linarith

/-- Under the Hardy–Rogers coefficient hypotheses, `hardyRogersFactor k₁ k₂ k₃` is
nonnegative. -/
lemma hardyRogersFactor_nonneg {k₁ k₂ k₃ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hlt : k₁ + 2 * k₂ + 2 * k₃ < 1) : 0 ≤ hardyRogersFactor k₁ k₂ k₃ := by
  rw [hardyRogersFactor_def]
  exact div_nonneg (by linarith) (one_sub_add_pos_of_hardyRogers hk₁ hlt).le

/-- Under the Hardy–Rogers coefficient hypotheses, `hardyRogersFactor k₁ k₂ k₃` is strictly less
than $1$. -/
lemma hardyRogersFactor_lt_one {k₁ k₂ k₃ : ℝ} (hk₁ : 0 ≤ k₁)
    (hlt : k₁ + 2 * k₂ + 2 * k₃ < 1) : hardyRogersFactor k₁ k₂ k₃ < 1 := by
  rw [hardyRogersFactor_def, div_lt_one (one_sub_add_pos_of_hardyRogers hk₁ hlt)]
  linarith

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *(three-parameter) Hardy–Rogers
contraction* with parameters $k_1, k_2, k_3 \ge 0$ satisfying $k_1 + 2 k_2 + 2 k_3 < 1$ if
$d(Tx, Ty) \le k_1 \, d(x, y) + k_2 \bigl(d(x, Tx) + d(y, Ty)\bigr) +
k_3 \bigl(d(x, Ty) + d(y, Tx)\bigr)$ for all $x, y \in X$. -/
def IsHardyRogersContraction {X : Type*} [PseudoMetricSpace X] (k₁ k₂ k₃ : ℝ) (T : X → X) :
    Prop :=
  0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 0 ≤ k₃ ∧ k₁ + 2 * k₂ + 2 * k₃ < 1 ∧
    ∀ x y, dist (T x) (T y) ≤
      k₁ * dist x y + k₂ * (dist x (T x) + dist y (T y)) + k₃ * (dist x (T y) + dist y (T x))

/-- Unfolding characterization of `IsHardyRogersContraction k₁ k₂ k₃ T`. -/
@[grind =]
lemma isHardyRogersContraction_iff {X : Type*} [PseudoMetricSpace X] {k₁ k₂ k₃ : ℝ}
    {T : X → X} :
    IsHardyRogersContraction k₁ k₂ k₃ T ↔
      0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 0 ≤ k₃ ∧ k₁ + 2 * k₂ + 2 * k₃ < 1 ∧
        ∀ x y, dist (T x) (T y) ≤
          k₁ * dist x y + k₂ * (dist x (T x) + dist y (T y)) +
            k₃ * (dist x (T y) + dist y (T x)) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *five-parameter Hardy–Rogers
contraction* with parameters $a_1, a_2, a_3, a_4, a_5 \ge 0$ satisfying
$a_1 + a_2 + a_3 + a_4 + a_5 < 1$ if
$d(Tx, Ty) \le a_1 d(x, y) + a_2 d(x, Tx) + a_3 d(y, Ty) + a_4 d(x, Ty) + a_5 d(y, Tx)$
for all $x, y \in X$. -/
def IsHardyRogersFiveContraction {X : Type*} [PseudoMetricSpace X] (a₁ a₂ a₃ a₄ a₅ : ℝ)
    (T : X → X) : Prop :=
  0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧ 0 ≤ a₅ ∧ a₁ + a₂ + a₃ + a₄ + a₅ < 1 ∧
    ∀ x y, dist (T x) (T y) ≤
      a₁ * dist x y + a₂ * dist x (T x) + a₃ * dist y (T y) +
        a₄ * dist x (T y) + a₅ * dist y (T x)

/-- Unfolding characterization of `IsHardyRogersFiveContraction a₁ a₂ a₃ a₄ a₅ T`. -/
@[grind =]
lemma isHardyRogersFiveContraction_iff {X : Type*} [PseudoMetricSpace X] {a₁ a₂ a₃ a₄ a₅ : ℝ}
    {T : X → X} :
    IsHardyRogersFiveContraction a₁ a₂ a₃ a₄ a₅ T ↔
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧ 0 ≤ a₅ ∧ a₁ + a₂ + a₃ + a₄ + a₅ < 1 ∧
        ∀ x y, dist (T x) (T y) ≤
          a₁ * dist x y + a₂ * dist x (T x) + a₃ * dist y (T y) +
            a₄ * dist x (T y) + a₅ * dist y (T x) :=
  Iff.rfl

/-- Symmetrization of a five-parameter Hardy–Rogers contraction into a three-parameter
Hardy–Rogers contraction with $k_1 = a_1$, $k_2 = (a_2 + a_3)/2$, and $k_3 = (a_4 + a_5)/2$. -/
theorem IsHardyRogersFiveContraction.isHardyRogersContraction {X : Type*} [PseudoMetricSpace X]
    {a₁ a₂ a₃ a₄ a₅ : ℝ} {T : X → X} (h : IsHardyRogersFiveContraction a₁ a₂ a₃ a₄ a₅ T) :
    IsHardyRogersContraction a₁ ((a₂ + a₃) / 2) ((a₄ + a₅) / 2) T := by
  refine ⟨h.1, by linarith [h.2.1, h.2.2.1], by linarith [h.2.2.2.1, h.2.2.2.2.1],
    by linarith [h.2.2.2.2.2.1], fun x y ↦ ?_⟩
  have hxy := h.2.2.2.2.2.2 x y
  have hyx := h.2.2.2.2.2.2 y x
  rw [dist_comm (T y) (T x), dist_comm y x] at hyx
  have hsum : 2 * dist (T x) (T y) ≤
      2 * (a₁ * dist x y + (a₂ + a₃) / 2 * (dist x (T x) + dist y (T y)) +
        (a₄ + a₅) / 2 * (dist x (T y) + dist y (T x))) := by
    calc 2 * dist (T x) (T y) = dist (T x) (T y) + dist (T x) (T y) := two_mul _
      _ ≤ (a₁ * dist x y + a₂ * dist x (T x) + a₃ * dist y (T y) +
            a₄ * dist x (T y) + a₅ * dist y (T x)) +
          (a₁ * dist x y + a₂ * dist y (T y) + a₃ * dist x (T x) +
            a₄ * dist y (T x) + a₅ * dist x (T y)) := add_le_add hxy hyx
      _ = 2 * (a₁ * dist x y + (a₂ + a₃) / 2 * (dist x (T x) + dist y (T y)) +
            (a₄ + a₅) / 2 * (dist x (T y) + dist y (T x))) := by ring
  linarith

/-- Every three-parameter Hardy–Rogers contraction with $(k_1, k_2, k_3)$ is a five-parameter
Hardy–Rogers contraction with $(k_1, k_2, k_2, k_3, k_3)$. -/
theorem IsHardyRogersContraction.isHardyRogersFiveContraction {X : Type*} [PseudoMetricSpace X]
    {k₁ k₂ k₃ : ℝ} {T : X → X} (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    IsHardyRogersFiveContraction k₁ k₂ k₂ k₃ k₃ T := by
  refine ⟨h.1, h.2.1, h.2.1, h.2.2.1, h.2.2.1, by linarith [h.2.2.2.1], fun x y ↦ ?_⟩
  calc dist (T x) (T y)
      ≤ k₁ * dist x y + k₂ * (dist x (T x) + dist y (T y)) +
          k₃ * (dist x (T y) + dist y (T x)) := h.2.2.2.2 x y
    _ = k₁ * dist x y + k₂ * dist x (T x) + k₂ * dist y (T y) +
          k₃ * dist x (T y) + k₃ * dist y (T x) := by ring

/-- Every Banach `ContractingWith` map is a Hardy–Rogers contraction with $(K, 0, 0)$. -/
theorem _root_.ContractingWith.isHardyRogersContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsHardyRogersContraction K 0 0 T :=
  ⟨K.coe_nonneg, le_rfl, le_rfl, by simpa using NNReal.coe_lt_one.mpr hT.1,
    fun x y ↦ by simpa using hT.dist_le_mul x y⟩

/-- Every Kannan contraction with parameter $a$ is a Hardy–Rogers contraction with $(0, a, 0)$. -/
theorem IsKannanContraction.isHardyRogersContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {T : X → X} (hT : IsKannanContraction a T) : IsHardyRogersContraction 0 a 0 T :=
  ⟨le_rfl, hT.1, le_rfl, by linarith [hT.2.1], fun x y ↦ by simpa using hT.2.2 x y⟩

/-- Every Ćirić–Reich–Rus contraction with $(a, b)$ is a Hardy–Rogers contraction with
$(a, b, 0)$. -/
theorem IsCiricReichRusContraction.isHardyRogersContraction {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ} {T : X → X} (hT : IsCiricReichRusContraction a b T) :
    IsHardyRogersContraction a b 0 T :=
  ⟨hT.1, hT.2.1, le_rfl, by linarith [hT.2.2.1], fun x y ↦ by simpa using hT.2.2.2 x y⟩

/-- Every Chatterjea contraction with parameter $b$ is a Hardy–Rogers contraction with
$(0, 0, b)$. -/
theorem IsChatterjeaContraction.isHardyRogersContraction {X : Type*} [PseudoMetricSpace X]
    {b : ℝ} {T : X → X} (hT : IsChatterjeaContraction b T) : IsHardyRogersContraction 0 0 b T :=
  ⟨le_rfl, le_rfl, hT.1, by linarith [hT.2.1], fun x y ↦ by simpa using hT.2.2 x y⟩

namespace IsHardyRogersContraction

/-- Every Hardy–Rogers contraction with $(k_1, k_2, k_3)$ is a Berinde almost contraction with
$\delta = \frac{k_1 + k_2 + k_3}{1 - k_2 - k_3}$ and $L = \frac{2 k_2 + 2 k_3}{1 - k_2 - k_3}$. -/
theorem isAlmostContraction {X : Type*} [PseudoMetricSpace X] {k₁ k₂ k₃ : ℝ} {T : X → X}
    (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    IsAlmostContraction (hardyRogersFactor k₁ k₂ k₃) ((2 * k₂ + 2 * k₃) / (1 - k₂ - k₃)) T := by
  have hden : 0 < 1 - k₂ - k₃ := one_sub_add_pos_of_hardyRogers h.1 h.2.2.2.1
  rw [isAlmostContraction_iff]
  refine ⟨hardyRogersFactor_nonneg h.1 h.2.1 h.2.2.1 h.2.2.2.1,
    hardyRogersFactor_lt_one h.1 h.2.2.2.1,
    div_nonneg (by linarith [h.2.1, h.2.2.1]) hden.le, fun x y ↦ ?_⟩
  have htx : dist x (T x) ≤ dist x y + dist y (T x) := dist_triangle x y (T x)
  have hty : dist y (T y) ≤ dist y (T x) + dist (T x) (T y) := dist_triangle y (T x) (T y)
  have hxTy : dist x (T y) ≤ dist x y + dist y (T x) + dist (T x) (T y) :=
    dist_triangle4 x y (T x) (T y)
  have h21 : k₂ * dist x (T x) ≤ k₂ * (dist x y + dist y (T x)) :=
    mul_le_mul_of_nonneg_left htx h.2.1
  have h22 : k₂ * dist y (T y) ≤ k₂ * (dist y (T x) + dist (T x) (T y)) :=
    mul_le_mul_of_nonneg_left hty h.2.1
  have h31 : k₃ * dist x (T y) ≤ k₃ * (dist x y + dist y (T x) + dist (T x) (T y)) :=
    mul_le_mul_of_nonneg_left hxTy h.2.2.1
  have hmul : (1 - k₂ - k₃) * dist (T x) (T y) ≤
      (k₁ + k₂ + k₃) * dist x y + (2 * k₂ + 2 * k₃) * dist y (T x) := by
    linarith [h.2.2.2.2 x y]
  have heq : hardyRogersFactor k₁ k₂ k₃ * dist x y +
      (2 * k₂ + 2 * k₃) / (1 - k₂ - k₃) * dist y (T x) =
      ((k₁ + k₂ + k₃) * dist x y + (2 * k₂ + 2 * k₃) * dist y (T x)) / (1 - k₂ - k₃) := by
    rw [hardyRogersFactor_def]; ring
  rw [heq, le_div_iff₀ hden]
  linarith

/-- Every Hardy–Rogers contraction satisfies `IsUniqueAlmostContraction` with
$\delta = \delta' = \frac{k_1 + k_2 + k_3}{1 - k_2 - k_3}$ and
$L = L' = \frac{2 k_2 + 2 k_3}{1 - k_2 - k_3}$. -/
theorem isUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] {k₁ k₂ k₃ : ℝ} {T : X → X}
    (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    IsUniqueAlmostContraction (hardyRogersFactor k₁ k₂ k₃) ((2 * k₂ + 2 * k₃) / (1 - k₂ - k₃))
      (hardyRogersFactor k₁ k₂ k₃) ((2 * k₂ + 2 * k₃) / (1 - k₂ - k₃)) T := by
  have hden : 0 < 1 - k₂ - k₃ := one_sub_add_pos_of_hardyRogers h.1 h.2.2.2.1
  rw [isUniqueAlmostContraction_iff_isAlmostContraction]
  refine ⟨h.isAlmostContraction, hardyRogersFactor_nonneg h.1 h.2.1 h.2.2.1 h.2.2.2.1,
    hardyRogersFactor_lt_one h.1 h.2.2.2.1,
    div_nonneg (by linarith [h.2.1, h.2.2.1]) hden.le, fun x y ↦ ?_⟩
  have htx : dist x (T y) ≤ dist x (T x) + dist (T x) (T y) := dist_triangle x (T x) (T y)
  have hty : dist y (T y) ≤ dist x y + dist x (T x) + dist (T x) (T y) := by
    simpa only [dist_comm y x] using dist_triangle4 y x (T x) (T y)
  have hyTx : dist y (T x) ≤ dist x y + dist x (T x) := by
    simpa only [dist_comm y x] using dist_triangle y x (T x)
  have h22 : k₂ * dist y (T y) ≤ k₂ * (dist x y + dist x (T x) + dist (T x) (T y)) :=
    mul_le_mul_of_nonneg_left hty h.2.1
  have h31 : k₃ * dist x (T y) ≤ k₃ * (dist x (T x) + dist (T x) (T y)) :=
    mul_le_mul_of_nonneg_left htx h.2.2.1
  have h32 : k₃ * dist y (T x) ≤ k₃ * (dist x y + dist x (T x)) :=
    mul_le_mul_of_nonneg_left hyTx h.2.2.1
  have hmul : (1 - k₂ - k₃) * dist (T x) (T y) ≤
      (k₁ + k₂ + k₃) * dist x y + (2 * k₂ + 2 * k₃) * dist x (T x) := by
    linarith [h.2.2.2.2 x y]
  have heq : hardyRogersFactor k₁ k₂ k₃ * dist x y +
      (2 * k₂ + 2 * k₃) / (1 - k₂ - k₃) * dist x (T x) =
      ((k₁ + k₂ + k₃) * dist x y + (2 * k₂ + 2 * k₃) * dist x (T x)) / (1 - k₂ - k₃) := by
    rw [hardyRogersFactor_def]; ring
  rw [heq, le_div_iff₀ hden]
  linarith

/-- Graphic step-contraction inequality
$d(Tx, T(Tx)) \le \frac{k_1 + k_2 + k_3}{1 - k_2 - k_3} d(x, Tx)$. -/
theorem step_dist_le {X : Type*} [PseudoMetricSpace X] {k₁ k₂ k₃ : ℝ} {T : X → X}
    (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x : X) :
    dist (T x) (T (T x)) ≤ hardyRogersFactor k₁ k₂ k₃ * dist x (T x) :=
  h.isAlmostContraction.step_dist_le x

/-- Every Picard orbit of a Hardy–Rogers contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {k₁ k₂ k₃ : ℝ} {T : X → X}
    (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  h.isAlmostContraction.cauchySeq_iterate x₀

variable {X : Type*} [MetricSpace X] {k₁ k₂ k₃ : ℝ} {T : X → X}

/-- Any limit of a Picard orbit of a Hardy–Rogers contraction on a metric space is a fixed point
of $T$, without requiring completeness or continuity. -/
theorem isFixedPt_of_tendsto_iterate (h : IsHardyRogersContraction k₁ k₂ k₃ T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) : IsFixedPt T p :=
  h.isAlmostContraction.isFixedPt_of_tendsto_iterate hp

/-- Quasi-contractive estimate
$d(Tx, p) \le \frac{k_1 + k_2 + k_3}{1 - k_2 - k_3} d(x, p)$ around a fixed point $p$. -/
theorem dist_apply_le_of_isFixedPt (h : IsHardyRogersContraction k₁ k₂ k₃ T) {p : X}
    (hp : IsFixedPt T p) (x : X) :
    dist (T x) p ≤ hardyRogersFactor k₁ k₂ k₃ * dist x p :=
  h.isUniqueAlmostContraction.dist_apply_le_of_isFixedPt hp x

/-- At most one fixed point exists for a Hardy–Rogers contraction. -/
theorem eq_of_isFixedPt (h : IsHardyRogersContraction k₁ k₂ k₃ T) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q :=
  h.isUniqueAlmostContraction.eq_of_isFixedPt hp hq

variable [CompleteSpace X] [Nonempty X]

/-- Hardy–Rogers fixed-point theorem: every Hardy–Rogers contraction on a nonempty complete
metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    ∃! p : X, IsFixedPt T p :=
  h.isUniqueAlmostContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Hardy–Rogers contraction on a complete metric space. -/
noncomputable def fixedPoint (h : IsHardyRogersContraction k₁ k₂ k₃ T) : X :=
  h.isUniqueAlmostContraction.fixedPoint

/-- Explicit definition of `IsHardyRogersContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    h.fixedPoint = h.isUniqueAlmostContraction.fixedPoint :=
  rfl

/-- `IsHardyRogersContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    IsFixedPt T h.fixedPoint :=
  h.isUniqueAlmostContraction.isFixedPt_fixedPoint

/-- Uniqueness characterization of `IsHardyRogersContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsHardyRogersContraction k₁ k₂ k₃ T) {q : X}
    (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.isUniqueAlmostContraction.eq_fixedPoint_of_isFixedPt hq

/-- The fixed-point set of a Hardy–Rogers contraction is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsHardyRogersContraction k₁ k₂ k₃ T) :
    fixedPoints T = {h.fixedPoint} :=
  h.isUniqueAlmostContraction.fixedPoints_eq_singleton

/-- Every Picard orbit of a Hardy–Rogers contraction converges to
`IsHardyRogersContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.isUniqueAlmostContraction.tendsto_iterate x₀

/-- Geometric convergence rate $d(T^{[n]}(x_0), p) \le \delta^n d(x_0, p)$. -/
theorem dist_iterate_le_pow_mul (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ hardyRogersFactor k₁ k₂ k₃ ^ n * dist x₀ h.fixedPoint :=
  h.isUniqueAlmostContraction.dist_iterate_le_pow_mul x₀ n

/-- One-step contraction estimate toward `IsHardyRogersContraction.fixedPoint`. -/
theorem dist_iterate_succ_le_mul_dist_iterate (h : IsHardyRogersContraction k₁ k₂ k₃ T)
    (x₀ : X) (n : ℕ) :
    dist (T^[n + 1] x₀) h.fixedPoint ≤
      hardyRogersFactor k₁ k₂ k₃ * dist (T^[n] x₀) h.fixedPoint := by
  rw [iterate_succ_apply']
  exact h.dist_apply_le_of_isFixedPt h.isFixedPt_fixedPoint (T^[n] x₀)

/-- A priori error bound for a Hardy–Rogers contraction. -/
theorem apriori_dist_iterate_le (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤
      hardyRogersFactor k₁ k₂ k₃ ^ n / (1 - hardyRogersFactor k₁ k₂ k₃) * dist x₀ (T x₀) :=
  h.isUniqueAlmostContraction.apriori_dist_iterate_le x₀ n

/-- Subtractive $(n, i)$-step error bound for a Hardy–Rogers contraction ($i \le n$). -/
theorem dist_iterate_le_of_le (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) {n i : ℕ}
    (hi : i ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      hardyRogersFactor k₁ k₂ k₃ ^ i / (1 - hardyRogersFactor k₁ k₂ k₃) *
        dist (T^[n - i + 1] x₀) (T^[n - i] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_le_of_le x₀ hi

/-- A posteriori error bound for a Hardy–Rogers contraction ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      hardyRogersFactor k₁ k₂ k₃ / (1 - hardyRogersFactor k₁ k₂ k₃) *
        dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.aposteriori_dist_iterate_le x₀ hn

/-- Additive $(n, i)$-step error bound for a Hardy–Rogers contraction ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le (h : IsHardyRogersContraction k₁ k₂ k₃ T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    dist (T^[n + i - 1] x₀) h.fixedPoint ≤
      hardyRogersFactor k₁ k₂ k₃ ^ i / (1 - hardyRogersFactor k₁ k₂ k₃) *
        dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.isUniqueAlmostContraction.dist_iterate_add_sub_one_le x₀ hn i

end IsHardyRogersContraction

/-- Discontinuous Hardy–Rogers contraction $T : \mathbb{R} \to \mathbb{R}$ defined by
$T(x) = x / 3$ for $x \le 1$ and $T(x) = 0$ for $x > 1$. -/
noncomputable def hardyRogersDiscontinuousMap (x : ℝ) : ℝ := if x ≤ 1 then x / 3 else 0

/-- Explicit unfolding formula for `hardyRogersDiscontinuousMap`. -/
lemma hardyRogersDiscontinuousMap_def :
    hardyRogersDiscontinuousMap = fun x : ℝ ↦ if x ≤ 1 then x / 3 else 0 :=
  rfl

/-- Evaluation formula for `hardyRogersDiscontinuousMap x`. -/
@[simp, grind =]
lemma hardyRogersDiscontinuousMap_apply (x : ℝ) :
    hardyRogersDiscontinuousMap x = if x ≤ 1 then x / 3 else 0 :=
  rfl

/-- `hardyRogersDiscontinuousMap` is a Hardy–Rogers contraction with parameters
$(1/3, 1/6, 1/10)$. -/
theorem isHardyRogersContraction_hardyRogersDiscontinuousMap :
    IsHardyRogersContraction (1 / 3) (1 / 6) (1 / 10) hardyRogersDiscontinuousMap := by
  have hbranch : ∀ u v : ℝ, u ≤ 1 → 1 < v →
      |u / 3| ≤ 1 / 3 * |u - v| + 1 / 6 * (|u - u / 3| + |v|) +
        1 / 10 * (|u| + |v - u / 3|) := by
    intro u v hu hv
    rw [abs_of_neg (by linarith : u - v < 0), neg_sub,
      abs_of_pos (by linarith : 0 < v),
      abs_of_pos (by linarith : 0 < v - u / 3)]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [abs_of_nonpos (by linarith : u / 3 ≤ 0)]
      linarith [abs_nonneg (u - u / 3), abs_nonneg u]
    · rw [abs_of_pos (by linarith : 0 < u / 3),
        abs_of_pos (by linarith : 0 < u - u / 3), abs_of_pos hu0]
      linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, hardyRogersDiscontinuousMap_apply]
  split_ifs with hx hy hy
  · have heq : x / 3 - y / 3 = (1 / 3 : ℝ) * (x - y) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith [abs_nonneg (x - x / 3), abs_nonneg (y - y / 3),
      abs_nonneg (x - y / 3), abs_nonneg (y - x / 3)]
  · simpa only [sub_zero] using hbranch x y hx (not_le.mp hy)
  · simp only [zero_sub, abs_neg, sub_zero]
    rw [abs_sub_comm x y, add_comm |x| |y - y / 3|, add_comm |x - y / 3| |y|]
    exact hbranch y x hy (not_le.mp hx)
  · rw [sub_self, abs_zero]; positivity

/-- `hardyRogersDiscontinuousMap` is discontinuous on $\mathbb{R}$. -/
theorem not_continuous_hardyRogersDiscontinuousMap :
    ¬ Continuous hardyRogersDiscontinuousMap :=
  not_continuous_of_right_seq_eq (x₀ := 1) (y := 0)
    (fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [hardyRogersDiscontinuousMap_apply]
      split_ifs <;> [linarith; rfl])
    (by norm_num [hardyRogersDiscontinuousMap_apply])

/-- `hardyRogersDiscontinuousMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_hardyRogersDiscontinuousMap (K : ℝ≥0) :
    ¬ ContractingWith K hardyRogersDiscontinuousMap :=
  fun hK ↦ not_continuous_hardyRogersDiscontinuousMap hK.2.continuous

/-- `hardyRogersDiscontinuousMap` is not a Kannan contraction for any parameter $a$. -/
theorem not_isKannanContraction_hardyRogersDiscontinuousMap (a : ℝ) :
    ¬ IsKannanContraction a hardyRogersDiscontinuousMap := by
  intro h
  have hle := h.2.2 1 0
  norm_num [hardyRogersDiscontinuousMap_apply, Real.dist_eq] at hle
  linarith [h.2.1]

/-- Non-vacuity witness: discontinuous Hardy–Rogers contraction on a `Nontrivial` complete
metric space that is neither Banach nor Kannan. -/
theorem exists_nontrivial_isHardyRogersContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        (∀ a, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
        @IsHardyRogersContraction X m.toPseudoMetricSpace (1 / 3) (1 / 6) (1 / 10) T :=
  ⟨ℝ, inferInstance, hardyRogersDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_hardyRogersDiscontinuousMap,
    not_isKannanContraction_hardyRogersDiscontinuousMap,
    isHardyRogersContraction_hardyRogersDiscontinuousMap⟩

/-- The identity map on $\mathbb{R}$ is not a Hardy–Rogers contraction for any $(k_1, k_2, k_3)$. -/
theorem not_isHardyRogersContraction_id (k₁ k₂ k₃ : ℝ) :
    ¬ IsHardyRogersContraction k₁ k₂ k₃ (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing
`IsHardyRogersContraction` for all $(k_1, k_2, k_3)$. -/
theorem exists_not_isHardyRogersContraction :
    ∃ T : ℝ → ℝ, ∀ k₁ k₂ k₃, ¬ IsHardyRogersContraction k₁ k₂ k₃ T :=
  ⟨id, not_isHardyRogersContraction_id⟩

/-- Sharpness at the critical boundary $k_1 + 2 k_2 + 2 k_3 = 1$: the reflection $T(x) = 1 - x$
on $\mathbb{R}$ satisfies the Hardy–Rogers inequality at $(0, 1/2, 0)$ (without strict inequality
$< 1$) and has non-convergent oscillating Picard iterates, failing `IsHardyRogersContraction`
for all $(k_1, k_2, k_3)$. -/
theorem not_isHardyRogersContraction_one_sub (k₁ k₂ k₃ : ℝ) :
    ¬ IsHardyRogersContraction k₁ k₂ k₃ (fun x : ℝ ↦ 1 - x) := by
  intro h
  have hle := h.2.2.2.2 0 (1 / 2)
  simp only [Real.dist_eq] at hle
  norm_num at hle
  linarith [h.2.2.2.1]

end HardyRogersContraction
