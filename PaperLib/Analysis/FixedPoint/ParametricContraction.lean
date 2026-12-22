module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parametric Quadratic Contractions and Lipschitz Fixed-Point Families

This module develops a uniform quantitative contraction-mapping theorem for families of
parameter-dependent operators $F_i : X_i \times \mathbb{R} \to X_i$ on complete normed additive
commutative groups (in particular, real or complex Banach spaces) satisfying a quadratic-in-state
and linear-in-parameter bound together with a local Lipschitz estimate whose contraction rate grows
linearly in state norm and parameter amplitude.

## Main declarations

- `FixedPoint.parametricContractionRadius`, `FixedPoint.parametricContractionParamBound` (with
  `_def`, `_pos`, `_le`, `_le_inv`, and `mul_*` estimates): explicit uniform ball radius
  $r_1 = \min(b_0, 1 / (4 C_0))$ and parameter threshold
  $a_1 = \min(a_0, \min(r_1 / (2 C_0), 1 / (4 C_0)))$.
- `FixedPoint.parametricContraction_norm_apply_le`,
  `FixedPoint.parametricContraction_mapsTo_closedBall`,
  `FixedPoint.parametricContraction_norm_sub_le`,
  `FixedPoint.parametricContraction_lipschitzOnWith`,
  `FixedPoint.parametricContraction_contractingWith_of_mapsTo`,
  `FixedPoint.parametricContraction_contractingWith`: closed-ball invariance on
  $\overline{B}(0, r_1)$ and `ContractingWith (3 / 4 : ℝ≥0)` estimates for all $|a| \le a_1$.
- `FixedPoint.parametricContraction_norm_fixedPt_le_four_thirds`,
  `FixedPoint.parametricContraction_norm_fixedPt_le`,
  `FixedPoint.parametricContraction_norm_sub_fixedPt_le`: linear amplitude bound
  $\|x\| \le 4 C_0 |a|$ and uniform Lipschitz dependence $\|x_i^a - x_i^{a'}\| \le 4 L_0 |a - a'|$
  on the parameter $a$.
- `FixedPoint.parametricContraction_existsUnique_fixedPoint_at`,
  `FixedPoint.parametricContraction_existsUnique_fixedPoint`,
  `FixedPoint.parametricContraction_existsUnique_fixedPoint_lip`,
  `FixedPoint.parametricContraction_existsUnique_fixedPoint_on`,
  `FixedPoint.parametricContraction_existsUnique_fixedPoint_on_lip`,
  `FixedPoint.parametricContraction_existsUnique_fixedPoint_const`,
  `FixedPoint.parametricContraction_existsUnique_fixedPoint_const_lip`: general family,
  subset-indexed, and single-space existence, uniqueness, and parameter-Lipschitz theorems.
- `FixedPoint.parametricFixedPt` (with `_def`, `_spec`, `_norm_le`, `_mem_closedBall`, `_isFixedPt`,
  `_unique`, `_norm_le_mul_abs`, `_lip`, `_zero`): bundled noncomputable fixed-point selector.
- `FixedPoint.realQuadMap_existsUnique_fixedPoint`,
  `FixedPoint.realQuadMap_not_exists_fixedPoint_of_gt_quarter`,
  `FixedPoint.realQuadMap_exists_two_fixedPoints_at_zero`: concrete positive realization and
  sharpness witnesses for $F(x, a) = a + x^2$ on $\mathbb{R}$.

## References

* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace FixedPoint

section Thresholds

/-- Explicit uniform closed-ball radius $r_1(C_0, b_0) = \min(b_0, 1 / (4 C_0))$ ensuring both
$r_1 \le b_0$ and quadratic self-mapping / contraction control on $\overline{B}(0, r_1)$. -/
@[expose]
noncomputable def parametricContractionRadius (C₀ b₀ : ℝ) : ℝ :=
  min b₀ (1 / (4 * C₀))

/-- Defining formula unfolding `parametricContractionRadius`. -/
lemma parametricContractionRadius_def (C₀ b₀ : ℝ) :
    parametricContractionRadius C₀ b₀ = min b₀ (1 / (4 * C₀)) :=
  rfl

/-- Evaluating `parametricContractionRadius` at $C_0 = 0$ simplifies to $\min(b_0, 0)$. -/
lemma parametricContractionRadius_zero_left (b₀ : ℝ) :
    parametricContractionRadius 0 b₀ = min b₀ 0 := by
  simp [parametricContractionRadius]

/-- Evaluating `parametricContractionRadius` at $b_0 = 0$ simplifies to
$\min(0, 1 / (4 C_0))$. -/
@[simp, grind =]
lemma parametricContractionRadius_zero_right (C₀ : ℝ) :
    parametricContractionRadius C₀ 0 = min 0 (1 / (4 * C₀)) := by
  simp [parametricContractionRadius]

/-- Strict positivity of `parametricContractionRadius` when $C_0 > 0$ and $b_0 > 0$. -/
theorem parametricContractionRadius_pos {C₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀) :
    0 < parametricContractionRadius C₀ b₀ :=
  lt_min hb₀ (one_div_pos.mpr (by positivity))

/-- Upper bound `parametricContractionRadius C₀ b₀ ≤ b₀`. -/
theorem parametricContractionRadius_le (C₀ b₀ : ℝ) :
    parametricContractionRadius C₀ b₀ ≤ b₀ :=
  min_le_left _ _

/-- Upper bound `parametricContractionRadius C₀ b₀ ≤ 1 / (4 * C₀)`. -/
theorem parametricContractionRadius_le_inv (C₀ b₀ : ℝ) :
    parametricContractionRadius C₀ b₀ ≤ 1 / (4 * C₀) :=
  min_le_right _ _

/-- When $C_0 > 0$, $C_0 \cdot r_1(C_0, b_0) \le \frac{1}{4}$. -/
theorem mul_parametricContractionRadius_le {C₀ b₀ : ℝ} (hC₀ : 0 < C₀) :
    C₀ * parametricContractionRadius C₀ b₀ ≤ 1 / 4 := by
  have h := mul_le_mul_of_nonneg_left (parametricContractionRadius_le_inv C₀ b₀) hC₀.le
  refine h.trans_eq ?_
  field_simp

/-- Explicit uniform parameter bound
$a_1(C_0, a_0, b_0) = \min(a_0, \min(r_1(C_0, b_0) / (2 C_0), 1 / (4 C_0)))$ guaranteeing
$|a| \le a_0$, $C_0 |a| \le r_1 / 2$, and $C_0 |a| \le 1 / 4$ whenever $|a| \le a_1$. -/
@[expose]
noncomputable def parametricContractionParamBound (C₀ a₀ b₀ : ℝ) : ℝ :=
  min a₀ (min (parametricContractionRadius C₀ b₀ / (2 * C₀)) (1 / (4 * C₀)))

/-- Defining formula unfolding `parametricContractionParamBound`. -/
lemma parametricContractionParamBound_def (C₀ a₀ b₀ : ℝ) :
    parametricContractionParamBound C₀ a₀ b₀ =
      min a₀ (min (parametricContractionRadius C₀ b₀ / (2 * C₀)) (1 / (4 * C₀))) :=
  rfl

/-- Evaluating `parametricContractionParamBound` at $C_0 = 0$ simplifies to $\min(a_0, 0)$. -/
lemma parametricContractionParamBound_zero_left (a₀ b₀ : ℝ) :
    parametricContractionParamBound 0 a₀ b₀ = min a₀ 0 := by
  simp [parametricContractionParamBound]

/-- Strict positivity of `parametricContractionParamBound` when $C_0, a_0, b_0 > 0$. -/
theorem parametricContractionParamBound_pos {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    0 < parametricContractionParamBound C₀ a₀ b₀ :=
  lt_min ha₀
    (lt_min (div_pos (parametricContractionRadius_pos hC₀ hb₀) (by positivity))
      (one_div_pos.mpr (by positivity)))

/-- Upper bound `parametricContractionParamBound C₀ a₀ b₀ ≤ a₀`. -/
theorem parametricContractionParamBound_le (C₀ a₀ b₀ : ℝ) :
    parametricContractionParamBound C₀ a₀ b₀ ≤ a₀ :=
  min_le_left _ _

/-- Upper bound `parametricContractionParamBound C₀ a₀ b₀ ≤ r₁ / (2 * C₀)`. -/
theorem parametricContractionParamBound_le_radius_div (C₀ a₀ b₀ : ℝ) :
    parametricContractionParamBound C₀ a₀ b₀ ≤
      parametricContractionRadius C₀ b₀ / (2 * C₀) :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Upper bound `parametricContractionParamBound C₀ a₀ b₀ ≤ 1 / (4 * C₀)`. -/
theorem parametricContractionParamBound_le_inv (C₀ a₀ b₀ : ℝ) :
    parametricContractionParamBound C₀ a₀ b₀ ≤ 1 / (4 * C₀) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- When $C_0 > 0$, $C_0 \cdot a_1(C_0, a_0, b_0) \le r_1(C_0, b_0) / 2$. -/
theorem mul_parametricContractionParamBound_le_half_radius {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) :
    C₀ * parametricContractionParamBound C₀ a₀ b₀ ≤
      parametricContractionRadius C₀ b₀ / 2 := by
  have h := mul_le_mul_of_nonneg_left
    (parametricContractionParamBound_le_radius_div C₀ a₀ b₀) hC₀.le
  refine h.trans_eq ?_
  field_simp

/-- When $C_0 > 0$, $C_0 \cdot a_1(C_0, a_0, b_0) \le \frac{1}{4}$. -/
theorem mul_parametricContractionParamBound_le {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) :
    C₀ * parametricContractionParamBound C₀ a₀ b₀ ≤ 1 / 4 := by
  have h := mul_le_mul_of_nonneg_left (parametricContractionParamBound_le_inv C₀ a₀ b₀) hC₀.le
  refine h.trans_eq ?_
  field_simp

end Thresholds

section ContractionEstimates

open scoped NNReal

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]

/-- Quantitative closed-ball norm bound: for $|a| \le a_1$ and $\|x\| \le r_1$,
$\|F_i(x, a)\| \le \frac{3}{4} r_1$. -/
theorem parametricContraction_norm_apply_le {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    {x : X i} (hx : ‖x‖ ≤ parametricContractionRadius C₀ b₀) :
    ‖F i x a‖ ≤ (3 / 4 : ℝ) * parametricContractionRadius C₀ b₀ := by
  set r₁ := parametricContractionRadius C₀ b₀
  have hxb₀ : ‖x‖ ≤ b₀ := hx.trans (parametricContractionRadius_le C₀ b₀)
  have haa₀ : |a| ≤ a₀ := ha.trans (parametricContractionParamBound_le C₀ a₀ b₀)
  have hCa : C₀ * |a| ≤ r₁ / 2 :=
    (mul_le_mul_of_nonneg_left ha hC₀.le).trans
      (mul_parametricContractionParamBound_le_half_radius hC₀)
  have hCx : C₀ * ‖x‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hx hC₀.le).trans (mul_parametricContractionRadius_le hC₀)
  have hCx2 : C₀ * ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) * r₁ := by
    calc
      C₀ * ‖x‖ ^ 2 = (C₀ * ‖x‖) * ‖x‖ := by ring
      _ ≤ (1 / 4 : ℝ) * r₁ :=
        mul_le_mul hCx hx (norm_nonneg x) (by norm_num)
  calc
    ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2) := hMap i x a hxb₀ haa₀
    _ = C₀ * |a| + C₀ * ‖x‖ ^ 2 := by ring
    _ ≤ r₁ / 2 + (1 / 4 : ℝ) * r₁ := add_le_add hCa hCx2
    _ = (3 / 4 : ℝ) * r₁ := by ring

/-- Closed-ball invariance: for $|a| \le a_1$, $F_i(\cdot, a)$ maps
$\overline{B}(0, r_1)$ into itself. -/
theorem parametricContraction_mapsTo_closedBall {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    Set.MapsTo (fun x ↦ F i x a)
      (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))
      (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hr₁ : 0 < parametricContractionRadius C₀ b₀ := parametricContractionRadius_pos hC₀ hb₀
  exact (parametricContraction_norm_apply_le hC₀ hMap i ha hx).trans (by linarith)

/-- Pairwise contraction estimate on $\overline{B}(0, r_1)$: for $|a| \le a_1$ and
$\|x\|, \|x'\| \le r_1$, $\|F_i(x, a) - F_i(x', a)\| \le \frac{3}{4} \|x - x'\|$. -/
theorem parametricContraction_norm_sub_le {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    {x x' : X i} (hx : ‖x‖ ≤ parametricContractionRadius C₀ b₀)
    (hx' : ‖x'‖ ≤ parametricContractionRadius C₀ b₀) :
    ‖F i x a - F i x' a‖ ≤ (3 / 4 : ℝ) * ‖x - x'‖ := by
  have hxb₀ : ‖x‖ ≤ b₀ := hx.trans (parametricContractionRadius_le C₀ b₀)
  have hx'b₀ : ‖x'‖ ≤ b₀ := hx'.trans (parametricContractionRadius_le C₀ b₀)
  have haa₀ : |a| ≤ a₀ := ha.trans (parametricContractionParamBound_le C₀ a₀ b₀)
  have hCx : C₀ * ‖x‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hx hC₀.le).trans (mul_parametricContractionRadius_le hC₀)
  have hCx' : C₀ * ‖x'‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hx' hC₀.le).trans (mul_parametricContractionRadius_le hC₀)
  have hCa : C₀ * |a| ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left ha hC₀.le).trans (mul_parametricContractionParamBound_le hC₀)
  have hcoeff : C₀ * (‖x‖ + ‖x'‖ + |a|) ≤ 3 / 4 := by
    calc
      C₀ * (‖x‖ + ‖x'‖ + |a|) = C₀ * ‖x‖ + C₀ * ‖x'‖ + C₀ * |a| := by ring
      _ ≤ 1 / 4 + 1 / 4 + 1 / 4 := add_le_add (add_le_add hCx hCx') hCa
      _ = 3 / 4 := by norm_num
  exact (hLip i x x' a hxb₀ hx'b₀ haa₀).trans
    (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- On $\overline{B}(0, r_1)$, the map $x \mapsto F_i(x, a)$ is `LipschitzOnWith (3 / 4 : ℝ≥0)`
whenever $|a| \le a_1$. -/
theorem parametricContraction_lipschitzOnWith {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    LipschitzOnWith (3 / 4 : ℝ≥0) (fun x ↦ F i x a)
      (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm, dist_eq_norm]
  exact_mod_cast parametricContraction_norm_sub_le hC₀ hLip i ha hx hy

/-- Given any proof `hMaps` of closed-ball invariance, the restriction of $F_i(\cdot, a)$ to
$\overline{B}(0, r_1)$ is `ContractingWith (3 / 4 : ℝ≥0)` for $|a| \le a_1$. -/
theorem parametricContraction_contractingWith_of_mapsTo {F : ∀ i, X i → ℝ → X i}
    {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀)
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    (hMaps : Set.MapsTo (fun x ↦ F i x a)
      (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))
      (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))) :
    ContractingWith (3 / 4 : ℝ≥0)
      (hMaps.restrict (fun x ↦ F i x a)
        (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))
        (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (F i x.val a) (F i y.val a) ≤ ((3 / 4 : ℝ≥0) : ℝ) * dist x.val y.val
  have h :=
    (parametricContraction_lipschitzOnWith hC₀ hLip i ha).dist_le_mul x.val x.property y.val
    y.property
  exact h

/-- For $|a| \le a_1$, the restriction of $F_i(\cdot, a)$ to $\overline{B}(0, r_1)$ is
`ContractingWith (3 / 4 : ℝ≥0)`. -/
theorem parametricContraction_contractingWith {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    ContractingWith (3 / 4 : ℝ≥0)
      ((parametricContraction_mapsTo_closedBall hC₀ hb₀ hMap i ha).restrict
        (fun x ↦ F i x a)
        (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))
        (Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀))) :=
  parametricContraction_contractingWith_of_mapsTo hC₀ hLip i ha
    (parametricContraction_mapsTo_closedBall hC₀ hb₀ hMap i ha)

/-- Sharp linear amplitude bound for any fixed point $x \in \overline{B}(0, r_1)$ of
$F_i(\cdot, a)$ when $|a| \le a_1$: $\|x\| \le \frac{4}{3} C_0 |a|$. -/
theorem parametricContraction_norm_fixedPt_le_four_thirds {F : ∀ i, X i → ℝ → X i}
    {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    {i : ι} {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    {x : X i} (hx : ‖x‖ ≤ parametricContractionRadius C₀ b₀) (hfix : F i x a = x) :
    ‖x‖ ≤ (4 / 3 : ℝ) * C₀ * |a| := by
  have hxb₀ : ‖x‖ ≤ b₀ := hx.trans (parametricContractionRadius_le C₀ b₀)
  have haa₀ : |a| ≤ a₀ := ha.trans (parametricContractionParamBound_le C₀ a₀ b₀)
  have hCx : C₀ * ‖x‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hx hC₀.le).trans (mul_parametricContractionRadius_le hC₀)
  have hCx2 : C₀ * ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ := by
    calc
      C₀ * ‖x‖ ^ 2 = (C₀ * ‖x‖) * ‖x‖ := by ring
      _ ≤ (1 / 4 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hCx (norm_nonneg x)
  have hle : ‖x‖ ≤ C₀ * |a| + (1 / 4 : ℝ) * ‖x‖ := by
    calc
      ‖x‖ = ‖F i x a‖ := by rw [hfix]
      _ ≤ C₀ * (|a| + ‖x‖ ^ 2) := hMap i x a hxb₀ haa₀
      _ = C₀ * |a| + C₀ * ‖x‖ ^ 2 := by ring
      _ ≤ C₀ * |a| + (1 / 4 : ℝ) * ‖x‖ := add_le_add le_rfl hCx2
  linarith

/-- Linear amplitude bound for any fixed point $x \in \overline{B}(0, r_1)$ of
$F_i(\cdot, a)$ when $|a| \le a_1$: $\|x\| \le 4 C_0 |a|$. -/
theorem parametricContraction_norm_fixedPt_le {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    {i : ι} {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    {x : X i} (hx : ‖x‖ ≤ parametricContractionRadius C₀ b₀) (hfix : F i x a = x) :
    ‖x‖ ≤ 4 * C₀ * |a| := by
  have h := parametricContraction_norm_fixedPt_le_four_thirds hC₀ hMap ha hx hfix
  have hnonneg : 0 ≤ C₀ * |a| := mul_nonneg hC₀.le (abs_nonneg a)
  linarith

/-- Uniform parameter-Lipschitz bound between any two fixed points of $F_i(\cdot, a)$ and
$F_i(\cdot, a')$ in $\overline{B}(0, r_1)$ when $|a|, |a'| \le a_1$:
$\|x - x'\| \le 4 L_0 |a - a'|$. -/
theorem parametricContraction_norm_sub_fixedPt_le {F : ∀ i, X i → ℝ → X i}
    {C₀ a₀ b₀ L₀ : ℝ} (hC₀ : 0 < C₀)
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (hLipA : ∀ i x a a', ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ →
      ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|)
    {i : ι} {a a' : ℝ}
    (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    (ha' : |a'| ≤ parametricContractionParamBound C₀ a₀ b₀)
    {x x' : X i} (hx : ‖x‖ ≤ parametricContractionRadius C₀ b₀) (hfix : F i x a = x)
    (hx' : ‖x'‖ ≤ parametricContractionRadius C₀ b₀) (hfix' : F i x' a' = x') :
    ‖x - x'‖ ≤ 4 * L₀ * |a - a'| := by
  have hx'b₀ : ‖x'‖ ≤ b₀ := hx'.trans (parametricContractionRadius_le C₀ b₀)
  have haa₀ : |a| ≤ a₀ := ha.trans (parametricContractionParamBound_le C₀ a₀ b₀)
  have ha'a₀ : |a'| ≤ a₀ := ha'.trans (parametricContractionParamBound_le C₀ a₀ b₀)
  have h1 : ‖F i x a - F i x' a‖ ≤ (3 / 4 : ℝ) * ‖x - x'‖ :=
    parametricContraction_norm_sub_le hC₀ hLip i ha hx hx'
  have h2 : ‖F i x' a - F i x' a'‖ ≤ L₀ * |a - a'| :=
    hLipA i x' a a' hx'b₀ haa₀ ha'a₀
  have htri : ‖x - x'‖ ≤ ‖F i x a - F i x' a‖ + ‖F i x' a - F i x' a'‖ := by
    calc
      ‖x - x'‖ = ‖F i x a - F i x' a'‖ := by rw [hfix, hfix']
      _ ≤ ‖F i x a - F i x' a‖ + ‖F i x' a - F i x' a'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

end ContractionEstimates

section FixedPointExistence

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]

/-- Explicit-threshold existence and uniqueness: for each $i$ and each $|a| \le a_1$,
$F_i(\cdot, a)$ has a unique fixed point in $\overline{B}(0, r_1)$. -/
theorem parametricContraction_existsUnique_fixedPoint_at [∀ i, CompleteSpace (X i)]
    {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    ∃! x : X i, ‖x‖ ≤ parametricContractionRadius C₀ b₀ ∧ F i x a = x := by
  set r₁ := parametricContractionRadius C₀ b₀
  have hr₁ : 0 < r₁ := parametricContractionRadius_pos hC₀ hb₀
  have hMaps := parametricContraction_mapsTo_closedBall hC₀ hb₀ hMap i ha
  have hContr := parametricContraction_contractingWith hC₀ hb₀ hMap hLip i ha
  have h0mem : (0 : X i) ∈ Metric.closedBall (0 : X i) r₁ := Metric.mem_closedBall_self hr₁.le
  rcases hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps h0mem
      (edist_ne_top _ _) with ⟨x, hxMem, hxFix, _, _⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hxMem
  refine ⟨x, ⟨hxMem, hxFix⟩, fun y ⟨hyMem, hyFix⟩ ↦ ?_⟩
  have hDist : ‖y - x‖ ≤ (3 / 4 : ℝ) * ‖y - x‖ := by
    calc
      ‖y - x‖ = ‖F i y a - F i x a‖ := by rw [hyFix, hxFix.eq]
      _ ≤ (3 / 4 : ℝ) * ‖y - x‖ := parametricContraction_norm_sub_le hC₀ hLip i ha hyMem hxMem
  have hZero : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

/-- General parametric contraction fixed-point theorem for families of complete normed additive
commutative groups (including real and complex Banach spaces). -/
theorem parametricContraction_existsUnique_fixedPoint [∀ i, CompleteSpace (X i)]
    {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) :
    ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      ∀ i (a : ℝ), |a| ≤ a₁ → ∃! x : X i, ‖x‖ ≤ r₁ ∧ F i x a = x :=
  ⟨parametricContractionParamBound C₀ a₀ b₀, parametricContractionParamBound_pos hC₀ ha₀ hb₀,
    parametricContractionRadius C₀ b₀, parametricContractionRadius_pos hC₀ hb₀,
    parametricContractionParamBound_le C₀ a₀ b₀, parametricContractionRadius_le C₀ b₀,
    fun i _ ha ↦ parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha⟩

/-- General parametric contraction fixed-point theorem with uniform parameter-Lipschitz dependence
and linear amplitude bound $\|x\| \le 4 C_0 |a|$ uniformly across Banach-space families. -/
theorem parametricContraction_existsUnique_fixedPoint_lip [∀ i, CompleteSpace (X i)]
    {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ L₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hL₀ : 0 < L₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (hLipA : ∀ i x a a', ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ →
      ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|) :
    ∃ a₁ > 0, ∃ r₁ > 0, ∃ L₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      (∀ i (a : ℝ), |a| ≤ a₁ → ∃! x : X i, ‖x‖ ≤ r₁ ∧ F i x a = x) ∧
      (∀ i (a : ℝ) (x : X i), |a| ≤ a₁ → ‖x‖ ≤ r₁ → F i x a = x → ‖x‖ ≤ 4 * C₀ * |a|) ∧
      (∀ i (a a' : ℝ) (x x' : X i), |a| ≤ a₁ → |a'| ≤ a₁ →
        ‖x‖ ≤ r₁ → F i x a = x → ‖x'‖ ≤ r₁ → F i x' a' = x' →
        ‖x - x'‖ ≤ L₁ * |a - a'|) :=
  ⟨parametricContractionParamBound C₀ a₀ b₀, parametricContractionParamBound_pos hC₀ ha₀ hb₀,
    parametricContractionRadius C₀ b₀, parametricContractionRadius_pos hC₀ hb₀,
    4 * L₀, by linarith,
    parametricContractionParamBound_le C₀ a₀ b₀, parametricContractionRadius_le C₀ b₀,
    fun i _ ha ↦ parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha,
    fun _ _ _ ha hx hfix ↦ parametricContraction_norm_fixedPt_le hC₀ hMap ha hx hfix,
    fun _ _ _ _ _ ha ha' hx hfix hx' hfix' ↦
      parametricContraction_norm_sub_fixedPt_le hC₀ hLip hLipA ha ha' hx hfix hx' hfix'⟩

/-- Subset-indexed specialization of `parametricContraction_existsUnique_fixedPoint` for families
defined over $i \in s \subseteq \iota$. -/
theorem parametricContraction_existsUnique_fixedPoint_on [∀ i, CompleteSpace (X i)]
    {s : Set ι} {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i ∈ s, ∀ x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i ∈ s, ∀ x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) :
    ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      ∀ i ∈ s, ∀ a : ℝ, |a| ≤ a₁ → ∃! x : X i, ‖x‖ ≤ r₁ ∧ F i x a = x := by
  obtain ⟨a₁, ha₁, r₁, hr₁, ha₁_le, hr₁_le, hfp⟩ :=
    parametricContraction_existsUnique_fixedPoint (ι := s) (X := fun i ↦ X i.val)
      (F := fun i ↦ F i.val) hC₀ ha₀ hb₀ (fun i ↦ hMap i.val i.property)
        (fun i ↦ hLip i.val i.property)
  exact ⟨a₁, ha₁, r₁, hr₁, ha₁_le, hr₁_le, fun i hi a ha ↦ hfp ⟨i, hi⟩ a ha⟩

/-- Subset-indexed specialization of `parametricContraction_existsUnique_fixedPoint_lip` for
families defined over $i \in s \subseteq \iota$. -/
theorem parametricContraction_existsUnique_fixedPoint_on_lip [∀ i, CompleteSpace (X i)]
    {s : Set ι} {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ L₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hL₀ : 0 < L₀)
    (hMap : ∀ i ∈ s, ∀ x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i ∈ s, ∀ x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (hLipA : ∀ i ∈ s, ∀ x a a', ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ →
      ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|) :
    ∃ a₁ > 0, ∃ r₁ > 0, ∃ L₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      (∀ i ∈ s, ∀ a : ℝ, |a| ≤ a₁ → ∃! x : X i, ‖x‖ ≤ r₁ ∧ F i x a = x) ∧
      (∀ i ∈ s, ∀ (a : ℝ) (x : X i), |a| ≤ a₁ → ‖x‖ ≤ r₁ → F i x a = x →
        ‖x‖ ≤ 4 * C₀ * |a|) ∧
      (∀ i ∈ s, ∀ (a a' : ℝ) (x x' : X i), |a| ≤ a₁ → |a'| ≤ a₁ →
        ‖x‖ ≤ r₁ → F i x a = x → ‖x'‖ ≤ r₁ → F i x' a' = x' →
        ‖x - x'‖ ≤ L₁ * |a - a'|) := by
  obtain ⟨a₁, ha₁, r₁, hr₁, L₁, hL₁, ha₁_le, hr₁_le, hfp, hamp, hlip⟩ :=
    parametricContraction_existsUnique_fixedPoint_lip (ι := s) (X := fun i ↦ X i.val)
      (F := fun i ↦ F i.val) hC₀ ha₀ hb₀ hL₀ (fun i ↦ hMap i.val i.property)
      (fun i ↦ hLip i.val i.property) (fun i ↦ hLipA i.val i.property)
  exact ⟨a₁, ha₁, r₁, hr₁, L₁, hL₁, ha₁_le, hr₁_le,
    fun i hi a ha ↦ hfp ⟨i, hi⟩ a ha,
    fun i hi a x ha hx hfix ↦ hamp ⟨i, hi⟩ a x ha hx hfix,
    fun i hi a a' x x' ha ha' hx hfix hx' hfix' ↦
      hlip ⟨i, hi⟩ a a' x x' ha ha' hx hfix hx' hfix'⟩

/-- Non-family specialization of `parametricContraction_existsUnique_fixedPoint` for a single
complete normed additive commutative group $E$. -/
theorem parametricContraction_existsUnique_fixedPoint_const {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {F : E → ℝ → E} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hMap : ∀ x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F x a - F x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) :
    ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      ∀ a : ℝ, |a| ≤ a₁ → ∃! x : E, ‖x‖ ≤ r₁ ∧ F x a = x := by
  obtain ⟨a₁, ha₁, r₁, hr₁, ha₁_le, hr₁_le, hfp⟩ :=
    parametricContraction_existsUnique_fixedPoint (ι := Unit) (X := fun _ ↦ E) (F := fun _ ↦ F)
      hC₀ ha₀ hb₀ (fun _ ↦ hMap) (fun _ ↦ hLip)
  exact ⟨a₁, ha₁, r₁, hr₁, ha₁_le, hr₁_le, fun a ha ↦ hfp () a ha⟩

/-- Non-family specialization of `parametricContraction_existsUnique_fixedPoint_lip` for a single
complete normed additive commutative group $E$. -/
theorem parametricContraction_existsUnique_fixedPoint_const_lip {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {F : E → ℝ → E} {C₀ a₀ b₀ L₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hL₀ : 0 < L₀)
    (hMap : ∀ x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F x a - F x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (hLipA : ∀ x a a', ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ →
      ‖F x a - F x a'‖ ≤ L₀ * |a - a'|) :
    ∃ a₁ > 0, ∃ r₁ > 0, ∃ L₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      (∀ a : ℝ, |a| ≤ a₁ → ∃! x : E, ‖x‖ ≤ r₁ ∧ F x a = x) ∧
      (∀ (a : ℝ) (x : E), |a| ≤ a₁ → ‖x‖ ≤ r₁ → F x a = x → ‖x‖ ≤ 4 * C₀ * |a|) ∧
      (∀ (a a' : ℝ) (x x' : E), |a| ≤ a₁ → |a'| ≤ a₁ →
        ‖x‖ ≤ r₁ → F x a = x → ‖x'‖ ≤ r₁ → F x' a' = x' →
        ‖x - x'‖ ≤ L₁ * |a - a'|) := by
  obtain ⟨a₁, ha₁, r₁, hr₁, L₁, hL₁, ha₁_le, hr₁_le, hfp, hamp, hlip⟩ :=
    parametricContraction_existsUnique_fixedPoint_lip (ι := Unit) (X := fun _ ↦ E)
      (F := fun _ ↦ F) hC₀ ha₀ hb₀ hL₀ (fun _ ↦ hMap) (fun _ ↦ hLip) (fun _ ↦ hLipA)
  exact ⟨a₁, ha₁, r₁, hr₁, L₁, hL₁, ha₁_le, hr₁_le,
    fun a ha ↦ hfp () a ha,
    fun a x ha hx hfix ↦ hamp () a x ha hx hfix,
    fun a a' x x' ha ha' hx hfix hx' hfix' ↦ hlip () a a' x x' ha ha' hx hfix hx' hfix'⟩

end FixedPointExistence

section Selector

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, CompleteSpace (X i)]

/-- Canonical noncomputable selector returning the unique fixed point of $F_i(\cdot, a)$ in
$\overline{B}(0, r_1(C_0, b_0))$ for each $i : \iota$ and $|a| \le a_1(C_0, a_0, b_0)$. -/
@[expose]
noncomputable def parametricFixedPt {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) : X i :=
  Classical.choose
    (parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha).exists

/-- Definitional equality unfolding `parametricFixedPt`. -/
lemma parametricFixedPt_def {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    parametricFixedPt hC₀ hb₀ hMap hLip i a ha =
      Classical.choose
        (parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha).exists :=
  rfl

/-- `parametricFixedPt` lies in $\overline{B}(0, r_1)$ and solves $F_i(x, a) = x$. -/
lemma parametricFixedPt_spec {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    ‖parametricFixedPt hC₀ hb₀ hMap hLip i a ha‖ ≤ parametricContractionRadius C₀ b₀ ∧
      F i (parametricFixedPt hC₀ hb₀ hMap hLip i a ha) a =
        parametricFixedPt hC₀ hb₀ hMap hLip i a ha :=
  Classical.choose_spec
    (parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha).exists

/-- Norm bound $\|x_i^a\| \le r_1(C_0, b_0)$ for `parametricFixedPt`. -/
lemma parametricFixedPt_norm_le {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    ‖parametricFixedPt hC₀ hb₀ hMap hLip i a ha‖ ≤ parametricContractionRadius C₀ b₀ :=
  (parametricFixedPt_spec hC₀ hb₀ hMap hLip i a ha).1

/-- Closed-ball membership for `parametricFixedPt`. -/
lemma parametricFixedPt_mem_closedBall {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    parametricFixedPt hC₀ hb₀ hMap hLip i a ha ∈
      Metric.closedBall (0 : X i) (parametricContractionRadius C₀ b₀) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact parametricFixedPt_norm_le hC₀ hb₀ hMap hLip i a ha

/-- Fixed-point equation $F_i(x_i^a, a) = x_i^a$ for `parametricFixedPt`. -/
lemma parametricFixedPt_isFixedPt {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    F i (parametricFixedPt hC₀ hb₀ hMap hLip i a ha) a =
      parametricFixedPt hC₀ hb₀ hMap hLip i a ha :=
  (parametricFixedPt_spec hC₀ hb₀ hMap hLip i a ha).2

/-- Uniqueness characterization of `parametricFixedPt` in $\overline{B}(0, r_1)$. -/
theorem parametricFixedPt_unique {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    {i : ι} {a : ℝ} (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    {x : X i} (hx : ‖x‖ ≤ parametricContractionRadius C₀ b₀) (hfix : F i x a = x) :
    x = parametricFixedPt hC₀ hb₀ hMap hLip i a ha :=
  (parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha).unique
    ⟨hx, hfix⟩ (parametricFixedPt_spec hC₀ hb₀ hMap hLip i a ha)

/-- Linear amplitude bound $\|x_i^a\| \le 4 C_0 |a|$ for `parametricFixedPt`. -/
theorem parametricFixedPt_norm_le_mul_abs {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (a : ℝ) (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    ‖parametricFixedPt hC₀ hb₀ hMap hLip i a ha‖ ≤ 4 * C₀ * |a| :=
  parametricContraction_norm_fixedPt_le hC₀ hMap ha
    (parametricFixedPt_norm_le hC₀ hb₀ hMap hLip i a ha)
    (parametricFixedPt_isFixedPt hC₀ hb₀ hMap hLip i a ha)

/-- Parameter-Lipschitz stability of `parametricFixedPt` with explicit constant $4 L_0$:
$\|x_i^a - x_i^{a'}\| \le 4 L_0 |a - a'|$. -/
theorem parametricFixedPt_lip {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ L₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (hLipA : ∀ i x a a', ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ →
      ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|)
    (i : ι) {a a' : ℝ}
    (ha : |a| ≤ parametricContractionParamBound C₀ a₀ b₀)
    (ha' : |a'| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    ‖parametricFixedPt hC₀ hb₀ hMap hLip i a ha -
        parametricFixedPt hC₀ hb₀ hMap hLip i a' ha'‖ ≤ 4 * L₀ * |a - a'| :=
  parametricContraction_norm_sub_fixedPt_le hC₀ hLip hLipA ha ha'
    (parametricFixedPt_norm_le hC₀ hb₀ hMap hLip i a ha)
    (parametricFixedPt_isFixedPt hC₀ hb₀ hMap hLip i a ha)
    (parametricFixedPt_norm_le hC₀ hb₀ hMap hLip i a' ha')
    (parametricFixedPt_isFixedPt hC₀ hb₀ hMap hLip i a' ha')

/-- At parameter $a = 0$, `parametricFixedPt` vanishes identically: $x_i^0 = 0$. -/
@[simp, grind =]
theorem parametricFixedPt_zero {F : ∀ i, X i → ℝ → X i} {C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
    (hMap : ∀ i x a, ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ i x x' a, ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
      ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (i : ι) (ha0 : |(0 : ℝ)| ≤ parametricContractionParamBound C₀ a₀ b₀) :
    parametricFixedPt hC₀ hb₀ hMap hLip i 0 ha0 = 0 := by
  have hle := parametricFixedPt_norm_le_mul_abs hC₀ hb₀ hMap hLip i 0 ha0
  rw [abs_zero, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end Selector

section Witnesses

/-- Positive concrete witness on $\mathbb{R}$: the quadratic map $F(x, a) = a + x^2$ satisfies
all hypotheses with $C_0 = a_0 = b_0 = L_0 = 1$, giving thresholds $r_1 = \frac{1}{4}$ and
$a_1 = \frac{1}{8}$, unique fixed points on $[-1/4, 1/4]$ for $|a| \le \frac{1}{8}$ with
$|x| \le 4 |a|$ and $|x - x'| \le 4 |a - a'|$, and exact value $x = \frac{1}{8}$ at
$a = \frac{7}{64}$. -/
theorem realQuadMap_existsUnique_fixedPoint :
    let F : Unit → ℝ → ℝ → ℝ := fun _ x a ↦ a + x ^ 2
    parametricContractionRadius 1 1 = 1 / 4 ∧
      parametricContractionParamBound 1 1 1 = 1 / 8 ∧
      (∃ (hMap : ∀ i x a, ‖x‖ ≤ (1 : ℝ) → |a| ≤ 1 → ‖F i x a‖ ≤ 1 * (|a| + ‖x‖ ^ 2))
        (hLip : ∀ i x x' a, ‖x‖ ≤ (1 : ℝ) → ‖x'‖ ≤ 1 → |a| ≤ 1 →
          ‖F i x a - F i x' a‖ ≤ 1 * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖),
        (∀ i x a a', ‖x‖ ≤ (1 : ℝ) → |a| ≤ 1 → |a'| ≤ 1 →
          ‖F i x a - F i x a'‖ ≤ 1 * |a - a'|) ∧
        (∀ a : ℝ, |a| ≤ 1 / 8 → ∃! x : ℝ, |x| ≤ 1 / 4 ∧ a + x ^ 2 = x) ∧
        (∀ (a : ℝ) (ha : |a| ≤ parametricContractionParamBound 1 1 1),
          |parametricFixedPt zero_lt_one zero_lt_one hMap hLip () a ha| ≤ 4 * |a|) ∧
        (∀ (a a' : ℝ) (ha : |a| ≤ parametricContractionParamBound 1 1 1)
            (ha' : |a'| ≤ parametricContractionParamBound 1 1 1),
          |parametricFixedPt zero_lt_one zero_lt_one hMap hLip () a ha -
              parametricFixedPt zero_lt_one zero_lt_one hMap hLip () a' ha'| ≤
            4 * |a - a'|) ∧
        (∀ (ha0 : |(0 : ℝ)| ≤ parametricContractionParamBound 1 1 1),
          parametricFixedPt zero_lt_one zero_lt_one hMap hLip () 0 ha0 = 0) ∧
        (∀ (ha7 : |(7 / 64 : ℝ)| ≤ parametricContractionParamBound 1 1 1),
          parametricFixedPt zero_lt_one zero_lt_one hMap hLip () (7 / 64) ha7 = 1 / 8)) := by
  intro F
  have hr₁ : parametricContractionRadius 1 1 = 1 / 4 := by
    rw [parametricContractionRadius_def]
    norm_num
  have ha₁ : parametricContractionParamBound 1 1 1 = 1 / 8 := by
    rw [parametricContractionParamBound_def, hr₁]
    norm_num
  have hMap : ∀ i x a, ‖x‖ ≤ (1 : ℝ) → |a| ≤ 1 → ‖F i x a‖ ≤ 1 * (|a| + ‖x‖ ^ 2) := by
    intro _ x a _ _
    simp only [F, Real.norm_eq_abs, one_mul]
    exact (abs_add_le a (x ^ 2)).trans_eq (by rw [abs_of_nonneg (sq_nonneg x), sq_abs])
  have hLip : ∀ i x x' a, ‖x‖ ≤ (1 : ℝ) → ‖x'‖ ≤ 1 → |a| ≤ 1 →
      ‖F i x a - F i x' a‖ ≤ 1 * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖ := by
    intro _ x x' a _ _ _
    simp only [F, Real.norm_eq_abs, one_mul]
    have hdiff : (a + x ^ 2) - (a + x' ^ 2) = (x + x') * (x - x') := by ring
    rw [hdiff, abs_mul]
    have htri : |x + x'| ≤ |x| + |x'| + |a| :=
      (abs_add_le x x').trans (by linarith [abs_nonneg a])
    exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
  have hLipA : ∀ i x a a', ‖x‖ ≤ (1 : ℝ) → |a| ≤ 1 → |a'| ≤ 1 →
      ‖F i x a - F i x a'‖ ≤ 1 * |a - a'| := by
    intro _ x a a' _ _ _
    simp only [F, Real.norm_eq_abs, one_mul]
    have hdiff : (a + x ^ 2) - (a' + x ^ 2) = a - a' := by ring
    rw [hdiff]
  refine ⟨hr₁, ha₁, hMap, hLip, hLipA, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : |a| ≤ parametricContractionParamBound 1 1 1 := ha₁ ▸ ha
    simpa [F, Real.norm_eq_abs, hr₁] using
      parametricContraction_existsUnique_fixedPoint_at zero_lt_one zero_lt_one hMap hLip () ha'
  · intro a ha
    simpa [Real.norm_eq_abs] using
      parametricFixedPt_norm_le_mul_abs zero_lt_one zero_lt_one hMap hLip () a ha
  · intro a a' ha ha'
    simpa [Real.norm_eq_abs] using
      parametricFixedPt_lip zero_lt_one zero_lt_one hMap hLip hLipA () ha ha'
  · intro ha0
    simp
  · intro ha7
    symm
    apply parametricFixedPt_unique zero_lt_one zero_lt_one hMap hLip ha7
    · rw [Real.norm_eq_abs, hr₁]
      norm_num
    · simp only [F]
      norm_num

/-- Sharpness witness for parameter smallness: the same quadratic map $F(x, a) = a + x^2$
satisfies all assumptions with $C_0 = a_0 = b_0 = 1$, yet whenever $a > \frac{1}{4}$ (including
$a = \frac{1}{2} \le a_0$), the equation $a + x^2 = x$ has no real fixed point at all. -/
theorem realQuadMap_not_exists_fixedPoint_of_gt_quarter {a : ℝ} (ha : 1 / 4 < a) :
    ¬ ∃ x : ℝ, a + x ^ 2 = x := by
  rintro ⟨x, hx⟩
  have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Sharpness witness for the ball restriction in uniqueness: for $F(x, a) = a + x^2$ with
$C_0 = a_0 = b_0 = 1$ at parameter $a = 0$, both $x = 0$ and $x = 1$ are fixed points in
$\overline{B}(0, b_0) = [-1, 1]$ with $0 \ne 1$ and $|1| > r_1 = \frac{1}{4}$, so uniqueness fails
on the full ambient ball $\overline{B}(0, b_0)$. -/
theorem realQuadMap_exists_two_fixedPoints_at_zero :
    ∃ x y : ℝ, x ∈ Metric.closedBall (0 : ℝ) 1 ∧ y ∈ Metric.closedBall (0 : ℝ) 1 ∧
      (0 : ℝ) + x ^ 2 = x ∧ (0 : ℝ) + y ^ 2 = y ∧ x ≠ y ∧
      parametricContractionRadius 1 1 < |y| := by
  refine ⟨0, 1, ?_, ?_, by norm_num, by norm_num, zero_ne_one, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    norm_num
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    norm_num
  · rw [parametricContractionRadius_def]
    norm_num

end Witnesses

end FixedPoint
