module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Fixed-or-Box Disjunctive Linearizations and Binary Selection Sums

Reusable mixed-integer optimization infrastructure for Balas conditional fixed-or-box
disjunctive couplings (`z = 0 → x = xFix`, `z = 1 → x ∈ [l, u]`), their symmetric Big-$M$
specializations (`z = 1 → |x| ≤ M`), exact disjunctive convex hull characterizations on
`z ∈ [0, 1]`, and finite-subset binary selection sums with discrete global minimum attainment.

## Main declarations

- **Conditional fixed-or-box & symmetric couplings**: `Optimization.IsConditionalBox`,
  `Optimization.IsConditionalSymBox`, `Optimization.isConditionalSymBox_iff_isConditionalBox`,
  `Optimization.isConditionalBox_zero_fix_iff`, `Optimization.isConditionalBox_zero_iff`,
  `Optimization.IsConditionalBox.eq_of_zero`, `Optimization.isConditionalBox_self_zero`,
  `Optimization.isConditionalBox_one_iff`, `Optimization.IsConditionalBox.mem_Icc_of_one`,
  `Optimization.isConditionalBox_iff_of_isBinary`, `Optimization.isConditionalSymBox_zero_iff`,
  `Optimization.isConditionalSymBox_one_iff`, `Optimization.isConditionalSymBox_iff_of_isBinary`,
  `Optimization.IsConditionalBox.mem_Icc_div_of_pos`,
  `Optimization.not_isConditionalBox_one_of_lt`, `Optimization.IsConditionalBox.mono`,
  `Optimization.IsConditionalSymBox.mono`.
- **Balas disjunctive convex hull exactness & fractional interiority**:
  `Optimization.convex_conditionalBoxSet`, `Optimization.convex_conditionalBoxPairSet`,
  `Optimization.convexHull_conditionalBox_eq`, `Optimization.convexHull_conditionalBox_pair_eq`,
  `Optimization.conditionalBoxSet_eq_singleton_of_lt`,
  `Optimization.exists_isConditionalBox_half_ne_iff`,
  `Optimization.exists_fractional_isConditionalBox`,
  `Optimization.exists_isConditionalBox_half_notMem_Icc`.
- **Finite-subset binary selection sums & global attainment**: `Optimization.binarySelectionSum`,
  `Optimization.binarySelectionSum_zero`, `Optimization.binarySelectionSum_one`,
  `Optimization.binarySelectionSum_nonneg`, `Optimization.binarySelectionSum_le_card`,
  `Optimization.binarySelectionSum_mono`, `Optimization.binaryActiveSet`,
  `Optimization.binarySelectionSum_eq_card_binaryActiveSet`,
  `Optimization.binarySelectionSum_eq_card_filter`, `Optimization.binarySelectionSum_nat_val`,
  `Optimization.binarySelectionSum_eq_zero_iff`,
  `Optimization.one_le_binarySelectionSum_of_exists_ne_zero`,
  `Optimization.exists_isMinOn_binarySelectionSum`, `Optimization.lpRelax_binarySelectionSum_le`,
  `Optimization.isMinOn_binarySelectionSum_of_lpRelax`.
- **Non-vacuity & sharpness witnesses**: single-state and coupled two-state hull points,
  empty-box collapse, and a strict LP-to-IP minimum gap on coupled conditional-box systems.

## References

* Mohammadreza Iranpour, Mohammad Rasoul Narimani, *Designing Sparse AC False Data Injection
  Attack*, arXiv:2409.18331 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Conditional fixed-or-box and symmetric fixed-or-Big-$M$ systems -/

section ConditionalBox

/-- Balas conditional fixed-or-box linear coupling between a continuous variable `x : ℝ` and a
switch `z : ℝ` with reference value `xFix` and active bounds `[l, u]`:
`l * z + (1 - z) * xFix ≤ x` and `x ≤ u * z + (1 - z) * xFix`. -/
def IsConditionalBox (l u xFix x z : ℝ) : Prop :=
  l * z + (1 - z) * xFix ≤ x ∧ x ≤ u * z + (1 - z) * xFix

lemma isConditionalBox_def (l u xFix x z : ℝ) :
    IsConditionalBox l u xFix x z =
      (l * z + (1 - z) * xFix ≤ x ∧ x ≤ u * z + (1 - z) * xFix) := rfl

@[simp, grind =]
lemma isConditionalBox_iff (l u xFix x z : ℝ) :
    IsConditionalBox l u xFix x z ↔
      l * z + (1 - z) * xFix ≤ x ∧ x ≤ u * z + (1 - z) * xFix := Iff.rfl

/-- Symmetric conditional fixed-or-Big-$M$ linear coupling between `x : ℝ` and `z : ℝ` with
reference value `xFix` and symmetric active bound `M`:
`-M * z + (1 - z) * xFix ≤ x` and `x ≤ M * z + (1 - z) * xFix`. -/
def IsConditionalSymBox (M xFix x z : ℝ) : Prop :=
  -M * z + (1 - z) * xFix ≤ x ∧ x ≤ M * z + (1 - z) * xFix

lemma isConditionalSymBox_def (M xFix x z : ℝ) :
    IsConditionalSymBox M xFix x z =
      (-M * z + (1 - z) * xFix ≤ x ∧ x ≤ M * z + (1 - z) * xFix) := rfl

@[simp, grind =]
lemma isConditionalSymBox_iff (M xFix x z : ℝ) :
    IsConditionalSymBox M xFix x z ↔
      -M * z + (1 - z) * xFix ≤ x ∧ x ≤ M * z + (1 - z) * xFix := Iff.rfl

/-- `IsConditionalSymBox M xFix x z` coincides with `IsConditionalBox (-M) M xFix x z`. -/
theorem isConditionalSymBox_iff_isConditionalBox (M xFix x z : ℝ) :
    IsConditionalSymBox M xFix x z ↔ IsConditionalBox (-M) M xFix x z :=
  Iff.rfl

/-- When `xFix = 0`, `IsConditionalBox l u 0 x z` reduces to the semicontinuous box bounds
`l * z ≤ x ∧ x ≤ u * z`. -/
theorem isConditionalBox_zero_fix_iff (l u x z : ℝ) :
    IsConditionalBox l u 0 x z ↔ l * z ≤ x ∧ x ≤ u * z := by
  simp [isConditionalBox_iff]

/-- When `xFix = 0`, `IsConditionalSymBox M 0 x z` reduces to `-M * z ≤ x ∧ x ≤ M * z`. -/
theorem isConditionalSymBox_zero_fix_iff (M x z : ℝ) :
    IsConditionalSymBox M 0 x z ↔ -M * z ≤ x ∧ x ≤ M * z := by
  simp [isConditionalSymBox_iff]

/-- At `z = 0`, `IsConditionalBox l u xFix x 0` holds if and only if `x = xFix`. -/
theorem isConditionalBox_zero_iff (l u xFix x : ℝ) :
    IsConditionalBox l u xFix x 0 ↔ x = xFix := by
  simp only [isConditionalBox_iff, mul_zero, zero_add, sub_zero, one_mul]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- At `z = 0`, `IsConditionalBox l u xFix x 0` forces `x = xFix`. -/
theorem IsConditionalBox.eq_of_zero {l u xFix x : ℝ} (h : IsConditionalBox l u xFix x 0) :
    x = xFix :=
  (isConditionalBox_zero_iff l u xFix x).mp h

/-- The pinned pair `(xFix, 0)` always satisfies `IsConditionalBox l u xFix xFix 0`. -/
theorem isConditionalBox_self_zero (l u xFix : ℝ) :
    IsConditionalBox l u xFix xFix 0 :=
  (isConditionalBox_zero_iff l u xFix xFix).mpr rfl

/-- At `z = 1`, `IsConditionalBox l u xFix x 1` holds if and only if `x ∈ Set.Icc l u`. -/
theorem isConditionalBox_one_iff (l u xFix x : ℝ) :
    IsConditionalBox l u xFix x 1 ↔ x ∈ Set.Icc l u := by
  simp [isConditionalBox_iff, Set.mem_Icc]

/-- At `z = 1`, `IsConditionalBox l u xFix x 1` implies `x ∈ Set.Icc l u`. -/
theorem IsConditionalBox.mem_Icc_of_one {l u xFix x : ℝ} (h : IsConditionalBox l u xFix x 1) :
    x ∈ Set.Icc l u :=
  (isConditionalBox_one_iff l u xFix x).mp h

/-- Every `x ∈ Set.Icc l u` satisfies `IsConditionalBox l u xFix x 1`. -/
theorem isConditionalBox_of_mem_Icc_one {l u xFix x : ℝ} (hx : x ∈ Set.Icc l u) :
    IsConditionalBox l u xFix x 1 :=
  (isConditionalBox_one_iff l u xFix x).mpr hx

/-- Exact characterization of `IsConditionalBox` for binary switches `z ∈ {0, 1}`: either `z = 0`
and `x = xFix`, or `z = 1` and `x ∈ Set.Icc l u`. -/
theorem isConditionalBox_iff_of_isBinary {l u xFix x z : ℝ} (hz : IsBinary z) :
    IsConditionalBox l u xFix x z ↔ (z = 0 ∧ x = xFix) ∨ (z = 1 ∧ x ∈ Set.Icc l u) := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · rw [isConditionalBox_zero_iff]; simp
  · rw [isConditionalBox_one_iff]; simp

/-- At `z = 0`, `IsConditionalSymBox M xFix x 0` holds if and only if `x = xFix`. -/
theorem isConditionalSymBox_zero_iff (M xFix x : ℝ) :
    IsConditionalSymBox M xFix x 0 ↔ x = xFix :=
  isConditionalBox_zero_iff (-M) M xFix x

/-- At `z = 0`, `IsConditionalSymBox M xFix x 0` forces `x = xFix`. -/
theorem IsConditionalSymBox.eq_of_zero {M xFix x : ℝ} (h : IsConditionalSymBox M xFix x 0) :
    x = xFix :=
  (isConditionalSymBox_zero_iff M xFix x).mp h

/-- The pinned pair `(xFix, 0)` always satisfies `IsConditionalSymBox M xFix xFix 0`. -/
theorem isConditionalSymBox_self_zero (M xFix : ℝ) :
    IsConditionalSymBox M xFix xFix 0 :=
  isConditionalBox_self_zero (-M) M xFix

/-- At `z = 1`, `IsConditionalSymBox M xFix x 1` holds if and only if `x ∈ Set.Icc (-M) M`. -/
theorem isConditionalSymBox_one_iff_mem_Icc (M xFix x : ℝ) :
    IsConditionalSymBox M xFix x 1 ↔ x ∈ Set.Icc (-M) M :=
  isConditionalBox_one_iff (-M) M xFix x

/-- At `z = 1`, `IsConditionalSymBox M xFix x 1` holds if and only if `|x| ≤ M`. -/
theorem isConditionalSymBox_one_iff (M xFix x : ℝ) :
    IsConditionalSymBox M xFix x 1 ↔ |x| ≤ M := by
  rw [isConditionalSymBox_one_iff_mem_Icc, Set.mem_Icc, abs_le]

/-- At `z = 1`, `IsConditionalSymBox M xFix x 1` implies `x ∈ Set.Icc (-M) M`. -/
theorem IsConditionalSymBox.mem_Icc_of_one {M xFix x : ℝ} (h : IsConditionalSymBox M xFix x 1) :
    x ∈ Set.Icc (-M) M :=
  (isConditionalSymBox_one_iff_mem_Icc M xFix x).mp h

/-- At `z = 1`, `IsConditionalSymBox M xFix x 1` implies `|x| ≤ M`. -/
theorem IsConditionalSymBox.abs_le_of_one {M xFix x : ℝ} (h : IsConditionalSymBox M xFix x 1) :
    |x| ≤ M :=
  (isConditionalSymBox_one_iff M xFix x).mp h

/-- Exact characterization of `IsConditionalSymBox` for binary switches `z ∈ {0, 1}` in absolute
value form. -/
theorem isConditionalSymBox_iff_of_isBinary {M xFix x z : ℝ} (hz : IsBinary z) :
    IsConditionalSymBox M xFix x z ↔ (z = 0 ∧ x = xFix) ∨ (z = 1 ∧ |x| ≤ M) := by
  rw [isConditionalSymBox_iff_isConditionalBox, isConditionalBox_iff_of_isBinary hz,
    Set.mem_Icc, abs_le]

/-- Exact characterization of `IsConditionalSymBox` for binary switches `z ∈ {0, 1}` in symmetric
interval form `Set.Icc (-M) M`. -/
theorem isConditionalSymBox_iff_mem_Icc_of_isBinary {M xFix x z : ℝ} (hz : IsBinary z) :
    IsConditionalSymBox M xFix x z ↔ (z = 0 ∧ x = xFix) ∨ (z = 1 ∧ x ∈ Set.Icc (-M) M) :=
  isConditionalBox_iff_of_isBinary hz

/-- Perspective fiber recovery: whenever `0 < z` and `IsConditionalBox l u xFix x z` holds, the
de-interpolated state `(x - (1 - z) * xFix) / z` belongs to `Set.Icc l u`. -/
theorem IsConditionalBox.mem_Icc_div_of_pos {l u xFix x z : ℝ}
    (h : IsConditionalBox l u xFix x z) (hz : 0 < z) :
    (x - (1 - z) * xFix) / z ∈ Set.Icc l u := by
  rw [Set.mem_Icc, le_div_iff₀ hz, div_le_iff₀ hz]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Symmetric perspective fiber recovery: whenever `0 < z` and `IsConditionalSymBox M xFix x z`
holds, `(x - (1 - z) * xFix) / z ∈ Set.Icc (-M) M`. -/
theorem IsConditionalSymBox.mem_Icc_div_of_pos {M xFix x z : ℝ}
    (h : IsConditionalSymBox M xFix x z) (hz : 0 < z) :
    (x - (1 - z) * xFix) / z ∈ Set.Icc (-M) M :=
  IsConditionalBox.mem_Icc_div_of_pos h hz

/-- Any positive-switch solution `0 < z` of `IsConditionalBox l u xFix x z` forces `l ≤ u`. -/
theorem IsConditionalBox.le_of_pos {l u xFix x z : ℝ}
    (h : IsConditionalBox l u xFix x z) (hz : 0 < z) :
    l ≤ u := by
  have hmem := h.mem_Icc_div_of_pos hz
  exact hmem.1.trans hmem.2

/-- If `u < l` and `0 < z`, no `x : ℝ` satisfies `IsConditionalBox l u xFix x z`. -/
theorem not_isConditionalBox_of_lt_of_pos {l u xFix x z : ℝ} (hlu : u < l) (hz : 0 < z) :
    ¬ IsConditionalBox l u xFix x z :=
  fun h ↦ (h.le_of_pos hz).not_gt hlu

/-- Empty-box infeasibility at `z = 1`: if `u < l`, no `x : ℝ` satisfies
`IsConditionalBox l u xFix x 1`. -/
theorem not_isConditionalBox_one_of_lt {l u xFix x : ℝ} (hlu : u < l) :
    ¬ IsConditionalBox l u xFix x 1 :=
  not_isConditionalBox_of_lt_of_pos hlu zero_lt_one

/-- Negative-bound infeasibility at `z = 1`: if `M < 0`, no `x : ℝ` satisfies
`IsConditionalSymBox M xFix x 1`. -/
theorem not_isConditionalSymBox_one_of_neg {M xFix x : ℝ} (hM : M < 0) :
    ¬ IsConditionalSymBox M xFix x 1 :=
  not_isConditionalBox_one_of_lt (by linarith)

/-- Bound monotonicity for `IsConditionalBox`: widening `[l, u]` to `[l', u']` with `l' ≤ l` and
`u ≤ u'` preserves `IsConditionalBox` whenever `0 ≤ z`. -/
theorem IsConditionalBox.mono {l u l' u' xFix x z : ℝ}
    (h : IsConditionalBox l u xFix x z) (hl : l' ≤ l) (hu : u ≤ u') (hz : 0 ≤ z) :
    IsConditionalBox l' u' xFix x z :=
  ⟨by linarith [h.1, mul_le_mul_of_nonneg_right hl hz],
    by linarith [h.2, mul_le_mul_of_nonneg_right hu hz]⟩

/-- Bound monotonicity for `IsConditionalSymBox`: increasing `M` to `M'` preserves
`IsConditionalSymBox` whenever `0 ≤ z`. -/
theorem IsConditionalSymBox.mono {M M' xFix x z : ℝ}
    (h : IsConditionalSymBox M xFix x z) (hM : M ≤ M') (hz : 0 ≤ z) :
    IsConditionalSymBox M' xFix x z :=
  IsConditionalBox.mono h (neg_le_neg hM) hM hz

end ConditionalBox

/-! ### Balas disjunctive convex hull exactness and fractional interiority -/

section DisjunctiveConvexHull

private lemma isConditionalBox_combo {l u xFix x₁ z₁ x₂ z₂ a b : ℝ}
    (h₁ : IsConditionalBox l u xFix x₁ z₁) (h₂ : IsConditionalBox l u xFix x₂ z₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsConditionalBox l u xFix (a * x₁ + b * x₂) (a * z₁ + b * z₂) := by
  have hlo₁ : a * (l * z₁ + (1 - z₁) * xFix) ≤ a * x₁ := mul_le_mul_of_nonneg_left h₁.1 ha
  have hlo₂ : b * (l * z₂ + (1 - z₂) * xFix) ≤ b * x₂ := mul_le_mul_of_nonneg_left h₂.1 hb
  have hhi₁ : a * x₁ ≤ a * (u * z₁ + (1 - z₁) * xFix) := mul_le_mul_of_nonneg_left h₁.2 ha
  have hhi₂ : b * x₂ ≤ b * (u * z₂ + (1 - z₂) * xFix) := mul_le_mul_of_nonneg_left h₂.2 hb
  refine ⟨?_, ?_⟩
  · calc l * (a * z₁ + b * z₂) + (1 - (a * z₁ + b * z₂)) * xFix
        = l * (a * z₁ + b * z₂) + (a + b - (a * z₁ + b * z₂)) * xFix := by rw [← hab]
      _ = a * (l * z₁ + (1 - z₁) * xFix) + b * (l * z₂ + (1 - z₂) * xFix) := by ring
      _ ≤ a * x₁ + b * x₂ := add_le_add hlo₁ hlo₂
  · calc a * x₁ + b * x₂
        ≤ a * (u * z₁ + (1 - z₁) * xFix) + b * (u * z₂ + (1 - z₂) * xFix) :=
          add_le_add hhi₁ hhi₂
      _ = u * (a * z₁ + b * z₂) + (a + b - (a * z₁ + b * z₂)) * xFix := by ring
      _ = u * (a * z₁ + b * z₂) + (1 - (a * z₁ + b * z₂)) * xFix := by rw [hab]

/-- The continuous conditional fixed-or-box relaxation
`{(x, z) ∈ ℝ × ℝ | z ∈ [0, 1] ∧ IsConditionalBox l u xFix x z}` is convex. -/
theorem convex_conditionalBoxSet (l u xFix : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 1 ∧ IsConditionalBox l u xFix p.1 p.2} := by
  rintro ⟨x₁, z₁⟩ ⟨hz₁, hx₁⟩ ⟨x₂, z₂⟩ ⟨hz₂, hx₂⟩ a b ha hb hab
  refine ⟨(convex_Icc (0 : ℝ) 1) hz₁ hz₂ ha hb hab, ?_⟩
  exact isConditionalBox_combo hx₁ hx₂ ha hb hab

/-- The coupled two-state continuous relaxation on `(v, θ, z) ∈ ℝ × ℝ × ℝ` with `z ∈ [0, 1]`,
`IsConditionalBox vLo vHi vFix v z`, and `IsConditionalSymBox M θFix θ z` is convex. -/
theorem convex_conditionalBoxPairSet (vLo vHi M vFix θFix : ℝ) :
    Convex ℝ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc 0 1 ∧
      IsConditionalBox vLo vHi vFix q.1 q.2.2 ∧
      IsConditionalSymBox M θFix q.2.1 q.2.2} := by
  rintro ⟨v₁, θ₁, z₁⟩ ⟨hz₁, hv₁, hθ₁⟩ ⟨v₂, θ₂, z₂⟩ ⟨hz₂, hv₂, hθ₂⟩ a b ha hb hab
  exact ⟨(convex_Icc (0 : ℝ) 1) hz₁ hz₂ ha hb hab,
    isConditionalBox_combo hv₁ hv₂ ha hb hab,
    isConditionalBox_combo hθ₁ hθ₂ ha hb hab⟩

/-- Balas Disjunctive Convex Hull Exactness (single continuous variable): the convex hull of the
fixed-or-box disjunction `{(xFix, 0)} ∪ ([l, u] × {1})` in `ℝ × ℝ` coincides with the continuous
linear relaxation `{p | p.2 ∈ [0, 1] ∧ IsConditionalBox l u xFix p.1 p.2}`. -/
theorem convexHull_conditionalBox_eq (l u xFix : ℝ) :
    convexHull ℝ ({(xFix, (0 : ℝ))} ∪ (Set.Icc l u ×ˢ {(1 : ℝ)})) =
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 1 ∧ IsConditionalBox l u xFix p.1 p.2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_conditionalBoxSet l u xFix)
    rintro ⟨x, z⟩ (h0 | ⟨hx, hz⟩)
    · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      exact ⟨⟨le_rfl, zero_le_one⟩, isConditionalBox_self_zero l u x⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨⟨zero_le_one, le_rfl⟩, isConditionalBox_of_mem_Icc_one hx⟩
  · rintro ⟨x, z⟩ ⟨⟨hz0, hz1⟩, hbox⟩
    dsimp only at hz0 hz1 hbox
    rcases eq_or_lt_of_le hz0 with hz0_eq | hzpos
    · subst hz0_eq
      rw [hbox.eq_of_zero]
      exact subset_convexHull ℝ _ (Or.inl rfl)
    · set y : ℝ := (x - (1 - z) * xFix) / z
      have hy : y ∈ Set.Icc l u := hbox.mem_Icc_div_of_pos hzpos
      have hmem0 : (xFix, (0 : ℝ)) ∈
          convexHull ℝ ({(xFix, (0 : ℝ))} ∪ (Set.Icc l u ×ˢ {(1 : ℝ)})) :=
        subset_convexHull ℝ _ (Or.inl rfl)
      have hmem1 : (y, (1 : ℝ)) ∈
          convexHull ℝ ({(xFix, (0 : ℝ))} ∪ (Set.Icc l u ×ˢ {(1 : ℝ)})) :=
        subset_convexHull ℝ _ (Or.inr ⟨hy, rfl⟩)
      have hcombo :=
        (convex_convexHull ℝ _) hmem0 hmem1 (sub_nonneg.mpr hz1) hz0 (sub_add_cancel 1 z)
      have hcombEq : (1 - z) • (xFix, (0 : ℝ)) + z • (y, (1 : ℝ)) = (x, z) := by
        ext
        · dsimp [y]
          have hzne : z ≠ 0 := hzpos.ne'
          field_simp [hzne]
          ring
        · simp
      rwa [hcombEq] at hcombo

/-- Balas Disjunctive Convex Hull Exactness (coupled two-state system): the convex hull of
`{(vFix, θFix, 0)} ∪ ([vLo, vHi] × [-M, M] × {1})` in `ℝ × ℝ × ℝ` coincides with the coupled
continuous linear relaxation defined by `z ∈ [0, 1]`, `IsConditionalBox vLo vHi vFix v z`, and
`IsConditionalSymBox M θFix θ z`. -/
theorem convexHull_conditionalBox_pair_eq (vLo vHi M vFix θFix : ℝ) :
    convexHull ℝ ({(vFix, θFix, (0 : ℝ))} ∪
        (Set.Icc vLo vHi ×ˢ Set.Icc (-M) M ×ˢ {(1 : ℝ)})) =
      {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc 0 1 ∧
        IsConditionalBox vLo vHi vFix q.1 q.2.2 ∧
        IsConditionalSymBox M θFix q.2.1 q.2.2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_conditionalBoxPairSet vLo vHi M vFix θFix)
    rintro ⟨v, θ, z⟩ (h0 | ⟨hv, hθ, hz⟩)
    · rw [Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨le_rfl, zero_le_one⟩,
        isConditionalBox_self_zero vLo vHi v,
        isConditionalSymBox_self_zero M θ⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨⟨zero_le_one, le_rfl⟩,
        isConditionalBox_of_mem_Icc_one hv,
        isConditionalBox_of_mem_Icc_one hθ⟩
  · rintro ⟨v, θ, z⟩ ⟨⟨hz0, hz1⟩, hvBox, hθBox⟩
    dsimp only at hz0 hz1 hvBox hθBox
    rcases eq_or_lt_of_le hz0 with hz0_eq | hzpos
    · subst hz0_eq
      rw [hvBox.eq_of_zero, hθBox.eq_of_zero]
      exact subset_convexHull ℝ _ (Or.inl rfl)
    · set v₁ : ℝ := (v - (1 - z) * vFix) / z
      set θ₁ : ℝ := (θ - (1 - z) * θFix) / z
      have hv₁ : v₁ ∈ Set.Icc vLo vHi := hvBox.mem_Icc_div_of_pos hzpos
      have hθ₁ : θ₁ ∈ Set.Icc (-M) M := hθBox.mem_Icc_div_of_pos hzpos
      have hmem0 : (vFix, θFix, (0 : ℝ)) ∈ convexHull ℝ
          ({(vFix, θFix, (0 : ℝ))} ∪ (Set.Icc vLo vHi ×ˢ Set.Icc (-M) M ×ˢ {(1 : ℝ)})) :=
        subset_convexHull ℝ _ (Or.inl rfl)
      have hmem1 : (v₁, θ₁, (1 : ℝ)) ∈ convexHull ℝ
          ({(vFix, θFix, (0 : ℝ))} ∪ (Set.Icc vLo vHi ×ˢ Set.Icc (-M) M ×ˢ {(1 : ℝ)})) :=
        subset_convexHull ℝ _ (Or.inr ⟨hv₁, hθ₁, rfl⟩)
      have hcombo :=
        (convex_convexHull ℝ _) hmem0 hmem1 (sub_nonneg.mpr hz1) hz0 (sub_add_cancel 1 z)
      have hcombEq :
          (1 - z) • (vFix, θFix, (0 : ℝ)) + z • (v₁, θ₁, (1 : ℝ)) = (v, θ, z) := by
        have hzne : z ≠ 0 := hzpos.ne'
        ext
        · dsimp [v₁]; field_simp [hzne]; ring
        · dsimp [θ₁]; field_simp [hzne]; ring
        · simp
      rwa [hcombEq] at hcombo

/-- When `u < l`, the active box `[l, u]` is empty and the conditional-box relaxation collapses to
the singleton `{(xFix, 0)}`. -/
theorem conditionalBoxSet_eq_singleton_of_lt {l u : ℝ} (hlu : u < l) (xFix : ℝ) :
    {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 1 ∧ IsConditionalBox l u xFix p.1 p.2} =
      {(xFix, (0 : ℝ))} := by
  ext ⟨x, z⟩
  simp only [Set.mem_ofPred, Set.mem_Icc, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hz0, _⟩, hbox⟩
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · exact ⟨hbox.eq_of_zero, rfl⟩
    · exact absurd hbox (not_isConditionalBox_of_lt_of_pos hlu hzpos)
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨le_rfl, zero_le_one⟩, isConditionalBox_self_zero l u x⟩

/-- Whenever `l ≤ u`, the lower-midpoint state `(l + xFix) / 2` satisfies `IsConditionalBox` at the
fractional switch `z = 1 / 2`. -/
theorem isConditionalBox_midpoint_left {l u xFix : ℝ} (hlu : l ≤ u) :
    IsConditionalBox l u xFix ((l + xFix) / 2) (1 / 2) := by
  rw [isConditionalBox_iff]
  exact ⟨by linarith, by linarith⟩

/-- Whenever `l ≤ u`, the upper-midpoint state `(u + xFix) / 2` satisfies `IsConditionalBox` at the
fractional switch `z = 1 / 2`. -/
theorem isConditionalBox_midpoint_right {l u xFix : ℝ} (hlu : l ≤ u) :
    IsConditionalBox l u xFix ((u + xFix) / 2) (1 / 2) := by
  rw [isConditionalBox_iff]
  exact ⟨by linarith, by linarith⟩

/-- Exact characterization of nontrivial fractional feasibility at `z = 1 / 2`: there exists
`x ≠ xFix` satisfying `IsConditionalBox l u xFix x (1 / 2)` if and only if `l ≤ u` and the
disjunction is non-degenerate (`xFix < l ∨ u < xFix ∨ l < u`). -/
theorem exists_isConditionalBox_half_ne_iff (l u xFix : ℝ) :
    (∃ x : ℝ, IsConditionalBox l u xFix x (1 / 2) ∧ x ≠ xFix) ↔
      l ≤ u ∧ (xFix < l ∨ u < xFix ∨ l < u) := by
  constructor
  · rintro ⟨x, hbox, hne⟩
    have hlu : l ≤ u := hbox.le_of_pos (by norm_num)
    refine ⟨hlu, ?_⟩
    by_contra hdeg
    push Not at hdeg
    rw [isConditionalBox_iff] at hbox
    exact hne (by linarith)
  · rintro ⟨hlu, hndeg⟩
    rcases ne_or_eq xFix l with hlne | rfl
    · refine ⟨(l + xFix) / 2, isConditionalBox_midpoint_left hlu, ?_⟩
      intro heq
      exact hlne (by linarith)
    · refine ⟨(u + xFix) / 2, isConditionalBox_midpoint_right hlu, ?_⟩
      rcases hndeg with hlt | hgt | hlu_lt <;> [linarith; linarith; skip]
      intro heq
      linarith

/-- Strict LP-relaxation interiority: whenever `l ≤ u` and `xFix < l ∨ u < xFix ∨ l < u`, there
exists a continuous-relaxation solution `(x, z)` with `z ∈ [0, 1]`, `¬ IsBinary z`,
`IsConditionalBox l u xFix x z`, and `x ≠ xFix`. -/
theorem exists_fractional_isConditionalBox {l u xFix : ℝ}
    (hlu : l ≤ u) (hndeg : xFix < l ∨ u < xFix ∨ l < u) :
    ∃ x z : ℝ, z ∈ Set.Icc 0 1 ∧ ¬ IsBinary z ∧ IsConditionalBox l u xFix x z ∧ x ≠ xFix := by
  obtain ⟨x, hbox, hne⟩ := (exists_isConditionalBox_half_ne_iff l u xFix).mpr ⟨hlu, hndeg⟩
  refine ⟨x, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, hbox, hne⟩
  rw [isBinary_iff]
  norm_num

/-- Whenever `l ≤ u` and `xFix ∉ Set.Icc l u`, there exists a midpoint relaxation solution at
`z = 1 / 2` lying strictly outside both `{xFix}` and the active box `[l, u]`. -/
theorem exists_isConditionalBox_half_notMem_Icc {l u xFix : ℝ}
    (hlu : l ≤ u) (hout : xFix ∉ Set.Icc l u) :
    ∃ x : ℝ, IsConditionalBox l u xFix x (1 / 2) ∧ x ≠ xFix ∧ x ∉ Set.Icc l u := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hout
  rcases hout with hlt | hgt
  · refine ⟨(l + xFix) / 2, isConditionalBox_midpoint_left hlu, by linarith, ?_⟩
    rw [Set.mem_Icc]
    intro hmem
    linarith [hmem.1]
  · refine ⟨(u + xFix) / 2, isConditionalBox_midpoint_right hlu, by linarith, ?_⟩
    rw [Set.mem_Icc]
    intro hmem
    linarith [hmem.2]

end DisjunctiveConvexHull

/-! ### Finite-subset binary selection sums and discrete global attainment -/

section BinarySelectionSum

variable {ι γ : Type*}

/-- Sum `∑ i ∈ s, z i` of selection variables over a finite index subset `s : Finset ι`. -/
def binarySelectionSum (s : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, z i

lemma binarySelectionSum_def (s : Finset ι) (z : ι → ℝ) :
    binarySelectionSum s z = ∑ i ∈ s, z i := rfl

@[simp, grind =]
lemma binarySelectionSum_apply (s : Finset ι) (z : ι → ℝ) :
    binarySelectionSum s z = ∑ i ∈ s, z i := rfl

lemma binarySelectionSum_empty (z : ι → ℝ) :
    binarySelectionSum (∅ : Finset ι) z = 0 := by
  simp [binarySelectionSum_apply]

/-- The binary selection sum of the zero vector vanishes. -/
theorem binarySelectionSum_zero (s : Finset ι) :
    binarySelectionSum s (0 : ι → ℝ) = 0 := by
  simp [binarySelectionSum_apply]

/-- The binary selection sum of the all-ones vector on `s` equals `(s.card : ℝ)`. -/
theorem binarySelectionSum_one (s : Finset ι) :
    binarySelectionSum s (1 : ι → ℝ) = (s.card : ℝ) := by
  simp [binarySelectionSum_apply]

/-- Additivity of `binarySelectionSum` in the selection vector. -/
theorem binarySelectionSum_add (s : Finset ι) (z w : ι → ℝ) :
    binarySelectionSum s (z + w) = binarySelectionSum s z + binarySelectionSum s w := by
  simp [binarySelectionSum_apply, Finset.sum_add_distrib]

/-- Nonnegativity of `binarySelectionSum` when `0 ≤ z i` on `s`. -/
theorem binarySelectionSum_nonneg {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    0 ≤ binarySelectionSum s z :=
  Finset.sum_nonneg hz

/-- Nonnegativity of `binarySelectionSum` on binary families. -/
theorem binarySelectionSum_nonneg_of_isBinary {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i)) :
    0 ≤ binarySelectionSum s z :=
  binarySelectionSum_nonneg fun i hi ↦ (hz i hi).nonneg

/-- Upper bound `binarySelectionSum s z ≤ s.card` whenever `z i ≤ 1` for all `i ∈ s`. -/
theorem binarySelectionSum_le_card {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, z i ≤ 1) :
    binarySelectionSum s z ≤ (s.card : ℝ) := by
  calc binarySelectionSum s z = ∑ i ∈ s, z i := rfl
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hz
    _ = (s.card : ℝ) := by simp

/-- Upper bound `binarySelectionSum s z ≤ s.card` on binary families. -/
theorem binarySelectionSum_le_card_of_isBinary {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i)) :
    binarySelectionSum s z ≤ (s.card : ℝ) :=
  binarySelectionSum_le_card fun i hi ↦ (hz i hi).le_one

/-- Pointwise monotonicity of `binarySelectionSum` on `s`. -/
theorem binarySelectionSum_mono {s : Finset ι} {z w : ι → ℝ}
    (h : ∀ i ∈ s, z i ≤ w i) :
    binarySelectionSum s z ≤ binarySelectionSum s w :=
  Finset.sum_le_sum h

/-- Subset monotonicity of `binarySelectionSum` for nonnegative coordinates. -/
theorem binarySelectionSum_subset {s t : Finset ι} {z : ι → ℝ}
    (hst : s ⊆ t) (hz : ∀ i ∈ t, 0 ≤ z i) :
    binarySelectionSum s z ≤ binarySelectionSum t z :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun i hit _ ↦ hz i hit

/-- Classical finite subset `{i ∈ s | z i = 1}` of active indices in `s`. -/
noncomputable def binaryActiveSet (s : Finset ι) (z : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ z i = 1) (Classical.decPred _) s

lemma binaryActiveSet_def (s : Finset ι) (z : ι → ℝ) :
    binaryActiveSet s z = @Finset.filter ι (fun i ↦ z i = 1) (Classical.decPred _) s := rfl

@[simp, grind =]
lemma mem_binaryActiveSet_iff {s : Finset ι} {z : ι → ℝ} {i : ι} :
    i ∈ binaryActiveSet s z ↔ i ∈ s ∧ z i = 1 := by
  simp [binaryActiveSet]

/-- `binaryActiveSet s z` is a subset of `s`. -/
theorem binaryActiveSet_subset (s : Finset ι) (z : ι → ℝ) :
    binaryActiveSet s z ⊆ s :=
  fun _ hi ↦ (mem_binaryActiveSet_iff.mp hi).1

/-- The cardinality of `binaryActiveSet s z` is at most `s.card`. -/
theorem card_binaryActiveSet_le (s : Finset ι) (z : ι → ℝ) :
    (binaryActiveSet s z).card ≤ s.card :=
  Finset.card_le_card (binaryActiveSet_subset s z)

/-- On binary families (`∀ i ∈ s, IsBinary (z i)`), `binarySelectionSum s z` equals the cardinality
of `binaryActiveSet s z` cast to `ℝ`. -/
theorem binarySelectionSum_eq_card_binaryActiveSet {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i)) :
    binarySelectionSum s z = ((binaryActiveSet s z).card : ℝ) := by
  classical
  have hfilter : s.filter (fun i ↦ z i = 1) = binaryActiveSet s z := by
    ext i
    simp [mem_binaryActiveSet_iff]
  rw [binarySelectionSum_apply, ← hfilter,
    ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ z i = 1)]
  have hact : ∑ i ∈ s.filter (fun i ↦ z i = 1), z i =
      ((s.filter (fun i ↦ z i = 1)).card : ℝ) := by
    calc ∑ i ∈ s.filter (fun i ↦ z i = 1), z i
        = ∑ _i ∈ s.filter (fun i ↦ z i = 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = ((s.filter (fun i ↦ z i = 1)).card : ℝ) := by simp
  have hinact : ∑ i ∈ s.filter (fun i ↦ ¬ z i = 1), z i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨his, hne1⟩ := Finset.mem_filter.mp hi
    exact (hz i his).eq_zero_of_ne_one hne1
  rw [hact, hinact, add_zero]

/-- Filter-cardinality form of `binarySelectionSum` on binary families under a decidable predicate
instance on `fun i ↦ z i = 1`. -/
theorem binarySelectionSum_eq_card_filter {s : Finset ι} {z : ι → ℝ}
    [DecidablePred fun i ↦ z i = 1] (hz : ∀ i ∈ s, IsBinary (z i)) :
    binarySelectionSum s z = ((s.filter fun i ↦ z i = 1).card : ℝ) := by
  rw [binarySelectionSum_eq_card_binaryActiveSet hz]
  congr 2
  ext i
  simp [mem_binaryActiveSet_iff]

/-- Integrality and cardinality bound: whenever `∀ i ∈ s, IsBinary (z i)`, there exists a natural
number `k ≤ s.card` such that `binarySelectionSum s z = (k : ℝ)`. -/
theorem binarySelectionSum_nat_val {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i)) :
    ∃ k : ℕ, k ≤ s.card ∧ binarySelectionSum s z = (k : ℝ) :=
  ⟨(binaryActiveSet s z).card, card_binaryActiveSet_le s z,
    binarySelectionSum_eq_card_binaryActiveSet hz⟩

/-- On binary families, `binarySelectionSum s z = 0` if and only if `z i = 0` for every `i ∈ s`. -/
theorem binarySelectionSum_eq_zero_iff {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i)) :
    binarySelectionSum s z = 0 ↔ ∀ i ∈ s, z i = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (hz i hi).nonneg

/-- On binary families, if `z i ≠ 0` for at least one `i ∈ s`, then `1 ≤ binarySelectionSum s z`. -/
theorem one_le_binarySelectionSum_of_exists_ne_zero {s : Finset ι} {z : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i)) (hne : ∃ i ∈ s, z i ≠ 0) :
    1 ≤ binarySelectionSum s z := by
  obtain ⟨i₀, hi₀, hzi₀⟩ := hne
  have hi₀Act : i₀ ∈ binaryActiveSet s z :=
    mem_binaryActiveSet_iff.mpr ⟨hi₀, (hz i₀ hi₀).eq_one_of_ne_zero hzi₀⟩
  have hpos : 1 ≤ (binaryActiveSet s z).card := Finset.one_le_card.mpr ⟨i₀, hi₀Act⟩
  rw [binarySelectionSum_eq_card_binaryActiveSet hz]
  exact_mod_cast hpos

/-- Discrete Global Attainment Theorem: for any finite index set `s : Finset ι`, any continuous
carrier `γ`, and any feasibility relation `Feas : (ι → ℝ) → γ → Prop`, if at least one
binary-feasible pair `(z, y)` exists, then `binarySelectionSum s` attains its global minimum over
`{p : (ι → ℝ) × γ | (∀ i ∈ s, IsBinary (p.1 i)) ∧ Feas p.1 p.2}`. -/
theorem exists_isMinOn_binarySelectionSum (s : Finset ι) (Feas : (ι → ℝ) → γ → Prop)
    (hFeas : ∃ z y, (∀ i ∈ s, IsBinary (z i)) ∧ Feas z y) :
    ∃ zOpt yOpt, (∀ i ∈ s, IsBinary (zOpt i)) ∧ Feas zOpt yOpt ∧
      IsMinOn (fun p : (ι → ℝ) × γ ↦ binarySelectionSum s p.1)
        {p | (∀ i ∈ s, IsBinary (p.1 i)) ∧ Feas p.1 p.2} (zOpt, yOpt) := by
  classical
  obtain ⟨z₀, y₀, hz₀, hF₀⟩ := hFeas
  obtain ⟨k₀, _, hk₀⟩ := binarySelectionSum_nat_val hz₀
  have hex : ∃ n : ℕ, ∃ z y, (∀ i ∈ s, IsBinary (z i)) ∧ Feas z y ∧
      binarySelectionSum s z = (n : ℝ) := ⟨k₀, z₀, y₀, hz₀, hF₀, hk₀⟩
  obtain ⟨zOpt, yOpt, hzOpt, hFOpt, hsumOpt⟩ := Nat.find_spec hex
  refine ⟨zOpt, yOpt, hzOpt, hFOpt, ?_⟩
  rw [isMinOn_iff]
  rintro ⟨z, y⟩ ⟨hz, hF⟩
  obtain ⟨k, _, hk⟩ := binarySelectionSum_nat_val hz
  have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨z, y, hz, hF, hk⟩
  dsimp only
  rw [hsumOpt, hk]
  exact_mod_cast hle

/-- Continuous-relaxation lower bound: any minimizer `(zLP, yLP)` of `binarySelectionSum s` over
the unit-interval relaxation `{p | (∀ i ∈ s, p.1 i ∈ Set.Icc 0 1) ∧ Feas p.1 p.2}` has objective
value at most `binarySelectionSum s zIP` for every binary-feasible `(zIP, yIP)`. -/
theorem lpRelax_binarySelectionSum_le {s : Finset ι} {Feas : (ι → ℝ) → γ → Prop}
    {zLP zIP : ι → ℝ} {yLP yIP : γ}
    (hMinLP : IsMinOn (fun p : (ι → ℝ) × γ ↦ binarySelectionSum s p.1)
      {p | (∀ i ∈ s, p.1 i ∈ Set.Icc 0 1) ∧ Feas p.1 p.2} (zLP, yLP))
    (hzIP : ∀ i ∈ s, IsBinary (zIP i)) (hFeasIP : Feas zIP yIP) :
    binarySelectionSum s zLP ≤ binarySelectionSum s zIP :=
  isMinOn_iff.mp hMinLP (zIP, yIP) ⟨fun i hi ↦ (hzIP i hi).mem_Icc, hFeasIP⟩

/-- Exactness of continuous-relaxation minimizers on the binary-feasible subset: any minimizer
`(zLP, yLP)` of `binarySelectionSum s` over `{p | (∀ i ∈ s, p.1 i ∈ Set.Icc 0 1) ∧ Feas p.1 p.2}`
satisfies `IsMinOn` over the binary-feasible subset
`{p | (∀ i ∈ s, IsBinary (p.1 i)) ∧ Feas p.1 p.2}`. -/
theorem isMinOn_binarySelectionSum_of_lpRelax {s : Finset ι} {Feas : (ι → ℝ) → γ → Prop}
    {zLP : ι → ℝ} {yLP : γ}
    (hMinLP : IsMinOn (fun p : (ι → ℝ) × γ ↦ binarySelectionSum s p.1)
      {p | (∀ i ∈ s, p.1 i ∈ Set.Icc 0 1) ∧ Feas p.1 p.2} (zLP, yLP)) :
    IsMinOn (fun p : (ι → ℝ) × γ ↦ binarySelectionSum s p.1)
      {p | (∀ i ∈ s, IsBinary (p.1 i)) ∧ Feas p.1 p.2} (zLP, yLP) := by
  rw [isMinOn_iff]
  rintro ⟨zIP, yIP⟩ ⟨hzIP, hFeasIP⟩
  exact lpRelax_binarySelectionSum_le hMinLP hzIP hFeasIP

end BinarySelectionSum

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive, negative, and fractional relaxation witnesses for `IsConditionalBox` and
`IsConditionalSymBox` on `[l, u] = [2, 5]`, `xFix = 1`, and `M = 1 / 2`. -/
theorem conditionalBox_and_symBox_witnesses :
    IsConditionalBox 2 5 1 1 0 ∧ ¬ IsConditionalBox 2 5 1 3 0 ∧
      IsConditionalBox 2 5 1 4 1 ∧ ¬ IsConditionalBox 2 5 1 1 1 ∧
      IsConditionalBox 2 5 1 (5 / 2) (1 / 2) ∧
      IsConditionalBox 2 5 1 (3 / 2) (1 / 2) ∧ (3 / 2 : ℝ) ∉ Set.Icc 2 5 ∧
      IsConditionalSymBox (1 / 2) 0 0 0 ∧
      IsConditionalSymBox (1 / 2) 0 (-1 / 3) 1 ∧
      ¬ IsConditionalSymBox (1 / 2) 0 1 1 := by
  simp only [isConditionalBox_iff, isConditionalSymBox_iff, Set.mem_Icc]
  norm_num

/-- Concrete coupled two-state hull witness: `(21 / 20, 1 / 4, 1 / 2)` belongs to the disjunctive
convex hull of `{(1, 0, 0)} ∪ ([9 / 10, 11 / 10] × [-(1 / 2), 1 / 2] × {1})`. -/
theorem conditionalBox_pair_hull_witness :
    ((21 / 20 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈
      convexHull ℝ ({((1 : ℝ), (0 : ℝ), (0 : ℝ))} ∪
        (Set.Icc (9 / 10 : ℝ) (11 / 10) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ {(1 : ℝ)})) := by
  rw [convexHull_conditionalBox_pair_eq]
  simp only [Set.mem_ofPred, Set.mem_Icc, isConditionalBox_iff, isConditionalSymBox_iff]
  norm_num

/-- Concrete empty-box witness (`[l, u] = [3, 2]`, `xFix = 1`): active slice `z = 1` is empty,
while the disjunctive convex hull collapses to `{(1, 0)}`. -/
theorem conditionalBox_empty_box_witness :
    (∀ x : ℝ, ¬ IsConditionalBox 3 2 1 x 1) ∧
      convexHull ℝ ({((1 : ℝ), (0 : ℝ))} ∪ (Set.Icc (3 : ℝ) 2 ×ˢ {(1 : ℝ)})) =
        {((1 : ℝ), (0 : ℝ))} :=
  ⟨fun _ ↦ not_isConditionalBox_one_of_lt (by norm_num), by
    rw [convexHull_conditionalBox_eq]
    exact conditionalBoxSet_eq_singleton_of_lt (by norm_num) 1⟩

/-- Concrete two-switch coupled conditional-box MILP on `s = {0, 1} ⊆ ℕ` exhibiting both exact
global attainment and a strict LP-to-IP integrality gap (`1 / 2 < 1`): each state `x i` satisfies
`IsConditionalBox 0 2 0 (x i) (z i)` coupled by `1 ≤ x 0 + x 1`. -/
theorem binarySelectionSum_lp_gap_witness :
    let s : Finset ℕ := {0, 1}
    let Feas : (ℕ → ℝ) → (ℕ → ℝ) → Prop := fun z x ↦
      (∀ i ∈ s, IsConditionalBox 0 2 0 (x i) (z i)) ∧ 1 ≤ x 0 + x 1
    (∃ zLP xLP : ℕ → ℝ,
      (∀ i ∈ s, zLP i ∈ Set.Icc (0 : ℝ) 1) ∧ Feas zLP xLP ∧
      IsMinOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ binarySelectionSum s p.1)
        {p | (∀ i ∈ s, p.1 i ∈ Set.Icc 0 1) ∧ Feas p.1 p.2} (zLP, xLP) ∧
      binarySelectionSum s zLP = 1 / 2) ∧
    (∃ zIP xIP : ℕ → ℝ,
      (∀ i ∈ s, IsBinary (zIP i)) ∧ Feas zIP xIP ∧
      IsMinOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ binarySelectionSum s p.1)
        {p | (∀ i ∈ s, IsBinary (p.1 i)) ∧ Feas p.1 p.2} (zIP, xIP) ∧
      binarySelectionSum s zIP = 1) := by
  intro s Feas
  have hsum : ∀ f : ℕ → ℝ, binarySelectionSum s f = f 0 + f 1 := fun f ↦ by
    simp [s, binarySelectionSum_apply]
  constructor
  · refine ⟨fun _ ↦ 1 / 4, fun _ ↦ 1 / 2, ?_, ?_, ?_, by rw [hsum]; norm_num⟩
    · intro i _
      simp only [Set.mem_Icc]
      norm_num
    · refine ⟨fun i _ ↦ ?_, by norm_num⟩
      simp only [isConditionalBox_iff]
      norm_num
    · rw [isMinOn_iff]
      rintro ⟨z, x⟩ ⟨_, hbox, hdem⟩
      have h0 : x 0 ≤ 2 * z 0 := by
        have hb0 := (isConditionalBox_zero_fix_iff 0 2 (x 0) (z 0)).mp (hbox 0 (by simp [s]))
        exact hb0.2
      have h1 : x 1 ≤ 2 * z 1 := by
        have hb1 := (isConditionalBox_zero_fix_iff 0 2 (x 1) (z 1)).mp (hbox 1 (by simp [s]))
        exact hb1.2
      dsimp only
      rw [hsum, hsum]
      linarith
  · refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 0 then 1 else 0,
      ?_, ?_, ?_, by rw [hsum]; norm_num⟩
    · intro i _
      dsimp only
      split_ifs <;> [exact isBinary_one; exact isBinary_zero]
    · refine ⟨fun i _ ↦ ?_, by norm_num⟩
      dsimp only
      split_ifs <;> simp only [isConditionalBox_iff] <;> norm_num
    · rw [isMinOn_iff]
      rintro ⟨z, x⟩ ⟨hz, hbox, hdem⟩
      dsimp only at hz hbox hdem
      have hne : ∃ i ∈ s, z i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx0 : x 0 = 0 := by
          have hz0 : z 0 = 0 := hall 0 (by simp [s])
          have hb0 := hbox 0 (by simp [s])
          rw [hz0] at hb0
          exact hb0.eq_of_zero
        have hx1 : x 1 = 0 := by
          have hz1 : z 1 = 0 := hall 1 (by simp [s])
          have hb1 := hbox 1 (by simp [s])
          rw [hz1] at hb1
          exact hb1.eq_of_zero
        linarith
      have hge1 : 1 ≤ binarySelectionSum s z :=
        one_le_binarySelectionSum_of_exists_ne_zero hz hne
      calc binarySelectionSum s (fun i ↦ if i = 0 then 1 else 0)
          = 1 := by rw [hsum]; norm_num
        _ ≤ binarySelectionSum s z := hge1

end Witnesses

end Optimization
