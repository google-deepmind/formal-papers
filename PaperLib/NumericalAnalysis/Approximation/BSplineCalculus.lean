module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Calculus and Linear Independence of Bi-Infinite Cox–de Boor B-Splines

This module develops bi-infinite `ℤ`-indexed univariate Cox–de Boor B-splines on monotone knot
sequences, bridged to `BSpline.basis` in `PaperLib.NumericalAnalysis.Approximation.BSpline`:

1. **Bi-infinite knot sequences, multiplicities, and clamped knots**: `BSpline.IsKnotVector`,
   `BSpline.knotMult`, `BSpline.IsClampedKnotVector`, `BSpline.bezierKnotVector`,
   `BSpline.breakpointNodes`, and `BSpline.interiorAndRightNodes`.
2. **`ℤ`-indexed B-splines and Layer 3 bridge**: `BSpline.zBasis`, the shift bridge
   `BSpline.zBasis_eq_basis_shift` to `BSpline.basis`, compact half-open support, global `[0, 1]`
   bounds, local knot congruence, active-index localization, and partition of unity.
3. **Right-continuity, endpoint interpolation, and left limits**:
   `BSpline.continuousWithinAt_Ici_zBasis`, Kronecker-delta evaluation at knots of multiplicity
   `p`, clamped left-endpoint interpolation, monomial power formula on spans preceding knots of
   multiplicity `p + 1`, and right-endpoint left-limit interpolation.
4. **Derivative recursion and linear independence**: `BSpline.zBasisDeriv`, interior two-sided
   derivatives `BSpline.hasDerivAt_zBasis_succ` and `BSpline.deriv_zBasis_succ`, global right
   derivatives `BSpline.hasDerivWithinAt_Ici_zBasis_succ`, active-span linear independence
   `BSpline.linearIndependent_zBasis_active`, and clamped linear independence
   `BSpline.linearIndependent_zBasis_clamped`.

## Main declarations

* `BSpline.IsKnotVector`, `BSpline.isKnotVector_intCast`, `BSpline.exists_isKnotVector`,
  `BSpline.exists_not_isKnotVector`, `BSpline.knotMult`, `BSpline.knotMult_le_card_Icc`,
  `BSpline.knotMult_eq_zero_iff`, `BSpline.knotMult_pos_of_mem_Icc`
* `BSpline.IsClampedKnotVector`, `BSpline.bezierKnotVector`,
  `BSpline.isClampedKnotVector_bezierKnotVector`, `BSpline.exists_isClampedKnotVector`,
  `BSpline.exists_not_isClampedKnotVector`, `BSpline.breakpointNodes`,
  `BSpline.interiorAndRightNodes`, `BSpline.breakpointNodes_eq_insert_interiorAndRightNodes`
* `BSpline.zBasis`, `BSpline.zBasis_eq_basis_shift`, `BSpline.mem_Ico_of_zBasis_ne_zero`,
  `BSpline.support_zBasis_subset_Ico`, `BSpline.support_zBasis_subset_Icc`,
  `BSpline.zBasis_nonneg`, `BSpline.zBasis_le_one`, `BSpline.zBasis_congr_knots`,
  `BSpline.mem_Icc_of_zBasis_ne_zero_of_mem_Ico`, `BSpline.mem_clamped_Icc_of_zBasis_ne_zero`,
  `BSpline.sum_mul_zBasis_Icc_eq_of_mem_Ico`, `BSpline.sum_zBasis_eq_one_of_mem_Ico`,
  `BSpline.exists_mem_Ico_knot_span`, `BSpline.sum_zBasis_clamped_eq_one`
* `BSpline.continuousWithinAt_Ici_zBasis`, `BSpline.zBasis_eval_knot_of_mult_eq_one`,
  `BSpline.zBasis_eval_knot_eq_zero_of_ne`, `BSpline.zBasis_clamped_left_endpoint`,
  `BSpline.zBasis_clamped_left_endpoint_eq_zero_of_ne`, `BSpline.zBasis_eq_pow_div_on_Ioo_of_mult`,
  `BSpline.tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one`,
  `BSpline.tendsto_zBasis_clamped_right_endpoint`,
  `BSpline.tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne`
* `BSpline.zBasisDeriv`, `BSpline.hasDerivAt_zBasis_zero`, `BSpline.hasDerivAt_zBasis_succ`,
  `BSpline.deriv_zBasis_succ`, `BSpline.hasDerivWithinAt_Ici_zBasis_zero`,
  `BSpline.hasDerivWithinAt_Ici_zBasis_succ`, `BSpline.hasDerivWithinAt_Ico_zBasis_succ`,
  `BSpline.eq_zero_of_sum_zBasis_eq_zero_on_Ioo`, `BSpline.eq_zero_of_sum_zBasis_eq_zero_on_Ico`,
  `BSpline.linearIndependent_zBasis_active`, `BSpline.exists_active_span_of_lt_endpoints`,
  `BSpline.eq_zero_of_sum_zBasis_clamped_eq_zero`, `BSpline.linearIndependent_zBasis_clamped`

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BSpline

/-! ### 1. Bi-Infinite Knot Sequences, Multiplicities, and Clamped Knot Vectors -/

/-- A bi-infinite knot sequence `t : ℤ → ℝ` is monotone nondecreasing and tends to `-∞` at `-∞`
and to `+∞` at `+∞`. -/
def IsKnotVector (t : ℤ → ℝ) : Prop :=
  Monotone t ∧ Filter.Tendsto t Filter.atBot Filter.atBot ∧
    Filter.Tendsto t Filter.atTop Filter.atTop

theorem isKnotVector_def (t : ℤ → ℝ) :
    IsKnotVector t ↔
      Monotone t ∧ Filter.Tendsto t Filter.atBot Filter.atBot ∧
        Filter.Tendsto t Filter.atTop Filter.atTop := Iff.rfl

@[simp, grind =] theorem isKnotVector_iff (t : ℤ → ℝ) :
    IsKnotVector t ↔
      Monotone t ∧ Filter.Tendsto t Filter.atBot Filter.atBot ∧
        Filter.Tendsto t Filter.atTop Filter.atTop := Iff.rfl

/-- Every bi-infinite knot vector is monotone nondecreasing. -/
theorem IsKnotVector.monotone {t : ℤ → ℝ} (ht : IsKnotVector t) : Monotone t := ht.1

/-- Every bi-infinite knot vector tends to `-∞` along `Filter.atBot`. -/
theorem IsKnotVector.tendsto_atBot {t : ℤ → ℝ} (ht : IsKnotVector t) :
    Filter.Tendsto t Filter.atBot Filter.atBot := ht.2.1

/-- Every bi-infinite knot vector tends to `+∞` along `Filter.atTop`. -/
theorem IsKnotVector.tendsto_atTop {t : ℤ → ℝ} (ht : IsKnotVector t) :
    Filter.Tendsto t Filter.atTop Filter.atTop := ht.2.2

/-- The integer sequence `i ↦ (i : ℝ)` is a bi-infinite knot vector. -/
theorem isKnotVector_intCast : IsKnotVector (fun i : ℤ ↦ (i : ℝ)) :=
  ⟨fun _ _ hij ↦ Int.cast_le.mpr hij,
    Filter.tendsto_atBot_atBot.mpr fun r ↦
      ⟨⌊r⌋, fun _ hi ↦ (Int.cast_le.mpr hi).trans (Int.floor_le r)⟩,
    Filter.tendsto_atTop_atTop.mpr fun r ↦
      ⟨⌈r⌉, fun _ hi ↦ (Int.le_ceil r).trans (Int.cast_le.mpr hi)⟩⟩

/-- Positive witness for `BSpline.IsKnotVector` on `ℤ → ℝ`. -/
theorem exists_isKnotVector : ∃ t : ℤ → ℝ, IsKnotVector t :=
  ⟨fun i : ℤ ↦ (i : ℝ), isKnotVector_intCast⟩

/-- Negative witness for `BSpline.IsKnotVector`: a constant sequence fails unboundedness. -/
theorem exists_not_isKnotVector : ∃ t : ℤ → ℝ, ¬ IsKnotVector t := by
  refine ⟨fun _ ↦ 0, fun ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := (Filter.tendsto_atTop_atTop.mp ht.tendsto_atTop) 1
  linarith [hi i le_rfl]

/-- Multiplicity of `τ : ℝ` in the finite knot slice `{t i : a ≤ i ≤ b}` of `t : ℤ → ℝ`. -/
noncomputable def knotMult (t : ℤ → ℝ) (a b : ℤ) (τ : ℝ) : ℕ :=
  ((Finset.Icc a b).filter fun i ↦ t i = τ).card

theorem knotMult_def (t : ℤ → ℝ) (a b : ℤ) :
    knotMult t a b = fun τ ↦ ((Finset.Icc a b).filter fun i ↦ t i = τ).card := rfl

@[simp, grind =] theorem knotMult_apply (t : ℤ → ℝ) (a b : ℤ) (τ : ℝ) :
    knotMult t a b τ = ((Finset.Icc a b).filter fun i ↦ t i = τ).card := rfl

/-- The multiplicity of `τ` in `Finset.Icc a b` is at most `(Finset.Icc a b).card`. -/
theorem knotMult_le_card_Icc (t : ℤ → ℝ) (a b : ℤ) (τ : ℝ) :
    knotMult t a b τ ≤ (Finset.Icc a b).card := Finset.card_filter_le (Finset.Icc a b) _

/-- `BSpline.knotMult t a b τ = 0` iff `t i ≠ τ` for every `i ∈ Finset.Icc a b`. -/
theorem knotMult_eq_zero_iff (t : ℤ → ℝ) (a b : ℤ) (τ : ℝ) :
    knotMult t a b τ = 0 ↔ ∀ i ∈ Finset.Icc a b, t i ≠ τ := by
  simp [knotMult_apply, Finset.filter_eq_empty_iff]

/-- Every value `t i` with `i ∈ Finset.Icc a b` has strictly positive multiplicity. -/
theorem knotMult_pos_of_mem_Icc (t : ℤ → ℝ) {a b i : ℤ} (hi : i ∈ Finset.Icc a b) :
    0 < knotMult t a b (t i) := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

/-- A `ℤ`-indexed knot sequence `t : ℤ → ℝ` is a degree-`p` clamped knot vector on `[a, b]` with
upper index `N` if `p + 1 ≤ N`, `a < b`, `t` is monotone, `t k = a` on `[-p, 0]` with `a < t 1`,
and `t k = b` on `[N - p, N]` with `t (N - p - 1) < b`. -/
def IsClampedKnotVector (t : ℤ → ℝ) (p N : ℕ) (a b : ℝ) : Prop :=
  p + 1 ≤ N ∧ a < b ∧ Monotone t ∧
    (∀ k ∈ Finset.Icc (-(p : ℤ)) 0, t k = a) ∧ a < t 1 ∧
    t ((N : ℤ) - (p : ℤ) - 1) < b ∧
    (∀ k ∈ Finset.Icc ((N : ℤ) - (p : ℤ)) (N : ℤ), t k = b)

theorem isClampedKnotVector_def (t : ℤ → ℝ) (p N : ℕ) (a b : ℝ) :
    IsClampedKnotVector t p N a b ↔
      p + 1 ≤ N ∧ a < b ∧ Monotone t ∧
        (∀ k ∈ Finset.Icc (-(p : ℤ)) 0, t k = a) ∧ a < t 1 ∧
        t ((N : ℤ) - (p : ℤ) - 1) < b ∧
        (∀ k ∈ Finset.Icc ((N : ℤ) - (p : ℤ)) (N : ℤ), t k = b) := Iff.rfl

@[simp, grind =] theorem isClampedKnotVector_iff (t : ℤ → ℝ) (p N : ℕ) (a b : ℝ) :
    IsClampedKnotVector t p N a b ↔
      p + 1 ≤ N ∧ a < b ∧ Monotone t ∧
        (∀ k ∈ Finset.Icc (-(p : ℤ)) 0, t k = a) ∧ a < t 1 ∧
        t ((N : ℤ) - (p : ℤ) - 1) < b ∧
        (∀ k ∈ Finset.Icc ((N : ℤ) - (p : ℤ)) (N : ℤ), t k = b) := Iff.rfl

section ClampedProjections

variable {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}

/-- Lower bound `p + 1 ≤ N` for a clamped knot vector. -/
theorem IsClampedKnotVector.add_one_le (ht : IsClampedKnotVector t p N a b) : p + 1 ≤ N := ht.1

/-- Strict endpoint ordering `a < b` for a clamped knot vector. -/
theorem IsClampedKnotVector.lt_endpoints (ht : IsClampedKnotVector t p N a b) : a < b := ht.2.1

/-- Monotonicity of a clamped knot vector. -/
theorem IsClampedKnotVector.monotone (ht : IsClampedKnotVector t p N a b) : Monotone t := ht.2.2.1

/-- Left clamping `t k = a` on `Finset.Icc (-p) 0`. -/
theorem IsClampedKnotVector.left_clamped (ht : IsClampedKnotVector t p N a b) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(p : ℤ)) 0) : t k = a := ht.2.2.2.1 k hk

/-- Strict first interior step `a < t 1` for a clamped knot vector. -/
theorem IsClampedKnotVector.lt_one (ht : IsClampedKnotVector t p N a b) : a < t 1 := ht.2.2.2.2.1

/-- Strict last interior step `t (N - p - 1) < b` for a clamped knot vector. -/
theorem IsClampedKnotVector.sub_one_lt (ht : IsClampedKnotVector t p N a b) :
    t ((N : ℤ) - (p : ℤ) - 1) < b := ht.2.2.2.2.2.1

/-- Right clamping `t k = b` on `Finset.Icc (N - p) N`. -/
theorem IsClampedKnotVector.right_clamped (ht : IsClampedKnotVector t p N a b) {k : ℤ}
    (hk : k ∈ Finset.Icc ((N : ℤ) - (p : ℤ)) (N : ℤ)) : t k = b := ht.2.2.2.2.2.2 k hk

/-- Evaluation `t 0 = a` for a clamped knot vector on `[a, b]`. -/
theorem IsClampedKnotVector.eval_zero (ht : IsClampedKnotVector t p N a b) : t 0 = a :=
  ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- Evaluation `t (N - p) = b` for a clamped knot vector on `[a, b]`. -/
theorem IsClampedKnotVector.eval_N_sub_p (ht : IsClampedKnotVector t p N a b) :
    t ((N : ℤ) - (p : ℤ)) = b := ht.right_clamped (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

/-- Evaluation `t N = b` for a clamped knot vector on `[a, b]`. -/
theorem IsClampedKnotVector.eval_N (ht : IsClampedKnotVector t p N a b) : t (N : ℤ) = b :=
  ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

end ClampedProjections

/-- Single-span Bézier knot vector on `[a, b]`, equal to `a` for `k ≤ 0` and `b` for `k > 0`. -/
def bezierKnotVector (a b : ℝ) (k : ℤ) : ℝ := if k ≤ 0 then a else b

theorem bezierKnotVector_def (a b : ℝ) :
    bezierKnotVector a b = fun k ↦ if k ≤ 0 then a else b := rfl

@[simp, grind =] theorem bezierKnotVector_apply (a b : ℝ) (k : ℤ) :
    bezierKnotVector a b k = if k ≤ 0 then a else b := rfl

/-- For every `p : ℕ` and `a < b`, `BSpline.bezierKnotVector a b` is a degree-`p` clamped knot
vector on `[a, b]` with upper index `p + 1`. -/
theorem isClampedKnotVector_bezierKnotVector (p : ℕ) {a b : ℝ} (hab : a < b) :
    IsClampedKnotVector (bezierKnotVector a b) p (p + 1) a b := by
  refine ⟨le_rfl, hab, fun i j hij ↦ ?_, fun k hk ↦ ?_, by simpa using hab, ?_, fun k hk ↦ ?_⟩
  · simp only [bezierKnotVector_apply]; split_ifs <;> first | exact le_rfl | exact hab.le | omega
  · simp [bezierKnotVector_apply, (Finset.mem_Icc.mp hk).2]
  · rw [show (((p + 1 : ℕ) : ℤ) - (p : ℤ) - 1) = 0 by omega]; simpa using hab
  · have hnot : ¬ k ≤ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [bezierKnotVector_apply, hnot]

/-- Positive witness for `BSpline.IsClampedKnotVector` at every degree `p : ℕ`. -/
theorem exists_isClampedKnotVector (p : ℕ) :
    ∃ (t : ℤ → ℝ) (N : ℕ) (a b : ℝ), IsClampedKnotVector t p N a b :=
  ⟨bezierKnotVector 0 1, p + 1, 0, 1, isClampedKnotVector_bezierKnotVector p zero_lt_one⟩

/-- Negative witness for `BSpline.IsClampedKnotVector`: a constant sequence fails `a < t 1`. -/
theorem exists_not_isClampedKnotVector (p : ℕ) :
    ∃ (t : ℤ → ℝ) (N : ℕ) (a b : ℝ), ¬ IsClampedKnotVector t p N a b :=
  ⟨fun _ ↦ 0, p + 1, 0, 1, fun ht ↦ lt_irrefl (0 : ℝ) ht.lt_one⟩

/-- Finite set of breakpoint knot values `{t i : 0 ≤ i ≤ N}`. -/
noncomputable def breakpointNodes (t : ℤ → ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.Icc (0 : ℤ) (N : ℤ)).image t

theorem breakpointNodes_def (t : ℤ → ℝ) (N : ℕ) :
    breakpointNodes t N = (Finset.Icc (0 : ℤ) (N : ℤ)).image t := rfl

@[simp, grind =] theorem mem_breakpointNodes (t : ℤ → ℝ) (N : ℕ) (x : ℝ) :
    x ∈ breakpointNodes t N ↔ ∃ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), t i = x := by
  simp [breakpointNodes_def]

/-- Finite set of interior and right-endpoint knot values `{t i : 1 ≤ i ≤ N}`. -/
noncomputable def interiorAndRightNodes (t : ℤ → ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).image t

theorem interiorAndRightNodes_def (t : ℤ → ℝ) (N : ℕ) :
    interiorAndRightNodes t N = (Finset.Icc (1 : ℤ) (N : ℤ)).image t := rfl

@[simp, grind =] theorem mem_interiorAndRightNodes (t : ℤ → ℝ) (N : ℕ) (x : ℝ) :
    x ∈ interiorAndRightNodes t N ↔ ∃ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), t i = x := by
  simp [interiorAndRightNodes_def]

/-- `BSpline.breakpointNodes t N` equals `insert (t 0) (BSpline.interiorAndRightNodes t N)`. -/
theorem breakpointNodes_eq_insert_interiorAndRightNodes (t : ℤ → ℝ) (N : ℕ) :
    breakpointNodes t N = insert (t 0) (interiorAndRightNodes t N) := by
  ext x
  simp only [mem_breakpointNodes, Finset.mem_Icc, Finset.mem_insert, mem_interiorAndRightNodes]
  constructor
  · rintro ⟨i, ⟨hi0, hiN⟩, rfl⟩
    rcases eq_or_lt_of_le hi0 with rfl | hi1
    · exact Or.inl rfl
    · exact Or.inr ⟨i, ⟨by omega, hiN⟩, rfl⟩
  · rintro (rfl | ⟨i, ⟨hi1, hiN⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, Int.natCast_nonneg N⟩, rfl⟩
    · exact ⟨i, ⟨by omega, hiN⟩, rfl⟩

/-! ### 2. `ℤ`-Indexed Cox–de Boor B-Splines and Bridge to `BSpline.basis` -/

/-- Bi-infinite `ℤ`-indexed Cox–de Boor B-spline basis function $B_{i,p}(x)$ of degree `p : ℕ`
at index `i : ℤ` over `t : ℤ → ℝ`, using the real division convention `x / 0 = 0` on repeated
knots. -/
noncomputable def zBasis (t : ℤ → ℝ) : ℕ → ℤ → ℝ → ℝ
  | 0, i, x => if t (i - 1) ≤ x ∧ x < t i then 1 else 0
  | p + 1, i, x =>
      ((x - t (i - 1)) / (t (i + (p : ℤ)) - t (i - 1))) * zBasis t p i x +
        ((t (i + (p : ℤ) + 1) - x) / (t (i + (p : ℤ) + 1) - t i)) * zBasis t p (i + 1) x

theorem zBasis_zero_def (t : ℤ → ℝ) (i : ℤ) :
    zBasis t 0 i = fun x ↦ if t (i - 1) ≤ x ∧ x < t i then 1 else 0 := rfl

@[simp, grind =] theorem zBasis_zero (t : ℤ → ℝ) (i : ℤ) (x : ℝ) :
    zBasis t 0 i x = if t (i - 1) ≤ x ∧ x < t i then 1 else 0 := rfl

/-- Cox–de Boor recursion for `BSpline.zBasis` at degree `p + 1`. -/
theorem zBasis_succ (t : ℤ → ℝ) (p : ℕ) (i : ℤ) (x : ℝ) :
    zBasis t (p + 1) i x =
      ((x - t (i - 1)) / (t (i + (p : ℤ)) - t (i - 1))) * zBasis t p i x +
        ((t (i + (p : ℤ) + 1) - x) / (t (i + (p : ℤ) + 1) - t i)) *
          zBasis t p (i + 1) x := rfl

/-- A degree-`0` `ℤ`-indexed B-spline evaluates to `1` on `Set.Ico (t (i - 1)) (t i)`. -/
theorem zBasis_zero_of_mem_Ico {t : ℤ → ℝ} {i : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (t (i - 1)) (t i)) : zBasis t 0 i x = 1 := by
  simp [zBasis_zero, hx.1, hx.2]

/-- A degree-`0` `ℤ`-indexed B-spline evaluates to `0` outside `Set.Ico (t (i - 1)) (t i)`. -/
theorem zBasis_zero_of_not_mem_Ico {t : ℤ → ℝ} {i : ℤ} {x : ℝ}
    (hx : x ∉ Set.Ico (t (i - 1)) (t i)) : zBasis t 0 i x = 0 := by
  rw [zBasis_zero]; exact ite_eq_right hx

/-- **Layer 3 bridge**: `BSpline.zBasis` at index `m + n` coincides identically with `BSpline.basis`
on the shifted knot sequence `j ↦ t (m + j - 1)`. -/
theorem zBasis_eq_basis_shift (t : ℤ → ℝ) (m : ℤ) (p n : ℕ) (x : ℝ) :
    zBasis t p (m + (n : ℤ)) x = BSpline.basis (fun j : ℕ ↦ t (m + (j : ℤ) - 1)) p n x := by
  induction p generalizing n with
  | zero =>
    rw [zBasis_zero, BSpline.basis_zero_apply,
      show m + ((n + 1 : ℕ) : ℤ) - 1 = m + (n : ℤ) by omega]
  | succ p ih =>
    rw [zBasis_succ, BSpline.basis_succ_apply, ih n,
      show m + (n : ℤ) + 1 = m + ((n + 1 : ℕ) : ℤ) by omega, ih (n + 1),
      show m + ((n + p + 1 : ℕ) : ℤ) - 1 = m + (n : ℤ) + (p : ℤ) by omega,
      show m + ((n + p + 2 : ℕ) : ℤ) - 1 = m + (n : ℤ) + (p : ℤ) + 1 by omega,
      show m + ((n + 1 : ℕ) : ℤ) - 1 = m + (n : ℤ) by omega]
    congr 1 <;> split_ifs with heq <;> simp [heq]

private lemma monotone_shift_knot {t : ℤ → ℝ} (ht : Monotone t) (m : ℤ) :
    Monotone (fun j : ℕ ↦ t (m + (j : ℤ) - 1)) := fun _ _ hab ↦ ht (by omega)

/-- Support containment on a monotone knot sequence: `zBasis t p i x ≠ 0` implies
`x ∈ Set.Ico (t (i - 1)) (t (i + p))`. -/
theorem mem_Ico_of_zBasis_ne_zero {t : ℤ → ℝ} (ht : Monotone t) {p : ℕ} {i : ℤ} {x : ℝ}
    (hx : zBasis t p i x ≠ 0) : x ∈ Set.Ico (t (i - 1)) (t (i + (p : ℤ))) := by
  have hshift := zBasis_eq_basis_shift t i p 0 x
  simp only [Nat.cast_zero, add_zero] at hshift
  have hmem := BSpline.mem_Ico_of_basis_ne_zero (monotone_shift_knot ht i) (hshift ▸ hx)
  rw [show i + ((0 : ℕ) : ℤ) - 1 = i - 1 by omega,
    show i + ((0 + p + 1 : ℕ) : ℤ) - 1 = i + (p : ℤ) by omega] at hmem
  exact hmem

/-- Vanishing of `BSpline.zBasis t p i x` for `x < t (i - 1)` on a monotone knot sequence. -/
theorem zBasis_eq_zero_of_lt_left {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) {x : ℝ}
    (hx : x < t (i - 1)) : zBasis t p i x = 0 := by
  by_contra hne; exact not_le_of_gt hx (mem_Ico_of_zBasis_ne_zero ht hne).1

/-- Vanishing of `BSpline.zBasis t p i x` for `t (i + p) ≤ x` on a monotone knot sequence. -/
theorem zBasis_eq_zero_of_right_le {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) {x : ℝ}
    (hx : t (i + (p : ℤ)) ≤ x) : zBasis t p i x = 0 := by
  by_contra hne; exact not_lt_of_ge hx (mem_Ico_of_zBasis_ne_zero ht hne).2

/-- Vanishing of `BSpline.zBasis t p i x` outside `Set.Ico (t (i - 1)) (t (i + p))`. -/
theorem zBasis_eq_zero_of_not_mem_Ico {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) {x : ℝ}
    (hx : x ∉ Set.Ico (t (i - 1)) (t (i + (p : ℤ)))) : zBasis t p i x = 0 := by
  by_contra hne; exact hx (mem_Ico_of_zBasis_ne_zero ht hne)

/-- Support of `BSpline.zBasis t p i` is contained in `Set.Ico (t (i - 1)) (t (i + p))`. -/
theorem support_zBasis_subset_Ico {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) :
    Function.support (zBasis t p i) ⊆ Set.Ico (t (i - 1)) (t (i + (p : ℤ))) :=
  fun _ hx ↦ mem_Ico_of_zBasis_ne_zero ht hx

/-- Support of `BSpline.zBasis t p i` is contained in `Set.Icc (t (i - 1)) (t (i + p))`. -/
theorem support_zBasis_subset_Icc {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) :
    Function.support (zBasis t p i) ⊆ Set.Icc (t (i - 1)) (t (i + (p : ℤ))) :=
  (support_zBasis_subset_Ico ht p i).trans Set.Ico_subset_Icc_self

/-- Global nonnegativity of `BSpline.zBasis` on any monotone knot sequence. -/
theorem zBasis_nonneg {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) (x : ℝ) :
    0 ≤ zBasis t p i x := by
  have h := zBasis_eq_basis_shift t i p 0 x; rw [Nat.cast_zero, add_zero] at h
  exact h.symm ▸ BSpline.basis_nonneg (monotone_shift_knot ht i) p 0 x

/-- Global upper bound `BSpline.zBasis t p i x ≤ 1` on any monotone knot sequence. -/
theorem zBasis_le_one {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) (x : ℝ) :
    zBasis t p i x ≤ 1 := by
  have h := zBasis_eq_basis_shift t i p 0 x; rw [Nat.cast_zero, add_zero] at h
  exact h.symm ▸ BSpline.basis_le_one (monotone_shift_knot ht i) p 0 x

/-- Local knot dependence: `BSpline.zBasis t p i x` depends only on `t k` for
`k ∈ Finset.Icc (i - 1) (i + p)`. -/
theorem zBasis_congr_knots {t₁ t₂ : ℤ → ℝ} (p : ℕ) (i : ℤ) (x : ℝ)
    (h : ∀ k ∈ Finset.Icc (i - 1) (i + (p : ℤ)), t₁ k = t₂ k) :
    zBasis t₁ p i x = zBasis t₂ p i x := by
  induction p generalizing i with
  | zero =>
    rw [zBasis_zero, zBasis_zero, h (i - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      h i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  | succ p ih =>
    rw [zBasis_succ, zBasis_succ, h (i - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      h (i + (p : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      h (i + (p : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      h i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      ih i fun k hk ↦ h k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩),
      ih (i + 1) fun k hk ↦ h k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)]

/-- Active-index localization on a knot span: `x ∈ Set.Ico (t (m - 1)) (t m)` and
`zBasis t p i x ≠ 0` imply `i ∈ Finset.Icc (m - p) m`. -/
theorem mem_Icc_of_zBasis_ne_zero_of_mem_Ico {t : ℤ → ℝ} (ht : Monotone t) {p : ℕ} {i m : ℤ}
    {x : ℝ} (hx : x ∈ Set.Ico (t (m - 1)) (t m)) (hb : zBasis t p i x ≠ 0) :
    i ∈ Finset.Icc (m - (p : ℤ)) m := by
  have hmem := mem_Ico_of_zBasis_ne_zero ht hb
  have h1 := ht.reflect_lt (hx.1.trans_lt hmem.2)
  have h2 := ht.reflect_lt (hmem.1.trans_lt hx.2)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Active-index localization on a clamped interval: `IsClampedKnotVector t p N a b`,
`x ∈ Set.Ico a b`, and `zBasis t p i x ≠ 0` imply `i ∈ Finset.Icc (1 - p) (N - p)`. -/
theorem mem_clamped_Icc_of_zBasis_ne_zero {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {i : ℤ} {x : ℝ} (hx : x ∈ Set.Ico a b)
    (hb : zBasis t p i x ≠ 0) : i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) := by
  have hmem := mem_Ico_of_zBasis_ne_zero ht.monotone hb
  have h1 := ht.monotone.reflect_lt (ht.eval_zero.symm ▸ hx.1.trans_lt hmem.2)
  have h2 := ht.monotone.reflect_lt (ht.eval_N_sub_p.symm ▸ hmem.1.trans_lt hx.2)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Truncation of a B-spline linear combination on `Set.Ico (t (m - 1)) (t m)` to the `p + 1`
active indices `Finset.Icc (m - p) m`. -/
theorem sum_mul_zBasis_Icc_eq_of_mem_Ico {t : ℤ → ℝ} (ht : Monotone t) (c : ℤ → ℝ) {p : ℕ}
    {l u m : ℤ} (hl : l ≤ m - (p : ℤ)) (hu : m ≤ u) {x : ℝ}
    (hx : x ∈ Set.Ico (t (m - 1)) (t m)) :
    ∑ i ∈ Finset.Icc l u, c i * zBasis t p i x =
      ∑ i ∈ Finset.Icc (m - (p : ℤ)) m, c i * zBasis t p i x := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc hl hu) fun i _ hnot ↦ ?_
  have hz : zBasis t p i x = 0 := by
    by_contra hne; exact hnot (mem_Icc_of_zBasis_ne_zero_of_mem_Ico ht hx hne)
  rw [hz, mul_zero]

/-- **Partition of unity on a single knot span**: for a monotone knot sequence `t` and
`x ∈ Set.Ico (t (m - 1)) (t m)`, the `p + 1` active B-splines sum to `1`. -/
theorem sum_zBasis_eq_one_of_mem_Ico {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico (t (m - 1)) (t m)) :
    ∑ i ∈ Finset.Icc (m - (p : ℤ)) m, zBasis t p i x = 1 := by
  let m₀ : ℤ := m - (p : ℤ)
  have hsum := BSpline.sum_basis_eq_one (monotone_shift_knot ht m₀) (le_refl p) (x := x)
    (by
      rw [show m₀ + (p : ℤ) - 1 = m - 1 by omega, show m₀ + ((p + 1 : ℕ) : ℤ) - 1 = m by omega]
      exact hx)
  rw [← hsum]; symm
  refine Finset.sum_bij (fun j _ ↦ m₀ + (j : ℤ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ?_)
    (fun j _ ↦ (zBasis_eq_basis_shift t m₀ p j x).symm)
  rw [Finset.mem_Icc] at hi
  exact ⟨(i - m₀).toNat, Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg (by omega)]; omega⟩

/-- Every point `x ∈ Set.Ico (t l) (t u)` on a monotone knot sequence lies in a half-open knot
span `Set.Ico (t (m - 1)) (t m)` with `m ∈ Finset.Icc (l + 1) u`. -/
theorem exists_mem_Ico_knot_span {t : ℤ → ℝ} (ht : Monotone t) {l u : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (t l) (t u)) :
    ∃ m ∈ Finset.Icc (l + 1) u, x ∈ Set.Ico (t (m - 1)) (t m) := by
  have hlu := ht.reflect_lt (hx.1.trans_lt hx.2)
  let S : Finset ℤ := (Finset.Icc (l + 1) u).filter fun m ↦ x < t m
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hx.2⟩⟩
  let m : ℤ := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hm_Icc : m ∈ Finset.Icc (l + 1) u := (Finset.mem_filter.mp hm_mem).1
  refine ⟨m, hm_Icc, ?_, (Finset.mem_filter.mp hm_mem).2⟩
  rw [Finset.mem_Icc] at hm_Icc
  rcases eq_or_lt_of_le hm_Icc.1 with hEq | hLt
  · rw [show m - 1 = l by omega]; exact hx.1
  · have hm1_not : m - 1 ∉ S := fun h ↦ not_lt_of_ge (Finset.min'_le S (m - 1) h) (by omega)
    rw [Finset.mem_filter] at hm1_not; push Not at hm1_not
    exact hm1_not (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- **Clamped partition of unity**: for `IsClampedKnotVector t p N a b` and `x ∈ Set.Ico a b`,
the active B-splines over `Finset.Icc (1 - p) (N - p)` sum to `1`. -/
theorem sum_zBasis_clamped_eq_one {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), zBasis t p i x = 1 := by
  obtain ⟨m, hm_Icc, hxm⟩ := exists_mem_Ico_knot_span ht.monotone (l := 0) (u := (N : ℤ) - (p : ℤ))
    (by rw [ht.eval_zero, ht.eval_N_sub_p]; exact hx)
  rw [Finset.mem_Icc] at hm_Icc
  have htrunc := sum_mul_zBasis_Icc_eq_of_mem_Ico ht.monotone (fun _ ↦ (1 : ℝ)) (p := p)
    (l := 1 - (p : ℤ)) (u := (N : ℤ) - (p : ℤ)) (by omega) hm_Icc.2 hxm
  simp only [one_mul] at htrunc; rw [htrunc]
  exact sum_zBasis_eq_one_of_mem_Ico ht.monotone p m hxm

/-! ### 3. Right-Continuity, Endpoint Interpolation, and Left Limits -/

private lemma eventuallyEq_nhdsWithin_Ici_zBasis_zero (t : ℤ → ℝ) (i : ℤ) (x : ℝ) :
    zBasis t 0 i =ᶠ[nhdsWithin x (Set.Ici x)] fun _ ↦ zBasis t 0 i x := by
  by_cases h1 : x < t (i - 1)
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with y hy
    simp [zBasis_zero, not_le_of_gt (Set.mem_Iio.mp hy), not_le_of_gt h1]
  · push Not at h1
    by_cases h2 : x < t i
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h2)] with y hy1 hy2
      simp [zBasis_zero, h1.trans (Set.mem_Ici.mp hy1), Set.mem_Iio.mp hy2, h1, h2]
    · push Not at h2
      filter_upwards [self_mem_nhdsWithin] with y hy1
      simp [zBasis_zero, not_lt_of_ge (h2.trans (Set.mem_Ici.mp hy1)), not_lt_of_ge h2]

/-- Every `ℤ`-indexed Cox–de Boor B-spline `BSpline.zBasis t p i` is right-continuous at every
`x : ℝ`. -/
theorem continuousWithinAt_Ici_zBasis (t : ℤ → ℝ) (p : ℕ) (i : ℤ) (x : ℝ) :
    ContinuousWithinAt (zBasis t p i) (Set.Ici x) x := by
  induction p generalizing i with
  | zero =>
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_Ici_zBasis_zero t i x) rfl
  | succ p ih =>
    rw [show zBasis t (p + 1) i = fun y ↦
        ((y - t (i - 1)) / (t (i + (p : ℤ)) - t (i - 1))) * zBasis t p i y +
          ((t (i + (p : ℤ) + 1) - y) / (t (i + (p : ℤ) + 1) - t i)) * zBasis t p (i + 1) y
      from funext fun y ↦ zBasis_succ t p i y]
    exact (((continuous_id.sub continuous_const).div_const _).continuousWithinAt.mul (ih i)).add
      (((continuous_const.sub continuous_id).div_const _).continuousWithinAt.mul (ih (i + 1)))

/-- **Interpolatory value at a knot of multiplicity `p`**: if `t (i - 1) ≤ τ`, `t k = τ` for all
`k ∈ Finset.Icc i (i + p - 1)`, and `τ < t (i + p)`, then `zBasis t p i τ = 1`. -/
theorem zBasis_eval_knot_of_mult_eq_one {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) (τ : ℝ)
    (hleft : t (i - 1) ≤ τ) (hmult : ∀ k ∈ Finset.Icc i (i + (p : ℤ) - 1), t k = τ)
    (hright : τ < t (i + (p : ℤ))) : zBasis t p i τ = 1 := by
  induction p generalizing i with
  | zero => rw [Int.ofNat_zero, add_zero] at hright; exact zBasis_zero_of_mem_Ico ⟨hleft, hright⟩
  | succ p ih =>
    rw [zBasis_succ]
    have htip : t (i + (p : ℤ)) = τ :=
      hmult (i + (p : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hti : t i = τ := hmult i (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hb0 : zBasis t p i τ = 0 := zBasis_eq_zero_of_right_le ht p i htip.le
    have hright' : τ < t ((i + 1) + (p : ℤ)) := by
      rw [show (i + 1) + (p : ℤ) = i + ((p + 1 : ℕ) : ℤ) by omega]; exact hright
    have hb1 : zBasis t p (i + 1) τ = 1 := ih (i + 1) (by simp [hti]) (fun k hk ↦
      hmult k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)) hright'
    have hne : t (i + (p : ℤ) + 1) - τ ≠ 0 := by
      rw [show i + (p : ℤ) + 1 = i + ((p + 1 : ℕ) : ℤ) by omega]
      exact sub_ne_zero.mpr (ne_of_gt hright)
    rw [hb0, mul_zero, zero_add, hti, div_self hne, hb1, mul_one]

/-- Under the multiplicity-`p` knot conditions of `BSpline.zBasis_eval_knot_of_mult_eq_one`, every
other basis function `zBasis t p j` (`j ≠ i`) vanishes at `τ`. -/
theorem zBasis_eval_knot_eq_zero_of_ne {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) {i j : ℤ} (τ : ℝ)
    (hleft : t (i - 1) ≤ τ) (hmult : ∀ k ∈ Finset.Icc i (i + (p : ℤ) - 1), t k = τ)
    (hright : τ < t (i + (p : ℤ))) (hne : j ≠ i) : zBasis t p j τ = 0 := by
  have htau_mem : τ ∈ Set.Ico (t (i + (p : ℤ) - 1)) (t (i + (p : ℤ))) := by
    refine ⟨?_, hright⟩
    cases p with
    | zero => simpa using hleft
    | succ q => exact (hmult (i + ((q + 1 : ℕ) : ℤ) - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le
  by_cases hj : j ∈ Finset.Icc i (i + (p : ℤ))
  · have hsum := sum_zBasis_eq_one_of_mem_Ico ht p (i + (p : ℤ)) htau_mem
    rw [show Finset.Icc (i + (p : ℤ) - (p : ℤ)) (i + (p : ℤ)) = Finset.Icc i (i + (p : ℤ)) by
      congr 1; omega,
      ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : i ∈ _),
      zBasis_eval_knot_of_mult_eq_one ht p i τ hleft hmult hright] at hsum
    have hsum0 : ∑ k ∈ (Finset.Icc i (i + (p : ℤ))).erase i, zBasis t p k τ = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ zBasis_nonneg ht p k τ).mp hsum0 j
      (Finset.mem_erase.mpr ⟨hne, hj⟩)
  · by_contra hbz
    have hmem := mem_Icc_of_zBasis_ne_zero_of_mem_Ico ht htau_mem hbz
    rw [show i + (p : ℤ) - (p : ℤ) = i by omega] at hmem; exact hj hmem

private lemma clamped_left_knot_hyp {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) :
    t (1 - (p : ℤ) - 1) ≤ a ∧
      (∀ k ∈ Finset.Icc (1 - (p : ℤ)) (1 - (p : ℤ) + (p : ℤ) - 1), t k = a) ∧
      a < t (1 - (p : ℤ) + (p : ℤ)) :=
  ⟨by rw [show 1 - (p : ℤ) - 1 = -(p : ℤ) by omega,
        ht.left_clamped (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)],
    fun k hk ↦ ht.left_clamped (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩),
    by rw [show 1 - (p : ℤ) + (p : ℤ) = 1 by omega]; exact ht.lt_one⟩

/-- Left-endpoint interpolation for a clamped knot vector: `zBasis t p (1 - p) a = 1`. -/
theorem zBasis_clamped_left_endpoint {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) : zBasis t p (1 - (p : ℤ)) a = 1 :=
  have ⟨h1, h2, h3⟩ := clamped_left_knot_hyp ht
  zBasis_eval_knot_of_mult_eq_one ht.monotone p (1 - (p : ℤ)) a h1 h2 h3

/-- Left-endpoint vanishing for a clamped knot vector: `zBasis t p j a = 0` for `j ≠ 1 - p`. -/
theorem zBasis_clamped_left_endpoint_eq_zero_of_ne {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {j : ℤ} (hne : j ≠ 1 - (p : ℤ)) :
    zBasis t p j a = 0 :=
  have ⟨h1, h2, h3⟩ := clamped_left_knot_hyp ht
  zBasis_eval_knot_eq_zero_of_ne ht.monotone p a h1 h2 h3 hne

/-- Monomial power formula on `Set.Ioo (t (i - 1)) τ` preceding a knot `τ = t i = ... = t (i + p)`
of multiplicity at least `p + 1`. -/
theorem zBasis_eq_pow_div_on_Ioo_of_mult {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) (τ : ℝ)
    (hmult : ∀ k ∈ Finset.Icc i (i + (p : ℤ)), t k = τ)
    {x : ℝ} (hx : x ∈ Set.Ioo (t (i - 1)) τ) :
    zBasis t (p + 1) i x = ((x - t (i - 1)) / (τ - t (i - 1))) ^ (p + 1) := by
  induction p with
  | zero =>
    rw [zBasis_succ, Int.ofNat_zero, add_zero, pow_one]
    have hti : t i = τ := hmult i (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [hti, zBasis_zero_of_mem_Ico ⟨hx.1.le, hti.symm ▸ hx.2⟩,
      zBasis_eq_zero_of_lt_left ht 0 (i + 1) (by rw [show i + 1 - 1 = i by omega, hti]; exact hx.2),
      mul_one, mul_zero, add_zero]
  | succ p ih =>
    rw [zBasis_succ]
    have hti : t i = τ := hmult i (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have htip : t (i + ((p + 1 : ℕ) : ℤ)) = τ :=
      hmult (i + ((p + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [ih (fun k hk ↦ hmult k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)), htip,
      zBasis_eq_zero_of_lt_left ht (p + 1) (i + 1)
        (by rw [show i + 1 - 1 = i by omega, hti]; exact hx.2)]
    ring

/-- Left-limit interpolatory property at a knot `τ = t i = ... = t (i + p) > t (i - 1)`:
`BSpline.zBasis t (p + 1) i x → 1` as `x → τ⁻`. -/
theorem tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ)
    (i : ℤ) (τ : ℝ) (hlt : t (i - 1) < τ)
    (hmult : ∀ k ∈ Finset.Icc i (i + (p : ℤ)), t k = τ) :
    Filter.Tendsto (zBasis t (p + 1) i) (nhdsWithin τ (Set.Iio τ)) (nhds 1) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ ((x - t (i - 1)) / (τ - t (i - 1))) ^ (p + 1))
      (nhdsWithin τ (Set.Iio τ)) (nhds 1) := by
    rw [← show ((τ - t (i - 1)) / (τ - t (i - 1))) ^ (p + 1) = 1 by
      rw [div_self (sub_ne_zero.mpr (ne_of_gt hlt)), one_pow]]
    exact (((continuous_id.sub continuous_const).div_const _).pow
      (p + 1)).continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with x hx1 hx2
  exact (zBasis_eq_pow_div_on_Ioo_of_mult ht p i τ hmult ⟨hx2, hx1⟩).symm

/-- Right-endpoint left-limit interpolation for a clamped knot vector of arbitrary degree `p : ℕ`:
`BSpline.zBasis t p (N - p) x → 1` as `x → b⁻`. -/
theorem tendsto_zBasis_clamped_right_endpoint {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) :
    Filter.Tendsto (zBasis t p ((N : ℤ) - (p : ℤ))) (nhdsWithin b (Set.Iio b)) (nhds 1) := by
  cases p with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    have hlt : t ((N : ℤ) - 1) < b := by simpa using ht.sub_one_lt
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with x hx1 hx2
    rw [show (N : ℤ) - (0 : ℕ) = (N : ℤ) by omega]
    exact (zBasis_zero_of_mem_Ico ⟨hx2.le, ht.eval_N.symm ▸ hx1⟩).symm
  | succ q =>
    refine tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one ht.monotone q
      ((N : ℤ) - ((q + 1 : ℕ) : ℤ)) b ht.sub_one_lt fun k hk ↦
      ht.right_clamped (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)

/-- Right-endpoint left-limit vanishing for a clamped knot vector of arbitrary degree `p : ℕ`:
for every `j ≠ N - p`, `BSpline.zBasis t p j x → 0` as `x → b⁻`. -/
theorem tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b) {j : ℤ} (hne : j ≠ (N : ℤ) - (p : ℤ)) :
    Filter.Tendsto (zBasis t p j) (nhdsWithin b (Set.Iio b)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) - zBasis t p ((N : ℤ) - (p : ℤ)) x)
      (nhdsWithin b (Set.Iio b)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_zBasis_clamped_right_endpoint ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Filter.Eventually.of_forall fun x ↦ zBasis_nonneg ht.monotone p j x) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht.lt_endpoints)] with
    x hx1 hx2
  by_cases hj : j ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))
  · have hsum := sum_zBasis_clamped_eq_one ht ⟨hx2.le, hx1⟩
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_Icc.mpr ⟨by have := ht.add_one_le; omega, le_rfl⟩ : (N : ℤ) - (p : ℤ) ∈ _)]
      at hsum
    have hle := Finset.single_le_sum (f := fun k ↦ zBasis t p k x)
      (fun k _ ↦ zBasis_nonneg ht.monotone p k x) (Finset.mem_erase.mpr ⟨hne, hj⟩)
    linarith
  · have hz : zBasis t p j x = 0 := by
      by_contra hbz; exact hj (mem_clamped_Icc_of_zBasis_ne_zero ht ⟨hx2.le, hx1⟩ hbz)
    linarith [zBasis_le_one ht.monotone p ((N : ℤ) - (p : ℤ)) x]

/-! ### 4. Derivative Recursion and Linear Independence -/

/-- Algebraic derivative expression for the degree-`(p + 1)` `ℤ`-indexed B-spline
`BSpline.zBasis t (p + 1) i`. -/
noncomputable def zBasisDeriv (t : ℤ → ℝ) (p : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  ((p + 1 : ℝ) / (t (i + (p : ℤ)) - t (i - 1))) * zBasis t p i x -
    ((p + 1 : ℝ) / (t (i + (p : ℤ) + 1) - t i)) * zBasis t p (i + 1) x

theorem zBasisDeriv_def (t : ℤ → ℝ) (p : ℕ) (i : ℤ) :
    zBasisDeriv t p i = fun x ↦
      ((p + 1 : ℝ) / (t (i + (p : ℤ)) - t (i - 1))) * zBasis t p i x -
        ((p + 1 : ℝ) / (t (i + (p : ℤ) + 1) - t i)) * zBasis t p (i + 1) x := rfl

@[simp, grind =] theorem zBasisDeriv_apply (t : ℤ → ℝ) (p : ℕ) (i : ℤ) (x : ℝ) :
    zBasisDeriv t p i x =
      ((p + 1 : ℝ) / (t (i + (p : ℤ)) - t (i - 1))) * zBasis t p i x -
        ((p + 1 : ℝ) / (t (i + (p : ℤ) + 1) - t i)) * zBasis t p (i + 1) x := rfl

private lemma hasDerivAt_sub_div_const (c d x : ℝ) :
    HasDerivAt (fun y ↦ (y - c) / d) (1 / d) x := ((hasDerivAt_id x).sub_const c).div_const d

private lemma hasDerivAt_const_sub_div_const (c d x : ℝ) :
    HasDerivAt (fun y ↦ (c - y) / d) (-1 / d) x := by
  simpa using ((hasDerivAt_id x).const_sub c).div_const d

private lemma zBasis_mul_zBasisDeriv_identity {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ)
    (x : ℝ) :
    ((x - t (i - 1)) / (t (i + ((p + 1 : ℕ) : ℤ)) - t (i - 1))) * zBasisDeriv t p i x +
      ((t (i + ((p + 1 : ℕ) : ℤ) + 1) - x) /
        (t (i + ((p + 1 : ℕ) : ℤ) + 1) - t i)) * zBasisDeriv t p (i + 1) x =
      ((p + 1 : ℝ) / (t (i + ((p + 1 : ℕ) : ℤ)) - t (i - 1))) * zBasis t (p + 1) i x -
        ((p + 1 : ℝ) / (t (i + ((p + 1 : ℕ) : ℤ) + 1) - t i)) *
          zBasis t (p + 1) (i + 1) x := by
  have h1 : i + ((p + 1 : ℕ) : ℤ) = i + (p : ℤ) + 1 := by omega
  have h2 : (i + 1) + (p : ℤ) = i + (p : ℤ) + 1 := by omega
  have h5 : i + 1 - 1 = i := by omega
  rw [zBasisDeriv_apply, zBasisDeriv_apply, zBasis_succ, zBasis_succ, h1, h2, h5]
  by_cases hb : zBasis t p (i + 1) x = 0
  · simp only [hb, mul_zero, sub_zero, zero_sub, add_zero, zero_add]; ring
  · have hmem := mem_Ico_of_zBasis_ne_zero ht hb
    rw [h5, h2] at hmem
    have hD0 : t (i + (p : ℤ) + 1) - t i ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (hmem.1.trans_lt hmem.2))
    have hD1 : t (i + (p : ℤ) + 1) - t (i - 1) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt ((ht (by omega : i - 1 ≤ i)).trans_lt (hmem.1.trans_lt hmem.2)))
    have hD2 : t (i + (p : ℤ) + 1 + 1) - t i ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt ((hmem.1.trans_lt hmem.2).trans_le
        (ht (by omega : i + (p : ℤ) + 1 ≤ i + (p : ℤ) + 1 + 1))))
    field_simp; ring

private lemma hasDerivWithinAt_zBasis_succ_of_zero {t : ℤ → ℝ} (ht : Monotone t) {s : Set ℝ}
    {x : ℝ} (h0 : ∀ j : ℤ, HasDerivWithinAt (zBasis t 0 j) 0 s x) (p : ℕ) (i : ℤ) :
    HasDerivWithinAt (zBasis t (p + 1) i) (zBasisDeriv t p i x) s x := by
  induction p generalizing i with
  | zero =>
    rw [show zBasis t 1 i = fun y ↦
        ((y - t (i - 1)) / (t (i + (0 : ℤ)) - t (i - 1))) * zBasis t 0 i y +
          ((t (i + (0 : ℤ) + 1) - y) / (t (i + (0 : ℤ) + 1) - t i)) * zBasis t 0 (i + 1) y
      from funext fun y ↦ zBasis_succ t 0 i y]
    have hd1 := (hasDerivAt_sub_div_const (t (i - 1))
      (t (i + (0 : ℤ)) - t (i - 1)) x).hasDerivWithinAt.mul (h0 i)
    have hd2 := (hasDerivAt_const_sub_div_const (t (i + (0 : ℤ) + 1))
      (t (i + (0 : ℤ) + 1) - t i) x).hasDerivWithinAt.mul (h0 (i + 1))
    convert hd1.add hd2 using 1; rw [zBasisDeriv_apply]; push_cast; ring
  | succ p ih =>
    rw [show zBasis t (p + 2) i = fun y ↦
        ((y - t (i - 1)) / (t (i + ((p + 1 : ℕ) : ℤ)) - t (i - 1))) * zBasis t (p + 1) i y +
          ((t (i + ((p + 1 : ℕ) : ℤ) + 1) - y) / (t (i + ((p + 1 : ℕ) : ℤ) + 1) - t i)) *
            zBasis t (p + 1) (i + 1) y from funext fun y ↦ zBasis_succ t (p + 1) i y]
    have hd1 := (hasDerivAt_sub_div_const (t (i - 1))
      (t (i + ((p + 1 : ℕ) : ℤ)) - t (i - 1)) x).hasDerivWithinAt.mul (ih i)
    have hd2 := (hasDerivAt_const_sub_div_const (t (i + ((p + 1 : ℕ) : ℤ) + 1))
      (t (i + ((p + 1 : ℕ) : ℤ) + 1) - t i) x).hasDerivWithinAt.mul (ih (i + 1))
    convert hd1.add hd2 using 1
    have hid := zBasis_mul_zBasisDeriv_identity ht p i x
    rw [zBasisDeriv_apply]; push_cast at hid ⊢; linear_combination -hid

/-- Every degree-`0` B-spline has two-sided derivative `0` on `Set.Ioo (t (m - 1)) (t m)`. -/
theorem hasDerivAt_zBasis_zero {t : ℤ → ℝ} (ht : Monotone t) (i : ℤ) {m : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (t (m - 1)) (t m)) : HasDerivAt (zBasis t 0 i) 0 x := by
  refine (hasDerivAt_const x (zBasis t 0 i x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · have hle : t i ≤ t (m - 1) := ht (by omega)
    rw [zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (hy.1.trans h.2)),
      zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (hx.1.trans h.2))]
  · rw [zBasis_zero_of_mem_Ico ⟨hy.1.le, hy.2⟩, zBasis_zero_of_mem_Ico ⟨hx.1.le, hx.2⟩]
  · have hle : t m ≤ t (i - 1) := ht (by omega)
    rw [zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (h.1.trans_lt hy.2)),
      zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (h.1.trans_lt hx.2))]

/-- **Interior derivative recursion**: on any open knot span `Set.Ioo (t (m - 1)) (t m)`,
`BSpline.zBasis t (p + 1) i` is differentiable with derivative `BSpline.zBasisDeriv t p i x`. -/
theorem hasDerivAt_zBasis_succ {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) {m : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (t (m - 1)) (t m)) :
    HasDerivAt (zBasis t (p + 1) i) (zBasisDeriv t p i x) x :=
  hasDerivWithinAt_univ.mp <| hasDerivWithinAt_zBasis_succ_of_zero ht
    (fun j ↦ (hasDerivAt_zBasis_zero ht j hx).hasDerivWithinAt) p i

/-- Pointwise `deriv` formula for `BSpline.zBasis t (p + 1) i` on `Set.Ioo (t (m - 1)) (t m)`. -/
theorem deriv_zBasis_succ {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) {m : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (t (m - 1)) (t m)) :
    deriv (zBasis t (p + 1) i) x = zBasisDeriv t p i x := (hasDerivAt_zBasis_succ ht p i hx).deriv

/-- Every degree-`0` B-spline has right derivative `0` at every `x : ℝ`. -/
theorem hasDerivWithinAt_Ici_zBasis_zero (t : ℤ → ℝ) (i : ℤ) (x : ℝ) :
    HasDerivWithinAt (zBasis t 0 i) 0 (Set.Ici x) x :=
  (hasDerivWithinAt_const x (Set.Ici x) (zBasis t 0 i x)).congr_of_eventuallyEq
    (eventuallyEq_nhdsWithin_Ici_zBasis_zero t i x) rfl

/-- **Global right-derivative recursion**: on any monotone knot sequence `t`,
`BSpline.zBasis t (p + 1) i` has right derivative `BSpline.zBasisDeriv t p i x` at every
`x : ℝ`. -/
theorem hasDerivWithinAt_Ici_zBasis_succ {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) (x : ℝ) :
    HasDerivWithinAt (zBasis t (p + 1) i) (zBasisDeriv t p i x) (Set.Ici x) x :=
  hasDerivWithinAt_zBasis_succ_of_zero ht (fun j ↦ hasDerivWithinAt_Ici_zBasis_zero t j x) p i

/-- Derivative recursion within a half-open knot span `Set.Ico (t (m - 1)) (t m)`. -/
theorem hasDerivWithinAt_Ico_zBasis_succ {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ) {m : ℤ}
    {x : ℝ} (hx : x ∈ Set.Ico (t (m - 1)) (t m)) :
    HasDerivWithinAt (zBasis t (p + 1) i) (zBasisDeriv t p i x) (Set.Ico (t (m - 1)) (t m)) x := by
  rcases eq_or_lt_of_le hx.1 with hEq | hLt
  · exact (hasDerivWithinAt_Ici_zBasis_succ ht p i x).mono fun _ hy ↦ hEq ▸ hy.1
  · exact (hasDerivAt_zBasis_succ ht p i ⟨hLt, hx.2⟩).hasDerivWithinAt

private lemma sum_mul_zBasisDeriv_eq_sum_diff {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (m : ℤ)
    (c : ℤ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (t (m - 1)) (t m)) :
    ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * zBasisDeriv t p i x =
      ∑ j ∈ Finset.Icc (m - (p : ℤ)) m,
        (((p + 1 : ℝ) / (t (j + (p : ℤ)) - t (j - 1))) * (c j - c (j - 1))) *
          zBasis t p j x := by
  let g : ℤ → ℝ := fun j ↦ ((p + 1 : ℝ) / (t (j + (p : ℤ)) - t (j - 1))) * zBasis t p j x
  have h1 : ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * zBasisDeriv t p i x =
      (∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * g i) -
        (∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * g (i + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [zBasisDeriv_apply]
      simp only [g, show (i + 1) + (p : ℤ) = i + (p : ℤ) + 1 by omega,
        show (i + 1) - 1 = i by omega]; ring
  have hg_lo : g (m - ((p + 1 : ℕ) : ℤ)) = 0 := by
    have hle : t (m - ((p : ℤ) + 1) + (p : ℤ)) ≤ x := by
      rw [show m - ((p : ℤ) + 1) + (p : ℤ) = m - 1 by omega]; exact hx.1.le
    dsimp [g]; rw [zBasis_eq_zero_of_right_le ht p _ hle, mul_zero]
  have hg_hi : g (m + 1) = 0 := by
    dsimp [g]; rw [zBasis_eq_zero_of_lt_left ht p (m + 1) (by simpa using hx.2), mul_zero]
  have hL : ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * g i =
      ∑ j ∈ Finset.Icc (m - (p : ℤ)) m, c j * g j := by
    rw [show Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m =
        insert (m - ((p + 1 : ℕ) : ℤ)) (Finset.Icc (m - (p : ℤ)) m) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hg_lo, mul_zero, zero_add]
  have hR : ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * g (i + 1) =
      ∑ j ∈ Finset.Icc (m - (p : ℤ)) m, c (j - 1) * g j := by
    rw [show Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m =
        insert m (Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) (m - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hg_hi, mul_zero, zero_add]
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
        by have := (Finset.mem_Icc.mp hi).2; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩)
      (fun i _ ↦ by rw [add_sub_cancel_right])
  rw [h1, hL, hR, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring

private lemma const_on_Icc_of_step_eq {c : ℤ → ℝ} {l u : ℤ}
    (hstep : ∀ j ∈ Finset.Icc (l + 1) u, c j = c (j - 1)) :
    ∀ i ∈ Finset.Icc l u, c i = c u := by
  intro i hi
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i + (k : ℤ) = u :=
    ⟨(u - i).toNat, by have := (Finset.mem_Icc.mp hi).2; omega⟩
  induction k generalizing i with
  | zero => rw [show i = u by omega]
  | succ k ih =>
    have hi' := Finset.mem_Icc.mp hi
    have h1 : c (i + 1) = c i := by
      simpa using hstep (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [← h1]
    exact ih (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)

/-- **Local linear independence on an open knot span**: if `t (m - 1) < t m` on a monotone knot
sequence `t` and `∑ i ∈ Icc (m - p) m, c i * zBasis t p i x = 0` on `Set.Ioo (t (m - 1)) (t m)`,
then `c i = 0` for all `i ∈ Finset.Icc (m - p) m`. -/
theorem eq_zero_of_sum_zBasis_eq_zero_on_Ioo {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (m : ℤ)
    (hlt : t (m - 1) < t m) (c : ℤ → ℝ)
    (hsum : ∀ x ∈ Set.Ioo (t (m - 1)) (t m),
      ∑ i ∈ Finset.Icc (m - (p : ℤ)) m, c i * zBasis t p i x = 0) :
    ∀ i ∈ Finset.Icc (m - (p : ℤ)) m, c i = 0 := by
  induction p generalizing c with
  | zero =>
    intro i hi
    rw [Finset.mem_Icc, Int.ofNat_zero, sub_zero] at hi
    rw [le_antisymm hi.2 hi.1]
    have hx₀ : (t (m - 1) + t m) / 2 ∈ Set.Ioo (t (m - 1)) (t m) := ⟨by linarith, by linarith⟩
    have h0 := hsum _ hx₀
    simp only [Int.ofNat_zero, sub_zero, Finset.Icc_self, Finset.sum_singleton] at h0
    rwa [zBasis_zero_of_mem_Ico ⟨hx₀.1.le, hx₀.2⟩, mul_one] at h0
  | succ p ih =>
    have hderiv_zero : ∀ x ∈ Set.Ioo (t (m - 1)) (t m),
        ∑ j ∈ Finset.Icc (m - (p : ℤ)) m,
          (((p + 1 : ℝ) / (t (j + (p : ℤ)) - t (j - 1))) * (c j - c (j - 1))) *
            zBasis t p j x = 0 := by
      intro x hx
      let f : ℝ → ℝ := fun y ↦
        ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * zBasis t (p + 1) i y
      have hf0 : HasDerivAt f 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hsum y hy
      have hf_eq : (∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m,
          fun y ↦ c i * zBasis t (p + 1) i y) = f := funext fun y ↦ by simp [f]
      have hf1 : HasDerivAt f
          (∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m, c i * zBasisDeriv t p i x) x := by
        rw [← hf_eq]
        exact HasDerivAt.sum fun i _ ↦ (hasDerivAt_zBasis_succ ht p i hx).const_mul (c i)
      rw [← sum_mul_zBasisDeriv_eq_sum_diff ht p m c hx]; exact hf1.unique hf0
    have hdiff_zero := ih
      (fun j ↦ ((p + 1 : ℝ) / (t (j + (p : ℤ)) - t (j - 1))) * (c j - c (j - 1))) hderiv_zero
    have hconst := const_on_Icc_of_step_eq (l := m - ((p + 1 : ℕ) : ℤ)) (u := m) fun j hj ↦ by
      have hj' : j ∈ Finset.Icc (m - (p : ℤ)) m := by rw [Finset.mem_Icc] at hj ⊢; omega
      have h0 := hdiff_zero j hj'
      rw [Finset.mem_Icc] at hj'
      have hden_pos : 0 < t (j + (p : ℤ)) - t (j - 1) := by
        linarith [ht (by omega : j - 1 ≤ m - 1), ht (by omega : m ≤ j + (p : ℤ))]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (div_ne_zero (by positivity) (ne_of_gt hden_pos)))
    have hx₀ : (t (m - 1) + t m) / 2 ∈ Set.Ioo (t (m - 1)) (t m) := ⟨by linarith, by linarith⟩
    have hcm : c m = 0 := by
      have h0 := hsum _ hx₀
      have hrew : ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m,
            c i * zBasis t (p + 1) i ((t (m - 1) + t m) / 2) =
          c m * ∑ i ∈ Finset.Icc (m - ((p + 1 : ℕ) : ℤ)) m,
            zBasis t (p + 1) i ((t (m - 1) + t m) / 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hconst i hi]
      rwa [hrew, sum_zBasis_eq_one_of_mem_Ico ht (p + 1) m ⟨hx₀.1.le, hx₀.2⟩, mul_one] at h0
    intro i hi; rw [hconst i hi, hcm]

/-- Local linear independence on a half-open knot span `Set.Ico (t (m - 1)) (t m)`. -/
theorem eq_zero_of_sum_zBasis_eq_zero_on_Ico {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (m : ℤ)
    (hlt : t (m - 1) < t m) (c : ℤ → ℝ)
    (hsum : ∀ x ∈ Set.Ico (t (m - 1)) (t m),
      ∑ i ∈ Finset.Icc (m - (p : ℤ)) m, c i * zBasis t p i x = 0) :
    ∀ i ∈ Finset.Icc (m - (p : ℤ)) m, c i = 0 :=
  eq_zero_of_sum_zBasis_eq_zero_on_Ioo ht p m hlt c fun x hx ↦ hsum x ⟨hx.1.le, hx.2⟩

private lemma linearIndependent_zBasis_of_Icc_eq_zero {t : ℤ → ℝ} {p : ℕ} {l u : ℤ} {S : Set ℝ}
    (huniq : ∀ c : ℤ → ℝ,
      (∀ x ∈ S, ∑ i ∈ Finset.Icc l u, c i * zBasis t p i x = 0) →
      ∀ i ∈ Finset.Icc l u, c i = 0) :
    LinearIndependent ℝ (fun i : Finset.Icc l u ↦ zBasis t p i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : ℤ → ℝ := fun i ↦ if hi : i ∈ Finset.Icc l u then g ⟨i, hi⟩ else 0
  have hzero := huniq c fun x _ ↦ by
    have hx := congr_fun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [← hx, ← Finset.sum_attach (Finset.Icc l u)]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; rw [ite_eq_left i.property]
  intro i; have hi := hzero i.val i.property; dsimp [c] at hi; rwa [ite_eq_left i.property] at hi

/-- The `p + 1` active B-splines `{zBasis t p i : i ∈ Finset.Icc (m - p) m}` on any nondegenerate
knot span `t (m - 1) < t m` are `ℝ`-linearly independent. -/
theorem linearIndependent_zBasis_active {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (m : ℤ)
    (hlt : t (m - 1) < t m) :
    LinearIndependent ℝ (fun i : Finset.Icc (m - (p : ℤ)) m ↦ zBasis t p i.val) :=
  linearIndependent_zBasis_of_Icc_eq_zero (S := Set.Ioo (t (m - 1)) (t m))
    (eq_zero_of_sum_zBasis_eq_zero_on_Ioo ht p m hlt)

/-- Every basis index `i` with nondegenerate support `t (i - 1) < t (i + p)` contains a
nondegenerate knot span `t (m - 1) < t m` with `m ∈ Finset.Icc i (i + p)`. -/
theorem exists_active_span_of_lt_endpoints {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ)
    (hlt : t (i - 1) < t (i + (p : ℤ))) :
    ∃ m ∈ Finset.Icc i (i + (p : ℤ)), t (m - 1) < t m := by
  obtain ⟨m, hm_Icc, hxm⟩ := exists_mem_Ico_knot_span ht (l := i - 1) (u := i + (p : ℤ))
    ⟨le_rfl, hlt⟩
  exact ⟨m, by rw [Finset.mem_Icc] at hm_Icc ⊢; omega, hxm.1.trans_lt hxm.2⟩

/-- **Global linear independence on a clamped knot vector**: if `IsClampedKnotVector t p N a b`
and every active basis function has nondegenerate support `t (i - 1) < t (i + p)`, then any linear
combination vanishing on `Set.Ico a b` has all coefficients zero. -/
theorem eq_zero_of_sum_zBasis_clamped_eq_zero {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ)))
    (c : ℤ → ℝ)
    (hsum : ∀ x ∈ Set.Ico a b,
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i * zBasis t p i x = 0) :
    ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), c i = 0 := by
  intro i hi
  obtain ⟨m, hm_Icc, htm⟩ := exists_active_span_of_lt_endpoints ht.monotone p i (hsupp i hi)
  rw [Finset.mem_Icc] at hi hm_Icc
  have hm_ge : (1 : ℤ) ≤ m := by
    by_contra hle
    linarith [ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m - 1 ∈ _),
      ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m ∈ _)]
  have hm_le : m ≤ (N : ℤ) - (p : ℤ) := by
    by_contra hgt
    linarith [ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m - 1 ∈ _),
      ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m ∈ _)]
  have hlocal : ∀ x ∈ Set.Ioo (t (m - 1)) (t m),
      ∑ j ∈ Finset.Icc (m - (p : ℤ)) m, c j * zBasis t p j x = 0 := by
    intro x hx
    have hx_ab : x ∈ Set.Ico a b :=
      ⟨(ht.eval_zero.symm.trans_le (ht.monotone (by omega : (0 : ℤ) ≤ m - 1))).trans hx.1.le,
        hx.2.trans_le ((ht.monotone hm_le).trans ht.eval_N_sub_p.le)⟩
    rw [← sum_mul_zBasis_Icc_eq_of_mem_Ico ht.monotone c (p := p)
      (l := 1 - (p : ℤ)) (u := (N : ℤ) - (p : ℤ)) (by omega) hm_le ⟨hx.1.le, hx.2⟩]
    exact hsum x hx_ab
  exact eq_zero_of_sum_zBasis_eq_zero_on_Ioo ht.monotone p m htm c hlocal i
    (Finset.mem_Icc.mpr ⟨by omega, hm_Icc.1⟩)

/-- The active clamped B-splines `{zBasis t p i : i ∈ Finset.Icc (1 - p) (N - p)}` are `ℝ`-linearly
independent whenever every active basis function has nondegenerate support
`t (i - 1) < t (i + p)`. -/
theorem linearIndependent_zBasis_clamped {t : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : IsClampedKnotVector t p N a b)
    (hsupp : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), t (i - 1) < t (i + (p : ℤ))) :
    LinearIndependent ℝ
      (fun i : Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) ↦ zBasis t p i.val) :=
  linearIndependent_zBasis_of_Icc_eq_zero (S := Set.Ico a b)
    (eq_zero_of_sum_zBasis_clamped_eq_zero ht hsupp)

end BSpline
