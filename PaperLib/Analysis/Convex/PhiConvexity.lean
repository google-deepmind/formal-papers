module

public import PaperLib.Analysis.Convex.ApproxHermiteHadamard
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Φ-Monotonicity, Φ-Hölder Continuity, Φ-Convexity, and Uniform-Grid Telescoping

Domain-agnostic foundations for modulus-controlled monotonicity, Hölder continuity, convexity,
affinity, and superadditivity, together with structural bridges and uniform-grid telescoping
bounds:

1. **Core predicates and `grind` APIs**:
   `PaperLib.Function.IsPhiMonotoneOn`, `PaperLib.Function.IsPhiHolderOn`,
   `PaperLib.Function.IsPhiConvexOn`, `PaperLib.Function.IsPhiAffineOn`, and
   `PaperLib.Function.IsSuperadditiveOn`, together with `*_def`, `@[grind =] *_iff`, and real-line
   specializations `PaperLib.Function.isPhiHolderOn_real_iff`,
   `PaperLib.Function.isPhiConvexOn_real_iff`, and `PaperLib.Function.isPhiAffineOn_real_iff`.
2. **Restriction, cone, and negation closure**:
   subset restriction (`.mono`), nonnegative scalar closure (`.smul_of_nonneg`), pointwise
   addition (`.add`), and negation (`.neg` for `IsPhiHolderOn` and `IsPhiAffineOn`).
3. **Bridges to classical monotonicity, convexity, `Convex.IsEpsConvexOn`, and midpoints**:
   `PaperLib.Function.IsPhiHolderOn.isPhiMonotoneOn`,
   `PaperLib.Function.IsPhiHolderOn.neg_isPhiMonotoneOn`,
   `PaperLib.Function.isPhiHolderOn_iff_isPhiMonotoneOn_and_neg`,
   `PaperLib.Function.isPhiMonotoneOn_zero_iff_monotoneOn`,
   `PaperLib.Function.isPhiConvexOn_zero_iff_convexOn`,
   `PaperLib.Function.isPhiConvexOn_const_of_isEpsConvexOn`,
   `PaperLib.Function.isPhiConvexOn_const_iff_isEpsConvexOn`,
   `PaperLib.Function.IsPhiAffineOn.isPhiConvexOn`,
   `PaperLib.Function.IsPhiAffineOn.neg_isPhiConvexOn`,
   `PaperLib.Function.isPhiAffineOn_iff_isPhiConvexOn_and_neg`,
   `PaperLib.Function.IsPhiConvexOn.midpoint_le`, and
   `PaperLib.Function.IsPhiConvexOn.midpoint_le_real`.
4. **Interval superadditivity and uniform-grid telescoping bounds**:
   `PaperLib.Function.IsSuperadditiveOn.nsmul_le`,
   `PaperLib.Function.IsSuperadditiveOn.natCast_mul_div_le`,
   `PaperLib.Function.IsPhiMonotoneOn.grid_apply_le`, and symmetric-pair difference bounds on even
   and odd uniform grids (`PaperLib.Function.IsPhiConvexOn.grid_pair_sub_step_le_even`,
   `PaperLib.Function.IsPhiConvexOn.grid_pair_center_sub_le_even`,
   `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_zero_le_even`,
   `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_step_le_odd`,
   `PaperLib.Function.IsPhiConvexOn.grid_pair_center_sub_le_odd`,
   `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_zero_le_odd`).
5. **Non-vacuity and separation witnesses**:
   private non-vacuity and separation witnesses verifying that `IsPhiHolderOn`, `IsPhiMonotoneOn`,
   `IsPhiAffineOn`, `IsPhiConvexOn`, and `IsSuperadditiveOn` are jointly satisfiable and strictly
   weaker than classical monotonicity, convexity, and arbitrary shifts.

## Main declarations

* Predicates & characterizations: `PaperLib.Function.IsPhiMonotoneOn`,
  `PaperLib.Function.isPhiMonotoneOn_def`, `PaperLib.Function.isPhiMonotoneOn_iff`,
  `PaperLib.Function.IsPhiHolderOn`, `PaperLib.Function.isPhiHolderOn_def`,
  `PaperLib.Function.isPhiHolderOn_iff`, `PaperLib.Function.isPhiHolderOn_real_iff`,
  `PaperLib.Function.IsPhiConvexOn`, `PaperLib.Function.isPhiConvexOn_def`,
  `PaperLib.Function.isPhiConvexOn_iff`, `PaperLib.Function.isPhiConvexOn_real_iff`,
  `PaperLib.Function.IsPhiAffineOn`, `PaperLib.Function.isPhiAffineOn_def`,
  `PaperLib.Function.isPhiAffineOn_iff`, `PaperLib.Function.isPhiAffineOn_real_iff`,
  `PaperLib.Function.IsSuperadditiveOn`, `PaperLib.Function.isSuperadditiveOn_def`,
  `PaperLib.Function.isSuperadditiveOn_iff`.
* Closure rules: `PaperLib.Function.IsPhiMonotoneOn.mono`,
  `PaperLib.Function.IsPhiMonotoneOn.smul_of_nonneg`, `PaperLib.Function.IsPhiMonotoneOn.add`,
  `PaperLib.Function.IsPhiHolderOn.mono`, `PaperLib.Function.IsPhiHolderOn.smul_of_nonneg`,
  `PaperLib.Function.IsPhiHolderOn.add`, `PaperLib.Function.IsPhiHolderOn.neg`,
  `PaperLib.Function.IsPhiConvexOn.mono`, `PaperLib.Function.IsPhiConvexOn.smul_of_nonneg`,
  `PaperLib.Function.IsPhiConvexOn.add`, `PaperLib.Function.IsPhiAffineOn.mono`,
  `PaperLib.Function.IsPhiAffineOn.smul_of_nonneg`, `PaperLib.Function.IsPhiAffineOn.add`,
  `PaperLib.Function.IsPhiAffineOn.neg`, `PaperLib.Function.IsSuperadditiveOn.mono`,
  `PaperLib.Function.IsSuperadditiveOn.smul_of_nonneg`, `PaperLib.Function.IsSuperadditiveOn.add`.
* Bridges & midpoint bounds: `PaperLib.Function.IsPhiHolderOn.isPhiMonotoneOn`,
  `PaperLib.Function.IsPhiHolderOn.neg_isPhiMonotoneOn`,
  `PaperLib.Function.isPhiHolderOn_iff_isPhiMonotoneOn_and_neg`,
  `PaperLib.Function.isPhiMonotoneOn_zero_iff_monotoneOn`,
  `PaperLib.Function.isPhiConvexOn_zero_iff_convexOn`,
  `PaperLib.Function.isPhiConvexOn_const_of_isEpsConvexOn`,
  `PaperLib.Function.isPhiConvexOn_const_iff_isEpsConvexOn`,
  `PaperLib.Function.IsPhiAffineOn.isPhiConvexOn`,
  `PaperLib.Function.IsPhiAffineOn.neg_isPhiConvexOn`,
  `PaperLib.Function.isPhiAffineOn_iff_isPhiConvexOn_and_neg`,
  `PaperLib.Function.IsPhiConvexOn.midpoint_le`,
  `PaperLib.Function.IsPhiConvexOn.midpoint_le_real`.
* Superadditivity & uniform grids: `PaperLib.Function.IsSuperadditiveOn.nsmul_le`,
  `PaperLib.Function.IsSuperadditiveOn.natCast_mul_div_le`,
  `PaperLib.Function.IsPhiMonotoneOn.grid_apply_le`,
  `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_step_le_even`,
  `PaperLib.Function.IsPhiConvexOn.grid_pair_center_sub_le_even`,
  `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_zero_le_even`,
  `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_step_le_odd`,
  `PaperLib.Function.IsPhiConvexOn.grid_pair_center_sub_le_odd`,
  `PaperLib.Function.IsPhiConvexOn.grid_pair_sub_zero_le_odd`.

## References

* Angshuman R. Goswami, Ferenc Hartung, *Hermite-Hadamard type inequalities by using
  Newton-Cotes quadrature formulas*, arXiv:2401.08620 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Function

/-! ### Core predicates and characterizations -/

section Predicates

/-- A function `f : ℝ → ℝ` is `Φ`-monotone on `s : Set ℝ` if `f x ≤ f y + Φ (y - x)` whenever
`x, y ∈ s` and `x < y`. -/
def IsPhiMonotoneOn (Φ : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x < y → f x ≤ f y + Φ (y - x)

theorem isPhiMonotoneOn_def (Φ : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsPhiMonotoneOn Φ s f =
      (∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x < y → f x ≤ f y + Φ (y - x)) := by
  rfl

@[grind =]
theorem isPhiMonotoneOn_iff (Φ : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsPhiMonotoneOn Φ s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x < y → f x ≤ f y + Φ (y - x) := by
  rfl

/-- A function `f : E → ℝ` on a pseudometric space is `Φ`-Hölder on `s : Set E` if
`|f x - f y| ≤ Φ (dist y x)` for all `x, y ∈ s`. -/
def IsPhiHolderOn {E : Type*} [PseudoMetricSpace E] (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    Prop :=
  ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → |f x - f y| ≤ Φ (dist y x)

theorem isPhiHolderOn_def {E : Type*} [PseudoMetricSpace E] (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiHolderOn Φ s f =
      (∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → |f x - f y| ≤ Φ (dist y x)) := by
  rfl

@[grind =]
theorem isPhiHolderOn_iff {E : Type*} [PseudoMetricSpace E] (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiHolderOn Φ s f ↔
      ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → |f x - f y| ≤ Φ (dist y x) := by
  rfl

/-- Real-line specialization of `PaperLib.Function.IsPhiHolderOn`. -/
theorem isPhiHolderOn_real_iff (Φ : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsPhiHolderOn Φ s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → |f x - f y| ≤ Φ |y - x| := by
  simp only [isPhiHolderOn_iff, Real.dist_eq]

/-- A function `f : E → ℝ` on a real seminormed space is `Φ`-convex on `s : Set E` if for all
`x, y ∈ s` and `t ∈ [0, 1]`, `f (t • x + (1 - t) • y)` is at most
`t * f x + (1 - t) * f y + t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖)`. -/
def IsPhiConvexOn {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
    f (t • x + (1 - t) • y) ≤
      t * f x + (1 - t) * f y + t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖)

theorem isPhiConvexOn_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiConvexOn Φ s f =
      (∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖)) := by
  rfl

@[grind =]
theorem isPhiConvexOn_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiConvexOn Φ s f ↔
      ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖) := by
  rfl

/-- Real-line specialization of `PaperLib.Function.IsPhiConvexOn`. -/
theorem isPhiConvexOn_real_iff (Φ : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsPhiConvexOn Φ s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|) := by
  simp only [isPhiConvexOn_iff, smul_eq_mul, Real.norm_eq_abs]

/-- A function `f : E → ℝ` on a real seminormed space is `Φ`-affine on `s : Set E` if for all
`x, y ∈ s` and `t ∈ [0, 1]`, `|f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y|` is at most
`t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖)`. -/
def IsPhiAffineOn {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
    |f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y| ≤
      t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖)

theorem isPhiAffineOn_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiAffineOn Φ s f =
      (∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        |f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y| ≤
          t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖)) := by
  rfl

@[grind =]
theorem isPhiAffineOn_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiAffineOn Φ s f ↔
      ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        |f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y| ≤
          t * Φ ((1 - t) * ‖y - x‖) + (1 - t) * Φ (t * ‖y - x‖) := by
  rfl

/-- Real-line specialization of `PaperLib.Function.IsPhiAffineOn`. -/
theorem isPhiAffineOn_real_iff (Φ : ℝ → ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsPhiAffineOn Φ s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤
          t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|) := by
  simp only [isPhiAffineOn_iff, smul_eq_mul, Real.norm_eq_abs]

/-- A function `Φ : ℝ → ℝ` is superadditive on `s : Set ℝ` if `Φ x + Φ y ≤ Φ (x + y)` whenever
`x ∈ s`, `y ∈ s`, and `x + y ∈ s`. -/
def IsSuperadditiveOn (Φ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x + y ∈ s → Φ x + Φ y ≤ Φ (x + y)

theorem isSuperadditiveOn_def (Φ : ℝ → ℝ) (s : Set ℝ) :
    IsSuperadditiveOn Φ s =
      (∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x + y ∈ s → Φ x + Φ y ≤ Φ (x + y)) := by
  rfl

@[grind =]
theorem isSuperadditiveOn_iff (Φ : ℝ → ℝ) (s : Set ℝ) :
    IsSuperadditiveOn Φ s ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x + y ∈ s → Φ x + Φ y ≤ Φ (x + y) := by
  rfl

end Predicates

/-! ### Restriction, cone, and negation closure -/

section Closure

/-- Restricting a `Φ`-monotone function to a subset preserves `Φ`-monotonicity. -/
theorem IsPhiMonotoneOn.mono {Φ : ℝ → ℝ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiMonotoneOn Φ s f) (hts : t ⊆ s) : IsPhiMonotoneOn Φ t f :=
  fun _ hx _ hy hxy ↦ hf (hts hx) (hts hy) hxy

/-- Scaling a `Φ`-monotone function by `c ≥ 0` yields a `(c • Φ)`-monotone function. -/
theorem IsPhiMonotoneOn.smul_of_nonneg {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiMonotoneOn Φ s f) {c : ℝ} (hc : 0 ≤ c) :
    IsPhiMonotoneOn (c • Φ) s (c • f) := fun x hx y hy hxy ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hf hx hy hxy) hc
  linarith

/-- Adding a `Φ₁`-monotone function and a `Φ₂`-monotone function yields a
`(Φ₁ + Φ₂)`-monotone function. -/
theorem IsPhiMonotoneOn.add {Φ₁ Φ₂ : ℝ → ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsPhiMonotoneOn Φ₁ s f) (hg : IsPhiMonotoneOn Φ₂ s g) :
    IsPhiMonotoneOn (Φ₁ + Φ₂) s (f + g) := fun x hx y hy hxy ↦ by
  simp only [Pi.add_apply]
  linarith [hf hx hy hxy, hg hx hy hxy]

/-- Restricting a `Φ`-Hölder function to a subset preserves `Φ`-Hölder continuity. -/
theorem IsPhiHolderOn.mono {E : Type*} [PseudoMetricSpace E] {Φ : ℝ → ℝ} {s t : Set E}
    {f : E → ℝ} (hf : IsPhiHolderOn Φ s f) (hts : t ⊆ s) : IsPhiHolderOn Φ t f :=
  fun _ hx _ hy ↦ hf (hts hx) (hts hy)

/-- Scaling a `Φ`-Hölder function by `c ≥ 0` yields a `(c • Φ)`-Hölder function. -/
theorem IsPhiHolderOn.smul_of_nonneg {E : Type*} [PseudoMetricSpace E] {Φ : ℝ → ℝ} {s : Set E}
    {f : E → ℝ} (hf : IsPhiHolderOn Φ s f) {c : ℝ} (hc : 0 ≤ c) :
    IsPhiHolderOn (c • Φ) s (c • f) := fun x hx y hy ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf hx hy) hc

/-- Adding a `Φ₁`-Hölder function and a `Φ₂`-Hölder function yields a
`(Φ₁ + Φ₂)`-Hölder function. -/
theorem IsPhiHolderOn.add {E : Type*} [PseudoMetricSpace E] {Φ₁ Φ₂ : ℝ → ℝ} {s : Set E}
    {f g : E → ℝ} (hf : IsPhiHolderOn Φ₁ s f) (hg : IsPhiHolderOn Φ₂ s g) :
    IsPhiHolderOn (Φ₁ + Φ₂) s (f + g) := fun x hx y hy ↦ by
  simp only [Pi.add_apply]
  calc
    |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ Φ₁ (dist y x) + Φ₂ (dist y x) := add_le_add (hf hx hy) (hg hx hy)

/-- Negating a `Φ`-Hölder function preserves `Φ`-Hölder continuity. -/
theorem IsPhiHolderOn.neg {E : Type*} [PseudoMetricSpace E] {Φ : ℝ → ℝ} {s : Set E}
    {f : E → ℝ} (hf : IsPhiHolderOn Φ s f) : IsPhiHolderOn Φ s (-f) := fun x hx y hy ↦ by
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hf hx hy

/-- Restricting a `Φ`-convex function to a subset preserves `Φ`-convexity. -/
theorem IsPhiConvexOn.mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s t : Set E} {f : E → ℝ} (hf : IsPhiConvexOn Φ s f) (hts : t ⊆ s) :
    IsPhiConvexOn Φ t f :=
  fun _ hx _ hy _ ht ↦ hf (hts hx) (hts hy) ht

/-- Scaling a `Φ`-convex function by `c ≥ 0` yields a `(c • Φ)`-convex function. -/
theorem IsPhiConvexOn.smul_of_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s : Set E} {f : E → ℝ} (hf : IsPhiConvexOn Φ s f) {c : ℝ} (hc : 0 ≤ c) :
    IsPhiConvexOn (c • Φ) s (c • f) := fun x hx y hy t ht ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hf hx hy ht) hc
  linarith

/-- Adding a `Φ₁`-convex function and a `Φ₂`-convex function yields a
`(Φ₁ + Φ₂)`-convex function. -/
theorem IsPhiConvexOn.add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ₁ Φ₂ : ℝ → ℝ} {s : Set E} {f g : E → ℝ} (hf : IsPhiConvexOn Φ₁ s f)
    (hg : IsPhiConvexOn Φ₂ s g) : IsPhiConvexOn (Φ₁ + Φ₂) s (f + g) :=
  fun x hx y hy t ht ↦ by
    simp only [Pi.add_apply]
    linarith [hf hx hy ht, hg hx hy ht]

/-- Restricting a `Φ`-affine function to a subset preserves `Φ`-affinity. -/
theorem IsPhiAffineOn.mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s t : Set E} {f : E → ℝ} (hf : IsPhiAffineOn Φ s f) (hts : t ⊆ s) :
    IsPhiAffineOn Φ t f :=
  fun _ hx _ hy _ ht ↦ hf (hts hx) (hts hy) ht

/-- Scaling a `Φ`-affine function by `c ≥ 0` yields a `(c • Φ)`-affine function. -/
theorem IsPhiAffineOn.smul_of_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s : Set E} {f : E → ℝ} (hf : IsPhiAffineOn Φ s f) {c : ℝ} (hc : 0 ≤ c) :
    IsPhiAffineOn (c • Φ) s (c • f) := fun x hx y hy t ht ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show c * f (t • x + (1 - t) • y) - t * (c * f x) - (1 - t) * (c * f y) =
    c * (f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y) by ring, abs_mul, abs_of_nonneg hc]
  have h := mul_le_mul_of_nonneg_left (hf hx hy ht) hc
  linarith

/-- Adding a `Φ₁`-affine function and a `Φ₂`-affine function yields a
`(Φ₁ + Φ₂)`-affine function. -/
theorem IsPhiAffineOn.add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ₁ Φ₂ : ℝ → ℝ} {s : Set E} {f g : E → ℝ} (hf : IsPhiAffineOn Φ₁ s f)
    (hg : IsPhiAffineOn Φ₂ s g) : IsPhiAffineOn (Φ₁ + Φ₂) s (f + g) :=
  fun x hx y hy t ht ↦ by
    simp only [Pi.add_apply]
    have hsplit : (f (t • x + (1 - t) • y) + g (t • x + (1 - t) • y)) -
        t * (f x + g x) - (1 - t) * (f y + g y) =
        (f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y) +
        (g (t • x + (1 - t) • y) - t * g x - (1 - t) * g y) := by ring
    rw [hsplit]
    have habs := abs_add_le
      (f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y)
      (g (t • x + (1 - t) • y) - t * g x - (1 - t) * g y)
    linarith [hf hx hy ht, hg hx hy ht]

/-- Negating a `Φ`-affine function preserves `Φ`-affinity. -/
theorem IsPhiAffineOn.neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s : Set E} {f : E → ℝ} (hf : IsPhiAffineOn Φ s f) :
    IsPhiAffineOn Φ s (-f) := fun x hx y hy t ht ↦ by
  simp only [Pi.neg_apply]
  rw [show -f (t • x + (1 - t) • y) - t * -f x - (1 - t) * -f y =
    -(f (t • x + (1 - t) • y) - t * f x - (1 - t) * f y) by ring, abs_neg]
  exact hf hx hy ht

/-- Restricting a superadditive function to a subset preserves superadditivity. -/
theorem IsSuperadditiveOn.mono {Φ : ℝ → ℝ} {s t : Set ℝ}
    (hΦ : IsSuperadditiveOn Φ s) (hts : t ⊆ s) : IsSuperadditiveOn Φ t :=
  fun _ hx _ hy hxy ↦ hΦ (hts hx) (hts hy) (hts hxy)

/-- Scaling a superadditive function by `c ≥ 0` preserves superadditivity. -/
theorem IsSuperadditiveOn.smul_of_nonneg {Φ : ℝ → ℝ} {s : Set ℝ}
    (hΦ : IsSuperadditiveOn Φ s) {c : ℝ} (hc : 0 ≤ c) :
    IsSuperadditiveOn (c • Φ) s := fun x hx y hy hxy ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hΦ hx hy hxy) hc
  linarith

/-- Adding two superadditive functions on `s` yields a superadditive function on `s`. -/
theorem IsSuperadditiveOn.add {Φ₁ Φ₂ : ℝ → ℝ} {s : Set ℝ}
    (hΦ₁ : IsSuperadditiveOn Φ₁ s) (hΦ₂ : IsSuperadditiveOn Φ₂ s) :
    IsSuperadditiveOn (Φ₁ + Φ₂) s := fun x hx y hy hxy ↦ by
  simp only [Pi.add_apply]
  linarith [hΦ₁ hx hy hxy, hΦ₂ hx hy hxy]

end Closure

/-! ### Bridges to classical monotonicity, convexity, `IsEpsConvexOn`, and midpoints -/

section Bridges

/-- Every real-line `Φ`-Hölder function on `s` is `Φ`-monotone on `s`. -/
theorem IsPhiHolderOn.isPhiMonotoneOn {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiHolderOn Φ s f) : IsPhiMonotoneOn Φ s f := by
  rw [isPhiHolderOn_real_iff] at hf
  intro x hx y hy hxy
  have h := hf hx hy
  rw [abs_of_pos (sub_pos.mpr hxy)] at h
  linarith [(abs_le.mp h).2]

/-- If `f : ℝ → ℝ` is `Φ`-Hölder on `s`, then `-f` is `Φ`-monotone on `s`. -/
theorem IsPhiHolderOn.neg_isPhiMonotoneOn {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiHolderOn Φ s f) : IsPhiMonotoneOn Φ s (-f) :=
  hf.neg.isPhiMonotoneOn

/-- When `0 ≤ Φ 0`, a function `f : ℝ → ℝ` is `Φ`-Hölder on `s` if and only if both `f` and
`-f` are `Φ`-monotone on `s`. -/
theorem isPhiHolderOn_iff_isPhiMonotoneOn_and_neg {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hΦ : 0 ≤ Φ 0) :
    IsPhiHolderOn Φ s f ↔ IsPhiMonotoneOn Φ s f ∧ IsPhiMonotoneOn Φ s (-f) := by
  refine ⟨fun hf ↦ ⟨hf.isPhiMonotoneOn, hf.neg_isPhiMonotoneOn⟩, ?_⟩
  rintro ⟨hf, hnf⟩
  rw [isPhiHolderOn_real_iff]
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_of_pos (sub_pos.mpr hxy)]
    have h1 := hf hx hy hxy
    have h2 := hnf hx hy hxy
    simp only [Pi.neg_apply] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa only [sub_self, abs_zero] using hΦ
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm y x, abs_of_pos (sub_pos.mpr hyx)]
    have h1 := hf hy hx hyx
    have h2 := hnf hy hx hyx
    simp only [Pi.neg_apply] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `0`-monotonicity on `s` coincides with `MonotoneOn`. -/
theorem isPhiMonotoneOn_zero_iff_monotoneOn (s : Set ℝ) (f : ℝ → ℝ) :
    IsPhiMonotoneOn 0 s f ↔ MonotoneOn f s := by
  rw [isPhiMonotoneOn_iff]
  refine ⟨fun hf x hx y hy hxy ↦ ?_, fun hf x hx y hy hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · simpa only [Pi.zero_apply, add_zero] using hf hx hy hlt
  · simpa only [Pi.zero_apply, add_zero] using hf hx hy hxy.le

/-- On a convex set `s`, `0`-convexity coincides with `ConvexOn ℝ s`. -/
theorem isPhiConvexOn_zero_iff_convexOn {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (f : E → ℝ) :
    IsPhiConvexOn 0 s f ↔ ConvexOn ℝ s f := by
  rw [isPhiConvexOn_iff]
  refine ⟨fun hf ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun hf x hx y hy t ht ↦ ?_⟩
  · have h := hf hx hy ⟨ha, by linarith⟩
    simp only [Pi.zero_apply, mul_zero, add_zero] at h
    have hb_eq : b = 1 - a := by linarith
    simpa only [smul_eq_mul, hb_eq] using h
  · have h := hf.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simpa only [smul_eq_mul, Pi.zero_apply, mul_zero, add_zero] using h

/-- Every `ε`-convex function in the sense of `Convex.IsEpsConvexOn` is `Φ`-convex for the
constant modulus `Φ ≡ ε`. -/
theorem isPhiConvexOn_const_of_isEpsConvexOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} {s : Set E} {f : E → ℝ} (hf : Convex.IsEpsConvexOn ε s f) :
    IsPhiConvexOn (fun _ ↦ ε) s f := by
  rw [Convex.isEpsConvexOn_iff] at hf
  intro x hx y hy t ht
  have h := hf hx hy ht
  linarith

/-- Constant-modulus `Φ`-convexity (`Φ ≡ ε`) is equivalent to `Convex.IsEpsConvexOn ε`. -/
theorem isPhiConvexOn_const_iff_isEpsConvexOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiConvexOn (fun _ ↦ ε) s f ↔ Convex.IsEpsConvexOn ε s f := by
  rw [Convex.isEpsConvexOn_iff]
  refine ⟨fun hf x hx y hy t ht ↦ ?_, fun hf ↦ isPhiConvexOn_const_of_isEpsConvexOn
    ((Convex.isEpsConvexOn_iff ε s f).mpr hf)⟩
  have h := hf hx hy ht
  linarith

/-- Every `Φ`-affine function on `s` is `Φ`-convex on `s`. -/
theorem IsPhiAffineOn.isPhiConvexOn {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s : Set E} {f : E → ℝ} (hf : IsPhiAffineOn Φ s f) :
    IsPhiConvexOn Φ s f := fun x hx y hy t ht ↦ by
  have h := (abs_le.mp (hf hx hy ht)).2
  linarith

/-- If `f` is `Φ`-affine on `s`, then `-f` is `Φ`-convex on `s`. -/
theorem IsPhiAffineOn.neg_isPhiConvexOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ → ℝ} {s : Set E} {f : E → ℝ} (hf : IsPhiAffineOn Φ s f) :
    IsPhiConvexOn Φ s (-f) :=
  hf.neg.isPhiConvexOn

/-- A function `f` is `Φ`-affine on `s` if and only if both `f` and `-f` are `Φ`-convex on `s`. -/
theorem isPhiAffineOn_iff_isPhiConvexOn_and_neg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ℝ → ℝ) (s : Set E) (f : E → ℝ) :
    IsPhiAffineOn Φ s f ↔ IsPhiConvexOn Φ s f ∧ IsPhiConvexOn Φ s (-f) := by
  refine ⟨fun hf ↦ ⟨hf.isPhiConvexOn, hf.neg_isPhiConvexOn⟩, ?_⟩
  rintro ⟨hf, hnf⟩ x hx y hy t ht
  have h1 := hf hx hy ht
  have h2 := hnf hx hy ht
  simp only [Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Midpoint inequality for `Φ`-convex functions on a real seminormed space:
`f (midpoint ℝ x y) ≤ (f x + f y) / 2 + Φ (‖y - x‖ / 2)` for all `x, y ∈ s`. -/
theorem IsPhiConvexOn.midpoint_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {s : Set E} {f : E → ℝ} (hf : IsPhiConvexOn Φ s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f (midpoint ℝ x y) ≤ (f x + f y) / 2 + Φ (‖y - x‖ / 2) := by
  have h := hf hx hy (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y = midpoint ℝ x y := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hnorm1 : (1 - (1 / 2 : ℝ)) * ‖y - x‖ = ‖y - x‖ / 2 := by ring
  have hnorm2 : (1 / 2 : ℝ) * ‖y - x‖ = ‖y - x‖ / 2 := by ring
  rw [hmid, hnorm1, hnorm2] at h
  linarith

/-- Real-line midpoint inequality for `Φ`-convex functions:
`f ((x + y) / 2) ≤ (f x + f y) / 2 + Φ (|y - x| / 2)` for all `x, y ∈ s`. -/
theorem IsPhiConvexOn.midpoint_le_real {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f ((x + y) / 2) ≤ (f x + f y) / 2 + Φ (|y - x| / 2) := by
  have h := hf.midpoint_le hx hy
  rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, Real.norm_eq_abs] at h
  rwa [show (2⁻¹ : ℝ) * (x + y) = (x + y) / 2 by ring] at h

end Bridges

/-! ### Interval superadditivity and uniform-grid telescoping bounds -/

section SuperadditivityAndGrids

/-- Superadditivity on `[0, L]` implies `(k : ℝ) * Φ h ≤ Φ ((k : ℝ) * h)` whenever `1 ≤ k`,
`0 ≤ h`, and `(k : ℝ) * h ∈ [0, L]`. -/
theorem IsSuperadditiveOn.nsmul_le {Φ : ℝ → ℝ} {L : ℝ} (hΦ : IsSuperadditiveOn Φ (Icc 0 L))
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) (hkh : (k : ℝ) * h ∈ Icc 0 L) :
    (k : ℝ) * Φ h ≤ Φ ((k : ℝ) * h) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with hk1 | hk1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · have hk' : 1 ≤ k := by omega
      have hk_le : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
        push_cast
        nlinarith
      have h1_le : h ≤ ((k + 1 : ℕ) : ℝ) * h := by
        have hk1_real : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
        nlinarith
      have hkh_prev : (k : ℝ) * h ∈ Icc 0 L :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hh, hk_le.trans hkh.2⟩
      have hh_mem : h ∈ Icc 0 L := ⟨hh, h1_le.trans hkh.2⟩
      have hsum_mem : (k : ℝ) * h + h ∈ Icc 0 L := by
        rwa [show (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h by push_cast; ring]
      have hstep := hΦ hkh_prev hh_mem hsum_mem
      have hih := ih hk' hkh_prev
      rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) * Φ h = (k : ℝ) * Φ h + Φ h by push_cast; ring]
      linarith

/-- Superadditivity on `[0, L]` implies `(n : ℝ) * Φ (L / n) ≤ Φ L` for every `n ≠ 0` and
`0 ≤ L`. -/
theorem IsSuperadditiveOn.natCast_mul_div_le {Φ : ℝ → ℝ} {L : ℝ}
    (hΦ : IsSuperadditiveOn Φ (Icc 0 L)) {n : ℕ} (hn : n ≠ 0) (hL : 0 ≤ L) :
    (n : ℝ) * Φ (L / n) ≤ Φ L := by
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hdiv_nn : 0 ≤ L / n := div_nonneg hL (Nat.cast_nonneg n)
  have hmul_eq : (n : ℝ) * (L / n) = L := mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hn)
  have hmem : (n : ℝ) * (L / n) ∈ Icc 0 L := by
    rw [hmul_eq]
    exact ⟨hL, le_rfl⟩
  have h := hΦ.nsmul_le hn_pos hdiv_nn hmem
  rwa [hmul_eq] at h

/-- Uniform-grid telescoping bound for `Φ`-monotone functions: if `x : ℕ → ℝ` is strictly
increasing on `0..n` with values in `s` and step moduli bounded by `c`, then
`f (x j) ≤ f (x k) + ((k - j : ℕ) : ℝ) * c` for all `j ≤ k ≤ n`. -/
theorem IsPhiMonotoneOn.grid_apply_le {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiMonotoneOn Φ s f) {x : ℕ → ℝ} {n : ℕ} {c : ℝ}
    (hx_mono : ∀ i < n, x i < x (i + 1)) (hx_mem : ∀ i ≤ n, x i ∈ s)
    (hΦ_le : ∀ i < n, Φ (x (i + 1) - x i) ≤ c) :
    ∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ n → f (x j) ≤ f (x k) + ((k - j : ℕ) : ℝ) * c := by
  intro j k hjk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (Nat.le_add_right j d) (by omega)
    have h2 := hf (hx_mem (j + d) (by omega)) (hx_mem (j + d + 1) (by omega))
      (hx_mono (j + d) (by omega))
    have h3 := hΦ_le (j + d) (by omega)
    rw [show j + (d + 1) = j + d + 1 by omega]
    push_cast
    linarith

private lemma phiConvexOn_grid_slope_sub_le {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {N : ℕ}
    (hx : ∀ i ≤ N, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ N, x i ∈ s)
    {i p : ℕ} (hip : i + p + 1 ≤ N) :
    (f (x (i + 1)) - f (x i)) - (f (x (i + p + 1)) - f (x (i + p))) ≤ 2 * (p : ℝ) * Φ h := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 := ih (by omega)
    have hmid := hf.midpoint_le_real (hxs (i + p) (by omega)) (hxs (i + p + 2) (by omega))
    have hx_mid : (x (i + p) + x (i + p + 2)) / 2 = x (i + p + 1) := by
      rw [hx (i + p) (by omega), hx (i + p + 2) (by omega), hx (i + p + 1) (by omega)]
      push_cast
      ring
    have hx_dist : |x (i + p + 2) - x (i + p)| / 2 = h := by
      rw [hx (i + p + 2) (by omega), hx (i + p) (by omega)]
      have hdiff : a + ((i + p + 2 : ℕ) : ℝ) * h - (a + ((i + p : ℕ) : ℝ) * h) = 2 * h := by
        push_cast
        ring
      rw [hdiff, abs_of_nonneg (by linarith)]
      ring
    rw [hx_mid, hx_dist] at hmid
    rw [show i + (p + 1) + 1 = i + p + 2 by omega, show i + (p + 1) = i + p + 1 by omega]
    push_cast
    linarith

private lemma phiConvexOn_grid_pair_sub_step_le {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {n m : ℕ}
    (hmn : 2 * m ≤ n) (hx : ∀ i ≤ n, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ n, x i ∈ s)
    {d : ℕ} (hd : d < m) :
    (f (x (m - d)) + f (x (n - (m - d)))) -
      (f (x (m - d - 1)) + f (x (n - (m - d - 1)))) ≤
      2 * ((n - 2 * (m - d) + 1 : ℕ) : ℝ) * Φ h := by
  set i := m - d - 1
  set p := n - 2 * (m - d) + 1
  have hi1 : i + 1 = m - d := by omega
  have hip : i + p = n - (m - d) := by omega
  have hip1 : i + p + 1 = n - (m - d - 1) := by omega
  have hbound : i + p + 1 ≤ n := by omega
  have hslope := phiConvexOn_grid_slope_sub_le hf hh hx hxs hbound
  rw [hip1, hi1, hip] at hslope
  linarith

private lemma sub_le_of_step_bounds (S B : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ j < m, S (m - j) - S (m - j - 1) ≤ B (j + 1) - B j) :
    ∀ d ≤ m, S m - S (m - d) ≤ B d - B 0 := by
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hstep d (by omega)
    rw [show m - (d + 1) = m - d - 1 by omega]
    linarith

private lemma sub_zero_le_of_step_bounds (S C : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ k < m, S (k + 1) - S k ≤ C (k + 1) - C k) :
    ∀ k ≤ m, S k - S 0 ≤ C k - C 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hstep k (by omega)
    linarith

private lemma phiConvexOn_grid_pair_sub_zero_le {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {n m : ℕ}
    (hmn : 2 * m ≤ n) (hx : ∀ i ≤ n, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ n, x i ∈ s) :
    ∀ k ≤ m, (f (x k) + f (x (n - k))) - (f (x 0) + f (x (n - 0))) ≤
      2 * (k : ℝ) * ((n : ℝ) - k) * Φ h := by
  let S : ℕ → ℝ := fun k ↦ f (x k) + f (x (n - k))
  let C : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) * ((n : ℝ) - k) * Φ h
  have htel := sub_zero_le_of_step_bounds S C m fun k hk ↦ by
    set d := m - 1 - k
    have hd : d < m := by omega
    have hmd : m - d = k + 1 := by omega
    have hmd1 : m - d - 1 = k := by omega
    have hstep := phiConvexOn_grid_pair_sub_step_le hf hh hmn hx hxs hd
    rw [hmd1, hmd] at hstep
    have hcoef : ((n - 2 * (k + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1 := by
      have hnat : n - 2 * (k + 1) + 1 + 2 * k + 1 = n := by omega
      have hcast : ((n - 2 * (k + 1) + 1 : ℕ) : ℝ) + 2 * (k : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_one] at hcast ⊢
      linarith
    dsimp only [S, C]
    rw [hcoef] at hstep
    push_cast
    linarith
  intro k hk
  simpa only [S, C, Nat.cast_zero, mul_zero, sub_zero, zero_mul] using htel k hk

/-- Symmetric-pair step difference bound on an even uniform grid `n = 2 * m`: for `d < m`,
`(f (x (m - d)) + f (x (2 * m - (m - d)))) - (f (x (m - d - 1)) + f (x (2 * m - (m - d - 1))))`
is at most `(4 * d + 2) * Φ h`. -/
theorem IsPhiConvexOn.grid_pair_sub_step_le_even {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hx : ∀ i ≤ 2 * m, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ 2 * m, x i ∈ s) :
    ∀ d < m, (f (x (m - d)) + f (x (2 * m - (m - d)))) -
      (f (x (m - d - 1)) + f (x (2 * m - (m - d - 1)))) ≤ (4 * (d : ℝ) + 2) * Φ h := by
  intro d hd
  have hstep := phiConvexOn_grid_pair_sub_step_le hf hh (le_refl (2 * m)) hx hxs hd
  have hp : ((2 * m - 2 * (m - d) + 1 : ℕ) : ℝ) = 2 * (d : ℝ) + 1 := by
    have hnat : 2 * m - 2 * (m - d) + 1 = 2 * d + 1 := by omega
    rw [hnat]
    push_cast
    ring
  rw [hp] at hstep
  linarith

/-- Symmetric-pair center-to-`m - d` bound on an even uniform grid `n = 2 * m`: for `d ≤ m`,
`(f (x m) + f (x (2 * m - m))) - (f (x (m - d)) + f (x (2 * m - (m - d))))`
is at most `2 * d ^ 2 * Φ h`. -/
theorem IsPhiConvexOn.grid_pair_center_sub_le_even {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hx : ∀ i ≤ 2 * m, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ 2 * m, x i ∈ s) :
    ∀ d ≤ m, (f (x m) + f (x (2 * m - m))) -
      (f (x (m - d)) + f (x (2 * m - (m - d)))) ≤ 2 * (d : ℝ) ^ 2 * Φ h := by
  let S : ℕ → ℝ := fun k ↦ f (x k) + f (x (2 * m - k))
  let B : ℕ → ℝ := fun d ↦ 2 * (d : ℝ) ^ 2 * Φ h
  have htel := sub_le_of_step_bounds S B m fun j hj ↦ by
    have hstep := hf.grid_pair_sub_step_le_even hh hx hxs j hj
    dsimp only [S, B]
    push_cast
    linarith
  intro d hd
  simpa only [S, B, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, sub_zero] using htel d hd

/-- Symmetric-pair `k`-to-`0` bound on an even uniform grid `n = 2 * m`: for `k ≤ m`,
`(f (x k) + f (x (2 * m - k))) - (f (x 0) + f (x (2 * m - 0)))`
is at most `2 * k * (2 * m - k) * Φ h`. -/
theorem IsPhiConvexOn.grid_pair_sub_zero_le_even {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hx : ∀ i ≤ 2 * m, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ 2 * m, x i ∈ s) :
    ∀ k ≤ m, (f (x k) + f (x (2 * m - k))) -
      (f (x 0) + f (x (2 * m - 0))) ≤ 2 * (k : ℝ) * (2 * (m : ℝ) - k) * Φ h := by
  intro k hk
  have h := phiConvexOn_grid_pair_sub_zero_le hf hh (le_refl (2 * m)) hx hxs k hk
  push_cast at h
  exact h

/-- Symmetric-pair step difference bound on an odd uniform grid `n = 2 * m + 1`: for `d < m`,
`(f (x (m - d)) + f (x (2 * m + 1 - (m - d)))) -
(f (x (m - d - 1)) + f (x (2 * m + 1 - (m - d - 1))))` is at most `4 * (d + 1) * Φ h`. -/
theorem IsPhiConvexOn.grid_pair_sub_step_le_odd {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hx : ∀ i ≤ 2 * m + 1, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ 2 * m + 1, x i ∈ s) :
    ∀ d < m, (f (x (m - d)) + f (x (2 * m + 1 - (m - d)))) -
      (f (x (m - d - 1)) + f (x (2 * m + 1 - (m - d - 1)))) ≤ 4 * ((d : ℝ) + 1) * Φ h := by
  intro d hd
  have hstep := phiConvexOn_grid_pair_sub_step_le hf hh (Nat.le_succ (2 * m)) hx hxs hd
  have hp : ((2 * m + 1 - 2 * (m - d) + 1 : ℕ) : ℝ) = 2 * ((d : ℝ) + 1) := by
    have hnat : 2 * m + 1 - 2 * (m - d) + 1 = 2 * (d + 1) := by omega
    rw [hnat]
    push_cast
    ring
  rw [hp] at hstep
  linarith

/-- Symmetric-pair center-to-`m - d` bound on an odd uniform grid `n = 2 * m + 1`: for `d ≤ m`,
`(f (x m) + f (x (2 * m + 1 - m))) - (f (x (m - d)) + f (x (2 * m + 1 - (m - d))))`
is at most `2 * d * (d + 1) * Φ h`. -/
theorem IsPhiConvexOn.grid_pair_center_sub_le_odd {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hx : ∀ i ≤ 2 * m + 1, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ 2 * m + 1, x i ∈ s) :
    ∀ d ≤ m, (f (x m) + f (x (2 * m + 1 - m))) -
      (f (x (m - d)) + f (x (2 * m + 1 - (m - d)))) ≤
      2 * (d : ℝ) * ((d : ℝ) + 1) * Φ h := by
  let S : ℕ → ℝ := fun k ↦ f (x k) + f (x (2 * m + 1 - k))
  let B : ℕ → ℝ := fun d ↦ 2 * (d : ℝ) * ((d : ℝ) + 1) * Φ h
  have htel := sub_le_of_step_bounds S B m fun j hj ↦ by
    have hstep := hf.grid_pair_sub_step_le_odd hh hx hxs j hj
    dsimp only [S, B]
    push_cast
    linarith
  intro d hd
  simpa only [S, B, Nat.cast_zero, mul_zero, zero_add, zero_mul, sub_zero] using htel d hd

/-- Symmetric-pair `k`-to-`0` bound on an odd uniform grid `n = 2 * m + 1`: for `k ≤ m`,
`(f (x k) + f (x (2 * m + 1 - k))) - (f (x 0) + f (x (2 * m + 1 - 0)))`
is at most `2 * k * (2 * m + 1 - k) * Φ h`. -/
theorem IsPhiConvexOn.grid_pair_sub_zero_le_odd {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ s f) {x : ℕ → ℝ} {a h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hx : ∀ i ≤ 2 * m + 1, x i = a + (i : ℝ) * h) (hxs : ∀ i ≤ 2 * m + 1, x i ∈ s) :
    ∀ k ≤ m, (f (x k) + f (x (2 * m + 1 - k))) -
      (f (x 0) + f (x (2 * m + 1 - 0))) ≤ 2 * (k : ℝ) * (2 * (m : ℝ) + 1 - k) * Φ h := by
  intro k hk
  have h := phiConvexOn_grid_pair_sub_zero_le hf hh (Nat.le_succ (2 * m)) hx hxs k hk
  push_cast at h
  exact h

end SuperadditivityAndGrids

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: `x ↦ -x` is `Φ`-Hölder on `Set.univ` for `Φ t = t`. -/
private theorem isPhiHolderOn_neg_self_witness :
    IsPhiHolderOn (fun t : ℝ ↦ t) Set.univ (fun x : ℝ ↦ -x) := by
  rw [isPhiHolderOn_real_iff]
  intro x _ y _
  rw [show -x - -y = y - x by ring]

/-- Positive witness: `x ↦ -x` is `Φ`-monotone on `Set.univ` for `Φ t = t`. -/
private theorem isPhiMonotoneOn_neg_self_witness :
    IsPhiMonotoneOn (fun t : ℝ ↦ t) Set.univ (fun x : ℝ ↦ -x) :=
  isPhiHolderOn_neg_self_witness.isPhiMonotoneOn

/-- Negative witness: `x ↦ -x` is not monotone on `[0, 1]`. -/
private theorem not_monotoneOn_neg_self_Icc_witness :
    ¬ MonotoneOn (fun x : ℝ ↦ -x) (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h01 := h (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    zero_le_one
  norm_num at h01

/-- Positive witness: `x ↦ -x ^ 2` is `Φ`-affine on `Set.univ` for `Φ t = t ^ 2`. -/
private theorem isPhiAffineOn_neg_sq_witness :
    IsPhiAffineOn (fun t : ℝ ↦ t ^ 2) Set.univ (fun x : ℝ ↦ -(x ^ 2)) := by
  rw [isPhiAffineOn_real_iff]
  intro x _ y _ t ht
  have hid1 : -(t * x + (1 - t) * y) ^ 2 - t * -(x ^ 2) - (1 - t) * -(y ^ 2) =
      t * (1 - t) * (x - y) ^ 2 := by ring
  have hid2 : t * ((1 - t) * |y - x|) ^ 2 + (1 - t) * (t * |y - x|) ^ 2 =
      t * (1 - t) * (x - y) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  rw [hid1, hid2, abs_of_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (sq_nonneg (x - y)))]

/-- Positive witness: `x ↦ -x ^ 2` is `Φ`-convex on `Set.univ` for `Φ t = t ^ 2`. -/
private theorem isPhiConvexOn_neg_sq_witness :
    IsPhiConvexOn (fun t : ℝ ↦ t ^ 2) Set.univ (fun x : ℝ ↦ -(x ^ 2)) :=
  isPhiAffineOn_neg_sq_witness.isPhiConvexOn

/-- Negative witness: `x ↦ -x ^ 2` is not convex on `[0, 1]`. -/
private theorem not_convexOn_neg_sq_Icc_witness :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -(x ^ 2)) := by
  intro h
  have h01 := @h.2 0 (by norm_num) 1 (by norm_num) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h01

/-- Positive witness: `t ↦ t ^ 2` is superadditive on `[0, ∞)`. -/
private theorem isSuperadditiveOn_sq_Ici_witness :
    IsSuperadditiveOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) := fun x hx y hy _ ↦ by
  nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]

/-- Negative witness: `t ↦ t + 1` is not superadditive on `[0, ∞)`. -/
private theorem not_isSuperadditiveOn_add_one_Ici_witness :
    ¬ IsSuperadditiveOn (fun t : ℝ ↦ t + 1) (Set.Ici 0) := by
  intro h
  have h11 := h (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show (1 : ℝ) + 1 ∈ Ici 0 by norm_num)
  norm_num at h11

end Witnesses

end PaperLib.Function
