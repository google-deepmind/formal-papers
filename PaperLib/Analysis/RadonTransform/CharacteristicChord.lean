module

public import PaperLib.Analysis.RadonTransform.RigidLine

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytical Planar Radon Transforms of Centered and Roto-Translated Ellipses

This module establishes closed-form chord parameterizations, closed- and open-interval slice
preimage characterizations, unconditional planar and line Lebesgue integrability, exact Radon
transform profiles for centered and roto-translated ellipses, two-dimensional area and
one-dimensional projection integrals, circle specializations, and semi-axis positivity sharpness
in $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `MeasureTheory.planarCenteredEllipse`, `MeasureTheory.planarCenteredOpenEllipse`,
  `MeasureTheory.planarCenteredEllipse_subset_Icc_prod`,
  `MeasureTheory.convex_planarCenteredEllipse`,
  `MeasureTheory.convex_planarCenteredOpenEllipse`: closed and open centered planar ellipses,
  bounding-box containment, and convexity.
- `MeasureTheory.planarEllipseDirSq`, `MeasureTheory.planarEllipseDirSq_mul_quad_eq`,
  `MeasureTheory.planarEllipseEntryParam`, `MeasureTheory.planarEllipseExitParam`,
  `MeasureTheory.planarEllipseExitParam_sub_planarEllipseEntryParam`,
  `MeasureTheory.planarEllipseEntryParam_eq_planarEllipseExitParam_of_lt_sq`: directional support
  quadratic, Lagrange completion of the square, guarded chord entry/exit parameters, and exterior
  coincidence.
- `MeasureTheory.preimage_planarRadonLinePoint_planarCenteredEllipse_of_sq_le`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarCenteredEllipse_of_lt_sq`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_sq_lt`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_le_sq`: exact closed
  and open chord preimages along `planarRadonLinePoint`.
- `MeasureTheory.planarEllipseRadonProfile`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredEllipse`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredOpenEllipse`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredOpenEllipse_eq_profile`,
  `MeasureTheory.planarRadonTransform_indicator_preimage_planarRotoTranslate_planarCenteredEllipse`:
  analytical Radon profiles of closed, open, and roto-translated planar ellipses.
- `MeasureTheory.integral_planarRadonTransform_indicator_planarCenteredEllipse`,
  `MeasureTheory.integral_indicator_planarCenteredEllipse`,
  `MeasureTheory.volume_planarCenteredEllipse`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredEllipse_self`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredEllipse_neg_one_ne`: 1D/2D area
  integrals $\delta \pi a b$, circle specialization, and semi-axis positivity sharpness.

## References

* Monica Dessole, Marta Gatto, Davide Poggiali, Francesca Tedeschi, *Exact sinogram: an
  analytical approach to the Radon transform of phantoms*, arXiv:2302.06283 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

private lemma integral_planarRadonTransform_aux {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ : ℝ) :
    (∫ t : ℝ, planarRadonTransform f θ t) = ∫ xy : ℝ × ℝ, f xy := by
  have h := cosineFourierTransform1D_planarRadonTransform hf θ 0
  rw [cosineFourierTransform1D_apply] at h
  simpa only [zero_mul, Real.cos_zero, mul_one] using h

section CenteredEllipse

/-- The centered closed planar ellipse
$E_{a, b} = \{(x, y) \in \mathbb{R} \times \mathbb{R} : x^2 / a^2 + y^2 / b^2 \le 1\}$. -/
def planarCenteredEllipse (a b : ℝ) : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | xy.1 ^ 2 / a ^ 2 + xy.2 ^ 2 / b ^ 2 ≤ 1}

/-- Definitional unfolding of `MeasureTheory.planarCenteredEllipse`. -/
lemma planarCenteredEllipse_def (a b : ℝ) :
    planarCenteredEllipse a b = {xy : ℝ × ℝ | xy.1 ^ 2 / a ^ 2 + xy.2 ^ 2 / b ^ 2 ≤ 1} := rfl

/-- Membership characterization for `MeasureTheory.planarCenteredEllipse`. -/
@[simp, grind =] theorem mem_planarCenteredEllipse_iff {a b : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarCenteredEllipse a b ↔ xy.1 ^ 2 / a ^ 2 + xy.2 ^ 2 / b ^ 2 ≤ 1 := Iff.rfl

/-- `planarCenteredEllipse a b` is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_planarCenteredEllipse (a b : ℝ) : IsClosed (planarCenteredEllipse a b) :=
  isClosed_le (by fun_prop) continuous_const

/-- `planarCenteredEllipse a b` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_planarCenteredEllipse (a b : ℝ) :
    MeasurableSet (planarCenteredEllipse a b) :=
  (isClosed_planarCenteredEllipse a b).measurableSet

/-- The centered open planar ellipse
$E_{a, b}^\circ = \{(x, y) \in \mathbb{R} \times \mathbb{R} : x^2 / a^2 + y^2 / b^2 < 1\}$. -/
def planarCenteredOpenEllipse (a b : ℝ) : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | xy.1 ^ 2 / a ^ 2 + xy.2 ^ 2 / b ^ 2 < 1}

/-- Definitional unfolding of `MeasureTheory.planarCenteredOpenEllipse`. -/
lemma planarCenteredOpenEllipse_def (a b : ℝ) :
    planarCenteredOpenEllipse a b = {xy : ℝ × ℝ | xy.1 ^ 2 / a ^ 2 + xy.2 ^ 2 / b ^ 2 < 1} := rfl

/-- Membership characterization for `MeasureTheory.planarCenteredOpenEllipse`. -/
@[simp, grind =] theorem mem_planarCenteredOpenEllipse_iff {a b : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarCenteredOpenEllipse a b ↔ xy.1 ^ 2 / a ^ 2 + xy.2 ^ 2 / b ^ 2 < 1 := Iff.rfl

/-- `planarCenteredOpenEllipse a b` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarCenteredOpenEllipse (a b : ℝ) : IsOpen (planarCenteredOpenEllipse a b) :=
  isOpen_lt (by fun_prop) continuous_const

/-- `planarCenteredOpenEllipse a b` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_planarCenteredOpenEllipse (a b : ℝ) :
    MeasurableSet (planarCenteredOpenEllipse a b) :=
  (isOpen_planarCenteredOpenEllipse a b).measurableSet

/-- The open centered ellipse `planarCenteredOpenEllipse a b` is contained in the closed centered
ellipse `planarCenteredEllipse a b`. -/
theorem planarCenteredOpenEllipse_subset_planarCenteredEllipse (a b : ℝ) :
    planarCenteredOpenEllipse a b ⊆ planarCenteredEllipse a b :=
  fun _ hxy ↦ mem_planarCenteredEllipse_iff.mpr (mem_planarCenteredOpenEllipse_iff.mp hxy).le

/-- For $a > 0$ and $b > 0$, `planarCenteredEllipse a b` is contained in the bounding rectangle
$[-a, a] \times [-b, b]$. -/
theorem planarCenteredEllipse_subset_Icc_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    planarCenteredEllipse a b ⊆ Set.Icc (-a) a ×ˢ Set.Icc (-b) b := by
  rintro ⟨x, y⟩ hxy
  rw [mem_planarCenteredEllipse_iff] at hxy
  have hx_nonneg : 0 ≤ x ^ 2 / a ^ 2 := div_nonneg (sq_nonneg x) (sq_nonneg a)
  have hy_nonneg : 0 ≤ y ^ 2 / b ^ 2 := div_nonneg (sq_nonneg y) (sq_nonneg b)
  have hx_sq : x ^ 2 ≤ a ^ 2 := (div_le_one (sq_pos_of_pos ha)).mp (by linarith)
  have hy_sq : y ^ 2 ≤ b ^ 2 := (div_le_one (sq_pos_of_pos hb)).mp (by linarith)
  have hx_abs : |x| ≤ a := by
    have h := sq_le_sq.mp hx_sq
    rwa [abs_of_pos ha] at h
  have hy_abs : |y| ≤ b := by
    have h := sq_le_sq.mp hy_sq
    rwa [abs_of_pos hb] at h
  exact ⟨abs_le.mp hx_abs, abs_le.mp hy_abs⟩

/-- For $a > 0$ and $b > 0$, `planarCenteredEllipse a b` is compact in
$\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_planarCenteredEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (planarCenteredEllipse a b) :=
  ((isCompact_Icc (a := -a) (b := a)).prod
    (isCompact_Icc (a := -b) (b := b))).of_isClosed_subset
    (isClosed_planarCenteredEllipse a b) (planarCenteredEllipse_subset_Icc_prod ha hb)

private lemma convex_combination_sq_div_add_le (a b x₁ y₁ x₂ y₂ : ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u * x₁ + v * x₂) ^ 2 / a ^ 2 + (u * y₁ + v * y₂) ^ 2 / b ^ 2 ≤
      u * (x₁ ^ 2 / a ^ 2 + y₁ ^ 2 / b ^ 2) + v * (x₂ ^ 2 / a ^ 2 + y₂ ^ 2 / b ^ 2) := by
  have hx_sq : (u * x₁ + v * x₂) ^ 2 ≤ u * x₁ ^ 2 + v * x₂ ^ 2 := by
    have hid : (u * x₁ + v * x₂) ^ 2 =
        (u + v) * (u * x₁ ^ 2 + v * x₂ ^ 2) - u * v * (x₁ - x₂) ^ 2 := by ring
    rw [hid, huv, one_mul]
    nlinarith [mul_nonneg hu hv, sq_nonneg (x₁ - x₂)]
  have hy_sq : (u * y₁ + v * y₂) ^ 2 ≤ u * y₁ ^ 2 + v * y₂ ^ 2 := by
    have hid : (u * y₁ + v * y₂) ^ 2 =
        (u + v) * (u * y₁ ^ 2 + v * y₂ ^ 2) - u * v * (y₁ - y₂) ^ 2 := by ring
    rw [hid, huv, one_mul]
    nlinarith [mul_nonneg hu hv, sq_nonneg (y₁ - y₂)]
  have hx_div := div_le_div_of_nonneg_right hx_sq (sq_nonneg a)
  have hy_div := div_le_div_of_nonneg_right hy_sq (sq_nonneg b)
  calc
    (u * x₁ + v * x₂) ^ 2 / a ^ 2 + (u * y₁ + v * y₂) ^ 2 / b ^ 2
      ≤ (u * x₁ ^ 2 + v * x₂ ^ 2) / a ^ 2 + (u * y₁ ^ 2 + v * y₂ ^ 2) / b ^ 2 :=
        add_le_add hx_div hy_div
    _ = u * (x₁ ^ 2 / a ^ 2 + y₁ ^ 2 / b ^ 2) + v * (x₂ ^ 2 / a ^ 2 + y₂ ^ 2 / b ^ 2) := by ring

/-- The centered closed ellipse `planarCenteredEllipse a b` is convex in
$\mathbb{R} \times \mathbb{R}$. -/
theorem convex_planarCenteredEllipse (a b : ℝ) : Convex ℝ (planarCenteredEllipse a b) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ u v hu hv huv
  rw [mem_planarCenteredEllipse_iff] at h₁ h₂ ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  calc
    (u * x₁ + v * x₂) ^ 2 / a ^ 2 + (u * y₁ + v * y₂) ^ 2 / b ^ 2
      ≤ u * (x₁ ^ 2 / a ^ 2 + y₁ ^ 2 / b ^ 2) + v * (x₂ ^ 2 / a ^ 2 + y₂ ^ 2 / b ^ 2) :=
        convex_combination_sq_div_add_le a b x₁ y₁ x₂ y₂ hu hv huv
    _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left h₁ hu)
        (mul_le_mul_of_nonneg_left h₂ hv)
    _ = 1 := by linear_combination huv

/-- The centered open ellipse `planarCenteredOpenEllipse a b` is convex in
$\mathbb{R} \times \mathbb{R}$. -/
theorem convex_planarCenteredOpenEllipse (a b : ℝ) : Convex ℝ (planarCenteredOpenEllipse a b) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ u v hu hv huv
  rw [mem_planarCenteredOpenEllipse_iff] at h₁ h₂ ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hle := convex_combination_sq_div_add_le a b x₁ y₁ x₂ y₂ hu hv huv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1
    linarith
  · have hstrict :
        u * (x₁ ^ 2 / a ^ 2 + y₁ ^ 2 / b ^ 2) + v * (x₂ ^ 2 / a ^ 2 + y₂ ^ 2 / b ^ 2) <
          u * 1 + v * 1 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hu_pos)
        (mul_le_mul_of_nonneg_left h₂.le hv)
    linarith

/-- For $a > 0$ and $b > 0$, the constant attenuation indicator on `planarCenteredEllipse a b` has
compact support. -/
theorem hasCompactSupport_indicator_planarCenteredEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) :
    HasCompactSupport (Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_planarCenteredEllipse ha hb)
    Set.support_indicator_subset

/-- For $a > 0$ and $b > 0$, the constant attenuation indicator on `planarCenteredEllipse a b` is
Lebesgue integrable on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_indicator_planarCenteredEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (δ : ℝ) :
    Integrable (Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ)) volume := by
  rw [integrable_indicator_iff (measurableSet_planarCenteredEllipse a b)]
  exact integrableOn_const (hs := (isCompact_planarCenteredEllipse ha hb).measure_lt_top.ne)

/-- For $a > 0$ and $b > 0$, the constant attenuation indicator on `planarCenteredOpenEllipse a b`
is Lebesgue integrable on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_indicator_planarCenteredOpenEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) :
    Integrable (Set.indicator (planarCenteredOpenEllipse a b) (fun _ ↦ δ)) volume := by
  rw [integrable_indicator_iff (measurableSet_planarCenteredOpenEllipse a b)]
  have hlt : volume (planarCenteredOpenEllipse a b) < ⊤ :=
    (measure_mono (planarCenteredOpenEllipse_subset_planarCenteredEllipse a b)).trans_lt
      (isCompact_planarCenteredEllipse ha hb).measure_lt_top
  exact integrableOn_const hlt.ne

/-- Squared directional support radius $D_{a, b}(\theta) = b^2 \sin^2\theta + a^2 \cos^2\theta$ of
the centered ellipse $E_{a, b}$ along normal angle $\theta$. -/
noncomputable def planarEllipseDirSq (a b θ : ℝ) : ℝ :=
  b ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.cos θ ^ 2

/-- Function-level unfolding of `MeasureTheory.planarEllipseDirSq`. -/
lemma planarEllipseDirSq_def (a b : ℝ) :
    planarEllipseDirSq a b = fun θ : ℝ ↦ b ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.cos θ ^ 2 := rfl

/-- Pointwise evaluation of `MeasureTheory.planarEllipseDirSq`. -/
@[simp, grind =] theorem planarEllipseDirSq_apply (a b θ : ℝ) :
    planarEllipseDirSq a b θ = b ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.cos θ ^ 2 := rfl

/-- Nonnegativity $D_{a, b}(\theta) \ge 0$ for all $a, b, \theta \in \mathbb{R}$. -/
theorem planarEllipseDirSq_nonneg (a b θ : ℝ) : 0 ≤ planarEllipseDirSq a b θ :=
  add_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg _)) (mul_nonneg (sq_nonneg a) (sq_nonneg _))

/-- Strict positivity $D_{a, b}(\theta) > 0$ for $a > 0$, $b > 0$, and all $\theta \in \mathbb{R}$.
-/
theorem planarEllipseDirSq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < planarEllipseDirSq a b θ := by
  rw [planarEllipseDirSq_apply]
  by_cases hsin : Real.sin θ = 0
  · have hcos : Real.cos θ ^ 2 = 1 := by
      have h := Real.cos_sq_add_sin_sq θ
      rw [hsin] at h
      linarith
    rw [hsin, hcos]
    nlinarith [sq_pos_of_pos ha]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb) (sq_pos_of_ne_zero hsin))
      (mul_nonneg (sq_nonneg a) (sq_nonneg _))

/-- Lagrange completion-of-the-square identity along $\gamma_{\theta, p}(s)$:
$D_{a, b}(\theta)\bigl(b^2(p\cos\theta - s\sin\theta)^2 + a^2(p\sin\theta + s\cos\theta)^2\bigr)
= \bigl(D_{a, b}(\theta)s + p(a^2 - b^2)\sin\theta\cos\theta\bigr)^2 + a^2 b^2 p^2$. -/
theorem planarEllipseDirSq_mul_quad_eq (a b θ p s : ℝ) :
    planarEllipseDirSq a b θ *
        (b ^ 2 * (p * Real.cos θ - s * Real.sin θ) ^ 2 +
          a ^ 2 * (p * Real.sin θ + s * Real.cos θ) ^ 2) =
      (planarEllipseDirSq a b θ * s + p * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ) ^ 2 +
        a ^ 2 * b ^ 2 * p ^ 2 := by
  rw [planarEllipseDirSq_apply]
  linear_combination
    a ^ 2 * b ^ 2 * p ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * Real.cos_sq_add_sin_sq θ

/-- Shifted Lagrange completion-of-the-square identity subtracting $a^2 b^2 D_{a, b}(\theta)$ from
both sides of `planarEllipseDirSq_mul_quad_eq`. -/
theorem planarEllipseDirSq_mul_quad_sub_eq (a b θ p s : ℝ) :
    planarEllipseDirSq a b θ *
        (b ^ 2 * (p * Real.cos θ - s * Real.sin θ) ^ 2 +
          a ^ 2 * (p * Real.sin θ + s * Real.cos θ) ^ 2 - a ^ 2 * b ^ 2) =
      (planarEllipseDirSq a b θ * s + p * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ) ^ 2 -
        a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - p ^ 2) := by
  linear_combination planarEllipseDirSq_mul_quad_eq a b θ p s

/-- Entry line parameter $s_-(a, b, \theta, t)$ at which the Radon line $\gamma_{\theta, t}$ enters
the centered ellipse $E_{a, b}$. -/
noncomputable def planarEllipseEntryParam (a b θ t : ℝ) : ℝ :=
  (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) -
      a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) /
    planarEllipseDirSq a b θ

/-- Function-level unfolding of `MeasureTheory.planarEllipseEntryParam`. -/
lemma planarEllipseEntryParam_def (a b θ : ℝ) :
    planarEllipseEntryParam a b θ = fun t : ℝ ↦
      (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) -
          a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) /
        planarEllipseDirSq a b θ := rfl

/-- Pointwise evaluation of `MeasureTheory.planarEllipseEntryParam`. -/
@[simp, grind =] theorem planarEllipseEntryParam_apply (a b θ t : ℝ) :
    planarEllipseEntryParam a b θ t =
      (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) -
          a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) /
        planarEllipseDirSq a b θ := rfl

/-- Exit line parameter $s_+(a, b, \theta, t)$ at which the Radon line $\gamma_{\theta, t}$ exits
the centered ellipse $E_{a, b}$. -/
noncomputable def planarEllipseExitParam (a b θ t : ℝ) : ℝ :=
  (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) +
      a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) /
    planarEllipseDirSq a b θ

/-- Function-level unfolding of `MeasureTheory.planarEllipseExitParam`. -/
lemma planarEllipseExitParam_def (a b θ : ℝ) :
    planarEllipseExitParam a b θ = fun t : ℝ ↦
      (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) +
          a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) /
        planarEllipseDirSq a b θ := rfl

/-- Pointwise evaluation of `MeasureTheory.planarEllipseExitParam`. -/
@[simp, grind =] theorem planarEllipseExitParam_apply (a b θ t : ℝ) :
    planarEllipseExitParam a b θ t =
      (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) +
          a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) /
        planarEllipseDirSq a b θ := rfl

/-- Ordering $s_-(a, b, \theta, t) \le s_+(a, b, \theta, t)$ of the ellipse chord parameters for
$a > 0$ and $b > 0$. -/
theorem planarEllipseEntryParam_le_planarEllipseExitParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ t : ℝ) :
    planarEllipseEntryParam a b θ t ≤ planarEllipseExitParam a b θ t := by
  rw [planarEllipseEntryParam_apply, planarEllipseExitParam_apply,
    div_le_div_iff_of_pos_right (planarEllipseDirSq_pos ha hb θ)]
  have hrad : 0 ≤ a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) :=
    mul_nonneg (mul_nonneg ha.le hb.le) (Real.sqrt_nonneg _)
  linarith

/-- Guarded chord-length difference
$s_+ - s_- = 2ab\sqrt{D_{a, b}(\theta) - t^2} / D_{a, b}(\theta)$ for $a > 0$, $b > 0$, and
$t^2 \le D_{a, b}(\theta)$. -/
theorem planarEllipseExitParam_sub_planarEllipseEntryParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {θ t : ℝ} (ht : t ^ 2 ≤ planarEllipseDirSq a b θ) :
    planarEllipseExitParam a b θ t - planarEllipseEntryParam a b θ t =
      2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) / planarEllipseDirSq a b θ := by
  have hD : 0 < planarEllipseDirSq a b θ := planarEllipseDirSq_pos ha hb θ
  have hlhs : 0 ≤ planarEllipseExitParam a b θ t - planarEllipseEntryParam a b θ t :=
    sub_nonneg.mpr (planarEllipseEntryParam_le_planarEllipseExitParam ha hb θ t)
  have hrhs :
      0 ≤ 2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) / planarEllipseDirSq a b θ :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha.le) hb.le) (Real.sqrt_nonneg _)) hD.le
  refine (sq_eq_sq₀ hlhs hrhs).mp ?_
  rw [planarEllipseEntryParam_apply, planarEllipseExitParam_apply, div_sub_div_same, div_pow,
    div_pow]
  congr 1
  calc
    (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) +
          a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) -
        (t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) -
          a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2))) ^ 2
      = 4 * a ^ 2 * b ^ 2 * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) ^ 2 := by ring
    _ = 4 * a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
      rw [Real.sq_sqrt (sub_nonneg.mpr ht)]
    _ = (2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) ^ 2 := by
      symm
      calc
        (2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) ^ 2
          = 4 * a ^ 2 * b ^ 2 * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) ^ 2 := by ring
        _ = 4 * a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
          rw [Real.sq_sqrt (sub_nonneg.mpr ht)]

/-- Outside the directional support $D_{a, b}(\theta) < t^2$ (for $a > 0$ and $b > 0$), the entry
and exit parameters coincide: $s_-(a, b, \theta, t) = s_+(a, b, \theta, t)$. -/
theorem planarEllipseEntryParam_eq_planarEllipseExitParam_of_lt_sq {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {θ t : ℝ} (ht : planarEllipseDirSq a b θ < t ^ 2) :
    planarEllipseEntryParam a b θ t = planarEllipseExitParam a b θ t := by
  have hD : planarEllipseDirSq a b θ ≠ 0 := (planarEllipseDirSq_pos ha hb θ).ne'
  rw [planarEllipseEntryParam_apply, planarEllipseExitParam_apply, div_eq_div_iff hD hD,
    Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ht.le)]
  ring

/-- Outside the directional support $D_{a, b}(\theta) < t^2$ (for $a > 0$ and $b > 0$), the chord
parameter difference vanishes: $s_+(a, b, \theta, t) - s_-(a, b, \theta, t) = 0$. -/
theorem planarEllipseExitParam_sub_planarEllipseEntryParam_of_lt_sq {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {θ t : ℝ} (ht : planarEllipseDirSq a b θ < t ^ 2) :
    planarEllipseExitParam a b θ t - planarEllipseEntryParam a b θ t = 0 := by
  rw [planarEllipseEntryParam_eq_planarEllipseExitParam_of_lt_sq ha hb ht, sub_self]

private lemma mem_planarCenteredEllipse_planarRadonLinePoint_iff {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (θ t s : ℝ) :
    planarRadonLinePoint θ t s ∈ planarCenteredEllipse a b ↔
      (planarEllipseDirSq a b θ * s - t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2)) ^ 2 ≤
        a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hab2 : 0 < a ^ 2 * b ^ 2 := mul_pos ha2 hb2
  have hD : 0 < planarEllipseDirSq a b θ := planarEllipseDirSq_pos ha hb θ
  rw [mem_planarCenteredEllipse_iff, planarRadonLinePoint_fst, planarRadonLinePoint_snd,
    div_add_div _ _ ha2.ne' hb2.ne', div_le_one hab2]
  have hmul :
      (t * Real.cos θ - s * Real.sin θ) ^ 2 * b ^ 2 +
          a ^ 2 * (t * Real.sin θ + s * Real.cos θ) ^ 2 ≤ a ^ 2 * b ^ 2 ↔
        planarEllipseDirSq a b θ *
          (b ^ 2 * (t * Real.cos θ - s * Real.sin θ) ^ 2 +
            a ^ 2 * (t * Real.sin θ + s * Real.cos θ) ^ 2 - a ^ 2 * b ^ 2) ≤ 0 := by
    constructor
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
    · intro h
      contrapose! h
      exact mul_pos hD (by linarith)
  have hlin :
      planarEllipseDirSq a b θ * s + t * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ =
        planarEllipseDirSq a b θ * s - t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) := by ring
  rw [hmul, planarEllipseDirSq_mul_quad_sub_eq, hlin, sub_nonpos]

private lemma mem_planarCenteredOpenEllipse_planarRadonLinePoint_iff {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (θ t s : ℝ) :
    planarRadonLinePoint θ t s ∈ planarCenteredOpenEllipse a b ↔
      (planarEllipseDirSq a b θ * s - t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2)) ^ 2 <
        a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hab2 : 0 < a ^ 2 * b ^ 2 := mul_pos ha2 hb2
  have hD : 0 < planarEllipseDirSq a b θ := planarEllipseDirSq_pos ha hb θ
  rw [mem_planarCenteredOpenEllipse_iff, planarRadonLinePoint_fst, planarRadonLinePoint_snd,
    div_add_div _ _ ha2.ne' hb2.ne', div_lt_one hab2]
  have hmul :
      (t * Real.cos θ - s * Real.sin θ) ^ 2 * b ^ 2 +
          a ^ 2 * (t * Real.sin θ + s * Real.cos θ) ^ 2 < a ^ 2 * b ^ 2 ↔
        planarEllipseDirSq a b θ *
          (b ^ 2 * (t * Real.cos θ - s * Real.sin θ) ^ 2 +
            a ^ 2 * (t * Real.sin θ + s * Real.cos θ) ^ 2 - a ^ 2 * b ^ 2) < 0 := by
    constructor
    · intro h
      exact mul_neg_of_pos_of_neg hD (by linarith)
    · intro h
      contrapose! h
      exact mul_nonneg hD.le (by linarith)
  have hlin :
      planarEllipseDirSq a b θ * s + t * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ =
        planarEllipseDirSq a b θ * s - t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2) := by ring
  rw [hmul, planarEllipseDirSq_mul_quad_sub_eq, hlin, sub_neg]

/-- Exact slice preimage of `planarCenteredEllipse a b` along $\gamma_{\theta, t}$ when
$t^2 \le D_{a, b}(\theta)$: the intersection is the closed interval $[s_-, s_+]$. -/
theorem preimage_planarRadonLinePoint_planarCenteredEllipse_of_sq_le {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {θ t : ℝ} (ht : t ^ 2 ≤ planarEllipseDirSq a b θ) :
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredEllipse a b} =
      Set.Icc (planarEllipseEntryParam a b θ t) (planarEllipseExitParam a b θ t) := by
  have hD : 0 < planarEllipseDirSq a b θ := planarEllipseDirSq_pos ha hb θ
  have hrad_nonneg : 0 ≤ a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) :=
    mul_nonneg (mul_nonneg ha.le hb.le) (Real.sqrt_nonneg _)
  have hrad_sq :
      (a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) ^ 2 =
        a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
    calc
      (a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) ^ 2 =
          a ^ 2 * b ^ 2 * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) ^ 2 := by ring
      _ = a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
          rw [Real.sq_sqrt (sub_nonneg.mpr ht)]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [mem_planarCenteredEllipse_planarRadonLinePoint_iff ha hb θ t s, ← hrad_sq, sq_le_sq,
    abs_of_nonneg hrad_nonneg, abs_le, planarEllipseEntryParam_apply, planarEllipseExitParam_apply,
    div_le_iff₀ hD, le_div_iff₀ hD]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Exact slice preimage of `planarCenteredEllipse a b` along $\gamma_{\theta, t}$ when
$D_{a, b}(\theta) < t^2$: the line misses the closed ellipse completely. -/
theorem preimage_planarRadonLinePoint_planarCenteredEllipse_of_lt_sq {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {θ t : ℝ} (ht : planarEllipseDirSq a b θ < t ^ 2) :
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredEllipse a b} = ∅ := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [mem_planarCenteredEllipse_planarRadonLinePoint_iff ha hb θ t s]
  have hneg : a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)) (sub_neg.mpr ht)
  have hsq :
      0 ≤ (planarEllipseDirSq a b θ * s - t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2)) ^ 2 :=
    sq_nonneg _
  linarith

/-- Exact slice preimage of `planarCenteredOpenEllipse a b` along $\gamma_{\theta, t}$ when
$t^2 < D_{a, b}(\theta)$: the intersection is the open interval $(s_-, s_+)$. -/
theorem preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_sq_lt {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {θ t : ℝ} (ht : t ^ 2 < planarEllipseDirSq a b θ) :
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredOpenEllipse a b} =
      Set.Ioo (planarEllipseEntryParam a b θ t) (planarEllipseExitParam a b θ t) := by
  have hD : 0 < planarEllipseDirSq a b θ := planarEllipseDirSq_pos ha hb θ
  have hrad_pos : 0 < a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) :=
    mul_pos (mul_pos ha hb) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  have hrad_sq :
      (a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) ^ 2 =
        a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
    calc
      (a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2)) ^ 2 =
          a ^ 2 * b ^ 2 * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) ^ 2 := by ring
      _ = a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) := by
          rw [Real.sq_sqrt (sub_nonneg.mpr ht.le)]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [mem_planarCenteredOpenEllipse_planarRadonLinePoint_iff ha hb θ t s, ← hrad_sq, sq_lt_sq,
    abs_of_pos hrad_pos, abs_lt, planarEllipseEntryParam_apply, planarEllipseExitParam_apply,
    div_lt_iff₀ hD, lt_div_iff₀ hD]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Exact slice preimage of `planarCenteredOpenEllipse a b` along $\gamma_{\theta, t}$ when
$D_{a, b}(\theta) \le t^2$: the line misses the open ellipse completely. -/
theorem preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_le_sq {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {θ t : ℝ} (ht : planarEllipseDirSq a b θ ≤ t ^ 2) :
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredOpenEllipse a b} = ∅ := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [mem_planarCenteredOpenEllipse_planarRadonLinePoint_iff ha hb θ t s]
  have hnonpos : a ^ 2 * b ^ 2 * (planarEllipseDirSq a b θ - t ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg a) (sq_nonneg b)) (sub_nonpos.mpr ht)
  have hsq :
      0 ≤ (planarEllipseDirSq a b θ * s - t * Real.sin θ * Real.cos θ * (b ^ 2 - a ^ 2)) ^ 2 :=
    sq_nonneg _
  linarith

/-- For $a > 0$, $b > 0$, and every $(\delta, \theta, t) \in \mathbb{R}^3$, the line slice of the
constant indicator on `planarCenteredEllipse a b` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_planarRadonLinePoint_indicator_planarCenteredEllipse {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (δ θ t : ℝ) :
    Integrable
      (fun s : ℝ ↦ Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ)
        (planarRadonLinePoint θ t s))
      volume := by
  rcases le_or_gt (t ^ 2) (planarEllipseDirSq a b θ) with ht | ht
  · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_Icc δ
      (preimage_planarRadonLinePoint_planarCenteredEllipse_of_sq_le ha hb ht)
  · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_empty δ
      (preimage_planarRadonLinePoint_planarCenteredEllipse_of_lt_sq ha hb ht)

/-- For $a > 0$, $b > 0$, and every $(\delta, \theta, t) \in \mathbb{R}^3$, the line slice of the
constant indicator on `planarCenteredOpenEllipse a b` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_planarRadonLinePoint_indicator_planarCenteredOpenEllipse {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (δ θ t : ℝ) :
    Integrable
      (fun s : ℝ ↦ Set.indicator (planarCenteredOpenEllipse a b) (fun _ ↦ δ)
        (planarRadonLinePoint θ t s))
      volume := by
  rcases lt_or_ge (t ^ 2) (planarEllipseDirSq a b θ) with ht | ht
  · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_Ioo δ
      (preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_sq_lt ha hb ht)
  · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_empty δ
      (preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_le_sq ha hb ht)

/-- Closed-form analytical Radon profile of the centered ellipse $E_{a, b}$ with
attenuation $\delta$. -/
noncomputable def planarEllipseRadonProfile (a b δ θ t : ℝ) : ℝ :=
  if t ^ 2 ≤ planarEllipseDirSq a b θ then
    δ * (2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) / planarEllipseDirSq a b θ)
  else 0

/-- Function-level unfolding of `MeasureTheory.planarEllipseRadonProfile`. -/
lemma planarEllipseRadonProfile_def (a b δ θ : ℝ) :
    planarEllipseRadonProfile a b δ θ = fun t : ℝ ↦
      if t ^ 2 ≤ planarEllipseDirSq a b θ then
        δ * (2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) / planarEllipseDirSq a b θ)
      else 0 := rfl

/-- Pointwise evaluation of `MeasureTheory.planarEllipseRadonProfile`. -/
@[simp low, grind =] theorem planarEllipseRadonProfile_apply (a b δ θ t : ℝ) :
    planarEllipseRadonProfile a b δ θ t =
      if t ^ 2 ≤ planarEllipseDirSq a b θ then
        δ * (2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) / planarEllipseDirSq a b θ)
      else 0 := rfl

/-- Evaluation of `planarEllipseRadonProfile` inside the directional support $t^2 \le
D_{a, b}(\theta)$. -/
theorem planarEllipseRadonProfile_of_sq_le {a b δ θ t : ℝ} (ht : t ^ 2 ≤ planarEllipseDirSq a b θ) :
    planarEllipseRadonProfile a b δ θ t =
      δ * (2 * a * b * Real.sqrt (planarEllipseDirSq a b θ - t ^ 2) /
        planarEllipseDirSq a b θ) := by
  rw [planarEllipseRadonProfile_apply]
  simp only [ht, ↓reduceIte]

/-- Vanishing of `planarEllipseRadonProfile` outside the directional support $D_{a, b}(\theta) <
t^2$. -/
theorem planarEllipseRadonProfile_of_lt_sq {a b δ θ t : ℝ} (ht : planarEllipseDirSq a b θ < t ^ 2) :
    planarEllipseRadonProfile a b δ θ t = 0 := by
  rw [planarEllipseRadonProfile_apply]
  simp only [not_le_of_gt ht, ↓reduceIte]

/-- Analytical planar Radon transform of the constant attenuation indicator on the centered closed
ellipse `planarCenteredEllipse a b` for $a > 0$ and $b > 0$. -/
theorem planarRadonTransform_indicator_planarCenteredEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (δ θ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ)) θ t =
      planarEllipseRadonProfile a b δ θ t := by
  rcases le_or_gt (t ^ 2) (planarEllipseDirSq a b θ) with ht | ht
  · rw [planarRadonTransform_indicator_of_preimage_eq_Icc δ
        (preimage_planarRadonLinePoint_planarCenteredEllipse_of_sq_le ha hb ht)
        (planarEllipseEntryParam_le_planarEllipseExitParam ha hb θ t),
      planarEllipseExitParam_sub_planarEllipseEntryParam ha hb ht,
      planarEllipseRadonProfile_of_sq_le ht]
  · rw [planarRadonTransform_indicator_of_preimage_eq_empty δ
        (preimage_planarRadonLinePoint_planarCenteredEllipse_of_lt_sq ha hb ht),
      planarEllipseRadonProfile_of_lt_sq ht]

/-- Analytical planar Radon transform of the constant attenuation indicator on the centered open
ellipse `planarCenteredOpenEllipse a b` for $a > 0$ and $b > 0$. -/
theorem planarRadonTransform_indicator_planarCenteredOpenEllipse_eq_profile {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (δ θ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredOpenEllipse a b) (fun _ ↦ δ)) θ t =
      planarEllipseRadonProfile a b δ θ t := by
  rcases lt_or_ge (t ^ 2) (planarEllipseDirSq a b θ) with ht | ht
  · rw [planarRadonTransform_indicator_of_preimage_eq_Ioo δ
        (preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_sq_lt ha hb ht)
        (planarEllipseEntryParam_le_planarEllipseExitParam ha hb θ t),
      planarEllipseExitParam_sub_planarEllipseEntryParam ha hb ht.le,
      planarEllipseRadonProfile_of_sq_le ht.le]
  · rw [planarRadonTransform_indicator_of_preimage_eq_empty δ
        (preimage_planarRadonLinePoint_planarCenteredOpenEllipse_of_le_sq ha hb ht)]
    rcases eq_or_lt_of_le ht with heq | hlt
    · rw [planarEllipseRadonProfile_of_sq_le heq.symm.le, sub_eq_zero.mpr heq, Real.sqrt_zero,
        mul_zero, zero_div, mul_zero]
    · rw [planarEllipseRadonProfile_of_lt_sq hlt]

/-- Equality of the planar Radon transforms of the open and closed centered ellipse indicators for
$a > 0$ and $b > 0$. -/
theorem planarRadonTransform_indicator_planarCenteredOpenEllipse {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (δ θ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredOpenEllipse a b) (fun _ ↦ δ)) θ t =
      planarRadonTransform (Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ)) θ t := by
  rw [planarRadonTransform_indicator_planarCenteredOpenEllipse_eq_profile ha hb δ θ t,
    planarRadonTransform_indicator_planarCenteredEllipse ha hb δ θ t]

/-- Analytical planar Radon transform of a roto-translated closed ellipse indicator
$\mathbf{1}_{T_{x_0, y_0, \varphi}^{-1}(E_{a, b})}^\delta$ for $a > 0$ and $b > 0$. -/
theorem planarRadonTransform_indicator_preimage_planarRotoTranslate_planarCenteredEllipse
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ φ δ θ p : ℝ) :
    planarRadonTransform
        (Set.indicator (planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredEllipse a b)
          (fun _ ↦ δ)) θ p =
      planarEllipseRadonProfile a b δ (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) := by
  rw [planarRadonTransform_indicator_preimage_planarRotoTranslate,
    planarRadonTransform_indicator_planarCenteredEllipse ha hb]

private lemma intervalIntegral_sqrt_sq_sub_sq {R : ℝ} (hR : 0 < R) :
    (∫ t in -R..R, Real.sqrt (R ^ 2 - t ^ 2)) = Real.pi * R ^ 2 / 2 := by
  have hpoint : ∀ t : ℝ, Real.sqrt (R ^ 2 - t ^ 2) = R * Real.sqrt (1 - (R⁻¹ * t) ^ 2) := fun t ↦ by
    have hfac : R ^ 2 - t ^ 2 = R ^ 2 * (1 - (R⁻¹ * t) ^ 2) := by
      field_simp [hR.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sqrt (1 - x ^ 2))
    (inv_ne_zero hR.ne')]
  have hlo : R⁻¹ * -R = -1 := by field_simp [hR.ne']
  have hhi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
  rw [hlo, hhi, inv_inv, integral_sqrt_one_sub_sq]
  ring

/-- Integrating the planar Radon transform of the centered ellipse indicator over $t \in \mathbb{R}$
at any angle $\theta \in \mathbb{R}$ recovers $\delta \pi a b$ for $a > 0$ and $b > 0$. -/
theorem integral_planarRadonTransform_indicator_planarCenteredEllipse {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (δ θ : ℝ) :
    (∫ t : ℝ, planarRadonTransform (Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ)) θ t) =
      δ * Real.pi * a * b := by
  simp_rw [planarRadonTransform_indicator_planarCenteredEllipse ha hb δ θ]
  set D := planarEllipseDirSq a b θ
  have hD : 0 < D := planarEllipseDirSq_pos ha hb θ
  set R := Real.sqrt D
  have hR : 0 < R := Real.sqrt_pos.mpr hD
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD.le
  have hprof : planarEllipseRadonProfile a b δ θ =
      (Set.Icc (-R) R).indicator (fun t ↦ (δ * (2 * a * b / D)) * Real.sqrt (R ^ 2 - t ^ 2)) := by
    ext t
    have hmem : t ∈ Set.Icc (-R) R ↔ t ^ 2 ≤ D := by
      rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg t) hR.le, sq_abs, hR_sq]
    by_cases ht : t ^ 2 ≤ D
    · rw [planarEllipseRadonProfile_of_sq_le ht, Set.indicator_of_mem (hmem.mpr ht), hR_sq]
      ring
    · rw [planarEllipseRadonProfile_of_lt_sq (lt_of_not_ge ht),
        Set.indicator_of_notMem (mt hmem.mp ht)]
  rw [hprof, integral_indicator measurableSet_Icc,
    Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_const_mul, intervalIntegral_sqrt_sq_sub_sq hR, hR_sq]
  field_simp [hD.ne']

/-- Two-dimensional Lebesgue integral $\int_{\mathbb{R} \times \mathbb{R}}
\mathbf{1}_{E_{a, b}}^\delta = \delta \pi a b$ for $a > 0$ and $b > 0$. -/
theorem integral_indicator_planarCenteredEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (δ : ℝ) :
    (∫ xy : ℝ × ℝ, Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ) xy) =
      δ * Real.pi * a * b := by
  rw [← integral_planarRadonTransform_aux (integrable_indicator_planarCenteredEllipse ha hb δ) 0,
    integral_planarRadonTransform_indicator_planarCenteredEllipse ha hb δ 0]

/-- Two-dimensional Lebesgue volume $\mathrm{vol}(E_{a, b}) = \pi a b$ of the centered closed planar
ellipse for $a > 0$ and $b > 0$. -/
theorem volume_planarCenteredEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (planarCenteredEllipse a b) = ENNReal.ofReal (Real.pi * a * b) := by
  have hfin : volume (planarCenteredEllipse a b) ≠ ⊤ :=
    (isCompact_planarCenteredEllipse ha hb).measure_lt_top.ne
  have hreal : volume.real (planarCenteredEllipse a b) = Real.pi * a * b := by
    have hint := integral_indicator_planarCenteredEllipse ha hb 1
    rw [integral_indicator (measurableSet_planarCenteredEllipse a b), setIntegral_const,
      smul_eq_mul, mul_one, one_mul] at hint
    exact hint
  rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def, hreal]

/-- Isotropic circle specialization $D_{a, a}(\theta) = a^2$ of `planarEllipseDirSq`. -/
theorem planarEllipseDirSq_self (a θ : ℝ) : planarEllipseDirSq a a θ = a ^ 2 := by
  rw [planarEllipseDirSq_apply]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Circle specialization of `planarEllipseRadonProfile` when $b = a > 0$:
$2 \delta \sqrt{a^2 - t^2}$ for $t^2 \le a^2$ and $0$ otherwise. -/
theorem planarEllipseRadonProfile_self {a : ℝ} (ha : 0 < a) (δ θ t : ℝ) :
    planarEllipseRadonProfile a a δ θ t =
      if t ^ 2 ≤ a ^ 2 then 2 * δ * Real.sqrt (a ^ 2 - t ^ 2) else 0 := by
  rw [planarEllipseRadonProfile_apply, planarEllipseDirSq_self]
  split_ifs with ht
  · field_simp [ha.ne']
  · rfl

/-- Circle specialization of the centered ellipse Radon transform when $b = a > 0$:
$\mathcal{R}(\mathbf{1}_{E_{a, a}}^\delta)(\theta, t) = 2\delta\sqrt{a^2 - t^2}$ for
$t^2 \le a^2$ and $0$ otherwise. -/
theorem planarRadonTransform_indicator_planarCenteredEllipse_self {a : ℝ} (ha : 0 < a)
    (δ θ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredEllipse a a) (fun _ ↦ δ)) θ t =
      if t ^ 2 ≤ a ^ 2 then 2 * δ * Real.sqrt (a ^ 2 - t ^ 2) else 0 := by
  rw [planarRadonTransform_indicator_planarCenteredEllipse ha ha δ θ t,
    planarEllipseRadonProfile_self ha δ θ t]

/-- Sharpness counterexample for $a > 0$ in `planarRadonTransform_indicator_planarCenteredEllipse`:
at $a = -1 < 0$, $b = 1$, $\delta = 1$, $\theta = 0$, $t = 0$, the Radon transform equals $2$ while
`planarEllipseRadonProfile (-1) 1 1 0 0` equals $-2$. -/
theorem planarRadonTransform_indicator_planarCenteredEllipse_neg_one_ne :
    planarRadonTransform (Set.indicator (planarCenteredEllipse (-1) 1) (fun _ ↦ (1 : ℝ))) 0 0 ≠
      planarEllipseRadonProfile (-1) 1 1 0 0 := by
  have heq : planarCenteredEllipse (-1) 1 = planarCenteredEllipse 1 1 := by
    ext ⟨x, y⟩
    simp [planarCenteredEllipse_def]
  rw [heq, planarRadonTransform_indicator_planarCenteredEllipse zero_lt_one zero_lt_one 1 0 0,
    planarEllipseRadonProfile_apply, planarEllipseRadonProfile_apply, planarEllipseDirSq_apply,
    planarEllipseDirSq_apply]
  norm_num

end CenteredEllipse

end MeasureTheory
