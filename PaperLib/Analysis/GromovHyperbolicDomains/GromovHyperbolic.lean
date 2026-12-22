module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Gromov Hyperbolic Spaces, Four-Point Condition, and Rough Similarities

This module develops Gromov $\delta$-hyperbolic pseudometric spaces, Gromov hyperbolic spaces, the
exact four-point metric characterization, Gromov's basepoint-change theorem with sharp $2\delta$
doubling constant, rough similarities and rough isometries together with quantitative invariance of
hyperbolicity, sharp one-sided additive distortion pullbacks, isometric and subspace inheritance,
bounded-diameter and ultrametric classes, and concrete nontrivial positive and negative witnesses on
$\mathbb{R}$ and the Euclidean plane $\mathbb{R}^2$.

## Main declarations

- `Metric.IsDeltaHyperbolic`, `Metric.isDeltaHyperbolic_def`, `Metric.isDeltaHyperbolic_iff`,
  `Metric.IsDeltaHyperbolic.nonneg`, `Metric.IsDeltaHyperbolic.le_gromovProduct_add`,
  `Metric.IsDeltaHyperbolic.gromovProduct_ge`, `Metric.IsDeltaHyperbolic.mono`:
  Gromov $\delta$-hyperbolicity via the Gromov product inequality
  $\min((x, y)_w, (y, z)_w) - \delta \le (x, z)_w$ over all basepoints $w$.
- `Metric.IsGromovHyperbolicSpace`, `Metric.isGromovHyperbolicSpace_iff`,
  `Metric.IsDeltaHyperbolic.isGromovHyperbolicSpace`:
  existential typeclass mixin for Gromov hyperbolic pseudometric spaces.
- `Metric.isDeltaHyperbolic_iff_four_point`, `Metric.IsDeltaHyperbolic.four_point`,
  `Metric.isDeltaHyperbolic_two_mul_of_basepoint`:
  exact equivalence with the four-point condition
  $d(x_1, x_3) + d(x_2, x_4) \le \max(d(x_1, x_2) + d(x_3, x_4), d(x_1, x_4) + d(x_2, x_3)) +
  2\delta$ and Gromov's single-basepoint criterion yielding $2\delta$-hyperbolicity.
- `Metric.IsRoughSimilarity`, `Metric.isRoughSimilarity_def`, `Metric.isRoughSimilarity_iff`,
  `Metric.IsRoughSimilarity.lam_pos`, `Metric.IsRoughSimilarity.nonneg`,
  `Metric.IsRoughSimilarity.id`, `Metric.IsRoughSimilarity.comp`, `Metric.IsRoughIsometry`,
  `Metric.isRoughIsometry_def`, `Metric.isRoughIsometry_iff`:
  $(\lambda, C)$-rough similarities and $C$-rough isometries between pseudometric spaces.
- `Metric.IsRoughSimilarity.isDeltaHyperbolic`, `Metric.IsRoughSimilarity.isGromovHyperbolicSpace`,
  `Metric.IsRoughIsometry.isDeltaHyperbolic`, `Metric.isDeltaHyperbolic_of_dist_sandwich`,
  `Isometry.isDeltaHyperbolic`, `Isometry.isGromovHyperbolicSpace`,
  `Metric.IsDeltaHyperbolic.subtype`, `Metric.Subtype.instIsGromovHyperbolicSpace`:
  pullback of hyperbolicity along rough similarities with constant $(\delta + 2C)/\lambda$,
  one-sided additive sandwiches with sharp constant $\delta + C$, isometries, and subspaces.
- `Metric.isDeltaHyperbolic_of_diam_le`, `Metric.isDeltaHyperbolic_zero_of_isUltrametricDist`,
  `Metric.isGromovHyperbolicSpace_of_isUltrametricDist`, `Metric.isDeltaHyperbolic_real_zero`,
  `Metric.instIsGromovHyperbolicSpaceReal`, `Metric.not_isDeltaHyperbolic_euclidean_fin_two`,
  `Metric.not_isGromovHyperbolicSpace_euclidean_fin_two`:
  hyperbolicity of bounded spaces and ultrametric spaces, $0$-hyperbolicity of $\mathbb{R}$, and
  non-hyperbolicity of the Euclidean plane $\mathbb{R}^2$.

## Source correspondence

-
  `Metric.IsDeltaHyperbolic`, `Metric.IsGromovHyperbolicSpace`,
  `Metric.isDeltaHyperbolic_iff_four_point`, `Metric.isDeltaHyperbolic_two_mul_of_basepoint`,
  `Metric.IsRoughSimilarity`, `Metric.IsRoughIsometry`,
  `Metric.IsRoughSimilarity.isDeltaHyperbolic`.
-
  `Metric.IsDeltaHyperbolic`, `Metric.isDeltaHyperbolic_def`, `Metric.isDeltaHyperbolic_iff`,
  `Metric.IsDeltaHyperbolic.nonneg`, `Metric.IsDeltaHyperbolic.le_gromovProduct_add`,
  `Metric.IsDeltaHyperbolic.gromovProduct_ge`, `Metric.IsDeltaHyperbolic.mono`,
  `Metric.IsGromovHyperbolicSpace`, `Metric.isGromovHyperbolicSpace_iff`,
  `Metric.IsDeltaHyperbolic.isGromovHyperbolicSpace`, `Metric.IsRoughSimilarity`,
  `Metric.isRoughSimilarity_def`, `Metric.isRoughSimilarity_iff`,
  `Metric.IsRoughSimilarity.lam_pos`, `Metric.IsRoughSimilarity.nonneg`,
  `Metric.IsRoughSimilarity.id`, `Metric.IsRoughSimilarity.comp`, `Metric.IsRoughIsometry`,
  `Metric.isRoughIsometry_def`, `Metric.isRoughIsometry_iff`.
-
  `Metric.isDeltaHyperbolic_iff_four_point`, `Metric.IsDeltaHyperbolic.four_point`,
  `Metric.isDeltaHyperbolic_two_mul_of_basepoint`.
-
  `Metric.IsRoughSimilarity.isDeltaHyperbolic`,
  `Metric.IsRoughSimilarity.isGromovHyperbolicSpace`,
  `Metric.IsRoughIsometry.isDeltaHyperbolic`, `Metric.isDeltaHyperbolic_of_dist_sandwich`,
  `Isometry.isDeltaHyperbolic`, `Isometry.isGromovHyperbolicSpace`,
  `Metric.IsDeltaHyperbolic.subtype`, `Metric.Subtype.instIsGromovHyperbolicSpace`,
  `Metric.isDeltaHyperbolic_of_diam_le`, `Metric.isDeltaHyperbolic_zero_of_isUltrametricDist`,
  `Metric.isGromovHyperbolicSpace_of_isUltrametricDist`, `Metric.isDeltaHyperbolic_real_zero`,
  `Metric.instIsGromovHyperbolicSpaceReal`, `Metric.not_isDeltaHyperbolic_euclidean_fin_two`,
  `Metric.not_isGromovHyperbolicSpace_euclidean_fin_two`.

## References

* Katrin Tent, *On universal‐homogeneous hyperbolic graphs and spaces and their isometry
  groups*, arXiv:2502.14813 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

section Defs

/-- A pseudometric space $X$ is *Gromov $\delta$-hyperbolic* (for $\delta \in \mathbb{R}$) if
$\delta \ge 0$ and for every basepoint $w \in X$ and all points $x, y, z \in X$, the Gromov product
satisfies $\min((x, y)_w, (y, z)_w) - \delta \le (x, z)_w$. -/
def IsDeltaHyperbolic (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ w x y z : X,
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z

/-- Explicit equational unfolding of `Metric.IsDeltaHyperbolic`. -/
lemma isDeltaHyperbolic_def (X : Type*) [PseudoMetricSpace X] (δ : ℝ) :
    IsDeltaHyperbolic X δ =
      (0 ≤ δ ∧ ∀ w x y z : X,
        min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z) :=
  rfl

/-- Logical characterization of `Metric.IsDeltaHyperbolic` by nonnegativity of $\delta$ and the
universal Gromov product inequality. -/
@[simp, grind =]
lemma isDeltaHyperbolic_iff {X : Type*} [PseudoMetricSpace X] {δ : ℝ} :
    IsDeltaHyperbolic X δ ↔
      0 ≤ δ ∧ ∀ w x y z : X,
        min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z :=
  Iff.rfl

/-- If $X$ is Gromov $\delta$-hyperbolic, then $\delta \ge 0$. -/
lemma IsDeltaHyperbolic.nonneg {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsDeltaHyperbolic X δ) : 0 ≤ δ :=
  h.1

/-- In a Gromov $\delta$-hyperbolic space $X$, every quadruple $w, x, y, z \in X$ satisfies
$\min((x, y)_w, (y, z)_w) \le (x, z)_w + \delta$. -/
lemma IsDeltaHyperbolic.le_gromovProduct_add {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsDeltaHyperbolic X δ) (w x y z : X) :
    min (gromovProduct w x y) (gromovProduct w y z) ≤ gromovProduct w x z + δ :=
  sub_le_iff_le_add.mp (h.2 w x y z)

/-- In a Gromov $\delta$-hyperbolic space $X$, every quadruple $w, x, y, z \in X$ satisfies
$\min((x, y)_w, (y, z)_w) - \delta \le (x, z)_w$. -/
lemma IsDeltaHyperbolic.gromovProduct_ge {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsDeltaHyperbolic X δ) (w x y z : X) :
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z :=
  h.2 w x y z

/-- Monotonicity of Gromov $\delta$-hyperbolicity in the hyperbolicity constant: if
$\delta_1 \le \delta_2$ and $X$ is $\delta_1$-hyperbolic, then $X$ is $\delta_2$-hyperbolic. -/
lemma IsDeltaHyperbolic.mono {X : Type*} [PseudoMetricSpace X] {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (h : IsDeltaHyperbolic X δ₁) : IsDeltaHyperbolic X δ₂ :=
  ⟨h.nonneg.trans hδ, fun w x y z ↦
    (sub_le_sub_left hδ _).trans (h.gromovProduct_ge w x y z)⟩

/-- A pseudometric space $X$ is a *Gromov hyperbolic space* if it is Gromov $\delta$-hyperbolic for
some constant $\delta \in \mathbb{R}$. -/
class IsGromovHyperbolicSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a hyperbolicity constant $\delta$ for $X$. -/
  exists_isDeltaHyperbolic : ∃ δ : ℝ, IsDeltaHyperbolic X δ

/-- A pseudometric space $X$ satisfies `Metric.IsGromovHyperbolicSpace` if and only if there exists
$\delta \in \mathbb{R}$ such that $X$ is Gromov $\delta$-hyperbolic. -/
lemma isGromovHyperbolicSpace_iff (X : Type*) [PseudoMetricSpace X] :
    IsGromovHyperbolicSpace X ↔ ∃ δ : ℝ, IsDeltaHyperbolic X δ :=
  ⟨fun h ↦ h.exists_isDeltaHyperbolic, fun h ↦ ⟨h⟩⟩

/-- Every Gromov $\delta$-hyperbolic pseudometric space is a Gromov hyperbolic space. -/
lemma IsDeltaHyperbolic.isGromovHyperbolicSpace {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsDeltaHyperbolic X δ) : IsGromovHyperbolicSpace X :=
  ⟨⟨δ, h⟩⟩

end Defs

section FourPointAndBasepoint

/-- Exact four-point characterization of Gromov $\delta$-hyperbolicity: a pseudometric space $X$ is
$\delta$-hyperbolic if and only if $\delta \ge 0$ and for all $x_1, x_2, x_3, x_4 \in X$,
$d(x_1, x_3) + d(x_2, x_4) \le \max(d(x_1, x_2) + d(x_3, x_4), d(x_1, x_4) + d(x_2, x_3)) +
2\delta$. -/
theorem isDeltaHyperbolic_iff_four_point {X : Type*} [PseudoMetricSpace X] {δ : ℝ} :
    IsDeltaHyperbolic X δ ↔
      0 ≤ δ ∧ ∀ x₁ x₂ x₃ x₄ : X,
        dist x₁ x₃ + dist x₂ x₄ ≤
          max (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃) + 2 * δ := by
  rw [isDeltaHyperbolic_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₁ x₂ x₃ x₄ ↦ ?_, fun h w x y z ↦ ?_⟩
  · have hgp := h x₄ x₁ x₂ x₃
    simp only [gromovProduct_eq] at hgp
    rcases min_choice ((dist x₄ x₁ + dist x₄ x₂ - dist x₁ x₂) / 2)
      ((dist x₄ x₂ + dist x₄ x₃ - dist x₂ x₃) / 2) with hmin | hmin
    · rw [hmin] at hgp
      linarith [le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃),
        dist_comm x₄ x₁, dist_comm x₄ x₂, dist_comm x₄ x₃]
    · rw [hmin] at hgp
      linarith [le_max_right (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃),
        dist_comm x₄ x₁, dist_comm x₄ x₂, dist_comm x₄ x₃]
  · have hfp := h x y z w
    simp only [gromovProduct_eq]
    rcases max_choice (dist x y + dist z w) (dist x w + dist y z) with hmax | hmax
    · rw [hmax] at hfp
      linarith [min_le_left ((dist w x + dist w y - dist x y) / 2)
        ((dist w y + dist w z - dist y z) / 2),
        dist_comm w x, dist_comm w y, dist_comm w z]
    · rw [hmax] at hfp
      linarith [min_le_right ((dist w x + dist w y - dist x y) / 2)
        ((dist w y + dist w z - dist y z) / 2),
        dist_comm w x, dist_comm w y, dist_comm w z]

/-- In a Gromov $\delta$-hyperbolic space $X$, every quadruple $x_1, x_2, x_3, x_4 \in X$ satisfies
the four-point inequality
$d(x_1, x_3) + d(x_2, x_4) \le \max(d(x_1, x_2) + d(x_3, x_4), d(x_1, x_4) + d(x_2, x_3)) +
2\delta$. -/
theorem IsDeltaHyperbolic.four_point {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsDeltaHyperbolic X δ) (x₁ x₂ x₃ x₄ : X) :
    dist x₁ x₃ + dist x₂ x₄ ≤
      max (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃) + 2 * δ :=
  (isDeltaHyperbolic_iff_four_point.mp h).2 x₁ x₂ x₃ x₄

/-- Gromov's basepoint-change theorem: if $\delta \ge 0$ and the Gromov product inequality
$\min((x, y)_o, (y, z)_o) - \delta \le (x, z)_o$ holds at a single basepoint $o \in X$ for all
$x, y, z \in X$, then $X$ is Gromov $(2\delta)$-hyperbolic. -/
theorem isDeltaHyperbolic_two_mul_of_basepoint {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hδ : 0 ≤ δ) (o : X)
    (ho : ∀ x y z : X,
      min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z) :
    IsDeltaHyperbolic X (2 * δ) := by
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨by positivity, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  have hbound : ∀ a b c d : X,
      gromovProduct o a d ≤ gromovProduct o a b →
      gromovProduct o b c ≤ gromovProduct o a b →
      min (gromovProduct o a b + gromovProduct o c d)
        (gromovProduct o a d + gromovProduct o b c) ≤
        gromovProduct o a c + gromovProduct o b d + 2 * δ := by
    intro a b c d had_ab hbc_ab
    have h₁ : min (gromovProduct o b a) (gromovProduct o a d) - δ ≤ gromovProduct o b d :=
      ho b a d
    rw [gromovProduct_comm o b a, min_eq_right had_ab] at h₁
    have h₂ : min (gromovProduct o a b) (gromovProduct o b c) - δ ≤ gromovProduct o a c :=
      ho a b c
    rw [min_eq_right hbc_ab] at h₂
    linarith [min_le_right (gromovProduct o a b + gromovProduct o c d)
      (gromovProduct o a d + gromovProduct o b c)]
  suffices hgp :
      min (gromovProduct o x₁ x₂ + gromovProduct o x₃ x₄)
        (gromovProduct o x₁ x₄ + gromovProduct o x₂ x₃) ≤
        gromovProduct o x₁ x₃ + gromovProduct o x₂ x₄ + 2 * δ by
    simp only [gromovProduct_eq] at hgp
    rcases min_choice
      ((dist o x₁ + dist o x₂ - dist x₁ x₂) / 2 + (dist o x₃ + dist o x₄ - dist x₃ x₄) / 2)
      ((dist o x₁ + dist o x₄ - dist x₁ x₄) / 2 + (dist o x₂ + dist o x₃ - dist x₂ x₃) / 2) with
      hmin | hmin
    · rw [hmin] at hgp
      linarith [le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)]
    · rw [hmin] at hgp
      linarith [le_max_right (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)]
  rcases le_total (max (gromovProduct o x₁ x₂) (gromovProduct o x₃ x₄))
    (max (gromovProduct o x₁ x₄) (gromovProduct o x₂ x₃)) with hM | hM
  · rcases le_total (gromovProduct o x₁ x₄) (gromovProduct o x₂ x₃) with h23 | h14
    · rw [max_eq_right h23] at hM
      have h₁ : gromovProduct o x₂ x₁ ≤ gromovProduct o x₂ x₃ := by
        simpa only [gromovProduct_comm o x₂ x₁] using (le_max_left _ _).trans hM
      have h₂ : gromovProduct o x₃ x₄ ≤ gromovProduct o x₂ x₃ :=
        (le_max_right _ _).trans hM
      simpa only [gromovProduct_comm o x₂ x₄, gromovProduct_comm o x₃ x₁,
        gromovProduct_comm o x₄ x₁, gromovProduct_comm o x₂ x₁, add_comm, min_comm] using
        hbound x₂ x₃ x₄ x₁ h₁ h₂
    · rw [max_eq_left h14] at hM
      have h₁ : gromovProduct o x₁ x₂ ≤ gromovProduct o x₁ x₄ :=
        (le_max_left _ _).trans hM
      have h₂ : gromovProduct o x₄ x₃ ≤ gromovProduct o x₁ x₄ := by
        simpa only [gromovProduct_comm o x₄ x₃] using (le_max_right _ _).trans hM
      simpa only [gromovProduct_comm o x₄ x₂, gromovProduct_comm o x₃ x₂,
        gromovProduct_comm o x₄ x₃, min_comm] using hbound x₁ x₄ x₃ x₂ h₁ h₂
  · rcases le_total (gromovProduct o x₁ x₂) (gromovProduct o x₃ x₄) with h34 | h12
    · rw [max_eq_right h34] at hM
      have h₁ : gromovProduct o x₃ x₂ ≤ gromovProduct o x₃ x₄ := by
        simpa only [gromovProduct_comm o x₃ x₂] using (le_max_right _ _).trans hM
      have h₂ : gromovProduct o x₄ x₁ ≤ gromovProduct o x₃ x₄ := by
        simpa only [gromovProduct_comm o x₄ x₁] using (le_max_left _ _).trans hM
      simpa only [gromovProduct_comm o x₃ x₁, gromovProduct_comm o x₄ x₂,
        gromovProduct_comm o x₃ x₂, gromovProduct_comm o x₄ x₁, add_comm] using
        hbound x₃ x₄ x₁ x₂ h₁ h₂
    · rw [max_eq_left h12] at hM
      exact hbound x₁ x₂ x₃ x₄ ((le_max_left _ _).trans hM) ((le_max_right _ _).trans hM)

end FourPointAndBasepoint

section RoughSimilarity

/-- A map $f : X \to Y$ between pseudometric spaces is a *$(\lambda, C)$-rough similarity* (for
$\lambda, C \in \mathbb{R}$) if $\lambda > 0$, $C \ge 0$, and
$|d_Y(f(x_1), f(x_2)) - \lambda d_X(x_1, x_2)| \le C$ for all $x_1, x_2 \in X$. -/
def IsRoughSimilarity {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (lam C : ℝ) : Prop :=
  0 < lam ∧ 0 ≤ C ∧ ∀ x₁ x₂ : X, |dist (f x₁) (f x₂) - lam * dist x₁ x₂| ≤ C

/-- Explicit equational unfolding of `Metric.IsRoughSimilarity`. -/
lemma isRoughSimilarity_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (lam C : ℝ) :
    IsRoughSimilarity f lam C =
      (0 < lam ∧ 0 ≤ C ∧ ∀ x₁ x₂ : X, |dist (f x₁) (f x₂) - lam * dist x₁ x₂| ≤ C) :=
  rfl

/-- Logical characterization of `Metric.IsRoughSimilarity` by positivity of $\lambda$,
nonnegativity of $C$, and uniform additive error $C$ from scaling distances by $\lambda$. -/
@[simp, grind =]
lemma isRoughSimilarity_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {lam C : ℝ} :
    IsRoughSimilarity f lam C ↔
      0 < lam ∧ 0 ≤ C ∧ ∀ x₁ x₂ : X, |dist (f x₁) (f x₂) - lam * dist x₁ x₂| ≤ C :=
  Iff.rfl

/-- The scale factor $\lambda$ of a $(\lambda, C)$-rough similarity is strictly positive. -/
lemma IsRoughSimilarity.lam_pos {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {lam C : ℝ} (hf : IsRoughSimilarity f lam C) : 0 < lam :=
  hf.1

/-- The additive defect $C$ of a $(\lambda, C)$-rough similarity is nonnegative. -/
lemma IsRoughSimilarity.nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {lam C : ℝ} (hf : IsRoughSimilarity f lam C) : 0 ≤ C :=
  hf.2.1

/-- The identity map on any pseudometric space $X$ is a $(1, 0)$-rough similarity. -/
lemma IsRoughSimilarity.id (X : Type*) [PseudoMetricSpace X] :
    IsRoughSimilarity (id : X → X) 1 0 :=
  ⟨zero_lt_one, le_rfl, fun x₁ x₂ ↦ by simp⟩

/-- Composition of rough similarities: if $f : X \to Y$ is a $(\lambda_1, C_1)$-rough similarity
and $g : Y \to Z$ is a $(\lambda_2, C_2)$-rough similarity, then $g \circ f$ is a
$(\lambda_2 \lambda_1, \lambda_2 C_1 + C_2)$-rough similarity. -/
lemma IsRoughSimilarity.comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {g : Y → Z} {f : X → Y} {lam₂ C₂ lam₁ C₁ : ℝ}
    (hg : IsRoughSimilarity g lam₂ C₂) (hf : IsRoughSimilarity f lam₁ C₁) :
    IsRoughSimilarity (g ∘ f) (lam₂ * lam₁) (lam₂ * C₁ + C₂) := by
  refine ⟨mul_pos hg.lam_pos hf.lam_pos, add_nonneg (mul_nonneg hg.lam_pos.le hf.nonneg) hg.nonneg,
    fun x₁ x₂ ↦ ?_⟩
  have h₁ := abs_le.mp (hf.2.2 x₁ x₂)
  have h₂ := abs_le.mp (hg.2.2 (f x₁) (f x₂))
  have hmul₁ : -(lam₂ * C₁) ≤ lam₂ * (dist (f x₁) (f x₂) - lam₁ * dist x₁ x₂) := by
    nlinarith [hg.lam_pos]
  have hmul₂ : lam₂ * (dist (f x₁) (f x₂) - lam₁ * dist x₁ x₂) ≤ lam₂ * C₁ := by
    nlinarith [hg.lam_pos]
  rw [Function.comp_apply, Function.comp_apply, abs_le]
  constructor <;> linarith

/-- A map $f : X \to Y$ between pseudometric spaces is a *$C$-rough isometry* if it is a
$(1, C)$-rough similarity, i.e., $C \ge 0$ and $|d_Y(f(x_1), f(x_2)) - d_X(x_1, x_2)| \le C$ for
all $x_1, x_2 \in X$. -/
def IsRoughIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (C : ℝ) : Prop :=
  IsRoughSimilarity f 1 C

/-- Explicit equational unfolding of `Metric.IsRoughIsometry` as
`Metric.IsRoughSimilarity f 1 C`. -/
lemma isRoughIsometry_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (C : ℝ) :
    IsRoughIsometry f C = IsRoughSimilarity f 1 C :=
  rfl

/-- Logical characterization of `Metric.IsRoughIsometry` by nonnegativity of $C$ and uniform
additive distance distortion at most $C$. -/
@[simp, grind =]
lemma isRoughIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {C : ℝ} :
    IsRoughIsometry f C ↔
      0 ≤ C ∧ ∀ x₁ x₂ : X, |dist (f x₁) (f x₂) - dist x₁ x₂| ≤ C := by
  simp only [isRoughIsometry_def, isRoughSimilarity_iff, zero_lt_one, one_mul, true_and]

/-- Quantitative pullback of Gromov $\delta$-hyperbolicity along a $(\lambda, C)$-rough similarity:
if $f : X \to Y$ is a $(\lambda, C)$-rough similarity and $Y$ is $\delta$-hyperbolic, then $X$ is
$((\delta + 2C) / \lambda)$-hyperbolic. -/
theorem IsRoughSimilarity.isDeltaHyperbolic {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {lam C δ : ℝ}
    (hf : IsRoughSimilarity f lam C) (hY : IsDeltaHyperbolic Y δ) :
    IsDeltaHyperbolic X ((δ + 2 * C) / lam) := by
  have hlam := hf.lam_pos
  have hC := hf.nonneg
  have hδ := hY.nonneg
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨by positivity, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  have hfp := hY.four_point (f x₁) (f x₂) (f x₃) (f x₄)
  have h13 := (abs_le.mp (hf.2.2 x₁ x₃)).1
  have h24 := (abs_le.mp (hf.2.2 x₂ x₄)).1
  have h12 := (abs_le.mp (hf.2.2 x₁ x₂)).2
  have h34 := (abs_le.mp (hf.2.2 x₃ x₄)).2
  have h14 := (abs_le.mp (hf.2.2 x₁ x₄)).2
  have h23 := (abs_le.mp (hf.2.2 x₂ x₃)).2
  have hmul : lam * (dist x₁ x₃ + dist x₂ x₄) ≤
      lam * (max (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃) +
        2 * ((δ + 2 * C) / lam)) := by
    have hdiv : lam * (2 * ((δ + 2 * C) / lam)) = 2 * δ + 4 * C := by
      field_simp [hlam.ne']
      ring
    suffices hlin : lam * (dist x₁ x₃ + dist x₂ x₄) ≤
        lam * max (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃) + (2 * δ + 4 * C) by
      linarith
    rcases max_choice (dist (f x₁) (f x₂) + dist (f x₃) (f x₄))
      (dist (f x₁) (f x₄) + dist (f x₂) (f x₃)) with hmax | hmax
    · rw [hmax] at hfp
      have hm := le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)
      nlinarith
    · rw [hmax] at hfp
      have hm := le_max_right (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)
      nlinarith
  exact le_of_mul_le_mul_left hmul hlam

/-- Gromov hyperbolicity pulls back along any rough similarity $f : X \to Y$. -/
theorem IsRoughSimilarity.isGromovHyperbolicSpace {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsGromovHyperbolicSpace Y] {f : X → Y} {lam C : ℝ}
    (hf : IsRoughSimilarity f lam C) : IsGromovHyperbolicSpace X := by
  obtain ⟨δ, hY⟩ := IsGromovHyperbolicSpace.exists_isDeltaHyperbolic (X := Y)
  exact (hf.isDeltaHyperbolic hY).isGromovHyperbolicSpace

/-- Quantitative pullback of Gromov $\delta$-hyperbolicity along a $C$-rough isometry: if
$f : X \to Y$ is a $C$-rough isometry and $Y$ is $\delta$-hyperbolic, then $X$ is
$(\delta + 2C)$-hyperbolic. -/
theorem IsRoughIsometry.isDeltaHyperbolic {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {C δ : ℝ}
    (hf : IsRoughIsometry f C) (hY : IsDeltaHyperbolic Y δ) :
    IsDeltaHyperbolic X (δ + 2 * C) := by
  simpa only [div_one] using IsRoughSimilarity.isDeltaHyperbolic hf hY

/-- Sharp one-sided additive distortion pullback of Gromov hyperbolicity: if $C \ge 0$,
$d_Y(f(x_1), f(x_2)) \le d_X(x_1, x_2) \le d_Y(f(x_1), f(x_2)) + C$ for all $x_1, x_2 \in X$, and
$Y$ is Gromov $\delta$-hyperbolic, then $X$ is Gromov $(\delta + C)$-hyperbolic. -/
theorem isDeltaHyperbolic_of_dist_sandwich {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {C δ : ℝ}
    (hC : 0 ≤ C)
    (hlo : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ dist x₁ x₂)
    (hhi : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (f x₁) (f x₂) + C)
    (hY : IsDeltaHyperbolic Y δ) :
    IsDeltaHyperbolic X (δ + C) := by
  have hδ := hY.nonneg
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨add_nonneg hδ hC, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  have hfp := hY.four_point (f x₁) (f x₂) (f x₃) (f x₄)
  have h13 := hhi x₁ x₃
  have h24 := hhi x₂ x₄
  have h12 := hlo x₁ x₂
  have h34 := hlo x₃ x₄
  have h14 := hlo x₁ x₄
  have h23 := hlo x₂ x₃
  rcases max_choice (dist (f x₁) (f x₂) + dist (f x₃) (f x₄))
    (dist (f x₁) (f x₄) + dist (f x₂) (f x₃)) with hmax | hmax
  · rw [hmax] at hfp
    linarith [le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)]
  · rw [hmax] at hfp
    linarith [le_max_right (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)]

/-- Pullback of Gromov $\delta$-hyperbolicity along an isometry $f : X \to Y$ with no loss in the
hyperbolicity constant $\delta$. -/
theorem _root_.Isometry.isDeltaHyperbolic {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {δ : ℝ}
    (hf : Isometry f) (hY : IsDeltaHyperbolic Y δ) :
    IsDeltaHyperbolic X δ := by
  simpa only [add_zero] using
    isDeltaHyperbolic_of_dist_sandwich le_rfl (fun x₁ x₂ ↦ (hf.dist_eq x₁ x₂).le)
      (fun x₁ x₂ ↦ by simp [hf.dist_eq]) hY

/-- Pullback of `Metric.IsGromovHyperbolicSpace` along an isometry $f : X \to Y$. -/
theorem _root_.Isometry.isGromovHyperbolicSpace {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsGromovHyperbolicSpace Y] {f : X → Y}
    (hf : Isometry f) : IsGromovHyperbolicSpace X := by
  obtain ⟨δ, hY⟩ := IsGromovHyperbolicSpace.exists_isDeltaHyperbolic (X := Y)
  exact (hf.isDeltaHyperbolic hY).isGromovHyperbolicSpace

/-- Every subset $s \subseteq X$ of a Gromov $\delta$-hyperbolic pseudometric space $X$ is Gromov
$\delta$-hyperbolic with respect to the induced subspace pseudometric. -/
theorem IsDeltaHyperbolic.subtype {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) (s : Set X) :
    IsDeltaHyperbolic s δ :=
  (Isometry.of_dist_eq (f := (Subtype.val : s → X)) fun _ _ ↦ rfl).isDeltaHyperbolic hX

/-- Every subspace $s \subseteq X$ of a Gromov hyperbolic pseudometric space $X$ is a Gromov
hyperbolic space. -/
instance Subtype.instIsGromovHyperbolicSpace {X : Type*} [PseudoMetricSpace X]
    [IsGromovHyperbolicSpace X] (s : Set X) : IsGromovHyperbolicSpace s :=
  (Isometry.of_dist_eq (f := (Subtype.val : s → X)) fun _ _ ↦ rfl).isGromovHyperbolicSpace

end RoughSimilarity

section ExamplesAndWitnesses

/-- Every pseudometric space $X$ of diameter bounded above by $D \ge 0$ is Gromov $D$-hyperbolic. -/
theorem isDeltaHyperbolic_of_diam_le {X : Type*} [PseudoMetricSpace X] {D : ℝ}
    (hD : 0 ≤ D) (hdiam : ∀ x y : X, dist x y ≤ D) :
    IsDeltaHyperbolic X D := by
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨hD, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  linarith [hdiam x₁ x₃, hdiam x₂ x₄, dist_nonneg (x := x₁) (y := x₂),
    dist_nonneg (x := x₃) (y := x₄),
    le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)]

/-- Every ultrametric pseudometric space is Gromov $0$-hyperbolic. -/
theorem isDeltaHyperbolic_zero_of_isUltrametricDist (X : Type*) [PseudoMetricSpace X]
    [IsUltrametricDist X] :
    IsDeltaHyperbolic X 0 := by
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨le_rfl, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  have h13 : dist x₁ x₃ ≤ max (dist x₁ x₂) (dist x₂ x₃) := dist_triangle_max x₁ x₂ x₃
  have h13' : dist x₁ x₃ ≤ max (dist x₁ x₄) (dist x₃ x₄) := by
    simpa only [dist_comm x₄ x₃] using dist_triangle_max x₁ x₄ x₃
  have h24 : dist x₂ x₄ ≤ max (dist x₁ x₂) (dist x₁ x₄) := by
    simpa only [dist_comm x₂ x₁] using dist_triangle_max x₂ x₁ x₄
  have h24' : dist x₂ x₄ ≤ max (dist x₂ x₃) (dist x₃ x₄) := dist_triangle_max x₂ x₃ x₄
  rcases max_choice (dist x₁ x₂) (dist x₂ x₃) with hm1 | hm1 <;>
  rcases max_choice (dist x₁ x₄) (dist x₃ x₄) with hm2 | hm2 <;>
  rcases max_choice (dist x₁ x₂) (dist x₁ x₄) with hm3 | hm3 <;>
  rcases max_choice (dist x₂ x₃) (dist x₃ x₄) with hm4 | hm4
  all_goals
    rw [hm1] at h13
    rw [hm2] at h13'
    rw [hm3] at h24
    rw [hm4] at h24'
    linarith [le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃),
      le_max_right (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)]

/-- Every ultrametric pseudometric space is a Gromov hyperbolic space. -/
theorem isGromovHyperbolicSpace_of_isUltrametricDist (X : Type*) [PseudoMetricSpace X]
    [IsUltrametricDist X] :
    IsGromovHyperbolicSpace X :=
  (isDeltaHyperbolic_zero_of_isUltrametricDist X).isGromovHyperbolicSpace

/-- The real line $\mathbb{R}$ with its standard Euclidean metric is Gromov $0$-hyperbolic. -/
theorem isDeltaHyperbolic_real_zero : IsDeltaHyperbolic ℝ 0 := by
  refine ⟨le_rfl, fun w x y z ↦ ?_⟩
  simp only [gromovProduct_eq, Real.dist_eq, sub_zero]
  grind

/-- The real line $\mathbb{R}$ is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpaceReal : IsGromovHyperbolicSpace ℝ :=
  isDeltaHyperbolic_real_zero.isGromovHyperbolicSpace

/-- For every $\delta \in \mathbb{R}$, the Euclidean plane $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) is not Gromov $\delta$-hyperbolic, witnessed by the vertices
$(R, 0), (0, R), (-R, 0), (0, -R)$ of a square at scale $R > 0$ large enough that
$4R > 2\sqrt{2}\,R + 2\delta$. -/
theorem not_isDeltaHyperbolic_euclidean_fin_two (δ : ℝ) :
    ¬ IsDeltaHyperbolic (EuclideanSpace ℝ (Fin 2)) δ := by
  intro hδ
  have hδ₀ := hδ.nonneg
  let R : ℝ := max 1 (4 * δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_gt : 4 * δ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[R, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, R]
  let p₃ : EuclideanSpace ℝ (Fin 2) := !₂[-R, 0]
  let p₄ : EuclideanSpace ℝ (Fin 2) := !₂[0, -R]
  have hd_diag₁ : dist p₁ p₃ = 2 * R := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₁, p₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sub_neg_eq_add, sub_self, abs_zero, sq]
    have hsq : |R + R| * |R + R| + 0 * 0 = (2 * R) ^ 2 := by
      rw [abs_of_pos (by linarith)]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hd_diag₂ : dist p₂ p₄ = 2 * R := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₂, p₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sub_neg_eq_add, sub_self, abs_zero, sq]
    have hsq : 0 * 0 + |R + R| * |R + R| = (2 * R) ^ 2 := by
      rw [abs_of_pos (by linarith)]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hd_side : ∀ a b : EuclideanSpace ℝ (Fin 2),
      (|a 0 - b 0| = R ∧ |a 1 - b 1| = R) → dist a b = Real.sqrt 2 * R := by
    intro a b ⟨h0, h1⟩
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, h0, h1]
    have hsq : R ^ 2 + R ^ 2 = 2 * R ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le]
  have hs12 : dist p₁ p₂ = Real.sqrt 2 * R := by
    apply hd_side
    simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, zero_sub, abs_neg, abs_of_pos hR_pos, and_self]
  have hs34 : dist p₃ p₄ = Real.sqrt 2 * R := by
    apply hd_side
    simp only [p₃, p₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, sub_neg_eq_add, zero_add, abs_neg, abs_of_pos hR_pos, and_self]
  have hs14 : dist p₁ p₄ = Real.sqrt 2 * R := by
    apply hd_side
    simp only [p₁, p₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, sub_neg_eq_add, zero_add, abs_of_pos hR_pos, and_self]
  have hs23 : dist p₂ p₃ = Real.sqrt 2 * R := by
    apply hd_side
    simp only [p₂, p₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_neg_eq_add, zero_add, sub_zero, abs_of_pos hR_pos, and_self]
  have hfp := hδ.four_point p₁ p₂ p₃ p₄
  rw [hd_diag₁, hd_diag₂, hs12, hs34, hs14, hs23, max_self] at hfp
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  nlinarith

/-- The Euclidean plane $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) is not a Gromov hyperbolic
space. -/
theorem not_isGromovHyperbolicSpace_euclidean_fin_two :
    ¬ IsGromovHyperbolicSpace (EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨δ, hδ⟩
  exact not_isDeltaHyperbolic_euclidean_fin_two δ hδ

end ExamplesAndWitnesses

end Metric
