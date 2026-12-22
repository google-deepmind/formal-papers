module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Gromov $\delta$-Hyperbolic Spaces and the Four-Point Inequality

This module defines Gromov $\delta$-hyperbolicity (`Metric.IsGromovHyperbolicWith`) and qualitative
Gromov hyperbolicity (`Metric.IsGromovHyperbolic`) on arbitrary pseudometric spaces via the Gromov
product `Metric.gromovProduct`. We prove the equivalence with Gromov's symmetric four-point
distance-sum inequality, the single-basepoint reduction theorem (upgrading $\delta$-hyperbolicity
at one basepoint to $2\delta$-hyperbolicity globally), functoriality under monotonicity and
isometries, $\mathrm{diam}(X)$-hyperbolicity of bounded spaces, $0$-hyperbolicity of ultrametric
spaces and the real line $\mathbb{R}$, and non-hyperbolicity of both the $\ell^\infty$ product
plane $\mathbb{R} \times \mathbb{R}$ and the Euclidean plane $\mathbb{R}^2$.

## Main declarations

- `Metric.IsGromovHyperbolicWith`: predicate asserting that a pseudometric space $X$ is
  $\delta$-hyperbolic ($\delta \ge 0$ and
  $(x \mid z)_w \ge \min((x \mid y)_w, (y \mid z)_w) - \delta$ for all $w, x, y, z \in X$).
- `Metric.IsGromovHyperbolic`: `Prop`-valued mixin class asserting that $X$ is $\delta$-hyperbolic
  for some $\delta \in \mathbb{R}$.
- `Metric.isGromovHyperbolicWith_iff_four_point`, `Metric.IsGromovHyperbolicWith.dist_add_dist_le`:
  equivalence between $\delta$-hyperbolicity and the four-point inequality
  $\mathrm{dist}(x, y) + \mathrm{dist}(z, w) \le
  \max(\mathrm{dist}(x, z) + \mathrm{dist}(y, w), \mathrm{dist}(x, w) + \mathrm{dist}(y, z)) +
  2\delta$.
- `Metric.IsGromovHyperbolicWith.of_basepoint`: single-basepoint reduction showing that
  $\delta$-hyperbolicity at a single basepoint $w_0 \in X$ implies $(2\delta)$-hyperbolicity at all
  basepoints.
- `Metric.IsGromovHyperbolicWith.mono`, `Isometry.isGromovHyperbolicWith`,
  `Isometry.isGromovHyperbolic`, `IsometryEquiv.isGromovHyperbolicWith_iff`,
  `IsometryEquiv.isGromovHyperbolic_iff`, `Subtype.instIsGromovHyperbolic`: monotonicity in
  $\delta$, pullback along isometries, invariance under isometric equivalences, and subspace
  inheritance.
- `Metric.isGromovHyperbolicWith_diam_of_boundedSpace`,
  `Metric.isGromovHyperbolic_of_boundedSpace`,
  `Metric.isGromovHyperbolicWith_zero_of_isUltrametricDist`,
  `Metric.isGromovHyperbolic_of_isUltrametricDist`,
  `Metric.isGromovHyperbolicWith_zero_real`, `Real.instIsGromovHyperbolic`: hyperbolicity of
  bounded pseudometric spaces, ultrametric spaces, and $\mathbb{R}$.
- `Metric.not_isGromovHyperbolic_prod_real`,
  `Metric.not_isGromovHyperbolic_euclideanSpace_fin_two`: planar obstructions witnessing that
  neither $\mathbb{R} \times \mathbb{R}$ nor `EuclideanSpace ℝ (Fin 2)` is Gromov hyperbolic.

## Source correspondence

-
  `Metric.IsGromovHyperbolicWith`,
  `Metric.IsGromovHyperbolic`,
  `Metric.isGromovHyperbolicWith_iff_four_point`,
  `Metric.IsGromovHyperbolicWith.of_basepoint`,
  `Metric.isGromovHyperbolicWith_zero_of_isUltrametricDist`,
  `Metric.isGromovHyperbolicWith_zero_real`,
  `Metric.not_isGromovHyperbolic_prod_real`,
  `Metric.not_isGromovHyperbolic_euclideanSpace_fin_two`
-
  `Metric.IsGromovHyperbolicWith`,
  `Metric.IsGromovHyperbolic`,
  `Metric.isGromovHyperbolicWith_def`,
  `Metric.isGromovHyperbolicWith_iff`,
  `Metric.isGromovHyperbolic_iff`,
  `Metric.IsGromovHyperbolicWith.nonneg`,
  `Metric.IsGromovHyperbolicWith.le_gromovProduct`,
  `Metric.IsGromovHyperbolicWith.isGromovHyperbolic`,
  `Metric.not_isGromovHyperbolicWith_of_lt_zero`
-
  `Metric.isGromovHyperbolicWith_iff_four_point`,
  `Metric.IsGromovHyperbolicWith.dist_add_dist_le`,
  `Metric.IsGromovHyperbolicWith.of_basepoint`
-
  `Metric.IsGromovHyperbolicWith.mono`,
  `Isometry.gromovProduct_eq`,
  `Isometry.isGromovHyperbolicWith`,
  `Isometry.isGromovHyperbolic`,
  `IsometryEquiv.gromovProduct_eq`,
  `IsometryEquiv.isGromovHyperbolicWith_iff`,
  `IsometryEquiv.isGromovHyperbolic_iff`,
  `Metric.IsGromovHyperbolicWith.subtype`,
  `Subtype.instIsGromovHyperbolic`,
  `Metric.isGromovHyperbolicWith_diam_of_boundedSpace`,
  `Metric.isGromovHyperbolic_of_boundedSpace`,
  `Metric.isGromovHyperbolicWith_zero_of_isUltrametricDist`,
  `Metric.isGromovHyperbolic_of_isUltrametricDist`,
  `Metric.isGromovHyperbolicWith_zero_real`,
  `Real.instIsGromovHyperbolic`,
  `Metric.not_isGromovHyperbolicWith_prod_real`,
  `Metric.not_isGromovHyperbolic_prod_real`,
  `Metric.not_isGromovHyperbolicWith_euclideanSpace_fin_two`,
  `Metric.not_isGromovHyperbolic_euclideanSpace_fin_two`

## References

* Sarang Patil, Zeyong Zhang, Yiran Huang, Tengfei Ma, Mengjia Xu, *Hyperbolic Large Language
  Models*, arXiv:2509.05757 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

section Definitions

/-- A pseudometric space $X$ is $\delta$-hyperbolic in the sense of Gromov if $\delta \ge 0$ and
for every basepoint $w \in X$ and all $x, y, z \in X$,
$\min((x \mid y)_w, (y \mid z)_w) - \delta \le (x \mid z)_w$. -/
def IsGromovHyperbolicWith (δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ δ ∧ ∀ w x y z : X,
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z

/-- A pseudometric space $X$ is Gromov hyperbolic if there exists $\delta \in \mathbb{R}$ such that
$X$ is $\delta$-hyperbolic. -/
class IsGromovHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a hyperbolicity constant $\delta \in \mathbb{R}$ for $X$. -/
  exists_isGromovHyperbolicWith : ∃ δ : ℝ, IsGromovHyperbolicWith δ X

/-- Equational unfolding of `Metric.IsGromovHyperbolicWith`. -/
theorem isGromovHyperbolicWith_def (δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsGromovHyperbolicWith δ X =
      (0 ≤ δ ∧ ∀ w x y z : X,
        min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z) :=
  rfl

variable {δ : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- Logical characterization of `Metric.IsGromovHyperbolicWith` in terms of nonnegativity of
$\delta$ and the Gromov-product ultrametric defect inequality. -/
@[simp, grind =]
theorem isGromovHyperbolicWith_iff :
    IsGromovHyperbolicWith δ X ↔
      0 ≤ δ ∧ ∀ w x y z : X,
        min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z :=
  Iff.rfl

variable (X) in
/-- A pseudometric space $X$ satisfies `Metric.IsGromovHyperbolic` if and only if it satisfies
`Metric.IsGromovHyperbolicWith δ X` for some $\delta \in \mathbb{R}$. -/
theorem isGromovHyperbolic_iff :
    IsGromovHyperbolic X ↔ ∃ δ : ℝ, IsGromovHyperbolicWith δ X :=
  ⟨fun h ↦ h.exists_isGromovHyperbolicWith, fun h ↦ ⟨h⟩⟩

/-- The hyperbolicity constant $\delta$ of a $\delta$-hyperbolic pseudometric space is
nonnegative. -/
theorem IsGromovHyperbolicWith.nonneg (h : IsGromovHyperbolicWith δ X) : 0 ≤ δ :=
  h.1

/-- In a $\delta$-hyperbolic pseudometric space, the Gromov product satisfies
$\min((x \mid y)_w, (y \mid z)_w) - \delta \le (x \mid z)_w$ for all $w, x, y, z \in X$. -/
theorem IsGromovHyperbolicWith.le_gromovProduct (h : IsGromovHyperbolicWith δ X)
    (w x y z : X) :
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z :=
  h.2 w x y z

/-- Every $\delta$-hyperbolic pseudometric space is Gromov hyperbolic. -/
theorem IsGromovHyperbolicWith.isGromovHyperbolic (h : IsGromovHyperbolicWith δ X) :
    IsGromovHyperbolic X :=
  ⟨⟨δ, h⟩⟩

variable (X) in
/-- No pseudometric space is $\delta$-hyperbolic for a negative constant $\delta < 0$. -/
theorem not_isGromovHyperbolicWith_of_lt_zero (hδ : δ < 0) :
    ¬ IsGromovHyperbolicWith δ X :=
  fun h ↦ hδ.not_ge h.nonneg

end Definitions

section FourPointAndBasepoint

variable {δ : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- Four-point distance-sum characterization of $\delta$-hyperbolicity: a pseudometric space $X$ is
$\delta$-hyperbolic if and only if $\delta \ge 0$ and for all $x, y, z, w \in X$,
$\mathrm{dist}(x, y) + \mathrm{dist}(z, w) \le
\max(\mathrm{dist}(x, z) + \mathrm{dist}(y, w), \mathrm{dist}(x, w) + \mathrm{dist}(y, z)) +
2\delta$. -/
theorem isGromovHyperbolicWith_iff_four_point :
    IsGromovHyperbolicWith δ X ↔
      0 ≤ δ ∧ ∀ x y z w : X,
        dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ := by
  refine and_congr_right' ⟨fun h x y z w ↦ ?_, fun h w x y z ↦ ?_⟩
  · have hgp := h w x z y
    rw [sub_le_iff_le_add, min_le_iff] at hgp
    rw [← max_add_add_right, le_max_iff]
    rcases hgp with hxz | hzy
    · left
      linarith [gromovProduct_eq w x z, gromovProduct_eq w x y, dist_comm w z, dist_comm w y]
    · right
      linarith [gromovProduct_eq w z y, gromovProduct_eq w x y, dist_comm w z, dist_comm w x,
        dist_comm z y]
  · have hfp := h x z y w
    rw [← max_add_add_right, le_max_iff] at hfp
    rw [sub_le_iff_le_add, min_le_iff]
    rcases hfp with hxy | hxw
    · left
      linarith [gromovProduct_eq w x y, gromovProduct_eq w x z, dist_comm y w, dist_comm z w]
    · right
      linarith [gromovProduct_eq w y z, gromovProduct_eq w x z, dist_comm y w, dist_comm x w,
        dist_comm z y]

/-- Four-point distance-sum inequality in a $\delta$-hyperbolic pseudometric space. -/
theorem IsGromovHyperbolicWith.dist_add_dist_le (h : IsGromovHyperbolicWith δ X)
    (x y z w : X) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ :=
  (isGromovHyperbolicWith_iff_four_point.mp h).2 x y z w

private lemma gromovProduct_add_le_of_basepoint (w₀ : X)
    (hw₀ : ∀ x y z : X,
      min (gromovProduct w₀ x y) (gromovProduct w₀ y z) - δ ≤ gromovProduct w₀ x z)
    {a b c d : X}
    (hac : gromovProduct w₀ a c ≤ gromovProduct w₀ a d)
    (hbd : gromovProduct w₀ b d ≤ gromovProduct w₀ a d) :
    gromovProduct w₀ a c + gromovProduct w₀ b d - 2 * δ ≤
      gromovProduct w₀ a b + gromovProduct w₀ c d := by
  have h₁ := hw₀ a d b
  have h₂ := hw₀ c a d
  rw [gromovProduct_comm w₀ d b, min_eq_right hbd] at h₁
  rw [gromovProduct_comm w₀ c a, min_eq_left hac] at h₂
  linarith

/-- Single-basepoint reduction for Gromov hyperbolicity: if $\delta \ge 0$ and the Gromov-product
inequality with constant $\delta$ holds at a single basepoint $w_0 \in X$ for all $x, y, z \in X$,
then $X$ is $(2\delta)$-hyperbolic at every basepoint. -/
theorem IsGromovHyperbolicWith.of_basepoint (hδ : 0 ≤ δ) (w₀ : X)
    (hw₀ : ∀ x y z : X,
      min (gromovProduct w₀ x y) (gromovProduct w₀ y z) - δ ≤ gromovProduct w₀ x z) :
    IsGromovHyperbolicWith (2 * δ) X := by
  rw [isGromovHyperbolicWith_iff_four_point]
  refine ⟨by linarith, fun x y z w ↦ ?_⟩
  rw [← max_add_add_right, le_max_iff]
  suffices hsum :
      gromovProduct w₀ x z + gromovProduct w₀ y w - 2 * δ ≤
        gromovProduct w₀ x y + gromovProduct w₀ z w ∨
      gromovProduct w₀ x w + gromovProduct w₀ y z - 2 * δ ≤
        gromovProduct w₀ x y + gromovProduct w₀ z w by
    rcases hsum with h₁ | h₂
    · left
      linarith [gromovProduct_eq w₀ x y, gromovProduct_eq w₀ z w, gromovProduct_eq w₀ x z,
        gromovProduct_eq w₀ y w]
    · right
      linarith [gromovProduct_eq w₀ x y, gromovProduct_eq w₀ z w, gromovProduct_eq w₀ x w,
        gromovProduct_eq w₀ y z]
  rcases le_total (max (gromovProduct w₀ x z) (gromovProduct w₀ y w))
      (max (gromovProduct w₀ x w) (gromovProduct w₀ y z)) with hmax | hmax
  · rcases le_total (gromovProduct w₀ x w) (gromovProduct w₀ y z) with h₂ | h₂
    · rw [max_eq_right h₂] at hmax
      left
      have hstep := gromovProduct_add_le_of_basepoint w₀ hw₀
        (a := y) (b := x) (c := w) (d := z) (le_of_max_le_right hmax) (le_of_max_le_left hmax)
      linarith [gromovProduct_comm w₀ y x, gromovProduct_comm w₀ w z]
    · rw [max_eq_left h₂] at hmax
      left
      exact gromovProduct_add_le_of_basepoint w₀ hw₀
        (le_of_max_le_left hmax) (le_of_max_le_right hmax)
  · rcases le_total (gromovProduct w₀ x z) (gromovProduct w₀ y w) with h₁ | h₁
    · rw [max_eq_right h₁] at hmax
      right
      have hstep := gromovProduct_add_le_of_basepoint w₀ hw₀
        (a := y) (b := x) (c := z) (d := w) (le_of_max_le_right hmax) (le_of_max_le_left hmax)
      linarith [gromovProduct_comm w₀ y x]
    · rw [max_eq_left h₁] at hmax
      right
      have hstep := gromovProduct_add_le_of_basepoint w₀ hw₀
        (a := x) (b := y) (c := w) (d := z) (le_of_max_le_left hmax) (le_of_max_le_right hmax)
      linarith [gromovProduct_comm w₀ w z]

end FourPointAndBasepoint

section FunctorialityAndExamples

variable {δ δ' : ℝ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Monotonicity of $\delta$-hyperbolicity in the constant $\delta$: if $\delta \le \delta'$ and
$X$ is $\delta$-hyperbolic, then $X$ is $\delta'$-hyperbolic. -/
theorem IsGromovHyperbolicWith.mono (hδ : δ ≤ δ') (h : IsGromovHyperbolicWith δ X) :
    IsGromovHyperbolicWith δ' X :=
  ⟨h.nonneg.trans hδ, fun w x y z ↦ (sub_le_sub_left hδ _).trans (h.le_gromovProduct w x y z)⟩

/-- Every isometric map between pseudometric spaces preserves Gromov products. -/
theorem _root_.Isometry.gromovProduct_eq {f : X → Y} (hf : Isometry f) (w x y : X) :
    gromovProduct (f w) (f x) (f y) = gromovProduct w x y := by
  simp only [Metric.gromovProduct_eq, hf.dist_eq]

/-- An isometry $f : X \to Y$ pulls $\delta$-hyperbolicity back from $Y$ to $X$. -/
theorem _root_.Isometry.isGromovHyperbolicWith {f : X → Y} (hf : Isometry f)
    (hY : IsGromovHyperbolicWith δ Y) : IsGromovHyperbolicWith δ X :=
  ⟨hY.nonneg, fun w x y z ↦ by
    simpa only [hf.gromovProduct_eq] using hY.le_gromovProduct (f w) (f x) (f y) (f z)⟩

/-- An isometry $f : X \to Y$ into a Gromov hyperbolic space $Y$ makes the domain $X$ Gromov
hyperbolic. -/
theorem _root_.Isometry.isGromovHyperbolic [IsGromovHyperbolic Y] {f : X → Y}
    (hf : Isometry f) : IsGromovHyperbolic X := by
  rcases IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := Y) with ⟨δ, hδ⟩
  exact (hf.isGromovHyperbolicWith hδ).isGromovHyperbolic

/-- Every isometric equivalence preserves Gromov products. -/
@[simp]
theorem _root_.IsometryEquiv.gromovProduct_eq (e : X ≃ᵢ Y) (w x y : X) :
    gromovProduct (e w) (e x) (e y) = gromovProduct w x y :=
  e.isometry.gromovProduct_eq w x y

/-- Isometric equivalences preserve $\delta$-hyperbolicity with the exact same constant $\delta$. -/
theorem _root_.IsometryEquiv.isGromovHyperbolicWith_iff (e : X ≃ᵢ Y) :
    IsGromovHyperbolicWith δ X ↔ IsGromovHyperbolicWith δ Y :=
  ⟨e.symm.isometry.isGromovHyperbolicWith, e.isometry.isGromovHyperbolicWith⟩

/-- Isometric equivalences preserve qualitative Gromov hyperbolicity. -/
theorem _root_.IsometryEquiv.isGromovHyperbolic_iff (e : X ≃ᵢ Y) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  ⟨fun hX ↦ @Isometry.isGromovHyperbolic Y X _ _ hX _ e.symm.isometry,
    fun hY ↦ @Isometry.isGromovHyperbolic X Y _ _ hY _ e.isometry⟩

/-- Every subspace of a $\delta$-hyperbolic pseudometric space is $\delta$-hyperbolic. -/
theorem IsGromovHyperbolicWith.subtype (h : IsGromovHyperbolicWith δ X) (p : X → Prop) :
    IsGromovHyperbolicWith δ (Subtype p) :=
  isometry_subtypeVal.isGromovHyperbolicWith h

/-- Every subspace of a Gromov hyperbolic pseudometric space is Gromov hyperbolic. -/
instance _root_.Subtype.instIsGromovHyperbolic [IsGromovHyperbolic X] (p : X → Prop) :
    IsGromovHyperbolic (Subtype p) :=
  isometry_subtypeVal.isGromovHyperbolic

/-- Every bounded pseudometric space $X$ is $\mathrm{diam}(X)$-hyperbolic. -/
theorem isGromovHyperbolicWith_diam_of_boundedSpace [BoundedSpace X] :
    IsGromovHyperbolicWith (diam (Set.univ : Set X)) X := by
  rw [isGromovHyperbolicWith_iff_four_point]
  refine ⟨diam_nonneg, fun x y z w ↦ ?_⟩
  have hxy : dist x y ≤ diam (Set.univ : Set X) :=
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ y)
  have hzw : dist z w ≤ diam (Set.univ : Set X) :=
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ z) (Set.mem_univ w)
  have hmax : 0 ≤ max (dist x z + dist y w) (dist x w + dist y z) :=
    le_max_of_le_left (add_nonneg dist_nonneg dist_nonneg)
  linarith

/-- Every bounded pseudometric space is Gromov hyperbolic. -/
theorem isGromovHyperbolic_of_boundedSpace [BoundedSpace X] : IsGromovHyperbolic X :=
  isGromovHyperbolicWith_diam_of_boundedSpace.isGromovHyperbolic

/-- Every ultrametric pseudometric space is $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_of_isUltrametricDist [IsUltrametricDist X] :
    IsGromovHyperbolicWith 0 X := by
  rw [isGromovHyperbolicWith_iff_four_point]
  refine ⟨le_rfl, fun x y z w ↦ ?_⟩
  have h₁ : dist x y ≤ dist x z ∨ dist x y ≤ dist y z := by
    simpa only [le_max_iff, dist_comm z y] using dist_triangle_max x z y
  have h₂ : dist x y ≤ dist x w ∨ dist x y ≤ dist y w := by
    simpa only [le_max_iff, dist_comm w y] using dist_triangle_max x w y
  have h₃ : dist z w ≤ dist x z ∨ dist z w ≤ dist x w := by
    simpa only [le_max_iff, dist_comm z x] using dist_triangle_max z x w
  have h₄ : dist z w ≤ dist y z ∨ dist z w ≤ dist y w := by
    simpa only [le_max_iff, dist_comm z y] using dist_triangle_max z y w
  have hxynonneg : 0 ≤ dist x y := dist_nonneg
  have hzwnonneg : 0 ≤ dist z w := dist_nonneg
  rw [mul_zero, add_zero, le_max_iff]
  by_contra! hlt
  rcases hlt with ⟨hlt₁, hlt₂⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄ <;> linarith

/-- Every ultrametric pseudometric space is Gromov hyperbolic. -/
theorem isGromovHyperbolic_of_isUltrametricDist [IsUltrametricDist X] : IsGromovHyperbolic X :=
  isGromovHyperbolicWith_zero_of_isUltrametricDist.isGromovHyperbolic

private lemma real_gromovProduct_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gromovProduct (0 : ℝ) a b = min a b := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), min_eq_right hab]; ring

private lemma real_gromovProduct_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    gromovProduct (0 : ℝ) a b = min (-a) (-b) := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos ha, abs_of_nonpos hb]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_right (neg_le_neg hab)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), min_eq_left (neg_le_neg hab)]; ring

private lemma real_gromovProduct_zero_of_nonneg_of_nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    gromovProduct (0 : ℝ) a b = 0 := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ha, abs_of_nonpos hb,
    abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
  ring

/-- The real line $\mathbb{R}$ with its standard Euclidean distance is $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_real : IsGromovHyperbolicWith 0 ℝ := by
  have hbase : IsGromovHyperbolicWith (2 * 0) ℝ := by
    refine IsGromovHyperbolicWith.of_basepoint le_rfl (0 : ℝ) fun x y z ↦ ?_
    rw [sub_zero]
    rcases le_total 0 x with hx | hx <;>
      rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 z with hz | hz
    · rw [real_gromovProduct_zero_of_nonneg hx hy, real_gromovProduct_zero_of_nonneg hy hz,
        real_gromovProduct_zero_of_nonneg hx hz]
      exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
    · rw [real_gromovProduct_zero_of_nonneg_of_nonpos hy hz]
      exact (min_le_right _ _).trans (gromovProduct_nonneg 0 x z)
    · rw [real_gromovProduct_zero_of_nonneg_of_nonpos hx hy]
      exact (min_le_left _ _).trans (gromovProduct_nonneg 0 x z)
    · rw [real_gromovProduct_zero_of_nonneg_of_nonpos hx hy]
      exact (min_le_left _ _).trans (gromovProduct_nonneg 0 x z)
    · rw [gromovProduct_comm 0 x y, real_gromovProduct_zero_of_nonneg_of_nonpos hy hx]
      exact (min_le_left _ _).trans (gromovProduct_nonneg 0 x z)
    · rw [real_gromovProduct_zero_of_nonneg_of_nonpos hy hz]
      exact (min_le_right _ _).trans (gromovProduct_nonneg 0 x z)
    · rw [gromovProduct_comm 0 y z, real_gromovProduct_zero_of_nonneg_of_nonpos hz hy]
      exact (min_le_right _ _).trans (gromovProduct_nonneg 0 x z)
    · rw [real_gromovProduct_zero_of_nonpos hx hy, real_gromovProduct_zero_of_nonpos hy hz,
        real_gromovProduct_zero_of_nonpos hx hz]
      exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  simpa only [mul_zero] using hbase

/-- The real line $\mathbb{R}$ is Gromov hyperbolic. -/
instance _root_.Real.instIsGromovHyperbolic : IsGromovHyperbolic ℝ :=
  isGromovHyperbolicWith_zero_real.isGromovHyperbolic

/-- For every $\delta \in \mathbb{R}$, the $\ell^\infty$ product plane
$\mathbb{R} \times \mathbb{R}$ fails to be $\delta$-hyperbolic. -/
theorem not_isGromovHyperbolicWith_prod_real (δ : ℝ) :
    ¬ IsGromovHyperbolicWith δ (ℝ × ℝ) := by
  intro hδ
  have hnonneg : 0 ≤ δ := hδ.nonneg
  let R : ℝ := δ + 1
  have hR : 0 ≤ R := by linarith
  let x : ℝ × ℝ := (-R, 0)
  let y : ℝ × ℝ := (R, 0)
  let z : ℝ × ℝ := (0, -R)
  let w : ℝ × ℝ := (0, R)
  have hfp := hδ.dist_add_dist_le x y z w
  have hxy : dist x y = 2 * R := by
    simp only [Prod.dist_eq, Real.dist_eq, x, y, sub_self, abs_zero]
    rw [show -R - R = -(2 * R) by ring, abs_neg, abs_of_nonneg (by linarith),
      max_eq_left (by linarith)]
  have hzw : dist z w = 2 * R := by
    simp only [Prod.dist_eq, Real.dist_eq, z, w, sub_self, abs_zero]
    rw [show -R - R = -(2 * R) by ring, abs_neg, abs_of_nonneg (by linarith),
      max_eq_right (by linarith)]
  have hxz : dist x z = R := by
    simp only [Prod.dist_eq, Real.dist_eq, x, z, sub_zero, sub_neg_eq_add, zero_add,
      abs_neg, abs_of_nonneg hR, max_self]
  have hyw : dist y w = R := by
    simp only [Prod.dist_eq, Real.dist_eq, y, w, sub_zero, zero_sub, abs_neg, abs_of_nonneg hR,
      max_self]
  have hxw : dist x w = R := by
    simp only [Prod.dist_eq, Real.dist_eq, x, w, sub_zero, zero_sub, abs_neg, abs_of_nonneg hR,
      max_self]
  have hyz : dist y z = R := by
    simp only [Prod.dist_eq, Real.dist_eq, y, z, sub_zero, sub_neg_eq_add, zero_add,
      abs_of_nonneg hR, max_self]
  rw [hxy, hzw, hxz, hyw, hxw, hyz, max_self] at hfp
  linarith

/-- The $\ell^\infty$ product plane $\mathbb{R} \times \mathbb{R}$ is not Gromov hyperbolic. -/
theorem not_isGromovHyperbolic_prod_real : ¬ IsGromovHyperbolic (ℝ × ℝ) := by
  rintro ⟨δ, hδ⟩
  exact not_isGromovHyperbolicWith_prod_real δ hδ

private lemma dist_toLp_fin_two (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![a₂, b₂]) = √((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs]

/-- For every $\delta \in \mathbb{R}$, the Euclidean plane `EuclideanSpace ℝ (Fin 2)` fails to be
$\delta$-hyperbolic. -/
theorem not_isGromovHyperbolicWith_euclideanSpace_fin_two (δ : ℝ) :
    ¬ IsGromovHyperbolicWith δ (EuclideanSpace ℝ (Fin 2)) := by
  intro hδ
  have hnonneg : 0 ≤ δ := hδ.nonneg
  let R : ℝ := 3 * (δ + 1)
  have hRpos : 0 < R := by linarith
  have hR : 0 ≤ R := hRpos.le
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, R]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, R]
  have hfp := hδ.dist_add_dist_le x y z w
  have hxy : dist x y = √2 * R := by
    rw [dist_toLp_fin_two, show (0 - R) ^ 2 + (0 - R) ^ 2 = 2 * R ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq hR]
  have hzw : dist z w = √2 * R := by
    rw [dist_toLp_fin_two, show (R - 0) ^ 2 + (0 - R) ^ 2 = 2 * R ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq hR]
  have hxz : dist x z = R := by
    rw [dist_toLp_fin_two, show (0 - R) ^ 2 + (0 - 0) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR]
  have hyw : dist y w = R := by
    rw [dist_toLp_fin_two, show (R - 0) ^ 2 + (R - R) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR]
  have hxw : dist x w = R := by
    rw [dist_toLp_fin_two, show (0 - 0) ^ 2 + (0 - R) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR]
  have hyz : dist y z = R := by
    rw [dist_toLp_fin_two, show (R - R) ^ 2 + (R - 0) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR]
  rw [hxy, hzw, hxz, hyw, hxw, hyz, max_self] at hfp
  have hsqrt2 : (7 : ℝ) / 5 < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmul : (7 : ℝ) / 5 * R < √2 * R := mul_lt_mul_of_pos_right hsqrt2 hRpos
  linarith

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is not Gromov hyperbolic. -/
theorem not_isGromovHyperbolic_euclideanSpace_fin_two :
    ¬ IsGromovHyperbolic (EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨δ, hδ⟩
  exact not_isGromovHyperbolicWith_euclideanSpace_fin_two δ hδ

end FunctorialityAndExamples

end Metric
