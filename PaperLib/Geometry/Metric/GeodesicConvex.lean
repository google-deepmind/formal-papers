module

public import PaperLib.Analysis.Convex.IntegralInequalities
public import PaperLib.Geometry.Metric.BusemannSpace
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.HopfRinow

import Mathlib.Analysis.Convex.Continuous

/-!
# Geodesic Convexity, Busemann Curvature Predicates, and Hermite–Hadamard Bounds

This module develops geodesic convexity of functions on metric and pseudometric spaces, flat and
negatively curved Busemann metric spaces (extending `Metric.IsBusemannSpace`), Sturm's four-point
$\mathrm{CAT}(0)$ comparisons, distance-power convexity, and Conde's geodesic Hermite–Hadamard
inequality:

- **Busemann curvature hierarchy**: `Metric.IsFlatBusemannSpace`,
  `Metric.IsBusemannNegCurvatureSpace` (extending `Metric.IsBusemannSpace`), the midpoint-CN
  characterization `Metric.isCATZeroSpace_iff_exists_midpoint_cn`, and open-ball geodesic convexity
  `Metric.isGeodesicallyConvex_ball` in Busemann spaces.
- **Four-point $\mathrm{CAT}(0)$ comparisons**: reverse two-point comparison
  `TauCeti.IsGeodesicSegment.dist_sq_add_dist_sq_reverse_le` and Sturm's four-point segment
  comparison `TauCeti.IsGeodesicSegment.dist_sq_le_sturm`.
- **Geodesic function convexity classes**: `Metric.GeodesicallyConvexOn`,
  `Metric.GeodesicallyConcaveOn`, `Metric.GeodesicallyAffineOn`,
  `Metric.GeodesicallyStrictlyConvexOn`, `Metric.GeodesicallyPConvexOn`,
  `Metric.GeodesicallyQuasiConvexOn`, `Metric.GeodesicallyPhiConvexOn`, and
  `Metric.GeodesicallyHConvexOn` with full restriction, addition, scaling, and bridge APIs.
- **Distance-power convexity**: `Metric.geodesicallyConvexOn_dist_rpow` ($k \ge 1$) and strict
  geodesic convexity `Metric.geodesicallyStrictlyConvexOn_dist_rpow` ($k > 1$).
- **Conde's segment symmetry and Hermite–Hadamard bounds**:
  `TauCeti.IsGeodesicSegment.isMetricMidpoint_apply_sub_one_sub`,
  `Metric.intervalIntegral_comp_one_sub`, automatic integrability
  `ConvexOn.intervalIntegrable_Icc_zero_one` for convex functions on $[0, 1]$,
  `Metric.GeodesicallyConvexOn.intervalIntegrable_comp`, and
  `Metric.GeodesicallyConvexOn.hermiteHadamard_bounds`.
- **Curved and flat separation examples**: strict geodesic convexity of $d(\cdot, y)^2$, strict
  Busemann negative-curvature non-flatness on $\mathbb{H}^2$
  (`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`), flatness separation on
  `EuclideanSpace ℝ (Fin 2)`, and non-convex examples on $\mathbb{H}^2$ and $\mathbb{R}$.

## Main declarations

- `Metric.IsFlatBusemannSpace`, `Metric.IsBusemannNegCurvatureSpace`,
  `Metric.isCATZeroSpace_iff_exists_midpoint_cn`, `Metric.isGeodesicallyConvex_ball`.
- `TauCeti.IsGeodesicSegment.dist_sq_add_dist_sq_reverse_le`,
  `TauCeti.IsGeodesicSegment.dist_sq_le_sturm`.
- `Metric.GeodesicallyConvexOn`, `Metric.GeodesicallyConcaveOn`, `Metric.GeodesicallyAffineOn`,
  `Metric.GeodesicallyStrictlyConvexOn`, `Metric.GeodesicallyPConvexOn`,
  `Metric.GeodesicallyQuasiConvexOn`, `Metric.GeodesicallyPhiConvexOn`,
  `Metric.GeodesicallyHConvexOn`.
- `Metric.geodesicallyConvexOn_dist_rpow`, `Metric.geodesicallyStrictlyConvexOn_dist_rpow`.
- `TauCeti.IsGeodesicSegment.isMetricMidpoint_apply_sub_one_sub`,
  `Metric.intervalIntegral_comp_one_sub`, `ConvexOn.intervalIntegrable_Icc_zero_one`,
  `Metric.GeodesicallyConvexOn.intervalIntegrable_comp`,
  `Metric.GeodesicallyConvexOn.hermiteHadamard_bounds`.

## References

* Peter Olamide Olanipekun, *Fractional Integral Estimates of Hermite-Hadamard type in Global
  Nonpositive Curvature Spaces*, arXiv:2404.09400 (2024) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter MeasureTheory Set
open scoped Topology

/-! ### Busemann Curvature Predicates, Midpoint-CN Characterization, and Open Balls -/

namespace Metric

section BusemannHierarchy

/-- A geodesic metric space is a **flat Busemann space** if every pair of metric midpoints sharing
an endpoint satisfies exact midpoint scaling $d(m_1, m_2) = d(x, y) / 2$. -/
class IsFlatBusemannSpace (X : Type*) [MetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- Exact Busemann midpoint scaling equality. -/
  dist_midpoint_eq : ∀ {z x y m₁ m₂ : X}, IsMetricMidpoint z m₁ x →
    IsMetricMidpoint z m₂ y → dist m₁ m₂ = dist x y / 2

/-- A Busemann space (`Metric.IsBusemannSpace`) has **Busemann negative curvature** if the midpoint
contraction inequality is strict on every non-collinear triple $(z, x, y)$, i.e., whenever
$|d(z, x) - d(z, y)| < d(x, y) < d(z, x) + d(z, y)$. -/
class IsBusemannNegCurvatureSpace (X : Type*) [MetricSpace X] : Prop extends
    IsBusemannSpace X where
  /-- Strict Busemann midpoint contraction on non-collinear triples. -/
  dist_midpoint_lt : ∀ {z x y m₁ m₂ : X}, |dist z x - dist z y| < dist x y →
    dist x y < dist z x + dist z y →
    IsMetricMidpoint z m₁ x → IsMetricMidpoint z m₂ y →
    dist m₁ m₂ < dist x y / 2

variable {X : Type*} [MetricSpace X]

/-- Logical characterization of `Metric.IsFlatBusemannSpace`. -/
theorem isFlatBusemannSpace_iff :
    IsFlatBusemannSpace X ↔
      TauCeti.IsGeodesicSpace X ∧
        ∀ ⦃z x y m₁ m₂ : X⦄, IsMetricMidpoint z m₁ x → IsMetricMidpoint z m₂ y →
          dist m₁ m₂ = dist x y / 2 :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, fun _ _ _ _ _ h1 h2 ↦ h.dist_midpoint_eq h1 h2⟩,
    fun ⟨_, heq⟩ ↦ ⟨fun h1 h2 ↦ heq h1 h2⟩⟩

/-- Logical characterization of `Metric.IsBusemannNegCurvatureSpace`. -/
theorem isBusemannNegCurvatureSpace_iff :
    IsBusemannNegCurvatureSpace X ↔
      IsBusemannSpace X ∧
        ∀ ⦃z x y m₁ m₂ : X⦄, |dist z x - dist z y| < dist x y →
          dist x y < dist z x + dist z y →
          IsMetricMidpoint z m₁ x → IsMetricMidpoint z m₂ y →
          dist m₁ m₂ < dist x y / 2 :=
  ⟨fun h ↦ ⟨h.toIsBusemannSpace,
      fun _ _ _ _ _ h1 h2 h3 h4 ↦ h.dist_midpoint_lt h1 h2 h3 h4⟩,
    fun ⟨_, hlt⟩ ↦ ⟨fun h1 h2 h3 h4 ↦ hlt h1 h2 h3 h4⟩⟩

/-- Every flat Busemann space is a Busemann space (`Metric.IsBusemannSpace`). -/
instance (priority := 50) IsFlatBusemannSpace.toIsBusemannSpace
    [IsFlatBusemannSpace X] : IsBusemannSpace X where
  toIsGeodesicSpace := inferInstance
  dist_midpoint_le hm₁ hm₂ := (IsFlatBusemannSpace.dist_midpoint_eq hm₁ hm₂).le

end BusemannHierarchy

/-- In a metric space $X$, `TauCeti.IsCATZeroSpace X` holds if and only if $X$ is a geodesic space
and every pair $x_0, x_1 \in X$ admits a point $y \in X$ satisfying the Bruhat–Tits CN inequality
$d(p, y)^2 \le \frac{1}{2}\bigl(d(p, x_0)^2 + d(p, x_1)^2\bigr) - \frac{1}{4} d(x_0, x_1)^2$ for
all $p \in X$. -/
theorem isCATZeroSpace_iff_exists_midpoint_cn {X : Type*} [MetricSpace X] :
    TauCeti.IsCATZeroSpace X ↔
      TauCeti.IsGeodesicSpace X ∧
        ∀ x₀ x₁ : X, ∃ y : X, ∀ p : X,
          dist p y ^ 2 ≤ (dist p x₀ ^ 2 + dist p x₁ ^ 2) / 2 - dist x₀ x₁ ^ 2 / 4 := by
  refine ⟨fun hcat ↦ ⟨hcat.toIsGeodesicSpace, fun x₀ x₁ ↦ ?_⟩, fun ⟨hgeo, hex⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ x₁
    have hm := hγ.isMetricMidpoint_apply_half
    exact ⟨γ (1 / 2),
      fun p ↦ TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm.dist_left hm.dist_right p⟩
  · refine ⟨fun {x y m} hx hy z ↦ ?_⟩
    obtain ⟨w, hw⟩ := hex x y
    have hmw : dist m w ^ 2 ≤ 0 := by
      have h := hw m
      rw [dist_comm m x, hx, hy] at h
      linarith
    have hmeq : m = w := dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hmw (sq_nonneg _)))
    rw [hmeq]
    exact hw z

/-- Every strictly convex real normed space is a flat Busemann space. -/
instance NormedSpace.instIsFlatBusemannSpaceOfStrictConvexSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] :
    IsFlatBusemannSpace E where
  toIsGeodesicSpace := TauCeti.instIsGeodesicSpace
  dist_midpoint_eq {z x y m₁ m₂} hm₁ hm₂ := by
    obtain rfl := eq_midpoint_of_dist_eq_half hm₁.dist_left hm₁.dist_right
    obtain rfl := eq_midpoint_of_dist_eq_half hm₂.dist_left hm₂.dist_right
    rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, midpoint_eq_smul_add,
      ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp [invOf_eq_inv, div_eq_inv_mul]

/-- Every $\mathrm{CAT}(-1)$ metric space has Busemann negative curvature. -/
instance (priority := 50) IsCATNegOneSpace.toIsBusemannNegCurvatureSpace {X : Type*}
    [MetricSpace X] [IsCATNegOneSpace X] : IsBusemannNegCurvatureSpace X where
  toIsBusemannSpace := TauCeti.IsCATZeroSpace.toIsBusemannSpace
  dist_midpoint_lt {z x y m₁ m₂} h₁ h₂ hm₁ hm₂ := by
    set a := dist z x
    set b := dist z y
    set c := dist x y
    set A := Real.cosh (a / 2)
    set B := Real.cosh (b / 2)
    set C := Real.cosh (c / 2)
    have hA : 0 < A := Real.cosh_pos _
    have hB : 0 < B := Real.cosh_pos _
    have hc1 := IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half hm₁.dist_left hm₁.dist_right m₂
    have hc2 := IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half hm₂.dist_left hm₂.dist_right x
    rw [dist_comm m₂ z, hm₂.dist_left, dist_comm m₂ x, dist_comm m₂ m₁] at hc1
    rw [dist_comm x z] at hc2
    have ha_cosh : Real.cosh a = 2 * A ^ 2 - 1 := by
      have h := Real.cosh_two_mul (a / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
    have hb_cosh : Real.cosh b = 2 * B ^ 2 - 1 := by
      have h := Real.cosh_two_mul (b / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.cosh_sq_sub_sinh_sq (b / 2)]
    have hc_cosh : Real.cosh c = 2 * C ^ 2 - 1 := by
      have h := Real.cosh_two_mul (c / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.cosh_sq_sub_sinh_sq (c / 2)]
    have h4 : 4 * A * B * Real.cosh (dist m₁ m₂) ≤ 2 * (A ^ 2 + B ^ 2 + C ^ 2 - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 2 * B)
      linarith [hmul, hc2, ha_cosh, hb_cosh, hc_cosh]
    have hlt_cosh : C ^ 2 - 2 * A * B * C + A ^ 2 + B ^ 2 - 1 < 0 := by
      have hc0 : 0 ≤ c / 2 := div_nonneg dist_nonneg zero_le_two
      have hlower : Real.cosh ((a - b) / 2) < C := by
        rw [← Real.cosh_abs]
        exact Real.cosh_strictMonoOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 hc0) <| by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
      have hupper : C < Real.cosh ((a + b) / 2) :=
        Real.cosh_strictMonoOn (mem_Ici.2 hc0)
          (mem_Ici.2 (div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two)) (by linarith)
      rw [show (a - b) / 2 = a / 2 - b / 2 by ring, Real.cosh_sub] at hlower
      rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.cosh_add] at hupper
      set Sa := Real.sinh (a / 2)
      set Sb := Real.sinh (b / 2)
      have hSa : Sa ^ 2 = A ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
      have hSb : Sb ^ 2 = B ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (b / 2)]
      have hdiff : (C - A * B) ^ 2 < (Sa * Sb) ^ 2 := by
        have h1' : -(Sa * Sb) < C - A * B := by linarith
        have h2' : C - A * B < Sa * Sb := by linarith
        exact sq_lt_sq' h1' h2'
      have hprod : (Sa * Sb) ^ 2 = (A ^ 2 - 1) * (B ^ 2 - 1) := by
        calc (Sa * Sb) ^ 2 = Sa ^ 2 * Sb ^ 2 := by ring
          _ = (A ^ 2 - 1) * (B ^ 2 - 1) := by rw [hSa, hSb]
      linarith
    have hcosh_lt : Real.cosh (dist m₁ m₂) < C := by
      have hmul : 4 * A * B * Real.cosh (dist m₁ m₂) < 4 * A * B * C := by linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    exact (Real.cosh_strictMonoOn.lt_iff_lt (mem_Ici.2 dist_nonneg)
      (mem_Ici.2 (div_nonneg dist_nonneg zero_le_two))).1 hcosh_lt

/-- Every open ball in a Busemann space (`Metric.IsBusemannSpace`) is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_ball {X : Type*} [MetricSpace X]
    [IsBusemannSpace X] (p : X) (r : ℝ) : IsGeodesicallyConvex (ball p r) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [mem_ball] at hx hy ⊢
  have h := hγ.dist_le_convex_comb (TauCeti.isGeodesicSegment_const p) ht
  have hmax : max (dist x p) (dist y p) < r := max_lt hx hy
  have hconv : (1 - t) * dist x p + t * dist y p ≤ max (dist x p) (dist y p) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (dist x p) (dist y p)) (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (dist x p) (dist y p)) ht.1
    linarith
  exact h.trans_lt (hconv.trans_lt hmax)

end Metric

/-! ### Four-Point CAT(0) Comparisons -/

namespace TauCeti.IsGeodesicSegment

section FourPointCATZero

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]

/-- Reverse two-point quadratic comparison along a constant-speed minimizing geodesic segment in a
$\mathrm{CAT}(0)$ pseudometric space. -/
theorem dist_sq_add_dist_sq_reverse_le {γ : ℝ → X} {x₀ x₁ : X}
    (hγ : IsGeodesicSegment γ x₀ x₁) (y₀ y₁ : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) y₀ ^ 2 + dist (γ (1 - t)) y₁ ^ 2 ≤
      dist x₀ y₀ ^ 2 + dist x₁ y₁ ^ 2 + 2 * t ^ 2 * dist x₀ x₁ ^ 2 +
        t * (dist y₀ y₁ ^ 2 - dist x₀ x₁ ^ 2) - t * (dist y₀ y₁ - dist x₀ x₁) ^ 2 := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h1 := hγ.dist_sq_le y₀ ht
  have h2 := hγ.dist_sq_le y₁ ht'
  rw [dist_comm y₀ (γ t), dist_comm y₀ x₀, dist_comm y₀ x₁] at h1
  rw [dist_comm y₁ (γ (1 - t)), dist_comm y₁ x₀, dist_comm y₁ x₁] at h2
  have hresh := IsCATZeroSpace.dist_sq_add_dist_sq_le x₁ x₀ y₀ y₁
  rw [dist_comm y₁ x₁, dist_comm x₁ x₀] at hresh
  have hresh_t := mul_le_mul_of_nonneg_left hresh ht.1
  linarith

/-- **Sturm's four-point $\mathrm{CAT}(0)$ inequality**: along any two constant-speed minimizing
geodesic segments $\gamma$ from $x_1$ to $x_2$ and $\sigma$ from $y_1$ to $y_2$,
$d(\sigma(t), \gamma(t))^2 \le (1 - t) d(y_1, x_1)^2 + t d(y_2, x_2)^2 -
t(1 - t) (d(y_1, y_2) - d(x_1, x_2))^2$ for all $t \in [0, 1]$. -/
theorem dist_sq_le_sturm {γ σ : ℝ → X} {x₁ x₂ y₁ y₂ : X}
    (hγ : IsGeodesicSegment γ x₁ x₂) (hσ : IsGeodesicSegment σ y₁ y₂) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ t) (γ t) ^ 2 ≤
      (1 - t) * dist y₁ x₁ ^ 2 + t * dist y₂ x₂ ^ 2 -
        t * (1 - t) * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
  have hmid {a₁ a₂ b₁ b₂ : X} {α β : ℝ → X}
      (hα : IsGeodesicSegment α a₁ a₂) (hβ : IsGeodesicSegment β b₁ b₂) :
      dist (β (1 / 2)) (α (1 / 2)) ^ 2 ≤
        (dist b₁ a₁ ^ 2 + dist b₂ a₂ ^ 2) / 2 - (dist b₁ b₂ - dist a₁ a₂) ^ 2 / 4 := by
    have hrev := hα.dist_sq_add_dist_sq_reverse_le b₁ b₂ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hcat := hβ.dist_sq_le (α (1 / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [dist_comm (α (1 / 2)) (β (1 / 2)), dist_comm (α (1 / 2)) b₁,
      dist_comm (α (1 / 2)) b₂] at hcat
    norm_num at hrev hcat
    rw [dist_comm a₁ b₁, dist_comm a₂ b₂] at hrev
    rw [dist_comm b₁ (α (1 / 2)), dist_comm b₂ (α (1 / 2))] at hcat
    linarith
  let g : ℝ → ℝ := fun u ↦ dist (σ u) (γ u) ^ 2 - u ^ 2 * (dist y₁ y₂ - dist x₁ x₂) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((continuous_dist.comp_continuousOn (hσ.continuousOn.prodMk hγ.continuousOn)).pow 2).sub
      (Continuous.continuousOn (by fun_prop))
  have key := le_chord_of_midpoint hg_cont.upperSemicontinuousOn (fun s hs u hu ↦ by
    have hcomp := hmid (hγ.comp_lineMap hs hu) (hσ.comp_lineMap hs hu)
    have hhm : AffineMap.lineMap s u (1 / 2 : ℝ) = midpoint ℝ s u := by
      rw [AffineMap.lineMap_apply_ring', midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
      ring
    rw [hhm, hγ.dist_eq s hs u hu, hσ.dist_eq s hs u hu] at hcomp
    have hm : midpoint ℝ s u = (s + u) / 2 := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
    have hsq : (|s - u| * dist y₁ y₂ - |s - u| * dist x₁ x₂) ^ 2 =
        (s - u) ^ 2 * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
      rw [← mul_sub, mul_pow, sq_abs]
    rw [hsq] at hcomp
    dsimp only [g]
    rw [hm] at hcomp ⊢
    linarith) ht
  dsimp only [g] at key
  rw [hσ.source, hγ.source, hσ.target, hγ.target] at key
  linarith

end FourPointCATZero

end TauCeti.IsGeodesicSegment

/-! ### Geodesic Function Convexity Classes -/

namespace Metric

section GeodesicConvexityClasses

variable {X : Type*} [PseudoMetricSpace X]

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically convex** on $K \subseteq X$ if
$f(\gamma(t)) \le (1 - t) f(x) + t f(y)$ along every constant-speed minimizing geodesic segment
$\gamma$ joining $x, y \in K$ whose image lies in $K$. -/
def GeodesicallyConvexOn (K : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ (1 - t) * f x + t * f y

/-- Definitional equality for `Metric.GeodesicallyConvexOn`. -/
theorem geodesicallyConvexOn_def (K : Set X) (f : X → ℝ) :
    GeodesicallyConvexOn K f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ (1 - t) * f x + t * f y) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyConvexOn`. -/
theorem geodesicallyConvexOn_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyConvexOn K f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ (1 - t) * f x + t * f y := Iff.rfl

/-- Geodesic convexity restricts to subsets. -/
theorem GeodesicallyConvexOn.subset {K K' : Set X} {f : X → ℝ}
    (hf : GeodesicallyConvexOn K f) (hK' : K' ⊆ K) : GeodesicallyConvexOn K' f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- The sum of two geodesically convex functions on $K$ is geodesically convex on $K$. -/
theorem GeodesicallyConvexOn.add {K : Set X} {f g : X → ℝ}
    (hf : GeodesicallyConvexOn K f) (hg : GeodesicallyConvexOn K g) :
    GeodesicallyConvexOn K (f + g) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.add_apply]
  linarith [hf hx hy hγ hmaps ht, hg hx hy hγ hmaps ht]

/-- A nonnegative scalar multiple of a geodesically convex function on $K$ is geodesically convex
on $K$. -/
theorem GeodesicallyConvexOn.smul {K : Set X} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : GeodesicallyConvexOn K f) : GeodesicallyConvexOn K (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hf hx hy hγ hmaps ht) hc
  linarith

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically concave** on $K \subseteq X$
if $(1 - t) f(x) + t f(y) \le f(\gamma(t))$ along every constant-speed minimizing geodesic segment
$\gamma$ joining $x, y \in K$ whose image lies in $K$. -/
def GeodesicallyConcaveOn (K : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → (1 - t) * f x + t * f y ≤ f (γ t)

/-- Definitional equality for `Metric.GeodesicallyConcaveOn`. -/
theorem geodesicallyConcaveOn_def (K : Set X) (f : X → ℝ) :
    GeodesicallyConcaveOn K f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → (1 - t) * f x + t * f y ≤ f (γ t)) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyConcaveOn`. -/
theorem geodesicallyConcaveOn_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyConcaveOn K f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → (1 - t) * f x + t * f y ≤ f (γ t) := Iff.rfl

/-- Geodesic concavity restricts to subsets. -/
theorem GeodesicallyConcaveOn.subset {K K' : Set X} {f : X → ℝ}
    (hf : GeodesicallyConcaveOn K f) (hK' : K' ⊆ K) : GeodesicallyConcaveOn K' f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- The sum of two geodesically concave functions on $K$ is geodesically concave on $K$. -/
theorem GeodesicallyConcaveOn.add {K : Set X} {f g : X → ℝ}
    (hf : GeodesicallyConcaveOn K f) (hg : GeodesicallyConcaveOn K g) :
    GeodesicallyConcaveOn K (f + g) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.add_apply]
  linarith [hf hx hy hγ hmaps ht, hg hx hy hγ hmaps ht]

/-- A nonnegative scalar multiple of a geodesically concave function on $K$ is geodesically concave
on $K$. -/
theorem GeodesicallyConcaveOn.smul {K : Set X} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : GeodesicallyConcaveOn K f) : GeodesicallyConcaveOn K (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hf hx hy hγ hmaps ht) hc
  linarith

/-- Negation duality between geodesic concavity and geodesic convexity. -/
@[simp]
theorem geodesicallyConcaveOn_neg_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyConcaveOn K (-f) ↔ GeodesicallyConvexOn K f := by
  simp only [geodesicallyConcaveOn_iff, geodesicallyConvexOn_iff, Pi.neg_apply]
  constructor <;> intro h x y γ hx hy hγ hm t ht <;> linarith [h hx hy hγ hm ht]

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically affine** on $K \subseteq X$ if
$f(\gamma(t)) = (1 - t) f(x) + t f(y)$ along every constant-speed minimizing geodesic segment
$\gamma$ joining $x, y \in K$ whose image lies in $K$. -/
def GeodesicallyAffineOn (K : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) = (1 - t) * f x + t * f y

/-- Definitional equality for `Metric.GeodesicallyAffineOn`. -/
theorem geodesicallyAffineOn_def (K : Set X) (f : X → ℝ) :
    GeodesicallyAffineOn K f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) = (1 - t) * f x + t * f y) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyAffineOn`. -/
theorem geodesicallyAffineOn_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyAffineOn K f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) = (1 - t) * f x + t * f y := Iff.rfl

/-- Geodesic affinity restricts to subsets. -/
theorem GeodesicallyAffineOn.subset {K K' : Set X} {f : X → ℝ}
    (hf : GeodesicallyAffineOn K f) (hK' : K' ⊆ K) : GeodesicallyAffineOn K' f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- The sum of two geodesically affine functions on $K$ is geodesically affine on $K$. -/
theorem GeodesicallyAffineOn.add {K : Set X} {f g : X → ℝ}
    (hf : GeodesicallyAffineOn K f) (hg : GeodesicallyAffineOn K g) :
    GeodesicallyAffineOn K (f + g) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.add_apply]
  linarith [hf hx hy hγ hmaps ht, hg hx hy hγ hmaps ht]

/-- Any scalar multiple of a geodesically affine function on $K$ is geodesically affine on $K$. -/
theorem GeodesicallyAffineOn.smul {K : Set X} {f : X → ℝ} (c : ℝ)
    (hf : GeodesicallyAffineOn K f) : GeodesicallyAffineOn K (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf hx hy hγ hmaps ht]
  ring

/-- A function is geodesically affine on $K$ iff it is both geodesically convex and geodesically
concave on $K$. -/
theorem geodesicallyAffineOn_iff_convex_and_concave {K : Set X} {f : X → ℝ} :
    GeodesicallyAffineOn K f ↔ GeodesicallyConvexOn K f ∧ GeodesicallyConcaveOn K f :=
  ⟨fun h ↦ ⟨fun _ _ _ hx hy hγ hm _ ht ↦ (h hx hy hγ hm ht).le,
      fun _ _ _ hx hy hγ hm _ ht ↦ (h hx hy hγ hm ht).ge⟩,
    fun ⟨hc, hv⟩ _ _ _ hx hy hγ hm _ ht ↦ le_antisymm (hc hx hy hγ hm ht) (hv hx hy hγ hm ht)⟩

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically strictly convex** on
$K \subseteq X$ if $f(\gamma(t)) < (1 - t) f(x) + t f(y)$ for all distinct $x, y \in K$, every
constant-speed minimizing geodesic segment $\gamma$ from $x$ to $y$ in $K$, and every
$t \in (0, 1)$. -/
def GeodesicallyStrictlyConvexOn (K : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K → x ≠ y →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 → f (γ t) < (1 - t) * f x + t * f y

/-- Definitional equality for `Metric.GeodesicallyStrictlyConvexOn`. -/
theorem geodesicallyStrictlyConvexOn_def (K : Set X) (f : X → ℝ) :
    GeodesicallyStrictlyConvexOn K f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K → x ≠ y →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 → f (γ t) < (1 - t) * f x + t * f y) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyStrictlyConvexOn`. -/
theorem geodesicallyStrictlyConvexOn_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyStrictlyConvexOn K f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K → x ≠ y →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 → f (γ t) < (1 - t) * f x + t * f y := Iff.rfl

/-- Geodesic strict convexity restricts to subsets. -/
theorem GeodesicallyStrictlyConvexOn.subset {K K' : Set X} {f : X → ℝ}
    (hf : GeodesicallyStrictlyConvexOn K f) (hK' : K' ⊆ K) :
    GeodesicallyStrictlyConvexOn K' f :=
  fun _ _ _ hx hy hne hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hne hγ (hmaps.mono_right hK') ht

/-- The sum of two geodesically strictly convex functions on $K$ is geodesically strictly convex
on $K$. -/
theorem GeodesicallyStrictlyConvexOn.add {K : Set X} {f g : X → ℝ}
    (hf : GeodesicallyStrictlyConvexOn K f) (hg : GeodesicallyStrictlyConvexOn K g) :
    GeodesicallyStrictlyConvexOn K (f + g) := by
  intro x y γ hx hy hne hγ hmaps t ht
  simp only [Pi.add_apply]
  linarith [hf hx hy hne hγ hmaps ht, hg hx hy hne hγ hmaps ht]

/-- A strictly positive scalar multiple of a geodesically strictly convex function on $K$ is
geodesically strictly convex on $K$. -/
theorem GeodesicallyStrictlyConvexOn.smul {K : Set X} {f : X → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : GeodesicallyStrictlyConvexOn K f) :
    GeodesicallyStrictlyConvexOn K (c • f) := by
  intro x y γ hx hy hne hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_lt_mul_of_pos_left (hf hx hy hne hγ hmaps ht) hc
  linarith

/-- In a metric space, every geodesically strictly convex function on $K$ is geodesically convex on
$K$. -/
theorem GeodesicallyStrictlyConvexOn.geodesicallyConvexOn {Y : Type*} [MetricSpace Y]
    {K : Set Y} {f : Y → ℝ} (hf : GeodesicallyStrictlyConvexOn K f) :
    GeodesicallyConvexOn K f := by
  intro x y γ hx hy hγ hmaps t ht
  rcases eq_or_ne x y with rfl | hne
  · have hdist : dist (γ t) x = 0 := by
      rw [dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero]
    rw [dist_eq_zero.1 hdist]
    linarith
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [hγ.source]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [hγ.target]
    exact (hf hx hy hne hγ hmaps ⟨ht0, ht1⟩).le

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically $p$-convex** on
$K \subseteq X$ if $f(\gamma(t)) \le (1 - t)^p f(x) + t^p f(y)$ along every constant-speed
minimizing geodesic segment $\gamma$ joining $x, y \in K$ inside $K$. -/
def GeodesicallyPConvexOn (K : Set X) (p : ℝ) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ (1 - t) ^ p * f x + t ^ p * f y

/-- Definitional equality for `Metric.GeodesicallyPConvexOn`. -/
theorem geodesicallyPConvexOn_def (K : Set X) (p : ℝ) (f : X → ℝ) :
    GeodesicallyPConvexOn K p f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ (1 - t) ^ p * f x + t ^ p * f y) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyPConvexOn`. -/
theorem geodesicallyPConvexOn_iff {K : Set X} {p : ℝ} {f : X → ℝ} :
    GeodesicallyPConvexOn K p f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ (1 - t) ^ p * f x + t ^ p * f y := Iff.rfl

/-- Geodesic $p$-convexity restricts to subsets. -/
theorem GeodesicallyPConvexOn.subset {K K' : Set X} {p : ℝ} {f : X → ℝ}
    (hf : GeodesicallyPConvexOn K p f) (hK' : K' ⊆ K) : GeodesicallyPConvexOn K' p f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- The sum of two geodesically $p$-convex functions on $K$ is geodesically $p$-convex on $K$. -/
theorem GeodesicallyPConvexOn.add {K : Set X} {p : ℝ} {f g : X → ℝ}
    (hf : GeodesicallyPConvexOn K p f) (hg : GeodesicallyPConvexOn K p g) :
    GeodesicallyPConvexOn K p (f + g) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.add_apply]
  linarith [hf hx hy hγ hmaps ht, hg hx hy hγ hmaps ht]

/-- A nonnegative scalar multiple of a geodesically $p$-convex function on $K$ is geodesically
$p$-convex on $K$. -/
theorem GeodesicallyPConvexOn.smul {K : Set X} {p : ℝ} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : GeodesicallyPConvexOn K p f) : GeodesicallyPConvexOn K p (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (hf hx hy hγ hmaps ht) hc
  linarith

/-- Geodesic $1$-convexity coincides with geodesic convexity. -/
@[simp]
theorem geodesicallyPConvexOn_one_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyPConvexOn K 1 f ↔ GeodesicallyConvexOn K f := by
  simp [geodesicallyPConvexOn_iff, geodesicallyConvexOn_iff]

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically quasiconvex** on
$K \subseteq X$ if $f(\gamma(t)) \le \max(f(x), f(y))$ along every constant-speed minimizing
geodesic segment $\gamma$ joining $x, y \in K$ inside $K$. -/
def GeodesicallyQuasiConvexOn (K : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ max (f x) (f y)

/-- Definitional equality for `Metric.GeodesicallyQuasiConvexOn`. -/
theorem geodesicallyQuasiConvexOn_def (K : Set X) (f : X → ℝ) :
    GeodesicallyQuasiConvexOn K f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ max (f x) (f y)) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyQuasiConvexOn`. -/
theorem geodesicallyQuasiConvexOn_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyQuasiConvexOn K f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ max (f x) (f y) := Iff.rfl

/-- Geodesic quasiconvexity restricts to subsets. -/
theorem GeodesicallyQuasiConvexOn.subset {K K' : Set X} {f : X → ℝ}
    (hf : GeodesicallyQuasiConvexOn K f) (hK' : K' ⊆ K) : GeodesicallyQuasiConvexOn K' f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- A nonnegative scalar multiple of a geodesically quasiconvex function on $K$ is geodesically
quasiconvex on $K$. -/
theorem GeodesicallyQuasiConvexOn.smul {K : Set X} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : GeodesicallyQuasiConvexOn K f) :
    GeodesicallyQuasiConvexOn K (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  calc c * f (γ t) ≤ c * max (f x) (f y) := mul_le_mul_of_nonneg_left (hf hx hy hγ hmaps ht) hc
    _ = max (c * f x) (c * f y) := by
      rcases le_total (f x) (f y) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hc)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hc)]

/-- Every geodesically convex function on $K$ is geodesically quasiconvex on $K$. -/
theorem GeodesicallyConvexOn.geodesicallyQuasiConvexOn {K : Set X} {f : X → ℝ}
    (hf : GeodesicallyConvexOn K f) : GeodesicallyQuasiConvexOn K f := by
  intro x y γ hx hy hγ hmaps t ht
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (f x) (f y)) (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (f x) (f y)) ht.1
  linarith [hf hx hy hγ hmaps ht]

/-- On a geodesically convex set $K$, a function $f$ is geodesically quasiconvex if and only if
all its sublevel sets $\{x \in K \mid f(x) \le r\}$ are geodesically convex. -/
theorem geodesicallyQuasiConvexOn_iff_isGeodesicallyConvex_sublevel {K : Set X}
    (hK : IsGeodesicallyConvex K) {f : X → ℝ} :
    GeodesicallyQuasiConvexOn K f ↔ ∀ r : ℝ, IsGeodesicallyConvex {x ∈ K | f x ≤ r} := by
  refine ⟨fun hf r ↦ isGeodesicallyConvex_iff.2 fun γ x y hγ hx hy t ht ↦ ?_,
    fun hsub x y γ hx hy hγ _ t ht ↦ ?_⟩
  · have hmaps : MapsTo γ (Icc 0 1) K :=
      fun s hs ↦ isGeodesicallyConvex_iff.1 hK hγ hx.1 hy.1 s hs
    exact ⟨hmaps ht, (hf hx.1 hy.1 hγ hmaps ht).trans (max_le hx.2 hy.2)⟩
  · exact (isGeodesicallyConvex_iff.1 (hsub (max (f x) (f y))) hγ
      ⟨hx, le_max_left _ _⟩ ⟨hy, le_max_right _ _⟩ t ht).2

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically $\varphi$-convex** on
$K \subseteq X$ with respect to a bifunction $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
if $f(\gamma(t)) \le f(x) + t \, \varphi(f(y), f(x))$ along every constant-speed minimizing
geodesic segment $\gamma$ joining $x, y \in K$ inside $K$. -/
def GeodesicallyPhiConvexOn (K : Set X) (φ : ℝ → ℝ → ℝ) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ f x + t * φ (f y) (f x)

/-- Definitional equality for `Metric.GeodesicallyPhiConvexOn`. -/
theorem geodesicallyPhiConvexOn_def (K : Set X) (φ : ℝ → ℝ → ℝ) (f : X → ℝ) :
    GeodesicallyPhiConvexOn K φ f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ f x + t * φ (f y) (f x)) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyPhiConvexOn`. -/
theorem geodesicallyPhiConvexOn_iff {K : Set X} {φ : ℝ → ℝ → ℝ} {f : X → ℝ} :
    GeodesicallyPhiConvexOn K φ f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ f x + t * φ (f y) (f x) := Iff.rfl

/-- Geodesic $\varphi$-convexity restricts to subsets. -/
theorem GeodesicallyPhiConvexOn.subset {K K' : Set X} {φ : ℝ → ℝ → ℝ} {f : X → ℝ}
    (hf : GeodesicallyPhiConvexOn K φ f) (hK' : K' ⊆ K) :
    GeodesicallyPhiConvexOn K' φ f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- Additivity of geodesic $\varphi$-convexity when $\varphi$ is superadditive in pairs. -/
theorem GeodesicallyPhiConvexOn.add {K : Set X} {φ : ℝ → ℝ → ℝ} {f g : X → ℝ}
    (hφ : ∀ a₁ a₂ b₁ b₂ : ℝ, φ a₁ b₁ + φ a₂ b₂ ≤ φ (a₁ + a₂) (b₁ + b₂))
    (hf : GeodesicallyPhiConvexOn K φ f) (hg : GeodesicallyPhiConvexOn K φ g) :
    GeodesicallyPhiConvexOn K φ (f + g) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.add_apply]
  have h1 := hf hx hy hγ hmaps ht
  have h2 := hg hx hy hγ hmaps ht
  have h3 := mul_le_mul_of_nonneg_left (hφ (f y) (g y) (f x) (g x)) ht.1
  linarith

/-- Nonnegative scaling of geodesic $\varphi$-convexity when $\varphi$ is positively
superhomogeneous. -/
theorem GeodesicallyPhiConvexOn.smul {K : Set X} {φ : ℝ → ℝ → ℝ} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hφ : ∀ a b : ℝ, c * φ a b ≤ φ (c * a) (c * b))
    (hf : GeodesicallyPhiConvexOn K φ f) : GeodesicallyPhiConvexOn K φ (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hf hx hy hγ hmaps ht) hc
  have h2 := mul_le_mul_of_nonneg_left (hφ (f y) (f x)) ht.1
  linarith

/-- For $\varphi(a, b) = a - b$, geodesic $\varphi$-convexity coincides with geodesic convexity. -/
@[simp]
theorem geodesicallyPhiConvexOn_sub_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyPhiConvexOn K (fun a b ↦ a - b) f ↔ GeodesicallyConvexOn K f := by
  simp only [geodesicallyPhiConvexOn_iff, geodesicallyConvexOn_iff]
  constructor <;> intro h x y γ hx hy hγ hm t ht <;> linarith [h hx hy hγ hm ht]

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically $h$-convex** on
$K \subseteq X$ (in Varošanec's sense) if $f(\gamma(t)) \le h(1 - t) f(x) + h(t) f(y)$ along
every constant-speed minimizing geodesic segment $\gamma$ joining $x, y \in K$ inside $K$. -/
def GeodesicallyHConvexOn (K : Set X) (h : ℝ → ℝ) (f : X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
    TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ h (1 - t) * f x + h t * f y

/-- Definitional equality for `Metric.GeodesicallyHConvexOn`. -/
theorem geodesicallyHConvexOn_def (K : Set X) (h : ℝ → ℝ) (f : X → ℝ) :
    GeodesicallyHConvexOn K h f =
      (∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ h (1 - t) * f x + h t * f y) := (rfl)

/-- Logical characterization of `Metric.GeodesicallyHConvexOn`. -/
theorem geodesicallyHConvexOn_iff {K : Set X} {h : ℝ → ℝ} {f : X → ℝ} :
    GeodesicallyHConvexOn K h f ↔
      ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄, x ∈ K → y ∈ K →
        TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) K →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ h (1 - t) * f x + h t * f y := Iff.rfl

/-- Geodesic $h$-convexity restricts to subsets. -/
theorem GeodesicallyHConvexOn.subset {K K' : Set X} {h : ℝ → ℝ} {f : X → ℝ}
    (hf : GeodesicallyHConvexOn K h f) (hK' : K' ⊆ K) : GeodesicallyHConvexOn K' h f :=
  fun _ _ _ hx hy hγ hmaps _ ht ↦ hf (hK' hx) (hK' hy) hγ (hmaps.mono_right hK') ht

/-- The sum of two geodesically $h$-convex functions on $K$ is geodesically $h$-convex on $K$. -/
theorem GeodesicallyHConvexOn.add {K : Set X} {h : ℝ → ℝ} {f g : X → ℝ}
    (hf : GeodesicallyHConvexOn K h f) (hg : GeodesicallyHConvexOn K h g) :
    GeodesicallyHConvexOn K h (f + g) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.add_apply]
  linarith [hf hx hy hγ hmaps ht, hg hx hy hγ hmaps ht]

/-- A nonnegative scalar multiple of a geodesically $h$-convex function on $K$ is geodesically
$h$-convex on $K$. -/
theorem GeodesicallyHConvexOn.smul {K : Set X} {h : ℝ → ℝ} {f : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : GeodesicallyHConvexOn K h f) : GeodesicallyHConvexOn K h (c • f) := by
  intro x y γ hx hy hγ hmaps t ht
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hf hx hy hγ hmaps ht) hc
  linarith

/-- For $h = \mathrm{id}$, geodesic $h$-convexity coincides with geodesic convexity. -/
@[simp]
theorem geodesicallyHConvexOn_id_iff {K : Set X} {f : X → ℝ} :
    GeodesicallyHConvexOn K id f ↔ GeodesicallyConvexOn K f := by
  simp [geodesicallyHConvexOn_iff, geodesicallyConvexOn_iff]

/-- Every nonnegative geodesically convex function on $K$ is geodesically $h$-convex on $K$
whenever $t \le h(t)$ for all $t \in [0, 1]$. -/
theorem GeodesicallyConvexOn.nonneg_geodesicallyHConvexOn_of_geodesicallyConvexOn
    {K : Set X} {h : ℝ → ℝ} {f : X → ℝ} (hf : GeodesicallyConvexOn K f)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t) (hf_nonneg : ∀ x ∈ K, 0 ≤ f x) :
    GeodesicallyHConvexOn K h f := by
  intro x y γ hx hy hγ hmaps t ht
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h1 := mul_le_mul_of_nonneg_right (hh (1 - t) ht') (hf_nonneg x hx)
  have h2 := mul_le_mul_of_nonneg_right (hh t ht) (hf_nonneg y hy)
  linarith [hf hx hy hγ hmaps ht]

end GeodesicConvexityClasses

end Metric

/-! ### Distance-Power Convexity in $\mathrm{CAT}(0)$ Spaces -/

namespace Metric

/-- In a $\mathrm{CAT}(0)$ pseudometric space, for any $y \in X$ and $k \ge 1$, the distance-power
function $x \mapsto d(x, y)^k$ is geodesically convex on $X$. -/
theorem geodesicallyConvexOn_dist_rpow {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] (y : X) {k : ℝ} (hk : 1 ≤ k) :
    GeodesicallyConvexOn (univ : Set X) (fun x ↦ dist x y ^ k) := by
  intro x z γ _ _ hγ _ t ht
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hdist : dist (γ t) y ≤ (1 - t) * dist x y + t * dist z y :=
    hγ.dist_le_add (TauCeti.isGeodesicSegment_const y) ht
  calc dist (γ t) y ^ k
      ≤ ((1 - t) * dist x y + t * dist z y) ^ k := Real.rpow_le_rpow dist_nonneg hdist hk0
    _ ≤ (1 - t) * dist x y ^ k + t * dist z y ^ k := by
        simpa only [smul_eq_mul] using
          (convexOn_rpow hk).2 (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)
            (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- In a $\mathrm{CAT}(0)$ metric space, for any $y \in X$ and $k > 1$, the distance-power function
$x \mapsto d(x, y)^k$ is geodesically strictly convex on $X$: strictly convex along every
nonconstant geodesic segment ($x \ne z$) at every interior parameter $t \in (0, 1)$. -/
theorem geodesicallyStrictlyConvexOn_dist_rpow {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (y : X) {k : ℝ} (hk : 1 < k) :
    GeodesicallyStrictlyConvexOn (univ : Set X) (fun x ↦ dist x y ^ k) := by
  intro x z γ _ _ hxz hγ _ t ht
  have hk0 : 0 < k := zero_lt_one.trans hk
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  rcases ne_or_eq (dist x y) (dist z y) with hne | heq
  · have hdist : dist (γ t) y ≤ (1 - t) * dist x y + t * dist z y :=
      hγ.dist_le_add (TauCeti.isGeodesicSegment_const y) htI
    calc dist (γ t) y ^ k
        ≤ ((1 - t) * dist x y + t * dist z y) ^ k := Real.rpow_le_rpow dist_nonneg hdist hk0.le
      _ < (1 - t) * dist x y ^ k + t * dist z y ^ k := by
          simpa only [smul_eq_mul] using
            (strictConvexOn_rpow hk).2 (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg) hne
              (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · have hcat := hγ.dist_sq_le y htI
    rw [dist_comm y (γ t), dist_comm y x, dist_comm y z, ← heq] at hcat
    have hpos : 0 < t * (1 - t) * dist x z ^ 2 :=
      mul_pos (mul_pos ht.1 (sub_pos.2 ht.2)) (sq_pos_of_pos (dist_pos.2 hxz))
    have hsq_lt : dist (γ t) y ^ 2 < dist x y ^ 2 := by linarith
    have hlt : dist (γ t) y < dist x y := by
      nlinarith [dist_nonneg (x := γ t) (y := y), dist_nonneg (x := x) (y := y)]
    calc dist (γ t) y ^ k < dist x y ^ k := Real.rpow_lt_rpow dist_nonneg hlt hk0
      _ = (1 - t) * dist x y ^ k + t * dist z y ^ k := by rw [← heq]; ring

end Metric

/-! ### Conde's Segment Symmetry and Geodesic Hermite–Hadamard Inequality -/

namespace TauCeti.IsGeodesicSegment

open TauCeti

/-- **Conde's geodesic midpoint symmetry**: along any constant-speed minimizing geodesic segment
$\gamma : [0, 1] \to X$ and any $t_0 \in [0, 1]$, the midpoint $\gamma(1/2)$ is a metric midpoint
of $\gamma(t_0)$ and $\gamma(1 - t_0)$. -/
theorem isMetricMidpoint_apply_sub_one_sub {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (hγ : IsGeodesicSegment γ x y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Metric.IsMetricMidpoint (γ t₀) (γ (1 / 2)) (γ (1 - t₀)) := by
  have ht₀' : 1 - t₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht₀.2, sub_le_self _ ht₀.1⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [Metric.isMetricMidpoint_iff, hγ.dist_eq t₀ ht₀ (1 / 2) hhalf,
    hγ.dist_eq (1 / 2) hhalf (1 - t₀) ht₀', hγ.dist_eq t₀ ht₀ (1 - t₀) ht₀']
  have h1 : |1 / 2 - (1 - t₀)| = |t₀ - 1 / 2| := by
    rw [show (1 / 2 : ℝ) - (1 - t₀) = t₀ - 1 / 2 by ring]
  have h2 : |t₀ - (1 - t₀)| = 2 * |t₀ - 1 / 2| := by
    rw [show t₀ - (1 - t₀) = 2 * (t₀ - 1 / 2) by ring, abs_mul, abs_two]
  rw [h1, h2]
  constructor <;> ring

end TauCeti.IsGeodesicSegment

namespace Metric

/-- Reflection symmetry for interval integrals on $[0, 1]$:
$\int_0^1 g(u)\,du = \int_0^1 g(1 - t)\,dt$. -/
theorem intervalIntegral_comp_one_sub (g : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, g u = ∫ t in (0 : ℝ)..1, g (1 - t) := by
  simp [intervalIntegral.integral_comp_sub_left]

end Metric

/-- Every convex function $g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ is automatically
interval-integrable on $0..1$, with no extra continuity or integrability hypothesis. -/
theorem ConvexOn.intervalIntegrable_Icc_zero_one {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc 0 1) g) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hcont : ContinuousOn g (Ioo 0 1) := by
    simpa only [interior_Icc] using hg.continuousOn_interior
  have haes : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  set M := max (max (g 0) (g 1)) (max (g 0) (g 1) - 2 * g (1 / 2))
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖g t‖ ≤ M := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 htI.2, sub_le_self _ htI.1⟩
    have hupper : g t ≤ max (g 0) (g 1) := by
      have hconv := hg.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (sub_nonneg.2 htI.2) htI.1 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      rw [show (1 - t) * (0 : ℝ) + t * 1 = t by ring] at hconv
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (g 0) (g 1)) (sub_nonneg.2 htI.2)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (g 0) (g 1)) htI.1
      linarith
    have hupper' : g (1 - t) ≤ max (g 0) (g 1) := by
      have hconv := hg.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (sub_nonneg.2 ht'.2) ht'.1 (sub_add_cancel 1 (1 - t))
      simp only [smul_eq_mul] at hconv
      rw [show (1 - (1 - t)) * (0 : ℝ) + (1 - t) * 1 = 1 - t by ring] at hconv
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (g 0) (g 1)) (sub_nonneg.2 ht'.2)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (g 0) (g 1)) ht'.1
      linarith
    have hmid : g (1 / 2) ≤ (g t + g (1 - t)) / 2 := by
      have hconv := hg.2 htI ht' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hconv
      rw [show (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (1 - t) = 1 / 2 by ring] at hconv
      linarith
    have hlower : -(max (g 0) (g 1) - 2 * g (1 / 2)) ≤ g t := by linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_right (max (g 0) (g 1)) (max (g 0) (g 1) - 2 * g (1 / 2))],
      hupper.trans (le_max_left _ _)⟩
  exact IntegrableOn.of_bound (by simp) haes M hbound

namespace Metric

section HermiteHadamard

variable {X : Type*} [PseudoMetricSpace X]

/-- Composition of a geodesically convex function on a geodesically convex set $K$ with a
constant-speed minimizing geodesic segment between endpoints in $K$ is convex on $[0, 1]$. -/
theorem GeodesicallyConvexOn.convexOn_comp {K : Set X} {f : X → ℝ} {γ : ℝ → X} {x y : X}
    (hf : GeodesicallyConvexOn K f) (hK : IsGeodesicallyConvex K)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ K) (hy : y ∈ K) :
    ConvexOn ℝ (Icc 0 1) (f ∘ γ) := by
  refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hmaps : MapsTo γ (Icc 0 1) K :=
    fun s hs ↦ isGeodesicallyConvex_iff.1 hK hγ hx hy s hs
  have hmaps_uv : MapsTo (fun s : ℝ ↦ γ (AffineMap.lineMap u v s)) (Icc (0 : ℝ) 1) K :=
    fun s hs ↦ hmaps ((convex_Icc (0 : ℝ) 1).lineMap_mem hu hv hs)
  have hline : a * u + b * v = AffineMap.lineMap u v b := by
    rw [AffineMap.lineMap_apply_ring']
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    ring
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hseg := hf (hmaps hu) (hmaps hv) (hγ.comp_lineMap hu hv) hmaps_uv hbI
  simp only [Function.comp_apply, smul_eq_mul]
  rw [hline, show a = 1 - b by linarith]
  simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hseg

/-- Along any geodesic segment between points of a geodesically convex set $K$, the composition
$t \mapsto f(\gamma(t))$ of a geodesically convex function $f$ on $K$ is automatically
interval-integrable on $[0, 1]$. -/
theorem GeodesicallyConvexOn.intervalIntegrable_comp {K : Set X} {f : X → ℝ} {γ : ℝ → X}
    {x y : X} (hf : GeodesicallyConvexOn K f) (hK : IsGeodesicallyConvex K)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ K) (hy : y ∈ K) :
    IntervalIntegrable (fun t ↦ f (γ t)) volume 0 1 :=
  (hf.convexOn_comp hK hγ hx hy).intervalIntegrable_Icc_zero_one

/-- **Geodesic Hermite–Hadamard double inequality**: for a geodesically convex function $f$ on a
geodesically convex set $K$ and any constant-speed minimizing geodesic segment $\gamma$ with
endpoints $x, y \in K$,
$f(\gamma(1/2)) \le \int_0^1 f(\gamma(t))\,dt \le \frac{f(\gamma(0)) + f(\gamma(1))}{2}$,
with no extra integrability or continuity assumption on $f$. -/
theorem GeodesicallyConvexOn.hermiteHadamard_bounds {K : Set X} {f : X → ℝ} {γ : ℝ → X}
    {x y : X} (hf : GeodesicallyConvexOn K f) (hK : IsGeodesicallyConvex K)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ K) (hy : y ∈ K) :
    f (γ (1 / 2)) ≤ ∫ t in (0 : ℝ)..1, f (γ t) ∧
      ∫ t in (0 : ℝ)..1, f (γ t) ≤ (f (γ 0) + f (γ 1)) / 2 := by
  have hbounds := TauCeti.hermiteHadamard_bounds_of_intervalIntegrable zero_lt_one
    (hf.convexOn_comp hK hγ hx hy) (hf.intervalIntegrable_comp hK hγ hx hy)
  norm_num at hbounds
  exact hbounds

end HermiteHadamard

/-! ### Curved and Flat Separation Examples -/

section Witnesses

/-- Non-flatness and strict Busemann negative curvature in the hyperbolic plane
$\mathbb{H}^2 = \mathrm{HyperboloidSpace}\ (\mathbb{R}^2)$: the orthogonal unit-spatial points
$x = (\sqrt{2}, (1, 0))$ and $y = (\sqrt{2}, (0, 1))$ with basepoint $z = (1, (0, 0))$ satisfy
$d(m_1, m_2) < d(x, y) / 2$ strictly for the midpoints $m_1 = m(z, x)$ and $m_2 = m(z, y)$. -/
theorem hyperboloidSpace_strict_busemann_witness :
    let z : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.origin
    let x : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
      HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![1, 0]))
    let y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
      HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![0, 1]))
    dist (HyperboloidSpace.midpoint z x) (HyperboloidSpace.midpoint z y) <
      dist x y / 2 := by
  intro z x y
  set v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv₁ : ‖v₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v₁, Fin.sum_univ_two]
  have hv₂ : ‖v₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v₂, Fin.sum_univ_two]
  have hv₁₂ : inner ℝ v₁ v₂ = 0 := by
    rw [PiLp.inner_apply]; simp [v₁, v₂, Fin.sum_univ_two]
  have hdzx : Real.cosh (dist z x) = Real.sqrt 2 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    simp only [x, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization]
    change Real.sqrt (1 + ‖v₁‖ ^ 2) = Real.sqrt 2
    rw [hv₁]; norm_num
  have hdzy : Real.cosh (dist z y) = Real.sqrt 2 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    simp only [y, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization]
    change Real.sqrt (1 + ‖v₂‖ ^ 2) = Real.sqrt 2
    rw [hv₂]; norm_num
  have hdz_eq : dist z x = dist z y :=
    Real.cosh_strictMonoOn.injOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)
      (hdzx.trans hdzy.symm)
  have hdxy : Real.cosh (dist x y) = 2 := by
    rw [HyperboloidSpace.cosh_dist]
    simp only [x, y, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization, TauCeti.lorentzForm_apply]
    change -(inner ℝ v₁ v₂ - Real.sqrt (1 + ‖v₁‖ ^ 2) * Real.sqrt (1 + ‖v₂‖ ^ 2)) = 2
    rw [hv₁₂, hv₁, hv₂]
    norm_num
  have h1 : |dist z x - dist z y| < dist x y := by
    rw [hdz_eq, sub_self, abs_zero]
    by_contra! hle
    have h0 : dist x y = 0 := le_antisymm hle dist_nonneg
    rw [h0, Real.cosh_zero] at hdxy
    norm_num at hdxy
  have h2 : dist x y < dist z x + dist z y := by
    have hsh_sq : Real.sinh (dist z x) ^ 2 = 1 := by
      have hsq : Real.cosh (dist z x) ^ 2 = 2 := by
        rw [hdzx, Real.sq_sqrt (by norm_num)]
      linarith [Real.cosh_sq_sub_sinh_sq (dist z x)]
    have hcosh_sum : Real.cosh (dist z x + dist z y) = 3 := by
      rw [← hdz_eq, Real.cosh_add, ← sq, ← sq, hsh_sq, hdzx, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (Real.cosh_strictMonoOn.lt_iff_lt (mem_Ici.2 dist_nonneg)
      (mem_Ici.2 (add_nonneg dist_nonneg dist_nonneg))).1 (by linarith)
  exact IsBusemannNegCurvatureSpace.dist_midpoint_lt h1 h2
    (isMetricMidpoint_iff.2 ⟨HyperboloidSpace.dist_midpoint_left z x,
      HyperboloidSpace.dist_midpoint_right z x⟩)
    (isMetricMidpoint_iff.2 ⟨HyperboloidSpace.dist_midpoint_left z y,
      HyperboloidSpace.dist_midpoint_right z y⟩)

/-- The hyperbolic plane $\mathbb{H}^2 = \mathrm{HyperboloidSpace}\ (\mathbb{R}^2)$ is not a
flat Busemann space. -/
theorem not_isFlatBusemannSpace_hyperboloidSpace_fin_two :
    ¬ IsFlatBusemannSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) := by
  intro hflat
  set z : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.origin
  set x : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![1, 0]))
  set y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![0, 1]))
  have heq := IsFlatBusemannSpace.dist_midpoint_eq
    (isMetricMidpoint_iff.2 ⟨HyperboloidSpace.dist_midpoint_left z x,
      HyperboloidSpace.dist_midpoint_right z x⟩)
    (isMetricMidpoint_iff.2 ⟨HyperboloidSpace.dist_midpoint_left z y,
      HyperboloidSpace.dist_midpoint_right z y⟩)
  have hlt := hyperboloidSpace_strict_busemann_witness
  linarith

/-- On $\mathbb{H}^2 = \mathrm{HyperboloidSpace}\ (\mathbb{R}^2)$, the squared distance function
$x \mapsto d(x, p)^2$ from any basepoint $p$ is geodesically strictly convex on the whole space. -/
theorem geodesicallyStrictlyConvexOn_dist_sq_hyperboloidSpace
    (p : HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :
    GeodesicallyStrictlyConvexOn (univ : Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))))
      (fun x ↦ dist x p ^ 2) := by
  simpa only [Real.rpow_two] using
    geodesicallyStrictlyConvexOn_dist_rpow p (k := 2) (by norm_num)

/-- Negative non-convexity witness on $\mathbb{H}^2 = \mathrm{HyperboloidSpace}\ (\mathbb{R}^2)$:
the negated squared distance $x \mapsto -d(x, o)^2$ is not geodesically convex on $\mathbb{H}^2$. -/
theorem not_geodesicallyConvexOn_neg_dist_sq_hyperboloidSpace :
    ¬ GeodesicallyConvexOn (univ : Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))))
      (fun x ↦ -(dist x HyperboloidSpace.origin ^ 2)) := by
  intro hconv
  set o : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.origin
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set x : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid (TauCeti.Hyperboloid.parametrization v)
  have hx_ne : x ≠ o := by
    intro h
    have h2 := congrArg (fun p : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ↦
      (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2) h
    simp only [x, o, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization, HyperboloidSpace.val_origin] at h2
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h2
    simp [v] at h0
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o x
  have hle := hconv (mem_univ o) (mem_univ x) hγ (mapsTo_univ γ _) (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hmid : dist (γ (1 / 2)) o = dist o x / 2 := by
    rw [dist_comm, hγ.dist_source_apply ⟨by norm_num, by norm_num⟩]
    ring
  dsimp only at hle
  rw [dist_self, zero_pow two_ne_zero, neg_zero, hmid, dist_comm x o] at hle
  have hpos : 0 < dist o x ^ 2 := sq_pos_of_pos (dist_pos.2 hx_ne.symm)
  linarith

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` does not have Busemann negative curvature. -/
theorem not_isBusemannNegCurvatureSpace_euclideanSpace_fin_two :
    ¬ IsBusemannNegCurvatureSpace (EuclideanSpace ℝ (Fin 2)) := by
  intro hneg
  set z : EuclideanSpace ℝ (Fin 2) := 0
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hzx : dist z x = 1 := by
    rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [x, Fin.sum_univ_two]
  have hzy : dist z y = 1 := by
    rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [y, Fin.sum_univ_two]
  have hxy : dist x y = Real.sqrt 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    simp [x, y, Fin.sum_univ_two]
    norm_num
  have h1 : |dist z x - dist z y| < dist x y := by
    rw [hzx, hzy, sub_self, abs_zero, hxy]
    positivity
  have h2 : dist x y < dist z x + dist z y := by
    rw [hzx, hzy, hxy]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm1 : IsMetricMidpoint z (midpoint ℝ z x) x := isMetricMidpoint_iff.2
    ⟨by simp [dist_left_midpoint, div_eq_inv_mul], by simp [dist_midpoint_right, div_eq_inv_mul]⟩
  have hm2 : IsMetricMidpoint z (midpoint ℝ z y) y := isMetricMidpoint_iff.2
    ⟨by simp [dist_left_midpoint, div_eq_inv_mul], by simp [dist_midpoint_right, div_eq_inv_mul]⟩
  have hlt := hneg.dist_midpoint_lt h1 h2 hm1 hm2
  have heq := IsFlatBusemannSpace.dist_midpoint_eq hm1 hm2
  linarith

/-- On `EuclideanSpace ℝ (Fin 2)`, the squared distance from any point $p$ is geodesically
strictly convex on `Set.univ`. -/
theorem geodesicallyStrictlyConvexOn_dist_sq_euclideanSpace (p : EuclideanSpace ℝ (Fin 2)) :
    GeodesicallyStrictlyConvexOn (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ dist x p ^ 2) := by
  simpa only [Real.rpow_two] using
    geodesicallyStrictlyConvexOn_dist_rpow p (k := 2) (by norm_num)

/-- On $\mathbb{R}$, the function $x \mapsto \sqrt{|x|}$ is geodesically quasiconvex on
`Set.univ`. -/
theorem geodesicallyQuasiConvexOn_sqrt_abs_real :
    GeodesicallyQuasiConvexOn (univ : Set ℝ) (fun x ↦ Real.sqrt |x|) := by
  intro x y γ _ _ hγ _ t ht
  dsimp only
  rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring', show t * (y - x) + x = (1 - t) * x + t * y
    by ring]
  have habs : |(1 - t) * x + t * y| ≤ max |x| |y| := by
    calc |(1 - t) * x + t * y|
        ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
      _ = (1 - t) * |x| + t * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * max |x| |y| + t * max |x| |y| := by
          linarith [mul_le_mul_of_nonneg_left (le_max_left |x| |y|) (sub_nonneg.2 ht.2),
            mul_le_mul_of_nonneg_left (le_max_right |x| |y|) ht.1]
      _ = max |x| |y| := by ring
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h] at habs
    exact (Real.sqrt_le_sqrt habs).trans (le_max_right _ _)
  · rw [max_eq_left h] at habs
    exact (Real.sqrt_le_sqrt habs).trans (le_max_left _ _)

/-- On $\mathbb{R}$, the function $x \mapsto \sqrt{|x|}$ is not geodesically convex on
`Set.univ`. -/
theorem not_geodesicallyConvexOn_sqrt_abs_real :
    ¬ GeodesicallyConvexOn (univ : Set ℝ) (fun x ↦ Real.sqrt |x|) := by
  intro hconv
  have h := hconv (mem_univ (0 : ℝ)) (mem_univ (4 : ℝ))
    (TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 4) (mapsTo_univ _ _) (t := 1 / 4)
    ⟨by norm_num, by norm_num⟩
  dsimp only at h
  rw [AffineMap.lineMap_apply_ring'] at h
  rw [show (1 / 4 : ℝ) * (4 - 0) + 0 = 1 by ring,
    show |(1 : ℝ)| = 1 by norm_num, Real.sqrt_one,
    show |(0 : ℝ)| = 0 by norm_num, Real.sqrt_zero,
    show |(4 : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h
  norm_num at h

end Witnesses

end Metric
