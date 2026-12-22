module

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Rips Slim Geodesic Triangles, Tripod Thin Geodesic Triangles, and Bridson–Haefliger Equivalence

This module develops Rips $\delta$-slim and tripod $\delta$-thin geodesic triangles and spaces in
pseudometric and geodesic spaces, establishes arclength point-selection and distance formulas along
geodesic segments, proves the quantitative Bridson–Haefliger comparisons between Gromov
$\delta$-hyperbolicity, tripod $\delta$-thinness, and Rips $\delta$-slimness with sharp constants,
derives the equivalence of Gromov, thin-triangle, and Rips hyperbolicity on geodesic spaces, and
exhibits nontrivial positive and negative geodesic witnesses on $\mathbb{R}$ and the Euclidean plane
$\mathbb{R}^2$.

## Main declarations

- `Metric.IsSlimGeodesicTriangle`, `Metric.isSlimGeodesicTriangle_def`,
  `Metric.isSlimGeodesicTriangle_iff`, `Metric.IsSlimGeodesicTriangle.nonneg`,
  `Metric.IsSlimGeodesicTriangle.mono`, `Metric.IsSlimGeodesicTriangle.perm_yz`,
  `Metric.IsSlimGeodesicTriangle.perm_xy`, `Metric.IsSlimGeodesicTriangle.rot`:
  Rips $\delta$-slim geodesic triangles, monotonicity in $\delta$, and side-permutation symmetries.
- `Metric.IsRipsHyperbolic`, `Metric.isRipsHyperbolic_def`, `Metric.isRipsHyperbolic_iff`,
  `Metric.IsRipsHyperbolic.nonneg`, `Metric.IsRipsHyperbolic.mono`:
  Rips $\delta$-hyperbolic pseudometric spaces where all geodesic triangles are $\delta$-slim.
- `Metric.IsThinGeodesicTriangle`, `Metric.isThinGeodesicTriangle_def`,
  `Metric.isThinGeodesicTriangle_iff`, `Metric.IsThinGeodesicTriangle.nonneg`,
  `Metric.IsThinGeodesicTriangle.mono`:
  tripod $\delta$-thin geodesic triangles controlled up to the Gromov products at all three
  vertices.
- `Metric.IsThinHyperbolic`, `Metric.isThinHyperbolic_def`, `Metric.isThinHyperbolic_iff`,
  `Metric.IsThinHyperbolic.nonneg`, `Metric.IsThinHyperbolic.mono`:
  tripod $\delta$-thin pseudometric spaces where all geodesic triangles are $\delta$-thin.
- `Metric.dist_geodesicSegment_eq_abs_sub_source`,
  `Metric.dist_geodesicSegment_eq_abs_sub_target`,
  `Metric.geodesicSegment_source_param_spec`, `Metric.exists_mem_Icc_dist_source_eq`,
  `Metric.geodesicSegment_target_param_spec`, `Metric.exists_mem_Icc_dist_target_eq`:
  arclength distance identities and explicit point-at-distance parameterizations along geodesic
  segments from either endpoint.
- `Metric.IsDeltaHyperbolic.isThinGeodesicTriangle`, `Metric.IsDeltaHyperbolic.isThinHyperbolic`,
  `Metric.IsThinGeodesicTriangle.isSlimGeodesicTriangle`,
  `Metric.IsThinHyperbolic.isRipsHyperbolic`,
  `Metric.IsSlimGeodesicTriangle.isThinGeodesicTriangle`,
  `Metric.IsRipsHyperbolic.isThinHyperbolic`,
  `Metric.IsThinHyperbolic.isDeltaHyperbolic`, `Metric.IsRipsHyperbolic.isDeltaHyperbolic`:
  quantitative Bridson–Haefliger implications between Gromov $\delta$-hyperbolicity, $4\delta$- and
  $\delta$-thinness, and $\delta$-slimness.
- `Metric.gromovHyperbolic_tfae`, `Metric.isGromovHyperbolicSpace_iff_exists_isThinHyperbolic`,
  `Metric.isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic`,
  `Metric.isThinHyperbolic_real_zero`, `Metric.isRipsHyperbolic_real_zero`,
  `Metric.not_isThinHyperbolic_euclidean_fin_two`,
  `Metric.not_isRipsHyperbolic_euclidean_fin_two`:
  equivalence of Gromov, thin-triangle, and Rips hyperbolicity on geodesic spaces, together with
  nontrivial positive and negative geodesic witnesses on $\mathbb{R}$ and $\mathbb{R}^2$.

## Source correspondence

-
  `Metric.IsSlimGeodesicTriangle`, `Metric.IsRipsHyperbolic`, `Metric.IsThinGeodesicTriangle`,
  `Metric.IsThinHyperbolic`, `Metric.gromovHyperbolic_tfae`.
-
  `Metric.IsSlimGeodesicTriangle`, `Metric.isSlimGeodesicTriangle_def`,
  `Metric.isSlimGeodesicTriangle_iff`, `Metric.IsSlimGeodesicTriangle.nonneg`,
  `Metric.IsSlimGeodesicTriangle.mono`, `Metric.IsSlimGeodesicTriangle.perm_yz`,
  `Metric.IsSlimGeodesicTriangle.perm_xy`, `Metric.IsSlimGeodesicTriangle.rot`,
  `Metric.IsRipsHyperbolic`, `Metric.isRipsHyperbolic_def`, `Metric.isRipsHyperbolic_iff`,
  `Metric.IsRipsHyperbolic.nonneg`, `Metric.IsRipsHyperbolic.mono`,
  `Metric.IsThinGeodesicTriangle`, `Metric.isThinGeodesicTriangle_def`,
  `Metric.isThinGeodesicTriangle_iff`, `Metric.IsThinGeodesicTriangle.nonneg`,
  `Metric.IsThinGeodesicTriangle.mono`, `Metric.IsThinHyperbolic`,
  `Metric.isThinHyperbolic_def`, `Metric.isThinHyperbolic_iff`,
  `Metric.IsThinHyperbolic.nonneg`, `Metric.IsThinHyperbolic.mono`.
-
  `Metric.dist_geodesicSegment_eq_abs_sub_source`,
  `Metric.dist_geodesicSegment_eq_abs_sub_target`,
  `Metric.geodesicSegment_source_param_spec`, `Metric.exists_mem_Icc_dist_source_eq`,
  `Metric.geodesicSegment_target_param_spec`, `Metric.exists_mem_Icc_dist_target_eq`,
  `Metric.IsDeltaHyperbolic.isThinGeodesicTriangle`, `Metric.IsDeltaHyperbolic.isThinHyperbolic`,
  `Metric.IsThinGeodesicTriangle.isSlimGeodesicTriangle`,
  `Metric.IsThinHyperbolic.isRipsHyperbolic`,
  `Metric.IsSlimGeodesicTriangle.isThinGeodesicTriangle`,
  `Metric.IsRipsHyperbolic.isThinHyperbolic`,
  `Metric.IsThinHyperbolic.isDeltaHyperbolic`, `Metric.IsRipsHyperbolic.isDeltaHyperbolic`.
-
  `Metric.gromovHyperbolic_tfae`, `Metric.isGromovHyperbolicSpace_iff_exists_isThinHyperbolic`,
  `Metric.isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic`,
  `Metric.isThinHyperbolic_real_zero`, `Metric.isRipsHyperbolic_real_zero`,
  `Metric.not_isThinHyperbolic_euclidean_fin_two`,
  `Metric.not_isRipsHyperbolic_euclidean_fin_two`.
-/

@[expose] public section

namespace Metric

open TauCeti Set

section Defs

/-- Three curves $\gamma_{xy}, \gamma_{yz}, \gamma_{xz} : \mathbb{R} \to X$ in a pseudometric space
$X$ form a *Rips $\delta$-slim geodesic triangle* (read on the parameter interval $[0, 1]$) if
$\delta \ge 0$ and every point on any one of the three sides lies within distance $\delta$ of the
union of the other two sides over $[0, 1]$. -/
def IsSlimGeodesicTriangle {X : Type*} [PseudoMetricSpace X] (δ : ℝ)
    (γxy γyz γxz : ℝ → X) : Prop :=
  0 ≤ δ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxz '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxy t) q ≤ δ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxy '' Icc 0 1 ∪ γxz '' Icc 0 1, dist (γyz t) q ≤ δ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxy '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxz t) q ≤ δ)

/-- Explicit equational unfolding of `Metric.IsSlimGeodesicTriangle`. -/
lemma isSlimGeodesicTriangle_def {X : Type*} [PseudoMetricSpace X] (δ : ℝ)
    (γxy γyz γxz : ℝ → X) :
    IsSlimGeodesicTriangle δ γxy γyz γxz =
      (0 ≤ δ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxz '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxy t) q ≤ δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxy '' Icc 0 1 ∪ γxz '' Icc 0 1, dist (γyz t) q ≤ δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxy '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxz t) q ≤ δ)) :=
  rfl

/-- Logical characterization of `Metric.IsSlimGeodesicTriangle` by nonnegativity of $\delta$ and
$\delta$-containment of each side in the $\delta$-neighborhood of the union of the other two sides.
-/
@[simp, grind =]
lemma isSlimGeodesicTriangle_iff {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {γxy γyz γxz : ℝ → X} :
    IsSlimGeodesicTriangle δ γxy γyz γxz ↔
      0 ≤ δ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxz '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxy t) q ≤ δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxy '' Icc 0 1 ∪ γxz '' Icc 0 1, dist (γyz t) q ≤ δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ γxy '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxz t) q ≤ δ) :=
  Iff.rfl

/-- If $(\gamma_{xy}, \gamma_{yz}, \gamma_{xz})$ is a $\delta$-slim triangle, then $\delta \ge 0$.
-/
lemma IsSlimGeodesicTriangle.nonneg {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {γxy γyz γxz : ℝ → X} (h : IsSlimGeodesicTriangle δ γxy γyz γxz) : 0 ≤ δ :=
  h.1

/-- Monotonicity of `Metric.IsSlimGeodesicTriangle` in the slimness constant $\delta$. -/
lemma IsSlimGeodesicTriangle.mono {X : Type*} [PseudoMetricSpace X] {δ₁ δ₂ : ℝ}
    {γxy γyz γxz : ℝ → X} (hδ : δ₁ ≤ δ₂) (h : IsSlimGeodesicTriangle δ₁ γxy γyz γxz) :
    IsSlimGeodesicTriangle δ₂ γxy γyz γxz :=
  ⟨h.nonneg.trans hδ,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.1 t ht; ⟨q, hq, hd.trans hδ⟩,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.2.1 t ht; ⟨q, hq, hd.trans hδ⟩,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.2.2 t ht; ⟨q, hq, hd.trans hδ⟩⟩

/-- Swapping the second and third sides preserves `Metric.IsSlimGeodesicTriangle`. -/
lemma IsSlimGeodesicTriangle.perm_yz {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {γxy γyz γxz : ℝ → X} (h : IsSlimGeodesicTriangle δ γxy γyz γxz) :
    IsSlimGeodesicTriangle δ γxy γxz γyz :=
  ⟨h.nonneg,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.1 t ht; ⟨q, hq.symm, hd⟩,
    h.2.2.2,
    h.2.2.1⟩

/-- Swapping the first and second sides preserves `Metric.IsSlimGeodesicTriangle`. -/
lemma IsSlimGeodesicTriangle.perm_xy {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {γxy γyz γxz : ℝ → X} (h : IsSlimGeodesicTriangle δ γxy γyz γxz) :
    IsSlimGeodesicTriangle δ γyz γxy γxz :=
  ⟨h.nonneg,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.2.1 t ht; ⟨q, hq.symm, hd⟩,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.1 t ht; ⟨q, hq.symm, hd⟩,
    fun t ht ↦ let ⟨q, hq, hd⟩ := h.2.2.2 t ht; ⟨q, hq.symm, hd⟩⟩

/-- Cyclic permutation of the three sides preserves `Metric.IsSlimGeodesicTriangle`. -/
lemma IsSlimGeodesicTriangle.rot {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {γxy γyz γxz : ℝ → X} (h : IsSlimGeodesicTriangle δ γxy γyz γxz) :
    IsSlimGeodesicTriangle δ γyz γxz γxy :=
  h.perm_xy.perm_yz

/-- A pseudometric space $X$ is *Rips $\delta$-hyperbolic* if $\delta \ge 0$ and every geodesic
triangle in $X$ is $\delta$-slim. -/
def IsRipsHyperbolic (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
    IsGeodesicSegment γxy x y → IsGeodesicSegment γyz y z → IsGeodesicSegment γxz x z →
    IsSlimGeodesicTriangle δ γxy γyz γxz

/-- Explicit equational unfolding of `Metric.IsRipsHyperbolic`. -/
lemma isRipsHyperbolic_def (X : Type*) [PseudoMetricSpace X] (δ : ℝ) :
    IsRipsHyperbolic X δ =
      (0 ≤ δ ∧ ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
        IsGeodesicSegment γxy x y → IsGeodesicSegment γyz y z → IsGeodesicSegment γxz x z →
        IsSlimGeodesicTriangle δ γxy γyz γxz) :=
  rfl

/-- Logical characterization of `Metric.IsRipsHyperbolic` by nonnegativity of $\delta$ and
$\delta$-slimness of all geodesic triangles. -/
@[simp, grind =]
lemma isRipsHyperbolic_iff {X : Type*} [PseudoMetricSpace X] {δ : ℝ} :
    IsRipsHyperbolic X δ ↔
      0 ≤ δ ∧ ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
        IsGeodesicSegment γxy x y → IsGeodesicSegment γyz y z → IsGeodesicSegment γxz x z →
        IsSlimGeodesicTriangle δ γxy γyz γxz :=
  Iff.rfl

/-- If $X$ is Rips $\delta$-hyperbolic, then $\delta \ge 0$. -/
lemma IsRipsHyperbolic.nonneg {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsRipsHyperbolic X δ) : 0 ≤ δ :=
  h.1

/-- Monotonicity of `Metric.IsRipsHyperbolic` in the slimness constant $\delta$. -/
lemma IsRipsHyperbolic.mono {X : Type*} [PseudoMetricSpace X] {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (h : IsRipsHyperbolic X δ₁) : IsRipsHyperbolic X δ₂ :=
  ⟨h.nonneg.trans hδ, fun x y z γxy γyz γxz hxy hyz hxz ↦
    (h.2 x y z γxy γyz γxz hxy hyz hxz).mono hδ⟩

/-- Three curves $\gamma_{xy}, \gamma_{yz}, \gamma_{xz} : \mathbb{R} \to X$ with vertices
$x, y, z \in X$ form a *tripod $\delta$-thin geodesic triangle* (read on $[0, 1]$) if $\delta \ge 0$
and at each vertex $v \in \{x, y, z\}$, any two points on the two sides meeting at $v$ that lie at
equal distance at most the corresponding Gromov product from $v$ are at distance at most $\delta$
from each other. -/
def IsThinGeodesicTriangle {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (x y z : X)
    (γxy γyz γxz : ℝ → X) : Prop :=
  0 ≤ δ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist x (γxy s) = dist x (γxz t) → dist x (γxy s) ≤ gromovProduct x y z →
      dist (γxy s) (γxz t) ≤ δ) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist y (γxy s) = dist y (γyz t) → dist y (γxy s) ≤ gromovProduct y x z →
      dist (γxy s) (γyz t) ≤ δ) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist z (γxz s) = dist z (γyz t) → dist z (γxz s) ≤ gromovProduct z x y →
      dist (γxz s) (γyz t) ≤ δ)

/-- Explicit equational unfolding of `Metric.IsThinGeodesicTriangle`. -/
lemma isThinGeodesicTriangle_def {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (x y z : X)
    (γxy γyz γxz : ℝ → X) :
    IsThinGeodesicTriangle δ x y z γxy γyz γxz =
      (0 ≤ δ ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist x (γxy s) = dist x (γxz t) → dist x (γxy s) ≤ gromovProduct x y z →
          dist (γxy s) (γxz t) ≤ δ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist y (γxy s) = dist y (γyz t) → dist y (γxy s) ≤ gromovProduct y x z →
          dist (γxy s) (γyz t) ≤ δ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist z (γxz s) = dist z (γyz t) → dist z (γxz s) ≤ gromovProduct z x y →
          dist (γxz s) (γyz t) ≤ δ)) :=
  rfl

/-- Logical characterization of `Metric.IsThinGeodesicTriangle` by nonnegativity of $\delta$ and
the three vertex tripod-comparison bounds. -/
@[simp, grind =]
lemma isThinGeodesicTriangle_iff {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {x y z : X}
    {γxy γyz γxz : ℝ → X} :
    IsThinGeodesicTriangle δ x y z γxy γyz γxz ↔
      0 ≤ δ ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist x (γxy s) = dist x (γxz t) → dist x (γxy s) ≤ gromovProduct x y z →
          dist (γxy s) (γxz t) ≤ δ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist y (γxy s) = dist y (γyz t) → dist y (γxy s) ≤ gromovProduct y x z →
          dist (γxy s) (γyz t) ≤ δ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist z (γxz s) = dist z (γyz t) → dist z (γxz s) ≤ gromovProduct z x y →
          dist (γxz s) (γyz t) ≤ δ) :=
  Iff.rfl

/-- If $(\gamma_{xy}, \gamma_{yz}, \gamma_{xz})$ is a $\delta$-thin triangle with vertices
$x, y, z$, then $\delta \ge 0$. -/
lemma IsThinGeodesicTriangle.nonneg {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {x y z : X}
    {γxy γyz γxz : ℝ → X} (h : IsThinGeodesicTriangle δ x y z γxy γyz γxz) : 0 ≤ δ :=
  h.1

/-- Monotonicity of `Metric.IsThinGeodesicTriangle` in the thinness constant $\delta$. -/
lemma IsThinGeodesicTriangle.mono {X : Type*} [PseudoMetricSpace X] {δ₁ δ₂ : ℝ} {x y z : X}
    {γxy γyz γxz : ℝ → X} (hδ : δ₁ ≤ δ₂) (h : IsThinGeodesicTriangle δ₁ x y z γxy γyz γxz) :
    IsThinGeodesicTriangle δ₂ x y z γxy γyz γxz :=
  ⟨h.nonneg.trans hδ,
    fun s hs t ht heq hle ↦ (h.2.1 s hs t ht heq hle).trans hδ,
    fun s hs t ht heq hle ↦ (h.2.2.1 s hs t ht heq hle).trans hδ,
    fun s hs t ht heq hle ↦ (h.2.2.2 s hs t ht heq hle).trans hδ⟩

/-- A pseudometric space $X$ is *$\delta$-thin hyperbolic* if $\delta \ge 0$ and every geodesic
triangle in $X$ is tripod $\delta$-thin. -/
def IsThinHyperbolic (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
    IsGeodesicSegment γxy x y → IsGeodesicSegment γyz y z → IsGeodesicSegment γxz x z →
    IsThinGeodesicTriangle δ x y z γxy γyz γxz

/-- Explicit equational unfolding of `Metric.IsThinHyperbolic`. -/
lemma isThinHyperbolic_def (X : Type*) [PseudoMetricSpace X] (δ : ℝ) :
    IsThinHyperbolic X δ =
      (0 ≤ δ ∧ ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
        IsGeodesicSegment γxy x y → IsGeodesicSegment γyz y z → IsGeodesicSegment γxz x z →
        IsThinGeodesicTriangle δ x y z γxy γyz γxz) :=
  rfl

/-- Logical characterization of `Metric.IsThinHyperbolic` by nonnegativity of $\delta$ and
$\delta$-thinness of all geodesic triangles. -/
@[simp, grind =]
lemma isThinHyperbolic_iff {X : Type*} [PseudoMetricSpace X] {δ : ℝ} :
    IsThinHyperbolic X δ ↔
      0 ≤ δ ∧ ∀ (x y z : X) (γxy γyz γxz : ℝ → X),
        IsGeodesicSegment γxy x y → IsGeodesicSegment γyz y z → IsGeodesicSegment γxz x z →
        IsThinGeodesicTriangle δ x y z γxy γyz γxz :=
  Iff.rfl

/-- If $X$ is $\delta$-thin hyperbolic, then $\delta \ge 0$. -/
lemma IsThinHyperbolic.nonneg {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsThinHyperbolic X δ) : 0 ≤ δ :=
  h.1

/-- Monotonicity of `Metric.IsThinHyperbolic` in the thinness constant $\delta$. -/
lemma IsThinHyperbolic.mono {X : Type*} [PseudoMetricSpace X] {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (h : IsThinHyperbolic X δ₁) : IsThinHyperbolic X δ₂ :=
  ⟨h.nonneg.trans hδ, fun x y z γxy γyz γxz hxy hyz hxz ↦
    (h.2 x y z γxy γyz γxz hxy hyz hxz).mono hδ⟩

end Defs

section GeodesicSegmentHelpers

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}

/-- Along a geodesic segment $\gamma$ from $x$ to $y$, the distance between $\gamma(s)$ and
$\gamma(t)$ for $s, t \in [0, 1]$ equals $|d(x, \gamma(s)) - d(x, \gamma(t))|$. -/
theorem dist_geodesicSegment_eq_abs_sub_source (h : IsGeodesicSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (γ t) = |dist x (γ s) - dist x (γ t)| := by
  rw [h.dist_eq s hs t ht, h.dist_source_apply hs, h.dist_source_apply ht, ← sub_mul,
    abs_mul, abs_of_nonneg dist_nonneg]

/-- Along a geodesic segment $\gamma$ from $x$ to $y$, the distance between $\gamma(s)$ and
$\gamma(t)$ for $s, t \in [0, 1]$ equals $|d(y, \gamma(s)) - d(y, \gamma(t))|$. -/
theorem dist_geodesicSegment_eq_abs_sub_target (h : IsGeodesicSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (γ t) = |dist y (γ s) - dist y (γ t)| := by
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  simpa only [sub_sub_cancel] using dist_geodesicSegment_eq_abs_sub_source h.reverse hs' ht'

/-- Explicit parameter specification from the source endpoint: for a geodesic segment $\gamma$ from
$x$ to $y$ and $u \in [0, d(x, y)]$, the parameter $t = 0$ (if $d(x, y) = 0$) or
$t = u / d(x, y)$ (otherwise) lies in $[0, 1]$ and satisfies $d(x, \gamma(t)) = u$ and
$d(\gamma(t), y) = d(x, y) - u$. -/
theorem geodesicSegment_source_param_spec (h : IsGeodesicSegment γ x y) {u : ℝ}
    (hu : u ∈ Icc 0 (dist x y)) :
    let t := if dist x y = 0 then (0 : ℝ) else u / dist x y
    t ∈ Icc (0 : ℝ) 1 ∧ dist x (γ t) = u ∧ dist (γ t) y = dist x y - u := by
  dsimp only
  split_ifs with hxy
  · have hu0 : u = 0 := le_antisymm (hxy ▸ hu.2) hu.1
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_, ?_⟩
    · rw [h.source, dist_self, hu0]
    · rw [h.source, hxy, hu0, sub_zero]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have ht : u / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).mpr hu.2⟩
    refine ⟨ht, ?_, ?_⟩
    · rw [h.dist_source_apply ht, div_mul_cancel₀ _ hxy]
    · rw [h.dist_apply_target ht]
      field_simp [hxy]

/-- On any geodesic segment $\gamma$ from $x$ to $y$, every prescribed distance
$u \in [0, d(x, y)]$ from $x$ is realized at some $t \in [0, 1]$, simultaneously satisfying
$d(\gamma(t), y) = d(x, y) - u$. -/
theorem exists_mem_Icc_dist_source_eq (h : IsGeodesicSegment γ x y) {u : ℝ}
    (hu : u ∈ Icc 0 (dist x y)) :
    ∃ t ∈ Icc (0 : ℝ) 1, dist x (γ t) = u ∧ dist (γ t) y = dist x y - u := by
  have hp := geodesicSegment_source_param_spec h hu
  exact ⟨_, hp.1, hp.2.1, hp.2.2⟩

/-- Explicit parameter specification from the target endpoint: for a geodesic segment $\gamma$ from
$x$ to $y$ and $v \in [0, d(x, y)]$, the parameter $t = 1$ (if $d(x, y) = 0$) or
$t = 1 - v / d(x, y)$ (otherwise) lies in $[0, 1]$ and satisfies $d(y, \gamma(t)) = v$ and
$d(\gamma(t), x) = d(x, y) - v$. -/
theorem geodesicSegment_target_param_spec (h : IsGeodesicSegment γ x y) {v : ℝ}
    (hv : v ∈ Icc 0 (dist x y)) :
    let t := if dist x y = 0 then (1 : ℝ) else 1 - v / dist x y
    t ∈ Icc (0 : ℝ) 1 ∧ dist y (γ t) = v ∧ dist (γ t) x = dist x y - v := by
  dsimp only
  split_ifs with hxy
  · have hv0 : v = 0 := le_antisymm (hxy ▸ hv.2) hv.1
    refine ⟨right_mem_Icc.mpr zero_le_one, ?_, ?_⟩
    · rw [h.target, dist_self, hv0]
    · rw [h.target, dist_comm, hxy, hv0, sub_zero]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hdiv : v / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv.1 hpos.le, (div_le_one hpos).mpr hv.2⟩
    have ht : 1 - v / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hdiv.2, sub_le_self _ hdiv.1⟩
    refine ⟨ht, ?_, ?_⟩
    · rw [dist_comm, h.dist_apply_target ht, sub_sub_cancel, div_mul_cancel₀ _ hxy]
    · rw [dist_comm, h.dist_source_apply ht]
      field_simp [hxy]

/-- On any geodesic segment $\gamma$ from $x$ to $y$, every prescribed distance
$v \in [0, d(x, y)]$ from $y$ is realized at some $t \in [0, 1]$, simultaneously satisfying
$d(\gamma(t), x) = d(x, y) - v$. -/
theorem exists_mem_Icc_dist_target_eq (h : IsGeodesicSegment γ x y) {v : ℝ}
    (hv : v ∈ Icc 0 (dist x y)) :
    ∃ t ∈ Icc (0 : ℝ) 1, dist y (γ t) = v ∧ dist (γ t) x = dist x y - v := by
  have hp := geodesicSegment_target_param_spec h hv
  exact ⟨_, hp.1, hp.2.1, hp.2.2⟩

end GeodesicSegmentHelpers

section Comparisons

private lemma thin_corner_of_isDeltaHyperbolic {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) {x y z : X} {γxy γxz : ℝ → X}
    (hxy : IsGeodesicSegment γxy x y) (hxz : IsGeodesicSegment γxz x z)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : dist x (γxy s) = dist x (γxz t))
    (hle : dist x (γxy s) ≤ gromovProduct x y z) :
    dist (γxy s) (γxz t) ≤ 4 * δ := by
  set p := γxy s
  set q := γxz t
  set u := dist x p
  have hp_sum : dist x p + dist p y = dist x y := by
    rw [hxy.dist_source_apply hs, hxy.dist_apply_target hs]
    ring
  have hq_sum : dist x q + dist q z = dist x z := by
    rw [hxz.dist_source_apply ht, hxz.dist_apply_target ht]
    ring
  have hgp_py : gromovProduct x p y = u := by
    rw [gromovProduct_eq]
    linarith
  have hgp_zq : gromovProduct x z q = u := by
    rw [gromovProduct_eq, dist_comm z q]
    linarith [heq]
  have h1 := hX.gromovProduct_ge x y z q
  have hmin1 : u ≤ min (gromovProduct x y z) (gromovProduct x z q) :=
    le_min hle (by rw [hgp_zq])
  have hxyq : u - δ ≤ gromovProduct x y q := by linarith
  have h2 := hX.gromovProduct_ge x p y q
  have hmin2 : u - δ ≤ min (gromovProduct x p y) (gromovProduct x y q) :=
    le_min (by linarith [hX.nonneg, hgp_py]) hxyq
  have hxpq : u - 2 * δ ≤ gromovProduct x p q := by linarith
  rw [gromovProduct_eq] at hxpq
  linarith [heq]

/-- In a Gromov $\delta$-hyperbolic pseudometric space, every geodesic triangle with vertices
$x, y, z$ is $(4\delta)$-thin. -/
theorem IsDeltaHyperbolic.isThinGeodesicTriangle {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) {x y z : X} {γxy γyz γxz : ℝ → X}
    (hxy : IsGeodesicSegment γxy x y) (hyz : IsGeodesicSegment γyz y z)
    (hxz : IsGeodesicSegment γxz x z) :
    IsThinGeodesicTriangle (4 * δ) x y z γxy γyz γxz := by
  refine ⟨by linarith [hX.nonneg], ?_, ?_, ?_⟩
  · intro s hs t ht heq hle
    exact thin_corner_of_isDeltaHyperbolic hX hxy hxz hs ht heq hle
  · intro s hs t ht heq hle
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    simpa only [sub_sub_cancel] using
      thin_corner_of_isDeltaHyperbolic hX hxy.reverse hyz hs' ht
        (by simpa only [sub_sub_cancel] using heq) (by simpa only [sub_sub_cancel] using hle)
  · intro s hs t ht heq hle
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    simpa only [sub_sub_cancel] using
      thin_corner_of_isDeltaHyperbolic hX hxz.reverse hyz.reverse hs' ht'
        (by simpa only [sub_sub_cancel] using heq) (by simpa only [sub_sub_cancel] using hle)

/-- Every Gromov $\delta$-hyperbolic pseudometric space is $(4\delta)$-thin hyperbolic. -/
theorem IsDeltaHyperbolic.isThinHyperbolic {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) : IsThinHyperbolic X (4 * δ) :=
  ⟨by linarith [hX.nonneg], fun _ _ _ _ _ _ hxy hyz hxz ↦
    hX.isThinGeodesicTriangle hxy hyz hxz⟩

private lemma slim_edge_of_thin_corners {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {x y z : X} {γxy γyz γxz : ℝ → X}
    (hxy : IsGeodesicSegment γxy x y)
    (hyz : IsGeodesicSegment γyz y z)
    (hxz : IsGeodesicSegment γxz x z)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist x (γxy s) = dist x (γxz t) → dist x (γxy s) ≤ gromovProduct x y z →
      dist (γxy s) (γxz t) ≤ δ)
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist y (γxy s) = dist y (γyz t) → dist y (γxy s) ≤ gromovProduct y x z →
      dist (γxy s) (γyz t) ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ γxz '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxy t) q ≤ δ := by
  have hsum : dist x (γxy t) + dist y (γxy t) = dist x y := by
    rw [dist_comm y (γxy t), hxy.dist_source_apply ht, hxy.dist_apply_target ht]
    ring
  have hgp_sum : gromovProduct x y z + gromovProduct y x z = dist x y :=
    gromovProduct_add_gromovProduct₁₂ x y z
  rcases le_or_gt (dist x (γxy t)) (gromovProduct x y z) with hle | hgt
  · have hu : dist x (γxy t) ∈ Icc 0 (dist x z) :=
      ⟨dist_nonneg, hle.trans (gromovProduct_le_dist_right x y z)⟩
    obtain ⟨r, hr, hdist_r, _⟩ := exists_mem_Icc_dist_source_eq hxz hu
    exact ⟨γxz r, Or.inl ⟨r, hr, rfl⟩, hx t ht r hr hdist_r.symm hle⟩
  · have hyle : dist y (γxy t) ≤ gromovProduct y x z := by linarith
    have hv : dist y (γxy t) ∈ Icc 0 (dist y z) :=
      ⟨dist_nonneg, hyle.trans (gromovProduct_le_dist_right y x z)⟩
    obtain ⟨r, hr, hdist_r, _⟩ := exists_mem_Icc_dist_source_eq hyz hv
    exact ⟨γyz r, Or.inr ⟨r, hr, rfl⟩, hy t ht r hr hdist_r.symm hyle⟩

/-- Every $\delta$-thin geodesic triangle is $\delta$-slim, with no loss in the constant $\delta$.
-/
theorem IsThinGeodesicTriangle.isSlimGeodesicTriangle {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {x y z : X} {γxy γyz γxz : ℝ → X}
    (hxy : IsGeodesicSegment γxy x y) (hyz : IsGeodesicSegment γyz y z)
    (hxz : IsGeodesicSegment γxz x z)
    (hthin : IsThinGeodesicTriangle δ x y z γxy γyz γxz) :
    IsSlimGeodesicTriangle δ γxy γyz γxz := by
  refine ⟨hthin.nonneg, ?_, ?_, ?_⟩
  · intro t ht
    exact slim_edge_of_thin_corners hxy hyz hxz hthin.2.1 hthin.2.2.1 ht
  · intro t ht
    have hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
        dist y (γyz s) = dist y (γxy (1 - r)) →
        dist y (γyz s) ≤ gromovProduct y z x → dist (γyz s) (γxy (1 - r)) ≤ δ := by
      intro s hs r hr heq hle
      have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
      rw [dist_comm]
      exact hthin.2.2.1 (1 - r) hr' s hs heq.symm
        (by rw [← heq, gromovProduct_comm y x z]; exact hle)
    have hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
        dist z (γyz s) = dist z (γxz (1 - r)) →
        dist z (γyz s) ≤ gromovProduct z y x → dist (γyz s) (γxz (1 - r)) ≤ δ := by
      intro s hs r hr heq hle
      have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
      rw [dist_comm]
      exact hthin.2.2.2 (1 - r) hr' s hs heq.symm
        (by rw [← heq, gromovProduct_comm z x y]; exact hle)
    obtain ⟨q, hq | hq, hd⟩ := slim_edge_of_thin_corners hyz hxz.reverse hxy.reverse hy hz ht
    · rcases hq with ⟨r, hr, rfl⟩
      exact ⟨γxy (1 - r), Or.inl ⟨1 - r, ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩, rfl⟩, hd⟩
    · rcases hq with ⟨r, hr, rfl⟩
      exact ⟨γxz (1 - r), Or.inr ⟨1 - r, ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩, rfl⟩, hd⟩
  · intro t ht
    have hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
        dist x (γxz s) = dist x (γxy r) →
        dist x (γxz s) ≤ gromovProduct x z y → dist (γxz s) (γxy r) ≤ δ := by
      intro s hs r hr heq hle
      rw [dist_comm]
      exact hthin.2.1 r hr s hs heq.symm (by rw [← heq, gromovProduct_comm x y z]; exact hle)
    have hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
        dist z (γxz s) = dist z (γyz (1 - r)) →
        dist z (γxz s) ≤ gromovProduct z x y → dist (γxz s) (γyz (1 - r)) ≤ δ := by
      intro s hs r hr heq hle
      exact hthin.2.2.2 s hs (1 - r) ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩ heq hle
    obtain ⟨q, hq | hq, hd⟩ := slim_edge_of_thin_corners hxz hyz.reverse hxy hx hz ht
    · exact ⟨q, Or.inl hq, hd⟩
    · rcases hq with ⟨r, hr, rfl⟩
      exact ⟨γyz (1 - r), Or.inr ⟨1 - r, ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩, rfl⟩, hd⟩

/-- Every $\delta$-thin hyperbolic pseudometric space is Rips $\delta$-hyperbolic. -/
theorem IsThinHyperbolic.isRipsHyperbolic {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsThinHyperbolic X δ) : IsRipsHyperbolic X δ :=
  ⟨h.nonneg, fun x y z γxy γyz γxz hxy hyz hxz ↦
    (h.2 x y z γxy γyz γxz hxy hyz hxz).isSlimGeodesicTriangle hxy hyz hxz⟩

private lemma infDist_le_iff_exists_mem_geodesicSegment {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y) (p : X) (δ : ℝ) :
    infDist p (γ '' Icc 0 1) ≤ δ ↔ ∃ q ∈ γ '' Icc 0 1, dist p q ≤ δ := by
  constructor
  · intro hle
    obtain ⟨q, hq, heq⟩ :=
      (isCompact_Icc.image_of_continuousOn h.continuousOn).exists_infDist_eq_dist
        ⟨γ 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ p
    exact ⟨q, hq, heq ▸ hle⟩
  · rintro ⟨q, hq, hle⟩
    exact (infDist_le_dist_of_mem hq).trans hle

private lemma thin_corner_of_slim_edge {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {x y z : X} {γxy γyz γxz : ℝ → X}
    (hδ : 0 ≤ δ)
    (hxy : IsGeodesicSegment γxy x y)
    (hyz : IsGeodesicSegment γyz y z)
    (hxz : IsGeodesicSegment γxz x z)
    (hslim_xy : ∀ r ∈ Icc (0 : ℝ) 1,
      ∃ q ∈ γxz '' Icc 0 1 ∪ γyz '' Icc 0 1, dist (γxy r) q ≤ δ)
    {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (heq : dist x (γxy s₀) = dist x (γxz t₀))
    (hle : dist x (γxy s₀) ≤ gromovProduct x y z) :
    dist (γxy s₀) (γxz t₀) ≤ 4 * δ := by
  let Sxz : Set X := γxz '' Icc 0 1
  let Syz : Set X := γyz '' Icc 0 1
  let A : Set ℝ := Icc 0 1 ∩ (fun s ↦ infDist (γxy s) Sxz) ⁻¹' Iic δ
  let B : Set ℝ := Icc 0 1 ∩ (fun s ↦ infDist (γxy s) Syz) ⁻¹' Iic δ
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨h0I, ?_⟩
    change infDist (γxy 0) Sxz ≤ δ
    rw [infDist_le_iff_exists_mem_geodesicSegment hxz]
    refine ⟨γxz 0, ⟨0, h0I, rfl⟩, ?_⟩
    rw [hxy.source, hxz.source, dist_self]
    exact hδ
  by_cases hs₀A : s₀ ∈ A
  · obtain ⟨_, ⟨r, hr, rfl⟩, hq⟩ :=
      (infDist_le_iff_exists_mem_geodesicSegment hxz (γxy s₀) δ).mp hs₀A.2
    have hq_dist : dist (γxz r) (γxz t₀) ≤ δ := by
      rw [dist_geodesicSegment_eq_abs_sub_source hxz hr ht₀, ← heq, abs_le]
      exact ⟨by linarith [dist_triangle x (γxz r) (γxy s₀), dist_comm (γxy s₀) (γxz r)],
        by linarith [dist_triangle x (γxy s₀) (γxz r)]⟩
    linarith [dist_triangle (γxy s₀) (γxz r) (γxz t₀)]
  · have hcov : Icc 0 s₀ ⊆ A ∪ B := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs₀.2⟩
      obtain ⟨q, hq | hq, hdist⟩ := hslim_xy s hsI
      · exact Or.inl ⟨hsI, (infDist_le_iff_exists_mem_geodesicSegment hxz _ _).mpr ⟨q, hq, hdist⟩⟩
      · exact Or.inr ⟨hsI, (infDist_le_iff_exists_mem_geodesicSegment hyz _ _).mpr ⟨q, hq, hdist⟩⟩
    have hA_closed : IsClosed A :=
      ((continuous_infDist_pt Sxz).comp_continuousOn hxy.continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hB_closed : IsClosed B :=
      ((continuous_infDist_pt Syz).comp_continuousOn hxy.continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hinter : (Icc 0 s₀ ∩ (A ∩ B)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc A B
        hA_closed hB_closed hcov hempty with hsubA | hsubB
      · exact hs₀A (hsubA ⟨hs₀.1, le_rfl⟩)
      · exact hempty.subset ⟨⟨le_rfl, hs₀.1⟩, h0A, hsubB ⟨le_rfl, hs₀.1⟩⟩
    obtain ⟨s₁, hs₁_sub, hs₁A, hs₁B⟩ := hinter
    have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := hs₁A.1
    set p₁ := γxy s₁
    set u := dist x (γxy s₀)
    set u₁ := dist x p₁
    have hu₁_le_u : u₁ ≤ u := by
      rw [show u₁ = s₁ * dist x y from hxy.dist_source_apply hs₁I,
        show u = s₀ * dist x y from hxy.dist_source_apply hs₀]
      exact mul_le_mul_of_nonneg_right hs₁_sub.2 dist_nonneg
    obtain ⟨_, ⟨rB, hrB, rfl⟩, hp₁_rB⟩ :=
      (infDist_le_iff_exists_mem_geodesicSegment hyz p₁ δ).mp hs₁B.2
    have hrB_sum : dist y (γyz rB) + dist (γyz rB) z = dist y z := by
      rw [hyz.dist_source_apply hrB, hyz.dist_apply_target hrB]
      ring
    have hp₁_sum : dist x p₁ + dist p₁ y = dist x y := by
      rw [hxy.dist_source_apply hs₁I, hxy.dist_apply_target hs₁I]
      ring
    have htri_y : dist p₁ y - dist y (γyz rB) ≤ δ := by
      linarith [dist_triangle p₁ (γyz rB) y, dist_comm y (γyz rB)]
    have htri_z : dist x z - dist (γyz rB) z ≤ u₁ + δ := by
      linarith [dist_triangle x p₁ (γyz rB), dist_triangle x (γyz rB) z]
    have hgp_le : gromovProduct x y z ≤ u₁ + δ := by
      rw [gromovProduct_eq]
      linarith
    have hu_sub : u - u₁ ≤ δ := by linarith
    obtain ⟨_, ⟨rA, hrA, rfl⟩, hp₁_rA⟩ :=
      (infDist_le_iff_exists_mem_geodesicSegment hxz p₁ δ).mp hs₁A.2
    have hrA_t₀ : dist (γxz rA) (γxz t₀) ≤ 2 * δ := by
      rw [dist_geodesicSegment_eq_abs_sub_source hxz hrA ht₀, ← heq, abs_le]
      exact ⟨by linarith [dist_triangle x (γxz rA) p₁, dist_comm p₁ (γxz rA)],
        by linarith [dist_triangle x p₁ (γxz rA)]⟩
    have hp₀_p₁ : dist (γxy s₀) p₁ = u - u₁ := by
      rw [dist_geodesicSegment_eq_abs_sub_source hxy hs₀ hs₁I, abs_of_nonneg (by linarith)]
    linarith [dist_triangle4 (γxy s₀) p₁ (γxz rA) (γxz t₀)]

private lemma image_reverse_Icc {X : Type*} (γ : ℝ → X) :
    (fun r ↦ γ (1 - r)) '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨1 - r, ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨1 - r, ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩, by ring_nf⟩

/-- Every Rips $\delta$-slim geodesic triangle with vertices $x, y, z$ is tripod $(4\delta)$-thin.
-/
theorem IsSlimGeodesicTriangle.isThinGeodesicTriangle {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {x y z : X} {γxy γyz γxz : ℝ → X}
    (hxy : IsGeodesicSegment γxy x y) (hyz : IsGeodesicSegment γyz y z)
    (hxz : IsGeodesicSegment γxz x z)
    (hslim : IsSlimGeodesicTriangle δ γxy γyz γxz) :
    IsThinGeodesicTriangle (4 * δ) x y z γxy γyz γxz := by
  refine ⟨by linarith [hslim.nonneg], ?_, ?_, ?_⟩
  · intro s hs t ht heq hle
    exact thin_corner_of_slim_edge hslim.nonneg hxy hyz hxz hslim.2.1 hs ht heq hle
  · intro s hs t ht heq hle
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have hslim_yx : ∀ r ∈ Icc (0 : ℝ) 1, ∃ q ∈ γyz '' Icc 0 1 ∪ γxz '' Icc 0 1,
        dist (γxy (1 - r)) q ≤ δ := by
      intro r hr
      rw [union_comm]
      exact hslim.2.1 (1 - r) ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
    simpa only [sub_sub_cancel] using
      thin_corner_of_slim_edge hslim.nonneg hxy.reverse hxz hyz hslim_yx hs' ht
        (by simpa only [sub_sub_cancel] using heq) (by simpa only [sub_sub_cancel] using hle)
  · intro s hs t ht heq hle
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hslim_zx : ∀ r ∈ Icc (0 : ℝ) 1, ∃ q ∈ (fun u ↦ γyz (1 - u)) '' Icc 0 1 ∪
        γxy '' Icc 0 1, dist (γxz (1 - r)) q ≤ δ := by
      intro r hr
      rw [image_reverse_Icc, union_comm]
      exact hslim.2.2.2 (1 - r) ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
    simpa only [sub_sub_cancel] using
      thin_corner_of_slim_edge hslim.nonneg hxz.reverse hxy hyz.reverse hslim_zx hs' ht'
        (by simpa only [sub_sub_cancel] using heq) (by simpa only [sub_sub_cancel] using hle)

/-- Every Rips $\delta$-hyperbolic pseudometric space is $(4\delta)$-thin hyperbolic. -/
theorem IsRipsHyperbolic.isThinHyperbolic {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsRipsHyperbolic X δ) : IsThinHyperbolic X (4 * δ) :=
  ⟨by linarith [h.nonneg], fun x y z γxy γyz γxz hxy hyz hxz ↦
    (h.2 x y z γxy γyz γxz hxy hyz hxz).isThinGeodesicTriangle hxy hyz hxz⟩

/-- Every $\delta$-thin hyperbolic geodesic space is Gromov $\delta$-hyperbolic, with sharp
constant $1$. -/
theorem IsThinHyperbolic.isDeltaHyperbolic {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    {δ : ℝ} (h : IsThinHyperbolic X δ) : IsDeltaHyperbolic X δ := by
  rw [isDeltaHyperbolic_iff]
  refine ⟨h.nonneg, fun w x y z ↦ ?_⟩
  obtain ⟨γwx, hwx⟩ := IsGeodesicSpace.exists_isGeodesicSegment w x
  obtain ⟨γwy, hwy⟩ := IsGeodesicSpace.exists_isGeodesicSegment w y
  obtain ⟨γwz, hwz⟩ := IsGeodesicSpace.exists_isGeodesicSegment w z
  obtain ⟨γxy, hxy⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨γyz, hyz⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  set m := min (gromovProduct w x y) (gromovProduct w y z)
  have hm_nonneg : 0 ≤ m := le_min (gromovProduct_nonneg w x y) (gromovProduct_nonneg w y z)
  have hm_wx : m ∈ Icc 0 (dist w x) :=
    ⟨hm_nonneg, (min_le_left _ _).trans (gromovProduct_le_dist_left w x y)⟩
  have hm_wy : m ∈ Icc 0 (dist w y) :=
    ⟨hm_nonneg, (min_le_left _ _).trans (gromovProduct_le_dist_right w x y)⟩
  have hm_wz : m ∈ Icc 0 (dist w z) :=
    ⟨hm_nonneg, (min_le_right _ _).trans (gromovProduct_le_dist_right w y z)⟩
  obtain ⟨tx, htx, hwx_tx, htx_x⟩ := exists_mem_Icc_dist_source_eq hwx hm_wx
  obtain ⟨ty, hty, hwy_ty, _⟩ := exists_mem_Icc_dist_source_eq hwy hm_wy
  obtain ⟨tz, htz, hwz_tz, htz_z⟩ := exists_mem_Icc_dist_source_eq hwz hm_wz
  have hthin1 := (h.2 w x y γwx γxy γwy hwx hxy hwy).2.1 tx htx ty hty
    (hwx_tx.trans hwy_ty.symm) (hwx_tx ▸ min_le_left _ _)
  have hthin2 := (h.2 w y z γwy γyz γwz hwy hyz hwz).2.1 ty hty tz htz
    (hwy_ty.trans hwz_tz.symm) (hwy_ty ▸ min_le_right _ _)
  have hxz_le : dist x z ≤ (dist w x - m) + 2 * δ + (dist w z - m) := by
    calc dist x z
        ≤ dist x (γwx tx) + dist (γwx tx) (γwy ty) + dist (γwy ty) (γwz tz) + dist (γwz tz) z :=
          by linarith [dist_triangle4 x (γwx tx) (γwy ty) z,
            dist_triangle (γwy ty) (γwz tz) z]
      _ ≤ (dist w x - m) + 2 * δ + (dist w z - m) := by
          rw [dist_comm x (γwx tx), htx_x, htz_z]
          linarith
  rw [gromovProduct_eq]
  linarith

/-- Every Rips $\delta$-hyperbolic geodesic space is Gromov $(4\delta)$-hyperbolic. -/
theorem IsRipsHyperbolic.isDeltaHyperbolic {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    {δ : ℝ} (h : IsRipsHyperbolic X δ) : IsDeltaHyperbolic X (4 * δ) :=
  h.isThinHyperbolic.isDeltaHyperbolic

end Comparisons

section EquivalenceAndWitnesses

/-- In any geodesic space $X$, the following are equivalent:
1. $X$ is a Gromov hyperbolic space (`Metric.IsGromovHyperbolicSpace X`);
2. $X$ is tripod $\delta$-thin hyperbolic (`Metric.IsThinHyperbolic X δ`) for some $\delta$;
3. $X$ is Rips $\delta$-hyperbolic (`Metric.IsRipsHyperbolic X δ`) for some $\delta$. -/
theorem gromovHyperbolic_tfae (X : Type*) [PseudoMetricSpace X] [IsGeodesicSpace X] :
    List.TFAE [
      IsGromovHyperbolicSpace X,
      ∃ δ : ℝ, IsThinHyperbolic X δ,
      ∃ δ : ℝ, IsRipsHyperbolic X δ ] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [isGromovHyperbolicSpace_iff] at h
    obtain ⟨δ, hδ⟩ := h
    exact ⟨4 * δ, hδ.isThinHyperbolic⟩
  tfae_have 2 → 3 := fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ.isRipsHyperbolic⟩
  tfae_have 3 → 1 := fun ⟨δ, hδ⟩ ↦ hδ.isDeltaHyperbolic.isGromovHyperbolicSpace
  tfae_finish

/-- A geodesic space $X$ is Gromov hyperbolic if and only if there exists $\delta \in \mathbb{R}$
such that $X$ is Rips $\delta$-hyperbolic. -/
theorem isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic (X : Type*) [PseudoMetricSpace X]
    [IsGeodesicSpace X] :
    IsGromovHyperbolicSpace X ↔ ∃ δ : ℝ, IsRipsHyperbolic X δ :=
  (gromovHyperbolic_tfae X).out 1 3

/-- A geodesic space $X$ is Gromov hyperbolic if and only if there exists $\delta \in \mathbb{R}$
such that $X$ is tripod $\delta$-thin hyperbolic. -/
theorem isGromovHyperbolicSpace_iff_exists_isThinHyperbolic (X : Type*) [PseudoMetricSpace X]
    [IsGeodesicSpace X] :
    IsGromovHyperbolicSpace X ↔ ∃ δ : ℝ, IsThinHyperbolic X δ :=
  (gromovHyperbolic_tfae X).out 1 2

/-- The real line $\mathbb{R}$ is tripod $0$-thin hyperbolic. -/
theorem isThinHyperbolic_real_zero : IsThinHyperbolic ℝ 0 := by
  simpa only [mul_zero] using isDeltaHyperbolic_real_zero.isThinHyperbolic

/-- The real line $\mathbb{R}$ is Rips $0$-hyperbolic. -/
theorem isRipsHyperbolic_real_zero : IsRipsHyperbolic ℝ 0 :=
  isThinHyperbolic_real_zero.isRipsHyperbolic

/-- For every $\delta \in \mathbb{R}$, the Euclidean plane $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) is not Rips $\delta$-hyperbolic. -/
theorem not_isRipsHyperbolic_euclidean_fin_two (δ : ℝ) :
    ¬ IsRipsHyperbolic (EuclideanSpace ℝ (Fin 2)) δ := fun h ↦
  not_isDeltaHyperbolic_euclidean_fin_two (4 * δ) h.isDeltaHyperbolic

/-- For every $\delta \in \mathbb{R}$, the Euclidean plane $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) is not tripod $\delta$-thin hyperbolic. -/
theorem not_isThinHyperbolic_euclidean_fin_two (δ : ℝ) :
    ¬ IsThinHyperbolic (EuclideanSpace ℝ (Fin 2)) δ := fun h ↦
  not_isDeltaHyperbolic_euclidean_fin_two δ h.isDeltaHyperbolic

end EquivalenceAndWitnesses

end Metric
