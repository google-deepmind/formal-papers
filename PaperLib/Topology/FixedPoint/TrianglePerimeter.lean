module

public import PaperLib.Topology.FixedPoint.Edelstein

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Metric Triangle Perimeters and Petrov's Triangle-Perimeter Contractions

Reusable metric infrastructure for the triangle perimeter functional
$p(x, y, z) = d(x, y) + d(y, z) + d(x, z)$, orbit injectivity for three-point strictly decreasing
functionals, and Petrov's (2023) mappings contracting perimeters of triangles, including automatic
continuity, Picard orbit convergence in the absence of periodic points of prime period $2$, the
sharp cardinality bound $|\mathrm{Fix}(T)| \le 2$, collapse to Banach contractions at accumulation
points and on perfect spaces, and finite three-point equilateral separating witnesses.

## Main declarations

- `trianglePerimeter`, `trianglePerimeter_def`, `trianglePerimeter_comm_left`,
  `trianglePerimeter_comm_right`, `trianglePerimeter_comm_outer`, `trianglePerimeter_rotate`,
  `continuous_trianglePerimeter`, `trianglePerimeter_le_add_six_mul`,
  `tendsto_trianglePerimeter_of_tendsto`, `tendsto_trianglePerimeter_apply_of_continuousAt`:
  metric triangle perimeter functional and its symmetry, perturbation, and limit API.
- `iterate_ne_iterate_succ_of_not_isFixedPt`,
  `iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two`,
  `strictAnti_triple_of_not_isFixedPt_of_minimalPeriod_ne_two`,
  `injective_iterate_of_strictAnti_triple`,
  `injective_iterate_of_not_isFixedPt_of_minimalPeriod_ne_two`: reusable three-point orbit
  injectivity helpers.
- `IsTrianglePerimeterContractionWith`, `IsTrianglePerimeterContraction`,
  `forall_trianglePerimeter_le_mul_iff_forall_dist_le_mul`,
  `IsTrianglePerimeterContractionWith.dist_le_mul_of_accPt`,
  `IsTrianglePerimeterContractionWith.continuous`,
  `IsTrianglePerimeterContractionWith.cauchySeq_iterate_of_not_isFixedPt`,
  `IsTrianglePerimeterContractionWith.exists_isFixedPt_tendsto_iterate`,
  `IsTrianglePerimeterContractionWith.exists_isFixedPt`,
  `IsTrianglePerimeterContractionWith.encard_fixedPoints_le_two`,
  `IsTrianglePerimeterContractionWith.ncard_fixedPoints_le_two`: Petrov's triangle-perimeter
  contractions and fixed-point theorem.
- `IsTrianglePerimeterContractionWith.contractingWith_of_perfectSpace`,
  `IsTrianglePerimeterContraction.isEdelsteinContractive_of_perfectSpace`,
  `EquilateralThreePoint`, `equilateralTwoFixedMap`, `equilateralPeriodTwoMap`: perfect-space
  collapse and equilateral separating and sharpness witnesses.

## References

* Ovidiu Popescu, Cristina Maria Păcurar, *Mappings contracting triangles*, arXiv:2403.19488
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section TrianglePerimeter

open Filter
open scoped Topology

/-- Metric triangle perimeter $p(x, y, z) = d(x, y) + d(y, z) + d(x, z)$ of three points in a
pseudometric space. -/
def trianglePerimeter {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  dist x y + dist y z + dist x z

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Explicit unfolding formula for `trianglePerimeter`. -/
lemma trianglePerimeter_def (x y z : X) :
    trianglePerimeter x y z = dist x y + dist y z + dist x z :=
  rfl

/-- Swapping the first two arguments leaves `trianglePerimeter` unchanged. -/
theorem trianglePerimeter_comm_left (x y z : X) :
    trianglePerimeter y x z = trianglePerimeter x y z := by
  simp only [trianglePerimeter_def, dist_comm y x]
  ring

/-- Swapping the last two arguments leaves `trianglePerimeter` unchanged. -/
theorem trianglePerimeter_comm_right (x y z : X) :
    trianglePerimeter x z y = trianglePerimeter x y z := by
  simp only [trianglePerimeter_def, dist_comm z y]
  ring

/-- Swapping the first and third arguments leaves `trianglePerimeter` unchanged. -/
theorem trianglePerimeter_comm_outer (x y z : X) :
    trianglePerimeter z y x = trianglePerimeter x y z := by
  simp only [trianglePerimeter_def, dist_comm z y, dist_comm y x, dist_comm z x]
  ring

/-- Cyclically rotating the three arguments leaves `trianglePerimeter` unchanged. -/
theorem trianglePerimeter_rotate (x y z : X) :
    trianglePerimeter y z x = trianglePerimeter x y z := by
  simp only [trianglePerimeter_def, dist_comm z x, dist_comm y x]
  ring

/-- Cyclic side-sum expression $p(x, y, z) = d(x, y) + d(y, z) + d(z, x)$. -/
theorem trianglePerimeter_eq_add_dist_comm (x y z : X) :
    trianglePerimeter x y z = dist x y + dist y z + dist z x := by
  rw [trianglePerimeter_def, dist_comm x z]

/-- The metric triangle perimeter is nonnegative. -/
theorem trianglePerimeter_nonneg (x y z : X) : 0 ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def]
  linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := z),
    dist_nonneg (x := x) (y := z)]

/-- The side $d(x, y)$ is bounded above by the triangle perimeter $p(x, y, z)$. -/
theorem dist_le_trianglePerimeter_left (x y z : X) : dist x y ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def]
  linarith [dist_nonneg (x := y) (y := z), dist_nonneg (x := x) (y := z)]

/-- The side $d(y, z)$ is bounded above by the triangle perimeter $p(x, y, z)$. -/
theorem dist_le_trianglePerimeter_middle (x y z : X) : dist y z ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def]
  linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := z)]

/-- The side $d(x, z)$ is bounded above by the triangle perimeter $p(x, y, z)$. -/
theorem dist_le_trianglePerimeter_right (x y z : X) : dist x z ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def]
  linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := z)]

/-- Twice any side length is bounded above by the triangle perimeter: $2 d(x, y) \le p(x, y, z)$. -/
theorem two_mul_dist_le_trianglePerimeter (x y z : X) :
    2 * dist x y ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def]
  linarith [dist_triangle_right x y z]

/-- Degenerate triangle perimeter with repeated first two vertices: $p(x, x, y) = 2 d(x, y)$. -/
@[simp]
lemma trianglePerimeter_self_left (x y : X) : trianglePerimeter x x y = 2 * dist x y := by
  simp only [trianglePerimeter_def, dist_self, zero_add]
  ring

/-- Degenerate triangle perimeter with repeated last two vertices: $p(x, y, y) = 2 d(x, y)$. -/
@[simp]
lemma trianglePerimeter_self_right (x y : X) : trianglePerimeter x y y = 2 * dist x y := by
  simp only [trianglePerimeter_def, dist_self, add_zero]
  ring

/-- Degenerate triangle perimeter with repeated outer vertices: $p(x, y, x) = 2 d(x, y)$. -/
@[simp]
lemma trianglePerimeter_self_outer (x y : X) : trianglePerimeter x y x = 2 * dist x y := by
  simp only [trianglePerimeter_def, dist_self, dist_comm y x, add_zero]
  ring

/-- Degenerate triangle perimeter of three coinciding vertices: $p(x, x, x) = 0$. -/
@[simp 1100]
lemma trianglePerimeter_self (x : X) : trianglePerimeter x x x = 0 := by
  simp only [trianglePerimeter_def, dist_self, add_zero]

/-- The metric triangle perimeter is jointly continuous on $X \times X \times X$. -/
theorem continuous_trianglePerimeter :
    Continuous (fun p : X × X × X ↦ trianglePerimeter p.1 p.2.1 p.2.2) := by
  have h1 : Continuous (fun p : X × X × X ↦ dist p.1 p.2.1) :=
    continuous_fst.dist (continuous_fst.comp continuous_snd)
  have h2 : Continuous (fun p : X × X × X ↦ dist p.2.1 p.2.2) :=
    (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
  have h3 : Continuous (fun p : X × X × X ↦ dist p.1 p.2.2) :=
    continuous_fst.dist (continuous_snd.comp continuous_snd)
  exact ((h1.add h2).add h3).congr fun _ ↦ by simp only [trianglePerimeter_def, Pi.add_apply]

/-- Perturbation upper bound for `trianglePerimeter`: if each vertex is moved by at most $\rho$,
then the triangle perimeter increases by at most $6\rho$. -/
theorem trianglePerimeter_le_add_six_mul {ξ₁ ξ₂ ξ₃ q s t : X} {ρ : ℝ}
    (h₁ : dist ξ₁ q ≤ ρ) (h₂ : dist ξ₂ s ≤ ρ) (h₃ : dist ξ₃ t ≤ ρ) :
    trianglePerimeter ξ₁ ξ₂ ξ₃ ≤ 6 * ρ + trianglePerimeter q s t := by
  have h12 : dist ξ₁ ξ₂ ≤ 2 * ρ + dist q s := by
    linarith [dist_triangle ξ₁ q ξ₂, dist_triangle q s ξ₂, dist_comm s ξ₂]
  have h23 : dist ξ₂ ξ₃ ≤ 2 * ρ + dist s t := by
    linarith [dist_triangle ξ₂ s ξ₃, dist_triangle s t ξ₃, dist_comm t ξ₃]
  have h13 : dist ξ₁ ξ₃ ≤ 2 * ρ + dist q t := by
    linarith [dist_triangle ξ₁ q ξ₃, dist_triangle q t ξ₃, dist_comm t ξ₃]
  rw [trianglePerimeter_def, trianglePerimeter_def]
  linarith

/-- Symmetric perturbation bound $|p(\xi_1, \xi_2, \xi_3) - p(q, s, t)| \le 6\rho$ whenever each
corresponding pair of vertices lies within distance $\rho$. -/
theorem abs_trianglePerimeter_sub_le_six_mul {ξ₁ ξ₂ ξ₃ q s t : X} {ρ : ℝ}
    (h₁ : dist ξ₁ q ≤ ρ) (h₂ : dist ξ₂ s ≤ ρ) (h₃ : dist ξ₃ t ≤ ρ) :
    |trianglePerimeter ξ₁ ξ₂ ξ₃ - trianglePerimeter q s t| ≤ 6 * ρ := by
  have hupper := trianglePerimeter_le_add_six_mul h₁ h₂ h₃
  have hlower := trianglePerimeter_le_add_six_mul
    (dist_comm q ξ₁ ▸ h₁) (dist_comm s ξ₂ ▸ h₂) (dist_comm t ξ₃ ▸ h₃)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- If $z_n \to x$, then $p(x, y, z_n) \to 2 d(x, y)$. -/
theorem tendsto_trianglePerimeter_of_tendsto {x y : X} {z : ℕ → X}
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n ↦ trianglePerimeter x y (z n)) atTop (𝓝 (2 * dist x y)) := by
  have hprod : Tendsto (fun n ↦ (x, y, z n)) atTop (𝓝 (x, y, x)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz)
  simpa only [Function.comp_def, trianglePerimeter_self_outer] using
    (continuous_trianglePerimeter.tendsto (x, y, x)).comp hprod

end PseudoMetric

/-- If $T$ is continuous at $x$ and $z_n \to x$, then $p(Tx, Ty, T z_n) \to 2 d(Tx, Ty)$. -/
theorem tendsto_trianglePerimeter_apply_of_continuousAt {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {T : X → Y} {x y : X} {z : ℕ → X}
    (hT : ContinuousAt T x) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n ↦ trianglePerimeter (T x) (T y) (T (z n))) atTop
      (𝓝 (2 * dist (T x) (T y))) :=
  tendsto_trianglePerimeter_of_tendsto (hT.tendsto.comp hz)

/-- In a metric space, the triangle perimeter $p(x, y, z)$ is strictly positive whenever
$x \ne y$. -/
theorem trianglePerimeter_pos_of_ne_left {X : Type*} [MetricSpace X] {x y z : X} (hxy : x ≠ y) :
    0 < trianglePerimeter x y z :=
  (dist_pos.mpr hxy).trans_le (dist_le_trianglePerimeter_left x y z)

end TrianglePerimeter

section ThreePointOrbitInjectivity

open Function

variable {X : Type*} {T : X → X}

/-- If $T^{[n]}(x)$ is not a fixed point of $T$, then $T^{[n]}(x) \ne T^{[n+1]}(x)$. -/
theorem iterate_ne_iterate_succ_of_not_isFixedPt {x : X} {n : ℕ}
    (h : ¬ IsFixedPt T (T^[n] x)) : T^[n] x ≠ T^[n + 1] x := by
  intro heq
  exact h (by simpa only [IsFixedPt, iterate_succ_apply'] using heq.symm)

/-- If $T^{[n]}(x)$ is neither a fixed point nor a periodic point of minimal period $2$, then
$T^{[n]}(x) \ne T^{[n+2]}(x)$. -/
theorem iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two {x : X} {n : ℕ}
    (hfix : ¬ IsFixedPt T (T^[n] x)) (hper : minimalPeriod T (T^[n] x) ≠ 2) :
    T^[n] x ≠ T^[n + 2] x := by
  intro heq
  have h2 : T (T (T^[n] x)) = T^[n] x := by
    simpa only [iterate_succ_apply'] using heq.symm
  exact hfix (Function.minimalPeriod_ne_two_iff.mp hper h2)

/-- If a three-point functional $P$ decreases strictly under $T$ on every pairwise distinct triple
and an orbit $(T^{[n]}(x))$ avoids fixed points while $T$ has no periodic points of minimal period
$2$, then $n \mapsto P(T^{[n]}(x), T^{[n+1]}(x), T^{[n+2]}(x))$ is strictly antitone. -/
theorem strictAnti_triple_of_not_isFixedPt_of_minimalPeriod_ne_two {α : Type*} [Preorder α]
    {P : X → X → X → α} {x : X}
    (hP : ∀ ⦃u v w : X⦄, u ≠ v → v ≠ w → u ≠ w → P (T u) (T v) (T w) < P u v w)
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    StrictAnti (fun n ↦ P (T^[n] x) (T^[n + 1] x) (T^[n + 2] x)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have h01 : T^[n] x ≠ T^[n + 1] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have h12 : T^[n + 1] x ≠ T^[n + 2] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
  have h02 : T^[n] x ≠ T^[n + 2] x :=
    iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two (hfix n) (hper (T^[n] x))
  simpa only [iterate_succ_apply'] using hP h01 h12 h02

/-- If $n \mapsto P(T^{[n]}(x), T^{[n+1]}(x), T^{[n+2]}(x))$ is strictly antitone for some
three-point functional $P$, then the Picard orbit $n \mapsto T^{[n]}(x)$ is injective. -/
theorem injective_iterate_of_strictAnti_triple {α : Type*} [Preorder α] {P : X → X → X → α}
    {x : X} (hanti : StrictAnti (fun n ↦ P (T^[n] x) (T^[n + 1] x) (T^[n + 2] x))) :
    Injective (fun n ↦ T^[n] x) := by
  intro i j hij
  have h1 : T^[i + 1] x = T^[j + 1] x := by simp only [iterate_succ_apply', hij]
  have h2 : T^[i + 2] x = T^[j + 2] x := by simp only [iterate_succ_apply', hij]
  exact hanti.injective (by simp only [hij, h1, h2])

/-- Combined three-point orbit injectivity criterion: if $P$ decreases strictly under $T$ on every
pairwise distinct triple, $T$ has no periodic points of minimal period $2$, and the orbit of $x$
contains no fixed point, then $n \mapsto T^{[n]}(x)$ is injective. -/
theorem injective_iterate_of_not_isFixedPt_of_minimalPeriod_ne_two {α : Type*} [Preorder α]
    {P : X → X → X → α} {x : X}
    (hP : ∀ ⦃u v w : X⦄, u ≠ v → v ≠ w → u ≠ w → P (T u) (T v) (T w) < P u v w)
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    Injective (fun n ↦ T^[n] x) :=
  injective_iterate_of_strictAnti_triple
    (strictAnti_triple_of_not_isFixedPt_of_minimalPeriod_ne_two hP hfix hper)

end ThreePointOrbitInjectivity

section TrianglePerimeterContraction

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *triangle-perimeter contraction*
(Petrov, 2023) with constant $\alpha \in [0, 1)$ if $p(Tx, Ty, Tz) \le \alpha \, p(x, y, z)$ for
all pairwise distinct points $x, y, z \in X$. -/
def IsTrianglePerimeterContractionWith {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      trianglePerimeter (T x) (T y) (T z) ≤ α * trianglePerimeter x y z

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *triangle-perimeter contraction* if
it satisfies `IsTrianglePerimeterContractionWith α T` for some $\alpha \in [0, 1)$. -/
def IsTrianglePerimeterContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α : ℝ, IsTrianglePerimeterContractionWith α T

/-- Unfolding characterization of `IsTrianglePerimeterContractionWith α T`. -/
@[grind =]
lemma isTrianglePerimeterContractionWith_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} :
    IsTrianglePerimeterContractionWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) ≤ α * trianglePerimeter x y z :=
  Iff.rfl

/-- Unfolding characterization of `IsTrianglePerimeterContraction T`. -/
@[grind =]
lemma isTrianglePerimeterContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsTrianglePerimeterContraction T ↔ ∃ α : ℝ, IsTrianglePerimeterContractionWith α T :=
  Iff.rfl

/-- Dropping pairwise distinctness from the triangle-perimeter contraction inequality yields an
exact equivalence with the pointwise Lipschitz bound $d(Tx, Ty) \le \alpha \, d(x, y)$. -/
theorem forall_trianglePerimeter_le_mul_iff_forall_dist_le_mul {X : Type*} [PseudoMetricSpace X]
    {α : ℝ} {T : X → X} :
    (∀ x y z : X, trianglePerimeter (T x) (T y) (T z) ≤ α * trianglePerimeter x y z) ↔
      ∀ x y : X, dist (T x) (T y) ≤ α * dist x y := by
  constructor
  · intro h x y
    have hxy := h x y y
    simp only [trianglePerimeter_self_right] at hxy
    linarith
  · intro h x y z
    rw [trianglePerimeter_def, trianglePerimeter_def]
    linarith [h x y, h y z, h x z]

namespace IsTrianglePerimeterContractionWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X}

/-- Nonnegativity of the contraction constant $\alpha \ge 0$. -/
theorem alpha_nonneg (hT : IsTrianglePerimeterContractionWith α T) : 0 ≤ α :=
  hT.1

/-- Strict upper bound on the contraction constant $\alpha < 1$. -/
theorem alpha_lt_one (hT : IsTrianglePerimeterContractionWith α T) : α < 1 :=
  hT.2.1

/-- The triangle-perimeter contraction inequality for pairwise distinct points $x, y, z$. -/
theorem bound (hT : IsTrianglePerimeterContractionWith α T) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (T x) (T y) (T z) ≤ α * trianglePerimeter x y z :=
  hT.2.2 hxy hyz hxz

/-- Forget the explicit constant $\alpha$ to obtain `IsTrianglePerimeterContraction T`. -/
theorem isTrianglePerimeterContraction (hT : IsTrianglePerimeterContractionWith α T) :
    IsTrianglePerimeterContraction T :=
  ⟨α, hT⟩

/-- Every $\alpha$-Lipschitz contraction ($\alpha \in [0, 1)$) is a triangle-perimeter contraction
with constant $\alpha$. -/
theorem of_dist_le_mul (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ α * dist x y) :
    IsTrianglePerimeterContractionWith α T :=
  ⟨hα₀, hα₁, fun x y z _ _ _ ↦
    forall_trianglePerimeter_le_mul_iff_forall_dist_le_mul.mpr hT x y z⟩

end PseudoMetric

end IsTrianglePerimeterContractionWith

/-- Every Banach `ContractingWith` self-map on a metric space is a triangle-perimeter contraction
with the same constant. -/
theorem _root_.ContractingWith.isTrianglePerimeterContractionWith {X : Type*}
    [MetricSpace X] {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) :
    IsTrianglePerimeterContractionWith (K : ℝ) T :=
  IsTrianglePerimeterContractionWith.of_dist_le_mul K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1)
    hT.dist_le_mul

/-- Every Banach `ContractingWith` self-map on a metric space satisfies
`IsTrianglePerimeterContraction`. -/
theorem _root_.ContractingWith.isTrianglePerimeterContraction {X : Type*}
    [MetricSpace X] {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) :
    IsTrianglePerimeterContraction T :=
  hT.isTrianglePerimeterContractionWith.isTrianglePerimeterContraction

namespace IsTrianglePerimeterContractionWith

section Metric

variable {X : Type*} [MetricSpace X] {α : ℝ} {T : X → X}

/-- **Accumulation-point contraction**: at any accumulation point $x$ of a metric space
(`AccPt x ⊤`), a triangle-perimeter contraction with constant $\alpha$ satisfies the Banach
contraction inequality $d(Tx, Ty) \le \alpha \, d(x, y)$ for every $y \in X$. -/
theorem dist_le_mul_of_accPt (hT : IsTrianglePerimeterContractionWith α T) {x : X}
    (hx : AccPt x (⊤ : Filter X)) (y : X) : dist (T x) (T y) ≤ α * dist x y := by
  by_cases hxy : y = x
  · subst hxy; simp
  · obtain ⟨z, _, hzx, hzy, hlim⟩ := hx.exists_injective_seq_ne_ne_tendsto y
    have hle : ∀ n : ℕ, 2 * dist (T x) (T y) ≤ α * trianglePerimeter x y (z n) := fun n ↦
      (two_mul_dist_le_trianglePerimeter (T x) (T y) (T (z n))).trans
        (hT.bound (Ne.symm hxy) (Ne.symm (hzy n)) (Ne.symm (hzx n)))
    have htend : Tendsto (fun n ↦ α * trianglePerimeter x y (z n)) atTop
        (𝓝 (α * (2 * dist x y))) :=
      (tendsto_trianglePerimeter_of_tendsto hlim).const_mul α
    have h2 : 2 * dist (T x) (T y) ≤ α * (2 * dist x y) :=
      ge_of_tendsto htend (Eventually.of_forall hle)
    linarith

/-- Every triangle-perimeter contraction on a metric space is continuous at every point. -/
theorem continuousAt (hT : IsTrianglePerimeterContractionWith α T) (x : X) :
    ContinuousAt T x := by
  by_cases hx : AccPt x (⊤ : Filter X)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    calc dist (T y) (T x) = dist (T x) (T y) := dist_comm _ _
      _ ≤ α * dist x y := hT.dist_le_mul_of_accPt hx y
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hT.alpha_lt_one.le dist_nonneg
      _ = dist y x := by rw [one_mul, dist_comm]
      _ < ε := hy
  · exact Metric.continuousAt_of_not_accPt_top hx

/-- Every triangle-perimeter contraction on a metric space is continuous. -/
theorem continuous (hT : IsTrianglePerimeterContractionWith α T) : Continuous T :=
  continuous_iff_continuousAt.mpr hT.continuousAt

/-- One-step geometric perimeter decay along a fixed-point-free Picard orbit when $T$ has no
periodic points of minimal period $2$. -/
theorem trianglePerimeter_iterate_succ_le (hT : IsTrianglePerimeterContractionWith α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) (n : ℕ) :
    trianglePerimeter (T^[n + 1] x) (T^[n + 2] x) (T^[n + 3] x) ≤
      α * trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x) := by
  have h01 : T^[n] x ≠ T^[n + 1] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have h12 : T^[n + 1] x ≠ T^[n + 2] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
  have h02 : T^[n] x ≠ T^[n + 2] x :=
    iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two (hfix n) (hper (T^[n] x))
  simpa only [iterate_succ_apply'] using hT.bound h01 h12 h02

/-- Strict monotonicity (antitonicity) of consecutive triangle perimeters along a fixed-point-free
Picard orbit when $T$ has no periodic points of minimal period $2$. -/
theorem strictAnti_trianglePerimeter_iterate (hT : IsTrianglePerimeterContractionWith α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    StrictAnti (fun n ↦ trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x)) :=
  strictAnti_triple_of_not_isFixedPt_of_minimalPeriod_ne_two
    (fun _ _ w huv hvw huw ↦
      (hT.bound huv hvw huw).trans_lt
        (by nlinarith [hT.alpha_lt_one, trianglePerimeter_pos_of_ne_left (z := w) huv]))
    hfix hper

/-- Geometric perimeter bound $p(T^{[n]} x, T^{[n+1]} x, T^{[n+2]} x) \le \alpha^n p(x, Tx, T^2 x)$
along a fixed-point-free Picard orbit when $T$ has no periodic points of minimal period $2$. -/
theorem trianglePerimeter_iterate_le_pow_mul (hT : IsTrianglePerimeterContractionWith α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) (n : ℕ) :
    trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x) ≤
      α ^ n * trianglePerimeter x (T x) (T^[2] x) := by
  simpa using step_seq_add_le
    (s := fun k ↦ trianglePerimeter (T^[k] x) (T^[k + 1] x) (T^[k + 2] x))
    hT.alpha_nonneg (hT.trianglePerimeter_iterate_succ_le hfix hper) 0 n

/-- A fixed-point-free Picard orbit of a triangle-perimeter contraction without periodic points of
minimal period $2$ is injective. -/
theorem injective_iterate_of_not_isFixedPt (hT : IsTrianglePerimeterContractionWith α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    Injective (fun n ↦ T^[n] x) :=
  injective_iterate_of_strictAnti_triple (hT.strictAnti_trianglePerimeter_iterate hfix hper)

/-- A fixed-point-free Picard orbit of a triangle-perimeter contraction without periodic points of
minimal period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsTrianglePerimeterContractionWith α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    CauchySeq (fun n ↦ T^[n] x) :=
  cauchySeq_of_step_decay hT.alpha_nonneg hT.alpha_lt_one
    (fun n ↦ dist_le_trianglePerimeter_left (T^[n] x) (T^[n + 1] x) (T^[n + 2] x))
    (hT.trianglePerimeter_iterate_succ_le hfix hper)

/-- **Petrov's Fixed-Point Theorem (2023), orbit convergence**: on a complete metric space, if a
triangle-perimeter contraction $T$ admits no periodic points of minimal period $2$, then every
Picard orbit $(T^{[n]}(x))_{n \ge 0}$ converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsTrianglePerimeterContractionWith α T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) (x : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x) atTop (𝓝 p) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x)
  · obtain ⟨n, hn⟩ := hfix
    refine ⟨T^[n] x, hn, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    have hmn : m = (m - n) + n := (Nat.sub_add_cancel hm).symm
    rw [hmn, iterate_add_apply, hn.iterate]
  · push Not at hfix
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (hT.cauchySeq_iterate_of_not_isFixedPt hfix hper)
    exact ⟨p, isFixedPt_of_tendsto_iterate hp (hT.continuousAt p), hp⟩

/-- **Petrov's Fixed-Point Theorem (2023)**: every triangle-perimeter contraction on a nonempty
complete metric space without periodic points of minimal period $2$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsTrianglePerimeterContractionWith α T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) :
    ∃ p : X, IsFixedPt T p := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate hper x
  exact ⟨p, hp⟩

/-- Among any three fixed points of a triangle-perimeter contraction on a metric space, at least
two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsTrianglePerimeterContractionWith α T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hle := hT.bound hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq] at hle
  have hpos := trianglePerimeter_pos_of_ne_left (z := z) hxy
  nlinarith [hT.alpha_lt_one]

/-- Unconditional fixed-point cardinality bound: a triangle-perimeter contraction on any metric
space has at most two fixed points (`encard ≤ 2`). -/
theorem encard_fixedPoints_le_two (hT : IsTrianglePerimeterContractionWith α T) :
    (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- The fixed-point set of a triangle-perimeter contraction on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsTrianglePerimeterContractionWith α T) :
    (fixedPoints T).Finite :=
  Set.finite_of_encard_le_coe hT.encard_fixedPoints_le_two

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2`. -/
theorem ncard_fixedPoints_le_two (hT : IsTrianglePerimeterContractionWith α T) :
    (fixedPoints T).ncard ≤ 2 := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hT.encard_fixedPoints_le_two

/-- **Collapse on perfect spaces**: on a `PerfectSpace`, every triangle-perimeter contraction with
constant $\alpha$ is a Banach `ContractingWith` map with constant $\alpha$. -/
theorem contractingWith_of_perfectSpace [PerfectSpace X]
    (hT : IsTrianglePerimeterContractionWith α T) :
    ContractingWith ⟨α, hT.alpha_nonneg⟩ T :=
  ⟨NNReal.coe_lt_one.mp hT.alpha_lt_one,
    LipschitzWith.of_dist_le_mul fun x y ↦
      hT.dist_le_mul_of_accPt (Metric.perfectSpace_iff_forall_accPt_top.mp ‹PerfectSpace X› x) y⟩

end Metric

end IsTrianglePerimeterContractionWith

namespace IsTrianglePerimeterContraction

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Every triangle-perimeter contraction on a metric space is continuous. -/
theorem continuous (hT : IsTrianglePerimeterContraction T) : Continuous T := by
  obtain ⟨_, hα⟩ := hT
  exact hα.continuous

/-- On a complete metric space, if a triangle-perimeter contraction has no periodic points of
minimal period $2$, then every Picard orbit converges to a fixed point. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsTrianglePerimeterContraction T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) (x : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x) atTop (𝓝 p) := by
  obtain ⟨_, hα⟩ := hT
  exact hα.exists_isFixedPt_tendsto_iterate hper x

/-- Every triangle-perimeter contraction on a nonempty complete metric space without periodic
points of minimal period $2$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsTrianglePerimeterContraction T)
    (hper : ∀ z : X, minimalPeriod T z ≠ 2) :
    ∃ p : X, IsFixedPt T p := by
  obtain ⟨_, hα⟩ := hT
  exact hα.exists_isFixedPt hper

/-- Among any three fixed points of a triangle-perimeter contraction on a metric space, at least
two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsTrianglePerimeterContraction T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  obtain ⟨_, hα⟩ := hT
  exact hα.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- Unconditional fixed-point cardinality bound `(fixedPoints T).encard ≤ 2`. -/
theorem encard_fixedPoints_le_two (hT : IsTrianglePerimeterContraction T) :
    (fixedPoints T).encard ≤ 2 := by
  obtain ⟨_, hα⟩ := hT
  exact hα.encard_fixedPoints_le_two

/-- The fixed-point set of a triangle-perimeter contraction on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsTrianglePerimeterContraction T) :
    (fixedPoints T).Finite := by
  obtain ⟨_, hα⟩ := hT
  exact hα.finite_fixedPoints

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2`. -/
theorem ncard_fixedPoints_le_two (hT : IsTrianglePerimeterContraction T) :
    (fixedPoints T).ncard ≤ 2 := by
  obtain ⟨_, hα⟩ := hT
  exact hα.ncard_fixedPoints_le_two

/-- On a `PerfectSpace`, every triangle-perimeter contraction is Edelstein contractive. -/
theorem isEdelsteinContractive_of_perfectSpace [PerfectSpace X]
    (hT : IsTrianglePerimeterContraction T) : IsEdelsteinContractive T := by
  obtain ⟨_, hα⟩ := hT
  exact hα.contractingWith_of_perfectSpace.isEdelsteinContractive

/-- On a `PerfectSpace`, a triangle-perimeter contraction admits no periodic points of minimal
period $2$. -/
theorem minimalPeriod_ne_two_of_perfectSpace [PerfectSpace X]
    (hT : IsTrianglePerimeterContraction T) (x : X) : minimalPeriod T x ≠ 2 := by
  have hedel := hT.isEdelsteinContractive_of_perfectSpace
  rw [Function.minimalPeriod_ne_two_iff]
  intro h2
  by_contra hne
  have hlt := hedel (Ne.symm hne)
  rw [h2, dist_comm] at hlt
  exact lt_irrefl _ hlt

/-- On a nonempty complete `PerfectSpace`, every triangle-perimeter contraction admits a unique
fixed point. -/
theorem existsUnique_fixedPt_of_perfectSpace [PerfectSpace X] [CompleteSpace X] [Nonempty X]
    (hT : IsTrianglePerimeterContraction T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨p, hp⟩ := hT.exists_isFixedPt hT.minimalPeriod_ne_two_of_perfectSpace
  exact ⟨p, hp, fun q hq ↦ hT.isEdelsteinContractive_of_perfectSpace.eq_of_isFixedPt hq hp⟩

end Metric

end IsTrianglePerimeterContraction

end TrianglePerimeterContraction

section TrianglePerimeterWitnesses

open Set Filter Function
open scoped NNReal

/-- Positive non-vacuity witness: $x \mapsto x / 2$ on $\mathbb{R}$ is a triangle-perimeter
contraction with constant $1 / 2$. -/
theorem isTrianglePerimeterContractionWith_half :
    IsTrianglePerimeterContractionWith (1 / 2) (fun x : ℝ ↦ x / 2) :=
  IsTrianglePerimeterContractionWith.of_dist_le_mul (by norm_num) (by norm_num) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Positive non-vacuity witness: $x \mapsto x / 2$ on $\mathbb{R}$ satisfies
`IsTrianglePerimeterContraction`. -/
theorem isTrianglePerimeterContraction_half :
    IsTrianglePerimeterContraction (fun x : ℝ ↦ x / 2) :=
  isTrianglePerimeterContractionWith_half.isTrianglePerimeterContraction

/-- Negative witness: the identity map on $\mathbb{R}$ is not a triangle-perimeter contraction. -/
theorem not_isTrianglePerimeterContraction_id :
    ¬ IsTrianglePerimeterContraction (id : ℝ → ℝ) := by
  intro h
  rcases h.eq_or_eq_or_eq_of_isFixedPt (isFixedPt_id (0 : ℝ)) (isFixedPt_id (1 : ℝ))
      (isFixedPt_id (2 : ℝ)) with h01 | h12 | h02 <;> norm_num at *

/-- Non-vacuity witness: there exists a triangle-perimeter contraction on a `Nontrivial` complete
metric space. -/
theorem exists_nontrivial_isTrianglePerimeterContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T :=
  ⟨ℝ, inferInstance, fun x ↦ x / 2, inferInstance, inferInstance,
    isTrianglePerimeterContraction_half⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ that is not a triangle-perimeter
contraction. -/
theorem exists_not_isTrianglePerimeterContraction :
    ∃ T : ℝ → ℝ, ¬ IsTrianglePerimeterContraction T :=
  ⟨id, not_isTrianglePerimeterContraction_id⟩

/-- Three-element set $\{a, b, c\}$ equipped with the unit discrete equilateral metric
($d(u, v) = 1$ for $u \ne v$, $d(u, u) = 0$), used as a compact complete separating space for
triangle-perimeter contractions. -/
inductive EquilateralThreePoint : Type
  /-- First vertex $a$. -/
  | a
  /-- Second vertex $b$. -/
  | b
  /-- Third vertex $c$. -/
  | c
  deriving DecidableEq

namespace EquilateralThreePoint

/-- `EquilateralThreePoint` is nontrivial ($a \ne b$). -/
instance : Nontrivial EquilateralThreePoint :=
  ⟨.a, .b, by decide⟩

/-- Unit equilateral discrete metric on `EquilateralThreePoint`. -/
instance : MetricSpace EquilateralThreePoint where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num
  eq_of_dist_eq_zero {x y} h := by by_cases hxy : x = y <;> simp [hxy] at h ⊢

/-- Distance evaluation formula on `EquilateralThreePoint`. -/
@[simp, grind =]
lemma dist_eq (x y : EquilateralThreePoint) : dist x y = if x = y then 0 else 1 :=
  rfl

/-- `EquilateralThreePoint` is complete (every Cauchy sequence is eventually constant). -/
instance : CompleteSpace EquilateralThreePoint := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  rw [EquilateralThreePoint.dist_eq] at hlt
  split_ifs at hlt with heq
  · exact heq
  · norm_num at hlt

/-- `EquilateralThreePoint` is compact (it has only three points). -/
instance : CompactSpace EquilateralThreePoint := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set EquilateralThreePoint) = {.a, .b, .c} := by
    ext x
    cases x <;> simp
  rw [huniv]
  exact ((Set.finite_singleton _).insert _ |>.insert _).isCompact

end EquilateralThreePoint

/-- Two-fixed-point separating map on `EquilateralThreePoint`: $a \mapsto a$, $b \mapsto b$,
$c \mapsto a$. -/
def equilateralTwoFixedMap : EquilateralThreePoint → EquilateralThreePoint
  | .a => .a
  | .b => .b
  | .c => .a

/-- Explicit unfolding formula for `equilateralTwoFixedMap`. -/
lemma equilateralTwoFixedMap_def :
    equilateralTwoFixedMap = fun x ↦ match x with
      | .a => .a
      | .b => .b
      | .c => .a :=
  rfl

/-- Value of `equilateralTwoFixedMap` at `a`. -/
@[simp, grind =]
lemma equilateralTwoFixedMap_a : equilateralTwoFixedMap .a = .a := rfl

/-- Value of `equilateralTwoFixedMap` at `b`. -/
@[simp, grind =]
lemma equilateralTwoFixedMap_b : equilateralTwoFixedMap .b = .b := rfl

/-- Value of `equilateralTwoFixedMap` at `c`. -/
@[simp, grind =]
lemma equilateralTwoFixedMap_c : equilateralTwoFixedMap .c = .a := rfl

/-- `equilateralTwoFixedMap` is a triangle-perimeter contraction with constant $2 / 3$. -/
theorem isTrianglePerimeterContractionWith_equilateralTwoFixedMap :
    IsTrianglePerimeterContractionWith (2 / 3) equilateralTwoFixedMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  rw [trianglePerimeter_def, trianglePerimeter_def]
  cases x <;> cases y <;> cases z <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | (simp only [equilateralTwoFixedMap_a, equilateralTwoFixedMap_b, equilateralTwoFixedMap_c,
        EquilateralThreePoint.dist_eq, reduceCtorEq, ↓reduceIte]; norm_num)

/-- `equilateralTwoFixedMap` has no periodic points of minimal period $2$. -/
theorem minimalPeriod_ne_two_equilateralTwoFixedMap (x : EquilateralThreePoint) :
    minimalPeriod equilateralTwoFixedMap x ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  cases x <;> simp

/-- The fixed-point set of `equilateralTwoFixedMap` is `{.a, .b}`. -/
theorem fixedPoints_equilateralTwoFixedMap :
    fixedPoints equilateralTwoFixedMap = {.a, .b} := by
  ext x
  cases x <;> simp [IsFixedPt]

/-- `equilateralTwoFixedMap` attains the sharp cardinality bound `encard = 2`. -/
theorem encard_fixedPoints_equilateralTwoFixedMap :
    (fixedPoints equilateralTwoFixedMap).encard = 2 := by
  rw [fixedPoints_equilateralTwoFixedMap, Set.encard_pair (by decide)]

/-- `equilateralTwoFixedMap` attains the sharp cardinality bound `ncard = 2`. -/
theorem ncard_fixedPoints_equilateralTwoFixedMap :
    (fixedPoints equilateralTwoFixedMap).ncard = 2 := by
  rw [Set.ncard_def, encard_fixedPoints_equilateralTwoFixedMap]
  rfl

/-- `equilateralTwoFixedMap` is not Edelstein contractive. -/
theorem not_isEdelsteinContractive_equilateralTwoFixedMap :
    ¬ IsEdelsteinContractive equilateralTwoFixedMap := by
  intro h
  have hlt := h (x := EquilateralThreePoint.a) (y := EquilateralThreePoint.b) (by decide)
  simp at hlt

/-- `equilateralTwoFixedMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_equilateralTwoFixedMap (K : ℝ≥0) :
    ¬ ContractingWith K equilateralTwoFixedMap :=
  fun hK ↦ not_isEdelsteinContractive_equilateralTwoFixedMap hK.isEdelsteinContractive

/-- Prime-period-$2$ sharpness map on `EquilateralThreePoint`: $a \mapsto b$, $b \mapsto a$,
$c \mapsto a$. -/
def equilateralPeriodTwoMap : EquilateralThreePoint → EquilateralThreePoint
  | .a => .b
  | .b => .a
  | .c => .a

/-- Explicit unfolding formula for `equilateralPeriodTwoMap`. -/
lemma equilateralPeriodTwoMap_def :
    equilateralPeriodTwoMap = fun x ↦ match x with
      | .a => .b
      | .b => .a
      | .c => .a :=
  rfl

/-- Value of `equilateralPeriodTwoMap` at `a`. -/
@[simp, grind =]
lemma equilateralPeriodTwoMap_a : equilateralPeriodTwoMap .a = .b := rfl

/-- Value of `equilateralPeriodTwoMap` at `b`. -/
@[simp, grind =]
lemma equilateralPeriodTwoMap_b : equilateralPeriodTwoMap .b = .a := rfl

/-- Value of `equilateralPeriodTwoMap` at `c`. -/
@[simp, grind =]
lemma equilateralPeriodTwoMap_c : equilateralPeriodTwoMap .c = .a := rfl

/-- `equilateralPeriodTwoMap` is a triangle-perimeter contraction with constant $2 / 3$. -/
theorem isTrianglePerimeterContractionWith_equilateralPeriodTwoMap :
    IsTrianglePerimeterContractionWith (2 / 3) equilateralPeriodTwoMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  rw [trianglePerimeter_def, trianglePerimeter_def]
  cases x <;> cases y <;> cases z <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | (simp only [equilateralPeriodTwoMap_a, equilateralPeriodTwoMap_b, equilateralPeriodTwoMap_c,
        EquilateralThreePoint.dist_eq, reduceCtorEq, ↓reduceIte]; norm_num)

/-- The point `a` has minimal period $2$ under `equilateralPeriodTwoMap`. -/
theorem minimalPeriod_equilateralPeriodTwoMap_a :
    minimalPeriod equilateralPeriodTwoMap .a = 2 := by
  rw [Function.minimalPeriod_eq_two_iff]
  simp

/-- `equilateralPeriodTwoMap` has no fixed points. -/
theorem not_isFixedPt_equilateralPeriodTwoMap (x : EquilateralThreePoint) :
    ¬ IsFixedPt equilateralPeriodTwoMap x := by
  cases x <;> simp [IsFixedPt]

/-- The fixed-point set of `equilateralPeriodTwoMap` is empty. -/
theorem fixedPoints_equilateralPeriodTwoMap_eq_empty :
    fixedPoints equilateralPeriodTwoMap = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_equilateralPeriodTwoMap

/-- Separating witness: there exists a compact complete metric space and a triangle-perimeter
contraction without periodic points of minimal period $2$ that has exactly two fixed points and is
neither Edelstein contractive nor a Banach contraction for any $K$. -/
theorem exists_complete_trianglePerimeterContraction_two_fixedPoints_not_edelstein :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T ∧
        (∀ x : X, minimalPeriod T x ≠ 2) ∧ (fixedPoints T).encard = 2 ∧
        ¬ @IsEdelsteinContractive X m.toPseudoMetricSpace T ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T :=
  ⟨EquilateralThreePoint, inferInstance, equilateralTwoFixedMap, inferInstance, inferInstance,
    isTrianglePerimeterContractionWith_equilateralTwoFixedMap.isTrianglePerimeterContraction,
    minimalPeriod_ne_two_equilateralTwoFixedMap, encard_fixedPoints_equilateralTwoFixedMap,
    not_isEdelsteinContractive_equilateralTwoFixedMap, not_contractingWith_equilateralTwoFixedMap⟩

/-- Sharpness witness for the prime-period-$2$ exclusion in Petrov's theorem: there exists a
compact complete metric space and a fixed-point-free triangle-perimeter contraction admitting a
periodic point of minimal period $2$. -/
theorem exists_complete_trianglePerimeterContraction_fixedPt_free :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T ∧
        (∃ x : X, minimalPeriod T x = 2) ∧ fixedPoints T = ∅ :=
  ⟨EquilateralThreePoint, inferInstance, equilateralPeriodTwoMap, inferInstance, inferInstance,
    isTrianglePerimeterContractionWith_equilateralPeriodTwoMap.isTrianglePerimeterContraction,
    ⟨.a, minimalPeriod_equilateralPeriodTwoMap_a⟩, fixedPoints_equilateralPeriodTwoMap_eq_empty⟩

end TrianglePerimeterWitnesses
