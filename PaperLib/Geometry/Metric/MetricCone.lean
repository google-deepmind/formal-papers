module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Metric Cones over Pseudometric and Metric Spaces

This module constructs the Euclidean metric cone `Metric.MetricCone Y` over a pseudometric or
metric space $Y$ using the quotient-free carrier $\{o\} \sqcup (Y \times (0, \infty))$ equipped with
the truncated angular distance `Metric.coneAngle` and the Euclidean law-of-cosines metric
`Metric.coneDist`.

## Main declarations

- `Metric.coneAngle`: truncated angular distance $\min(d_Y(y_1, y_2), \pi)$ on a pseudometric
  space, with symmetry, bounds in $[0, \pi]$, triangle inequality, definiteness, and isometry
  invariance.
- `Metric.MetricCone`, `Metric.MetricCone.rad`: quotient-free cone carrier with `vertex` and
  positive-radius `ray` points, injectivity, disjointness, `Nonempty`, and `Nontrivial`.
- `Metric.coneDist`, `Metric.MetricCone.instPseudoMetricSpace`, `Metric.MetricCone.instMetricSpace`:
  Euclidean cone distance and canonical pseudometric and metric space instances, proved via the
  two-case planar comparison triangle in `EuclideanSpace ℝ (Fin 2)`.
- `Metric.coneScale`: homogeneous radial scaling on `Metric.MetricCone Y` (collapsed to `vertex`
  for nonpositive factors), with algebraic laws, distance scaling, and Lipschitz constant.
- `Metric.coneGeodesicRay`, `Metric.isGeodesicSegment_coneGeodesicRay`,
  `Metric.eq_ray_of_dist_vertex_eq`, `Metric.IsGeodesicSegment.eqOn_coneGeodesicRay`:
  isometric radial rays from the vertex and uniqueness of intermediate points and minimizing
  geodesic segments to any ray point.
- `Metric.MetricCone.map`, `Isometry.metricCone_map`, `LipschitzWith.metricCone_map`,
  `Metric.MetricCone.isometryEquiv`: functoriality on maps, preservation of $1$-Lipschitz maps,
  isometries, and isometric equivalences.
- `Metric.dist_ray_ray_eq_add_of_pi_le_dist`, `Metric.exists_tripod_witness_euclideanPlane`,
  `Metric.exists_nonTripod_witness_real`, `Metric.coneScale_neg_one_witness`:
  nontrivial tripod, non-tripod, and negative-scaling sharpness witnesses.

## References

* Christine Breiner, Jiewon Park, *Quantitative Rigidity Using Colding's Monotonicity Formulas
  for Ricci Curvature*, arXiv:2506.08317 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped NNReal

universe u v w

namespace Metric

/-! ### Cone Angle -/

section ConeAngle

variable {Y : Type u} [PseudoMetricSpace Y]

/-- The truncated cone angle $\min(d(y_1, y_2), \pi)$ between two points of a pseudometric
space. -/
noncomputable def coneAngle (y₁ y₂ : Y) : ℝ :=
  min (dist y₁ y₂) Real.pi

/-- Definitional formula for `Metric.coneAngle`. -/
lemma coneAngle_def (y₁ y₂ : Y) : coneAngle y₁ y₂ = min (dist y₁ y₂) Real.pi :=
  rfl

/-- Symmetry of `Metric.coneAngle`. -/
lemma coneAngle_comm (y₁ y₂ : Y) : coneAngle y₁ y₂ = coneAngle y₂ y₁ := by
  rw [coneAngle_def, coneAngle_def, dist_comm]

/-- `Metric.coneAngle` is always nonnegative. -/
lemma coneAngle_nonneg (y₁ y₂ : Y) : 0 ≤ coneAngle y₁ y₂ :=
  le_min dist_nonneg Real.pi_nonneg

/-- `Metric.coneAngle` is bounded above by $\pi$. -/
lemma coneAngle_le_pi (y₁ y₂ : Y) : coneAngle y₁ y₂ ≤ Real.pi :=
  min_le_right _ _

/-- `Metric.coneAngle` is bounded above by the underlying distance. -/
lemma coneAngle_le_dist (y₁ y₂ : Y) : coneAngle y₁ y₂ ≤ dist y₁ y₂ :=
  min_le_left _ _

/-- `Metric.coneAngle` lies in $[0, \pi]$. -/
lemma coneAngle_mem_Icc (y₁ y₂ : Y) : coneAngle y₁ y₂ ∈ Icc 0 Real.pi :=
  ⟨coneAngle_nonneg y₁ y₂, coneAngle_le_pi y₁ y₂⟩

/-- The cone angle from any point to itself is $0$. -/
@[simp, grind =]
lemma coneAngle_self (y : Y) : coneAngle y y = 0 := by
  simp [coneAngle_def, Real.pi_nonneg]

/-- Triangle inequality for the truncated cone angle on any pseudometric space. -/
lemma coneAngle_triangle (y₁ y₂ y₃ : Y) :
    coneAngle y₁ y₃ ≤ coneAngle y₁ y₂ + coneAngle y₂ y₃ := by
  by_cases h₁₂ : Real.pi ≤ dist y₁ y₂
  · rw [coneAngle_def y₁ y₂, min_eq_right h₁₂]
    linarith [coneAngle_le_pi y₁ y₃, coneAngle_nonneg y₂ y₃]
  by_cases h₂₃ : Real.pi ≤ dist y₂ y₃
  · rw [coneAngle_def y₂ y₃, min_eq_right h₂₃]
    linarith [coneAngle_le_pi y₁ y₃, coneAngle_nonneg y₁ y₂]
  have h₁₂' : coneAngle y₁ y₂ = dist y₁ y₂ := min_eq_left (not_le.1 h₁₂).le
  have h₂₃' : coneAngle y₂ y₃ = dist y₂ y₃ := min_eq_left (not_le.1 h₂₃).le
  rw [h₁₂', h₂₃']
  exact (coneAngle_le_dist y₁ y₃).trans (dist_triangle y₁ y₂ y₃)

/-- In a pseudometric space, `Metric.coneAngle y₁ y₂ = 0` iff `dist y₁ y₂ = 0`. -/
lemma coneAngle_eq_zero_iff_dist (y₁ y₂ : Y) :
    coneAngle y₁ y₂ = 0 ↔ dist y₁ y₂ = 0 := by
  rw [coneAngle_def]
  constructor
  · intro h
    rcases min_choice (dist y₁ y₂) Real.pi with h1 | h2
    · exact h1.symm.trans h
    · exfalso
      linarith [Real.pi_pos]
  · intro h
    rw [h, min_eq_left Real.pi_nonneg]

/-- Characterization of `Metric.coneAngle y₁ y₂ = \pi`. -/
lemma coneAngle_eq_pi_iff (y₁ y₂ : Y) :
    coneAngle y₁ y₂ = Real.pi ↔ Real.pi ≤ dist y₁ y₂ :=
  min_eq_right_iff

/-- In a metric space, `Metric.coneAngle y₁ y₂ = 0` iff $y_1 = y_2$. -/
@[simp, grind =]
lemma coneAngle_eq_zero_iff {Z : Type u} [MetricSpace Z] (y₁ y₂ : Z) :
    coneAngle y₁ y₂ = 0 ↔ y₁ = y₂ := by
  rw [coneAngle_eq_zero_iff_dist, dist_eq_zero]

/-- Isometries preserve `Metric.coneAngle`. -/
theorem _root_.Isometry.coneAngle_eq {Y₁ : Type u} {Y₂ : Type v}
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {f : Y₁ → Y₂}
    (hf : Isometry f) (y₁ y₂ : Y₁) :
    coneAngle (f y₁) (f y₂) = coneAngle y₁ y₂ := by
  simp only [coneAngle_def, hf.dist_eq]

/-- Isometric equivalences preserve `Metric.coneAngle`. -/
@[simp, grind =]
theorem _root_.IsometryEquiv.coneAngle_map {Y₁ : Type u} {Y₂ : Type v}
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] (e : Y₁ ≃ᵢ Y₂) (y₁ y₂ : Y₁) :
    coneAngle (e y₁) (e y₂) = coneAngle y₁ y₂ :=
  e.isometry.coneAngle_eq y₁ y₂

end ConeAngle

/-! ### MetricCone Carrier -/

/-- The quotient-free Euclidean metric cone over a type `Y`, consisting of the cone `vertex` and
positive-radius points `ray dir rad hpos` along directions `dir : Y`. -/
inductive MetricCone (Y : Type u) : Type u
  | vertex : MetricCone Y
  | ray (dir : Y) (rad : ℝ) (hpos : 0 < rad) : MetricCone Y

namespace MetricCone

section Carrier

variable {Y : Type u}

/-- Injectivity of `MetricCone.ray` in its direction and radius arguments. -/
lemma ray_inj {y₁ y₂ : Y} {r₁ r₂ : ℝ} {h₁ : 0 < r₁} {h₂ : 0 < r₂} :
    ray y₁ r₁ h₁ = ray y₂ r₂ h₂ ↔ y₁ = y₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `MetricCone.vertex` is distinct from every `MetricCone.ray`. -/
@[simp]
lemma vertex_ne_ray (y : Y) (r : ℝ) (hr : 0 < r) :
    (vertex : MetricCone Y) ≠ ray y r hr := by
  intro h
  cases h

/-- Every `MetricCone.ray` is distinct from `MetricCone.vertex`. -/
@[simp]
lemma ray_ne_vertex (y : Y) (r : ℝ) (hr : 0 < r) :
    ray y r hr ≠ (vertex : MetricCone Y) :=
  (vertex_ne_ray y r hr).symm

/-- Every metric cone is nonempty, witnessed by `MetricCone.vertex`. -/
instance instNonempty : Nonempty (MetricCone Y) :=
  ⟨vertex⟩

/-- A metric cone over a nonempty base type is nontrivial. -/
instance instNontrivial [Nonempty Y] : Nontrivial (MetricCone Y) :=
  ⟨⟨vertex, ray (Classical.arbitrary Y) 1 one_pos, vertex_ne_ray _ _ _⟩⟩

/-- The radial distance from the vertex in `Metric.MetricCone Y` ($0$ at `vertex` and $r$ at
`ray y r hr`). -/
def rad : MetricCone Y → ℝ
  | vertex => 0
  | ray _ r _ => r

/-- The radial coordinate of `MetricCone.vertex` is $0$. -/
@[simp, grind =]
lemma rad_vertex : (vertex : MetricCone Y).rad = 0 :=
  rfl

/-- The radial coordinate of `MetricCone.ray y r hr` is $r$. -/
@[simp, grind =]
lemma rad_ray (y : Y) (r : ℝ) (hr : 0 < r) : (ray y r hr).rad = r :=
  rfl

/-- The radial coordinate is always nonnegative. -/
lemma rad_nonneg (x : MetricCone Y) : 0 ≤ x.rad := by
  cases x with
  | vertex => exact le_rfl
  | ray _ r hr => exact hr.le

/-- The radial coordinate vanishes iff the point is `MetricCone.vertex`. -/
@[simp, grind =]
lemma rad_eq_zero_iff {x : MetricCone Y} : x.rad = 0 ↔ x = vertex := by
  cases x with
  | vertex => simp
  | ray y r hr => simp [hr.ne']

end Carrier

end MetricCone

/-! ### Cone Distance and Metric Structure -/

section ConeDist

variable {Y : Type u} [PseudoMetricSpace Y]

/-- The Euclidean cone distance on `Metric.MetricCone Y`. -/
noncomputable def coneDist : MetricCone Y → MetricCone Y → ℝ
  | .vertex, .vertex => 0
  | .vertex, .ray _ r _ => r
  | .ray _ r _, .vertex => r
  | .ray y₁ r₁ _, .ray y₂ r₂ _ =>
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂))

/-- Cone distance from `MetricCone.vertex` to itself is $0$. -/
@[simp, grind =]
lemma coneDist_vertex_vertex :
    coneDist (.vertex : MetricCone Y) .vertex = 0 :=
  rfl

/-- Cone distance from `MetricCone.vertex` to `MetricCone.ray y r hr` is $r$. -/
@[simp, grind =]
lemma coneDist_vertex_ray (y : Y) (r : ℝ) (hr : 0 < r) :
    coneDist (.vertex : MetricCone Y) (.ray y r hr) = r :=
  rfl

/-- Cone distance from `MetricCone.ray y r hr` to `MetricCone.vertex` is $r$. -/
@[simp, grind =]
lemma coneDist_ray_vertex (y : Y) (r : ℝ) (hr : 0 < r) :
    coneDist (.ray y r hr) (.vertex : MetricCone Y) = r :=
  rfl

/-- Explicit law-of-cosines formula for `Metric.coneDist` between two ray points. -/
lemma coneDist_ray_ray (y₁ y₂ : Y) (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    coneDist (.ray y₁ r₁ h₁) (.ray y₂ r₂ h₂) =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂)) :=
  rfl

private lemma lawOfCosines_radicand_nonneg {r₁ r₂ θ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hmul : 0 ≤ 2 * r₁ * r₂ := by positivity
  nlinarith [sq_nonneg (r₁ - r₂)]

private lemma abs_sub_sq_le_lawOfCosines {r₁ r₂ θ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (r₁ - r₂) ^ 2 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hmul : 0 ≤ 2 * r₁ * r₂ := by positivity
  nlinarith

private lemma lawOfCosines_le_add_sq {r₁ r₂ θ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ ≤ (r₁ + r₂) ^ 2 := by
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hmul : 0 ≤ 2 * r₁ * r₂ := by positivity
  nlinarith

private lemma dist_euclidean_planar_cos (r₁ r₂ θ : ℝ) :
    dist (WithLp.toLp 2 ![r₁ * Real.cos θ, r₁ * Real.sin θ] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![r₂, 0]) =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs, sub_zero]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma dist_euclidean_planar_neg_sin (r₁ r₂ θ : ℝ) :
    dist (WithLp.toLp 2 ![r₁, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![r₂ * Real.cos θ, -(r₂ * Real.sin θ)]) =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs, zero_sub]
  linear_combination r₂ ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma dist_euclidean_planar_add (r₁ r₃ α β : ℝ) :
    dist (WithLp.toLp 2 ![r₁ * Real.cos α, r₁ * Real.sin α] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![r₃ * Real.cos β, -(r₃ * Real.sin β)]) =
      Real.sqrt (r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (α + β)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs, Real.cos_add]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq α + r₃ ^ 2 * Real.sin_sq_add_cos_sq β

private lemma sqrt_lawOfCosines_add_le (r₁ r₂ r₃ α β : ℝ) :
    Real.sqrt (r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (α + β)) ≤
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos α) +
        Real.sqrt (r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * Real.cos β) := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₁ * Real.cos α, r₁ * Real.sin α]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₂, 0]
  let u₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₃ * Real.cos β, -(r₃ * Real.sin β)]
  rw [← dist_euclidean_planar_add r₁ r₃ α β, ← dist_euclidean_planar_cos r₁ r₂ α,
    ← dist_euclidean_planar_neg_sin r₂ r₃ β]
  exact dist_triangle u₁ u₂ u₃

/-- `Metric.coneDist` is always nonnegative. -/
lemma coneDist_nonneg (x₁ x₂ : MetricCone Y) : 0 ≤ coneDist x₁ x₂ := by
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => exact le_rfl
    | ray _ r₂ hr₂ => exact hr₂.le
  | ray y₁ r₁ hr₁ =>
    cases x₂ with
    | vertex => exact hr₁.le
    | ray y₂ r₂ hr₂ => exact Real.sqrt_nonneg _

/-- `Metric.coneDist` vanishes on the diagonal. -/
lemma coneDist_self (x : MetricCone Y) : coneDist x x = 0 := by
  cases x with
  | vertex => rfl
  | ray y r hr =>
    rw [coneDist_ray_ray, coneAngle_self, Real.cos_zero]
    have h0 : r ^ 2 + r ^ 2 - 2 * r * r * 1 = 0 := by ring
    rw [h0, Real.sqrt_zero]

/-- Symmetry of `Metric.coneDist`. -/
lemma coneDist_comm (x₁ x₂ : MetricCone Y) : coneDist x₁ x₂ = coneDist x₂ x₁ := by
  cases x₁ with
  | vertex =>
    cases x₂ <;> rfl
  | ray y₁ r₁ hr₁ =>
    cases x₂ with
    | vertex => rfl
    | ray y₂ r₂ hr₂ =>
      rw [coneDist_ray_ray, coneDist_ray_ray, coneAngle_comm]
      ring_nf

/-- Lower bound $|r_1 - r_2| \le \text{coneDist}((y_1, r_1), (y_2, r_2))$. -/
lemma abs_sub_le_coneDist_ray_ray (y₁ y₂ : Y) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    |r₁ - r₂| ≤ coneDist (.ray y₁ r₁ h₁) (.ray y₂ r₂ h₂) := by
  rw [coneDist_ray_ray, ← Real.sqrt_sq_eq_abs (r₁ - r₂)]
  exact Real.sqrt_le_sqrt (abs_sub_sq_le_lawOfCosines h₁.le h₂.le)

/-- Upper bound $\text{coneDist}((y_1, r_1), (y_2, r_2)) \le r_1 + r_2$. -/
lemma coneDist_ray_ray_le_add (y₁ y₂ : Y) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    coneDist (.ray y₁ r₁ h₁) (.ray y₂ r₂ h₂) ≤ r₁ + r₂ := by
  rw [coneDist_ray_ray, ← Real.sqrt_sq (add_pos h₁ h₂).le]
  exact Real.sqrt_le_sqrt (lawOfCosines_le_add_sq h₁.le h₂.le)

/-- Triangle inequality for `Metric.coneDist`. -/
theorem coneDist_triangle (x₁ x₂ x₃ : MetricCone Y) :
    coneDist x₁ x₃ ≤ coneDist x₁ x₂ + coneDist x₂ x₃ := by
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex =>
      rw [coneDist_vertex_vertex, zero_add]
    | ray y₂ r₂ h₂ =>
      cases x₃ with
      | vertex => simp [h₂.le]
      | ray y₃ r₃ h₃ =>
        simp only [coneDist_vertex_ray]
        have hsub : r₃ - r₂ ≤ |r₂ - r₃| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith [abs_sub_le_coneDist_ray_ray y₂ y₃ h₂ h₃]
  | ray y₁ r₁ h₁ =>
    cases x₃ with
    | vertex =>
      cases x₂ with
      | vertex => simp
      | ray y₂ r₂ h₂ =>
        simp only [coneDist_ray_vertex]
        have hsub : r₁ - r₂ ≤ |r₁ - r₂| := le_abs_self _
        linarith [abs_sub_le_coneDist_ray_ray y₁ y₂ h₁ h₂]
    | ray y₃ r₃ h₃ =>
      cases x₂ with
      | vertex => exact coneDist_ray_ray_le_add y₁ y₃ h₁ h₃
      | ray y₂ r₂ h₂ =>
        simp only [coneDist_ray_ray]
        set θ₁₂ := coneAngle y₁ y₂
        set θ₂₃ := coneAngle y₂ y₃
        set θ₁₃ := coneAngle y₁ y₃
        have htri : θ₁₃ ≤ θ₁₂ + θ₂₃ := coneAngle_triangle y₁ y₂ y₃
        by_cases hsum : θ₁₂ + θ₂₃ ≤ Real.pi
        · have hcos : Real.cos (θ₁₂ + θ₂₃) ≤ Real.cos θ₁₃ :=
            Real.strictAntiOn_cos.antitoneOn (coneAngle_mem_Icc y₁ y₃)
              ⟨add_nonneg (coneAngle_nonneg y₁ y₂) (coneAngle_nonneg y₂ y₃), hsum⟩ htri
          have hrad : r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos θ₁₃ ≤
              r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (θ₁₂ + θ₂₃) := by
            have h2 : 0 ≤ 2 * r₁ * r₃ := by positivity
            nlinarith
          exact (Real.sqrt_le_sqrt hrad).trans (sqrt_lawOfCosines_add_le r₁ r₂ r₃ θ₁₂ θ₂₃)
        · have hsum_gt : Real.pi < θ₁₂ + θ₂₃ := not_le.1 hsum
          set θ₂₃' := Real.pi - θ₁₂
          have hmem' : θ₂₃' ∈ Icc 0 Real.pi :=
            ⟨sub_nonneg.2 (coneAngle_le_pi y₁ y₂), by linarith [coneAngle_nonneg y₁ y₂]⟩
          have hle' : θ₂₃' ≤ θ₂₃ := by linarith
          have hcos' : Real.cos θ₂₃ ≤ Real.cos θ₂₃' :=
            Real.strictAntiOn_cos.antitoneOn hmem' (coneAngle_mem_Icc y₂ y₃) hle'
          have hrad₂₃ : r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * Real.cos θ₂₃' ≤
              r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * Real.cos θ₂₃ := by
            have h2 : 0 ≤ 2 * r₂ * r₃ := by positivity
            nlinarith
          have hadd_pi : θ₁₂ + θ₂₃' = Real.pi := by simp [θ₂₃']
          have h13_le : Real.sqrt (r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos θ₁₃) ≤ r₁ + r₃ :=
            coneDist_ray_ray_le_add y₁ y₃ h₁ h₃
          have hpi_eq : r₁ + r₃ =
              Real.sqrt (r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (θ₁₂ + θ₂₃')) := by
            rw [hadd_pi, Real.cos_pi, ← Real.sqrt_sq (add_pos h₁ h₃).le]
            congr 1
            ring
          exact h13_le.trans <| hpi_eq ▸
            (sqrt_lawOfCosines_add_le r₁ r₂ r₃ θ₁₂ θ₂₃').trans
              (add_le_add le_rfl (Real.sqrt_le_sqrt hrad₂₃))

private lemma coneAngle_eq_zero_of_lawOfCosines_eq_abs_sub {y₁ y₂ : Y} {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h : Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂)) = |r₁ - r₂|) :
    coneAngle y₁ y₂ = 0 := by
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (lawOfCosines_radicand_nonneg h₁.le h₂.le), sq_abs] at hsq
  have hmul : 2 * r₁ * r₂ * (1 - Real.cos (coneAngle y₁ y₂)) = 0 := by linarith
  have hcos : Real.cos (coneAngle y₁ y₂) = 1 := by
    have hpos : 2 * r₁ * r₂ ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 hmul).resolve_left hpos]
  exact Real.injOn_cos (coneAngle_mem_Icc y₁ y₂) ⟨le_rfl, Real.pi_nonneg⟩ (by simpa using hcos)

/-- In the metric cone over a metric space, zero cone distance implies equality. -/
theorem eq_of_coneDist_eq_zero {Z : Type u} [MetricSpace Z] {x₁ x₂ : MetricCone Z}
    (h : coneDist x₁ x₂ = 0) : x₁ = x₂ := by
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => rfl
    | ray y₂ r₂ h₂ =>
      simp only [coneDist_vertex_ray] at h
      linarith
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex =>
      simp only [coneDist_ray_vertex] at h
      linarith
    | ray y₂ r₂ h₂ =>
      have habs : |r₁ - r₂| ≤ 0 := h ▸ abs_sub_le_coneDist_ray_ray y₁ y₂ h₁ h₂
      have hr : r₁ = r₂ := sub_eq_zero.1 (abs_nonpos_iff.1 habs)
      subst hr
      rw [coneDist_ray_ray] at h
      have hang : coneAngle y₁ y₂ = 0 :=
        coneAngle_eq_zero_of_lawOfCosines_eq_abs_sub h₁ h₁ (by simpa using h)
      have hy : y₁ = y₂ := (coneAngle_eq_zero_iff y₁ y₂).1 hang
      subst hy
      rfl

end ConeDist

namespace MetricCone

/-- Canonical pseudometric space structure on `Metric.MetricCone Y` when `Y` is a pseudometric
space. -/
noncomputable instance instPseudoMetricSpace {Y : Type u} [PseudoMetricSpace Y] :
    PseudoMetricSpace (MetricCone Y) where
  dist := coneDist
  dist_self := coneDist_self
  dist_comm := coneDist_comm
  dist_triangle := coneDist_triangle

/-- Canonical metric space structure on `Metric.MetricCone Y` when `Y` is a metric space. -/
noncomputable instance instMetricSpace {Y : Type u} [MetricSpace Y] :
    MetricSpace (MetricCone Y) :=
  { instPseudoMetricSpace with
    eq_of_dist_eq_zero := eq_of_coneDist_eq_zero }

section PseudoMetricAPI

variable {Y : Type u} [PseudoMetricSpace Y]

/-- Definitional formula for `dist` on `Metric.MetricCone Y`. -/
lemma dist_def (x₁ x₂ : MetricCone Y) : dist x₁ x₂ = coneDist x₁ x₂ :=
  rfl

/-- Distance from `MetricCone.vertex` to itself is $0$. -/
lemma dist_vertex_self : dist (vertex : MetricCone Y) vertex = 0 :=
  dist_self _

/-- Distance from `MetricCone.vertex` to `MetricCone.ray y r hr` is $r$. -/
@[simp, grind =]
lemma dist_vertex_ray (y : Y) (r : ℝ) (hr : 0 < r) :
    dist (vertex : MetricCone Y) (ray y r hr) = r :=
  rfl

/-- Distance from `MetricCone.ray y r hr` to `MetricCone.vertex` is $r$. -/
@[simp, grind =]
lemma dist_ray_vertex (y : Y) (r : ℝ) (hr : 0 < r) :
    dist (ray y r hr) (vertex : MetricCone Y) = r :=
  rfl

/-- Distance from `MetricCone.vertex` to any point equals its radial coordinate. -/
@[simp, grind =]
lemma dist_vertex_left (x : MetricCone Y) : dist vertex x = x.rad := by
  cases x <;> rfl

/-- Distance from any point to `MetricCone.vertex` equals its radial coordinate. -/
@[simp, grind =]
lemma dist_left_vertex (x : MetricCone Y) : dist x vertex = x.rad := by
  cases x <;> rfl

/-- Law-of-cosines formula for the distance between two ray points in `Metric.MetricCone Y`. -/
lemma dist_ray_ray (y₁ y₂ : Y) (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (ray y₁ r₁ h₁) (ray y₂ r₂ h₂) =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂)) :=
  rfl

/-- Distance between two points on the same ray equals the absolute difference of their radii. -/
@[simp, grind =]
lemma dist_ray_same_dir (y : Y) (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (ray y r₁ h₁) (ray y r₂ h₂) = |r₁ - r₂| := by
  rw [dist_ray_ray, coneAngle_self, Real.cos_zero]
  have hsq : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * 1 = (r₁ - r₂) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Lower bound $|x_1.\mathrm{rad} - x_2.\mathrm{rad}| \le d(x_1, x_2)$ on `Metric.MetricCone Y`. -/
lemma abs_sub_rad_le_dist (x₁ x₂ : MetricCone Y) :
    |x₁.rad - x₂.rad| ≤ dist x₁ x₂ := by
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => simp
    | ray y₂ r₂ h₂ => simp [abs_of_pos h₂]
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex => simp [abs_of_pos h₁]
    | ray y₂ r₂ h₂ => exact abs_sub_le_coneDist_ray_ray y₁ y₂ h₁ h₂

/-- Upper bound $d(x_1, x_2) \le x_1.\mathrm{rad} + x_2.\mathrm{rad}$ on `Metric.MetricCone Y`. -/
lemma dist_le_add_rad (x₁ x₂ : MetricCone Y) :
    dist x₁ x₂ ≤ x₁.rad + x₂.rad := by
  cases x₁ with
  | vertex => cases x₂ <;> simp
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex => simp
    | ray y₂ r₂ h₂ => exact coneDist_ray_ray_le_add y₁ y₂ h₁ h₂

/-- Two ray points achieve the maximal sum distance $r_1 + r_2$ iff their cone angle is $\pi$. -/
lemma dist_ray_ray_eq_add_iff {y₁ y₂ : Y} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (ray y₁ r₁ h₁) (ray y₂ r₂ h₂) = r₁ + r₂ ↔ coneAngle y₁ y₂ = Real.pi := by
  rw [dist_ray_ray]
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (lawOfCosines_radicand_nonneg h₁.le h₂.le)] at hsq
    have hmul : 2 * r₁ * r₂ * (1 + Real.cos (coneAngle y₁ y₂)) = 0 := by linarith
    have hcos : Real.cos (coneAngle y₁ y₂) = -1 := by
      have hpos : 2 * r₁ * r₂ ≠ 0 := by positivity
      linarith [(mul_eq_zero.1 hmul).resolve_left hpos]
    exact Real.injOn_cos (coneAngle_mem_Icc y₁ y₂) ⟨Real.pi_nonneg, le_rfl⟩
      (by simpa [Real.cos_pi] using hcos)
  · intro h
    rw [h, Real.cos_pi, ← Real.sqrt_sq (add_pos h₁ h₂).le]
    congr 1
    ring

end PseudoMetricAPI

section MetricAPI

variable {Y : Type u} [MetricSpace Y]

/-- In the metric cone over a metric space, two ray points achieve distance $|r_1 - r_2|$ iff they
lie on the same ray ($y_1 = y_2$). -/
lemma dist_ray_ray_eq_abs_sub_iff {y₁ y₂ : Y} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (ray y₁ r₁ h₁) (ray y₂ r₂ h₂) = |r₁ - r₂| ↔ y₁ = y₂ := by
  constructor
  · intro h
    rw [dist_ray_ray] at h
    exact (coneAngle_eq_zero_iff y₁ y₂).1 (coneAngle_eq_zero_of_lawOfCosines_eq_abs_sub h₁ h₂ h)
  · rintro rfl
    exact dist_ray_same_dir y₁ r₁ r₂ h₁ h₂

end MetricAPI

end MetricCone

/-! ### Radial Scaling -/

section ConeScale

variable {Y : Type u}

/-- Radial scaling on `Metric.MetricCone Y`: multiplies radii by `t` when `0 < t`, fixes `vertex`,
and collapses to `vertex` when `t ≤ 0`. -/
noncomputable def coneScale (t : ℝ) : MetricCone Y → MetricCone Y
  | .vertex => .vertex
  | .ray y r hr => if ht : 0 < t then .ray y (t * r) (mul_pos ht hr) else .vertex

/-- Definitional formula for `Metric.coneScale`. -/
lemma coneScale_def (t : ℝ) (x : MetricCone Y) :
    coneScale t x =
      match x with
      | .vertex => .vertex
      | .ray y r hr => if ht : 0 < t then .ray y (t * r) (mul_pos ht hr) else .vertex := by
  cases x <;> rfl

/-- Radial scaling fixes `MetricCone.vertex`. -/
@[simp, grind =]
lemma coneScale_vertex (t : ℝ) : coneScale t (.vertex : MetricCone Y) = .vertex :=
  rfl

/-- Radial scaling by $0$ collapses every point to `MetricCone.vertex`. -/
@[simp, grind =]
lemma coneScale_zero (x : MetricCone Y) : coneScale 0 x = .vertex := by
  cases x with
  | vertex => rfl
  | ray y r hr => simp [coneScale]

/-- Radial scaling by any nonpositive factor collapses every point to `MetricCone.vertex`. -/
lemma coneScale_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : MetricCone Y) :
    coneScale t x = .vertex := by
  cases x with
  | vertex => rfl
  | ray y r hr => simp [coneScale, not_lt.2 ht]

/-- Radial scaling of a positive-radius ray point by a positive factor $t > 0$. -/
@[simp, grind =]
lemma coneScale_ray {t : ℝ} (ht : 0 < t) (y : Y) (r : ℝ) (hr : 0 < r) :
    coneScale t (.ray y r hr) = .ray y (t * r) (mul_pos ht hr) :=
  dite_eq_left ht

/-- Radial scaling by $1$ is the identity on `Metric.MetricCone Y`. -/
@[simp, grind =]
lemma coneScale_one (x : MetricCone Y) : coneScale 1 x = x := by
  cases x with
  | vertex => rfl
  | ray y r hr => simp [coneScale_ray zero_lt_one]

/-- Multiplicative composition law for nonnegative radial scalings. -/
lemma coneScale_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : MetricCone Y) :
    coneScale s (coneScale t x) = coneScale (s * t) x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  cases x with
  | vertex => rfl
  | ray y r hr =>
    simp only [coneScale_ray ht_pos, coneScale_ray hs_pos,
      coneScale_ray (mul_pos hs_pos ht_pos), mul_assoc]

/-- Radial coordinate scales linearly under nonnegative `Metric.coneScale`. -/
lemma rad_coneScale {t : ℝ} (ht : 0 ≤ t) (x : MetricCone Y) :
    (coneScale t x).rad = t * x.rad := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  cases x with
  | vertex => simp
  | ray y r hr => simp [ht_pos]

variable [PseudoMetricSpace Y]

/-- For every $t \ge 0$, `Metric.coneScale t` scales distances by $t$. -/
theorem dist_coneScale {t : ℝ} (ht : 0 ≤ t) (x₁ x₂ : MetricCone Y) :
    dist (coneScale t x₁) (coneScale t x₂) = t * dist x₁ x₂ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => simp
    | ray y₂ r₂ h₂ => simp [ht_pos]
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex => simp [ht_pos]
    | ray y₂ r₂ h₂ =>
      simp only [coneScale_ray ht_pos, MetricCone.dist_ray_ray]
      have hfac :
          (t * r₁) ^ 2 + (t * r₂) ^ 2 - 2 * (t * r₁) * (t * r₂) * Real.cos (coneAngle y₁ y₂) =
            t ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂)) := by
        ring
      rw [hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- Distance from `MetricCone.vertex` scales by $t$ under `Metric.coneScale t` for $t \ge 0$. -/
lemma dist_vertex_coneScale {t : ℝ} (ht : 0 ≤ t) (x : MetricCone Y) :
    dist (.vertex : MetricCone Y) (coneScale t x) = t * dist (.vertex : MetricCone Y) x := by
  simpa only [coneScale_vertex] using dist_coneScale ht .vertex x

/-- For $t : \mathbb{R}_{\ge 0}$, `Metric.coneScale t` is $t$-Lipschitz. -/
lemma lipschitzWith_coneScale (t : ℝ≥0) :
    LipschitzWith t (coneScale (t : ℝ) : MetricCone Y → MetricCone Y) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ (dist_coneScale t.val_nonneg x₁ x₂).le

end ConeScale

/-! ### Geodesic Rays and Uniqueness -/

section GeodesicRays

variable {Y : Type u}

/-- The radial ray $\gamma_y : \mathbb{R} \to \mathrm{MetricCone}(Y)$ starting at `vertex` for
$t \le 0$ and moving along direction $y$ at unit speed for $t > 0$. -/
noncomputable def coneGeodesicRay (y : Y) (t : ℝ) : MetricCone Y :=
  if h : 0 < t then .ray y t h else .vertex

/-- Definitional formula for `Metric.coneGeodesicRay`. -/
lemma coneGeodesicRay_def (y : Y) (t : ℝ) :
    coneGeodesicRay y t = if h : 0 < t then .ray y t h else .vertex :=
  rfl

/-- At $t = 0$, `Metric.coneGeodesicRay` equals `MetricCone.vertex`. -/
@[simp, grind =]
lemma coneGeodesicRay_zero (y : Y) : coneGeodesicRay y 0 = .vertex :=
  dite_eq_right (lt_irrefl 0)

/-- For $t \le 0$, `Metric.coneGeodesicRay` equals `MetricCone.vertex`. -/
lemma coneGeodesicRay_of_nonpos {y : Y} {t : ℝ} (ht : t ≤ 0) :
    coneGeodesicRay y t = .vertex :=
  dite_eq_right (not_lt.2 ht)

/-- For $t > 0$, `Metric.coneGeodesicRay y t` equals `MetricCone.ray y t ht`. -/
@[simp, grind =]
lemma coneGeodesicRay_of_pos (y : Y) {t : ℝ} (ht : 0 < t) :
    coneGeodesicRay y t = .ray y t ht :=
  dite_eq_left ht

/-- Radial scaling moves points along `Metric.coneGeodesicRay`. -/
lemma coneScale_coneGeodesicRay {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Y) :
    coneScale s (coneGeodesicRay y t) = coneGeodesicRay y (s * t) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  simp [hs_pos, ht_pos, mul_pos hs_pos ht_pos]

/-- `Metric.coneGeodesicRay y` is an isometric embedding of $[0, \infty)$ into
`Metric.MetricCone Y`. -/
theorem dist_coneGeodesicRay [PseudoMetricSpace Y] (y : Y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (coneGeodesicRay y s) (coneGeodesicRay y t) = |s - t| := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · simp [ht_pos, abs_of_pos ht_pos]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hs_pos, abs_of_pos hs_pos]
    · simp [hs_pos, ht_pos]

/-- For every ray point $(y, r)$, the reparametrized ray $t \mapsto \text{coneGeodesicRay}(y, t r)$
is a `TauCeti.IsGeodesicSegment` from `vertex` to `ray y r hr`. -/
theorem isGeodesicSegment_coneGeodesicRay [PseudoMetricSpace Y] (y : Y) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsGeodesicSegment (fun t ↦ coneGeodesicRay y (t * r)) .vertex (.ray y r hr) where
  source := by simp
  target := by simp [hr]
  dist_eq s hs t ht := by
    rw [dist_coneGeodesicRay y (mul_nonneg hs.1 hr.le) (mul_nonneg ht.1 hr.le),
      MetricCone.dist_vertex_ray, ← sub_mul, abs_mul, abs_of_pos hr]

/-- Uniqueness of intermediate points on radial rays in the metric cone over a metric space: if
$0 < t < r$ and $z$ lies at distance $t$ from `vertex` and $r - t$ from `ray y r hr`, then
$z = \mathrm{ray}(y, t)$. -/
theorem eq_ray_of_dist_vertex_eq [MetricSpace Y] {y : Y} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (htr : t < r) {z : MetricCone Y} (hz1 : dist (.vertex : MetricCone Y) z = t)
    (hz2 : dist z (.ray y r hr) = r - t) :
    z = .ray y t ht := by
  cases z with
  | vertex =>
    simp only [MetricCone.dist_vertex_self] at hz1
    linarith
  | ray y' r' hr' =>
    simp only [MetricCone.dist_vertex_ray] at hz1
    subst hz1
    have habs : dist (MetricCone.ray y' r' hr') (.ray y r hr) = |r' - r| := by
      rw [hz2, abs_sub_comm, abs_of_pos (sub_pos.2 htr)]
    have hy : y' = y := (MetricCone.dist_ray_ray_eq_abs_sub_iff hr' hr).1 habs
    subst hy
    rfl

/-- Uniqueness of constant-speed minimizing geodesic segments from `vertex` to any ray point
`ray y r hr` in the metric cone over a metric space. -/
theorem IsGeodesicSegment.eqOn_coneGeodesicRay [MetricSpace Y] {γ : ℝ → MetricCone Y} {y : Y}
    {r : ℝ} (hr : 0 < r) (hγ : TauCeti.IsGeodesicSegment γ .vertex (.ray y r hr)) :
    EqOn γ (fun t ↦ coneGeodesicRay y (t * r)) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hγ.source]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [hγ.target, hr]
  have htr0 : 0 < t * r := mul_pos ht0 hr
  have htr : t * r < r := (mul_lt_iff_lt_one_left hr).2 ht1
  have hz1 : dist (.vertex : MetricCone Y) (γ t) = t * r := by
    simpa [MetricCone.dist_vertex_ray] using hγ.dist_source_apply ht
  have hz2 : dist (γ t) (.ray y r hr) = r - t * r := by
    have h := hγ.dist_apply_target ht
    rw [MetricCone.dist_vertex_ray] at h
    linarith
  dsimp only
  rw [coneGeodesicRay_of_pos y htr0]
  exact eq_ray_of_dist_vertex_eq hr htr0 htr hz1 hz2

end GeodesicRays

/-! ### Functoriality and Isometry Preservation -/

namespace MetricCone

section Functor

variable {Y₁ : Type u} {Y₂ : Type v} {Y₃ : Type w}

/-- Functorial action of `f : Y₁ → Y₂` on `Metric.MetricCone`. -/
def map (f : Y₁ → Y₂) : MetricCone Y₁ → MetricCone Y₂
  | vertex => vertex
  | ray y r hr => ray (f y) r hr

/-- `MetricCone.map` sends `vertex` to `vertex`. -/
@[simp, grind =]
lemma map_vertex (f : Y₁ → Y₂) : map f vertex = vertex :=
  rfl

/-- `MetricCone.map` sends `ray y r hr` to `ray (f y) r hr`. -/
@[simp, grind =]
lemma map_ray (f : Y₁ → Y₂) (y : Y₁) (r : ℝ) (hr : 0 < r) :
    map f (ray y r hr) = ray (f y) r hr :=
  rfl

/-- `MetricCone.map id` is the identity on `Metric.MetricCone`. -/
@[simp, grind =]
lemma map_id (x : MetricCone Y₁) : map id x = x := by
  cases x <;> rfl

/-- Composition law for `MetricCone.map`. -/
lemma map_comp (g : Y₂ → Y₃) (f : Y₁ → Y₂) (x : MetricCone Y₁) :
    map (g ∘ f) x = map g (map f x) := by
  cases x <;> rfl

/-- `MetricCone.map` commutes with `Metric.coneScale`. -/
lemma map_coneScale (f : Y₁ → Y₂) (t : ℝ) (x : MetricCone Y₁) :
    map f (coneScale t x) = coneScale t (map f x) := by
  cases x with
  | vertex => simp
  | ray y r hr =>
    by_cases ht : 0 < t
    · simp [ht]
    · simp [coneScale_of_nonpos (not_lt.1 ht)]

/-- `MetricCone.map` commutes with `Metric.coneGeodesicRay`. -/
lemma map_coneGeodesicRay (f : Y₁ → Y₂) (y : Y₁) (t : ℝ) :
    map f (coneGeodesicRay y t) = coneGeodesicRay (f y) t := by
  by_cases ht : 0 < t
  · simp [ht]
  · simp [coneGeodesicRay_of_nonpos (not_lt.1 ht)]

/-- `MetricCone.map` preserves injectivity. -/
lemma map_injective {f : Y₁ → Y₂} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x₁ x₂ h
  cases x₁ with
  | vertex => cases x₂ <;> simp at h ⊢
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex => simp at h
    | ray y₂ r₂ h₂ =>
      simp only [map_ray, ray_inj] at h
      simp [hf h.1, h.2]

/-- `MetricCone.map` preserves surjectivity. -/
lemma map_surjective {f : Y₁ → Y₂} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  intro x
  cases x with
  | vertex => exact ⟨vertex, rfl⟩
  | ray y₂ r hr =>
    obtain ⟨y₁, rfl⟩ := hf y₂
    exact ⟨ray y₁ r hr, rfl⟩

end Functor

end MetricCone

section IsometryFunctor

variable {Y₁ : Type u} {Y₂ : Type v} [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]

/-- A $1$-Lipschitz map induces a $1$-Lipschitz map between metric cones. -/
theorem _root_.LipschitzWith.metricCone_map {f : Y₁ → Y₂} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (MetricCone.map f) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  cases x₁ with
  | vertex => cases x₂ <;> simp
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex => simp
    | ray y₂ r₂ h₂ =>
      simp only [MetricCone.map_ray, MetricCone.dist_ray_ray]
      have hdist : dist (f y₁) (f y₂) ≤ dist y₁ y₂ := by
        simpa using hf.dist_le_mul y₁ y₂
      have hang : coneAngle (f y₁) (f y₂) ≤ coneAngle y₁ y₂ :=
        min_le_min_right Real.pi hdist
      have hcos : Real.cos (coneAngle y₁ y₂) ≤ Real.cos (coneAngle (f y₁) (f y₂)) :=
        Real.strictAntiOn_cos.antitoneOn (coneAngle_mem_Icc (f y₁) (f y₂))
          (coneAngle_mem_Icc y₁ y₂) hang
      refine Real.sqrt_le_sqrt ?_
      have h2 : 0 ≤ 2 * r₁ * r₂ := by positivity
      nlinarith

/-- An isometry `f : Y₁ → Y₂` induces an isometry
`MetricCone.map f : MetricCone Y₁ → MetricCone Y₂`. -/
theorem _root_.Isometry.metricCone_map {f : Y₁ → Y₂} (hf : Isometry f) :
    Isometry (MetricCone.map f) := by
  refine isometry_iff_dist_eq.2 fun x₁ x₂ ↦ ?_
  cases x₁ with
  | vertex => cases x₂ <;> simp
  | ray y₁ r₁ h₁ =>
    cases x₂ with
    | vertex => simp
    | ray y₂ r₂ h₂ => simp [MetricCone.dist_ray_ray, hf.coneAngle_eq]

/-- An isometric equivalence `Y₁ ≃ᵢ Y₂` induces an isometric equivalence
`MetricCone Y₁ ≃ᵢ MetricCone Y₂`. -/
noncomputable def MetricCone.isometryEquiv (e : Y₁ ≃ᵢ Y₂) :
    MetricCone Y₁ ≃ᵢ MetricCone Y₂ where
  toFun := MetricCone.map e
  invFun := MetricCone.map e.symm
  left_inv x := by
    cases x with
    | vertex => rfl
    | ray y r hr => simp
  right_inv x := by
    cases x with
    | vertex => rfl
    | ray y r hr => simp
  isometry_toFun := e.isometry.metricCone_map

/-- Forward evaluation of `Metric.MetricCone.isometryEquiv`. -/
@[simp, grind =]
lemma MetricCone.isometryEquiv_apply (e : Y₁ ≃ᵢ Y₂) (x : MetricCone Y₁) :
    MetricCone.isometryEquiv e x = MetricCone.map e x :=
  rfl

/-- Inverse evaluation of `Metric.MetricCone.isometryEquiv`. -/
@[simp, grind =]
lemma MetricCone.isometryEquiv_symm_apply (e : Y₁ ≃ᵢ Y₂) (x : MetricCone Y₂) :
    (MetricCone.isometryEquiv e).symm x = MetricCone.map e.symm x :=
  rfl

end IsometryFunctor

/-! ### Nontrivial Tripod, Non-Tripod, and Sharpness Witnesses -/

section Witnesses

/-- Whenever two directions $y_1, y_2$ in a pseudometric space satisfy $\pi \le d(y_1, y_2)$,
rays in those directions meet at the vertex at the maximal sum distance $r_1 + r_2$. -/
theorem dist_ray_ray_eq_add_of_pi_le_dist {Y : Type u} [PseudoMetricSpace Y] {y₁ y₂ : Y}
    (hy : Real.pi ≤ dist y₁ y₂) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) = r₁ + r₂ :=
  (MetricCone.dist_ray_ray_eq_add_iff h₁ h₂).2 ((coneAngle_eq_pi_iff y₁ y₂).2 hy)

/-- Concrete `[Nontrivial]` tripod witness in `Metric.MetricCone (EuclideanSpace ℝ (Fin 2))`:
three directions $(0, 0)$, $(4, 0)$, and $(0, 4)$ lie at pairwise distances at least $4 > \pi$, so
their rays form a genuine metric tripod and `Metric.coneScale 2` doubles all pairwise distances. -/
theorem exists_tripod_witness_euclideanPlane :
    ∃ (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : Fin 3 → MetricCone (EuclideanSpace ℝ (Fin 2))),
      Nontrivial (MetricCone (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ i, x i = .ray (p i) ((i : ℝ) + 1) (by positivity)) ∧
      (∀ i j, i ≠ j →
        dist (x i) (x j) = ((i : ℝ) + 1) + ((j : ℝ) + 1) ∧
          dist (coneScale 2 (x i)) (coneScale 2 (x j)) = 2 * dist (x i) (x j)) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]]
  let x : Fin 3 → MetricCone (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ .ray (p i) ((i : ℝ) + 1) (by positivity)
  have hpi : ∀ i j : Fin 3, i ≠ j → Real.pi ≤ dist (p i) (p j) := by
    have h4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h01 : dist (p 0) (p 1) = 4 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      norm_num [p]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h02 : dist (p 0) (p 2) = 4 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      norm_num [p]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h12 : 4 ≤ dist (p 1) (p 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      norm_num [p]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h4.trans h01.symm.le
    · exact h4.trans h02.symm.le
    · rw [dist_comm]; exact h4.trans h01.symm.le
    · exact absurd rfl hij
    · exact h4.trans h12
    · rw [dist_comm]; exact h4.trans h02.symm.le
    · rw [dist_comm]; exact h4.trans h12
    · exact absurd rfl hij
  refine ⟨p, x, inferInstance, fun _ ↦ rfl, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · exact dist_ray_ray_eq_add_of_pi_le_dist (hpi i j hij) (by positivity) (by positivity)
  · exact dist_coneScale (by norm_num : (0 : ℝ) ≤ 2) (x i) (x j)

/-- Concrete `[Nontrivial]` non-tripod witness in `Metric.MetricCone ℝ`: directions $0$ and $1$
have cone angle $1 < \pi$, so unit-radius rays along $0$ and $1$ have distance strictly less than
$2$. -/
theorem exists_nonTripod_witness_real :
    ∃ x₁ x₂ : MetricCone ℝ,
      dist (.vertex : MetricCone ℝ) x₁ = 1 ∧
      dist (.vertex : MetricCone ℝ) x₂ = 1 ∧
      dist x₁ x₂ < 2 := by
  refine ⟨.ray 0 1 one_pos, .ray 1 1 one_pos, rfl, rfl, ?_⟩
  rw [MetricCone.dist_ray_ray]
  have hlt : coneAngle (0 : ℝ) 1 < Real.pi := by
    rw [coneAngle_def, Real.dist_eq]
    norm_num
    linarith [Real.pi_gt_three]
  have hcos : -1 < Real.cos (coneAngle (0 : ℝ) 1) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨coneAngle_nonneg _ _, hlt.le⟩ ⟨Real.pi_nonneg, le_rfl⟩ hlt
  have hrad : (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (coneAngle (0 : ℝ) 1) < 2 ^ 2 := by
    linarith
  calc
    Real.sqrt (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (coneAngle (0 : ℝ) 1)) < Real.sqrt (2 ^ 2) :=
      Real.sqrt_lt_sqrt (lawOfCosines_radicand_nonneg zero_le_one zero_le_one) hrad
    _ = 2 := Real.sqrt_sq zero_le_two

/-- Sharpness witness for $t \ge 0$ in `Metric.dist_coneScale`: negative scaling $t = -1$
collapses every point to `MetricCone.vertex`, failing
$d(S_{-1} x_1, S_{-1} x_2) = (-1)\, d(x_1, x_2)$ for distinct points. -/
theorem coneScale_neg_one_witness :
    ∃ x₁ x₂ : MetricCone ℝ,
      dist (coneScale (-1) x₁) (coneScale (-1) x₂) ≠ (-1) * dist x₁ x₂ := by
  refine ⟨.vertex, .ray 0 1 one_pos, ?_⟩
  rw [coneScale_of_nonpos (by norm_num), coneScale_of_nonpos (by norm_num), dist_self,
    MetricCone.dist_vertex_ray]
  norm_num

end Witnesses

end Metric
