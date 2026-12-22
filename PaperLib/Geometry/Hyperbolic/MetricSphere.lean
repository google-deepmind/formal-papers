module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic

import PaperLib.Geometry.Hyperbolic.UpperHalfSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Metric Spheres and Euclidean–Hyperbolic Sphere Dictionary in Upper Half-Space

This module defines the intrinsic Riemannian distance `TauCeti.UpperHalfSpace.hyperbolicDist`,
hyperbolic metric spheres `TauCeti.UpperHalfSpace.hyperbolicSphere`, and upper half-space Euclidean
spheres `TauCeti.UpperHalfSpace.euclideanUpperSphere` on `TauCeti.UpperHalfSpace E` over a real
inner product space `E`. We establish Stahl's exact bidirectional dictionary between Euclidean
spheres contained in the open upper half-space and hyperbolic metric spheres, prove uniqueness of
both hyperbolic and Euclidean sphere centers and radii, construct affinely independent
`(d + 2)`-point configurations on every positive-radius sphere in finite dimension, and prove smooth
recovery of Euclidean and hyperbolic sphere parameters from `C^m` spherical sections.

## Main declarations

* `TauCeti.UpperHalfSpace.hyperbolicDist`: intrinsic Riemannian distance on `UpperHalfSpace E`,
  together with metric axioms, Riemannian isometry invariance `hyperbolicDist_isom_apply`, and
  closed-form formulas `cosh_hyperbolicDist_eq` and `hyperbolicDist_eq_arcosh`.
* `TauCeti.UpperHalfSpace.hyperbolicSphere`, `TauCeti.UpperHalfSpace.euclideanUpperSphere`:
  intrinsic hyperbolic spheres and Euclidean spheres in `UpperHalfSpace E`, with bridge
  `hyperbolicSphere_eq_metricSphere` to `Metric.sphere`.
* `TauCeti.UpperHalfSpace.ambientSphere_subset_upperHalfSpaceOpens_iff`: a Euclidean sphere of
  nonnegative radius `r` centered at `(c, k)` lies in `upperHalfSpaceOpens E` iff `r < k`, with
  boundary sharpness witness `not_ambientSphere_subset_upperHalfSpaceOpens_one`.
* `TauCeti.UpperHalfSpace.sqrt_sq_sub_sq_pos`,
  `TauCeti.UpperHalfSpace.half_log_add_div_sub_nonneg`,
  `TauCeti.UpperHalfSpace.half_log_add_div_sub_pos_iff`,
  `TauCeti.UpperHalfSpace.euclideanUpperSphere_eq_hyperbolicSphere`,
  `TauCeti.UpperHalfSpace.euclideanUpperSphere_zero_eq_hyperbolicSphere`:
  Euclidean-to-hyperbolic sphere dictionary.
* `TauCeti.UpperHalfSpace.mul_sinh_nonneg`, `TauCeti.UpperHalfSpace.mul_sinh_pos_iff`,
  `TauCeti.UpperHalfSpace.mul_sinh_lt_mul_cosh`,
  `TauCeti.UpperHalfSpace.sqrt_mul_cosh_sq_sub_mul_sinh_sq`,
  `TauCeti.UpperHalfSpace.half_log_mul_cosh_add_div_sub_mul_sinh`,
  `TauCeti.UpperHalfSpace.hyperbolicSphere_eq_euclideanUpperSphere`:
  hyperbolic-to-Euclidean sphere dictionary.
* `TauCeti.UpperHalfSpace.euclideanUpperSphere_eq_iff`,
  `TauCeti.UpperHalfSpace.hyperbolicSphere_eq_iff`:
  uniqueness of Euclidean and hyperbolic sphere centers and radii.
* `TauCeti.UpperHalfSpace.exists_linearIndependent_mem_euclideanUpperSphere`,
  `TauCeti.UpperHalfSpace.exists_basis_mem_euclideanUpperSphere`:
  affinely independent `(d + 2)`-point configurations on finite-dimensional spheres.
* `TauCeti.UpperHalfSpace.contDiffAt_sphere_params_of_sections`:
  `C^m` recovery of `(c, k, r)` and hyperbolic parameters from `C^m` spherical sections.

## References

* Keomkyo Seo, *Sphere-foliated minimal and constant mean curvature hypersurfaces in product
  spaces*, arXiv:1002.3897 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.UpperHalfSpace

/-! ### Intrinsic Hyperbolic Distance and Metric Spheres -/

section DistanceAndSpheres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intrinsic hyperbolic distance on `UpperHalfSpace E`, induced by the analytic Riemannian metric
`(‖dx‖² + dt²) / t²` via `MetricSpace.ofRiemannianMetric`. -/
def hyperbolicDist (p q : UpperHalfSpace E) : ℝ :=
  @dist (UpperHalfSpace E)
    (MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).toDist p q

/-- Definitional unfolding of `hyperbolicDist` to the Riemannian `MetricSpace` distance. -/
theorem hyperbolicDist_def (p q : UpperHalfSpace E) :
    hyperbolicDist p q =
      @dist (UpperHalfSpace E)
        (MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).toDist p q :=
  rfl

/-- Bridge equating `hyperbolicDist p q` to `(riemannianEDist _ p q).toReal`. -/
theorem hyperbolicDist_eq_toReal_riemannianEDist (p q : UpperHalfSpace E) :
    hyperbolicDist p q = (Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p q).toReal := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact IsRiemannianManifold.dist_eq_toReal_riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)) p q

@[simp, grind =]
theorem hyperbolicDist_self (p : UpperHalfSpace E) : hyperbolicDist p p = 0 := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact dist_self p

/-- Symmetry of the intrinsic hyperbolic distance on `UpperHalfSpace E`. -/
theorem hyperbolicDist_comm (p q : UpperHalfSpace E) :
    hyperbolicDist p q = hyperbolicDist q p := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact dist_comm p q

/-- Nonnegativity of the intrinsic hyperbolic distance on `UpperHalfSpace E`. -/
theorem hyperbolicDist_nonneg (p q : UpperHalfSpace E) : 0 ≤ hyperbolicDist p q := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact dist_nonneg

@[simp, grind =]
theorem hyperbolicDist_eq_zero_iff {p q : UpperHalfSpace E} :
    hyperbolicDist p q = 0 ↔ p = q := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact dist_eq_zero

/-- Strict positivity of `hyperbolicDist p q` characterizes `p ≠ q`. -/
theorem hyperbolicDist_pos_iff {p q : UpperHalfSpace E} :
    0 < hyperbolicDist p q ↔ p ≠ q := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact dist_pos

/-- Triangle inequality for the intrinsic hyperbolic distance on `UpperHalfSpace E`. -/
theorem hyperbolicDist_triangle (p q r : UpperHalfSpace E) :
    hyperbolicDist p r ≤ hyperbolicDist p q + hyperbolicDist q r := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  exact dist_triangle p q r

/-- Every smooth Riemannian self-isometry of `UpperHalfSpace E` preserves `hyperbolicDist`. -/
@[simp, grind =]
theorem hyperbolicDist_isom_apply (Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E))
    (p q : UpperHalfSpace E) :
    hyperbolicDist (Ψ p) (Ψ q) = hyperbolicDist p q := by
  rw [hyperbolicDist_eq_toReal_riemannianEDist, hyperbolicDist_eq_toReal_riemannianEDist,
    Ψ.riemannianEDist_eq]

/-- **Exact hyperbolic distance formula (`cosh` form)** for `hyperbolicDist`:
`cosh (hyperbolicDist p q) = 1 + (‖p.fst - q.fst‖² + (height p - height q)²) /
(2 * height p * height q)`. -/
theorem cosh_hyperbolicDist_eq (p q : UpperHalfSpace E) :
    Real.cosh (hyperbolicDist p q) =
      1 + (‖(p : WithLp 2 (E × ℝ)).fst - (q : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
        (height p - height q) ^ 2) / (2 * height p * height q) :=
  PaperLib.Hyperbolic.UpperHalfSpace.cosh_dist_eq p q

/-- **Exact hyperbolic distance formula (`arcosh` form)** for `hyperbolicDist`. -/
theorem hyperbolicDist_eq_arcosh (p q : UpperHalfSpace E) :
    hyperbolicDist p q =
      Real.arcosh (1 + (‖(p : WithLp 2 (E × ℝ)).fst - (q : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
        (height p - height q) ^ 2) / (2 * height p * height q)) :=
  PaperLib.Hyperbolic.UpperHalfSpace.dist_eq_arcosh p q

/-- Intrinsic hyperbolic metric sphere `{p : UpperHalfSpace E | hyperbolicDist p c = R}` of center
`c` and radius `R`. -/
def hyperbolicSphere (c : UpperHalfSpace E) (R : ℝ) : Set (UpperHalfSpace E) :=
  {p | hyperbolicDist p c = R}

/-- Definitional unfolding of `hyperbolicSphere`. -/
theorem hyperbolicSphere_def (c : UpperHalfSpace E) (R : ℝ) :
    hyperbolicSphere c R = {p | hyperbolicDist p c = R} :=
  rfl

@[simp, grind =]
theorem mem_hyperbolicSphere_iff {c p : UpperHalfSpace E} {R : ℝ} :
    p ∈ hyperbolicSphere c R ↔ hyperbolicDist p c = R :=
  Iff.rfl

/-- `hyperbolicSphere c R` coincides with `Metric.sphere c R` for `MetricSpace.ofRiemannianMetric`.
-/
theorem hyperbolicSphere_eq_metricSphere (c : UpperHalfSpace E) (R : ℝ) :
    hyperbolicSphere c R =
      @Metric.sphere (UpperHalfSpace E)
        (MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ))
          (UpperHalfSpace E)).toPseudoMetricSpace c R :=
  rfl

/-- A hyperbolic sphere of radius `0` is the singleton at its center. -/
@[simp]
theorem hyperbolicSphere_zero (c : UpperHalfSpace E) :
    hyperbolicSphere c 0 = {c} := by
  ext p
  simp

/-- A hyperbolic sphere of negative radius is empty. -/
theorem hyperbolicSphere_eq_empty_of_neg (c : UpperHalfSpace E) {R : ℝ} (hR : R < 0) :
    hyperbolicSphere c R = ∅ := by
  ext p
  simp only [mem_hyperbolicSphere_iff, mem_empty_iff_false, iff_false]
  intro h
  linarith [hyperbolicDist_nonneg p c]

/-- Every Riemannian self-isometry `Ψ` maps `hyperbolicSphere c R` onto
`hyperbolicSphere (Ψ c) R`. -/
theorem image_isom_hyperbolicSphere (Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E))
    (c : UpperHalfSpace E) (R : ℝ) :
    Ψ '' hyperbolicSphere c R = hyperbolicSphere (Ψ c) R := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hq
    refine ⟨Ψ⁻¹ q, ?_, by simp⟩
    have hinv : hyperbolicDist (Ψ (Ψ⁻¹ q)) (Ψ c) = R := by simpa using hq
    rwa [hyperbolicDist_isom_apply] at hinv

end DistanceAndSpheres

section EuclideanUpperSphere

variable {E : Type*} [NormedAddCommGroup E]

/-- Euclidean sphere locus in `UpperHalfSpace E` with horizontal center `c : E`, vertical center
height `k : ℝ`, and radius parameter `r : ℝ`. -/
def euclideanUpperSphere (c : E) (k r : ℝ) : Set (UpperHalfSpace E) :=
  {p : UpperHalfSpace E | ‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - k) ^ 2 = r ^ 2}

/-- Definitional unfolding of `euclideanUpperSphere`. -/
theorem euclideanUpperSphere_def (c : E) (k r : ℝ) :
    euclideanUpperSphere c k r =
      {p : UpperHalfSpace E |
        ‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - k) ^ 2 = r ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_euclideanUpperSphere_iff {c : E} {k r : ℝ} {p : UpperHalfSpace E} :
    p ∈ euclideanUpperSphere c k r ↔
      ‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - k) ^ 2 = r ^ 2 :=
  Iff.rfl

private theorem dist_sq_coe_toLp (p : UpperHalfSpace E) (c : E) (k : ℝ) :
    dist (p : WithLp 2 (E × ℝ)) (WithLp.toLp 2 (c, k)) ^ 2 =
      ‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - k) ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- For `0 ≤ r`, membership in `euclideanUpperSphere c k r` is equivalent to having Euclidean
distance `r` from `(c, k)` in `WithLp 2 (E × ℝ)`. -/
theorem mem_euclideanUpperSphere_iff_dist_eq {c : E} {k r : ℝ} (hr : 0 ≤ r)
    {p : UpperHalfSpace E} :
    p ∈ euclideanUpperSphere c k r ↔
      dist (p : WithLp 2 (E × ℝ)) (WithLp.toLp 2 (c, k)) = r := by
  rw [mem_euclideanUpperSphere_iff, ← dist_sq_coe_toLp, sq_eq_sq₀ dist_nonneg hr]

/-! ### Ambient Containment Criterion -/

/-- **Ambient containment criterion.** For `c : E` and `k, r : ℝ` with `0 ≤ r`, the ambient
Euclidean sphere `{z : WithLp 2 (E × ℝ) | dist z (WithLp.toLp 2 (c, k)) = r}` is contained in the
open upper half-space `upperHalfSpaceOpens E` if and only if `r < k`. -/
theorem ambientSphere_subset_upperHalfSpaceOpens_iff (c : E) {k r : ℝ} (hr : 0 ≤ r) :
    {z : WithLp 2 (E × ℝ) | dist z (WithLp.toLp 2 (c, k)) = r} ⊆
      (upperHalfSpaceOpens E : Set (WithLp 2 (E × ℝ))) ↔ r < k := by
  constructor
  · intro hsub
    have hmem : WithLp.toLp 2 (c, k - r) ∈
        {z : WithLp 2 (E × ℝ) | dist z (WithLp.toLp 2 (c, k)) = r} := by
      have hsq : dist (WithLp.toLp 2 (c, k - r)) (WithLp.toLp 2 (c, k)) ^ 2 = r ^ 2 := by
        rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.sub_fst, WithLp.toLp_fst, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, WithLp.sub_snd, WithLp.toLp_snd,
          Real.norm_eq_abs, sq_abs, zero_add]
        ring
      exact (sq_eq_sq₀ dist_nonneg hr).mp hsq
    have hpos : 0 < (WithLp.toLp 2 (c, k - r)).snd :=
      mem_upperHalfSpaceOpens.mp (hsub hmem)
    simpa using hpos
  · intro hrk z hz
    have hsq : ‖z.fst - c‖ ^ 2 + (z.snd - k) ^ 2 = r ^ 2 := by
      have hd : dist z (WithLp.toLp 2 (c, k)) ^ 2 = r ^ 2 := by rw [hz]
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2] at hd
      simpa [Real.norm_eq_abs, sq_abs] using hd
    have habs : |z.snd - k| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
      nlinarith [sq_nonneg ‖z.fst - c‖]
    have hpos : 0 < z.snd := by linarith [(abs_le.mp habs).1]
    exact mem_upperHalfSpaceOpens.mpr hpos

end EuclideanUpperSphere

section BoundarySharpness

/-- Boundary sharpness of `ambientSphere_subset_upperHalfSpaceOpens_iff`: at the tangent threshold
`r = k = 1`, the Euclidean unit circle centered at `(0, 1)` in `ℝ²` meets the boundary at `(0, 0)`
and therefore fails to lie inside `upperHalfSpaceOpens ℝ`. -/
theorem not_ambientSphere_subset_upperHalfSpaceOpens_one :
    ¬ ({z : WithLp 2 (ℝ × ℝ) | dist z (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) = 1} ⊆
      (upperHalfSpaceOpens ℝ : Set (WithLp 2 (ℝ × ℝ)))) := by
  rw [ambientSphere_subset_upperHalfSpaceOpens_iff 0 zero_le_one]
  norm_num

end BoundarySharpness

/-! ### Stahl's Euclidean–Hyperbolic Sphere Dictionary -/

section SphereDictionary

/-- For `0 ≤ r` and `r < k`, the hyperbolic center height `√(k² - r²)` is strictly positive. -/
theorem sqrt_sq_sub_sq_pos {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    0 < Real.sqrt (k ^ 2 - r ^ 2) :=
  Real.sqrt_pos.mpr (by nlinarith)

/-- For `0 ≤ r` and `r < k`, the hyperbolic radius `(1 / 2) * log ((k + r) / (k - r))` is
nonnegative. -/
theorem half_log_add_div_sub_nonneg {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    0 ≤ (1 / 2 : ℝ) * Real.log ((k + r) / (k - r)) := by
  have hsub : 0 < k - r := sub_pos.mpr hrk
  have hge : 1 ≤ (k + r) / (k - r) := (one_le_div hsub).mpr (by linarith)
  exact mul_nonneg (by positivity) (Real.log_nonneg hge)

/-- For `0 ≤ r` and `r < k`, `(1 / 2) * log ((k + r) / (k - r))` is strictly positive iff `0 < r`.
-/
theorem half_log_add_div_sub_pos_iff {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    0 < (1 / 2 : ℝ) * Real.log ((k + r) / (k - r)) ↔ 0 < r := by
  have hsub : 0 < k - r := sub_pos.mpr hrk
  have hquot_pos : 0 < (k + r) / (k - r) := div_pos (by linarith) hsub
  rw [mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2), Real.log_pos_iff hquot_pos.le,
    one_lt_div hsub]
  constructor <;> intro h <;> linarith

private theorem sqrt_sq_sub_sq_mul_cosh {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    Real.sqrt (k ^ 2 - r ^ 2) * Real.cosh ((1 / 2 : ℝ) * Real.log ((k + r) / (k - r))) = k := by
  set K := Real.sqrt (k ^ 2 - r ^ 2)
  set R := (1 / 2 : ℝ) * Real.log ((k + r) / (k - r))
  have hsub : 0 < k - r := sub_pos.mpr hrk
  have hadd : 0 < k + r := by linarith
  have hquot : 0 < (k + r) / (k - r) := div_pos hadd hsub
  have hexp2 : Real.exp R ^ 2 = (k + r) / (k - r) := by
    rw [← Real.exp_natCast_mul, show (2 : ℕ) * R = Real.log ((k + r) / (k - r)) by dsimp [R]; ring,
      Real.exp_log hquot]
  have hexp : Real.exp R = Real.sqrt (k + r) / Real.sqrt (k - r) := by
    refine (sq_eq_sq₀ (Real.exp_pos R).le (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))).mp ?_
    rw [hexp2, div_pow, Real.sq_sqrt hadd.le, Real.sq_sqrt hsub.le]
  have hK : K = Real.sqrt (k - r) * Real.sqrt (k + r) := by
    dsimp [K]
    rw [show k ^ 2 - r ^ 2 = (k - r) * (k + r) by ring, Real.sqrt_mul hsub.le]
  have hKe : K * Real.exp R = k + r := by
    rw [hK, hexp]
    have hs : Real.sqrt (k - r) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
    field_simp [hs]
    exact Real.sq_sqrt hadd.le
  have hKem : K * Real.exp (-R) = k - r := by
    rw [Real.exp_neg, hK, hexp]
    have hs1 : Real.sqrt (k - r) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
    have hs2 : Real.sqrt (k + r) ≠ 0 := (Real.sqrt_pos.mpr hadd).ne'
    field_simp [hs1, hs2]
    exact Real.sq_sqrt hsub.le
  rw [Real.cosh_eq]
  linarith

/-- For `0 < K` and `0 ≤ R`, the Euclidean sphere radius `K * sinh R` is nonnegative. -/
theorem mul_sinh_nonneg {K R : ℝ} (hK : 0 < K) (hR : 0 ≤ R) :
    0 ≤ K * Real.sinh R :=
  mul_nonneg hK.le (Real.sinh_nonneg_iff.mpr hR)

/-- For `0 < K`, `0 < K * sinh R ↔ 0 < R`. -/
theorem mul_sinh_pos_iff {K R : ℝ} (hK : 0 < K) :
    0 < K * Real.sinh R ↔ 0 < R := by
  rw [mul_pos_iff_of_pos_left hK, Real.sinh_pos_iff]

/-- For `0 < K` and any `R : ℝ`, `K * sinh R < K * cosh R`. -/
theorem mul_sinh_lt_mul_cosh {K : ℝ} (hK : 0 < K) (R : ℝ) :
    K * Real.sinh R < K * Real.cosh R := by
  refine mul_lt_mul_of_pos_left ?_ hK
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-R)]

/-- Recovering the hyperbolic center height `K` from `k = K * cosh R` and `r = K * sinh R`. -/
theorem sqrt_mul_cosh_sq_sub_mul_sinh_sq {K : ℝ} (hK : 0 ≤ K) (R : ℝ) :
    Real.sqrt ((K * Real.cosh R) ^ 2 - (K * Real.sinh R) ^ 2) = K := by
  have hsq : (K * Real.cosh R) ^ 2 - (K * Real.sinh R) ^ 2 = K ^ 2 := by
    calc (K * Real.cosh R) ^ 2 - (K * Real.sinh R) ^ 2
        = K ^ 2 * (Real.cosh R ^ 2 - Real.sinh R ^ 2) := by ring
      _ = K ^ 2 * 1 := by rw [Real.cosh_sq_sub_sinh_sq]
      _ = K ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hK]

/-- Recovering the hyperbolic radius `R` from `k = K * cosh R` and `r = K * sinh R` for `0 < K`. -/
theorem half_log_mul_cosh_add_div_sub_mul_sinh {K : ℝ} (hK : 0 < K) (R : ℝ) :
    (1 / 2 : ℝ) *
        Real.log ((K * Real.cosh R + K * Real.sinh R) /
          (K * Real.cosh R - K * Real.sinh R)) = R := by
  have hadd : K * Real.cosh R + K * Real.sinh R = K * Real.exp R := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsub : K * Real.cosh R - K * Real.sinh R = K * Real.exp (-R) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hquot : (K * Real.exp R) / (K * Real.exp (-R)) = Real.exp (2 * R) := by
    rw [mul_div_mul_left _ _ hK.ne', ← Real.exp_sub, show R - -R = 2 * R by ring]
  rw [hadd, hsub, hquot, Real.log_exp]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Stahl's Euclidean-to-hyperbolic sphere dictionary.**
Every Euclidean sphere in `UpperHalfSpace E` with center `(c, k)` and radius `r` satisfying
`0 ≤ r` and `r < k` coincides with the intrinsic hyperbolic sphere of center
`(c, √(k² - r²))` and hyperbolic radius `(1 / 2) * log ((k + r) / (k - r))`. -/
theorem euclideanUpperSphere_eq_hyperbolicSphere (c : E) {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    euclideanUpperSphere c k r =
      hyperbolicSphere
        (mk (WithLp.toLp 2 (c, Real.sqrt (k ^ 2 - r ^ 2)))
          (by simpa using sqrt_sq_sub_sq_pos hr hrk))
        ((1 / 2 : ℝ) * Real.log ((k + r) / (k - r))) := by
  set K := Real.sqrt (k ^ 2 - r ^ 2)
  set R := (1 / 2 : ℝ) * Real.log ((k + r) / (k - r))
  have hK_pos : 0 < K := sqrt_sq_sub_sq_pos hr hrk
  have hK_sq : K ^ 2 = k ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hR_nonneg : 0 ≤ R := half_log_add_div_sub_nonneg hr hrk
  have hKcosh : K * Real.cosh R = k := sqrt_sq_sub_sq_mul_cosh hr hrk
  set p₀ : UpperHalfSpace E := mk (WithLp.toLp 2 (c, K)) (by simpa using hK_pos)
  ext p
  rw [mem_euclideanUpperSphere_iff, mem_hyperbolicSphere_iff]
  have hd_nonneg : 0 ≤ hyperbolicDist p p₀ := hyperbolicDist_nonneg p p₀
  have hcosh_iff : hyperbolicDist p p₀ = R ↔
      Real.cosh (hyperbolicDist p p₀) = Real.cosh R := by
    refine ⟨fun h ↦ congrArg Real.cosh h, fun h ↦ ?_⟩
    rw [← Real.arcosh_cosh hd_nonneg, ← Real.arcosh_cosh hR_nonneg, h]
  rw [hcosh_iff, cosh_hyperbolicDist_eq]
  have hp₀_fst : (p₀ : WithLp 2 (E × ℝ)).fst = c := by simp [p₀]
  have hp₀_ht : height p₀ = K := by simp [p₀]
  rw [hp₀_fst, hp₀_ht]
  have hy_pos : 0 < height p := height_pos p
  have hdenom : 2 * height p * K ≠ 0 := by positivity
  constructor
  · intro heuc
    apply mul_right_cancel₀ hdenom
    have lhs_eq : (1 + (‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - K) ^ 2) /
        (2 * height p * K)) * (2 * height p * K) =
        2 * height p * K + ‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - K) ^ 2 := by
      field_simp [hdenom]; ring
    rw [lhs_eq]
    nlinarith [heuc, hK_sq, hKcosh]
  · intro hcosh
    have hmul := congrArg (· * (2 * height p * K)) hcosh
    have lhs_eq : (1 + (‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - K) ^ 2) /
        (2 * height p * K)) * (2 * height p * K) =
        2 * height p * K + ‖(p : WithLp 2 (E × ℝ)).fst - c‖ ^ 2 + (height p - K) ^ 2 := by
      field_simp [hdenom]; ring
    rw [lhs_eq] at hmul
    nlinarith [hmul, hK_sq, hKcosh]

/-- Vertical-axis specialization (`c = 0`) of `euclideanUpperSphere_eq_hyperbolicSphere`. -/
theorem euclideanUpperSphere_zero_eq_hyperbolicSphere {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    euclideanUpperSphere (0 : E) k r =
      hyperbolicSphere
        (mk (WithLp.toLp 2 (0, Real.sqrt (k ^ 2 - r ^ 2)))
          (by simpa using sqrt_sq_sub_sq_pos hr hrk))
        ((1 / 2 : ℝ) * Real.log ((k + r) / (k - r))) :=
  euclideanUpperSphere_eq_hyperbolicSphere 0 hr hrk

/-- **Stahl's hyperbolic-to-Euclidean sphere dictionary.**
Every hyperbolic sphere `hyperbolicSphere p₀ R` (`0 ≤ R`) in `UpperHalfSpace E` coincides with the
Euclidean sphere centered at `(p₀.fst, height p₀ * cosh R)` of Euclidean radius
`height p₀ * sinh R`. -/
theorem hyperbolicSphere_eq_euclideanUpperSphere (p₀ : UpperHalfSpace E) {R : ℝ} (hR : 0 ≤ R) :
    hyperbolicSphere p₀ R =
      euclideanUpperSphere (p₀ : WithLp 2 (E × ℝ)).fst
        (height p₀ * Real.cosh R) (height p₀ * Real.sinh R) := by
  have hK : 0 < height p₀ := height_pos p₀
  have hr : 0 ≤ height p₀ * Real.sinh R := mul_sinh_nonneg hK hR
  have hrk : height p₀ * Real.sinh R < height p₀ * Real.cosh R := mul_sinh_lt_mul_cosh hK R
  rw [euclideanUpperSphere_eq_hyperbolicSphere _ hr hrk]
  congr 1
  · apply ext_fst_height
    · simp
    · simp [sqrt_mul_cosh_sq_sub_mul_sinh_sq hK.le R]
  · exact (half_log_mul_cosh_add_div_sub_mul_sinh hK R).symm

end SphereDictionary

/-! ### Uniqueness of Hyperbolic and Euclidean Sphere Parameters -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E]

private theorem north_pole_mem_euclideanUpperSphere (c : E) {k r : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    mk (WithLp.toLp 2 (c, k + r)) (by simp; linarith) ∈ euclideanUpperSphere c k r := by
  rw [mem_euclideanUpperSphere_iff]
  simp

private theorem south_pole_mem_euclideanUpperSphere (c : E) {k r : ℝ} (hrk : r < k) :
    mk (WithLp.toLp 2 (c, k - r)) (by simp; linarith) ∈ euclideanUpperSphere c k r := by
  rw [mem_euclideanUpperSphere_iff]
  simp

private theorem height_bounds_of_mem_euclideanUpperSphere {c : E} {k r : ℝ} (hr : 0 ≤ r)
    {p : UpperHalfSpace E} (hp : p ∈ euclideanUpperSphere c k r) :
    k - r ≤ height p ∧ height p ≤ k + r := by
  rw [mem_euclideanUpperSphere_iff] at hp
  have habs : |height p - k| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
    nlinarith [sq_nonneg ‖(p : WithLp 2 (E × ℝ)).fst - c‖]
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of Euclidean sphere center and radius for nonnegative radii (`0 ≤ r₁`, `0 ≤ r₂`). -/
theorem euclideanUpperSphere_eq_iff_of_nonneg {c₁ c₂ : E} {k₁ r₁ k₂ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hrk₁ : r₁ < k₁) (hr₂ : 0 ≤ r₂) (hrk₂ : r₂ < k₂) :
    euclideanUpperSphere c₁ k₁ r₁ = euclideanUpperSphere c₂ k₂ r₂ ↔
      c₁ = c₂ ∧ k₁ = k₂ ∧ r₁ = r₂ := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hN₁_mem₂ : mk (WithLp.toLp 2 (c₁, k₁ + r₁)) (by simp; linarith) ∈
        euclideanUpperSphere c₂ k₂ r₂ := by
      rw [← hEq]; exact north_pole_mem_euclideanUpperSphere c₁ hr₁ hrk₁
    have hN₂_mem₁ : mk (WithLp.toLp 2 (c₂, k₂ + r₂)) (by simp; linarith) ∈
        euclideanUpperSphere c₁ k₁ r₁ := by
      rw [hEq]; exact north_pole_mem_euclideanUpperSphere c₂ hr₂ hrk₂
    have hS₁_mem₂ : mk (WithLp.toLp 2 (c₁, k₁ - r₁)) (by simp; linarith) ∈
        euclideanUpperSphere c₂ k₂ r₂ := by
      rw [← hEq]; exact south_pole_mem_euclideanUpperSphere c₁ hrk₁
    have hS₂_mem₁ : mk (WithLp.toLp 2 (c₂, k₂ - r₂)) (by simp; linarith) ∈
        euclideanUpperSphere c₁ k₁ r₁ := by
      rw [hEq]; exact south_pole_mem_euclideanUpperSphere c₂ hrk₂
    have hadd₁ : k₁ + r₁ ≤ k₂ + r₂ := by
      simpa using (height_bounds_of_mem_euclideanUpperSphere hr₂ hN₁_mem₂).2
    have hadd₂ : k₂ + r₂ ≤ k₁ + r₁ := by
      simpa using (height_bounds_of_mem_euclideanUpperSphere hr₁ hN₂_mem₁).2
    have hsub₁ : k₂ - r₂ ≤ k₁ - r₁ := by
      simpa using (height_bounds_of_mem_euclideanUpperSphere hr₂ hS₁_mem₂).1
    have hsub₂ : k₁ - r₁ ≤ k₂ - r₂ := by
      simpa using (height_bounds_of_mem_euclideanUpperSphere hr₁ hS₂_mem₁).1
    have hk : k₁ = k₂ := by linarith
    have hr : r₁ = r₂ := by linarith
    rw [mem_euclideanUpperSphere_iff] at hN₁_mem₂
    simp only [coe_mk, WithLp.toLp_fst, height_mk, WithLp.toLp_snd, ← hk, ← hr] at hN₁_mem₂
    have hnorm_sq : ‖c₁ - c₂‖ ^ 2 = 0 := by linarith
    have hc : c₁ = c₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
    exact ⟨hc, hk, hr⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **Uniqueness of Euclidean sphere center and radius** in `UpperHalfSpace E` for positive radii
`0 < r₁ < k₁` and `0 < r₂ < k₂`. -/
theorem euclideanUpperSphere_eq_iff {c₁ c₂ : E} {k₁ r₁ k₂ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hrk₁ : r₁ < k₁) (hr₂ : 0 < r₂) (hrk₂ : r₂ < k₂) :
    euclideanUpperSphere c₁ k₁ r₁ = euclideanUpperSphere c₂ k₂ r₂ ↔
      c₁ = c₂ ∧ k₁ = k₂ ∧ r₁ = r₂ :=
  euclideanUpperSphere_eq_iff_of_nonneg hr₁.le hrk₁ hr₂.le hrk₂

variable [InnerProductSpace ℝ E]

/-- Uniqueness of hyperbolic sphere center and radius for nonnegative radii (`0 ≤ R₁`, `0 ≤ R₂`). -/
theorem hyperbolicSphere_eq_iff_of_nonneg {p₁ p₂ : UpperHalfSpace E} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    hyperbolicSphere p₁ R₁ = hyperbolicSphere p₂ R₂ ↔ p₁ = p₂ ∧ R₁ = R₂ := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · rw [hyperbolicSphere_eq_euclideanUpperSphere p₁ hR₁,
      hyperbolicSphere_eq_euclideanUpperSphere p₂ hR₂] at hEq
    have hK₁ : 0 < height p₁ := height_pos p₁
    have hK₂ : 0 < height p₂ := height_pos p₂
    obtain ⟨hc, hk, hr⟩ := (euclideanUpperSphere_eq_iff_of_nonneg
      (mul_sinh_nonneg hK₁ hR₁) (mul_sinh_lt_mul_cosh hK₁ R₁)
      (mul_sinh_nonneg hK₂ hR₂) (mul_sinh_lt_mul_cosh hK₂ R₂)).mp hEq
    have hht : height p₁ = height p₂ := by
      have h1 := sqrt_mul_cosh_sq_sub_mul_sinh_sq hK₁.le R₁
      have h2 := sqrt_mul_cosh_sq_sub_mul_sinh_sq hK₂.le R₂
      rw [hk, hr] at h1
      exact h1.symm.trans h2
    have hp : p₁ = p₂ := ext_fst_height hc hht
    have hR : R₁ = R₂ := by
      have h1 := half_log_mul_cosh_add_div_sub_mul_sinh hK₁ R₁
      have h2 := half_log_mul_cosh_add_div_sub_mul_sinh hK₂ R₂
      rw [hk, hr] at h1
      exact h1.symm.trans h2
    exact ⟨hp, hR⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Uniqueness of hyperbolic sphere center and radius** in `UpperHalfSpace E` for positive radii
`0 < R₁` and `0 < R₂`. -/
theorem hyperbolicSphere_eq_iff {p₁ p₂ : UpperHalfSpace E} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    hyperbolicSphere p₁ R₁ = hyperbolicSphere p₂ R₂ ↔ p₁ = p₂ ∧ R₁ = R₂ :=
  hyperbolicSphere_eq_iff_of_nonneg hR₁.le hR₂.le

private theorem sphere_linear_relation {c : E} {k r : ℝ}
    {p q : UpperHalfSpace E} (hp : p ∈ euclideanUpperSphere c k r)
    (hq : q ∈ euclideanUpperSphere c k r) :
    2 * inner ℝ ((p : WithLp 2 (E × ℝ)) - (q : WithLp 2 (E × ℝ))) (WithLp.toLp 2 (c, k)) =
      ‖(p : WithLp 2 (E × ℝ))‖ ^ 2 - ‖(q : WithLp 2 (E × ℝ))‖ ^ 2 := by
  have hp' : ‖(p : WithLp 2 (E × ℝ)) - WithLp.toLp 2 (c, k)‖ ^ 2 = r ^ 2 := by
    rw [← dist_eq_norm, dist_sq_coe_toLp]
    exact mem_euclideanUpperSphere_iff.mp hp
  have hq' : ‖(q : WithLp 2 (E × ℝ)) - WithLp.toLp 2 (c, k)‖ ^ 2 = r ^ 2 := by
    rw [← dist_eq_norm, dist_sq_coe_toLp]
    exact mem_euclideanUpperSphere_iff.mp hq
  rw [norm_sub_sq_real] at hp' hq'
  rw [inner_sub_left]
  linarith

end Uniqueness

/-! ### Affinely Independent `(d + 2)`-Point Configuration & Smooth Parameter Recovery -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem finrank_withLp_prod_real :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self]

private theorem nonempty_fin_finrank_withLp :
    Nonempty (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ)))) := by
  rw [finrank_withLp_prod_real]
  exact inferInstance

/-- **Affinely independent `(d + 2)`-point configuration on a sphere.**
In finite dimension, every Euclidean sphere `euclideanUpperSphere c₀ k₀ r₀` (`0 < r₀ < k₀`) in
`UpperHalfSpace E` contains a basepoint `q₀` and `finrank ℝ (WithLp 2 (E × ℝ))` (`= d + 1`) points
`q i` whose ambient displacement vectors `(q i : WithLp 2 (E × ℝ)) - (q₀ : WithLp 2 (E × ℝ))` are
`ℝ`-linearly independent. -/
theorem exists_linearIndependent_mem_euclideanUpperSphere (c₀ : E) {k₀ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hrk₀ : r₀ < k₀) :
    ∃ (q₀ : UpperHalfSpace E)
      (q : Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → UpperHalfSpace E),
      q₀ ∈ euclideanUpperSphere c₀ k₀ r₀ ∧
      (∀ i, q i ∈ euclideanUpperSphere c₀ k₀ r₀) ∧
      LinearIndependent ℝ (fun i ↦
        (q i : WithLp 2 (E × ℝ)) - (q₀ : WithLp 2 (E × ℝ))) := by
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let q₀ : UpperHalfSpace E := mk (WithLp.toLp 2 (c₀, k₀ - r₀)) (by simp; linarith)
  let qAux : Fin (d + 1) → UpperHalfSpace E :=
    Fin.lastCases (mk (WithLp.toLp 2 (c₀, k₀ + r₀)) (by simp; linarith))
      fun j ↦ mk (WithLp.toLp 2 (c₀ + r₀ • b j, k₀)) (by simp; linarith)
  let e : Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) ≃ Fin (d + 1) :=
    finCongr finrank_withLp_prod_real
  refine ⟨q₀, qAux ∘ e, south_pole_mem_euclideanUpperSphere c₀ hrk₀, ?_, ?_⟩
  · intro i
    change qAux (e i) ∈ euclideanUpperSphere c₀ k₀ r₀
    generalize e i = idx
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · dsimp only [qAux]
      rw [Fin.lastCases_last]
      exact north_pole_mem_euclideanUpperSphere c₀ hr₀.le hrk₀
    · dsimp [qAux]
      rw [mem_euclideanUpperSphere_iff]
      simp [norm_smul, Real.norm_of_nonneg hr₀.le, b.orthonormal.1 j]
  · have hliAux : LinearIndependent ℝ
        (fun idx : Fin (d + 1) ↦ (qAux idx : WithLp 2 (E × ℝ)) - (q₀ : WithLp 2 (E × ℝ))) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hfst : ∑ j : Fin d, (a j.castSucc * r₀) • b j = 0 := by
        have h1 := congrArg (WithLp.fstL 2 ℝ E ℝ) ha
        rw [map_sum, map_zero, Fin.sum_univ_castSucc] at h1
        have hlast : (WithLp.fstL 2 ℝ E ℝ)
            (a (Fin.last d) • ((qAux (Fin.last d) : WithLp 2 (E × ℝ)) -
              (q₀ : WithLp 2 (E × ℝ)))) = 0 := by
          simp [qAux, q₀]
        have hcast : ∀ j : Fin d, (WithLp.fstL 2 ℝ E ℝ)
            (a j.castSucc • ((qAux j.castSucc : WithLp 2 (E × ℝ)) -
              (q₀ : WithLp 2 (E × ℝ)))) = (a j.castSucc * r₀) • b j := by
          intro j
          simp [qAux, q₀, smul_smul]
        rw [hlast, add_zero, Finset.sum_congr rfl fun j _ ↦ hcast j] at h1
        exact h1
      have ha_cast : ∀ j : Fin d, a j.castSucc = 0 := by
        have hlin := Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent
          (fun j ↦ a j.castSucc * r₀) hfst
        intro j
        exact (mul_eq_zero.mp (hlin j)).resolve_right hr₀.ne'
      have hsnd : a (Fin.last d) * (2 * r₀) = 0 := by
        have h2 := congrArg (WithLp.sndL 2 ℝ E ℝ) ha
        rw [map_sum, map_zero, Fin.sum_univ_castSucc] at h2
        have hsum0 : ∑ j : Fin d, (WithLp.sndL 2 ℝ E ℝ)
            (a j.castSucc • ((qAux j.castSucc : WithLp 2 (E × ℝ)) -
              (q₀ : WithLp 2 (E × ℝ)))) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [ha_cast j]
        have hlast2 : (WithLp.sndL 2 ℝ E ℝ)
            (a (Fin.last d) • ((qAux (Fin.last d) : WithLp 2 (E × ℝ)) -
              (q₀ : WithLp 2 (E × ℝ)))) = a (Fin.last d) * (k₀ + r₀ - (k₀ - r₀)) := by
          simp [qAux, q₀]
        rw [hsum0, zero_add, hlast2] at h2
        linarith
      have ha_last : a (Fin.last d) = 0 :=
        (mul_eq_zero.mp hsnd).resolve_right (by positivity)
      intro idx
      exact Fin.lastCases ha_last ha_cast idx
    exact hliAux.comp e e.injective

/-- Upgraded `Module.Basis` form of `exists_linearIndependent_mem_euclideanUpperSphere`. -/
theorem exists_basis_mem_euclideanUpperSphere (c₀ : E) {k₀ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hrk₀ : r₀ < k₀) :
    ∃ (q₀ : UpperHalfSpace E)
      (q : Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → UpperHalfSpace E)
      (B : Module.Basis (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ)))) ℝ (WithLp 2 (E × ℝ))),
      q₀ ∈ euclideanUpperSphere c₀ k₀ r₀ ∧
      (∀ i, q i ∈ euclideanUpperSphere c₀ k₀ r₀) ∧
      ∀ i, B i = (q i : WithLp 2 (E × ℝ)) - (q₀ : WithLp 2 (E × ℝ)) := by
  obtain ⟨q₀, q, hq₀, hq, hli⟩ :=
    exists_linearIndependent_mem_euclideanUpperSphere c₀ hr₀ hrk₀
  have : Nonempty (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ)))) := nonempty_fin_finrank_withLp
  let B := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  refine ⟨q₀, q, B, hq₀, hq, fun i ↦ ?_⟩
  simp [B]

private theorem isInvertible_doubleInnerPi
    {v : Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → WithLp 2 (E × ℝ)}
    (hli : LinearIndependent ℝ v) :
    (ContinuousLinearMap.pi fun i ↦ (2 : ℝ) • innerSL ℝ (v i)).IsInvertible := by
  have : Nonempty (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ)))) := nonempty_fin_finrank_withLp
  let T : WithLp 2 (E × ℝ) →L[ℝ] (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ (2 : ℝ) • innerSL ℝ (v i)
  let B : Module.Basis (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ)))) ℝ (WithLp 2 (E × ℝ)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  have hinj : Function.Injective (T : WithLp 2 (E × ℝ) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have horth : ∀ i, inner ℝ (B i) z = 0 := by
      intro i
      have hi : (2 : ℝ) * inner ℝ (v i) z = 0 := by
        simpa [T] using congrFun hz i
      have hvz : inner ℝ (v i) z = 0 := (mul_eq_zero.mp hi).resolve_left two_ne_zero
      simpa [B] using hvz
    have htop : z ∈ (⊤ : Submodule ℝ (WithLp 2 (E × ℝ)))ᗮ := by
      rw [← B.span_eq, Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      rcases hx with ⟨i, rfl⟩
      exact horth i
    have hzz : inner ℝ z z = 0 := htop z Submodule.mem_top
    exact inner_self_eq_zero.mp hzz
  have hfinrank : Module.finrank ℝ (WithLp 2 (E × ℝ)) =
      Module.finrank ℝ (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ) := by
    simp
  have hbij : Function.Bijective (T : WithLp 2 (E × ℝ) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ)) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  let e : WithLp 2 (E × ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ) :=
    (LinearEquiv.ofBijective (T : WithLp 2 (E × ℝ) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ)) hbij).toContinuousLinearEquiv
  exact ⟨e, by ext z i; rfl⟩

/-- **Smooth recovery of Euclidean and hyperbolic sphere parameters from sections.**
If `(d + 2)` `C^m` curves `γ₀` and `γ i` (`i : Fin (finrank ℝ (WithLp 2 (E × ℝ)))`) in
`UpperHalfSpace E` lie on `euclideanUpperSphere (c t) (k t) (r t)` (`0 < r t < k t`) throughout an
open neighborhood `U` of `t₀` and their displacements `γ i t₀ - γ₀ t₀` are linearly independent at
`t₀`, then `c`, `k`, `r`, the hyperbolic center height `√(k² - r²)`, and the hyperbolic radius
`(1 / 2) * log ((k + r) / (k - r))` are all `C^m` at `t₀`. -/
theorem contDiffAt_sphere_params_of_sections {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {m : ℕ∞ω} {c : ℝ → E} {k r : ℝ → ℝ}
    (hkr : ∀ t ∈ U, 0 < r t ∧ r t < k t)
    {γ₀ : ℝ → UpperHalfSpace E}
    {γ : Fin (Module.finrank ℝ (WithLp 2 (E × ℝ))) → ℝ → UpperHalfSpace E}
    (hγ₀ : ContDiffAt ℝ m (coe ∘ γ₀) t₀)
    (hγ : ∀ i, ContDiffAt ℝ m (coe ∘ γ i) t₀)
    (hmem : ∀ t ∈ U, γ₀ t ∈ euclideanUpperSphere (c t) (k t) (r t) ∧
      ∀ i, γ i t ∈ euclideanUpperSphere (c t) (k t) (r t))
    (hli : LinearIndependent ℝ (fun i ↦
      (γ i t₀ : WithLp 2 (E × ℝ)) - (γ₀ t₀ : WithLp 2 (E × ℝ)))) :
    ContDiffAt ℝ m c t₀ ∧
      ContDiffAt ℝ m k t₀ ∧
      ContDiffAt ℝ m r t₀ ∧
      ContDiffAt ℝ m (fun t ↦ Real.sqrt (k t ^ 2 - r t ^ 2)) t₀ ∧
      ContDiffAt ℝ m (fun t ↦ (1 / 2 : ℝ) * Real.log ((k t + r t) / (k t - r t))) t₀ := by
  let V := WithLp 2 (E × ℝ)
  let N := Module.finrank ℝ V
  let v : Fin N → ℝ → V := fun i t ↦ (γ i t : V) - (γ₀ t : V)
  have hv_cd : ∀ i, ContDiffAt ℝ m (v i) t₀ := fun i ↦ (hγ i).sub hγ₀
  let piLM : (Fin N → (V →L[ℝ] ℝ)) →ₗ[ℝ] (V →L[ℝ] (Fin N → ℝ)) :=
    { toFun := ContinuousLinearMap.pi
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
  let piCLM : (Fin N → (V →L[ℝ] ℝ)) →L[ℝ] (V →L[ℝ] (Fin N → ℝ)) :=
    piLM.toContinuousLinearMap
  let rowCLM : V →L[ℝ] (V →L[ℝ] ℝ) := (2 : ℝ) • innerSL ℝ
  let A : ℝ → V →L[ℝ] (Fin N → ℝ) :=
    fun t ↦ ContinuousLinearMap.pi fun i ↦ (2 : ℝ) • innerSL ℝ (v i t)
  have hA_eq : A = fun t ↦ piCLM (fun i ↦ rowCLM (v i t)) := rfl
  have hA_cd : ContDiffAt ℝ m A t₀ := by
    rw [hA_eq]
    refine piCLM.contDiff.contDiffAt.comp t₀ (contDiffAt_pi.mpr fun i ↦ ?_)
    exact rowCLM.contDiff.contDiffAt.comp t₀ (hv_cd i)
  have hInv₀ : (A t₀).IsInvertible := isInvertible_doubleInnerPi hli
  let rhs : ℝ → (Fin N → ℝ) := fun t i ↦ ‖(γ i t : V)‖ ^ 2 - ‖(γ₀ t : V)‖ ^ 2
  have hrhs_cd : ContDiffAt ℝ m rhs t₀ :=
    contDiffAt_pi.mpr fun i ↦ ((hγ i).norm_sq (𝕜 := ℝ)).sub (hγ₀.norm_sq (𝕜 := ℝ))
  let w : ℝ → V := fun t ↦ WithLp.toLp 2 (c t, k t)
  have hAw : ∀ t ∈ U, A t (w t) = rhs t := by
    intro t ht
    ext i
    exact sphere_linear_relation ((hmem t ht).2 i) (hmem t ht).1
  have hw_ev : w =ᶠ[𝓝 t₀] fun t ↦ (A t).inverse (rhs t) := by
    have hinv_ev : ∀ᶠ t in 𝓝 t₀, (A t).IsInvertible :=
      hA_cd.continuousAt.eventually hInv₀.eventually_nhds
    filter_upwards [hU.mem_nhds ht₀, hinv_ev] with t htU htInv
    exact ((htInv.inverse_apply_eq).mpr (hAw t htU).symm).symm
  have hw_sol_cd : ContDiffAt ℝ m (fun t ↦ (A t).inverse (rhs t)) t₀ :=
    ((hInv₀.contDiffAt_map_inverse).comp t₀ hA_cd).clm_apply hrhs_cd
  have hw_cd : ContDiffAt ℝ m w t₀ := hw_sol_cd.congr_of_eventuallyEq hw_ev
  have hc_cd : ContDiffAt ℝ m c t₀ :=
    (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt.comp t₀ hw_cd
  have hk_cd : ContDiffAt ℝ m k t₀ :=
    (WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.comp t₀ hw_cd
  have hr_ev : r =ᶠ[𝓝 t₀] fun t ↦ ‖(γ₀ t : V) - w t‖ := by
    filter_upwards [hU.mem_nhds ht₀] with t htU
    have hr_pos : 0 < r t := (hkr t htU).1
    have hsq : ‖(γ₀ t : V) - w t‖ ^ 2 = r t ^ 2 := by
      rw [← dist_eq_norm, dist_sq_coe_toLp]
      exact mem_euclideanUpperSphere_iff.mp (hmem t htU).1
    exact ((sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hsq).symm
  have hdiff_ne : (γ₀ t₀ : V) - w t₀ ≠ 0 := by
    intro hzero
    have hsq : ‖(γ₀ t₀ : V) - w t₀‖ ^ 2 = r t₀ ^ 2 := by
      rw [← dist_eq_norm, dist_sq_coe_toLp]
      exact mem_euclideanUpperSphere_iff.mp (hmem t₀ ht₀).1
    rw [hzero, norm_zero] at hsq
    nlinarith [(hkr t₀ ht₀).1]
  have hr_cd : ContDiffAt ℝ m r t₀ :=
    (ContDiffAt.norm ℝ (hγ₀.sub hw_cd) hdiff_ne).congr_of_eventuallyEq hr_ev
  have hr₀_pos : 0 < r t₀ := (hkr t₀ ht₀).1
  have hrk₀ : r t₀ < k t₀ := (hkr t₀ ht₀).2
  have hK_cd : ContDiffAt ℝ m (fun t ↦ Real.sqrt (k t ^ 2 - r t ^ 2)) t₀ :=
    ((hk_cd.pow 2).sub (hr_cd.pow 2)).sqrt (by nlinarith)
  have hsub_ne : k t₀ - r t₀ ≠ 0 := (sub_pos.mpr hrk₀).ne'
  have hquot_ne : (k t₀ + r t₀) / (k t₀ - r t₀) ≠ 0 :=
    (div_pos (by linarith) (sub_pos.mpr hrk₀)).ne'
  have hlog_cd : ContDiffAt ℝ m (fun t ↦ Real.log ((k t + r t) / (k t - r t))) t₀ :=
    ContDiffAt.log (((hk_cd.add hr_cd).div (hk_cd.sub hr_cd) hsub_ne)) hquot_ne
  have hR_cd : ContDiffAt ℝ m
      (fun t ↦ (1 / 2 : ℝ) * Real.log ((k t + r t) / (k t - r t))) t₀ :=
    (contDiffAt_const (c := (1 / 2 : ℝ))).mul hlog_cd
  exact ⟨hc_cd, hk_cd, hr_cd, hK_cd, hR_cd⟩

end FiniteDimensional

end TauCeti.UpperHalfSpace

end
