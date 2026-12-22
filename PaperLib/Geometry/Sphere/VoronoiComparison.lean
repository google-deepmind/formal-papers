module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Geodesic Distance, Polar Integration, and Voronoi Comparison

In a real inner product space `E`, `Metric.sphericalDist x y = Real.arccos ⟪(x : E), (y : E)⟫` is
the geodesic distance on `Metric.sphere (0 : E) 1`, `Metric.sphereSetDist T ω` is the minimum
distance from `ω` to a finite set `T` (`π` if `T = ∅`), `Metric.antipodalDist e ω` is the distance
to `Metric.antipodalPair e`, and `Metric.sphereNbhd T ε = {ω | sphereSetDist T ω ≤ ε}`.

In dimension `d ≥ 2`, spherical polar coordinates at `x₀` factor `(volume : Measure E).toSphere`
into the equatorial sphere measure on `(ℝ ∙ (x₀ : E))ᗮ` and `sin t ^ (d - 2) dt` on `(0, π)`.
Integrating radially over Voronoi cells `Metric.sphericalVoronoiCell T x` proves the spherical
Voronoi comparison theorem: if `T` is not contained in any open hemisphere and `h` is monotone on
`[0, π / 2]`, then `∫ ω, h (sphereSetDist T ω) ∂σ ≤ ∫ ω, h (antipodalDist e ω) ∂σ`, with equality
for strictly monotone `h` iff `T` is an antipodal pair.

## Main declarations

* `Metric.sphericalDist`, `Metric.sphereSetDist`, `Metric.antipodalPair`, `Metric.antipodalDist`,
  `Metric.sphereNbhd`, `Metric.polarSphere`, `Metric.polarMeasure`,
  `Metric.measurePreserving_polarSphere`, `Metric.lintegral_toSphere_eq_lintegral_polar`,
  `Metric.integral_toSphere_eq_integral_polar`, `Metric.integral_antipodalDist_eq`,
  `Metric.sphericalVoronoiCell`, `Metric.voronoiRadius`,
  `Metric.integral_sphereSetDist_le_antipodalDist`,
  `Metric.eq_antipodal_pair_of_integral_sphereSetDist_eq`,
  `Metric.measure_setOf_sphereSetDist_gt_le`, `Metric.measure_antipodalNbhd_le_sphereNbhd`,
  `Metric.measureReal_antipodalNbhd_le_sphereNbhd`.

## References

* Christine Breiner, Jiewon Park, *Quantitative Rigidity Using Colding's Monotonicity Formulas
  for Ricci Curvature*, arXiv:2506.08317 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Pointwise Topology RealInnerProductSpace

namespace Metric

/-! ### Spherical Geodesic Distance -/

section SphericalDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_unit_mem_Icc (x y : sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.mem_Icc.mpr <| abs_le.mp <| by
    simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : E) (y : E)

private lemma inner_lt_one_of_ne {x y : sphere (0 : E) 1} (hxy : y ≠ x) :
    ⟪(x : E), (y : E)⟫ < 1 :=
  lt_of_le_of_ne (inner_unit_mem_Icc x y).2 fun heq ↦ hxy <| Subtype.ext
    ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
      (norm_eq_of_mem_sphere y)).mp heq).symm

private lemma ne_neg_of_mem_sphere (x : sphere (0 : E) 1) : x ≠ -x := fun h ↦ by
  have hzero : (x : E) = 0 := (smul_eq_zero.mp <| two_smul ℝ (x : E) ▸
    eq_neg_iff_add_eq_zero.mp (congrArg Subtype.val h)).resolve_left two_ne_zero
  have hn := norm_eq_of_mem_sphere x; rw [hzero, norm_zero] at hn; exact zero_ne_one hn

/-- The spherical geodesic distance `arccos ⟪x, y⟫` on `Metric.sphere (0 : E) 1`. -/
def sphericalDist (x y : sphere (0 : E) 1) : ℝ := Real.arccos ⟪(x : E), (y : E)⟫

/-- Definitional unfolding of `Metric.sphericalDist`. -/
theorem sphericalDist_def (x y : sphere (0 : E) 1) :
    sphericalDist x y = Real.arccos ⟪(x : E), (y : E)⟫ := (rfl)

/-- On the unit sphere, `Metric.sphericalDist` agrees with `InnerProductGeometry.angle`. -/
theorem sphericalDist_eq_angle (x y : sphere (0 : E) 1) :
    sphericalDist x y = InnerProductGeometry.angle (x : E) (y : E) := by
  rw [sphericalDist_def, InnerProductGeometry.angle, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere y, mul_one, div_one]

/-- The spherical distance from a unit vector to itself is `0`. -/
@[simp, grind =]
theorem sphericalDist_self (x : sphere (0 : E) 1) : sphericalDist x x = 0 := by
  rw [sphericalDist_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
    Real.arccos_one]

/-- Spherical geodesic distance is symmetric. -/
theorem sphericalDist_comm (x y : sphere (0 : E) 1) : sphericalDist x y = sphericalDist y x := by
  rw [sphericalDist_def, sphericalDist_def, real_inner_comm]

/-- Spherical geodesic distance is nonnegative. -/
theorem sphericalDist_nonneg (x y : sphere (0 : E) 1) : 0 ≤ sphericalDist x y :=
  Real.arccos_nonneg _

/-- Spherical geodesic distance is at most `π`. -/
theorem sphericalDist_le_pi (x y : sphere (0 : E) 1) : sphericalDist x y ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The cosine of `Metric.sphericalDist x y` is the inner product `⟪(x : E), (y : E)⟫`. -/
@[simp]
theorem cos_sphericalDist (x y : sphere (0 : E) 1) :
    Real.cos (sphericalDist x y) = ⟪(x : E), (y : E)⟫ :=
  Real.cos_arccos (inner_unit_mem_Icc x y).1 (inner_unit_mem_Icc x y).2

/-- Two unit vectors have zero spherical distance if and only if they are equal. -/
@[simp]
theorem sphericalDist_eq_zero_iff (x y : sphere (0 : E) 1) : sphericalDist x y = 0 ↔ x = y :=
  ⟨fun h ↦ Subtype.ext <| (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
    (norm_eq_of_mem_sphere y)).mp (by rw [← cos_sphericalDist, h, Real.cos_zero]),
    fun h ↦ h ▸ sphericalDist_self x⟩

/-- Replacing the second point by its antipode replaces the spherical distance `d` by `π - d`. -/
theorem sphericalDist_neg_right (x y : sphere (0 : E) 1) :
    sphericalDist x (-y) = Real.pi - sphericalDist x y := by
  rw [sphericalDist_def, sphericalDist_def, coe_neg_sphere, inner_neg_right, Real.arccos_neg]

/-- Replacing the first point by its antipode replaces the spherical distance `d` by `π - d`. -/
theorem sphericalDist_neg_left (x y : sphere (0 : E) 1) :
    sphericalDist (-x) y = Real.pi - sphericalDist x y := by
  rw [sphericalDist_comm, sphericalDist_neg_right, sphericalDist_comm]

/-- Triangle inequality for spherical geodesic distance on `Metric.sphere (0 : E) 1`. -/
theorem sphericalDist_triangle (x y z : sphere (0 : E) 1) :
    sphericalDist x z ≤ sphericalDist x y + sphericalDist y z := by
  simpa only [sphericalDist_eq_angle] using
    InnerProductGeometry.angle_le_angle_add_angle (x : E) (y : E) (z : E)

/-- Spherical geodesic distance is jointly continuous on `sphere (0 : E) 1 × sphere (0 : E) 1`. -/
theorem continuous_sphericalDist :
    Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ sphericalDist p.1 p.2) := by
  change Continuous fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ Real.arccos ⟪(p.1 : E), (p.2 : E)⟫
  fun_prop

/-- Spherical distance comparison is equivalent to reverse inner-product comparison. -/
theorem sphericalDist_le_iff (x y u v : sphere (0 : E) 1) :
    sphericalDist x y ≤ sphericalDist u v ↔ ⟪(u : E), (v : E)⟫ ≤ ⟪(x : E), (y : E)⟫ :=
  Real.strictAntiOn_arccos.le_iff_ge (inner_unit_mem_Icc x y) (inner_unit_mem_Icc u v)

/-- Strict spherical distance comparison is equivalent to strict reverse inner-product order. -/
theorem sphericalDist_lt_iff (x y u v : sphere (0 : E) 1) :
    sphericalDist x y < sphericalDist u v ↔ ⟪(u : E), (v : E)⟫ < ⟪(x : E), (y : E)⟫ :=
  Real.strictAntiOn_arccos.lt_iff_gt (inner_unit_mem_Icc x y) (inner_unit_mem_Icc u v)

/-- Spherical distance is at most `π / 2` if and only if the inner product is nonnegative. -/
theorem sphericalDist_le_pi_div_two_iff (x y : sphere (0 : E) 1) :
    sphericalDist x y ≤ Real.pi / 2 ↔ 0 ≤ ⟪(x : E), (y : E)⟫ :=
  Real.arccos_zero ▸
    Real.strictAntiOn_arccos.le_iff_ge (inner_unit_mem_Icc x y) ⟨by norm_num, by norm_num⟩

/-- Spherical distance is strictly less than `π / 2` iff the inner product is positive. -/
theorem sphericalDist_lt_pi_div_two_iff (x y : sphere (0 : E) 1) :
    sphericalDist x y < Real.pi / 2 ↔ 0 < ⟪(x : E), (y : E)⟫ :=
  Real.arccos_zero ▸
    Real.strictAntiOn_arccos.lt_iff_gt (inner_unit_mem_Icc x y) ⟨by norm_num, by norm_num⟩

end SphericalDist

/-! ### Finite-Set Distance, Antipodal Distance, and Spherical Neighborhoods -/

section SetDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum spherical distance from `ω` to a finite subset `T`, defaulting to `π` if `T = ∅`. -/
def sphereSetDist (T : Finset (sphere (0 : E) 1)) (ω : sphere (0 : E) 1) : ℝ :=
  if h : T.Nonempty then T.inf' h (fun x ↦ sphericalDist ω x) else Real.pi

/-- Definitional unfolding of `Metric.sphereSetDist`. -/
theorem sphereSetDist_def (T : Finset (sphere (0 : E) 1)) (ω : sphere (0 : E) 1) :
    sphereSetDist T ω =
      if h : T.Nonempty then T.inf' h (fun x ↦ sphericalDist ω x) else Real.pi := (rfl)

/-- For every `x ∈ T`, `Metric.sphereSetDist T ω ≤ Metric.sphericalDist ω x`. -/
theorem sphereSetDist_le {T : Finset (sphere (0 : E) 1)} {x : sphere (0 : E) 1}
    (hx : x ∈ T) (ω : sphere (0 : E) 1) : sphereSetDist T ω ≤ sphericalDist ω x := by
  rw [sphereSetDist_def, dite_eq_left ⟨x, hx⟩]; exact Finset.inf'_le (fun y ↦ sphericalDist ω y) hx

/-- For a nonempty finite set `T`, `Metric.sphereSetDist T ω` is attained at some `x ∈ T`. -/
theorem exists_mem_sphereSetDist_eq {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    (ω : sphere (0 : E) 1) : ∃ x ∈ T, sphericalDist ω x = sphereSetDist T ω := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun y ↦ sphericalDist ω y)
  exact ⟨x, hx, by rw [sphereSetDist_def, dite_eq_left hT, hmin]⟩

/-- Distance to a finite subset of the unit sphere is nonnegative. -/
theorem sphereSetDist_nonneg (T : Finset (sphere (0 : E) 1)) (ω : sphere (0 : E) 1) :
    0 ≤ sphereSetDist T ω := by
  by_cases hT : T.Nonempty
  · obtain ⟨x, _, hx⟩ := exists_mem_sphereSetDist_eq hT ω; rw [← hx]; exact sphericalDist_nonneg ω x
  · rw [sphereSetDist_def, dite_eq_right hT]; exact Real.pi_pos.le

/-- Distance to a finite subset of the unit sphere is at most `π`. -/
theorem sphereSetDist_le_pi (T : Finset (sphere (0 : E) 1)) (ω : sphere (0 : E) 1) :
    sphereSetDist T ω ≤ Real.pi := by
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx⟩ := hT; exact (sphereSetDist_le hx ω).trans (sphericalDist_le_pi ω x)
  · rw [sphereSetDist_def, dite_eq_right hT]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.inf'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    rw [show (fun a ↦ (Finset.cons i t hi).inf' (Finset.cons_nonempty hi) (fun j ↦ f j a)) =
        fun a ↦ min (f i a) (t.inf' ht (fun j ↦ f j a)) from funext fun a ↦ Finset.inf'_cons ht _]
    exact (hf i (Finset.mem_cons_self i t)).min (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- For every finite subset `T` of the unit sphere, `Metric.sphereSetDist T` is continuous. -/
theorem continuous_sphereSetDist (T : Finset (sphere (0 : E) 1)) :
    Continuous (sphereSetDist T) := by
  by_cases hT : T.Nonempty
  · rw [show sphereSetDist T = fun ω ↦ T.inf' hT (fun x ↦ sphericalDist ω x) from
      funext fun _ ↦ dite_eq_left hT]
    exact continuous_finset_inf' T hT (fun x ω ↦ sphericalDist ω x) fun x _ ↦ by
      change Continuous fun ω : sphere (0 : E) 1 ↦ Real.arccos ⟪(ω : E), (x : E)⟫; fun_prop
  · rw [show sphereSetDist T = fun _ ↦ Real.pi from funext fun _ ↦ dite_eq_right hT]
    exact continuous_const

/-- If `T` is not contained in any open hemisphere, then `Metric.sphereSetDist T ω ≤ π / 2`. -/
theorem sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere
    {T : Finset (sphere (0 : E) 1)}
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    (ω : sphere (0 : E) 1) : sphereSetDist T ω ≤ Real.pi / 2 := by
  obtain ⟨x, hxT, hxnot⟩ := Set.not_subset.mp (hT_hemi (-ω))
  rw [mem_openHemisphere, coe_neg_sphere, inner_neg_right, not_lt, neg_nonpos,
    real_inner_comm] at hxnot
  exact (sphereSetDist_le (Finset.mem_coe.mp hxT) ω).trans
    ((sphericalDist_le_pi_div_two_iff ω x).mpr hxnot)

/-- The canonical two-point antipodal `Finset` `{e, -e}` (without `[DecidableEq E]`). -/
def antipodalPair (e : sphere (0 : E) 1) : Finset (sphere (0 : E) 1) :=
  Finset.cons e {-e} (by rw [Finset.mem_singleton]; exact ne_neg_of_mem_sphere e)

/-- Definitional unfolding of `Metric.antipodalPair`. -/
theorem antipodalPair_def (e : sphere (0 : E) 1) :
    antipodalPair e =
      Finset.cons e {-e} (by rw [Finset.mem_singleton]; exact ne_neg_of_mem_sphere e) := (rfl)

/-- Membership in `Metric.antipodalPair e` is `x = e ∨ x = -e`. -/
@[simp, grind =]
theorem mem_antipodalPair {e x : sphere (0 : E) 1} : x ∈ antipodalPair e ↔ x = e ∨ x = -e := by
  simp only [antipodalPair_def, Finset.mem_cons, Finset.mem_singleton]

/-- Every antipodal pair is nonempty. -/
theorem antipodalPair_nonempty (e : sphere (0 : E) 1) : (antipodalPair e).Nonempty :=
  ⟨e, mem_antipodalPair.mpr (Or.inl rfl)⟩

/-- Every antipodal pair has cardinality `2`. -/
@[simp]
theorem card_antipodalPair (e : sphere (0 : E) 1) : (antipodalPair e).card = 2 := by
  simp only [antipodalPair_def, Finset.card_cons, Finset.card_singleton]

/-- Under `[DecidableEq E]`, `Metric.antipodalPair e` coincides with `{e, -e}`. -/
theorem antipodalPair_eq_pair [DecidableEq E] (e : sphere (0 : E) 1) :
    antipodalPair e = {e, -e} := by
  ext x; simp only [mem_antipodalPair, Finset.mem_insert, Finset.mem_singleton]

/-- Coercing `Metric.antipodalPair e` to a set yields `{e, -e}`. -/
@[simp]
theorem coe_antipodalPair (e : sphere (0 : E) 1) :
    (antipodalPair e : Set (sphere (0 : E) 1)) = {e, -e} := by
  ext x; simp only [Finset.mem_coe, mem_antipodalPair, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- No antipodal pair is contained in an open hemisphere. -/
theorem antipodalPair_not_subset_openHemisphere (e u : sphere (0 : E) 1) :
    ¬ (antipodalPair e : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E) := fun hsub ↦ by
  have h1 : 0 < ⟪(e : E), (u : E)⟫ := mem_openHemisphere.mp (hsub (by simp))
  have h2 : 0 < ⟪((-e : sphere (0 : E) 1) : E), (u : E)⟫ := mem_openHemisphere.mp (hsub (by simp))
  rw [coe_neg_sphere, inner_neg_left] at h2; linarith

/-- Spherical geodesic distance from `ω` to the antipodal pair `{e, -e}`. -/
def antipodalDist (e ω : sphere (0 : E) 1) : ℝ := sphereSetDist (antipodalPair e) ω

/-- Definitional unfolding of `Metric.antipodalDist`. -/
theorem antipodalDist_def (e ω : sphere (0 : E) 1) :
    antipodalDist e ω = sphereSetDist (antipodalPair e) ω := (rfl)

/-- Under `[DecidableEq E]`, `Metric.antipodalDist e ω` equals `Metric.sphereSetDist {e, -e} ω`. -/
theorem antipodalDist_eq_sphereSetDist_pair [DecidableEq E] (e ω : sphere (0 : E) 1) :
    antipodalDist e ω = sphereSetDist {e, -e} ω := by rw [antipodalDist_def, antipodalPair_eq_pair]

/-- `Metric.antipodalDist e ω` equals `min (sphericalDist ω e) (sphericalDist ω (-e))`. -/
theorem antipodalDist_eq_min (e ω : sphere (0 : E) 1) :
    antipodalDist e ω = min (sphericalDist ω e) (sphericalDist ω (-e)) := by
  rw [antipodalDist_def, sphereSetDist_def, dite_eq_left (antipodalPair_nonempty e)]
  exact (Finset.inf'_cons (Finset.singleton_nonempty (-e)) (fun x ↦ sphericalDist ω x) (b := e)
    (hb := by rw [Finset.mem_singleton]; exact ne_neg_of_mem_sphere e)).trans
    (by rw [Finset.inf'_singleton])

/-- `Metric.antipodalDist e ω` equals `Real.arccos |⟪(ω : E), (e : E)⟫|`. -/
theorem antipodalDist_eq_arccos_abs_inner (e ω : sphere (0 : E) 1) :
    antipodalDist e ω = Real.arccos |⟪(ω : E), (e : E)⟫| := by
  rw [antipodalDist_eq_min, sphericalDist_def, sphericalDist_def, coe_neg_sphere, inner_neg_right]
  rcases le_total 0 ⟪(ω : E), (e : E)⟫ with h | h
  · rw [abs_of_nonneg h, min_eq_left (Real.arccos_le_arccos (by linarith))]
  · rw [abs_of_nonpos h, min_eq_right (Real.arccos_le_arccos (by linarith))]

/-- Antipodal distance is nonnegative. -/
theorem antipodalDist_nonneg (e ω : sphere (0 : E) 1) : 0 ≤ antipodalDist e ω :=
  sphereSetDist_nonneg (antipodalPair e) ω

/-- Antipodal distance is at most `π / 2`. -/
theorem antipodalDist_le_pi_div_two (e ω : sphere (0 : E) 1) : antipodalDist e ω ≤ Real.pi / 2 :=
  sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere
    (antipodalPair_not_subset_openHemisphere e) ω

/-- Antipodal distance is invariant under antipodal reflection of `ω`. -/
@[simp]
theorem antipodalDist_neg_right (e ω : sphere (0 : E) 1) :
    antipodalDist e (-ω) = antipodalDist e ω := by
  simp only [antipodalDist_eq_arccos_abs_inner, coe_neg_sphere, inner_neg_left, abs_neg]

/-- The closed spherical `ε`-neighborhood of a finite set `T` on `Metric.sphere (0 : E) 1`. -/
def sphereNbhd (T : Finset (sphere (0 : E) 1)) (ε : ℝ) : Set (sphere (0 : E) 1) :=
  {ω | sphereSetDist T ω ≤ ε}

/-- Definitional unfolding of `Metric.sphereNbhd`. -/
theorem sphereNbhd_def (T : Finset (sphere (0 : E) 1)) (ε : ℝ) :
    sphereNbhd T ε = {ω : sphere (0 : E) 1 | sphereSetDist T ω ≤ ε} := (rfl)

/-- Membership in `Metric.sphereNbhd T ε` is `Metric.sphereSetDist T ω ≤ ε`. -/
@[simp, grind =]
theorem mem_sphereNbhd {T : Finset (sphere (0 : E) 1)} {ε : ℝ} {ω : sphere (0 : E) 1} :
    ω ∈ sphereNbhd T ε ↔ sphereSetDist T ω ≤ ε := Iff.rfl

/-- Every spherical neighborhood `Metric.sphereNbhd T ε` is closed. -/
theorem isClosed_sphereNbhd (T : Finset (sphere (0 : E) 1)) (ε : ℝ) : IsClosed (sphereNbhd T ε) :=
  isClosed_le (continuous_sphereSetDist T) continuous_const

/-- Every spherical neighborhood `Metric.sphereNbhd T ε` is Borel measurable. -/
theorem measurableSet_sphereNbhd [MeasurableSpace E] [BorelSpace E]
    (T : Finset (sphere (0 : E) 1)) (ε : ℝ) : MeasurableSet (sphereNbhd T ε) :=
  (isClosed_sphereNbhd T ε).measurableSet

end SetDist

/-! ### Spherical Polar Coordinates and Integration -/

section PolarCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical polar parametrization `(θ, t) ↦ cos t • x₀ + sin t • θ` centered at a pole `x₀`. -/
def polarSphere (x₀ : sphere (0 : E) 1) (p : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1 × ℝ) :
    sphere (0 : E) 1 :=
  ⟨Real.cos p.2 • (x₀ : E) + Real.sin p.2 • ((p.1 : (ℝ ∙ (x₀ : E))ᗮ) : E),
    mem_sphere_zero_iff_norm.mpr <| TauCeti.norm_cos_smul_add_sin_smul x₀
      ⟨((p.1 : (ℝ ∙ (x₀ : E))ᗮ) : E), mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere p.1)⟩
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.val.property) p.2⟩

/-- Definitional unfolding of `Metric.polarSphere`. -/
theorem polarSphere_def (x₀ : sphere (0 : E) 1) (p : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1 × ℝ) :
    (polarSphere x₀ p : E) =
      Real.cos p.2 • (x₀ : E) + Real.sin p.2 • ((p.1 : (ℝ ∙ (x₀ : E))ᗮ) : E) := (rfl)

/-- Coercing `Metric.polarSphere x₀ (θ, t)` to `E` gives `cos t • x₀ + sin t • θ`. -/
@[simp, grind =]
theorem coe_polarSphere (x₀ : sphere (0 : E) 1) (θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1) (t : ℝ) :
    (polarSphere x₀ (θ, t) : E) =
      Real.cos t • (x₀ : E) + Real.sin t • ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E) := (rfl)

/-- The spherical polar parametrization is continuous. -/
theorem continuous_polarSphere (x₀ : sphere (0 : E) 1) : Continuous (polarSphere x₀) :=
  Continuous.subtype_mk (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
    ((Real.continuous_sin.comp continuous_snd).smul
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)))) _

/-- Inner product of `Metric.polarSphere x₀ (θ, t)` with the pole `x₀` is `cos t`. -/
theorem inner_polarSphere_self (x₀ : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1) (t : ℝ) :
    ⟪(polarSphere x₀ (θ, t) : E), (x₀ : E)⟫ = Real.cos t := by
  rw [coe_polarSphere, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp θ.val.property, mul_zero, add_zero]

/-- For `t ∈ [0, π]`, the spherical distance from `Metric.polarSphere x₀ (θ, t)` to `x₀` is `t`. -/
theorem sphericalDist_polarSphere_self (x₀ : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    sphericalDist (polarSphere x₀ (θ, t)) x₀ = t := by
  rw [sphericalDist_def, inner_polarSphere_self, Real.arccos_cos ht0 htpi]

end PolarCoordinates

section PolarIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def orthDecompEquiv (x₀ : sphere (0 : E) 1) :
    WithLp 2 (ℝ × (ℝ ∙ (x₀ : E))ᗮ) ≃ₗᵢ[ℝ] E :=
  { toFun := fun p ↦ (WithLp.ofLp p).1 • (x₀ : E) + ((WithLp.ofLp p).2 : E)
    map_add' := fun _ _ ↦ by
      simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]; abel
    map_smul' := fun _ _ ↦ by
      simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul,
        RingHom.id_apply, smul_add, mul_smul]
    invFun := fun x ↦ WithLp.toLp 2 (⟪(x₀ : E), x⟫, ⟨x - ⟪(x₀ : E), x⟫ • (x₀ : E),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere, one_pow, mul_one, sub_self]⟩)
    left_inv := fun p ↦ by
      rcases p with ⟨z, w⟩
      have hinner : ⟪(x₀ : E), z • (x₀ : E) + (w : E)⟫ = z := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere, one_pow, mul_one,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, add_zero]
      apply WithLp.ofLp_injective 2; ext
      · exact hinner
      · simp only [hinner, add_sub_cancel_left]
    right_inv := fun _ ↦ by simp only [add_sub_cancel]
    norm_map' := fun p ↦ by
      rcases p with ⟨z, w⟩
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖z • (x₀ : E) + (w : E)‖ ^ 2 = ‖WithLp.toLp 2 (z, w)‖ ^ 2
      rw [norm_add_sq_real, real_inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, mul_zero, mul_zero,
            add_zero,
        norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs,
        WithLp.prod_norm_sq_eq_of_L2]
      simp [Submodule.norm_coe] }

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_orthogonal_unit (x₀ : sphere (0 : E) 1) :
    Module.finrank ℝ (ℝ ∙ (x₀ : E))ᗮ = Module.finrank ℝ E - 1 := by
  have hx0 : (x₀ : E) ≠ 0 := fun h ↦ by
    have hn := norm_eq_of_mem_sphere x₀; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have h := (ℝ ∙ (x₀ : E)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx0] at h; omega

/-- Product of the equatorial sphere measure with `sin t ^ (d - 2) dt` on `(0, π)`. -/
def polarMeasure (x₀ : sphere (0 : E) 1) : Measure (sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1 × ℝ) :=
  (volume : Measure (ℝ ∙ (x₀ : E))ᗮ).toSphere.prod
    ((volume.restrict (Ioo (0 : ℝ) Real.pi)).withDensity
      fun t ↦ ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)))

/-- Definitional unfolding of `Metric.polarMeasure`. -/
theorem polarMeasure_def (x₀ : sphere (0 : E) 1) :
    polarMeasure x₀ = (volume : Measure (ℝ ∙ (x₀ : E))ᗮ).toSphere.prod
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)).withDensity
        fun t ↦ ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2))) := (rfl)

private lemma isFiniteMeasure_latitudeMeasure (d : ℕ) :
    IsFiniteMeasure ((volume.restrict (Ioo (0 : ℝ) Real.pi)).withDensity
      fun t ↦ ENNReal.ofReal (Real.sin t ^ (d - 2))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t ^ (d - 2))
      ≤ ∫⁻ _t in Ioo (0 : ℝ) Real.pi, (1 : ℝ≥0∞) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_one ▸
          ENNReal.ofReal_le_ofReal (pow_le_one₀
            (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le) (Real.sin_le_one t))
    _ = volume (Ioo (0 : ℝ) Real.pi) := by simp
    _ < ⊤ := measure_Ioo_lt_top⟩

private lemma lintegral_Ioo_pow_unit {d : ℕ} (hd : 0 < d) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (d - 1)) = (d : ℝ≥0∞)⁻¹ := by
  rw [TauCeti.lintegral_ofReal_pow_Ioo (d - 1) zero_le_one, one_pow, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity),
    show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast Nat.sub_add_cancel hd,
    ENNReal.ofReal_natCast]

private lemma lintegral_halfPlane_polar {d : ℕ} (hd : 2 ≤ d)
    (x₀ : sphere (0 : E) 1) (θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1)
    {f : sphere (0 : E) 1 → ℝ≥0∞} (hf : Measurable f)
    {proj : E → sphere (0 : E) 1} (hproj_meas : Measurable proj)
    (hproj_smul : ∀ r : ℝ, 0 < r → ∀ ω : sphere (0 : E) 1, proj (r • (ω : E)) = ω) :
    ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 2)) *
        ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) ‖z • (x₀ : E) + ρ • ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E)‖ *
          f (proj (z • (x₀ : E) + ρ • ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E)))) =
      (d : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin t ^ (d - 2)) * f (polarSphere x₀ (θ, t)) := by
  let F : E → ℝ≥0∞ := fun x ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) ‖x‖ * f (proj x)
  have hF_meas : Measurable F :=
    ((measurable_const.indicator measurableSet_Ioo).comp continuous_norm.measurable).mul
      (hf.comp hproj_meas)
  let G : ℝ × ℝ → ℝ≥0∞ := (Set.univ ×ˢ Ioi (0 : ℝ)).indicator fun q ↦
    ENNReal.ofReal (q.2 ^ (d - 2)) * F (q.1 • (x₀ : E) + q.2 • ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E))
  have hG_meas : Measurable G :=
    (((measurable_snd.pow_const _).ennreal_ofReal).mul <| hF_meas.comp
      ((measurable_fst.smul measurable_const).add (measurable_snd.smul measurable_const))).indicator
      (MeasurableSet.univ.prod measurableSet_Ioi)
  have h2d : ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 2)) * F (z • (x₀ : E) + ρ • ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E)) =
      ∫⁻ q : ℝ × ℝ, G q := by
    rw [Measure.volume_eq_prod, lintegral_prod G hG_meas.aemeasurable]
    refine lintegral_congr fun z ↦ (lintegral_indicator measurableSet_Ioi _).symm.trans <|
      lintegral_congr fun ρ ↦ by by_cases hρ : 0 < ρ <;> simp [G, hρ]
  rw [h2d, ← lintegral_comp_polarCoord_symm G]
  have htarget : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • G (polarCoord.symm p) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (p.1 ^ (d - 1)) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) p.1 *
          (ENNReal.ofReal (Real.sin p.2 ^ (d - 2)) * f (polarSphere x₀ (θ, p.2))) := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine lintegral_congr fun ⟨r, t⟩ ↦ ?_
    by_cases hp : (r, t) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi
    · rcases hp with ⟨hr, ht0, htpi⟩
      rw [indicator_of_mem (⟨hr, by linarith [Real.pi_pos], htpi⟩ : (r, t) ∈ polarCoord.target),
        indicator_of_mem (⟨hr, ht0, htpi⟩ : (r, t) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi)]
      have hpow : ENNReal.ofReal r * ENNReal.ofReal ((r * Real.sin t) ^ (d - 2)) =
          ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (Real.sin t ^ (d - 2)) := by
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_assoc,
          ← ENNReal.ofReal_mul hr.le, ← pow_succ', show d - 2 + 1 = d - 1 by omega]
      dsimp only [G]
      rw [indicator_of_mem (⟨trivial, mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)⟩ :
        polarCoord.symm (r, t) ∈ Set.univ ×ˢ Ioi (0 : ℝ)), polarCoord_symm_apply]
      dsimp only [F]
      rw [show (r * Real.cos t) • (x₀ : E) + (r * Real.sin t) • ((θ : (ℝ ∙ (x₀ : E))ᗮ) : E) =
          r • (polarSphere x₀ (θ, t) : E) by rw [coe_polarSphere, smul_add, mul_smul, mul_smul],
        norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, hproj_smul r hr,
        smul_eq_mul, ← mul_assoc, hpow]; ring
    · rw [indicator_of_notMem hp]
      by_cases hp' : (r, t) ∈ polarCoord.target
      · rw [indicator_of_mem hp']; dsimp only [G]
        rw [indicator_of_notMem (fun (h : polarCoord.symm (r, t) ∈ Set.univ ×ˢ Ioi (0 : ℝ)) ↦
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hp'.1.le
            (Real.sin_nonpos_of_nonpos_of_neg_pi_le
              (by by_contra hlt; exact hp ⟨hp'.1, not_le.mp hlt, hp'.2.2⟩) hp'.2.1.le)) h.2),
          smul_zero]
      · rw [indicator_of_notMem hp']
  have hm1 : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ (d - 1)) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) r :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul (measurable_const.indicator measurableSet_Ioo)
  have hm2 : Measurable fun t : ℝ ↦
      ENNReal.ofReal (Real.sin t ^ (d - 2)) * f (polarSphere x₀ (θ, t)) :=
    ((Real.continuous_sin.measurable.pow_const _).ennreal_ofReal).mul <|
      hf.comp ((continuous_polarSphere x₀).measurable.comp (measurable_const.prodMk measurable_id))
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
  congr 1
  rw [← lintegral_Ioo_pow_unit (by omega), ← Ioi_inter_Iio, inter_comm (Ioi _),
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    by_cases hr1 : r < 1 <;> simp [hr, hr1]

/-- **Spherical polar coordinate integration (lower Lebesgue integral).** In dimension `d ≥ 2`,
integrating measurable `f : sphere (0 : E) 1 → ℝ≥0∞` against `(volume : Measure E).toSphere`
factors into `sin t ^ (d - 2) * f (cos t • x₀ + sin t • θ)` on `t ∈ (0, π)` and `θ ∈ S((ℝ ∙ x₀)ᗮ)`.
-/
theorem lintegral_toSphere_eq_lintegral_polar (hd : 2 ≤ Module.finrank ℝ E)
    (x₀ : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(volume : Measure E).toSphere =
      ∫⁻ θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1,
        ∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)) *
            f (polarSphere x₀ (θ, t)) ∂volume ∂(volume : Measure (ℝ ∙ (x₀ : E))ᗮ).toSphere := by
  classical
  set d := Module.finrank ℝ E; set W := (ℝ ∙ (x₀ : E))ᗮ
  have hd_pos : 0 < d := by omega
  have hW_dim : Module.finrank ℝ W = d - 1 := finrank_orthogonal_unit x₀
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd_pos
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hW_dim]; omega)
  let proj : E → sphere (0 : E) 1 := fun x ↦ if hx : x = 0 then x₀ else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hproj_meas : Measurable proj := Measurable.subtype_mk <|
    (show (fun x : E ↦ (proj x : E)) = fun x : E ↦ if x = 0 then (x₀ : E) else ‖x‖⁻¹ • x from
      funext fun x ↦ by by_cases hx : x = 0 <;> simp [proj, hx]) ▸
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (continuous_norm.measurable.inv.smul measurable_id)
  have hproj_smul : ∀ (r : ℝ), 0 < r → ∀ (ω : sphere (0 : E) 1), proj (r • (ω : E)) = ω := by
    intro r hr ω
    have hne : r • (ω : E) ≠ 0 := smul_ne_zero hr.ne' fun h ↦ by
      have hn := norm_eq_of_mem_sphere ω; rw [h, norm_zero] at hn; exact zero_ne_one hn
    simp only [proj, dite_eq_right hne]; apply Subtype.ext
    change ‖r • (ω : E)‖⁻¹ • (r • (ω : E)) = (ω : E)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  let F : E → ℝ≥0∞ := fun x ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) ‖x‖ * f (proj x)
  have hF_meas : Measurable F :=
    ((measurable_const.indicator measurableSet_Ioo).comp continuous_norm.measurable).mul
      (hf.comp hproj_meas)
  have hLHS : ∫⁻ x, F x ∂volume = (d : ℝ≥0∞)⁻¹ * ∫⁻ ω, f ω ∂(volume : Measure E).toSphere := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hF_meas, ← lintegral_const_mul _ hf]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_Ioo_pow_unit hd_pos, ← lintegral_mul_const _ (by fun_prop), ← Ioi_inter_Iio,
      inter_comm (Ioi _), ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [F]
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, hproj_smul r hr ω]
    by_cases hr1 : r < 1
    · simp [d, mem_Ioo.mpr ⟨hr, hr1⟩, hr1]
    · simp [hr1]
  let Ψ : ℝ × W ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × W)).trans (orthDecompEquiv x₀).toHomeomorph.toMeasurableEquiv
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (orthDecompEquiv x₀).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ W)
  have hRHS : ∫⁻ x, F x ∂volume = (d : ℝ≥0∞)⁻¹ * ∫⁻ θ : sphere (0 : W) 1,
      ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t ^ (d - 2)) *
        f (polarSphere x₀ (θ, t)) ∂volume ∂(volume : Measure W).toSphere := by
    rw [← hΨ_mp.lintegral_comp_emb Ψ.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × W ↦ F (Ψ p)) (hF_meas.comp Ψ.measurable).aemeasurable]
    have hstep1 : ∀ z : ℝ, ∫⁻ w : W, F (Ψ (z, w)) ∂volume =
        ∫⁻ θ : sphere (0 : W) 1, ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (d - 2)) * F (z • (x₀ : E) + ρ • ((θ : W) : E))
            ∂volume ∂(volume : Measure W).toSphere := fun z ↦ by
      have hfm : Measurable fun w : W ↦ F (z • (x₀ : E) + (w : E)) :=
        hF_meas.comp (measurable_const.add continuous_subtypeVal.measurable)
      simpa only [show ∀ p : ℝ × W, Ψ p = p.1 • (x₀ : E) + (p.2 : E) from fun _ ↦ rfl,
        Submodule.coe_smul, show Module.finrank ℝ W - 1 = d - 2 by omega] using
        TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure W)) hfm
    simp_rw [hstep1]
    have hswap : Measurable fun p : ℝ × sphere (0 : W) 1 ↦ ∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 2)) * F (p.1 • (x₀ : E) + ρ • ((p.2 : W) : E)) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) <|
        ((measurable_snd.pow_const (d - 2)).ennreal_ofReal).mul <| hF_meas.comp
          ((measurable_fst.fst.smul measurable_const).add
            (measurable_snd.smul (continuous_subtypeVal.measurable.comp
              (continuous_subtypeVal.measurable.comp measurable_fst.snd))))
    rw [lintegral_lintegral_swap hswap.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd_pos.ne'))]
    exact lintegral_congr fun θ ↦ lintegral_halfPlane_polar hd x₀ θ hf hproj_meas hproj_smul
  have hmul := congrArg (fun x ↦ (d : ℝ≥0∞) * x) (hLHS.symm.trans hRHS)
  rwa [← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hd_pos.ne') (ENNReal.natCast_ne_top d),
    one_mul, one_mul] at hmul

/-- **Spherical polar coordinates are measure-preserving.** In dimension `d ≥ 2`, the pushforward of
`Metric.polarMeasure x₀` along `Metric.polarSphere x₀` equals `(volume : Measure E).toSphere`. -/
theorem measurePreserving_polarSphere (hd : 2 ≤ Module.finrank ℝ E) (x₀ : sphere (0 : E) 1) :
    MeasurePreserving (polarSphere x₀) (polarMeasure x₀) (volume : Measure E).toSphere := by
  refine ⟨(continuous_polarSphere x₀).measurable, ?_⟩
  have := isFiniteMeasure_latitudeMeasure (Module.finrank ℝ E)
  ext s hs
  have hpre := (continuous_polarSphere x₀).measurable hs
  rw [Measure.map_apply (continuous_polarSphere x₀).measurable hs, ← lintegral_indicator_one hs,
    lintegral_toSphere_eq_lintegral_polar hd x₀ (measurable_one.indicator hs), polarMeasure_def,
    ← lintegral_indicator_one hpre, lintegral_prod _ (measurable_one.indicator hpre).aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  have hEq : (fun t : ℝ ↦ (polarSphere x₀ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ, t)) =
      fun t ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarSphere x₀ (θ, t)) :=
    funext fun t ↦ by by_cases hmem : polarSphere x₀ (θ, t) ∈ s <;> simp [hmem]
  rw [show (fun t : ℝ ↦ (polarSphere x₀ ⁻¹' s).indicator 1 (θ, t)) =
      fun t ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarSphere x₀ (θ, t)) from hEq]
  exact lintegral_withDensity_eq_lintegral_mul _
    ((Real.continuous_sin.measurable.pow_const _).ennreal_ofReal) <|
    (measurable_one.indicator hs).comp
      ((continuous_polarSphere x₀).measurable.comp (measurable_const.prodMk measurable_id))

/-- **Spherical polar coordinate integration (Bochner integral).** In dimension `d ≥ 2`, an
integrable function `f : sphere (0 : E) 1 → F` integrates in spherical polar coordinates at `x₀`. -/
theorem integral_toSphere_eq_integral_polar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : 2 ≤ Module.finrank ℝ E) (x₀ : sphere (0 : E) 1) {f : sphere (0 : E) 1 → F}
    (hf : Integrable f (volume : Measure E).toSphere) :
    ∫ ω, f ω ∂(volume : Measure E).toSphere =
      ∫ θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1,
        ∫ t in Ioo (0 : ℝ) Real.pi,
          Real.sin t ^ (Module.finrank ℝ E - 2) • f (polarSphere x₀ (θ, t))
            ∂volume ∂(volume : Measure (ℝ ∙ (x₀ : E))ᗮ).toSphere := by
  have := isFiniteMeasure_latitudeMeasure (Module.finrank ℝ E)
  have hmp := measurePreserving_polarSphere hd x₀
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hf.aestronglyMeasurable), polarMeasure_def,
    integral_prod (fun p ↦ f (polarSphere x₀ p)) (hmp.integrable_comp_of_integrable hf)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul
    ((Real.continuous_sin.measurable.pow_const _).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le) _)]

private def clampHalfPi (h : ℝ → ℝ) (t : ℝ) : ℝ := h (max 0 (min t (Real.pi / 2)))

private lemma clampHalfPi_mem (t : ℝ) : max 0 (min t (Real.pi / 2)) ∈ Icc 0 (Real.pi / 2) :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

private lemma monotone_clampHalfPi {h : ℝ → ℝ} (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) :
    Monotone (clampHalfPi h) := fun _ _ hab ↦
  hh (clampHalfPi_mem _) (clampHalfPi_mem _) (max_le_max_left 0 (min_le_min_right _ hab))

private lemma clampHalfPi_eq {h : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) :
    clampHalfPi h t = h t := by simp only [clampHalfPi, min_eq_left ht.2, max_eq_right ht.1]

private lemma abs_le_of_monotoneOn_halfPi {h : ℝ → ℝ} (hh : MonotoneOn h (Icc 0 (Real.pi / 2)))
    {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) : |h t| ≤ max |h 0| |h (Real.pi / 2)| := by
  have h1 := hh ⟨le_rfl, by positivity⟩ ht ht.1; have h2 := hh ht ⟨by positivity, le_rfl⟩ ht.2
  exact abs_le.mpr ⟨by linarith [neg_abs_le (h 0), le_max_left |h 0| |h (Real.pi / 2)|],
    by linarith [le_abs_self (h (Real.pi / 2)), le_max_right |h 0| |h (Real.pi / 2)|]⟩

private lemma integrable_comp_monotoneOn_halfPi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g)
    (hg_mem : ∀ x, g x ∈ Icc 0 (Real.pi / 2)) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) : Integrable (fun x ↦ h (g x)) μ :=
  Integrable.of_bound ((show (fun x ↦ h (g x)) = fun x ↦ clampHalfPi h (g x) from
      funext fun x ↦ (clampHalfPi_eq (hg_mem x)).symm) ▸
    ((monotone_clampHalfPi hh).measurable.comp hg).aestronglyMeasurable)
    (max |h 0| |h (Real.pi / 2)|) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_of_monotoneOn_halfPi hh (hg_mem x))

private lemma integrableOn_clampHalfPi_mul_sin_pow (k : ℕ) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) {s : Set ℝ} (hs : volume s < ⊤) :
    IntegrableOn (fun t ↦ clampHalfPi h t * Real.sin t ^ k) s :=
  IntegrableOn.of_bound hs ((monotone_clampHalfPi hh).measurable.mul
    (Real.continuous_sin.measurable.pow_const _)).aestronglyMeasurable
    (max |h 0| |h (Real.pi / 2)|) (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [clampHalfPi]
      have hsin : |Real.sin t ^ k| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      simpa only [mul_one] using mul_le_mul (abs_le_of_monotoneOn_halfPi hh (clampHalfPi_mem t))
        hsin (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _)))

private lemma intervalIntegrable_mul_sin_pow_halfPi (k : ℕ) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) {a b : ℝ}
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) :
    IntervalIntegrable (fun t ↦ h t * Real.sin t ^ k) volume a b :=
  (((integrableOn_clampHalfPi_mul_sin_pow k hh measure_Icc_lt_top).congr_fun
    (fun _ ht ↦ by rw [clampHalfPi_eq ht]) measurableSet_Icc).mono_set
    (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- **Antipodal-distance integration formula.** In dimension `d ≥ 2`, if `h : ℝ → ℝ` is monotone on
`[0, π / 2]`, then
`∫ ω, h (antipodalDist e ω) ∂σ = 2 * |S^{d - 2}| * ∫ t in 0..π / 2, h t * sin t ^ (d - 2)`. -/
theorem integral_antipodalDist_eq (hd : 2 ≤ Module.finrank ℝ E) (e : sphere (0 : E) 1)
    {h : ℝ → ℝ} (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) :
    ∫ ω, h (antipodalDist e ω) ∂(volume : Measure E).toSphere =
      2 * TauCeti.roundSphereVolume (Module.finrank ℝ E - 2) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ (Module.finrank ℝ E - 2) := by
  set d := Module.finrank ℝ E; set W := (ℝ ∙ (e : E))ᗮ
  have hW_dim : Module.finrank ℝ W = d - 1 := finrank_orthogonal_unit e
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [integral_toSphere_eq_integral_polar hd e (show Integrable (fun ω ↦ h (antipodalDist e ω)) _
    from integrable_comp_monotoneOn_halfPi (continuous_sphereSetDist (antipodalPair e)).measurable
      (fun ω ↦ ⟨antipodalDist_nonneg e ω, antipodalDist_le_pi_div_two e ω⟩) hh)]
  have hinner : ∀ θ : sphere (0 : W) 1,
      ∫ t in Ioo (0 : ℝ) Real.pi,
          Real.sin t ^ (d - 2) • h (antipodalDist e (polarSphere e (θ, t))) =
        2 * ∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ (d - 2) := fun θ ↦ by
    have hfl : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2),
        Real.sin t ^ (d - 2) • h (antipodalDist e (polarSphere e (θ, t))) =
          h t * Real.sin t ^ (d - 2) := fun t ht ↦ by
      rw [antipodalDist_eq_arccos_abs_inner, inner_polarSphere_self,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩),
        Real.arccos_cos ht.1 (by linarith [ht.2, Real.pi_pos]), smul_eq_mul, mul_comm]
    have hfr : ∀ t ∈ Icc (Real.pi / 2) Real.pi,
        Real.sin t ^ (d - 2) • h (antipodalDist e (polarSphere e (θ, t))) =
          h (Real.pi - t) * Real.sin (Real.pi - t) ^ (d - 2) := fun t ht ↦ by
      rw [antipodalDist_eq_arccos_abs_inner, inner_polarSphere_self,
        abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1
          (by linarith [ht.2, Real.pi_pos])), ← Real.cos_pi_sub,
        Real.arccos_cos (by linarith [ht.2]) (by linarith [ht.1, Real.pi_pos]),
        Real.sin_pi_sub, smul_eq_mul, mul_comm]
    have hint_l : IntervalIntegrable (fun t ↦ Real.sin t ^ (d - 2) •
        h (antipodalDist e (polarSphere e (θ, t)))) volume 0 (Real.pi / 2) :=
      (intervalIntegrable_mul_sin_pow_halfPi (d - 2) hh ⟨le_rfl, hpi2⟩ ⟨hpi2, le_rfl⟩).congr
        fun t ht ↦ by rw [uIoc_of_le hpi2] at ht; exact (hfl t ⟨ht.1.le, ht.2⟩).symm
    have hint_r : IntervalIntegrable (fun t ↦ Real.sin t ^ (d - 2) •
        h (antipodalDist e (polarSphere e (θ, t)))) volume (Real.pi / 2) Real.pi := by
      have href := (intervalIntegrable_mul_sin_pow_halfPi (d - 2) hh ⟨hpi2, le_rfl⟩
        ⟨le_rfl, hpi2⟩).comp_sub_left Real.pi
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at href
      exact href.congr fun t ht ↦ by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht; exact (hfr t ⟨ht.1.le, ht.2⟩).symm
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r, two_mul]
    congr 1
    · exact intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hpi2] at ht; exact hfl t ht
    · calc ∫ t in (Real.pi / 2)..Real.pi,
            Real.sin t ^ (d - 2) • h (antipodalDist e (polarSphere e (θ, t)))
          = ∫ t in (Real.pi / 2)..Real.pi,
              h (Real.pi - t) * Real.sin (Real.pi - t) ^ (d - 2) :=
            intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht; exact hfr t ht
        _ = ∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ (d - 2) := by
            simpa only [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using
              intervalIntegral.integral_comp_sub_left (fun u ↦ h u * Real.sin u ^ (d - 2)) Real.pi
                (a := Real.pi / 2) (b := Real.pi)
  rw [integral_congr_ae (ae_of_all _ hinner), integral_const, smul_eq_mul]
  have hW_eq : Module.finrank ℝ W = (d - 2) + 1 := by omega
  rw [Measure.real, TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).comap_apply, image_univ,
    Subtype.range_coe, hW_eq, Nat.add_sub_cancel,
    TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hW_eq,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos _).le]; ring

end PolarIntegration

/-! ### Voronoi Cells, Spherical Comparison, and Strict Equality Rigidity -/

section VoronoiComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spherical Voronoi cell of `x` with respect to a finite subset `T ⊆ Metric.sphere (0 : E) 1`.
-/
def sphericalVoronoiCell (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1) :
    Set (sphere (0 : E) 1) :=
  {ω | sphericalDist ω x = sphereSetDist T ω}

/-- Definitional unfolding of `Metric.sphericalVoronoiCell`. -/
theorem sphericalVoronoiCell_def (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1) :
    sphericalVoronoiCell T x =
      {ω : sphere (0 : E) 1 | sphericalDist ω x = sphereSetDist T ω} := (rfl)

/-- Membership in `Metric.sphericalVoronoiCell T x` is `sphericalDist ω x = sphereSetDist T ω`. -/
@[simp, grind =]
theorem mem_sphericalVoronoiCell {T : Finset (sphere (0 : E) 1)} {x ω : sphere (0 : E) 1} :
    ω ∈ sphericalVoronoiCell T x ↔ sphericalDist ω x = sphereSetDist T ω := Iff.rfl

/-- For `x ∈ T`, `ω ∈ Metric.sphericalVoronoiCell T x` iff `⟪ω, y⟫ ≤ ⟪ω, x⟫` for all `y ∈ T`. -/
theorem mem_sphericalVoronoiCell_iff_forall_inner_le {T : Finset (sphere (0 : E) 1)}
    {x : sphere (0 : E) 1} (hx : x ∈ T) {ω : sphere (0 : E) 1} :
    ω ∈ sphericalVoronoiCell T x ↔ ∀ y ∈ T, ⟪(ω : E), (y : E)⟫ ≤ ⟪(ω : E), (x : E)⟫ := by
  rw [mem_sphericalVoronoiCell]
  refine ⟨fun h y hy ↦ (sphericalDist_le_iff ω x ω y).mp (h ▸ sphereSetDist_le hy ω), fun h ↦
    le_antisymm ?_ (sphereSetDist_le hx ω)⟩
  obtain ⟨y, hy, hyEq⟩ := exists_mem_sphereSetDist_eq ⟨x, hx⟩ ω
  rw [← hyEq]; exact (sphericalDist_le_iff ω x ω y).mpr (h y hy)

/-- Every spherical Voronoi cell is closed in `Metric.sphere (0 : E) 1`. -/
theorem isClosed_sphericalVoronoiCell (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1) :
    IsClosed (sphericalVoronoiCell T x) :=
  isClosed_eq (by change Continuous fun ω : sphere (0 : E) 1 ↦ Real.arccos ⟪(ω : E), (x : E)⟫
                  fun_prop)
    (continuous_sphereSetDist T)

/-- For a nonempty finite set `T`, the spherical Voronoi cells of points in `T` cover the unit
sphere. -/
theorem biUnion_sphericalVoronoiCell_eq_univ {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty) :
    (⋃ x ∈ T, sphericalVoronoiCell T x) = Set.univ := by
  ext ω; simp only [mem_iUnion, mem_sphericalVoronoiCell, mem_univ, iff_true]
  obtain ⟨x, hx, hEq⟩ := exists_mem_sphereSetDist_eq hT ω; exact ⟨x, hx, hEq⟩

private def voronoiCutoff (x y : sphere (0 : E) 1) (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) : ℝ :=
  if 0 < ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫ then
    Real.arctan ((1 - ⟪(x : E), (y : E)⟫) / ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫)
  else Real.pi / 2

/-- The spherical Voronoi radial function `ρ_x(θ) ∈ [0, π / 2]` of
`Metric.sphericalVoronoiCell T x` in equatorial direction `θ ∈ sphere (0 : (ℝ ∙ x)ᗮ) 1`. -/
def voronoiRadius (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) : ℝ :=
  if h : T.Nonempty then min (Real.pi / 2) (T.inf' h fun y ↦ voronoiCutoff x y θ)
  else Real.pi / 2

/-- Definitional unfolding of `Metric.voronoiRadius`. -/
theorem voronoiRadius_def (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) :
    voronoiRadius T x θ =
      if h : T.Nonempty then
        min (Real.pi / 2) (T.inf' h fun y ↦
          if 0 < ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫ then
            Real.arctan ((1 - ⟪(x : E), (y : E)⟫) / ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫)
          else Real.pi / 2)
      else Real.pi / 2 := (rfl)

private lemma voronoiCutoff_pos (x y : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) : 0 < voronoiCutoff x y θ := by
  dsimp only [voronoiCutoff]; split_ifs with hpos
  · exact Real.arctan_pos.mpr (div_pos (sub_pos.mpr (inner_lt_one_of_ne fun h ↦ by
      subst h; linarith [Submodule.mem_orthogonal_singleton_iff_inner_left.mp θ.val.property]))
          hpos)
  · positivity

private lemma le_voronoiRadius_iff (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) (r : ℝ) :
    r ≤ voronoiRadius T x θ ↔ r ≤ Real.pi / 2 ∧ ∀ y ∈ T, r ≤ voronoiCutoff x y θ := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [voronoiRadius]
  · simp only [voronoiRadius, dite_eq_left hT, le_min_iff, Finset.le_inf'_iff]

private lemma voronoiRadius_spec (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) :
    ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (t < voronoiRadius T x θ → ∀ y ∈ T, y ≠ x →
        ⟪(polarSphere x (θ, t) : E), (y : E)⟫ < ⟪(polarSphere x (θ, t) : E), (x : E)⟫) ∧
      (voronoiRadius T x θ < t → ∃ y ∈ T,
        ⟪(polarSphere x (θ, t) : E), (x : E)⟫ < ⟪(polarSphere x (θ, t) : E), (y : E)⟫) := by
  intro t ht
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hdiff : ∀ y : sphere (0 : E) 1,
      ⟪(polarSphere x (θ, t) : E), (x : E)⟫ - ⟪(polarSphere x (θ, t) : E), (y : E)⟫ =
        Real.cos t * (1 - ⟪(x : E), (y : E)⟫) -
          Real.sin t * ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫ := fun y ↦ by
    rw [inner_polarSphere_self, coe_polarSphere, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]; ring
  have htanIoo : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  refine ⟨fun ht_lt y hy hyx ↦ ?_, fun hrad_lt ↦ ?_⟩
  · have hlt_cut := lt_of_lt_of_le ht_lt (((le_voronoiRadius_iff T x θ _).mp le_rfl).2 y hy)
    by_cases hpos : 0 < ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫
    · have htan := Real.strictMonoOn_tan htanIoo
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        (by simpa only [voronoiCutoff, ite_eq_left hpos] using hlt_cut)
      rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos hpos] at htan
      linarith [hdiff y]
    · have := not_lt.mp hpos; have := inner_lt_one_of_ne hyx; nlinarith [hdiff y]
  · have hnot := not_le.mpr hrad_lt
    rw [le_voronoiRadius_iff, not_and_or] at hnot
    rcases hnot with hpi | hex
    · exact absurd ht.2.le hpi
    · push Not at hex; obtain ⟨y, hy, hcut_lt⟩ := hex; refine ⟨y, hy, ?_⟩
      have hpos : 0 < ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫ := by
        by_contra hnp; simp only [voronoiCutoff, ite_eq_right hnp] at hcut_lt; linarith [ht.2]
      have htan := Real.strictMonoOn_tan
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ htanIoo
        (by simpa only [voronoiCutoff, ite_eq_left hpos] using hcut_lt)
      rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hpos hcos] at htan
      linarith [hdiff y]

/-- The Voronoi radial function is strictly positive. -/
theorem voronoiRadius_pos (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) : 0 < voronoiRadius T x θ := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [voronoiRadius, Real.pi_pos]
  · rw [voronoiRadius, dite_eq_left hT, lt_min_iff, Finset.lt_inf'_iff]
    exact ⟨by positivity, fun y _ ↦ voronoiCutoff_pos x y θ⟩

/-- The Voronoi radial function lies in `[0, π / 2]`. -/
theorem voronoiRadius_mem_Icc (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1)
    (θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1) : voronoiRadius T x θ ∈ Icc 0 (Real.pi / 2) :=
  ⟨(voronoiRadius_pos T x θ).le, ((le_voronoiRadius_iff T x θ _).mp le_rfl).1⟩

/-- `Metric.voronoiRadius T x` is continuous on the equatorial unit sphere. -/
theorem continuous_voronoiRadius (T : Finset (sphere (0 : E) 1)) (x : sphere (0 : E) 1) :
    Continuous (voronoiRadius T x) := by
  have hcut_cont : ∀ y : sphere (0 : E) 1, Continuous (voronoiCutoff x y) := fun y ↦ by
    by_cases hyx : y = x
    · subst hyx
      rw [show voronoiCutoff y y = fun _ ↦ Real.pi / 2 from funext fun θ ↦ by
        simp [voronoiCutoff, Submodule.mem_orthogonal_singleton_iff_inner_left.mp θ.val.property]]
      exact continuous_const
    · have hc_pos : 0 < 1 - ⟪(x : E), (y : E)⟫ := sub_pos.mpr (inner_lt_one_of_ne hyx)
      rw [show voronoiCutoff x y = fun θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1 ↦ Real.pi / 2 -
          Real.arctan (max ⟪((θ : (ℝ ∙ (x : E))ᗮ) : E), (y : E)⟫ 0 /
            (1 - ⟪(x : E), (y : E)⟫)) from funext fun θ ↦ by
        dsimp only [voronoiCutoff]; split_ifs with hpos
        · rw [max_eq_left hpos.le, ← inv_div, Real.arctan_inv_of_pos (div_pos hpos hc_pos)]
        · rw [max_eq_right (not_lt.mp hpos), zero_div, Real.arctan_zero, sub_zero]]
      exact continuous_const.sub (Real.continuous_arctan.comp
        ((((continuous_subtypeVal.comp continuous_subtypeVal).inner continuous_const).max
          continuous_const).div_const _))
  by_cases hT : T.Nonempty
  · rw [show voronoiRadius T x =
      fun θ ↦ min (Real.pi / 2) (T.inf' hT fun y ↦ voronoiCutoff x y θ) from
        funext fun _ ↦ dite_eq_left hT]
    exact continuous_const.min
      (continuous_finset_inf' T hT (fun y θ ↦ voronoiCutoff x y θ) fun y _ ↦ hcut_cont y)
  · rw [show voronoiRadius T x = fun _ ↦ Real.pi / 2 from funext fun _ ↦ dite_eq_right hT]
    exact continuous_const

private lemma continuous_voronoi_radial_integral (T : Finset (sphere (0 : E) 1))
    (x : sphere (0 : E) 1) (k : ℕ) {h : ℝ → ℝ} (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) :
    Continuous fun θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1 ↦
      ∫ t in (0 : ℝ)..(voronoiRadius T x θ), h t * Real.sin t ^ k := by
  rw [show (fun θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1 ↦
        ∫ t in (0 : ℝ)..(voronoiRadius T x θ), h t * Real.sin t ^ k) =
      fun θ ↦ ∫ t in (0 : ℝ)..(voronoiRadius T x θ), clampHalfPi h t * Real.sin t ^ k from
    funext fun θ ↦ intervalIntegral.integral_congr fun t ht ↦ by
      have hr := voronoiRadius_mem_Icc T x θ
      rw [uIcc_of_le hr.1] at ht; rw [clampHalfPi_eq ⟨ht.1, ht.2.trans hr.2⟩]]
  exact (intervalIntegral.continuous_primitive (fun _ _ ↦
    (integrableOn_clampHalfPi_mul_sin_pow k hh measure_Icc_lt_top).intervalIntegrable) 0).comp
    (continuous_voronoiRadius T x)

end VoronoiComparison

section SphericalComparisonMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sin_pow_nonneg_halfPi (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin t ^ k :=
  pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])) k

private lemma sin_pow_integral_pos (k : ℕ) {a b : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) : 0 < ∫ t in a..b, Real.sin t ^ k :=
  intervalIntegral.integral_pos hab (Real.continuous_sin.pow k).continuousOn
    (fun t ht ↦ sin_pow_nonneg_halfPi k ⟨ha.trans ht.1.le, ht.2.trans hb⟩)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])) k⟩

private lemma weighted_integral_le_right (k : ℕ) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) {a b : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2))
    (hb : b ∈ Icc 0 (Real.pi / 2)) (hab : a ≤ b) :
    ∫ t in a..b, h t * Real.sin t ^ k ≤ h b * ∫ t in a..b, Real.sin t ^ k := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (intervalIntegrable_mul_sin_pow_halfPi k hh ha hb)
    ((Real.continuous_sin.pow k).intervalIntegrable a b |>.const_mul _) fun _ ht ↦
      mul_le_mul_of_nonneg_right (hh ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb ht.2)
        (sin_pow_nonneg_halfPi k ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)

private lemma weighted_integral_split (k : ℕ) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) {r : ℝ} (hr : r ∈ Icc 0 (Real.pi / 2)) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ k) =
        (∫ t in (0 : ℝ)..r, h t * Real.sin t ^ k) +
          ∫ t in r..(Real.pi / 2), h t * Real.sin t ^ k ∧
      (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ k) =
        (∫ t in (0 : ℝ)..r, Real.sin t ^ k) + ∫ t in r..(Real.pi / 2), Real.sin t ^ k ∧
      h r * ∫ t in r..(Real.pi / 2), Real.sin t ^ k ≤
        ∫ t in r..(Real.pi / 2), h t * Real.sin t ^ k :=
  ⟨(intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_sin_pow_halfPi k hh ⟨le_rfl, by positivity⟩ hr)
      (intervalIntegrable_mul_sin_pow_halfPi k hh hr ⟨by positivity, le_rfl⟩)).symm,
    (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_sin.pow k).intervalIntegrable 0 r)
      ((Real.continuous_sin.pow k).intervalIntegrable r (Real.pi / 2))).symm,
    by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr.2
        ((Real.continuous_sin.pow k).intervalIntegrable _ _ |>.const_mul _)
        (intervalIntegrable_mul_sin_pow_halfPi k hh hr ⟨by positivity, le_rfl⟩) fun _ ht ↦
          mul_le_mul_of_nonneg_right (hh hr ⟨hr.1.trans ht.1, ht.2⟩ ht.1)
            (sin_pow_nonneg_halfPi k ⟨hr.1.trans ht.1, ht.2⟩)⟩

private lemma weighted_integral_le_mul_average (k : ℕ) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) {r : ℝ} (hr : r ∈ Icc 0 (Real.pi / 2)) :
    (∫ t in (0 : ℝ)..r, h t * Real.sin t ^ k) * (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ k) ≤
      (∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ k) *
        (∫ t in (0 : ℝ)..r, Real.sin t ^ k) := by
  obtain ⟨hsh, hss, hA2⟩ := weighted_integral_split k hh hr
  have hA1 := weighted_integral_le_right k hh ⟨le_rfl, by positivity⟩ hr hr.1
  have hS1 : 0 ≤ ∫ t in (0 : ℝ)..r, Real.sin t ^ k :=
    intervalIntegral.integral_nonneg hr.1 fun _ ht ↦ sin_pow_nonneg_halfPi k ⟨ht.1, ht.2.trans hr.2⟩
  have hS2 : 0 ≤ ∫ t in r..(Real.pi / 2), Real.sin t ^ k :=
    intervalIntegral.integral_nonneg hr.2 fun _ ht ↦ sin_pow_nonneg_halfPi k ⟨hr.1.trans ht.1, ht.2⟩
  rw [hsh, hss]; nlinarith

private lemma weighted_integral_lt_mul_average_of_strictMonoOn (k : ℕ) {h : ℝ → ℝ}
    (hh : StrictMonoOn h (Icc 0 (Real.pi / 2))) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi / 2) :
    (∫ t in (0 : ℝ)..r, h t * Real.sin t ^ k) * (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ k) <
      (∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ k) *
        (∫ t in (0 : ℝ)..r, Real.sin t ^ k) := by
  have hr : r ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hr0.le, hrpi.le⟩
  have hr2 : r / 2 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hmono := hh.monotoneOn
  obtain ⟨hsh, hss, hA2⟩ := weighted_integral_split k hmono hr
  have hS1 := sin_pow_integral_pos k hr0 le_rfl hrpi.le
  have hS2 := sin_pow_integral_pos k hrpi hr0.le le_rfl
  have h1 := weighted_integral_le_right k hmono ⟨le_rfl, by positivity⟩ hr2 (by linarith)
  have h2 := weighted_integral_le_right k hmono hr2 hr (by linarith)
  have hS1a := sin_pow_integral_pos k (by linarith : 0 < r / 2) le_rfl hr2.2
  have hhlt := hh hr2 hr (by linarith)
  have hsplit_h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_sin_pow_halfPi k hmono ⟨le_rfl, by positivity⟩ hr2)
    (intervalIntegrable_mul_sin_pow_halfPi k hmono hr2 hr)
  have hsplit_s : (∫ t in (0 : ℝ)..(r / 2), Real.sin t ^ k) +
      ∫ t in (r / 2)..r, Real.sin t ^ k = ∫ t in (0 : ℝ)..r, Real.sin t ^ k :=
    intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_sin.pow k).intervalIntegrable 0 (r / 2))
      ((Real.continuous_sin.pow k).intervalIntegrable (r / 2) r)
  have hA1 : ∫ t in (0 : ℝ)..r, h t * Real.sin t ^ k < h r * ∫ t in (0 : ℝ)..r, Real.sin t ^ k := by
    rw [← hsplit_h, ← hsplit_s]; linarith [mul_lt_mul_of_pos_right hhlt hS1a]
  rw [hsh, hss]; nlinarith

private lemma toSphere_bisector_eq_zero (hd : 2 ≤ Module.finrank ℝ E)
    {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    (volume : Measure E).toSphere {ω : sphere (0 : E) 1 | ⟪(ω : E), (x : E)⟫ = ⟪(ω : E), (y : E)⟫} =
      0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by linarith)
  rw [Measure.toSphere_apply' _ (isClosed_eq (continuous_subtypeVal.inner continuous_const)
    (continuous_subtypeVal.inner continuous_const)).measurableSet]
  have hsub : Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) ''
      {ω : sphere (0 : E) 1 | ⟪(ω : E), (x : E)⟫ = ⟪(ω : E), (y : E)⟫}) ⊆
      ((ℝ ∙ ((x : E) - (y : E)))ᗮ : Set E) := by
    rintro v ⟨r, _, u, ⟨ω, hω, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left,
      inner_sub_right, sub_eq_zero.mpr hω, mul_zero]
  have hne_top : (ℝ ∙ ((x : E) - (y : E)))ᗮ ≠ ⊤ := fun htop ↦
    sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy) (inner_self_eq_zero.mp <|
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (htop ▸ Submodule.mem_top))
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top), mul_zero]

private lemma setIntegral_sphericalVoronoiCell_eq (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)}
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    {x : sphere (0 : E) 1} (hx : x ∈ T) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Icc 0 (Real.pi / 2))) :
    ∫ ω in sphericalVoronoiCell T x, g (sphereSetDist T ω) ∂(volume : Measure E).toSphere =
      ∫ θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1,
        ∫ t in (0 : ℝ)..(voronoiRadius T x θ),
          g t * Real.sin t ^ (Module.finrank ℝ E - 2)
            ∂volume ∂(volume : Measure (ℝ ∙ (x : E))ᗮ).toSphere := by
  set d := Module.finrank ℝ E
  have hcell_meas := (isClosed_sphericalVoronoiCell T x).measurableSet
  rw [← integral_indicator hcell_meas, integral_toSphere_eq_integral_polar hd x <|
    (integrable_comp_monotoneOn_halfPi (continuous_sphereSetDist T).measurable
      (fun ω ↦ ⟨sphereSetDist_nonneg T ω,
        sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT_hemi ω⟩) hg_mono).indicator
      hcell_meas]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  set r := voronoiRadius T x θ
  have hr := voronoiRadius_mem_Icc T x θ; have hspec := voronoiRadius_spec T x θ
  have hne_r : ∀ᵐ t : ℝ ∂volume, t ≠ r :=
    measure_mono_null (fun t ht ↦ by simpa using ht) (Real.volume_singleton (a := r))
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) Real.pi →
      Real.sin t ^ (d - 2) •
        (sphericalVoronoiCell T x).indicator (fun ω ↦ g (sphereSetDist T ω))
          (polarSphere x (θ, t)) =
      (Ioo (0 : ℝ) r).indicator (fun t ↦ g t * Real.sin t ^ (d - 2)) t := by
    filter_upwards [hne_r] with t htr ht
    rcases lt_or_gt_of_ne htr with hlt | hgt
    · have hcell : polarSphere x (θ, t) ∈ sphericalVoronoiCell T x :=
        (mem_sphericalVoronoiCell_iff_forall_inner_le hx).mpr fun y hy ↦ by
          by_cases hyx : y = x
          · subst hyx; exact le_rfl
          · exact ((hspec t ⟨ht.1, hlt.trans_le hr.2⟩).1 hlt y hy hyx).le
      rw [indicator_of_mem hcell, indicator_of_mem (⟨ht.1, hlt⟩ : t ∈ Ioo (0 : ℝ) r),
        ← mem_sphericalVoronoiCell.mp hcell, sphericalDist_polarSphere_self x θ ht.1.le ht.2.le,
        smul_eq_mul, mul_comm]
    · have hnot_cell : polarSphere x (θ, t) ∉ sphericalVoronoiCell T x := fun hmem ↦ by
        by_cases htpi2 : t < Real.pi / 2
        · obtain ⟨y, hy, hlt_in⟩ := (hspec t ⟨ht.1, htpi2⟩).2 hgt
          linarith [(mem_sphericalVoronoiCell_iff_forall_inner_le hx).mp hmem y hy]
        · have ht_eq : t = Real.pi / 2 := le_antisymm
            (by rw [← sphericalDist_polarSphere_self x θ ht.1.le ht.2.le,
                  mem_sphericalVoronoiCell.mp hmem]
                exact sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT_hemi _)
            (not_lt.mp htpi2)
          subst ht_eq
          have hmid : (r + Real.pi / 2) / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
            ⟨by linarith [hr.1, hgt], by linarith⟩
          obtain ⟨y, hy, hlt_mid⟩ := (hspec _ hmid).2 (by linarith)
          have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hmid.1, Real.pi_pos], hmid.2⟩
          have hsin := Real.sin_pos_of_pos_of_lt_pi hmid.1 (by linarith [hmid.2, Real.pi_pos])
          rw [inner_polarSphere_self, coe_polarSphere, inner_add_left, real_inner_smul_left,
            real_inner_smul_left] at hlt_mid
          have hle_y := (mem_sphericalVoronoiCell_iff_forall_inner_le hx).mp hmem y hy
          rw [inner_polarSphere_self, coe_polarSphere, Real.cos_pi_div_two, zero_smul, zero_add,
            Real.sin_pi_div_two, one_smul] at hle_y
          have h1 := mul_nonneg hcos.le (sub_nonneg.mpr (inner_unit_mem_Icc x y).2); nlinarith
      rw [indicator_of_notMem hnot_cell,
        indicator_of_notMem (fun h : t ∈ Ioo (0 : ℝ) r ↦ not_lt.mpr h.2.le hgt), smul_zero]
  dsimp only
  rw [setIntegral_congr_ae measurableSet_Ioo hae, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right (by linarith [hr.2, Real.pi_pos])),
    intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]

private lemma integral_eq_sum_setIntegral_sphericalVoronoiCell (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    {f : sphere (0 : E) 1 → ℝ} (hf : Integrable f (volume : Measure E).toSphere) :
    ∫ ω, f ω ∂(volume : Measure E).toSphere =
      ∑ x ∈ T, ∫ ω in sphericalVoronoiCell T x, f ω ∂(volume : Measure E).toSphere := by
  classical
  have hsum : ∀ s : Finset (sphere (0 : E) 1), s ⊆ T →
      ∫ ω in (⋃ x ∈ s, sphericalVoronoiCell T x), f ω ∂(volume : Measure E).toSphere =
        ∑ x ∈ s, ∫ ω in sphericalVoronoiCell T x, f ω ∂(volume : Measure E).toSphere := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hbi : (⋃ x ∈ insert a t, sphericalVoronoiCell T x) =
          sphericalVoronoiCell T a ∪ ⋃ x ∈ t, sphericalVoronoiCell T x := by
        ext ω; simp [Finset.mem_insert]
      have hdisj : AEDisjoint (volume : Measure E).toSphere
          (sphericalVoronoiCell T a) (⋃ x ∈ t, sphericalVoronoiCell T x) := by
        rw [AEDisjoint, Set.inter_iUnion₂]
        refine (measure_biUnion_null_iff t.countable_toSet).mpr fun y hy ↦
          measure_mono_null (fun ω hω ↦ ?_)
            (toSphere_bisector_eq_zero hd (x := a) (y := y) fun h ↦ ha (h ▸ hy))
        have hc := congrArg Real.cos
          ((mem_sphericalVoronoiCell.mp hω.1).trans (mem_sphericalVoronoiCell.mp hω.2).symm)
        rwa [cos_sphericalDist, cos_sphericalDist] at hc
      have hmt := Finset.measurableSet_biUnion t fun y _ ↦
        (isClosed_sphericalVoronoiCell T y).measurableSet
      rw [hbi, setIntegral_union₀ hdisj hmt.nullMeasurableSet hf.integrableOn hf.integrableOn,
        Finset.sum_insert ha, ih ((Finset.subset_insert a t).trans hs)]
  rw [← setIntegral_univ, ← biUnion_sphericalVoronoiCell_eq_univ hT]; exact hsum T Finset.Subset.rfl

private lemma setIntegral_sphericalVoronoiCell_le_mul_one (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)}
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    {x : sphere (0 : E) 1} (hx : x ∈ T) {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) :
    ∫ ω in sphericalVoronoiCell T x, h (sphereSetDist T ω) ∂(volume : Measure E).toSphere ≤
      ((∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ (Module.finrank ℝ E - 2)) /
        (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (Module.finrank ℝ E - 2))) *
      ∫ _ω in sphericalVoronoiCell T x, (1 : ℝ) ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  set S_half : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (d - 2)
  have hS_pos : 0 < S_half := sin_pow_integral_pos (d - 2) (by positivity) le_rfl le_rfl
  rw [setIntegral_sphericalVoronoiCell_eq hd hT_hemi hx hh,
    setIntegral_sphericalVoronoiCell_eq hd hT_hemi hx (monotoneOn_const (c := (1 : ℝ))),
    ← integral_const_mul]
  refine integral_mono
    ((continuous_voronoi_radial_integral T x (d - 2) hh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (continuous_voronoi_radial_integral T x (d - 2)
      (monotoneOn_const (c := (1 : ℝ))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun θ ↦ ?_
  simpa only [one_mul, div_mul_eq_mul_div] using (le_div_iff₀ hS_pos).mpr
    (weighted_integral_le_mul_average (d - 2) hh (voronoiRadius_mem_Icc T x θ))

private lemma sum_sphericalVoronoiCell_mul_average_eq (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty) (e : sphere (0 : E) 1)
    {h : ℝ → ℝ} (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) :
    ∑ x ∈ T, ((∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ (Module.finrank ℝ E - 2)) /
        (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (Module.finrank ℝ E - 2))) *
      ∫ _ω in sphericalVoronoiCell T x, (1 : ℝ) ∂(volume : Measure E).toSphere =
      ∫ ω, h (antipodalDist e ω) ∂(volume : Measure E).toSphere := by
  have hS_pos : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (Module.finrank ℝ E - 2) :=
    sin_pow_integral_pos (Module.finrank ℝ E - 2) (by positivity) le_rfl le_rfl
  rw [← Finset.mul_sum,
    ← integral_eq_sum_setIntegral_sphericalVoronoiCell hd hT (integrable_const 1),
    integral_antipodalDist_eq hd e hh]
  have hvol := integral_antipodalDist_eq hd e (h := fun _ ↦ (1 : ℝ)) monotoneOn_const
  simp only [one_mul] at hvol; rw [hvol]; field_simp [hS_pos.ne']

/-- **Spherical Voronoi Comparison Theorem (`lem:spherical-comparison`).**
In dimension `d ≥ 2`, if `T` is a nonempty finite subset of `Metric.sphere (0 : E) 1` not contained
in any open hemisphere and `h` is monotone on `[0, π / 2]`, then
`∫ ω, h (sphereSetDist T ω) ∂σ ≤ ∫ ω, h (antipodalDist e ω) ∂σ`. -/
theorem integral_sphereSetDist_le_antipodalDist (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    (e : sphere (0 : E) 1) {h : ℝ → ℝ} (hh : MonotoneOn h (Icc 0 (Real.pi / 2))) :
    ∫ ω, h (sphereSetDist T ω) ∂(volume : Measure E).toSphere ≤
      ∫ ω, h (antipodalDist e ω) ∂(volume : Measure E).toSphere := by
  rw [integral_eq_sum_setIntegral_sphericalVoronoiCell hd hT <|
      integrable_comp_monotoneOn_halfPi (continuous_sphereSetDist T).measurable
        (fun ω ↦ ⟨sphereSetDist_nonneg T ω,
          sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT_hemi ω⟩) hh,
    ← sum_sphericalVoronoiCell_mul_average_eq hd hT e hh]
  exact Finset.sum_le_sum fun x hx ↦ setIntegral_sphericalVoronoiCell_le_mul_one hd hT_hemi hx hh

private lemma integral_pos_of_continuous_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) {x₀ : X} (hpos : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  have hf_int : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU_open : IsOpen {x | f x₀ / 2 < f x} := isOpen_lt continuous_const hf
  have hU_pos : 0 < μ.real {x | f x₀ / 2 < f x} := ENNReal.toReal_pos_iff.mpr
    ⟨hU_open.measure_pos μ ⟨x₀, show f x₀ / 2 < f x₀ by linarith⟩, measure_lt_top μ _⟩
  exact lt_of_lt_of_le (mul_pos (by linarith) hU_pos) <|
    calc (f x₀ / 2) * μ.real {x | f x₀ / 2 < f x}
        = ∫ _x in {x | f x₀ / 2 < f x}, (f x₀ / 2) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in {x | f x₀ / 2 < f x}, f x ∂μ := setIntegral_mono_on
            (integrableOn_const (measure_lt_top μ _).ne) hf_int.integrableOn hU_open.measurableSet
            fun _ hx ↦ le_of_lt hx
      _ ≤ ∫ x, f x ∂μ := setIntegral_le_integral hf_int (ae_of_all _ hnn)

/-- **Strict Equality Rigidity in the Spherical Voronoi Comparison Theorem.**
Under the hypotheses of `Metric.integral_sphereSetDist_le_antipodalDist`, if `h` is strictly
monotone on `[0, π / 2]` and equality holds, then `T = Metric.antipodalPair e'` for some `e'`. -/
theorem eq_antipodal_pair_of_integral_sphereSetDist_eq (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    (e : sphere (0 : E) 1) {h : ℝ → ℝ} (hh : StrictMonoOn h (Icc 0 (Real.pi / 2)))
    (heq : ∫ ω, h (sphereSetDist T ω) ∂(volume : Measure E).toSphere =
      ∫ ω, h (antipodalDist e ω) ∂(volume : Measure E).toSphere) :
    ∃ e' : sphere (0 : E) 1, T = antipodalPair e' := by
  set d := Module.finrank ℝ E; have hmono := hh.monotoneOn
  set S_half : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (d - 2)
  set F : ℝ := (∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t ^ (d - 2)) / S_half
  have hS_pos : 0 < S_half := sin_pow_integral_pos (d - 2) (by positivity) le_rfl le_rfl
  have hcell_eq := (Finset.sum_eq_sum_iff_of_le fun x hx ↦
    setIntegral_sphericalVoronoiCell_le_mul_one hd hT_hemi hx hmono).mp <| by
    rw [← integral_eq_sum_setIntegral_sphericalVoronoiCell hd hT
      (integrable_comp_monotoneOn_halfPi (continuous_sphereSetDist T).measurable
        (fun ω ↦ ⟨sphereSetDist_nonneg T ω,
          sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT_hemi ω⟩) hmono),
      heq, ← sum_sphericalVoronoiCell_mul_average_eq hd hT e hmono]
  have hrad_eq_pi2 : ∀ x ∈ T, ∀ θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1,
      voronoiRadius T x θ = Real.pi / 2 := fun x hx θ₀ ↦ by
    by_contra hne
    let σW := (volume : Measure (ℝ ∙ (x : E))ᗮ).toSphere
    let gap : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1 → ℝ := fun θ ↦
      F * (∫ t in (0 : ℝ)..(voronoiRadius T x θ), (1 : ℝ) * Real.sin t ^ (d - 2)) -
        ∫ t in (0 : ℝ)..(voronoiRadius T x θ), h t * Real.sin t ^ (d - 2)
    have hc_s : Continuous fun θ : sphere (0 : (ℝ ∙ (x : E))ᗮ) 1 ↦
        F * ∫ t in (0 : ℝ)..(voronoiRadius T x θ), (1 : ℝ) * Real.sin t ^ (d - 2) :=
      continuous_const.mul
        (continuous_voronoi_radial_integral T x (d - 2) (monotoneOn_const (c := (1 : ℝ))))
    have hc_h := continuous_voronoi_radial_integral T x (d - 2) hmono
    have hgap_int_pos : 0 < ∫ θ, gap θ ∂σW :=
      integral_pos_of_continuous_nonneg (μ := σW) (hc_s.sub hc_h)
        (fun θ ↦ sub_nonneg.mpr <| by
          simpa only [F, one_mul, div_mul_eq_mul_div] using (le_div_iff₀ hS_pos).mpr
            (weighted_integral_le_mul_average (d - 2) hmono (voronoiRadius_mem_Icc T x θ)))
        (sub_pos.mpr <| by
          simpa only [F, one_mul, div_mul_eq_mul_div] using (lt_div_iff₀ hS_pos).mpr
            (weighted_integral_lt_mul_average_of_strictMonoOn (d - 2) hh (voronoiRadius_pos T x θ₀)
              (lt_of_le_of_ne (voronoiRadius_mem_Icc T x θ₀).2 hne)))
    have hEq_cell := hcell_eq x hx
    rw [setIntegral_sphericalVoronoiCell_eq hd hT_hemi hx hmono,
      setIntegral_sphericalVoronoiCell_eq hd hT_hemi hx (monotoneOn_const (c := (1 : ℝ))),
      ← integral_const_mul] at hEq_cell
    have hgap_zero : ∫ θ, gap θ ∂σW = 0 := by
      rw [integral_sub (hc_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        hEq_cell, sub_self]
    linarith
  obtain ⟨x₀, hx₀⟩ := hT; refine ⟨x₀, ?_⟩
  have hsub : ∀ y ∈ T, y = x₀ ∨ y = -x₀ := fun y hy ↦ by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hy1, hy2⟩
    let v : (ℝ ∙ (x₀ : E))ᗮ := ⟨(y : E) - ⟪(x₀ : E), (y : E)⟫ • (x₀ : E),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere, one_pow, mul_one, sub_self]⟩
    have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr fun hv0 ↦ by
      have hy_eq : (y : E) = ⟪(x₀ : E), (y : E)⟫ • (x₀ : E) := sub_eq_zero.mp hv0
      have hnorm := norm_eq_of_mem_sphere y
      rw [hy_eq, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hnorm
      rcases eq_or_eq_neg_of_abs_eq hnorm with h1 | h2
      · exact hy1 (Subtype.ext (by rw [hy_eq, h1, one_smul]))
      · exact hy2 (Subtype.ext (by rw [hy_eq, h2, neg_smul, one_smul, coe_neg_sphere]))
    let θ : sphere (0 : (ℝ ∙ (x₀ : E))ᗮ) 1 := ⟨‖(v : E)‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        Submodule.norm_coe, inv_mul_cancel₀ (by simpa only [Submodule.norm_coe] using hv_pos.ne')]⟩
    have hθy : 0 < ⟪((θ : (ℝ ∙ (x₀ : E))ᗮ) : E), (y : E)⟫ := by
      have hv_in : ⟪(v : E), (y : E)⟫ = ‖(v : E)‖ ^ 2 := by
        conv_lhs => rw [show (y : E) = ⟪(x₀ : E), (y : E)⟫ • (x₀ : E) + (v : E) by
          simp only [v, add_sub_cancel]]
        rw [inner_add_right, real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property, mul_zero, zero_add,
          real_inner_self_eq_norm_sq]
      change 0 < ⟪‖(v : E)‖⁻¹ • (v : E), (y : E)⟫
      rwa [real_inner_smul_left, hv_in, sq, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]
    have hrad_le := ((le_voronoiRadius_iff T x₀ θ _).mp le_rfl).2 y hy
    have hcut_lt : voronoiCutoff x₀ y θ < Real.pi / 2 := by
      simp only [voronoiCutoff, ite_eq_left hθy]; exact Real.arctan_lt_pi_div_two _
    linarith [hrad_eq_pi2 x₀ hx₀ θ]
  have hneg_mem : -x₀ ∈ T := by
    obtain ⟨y, hyT, hynot⟩ := Set.not_subset.mp (hT_hemi x₀)
    rcases hsub y (Finset.mem_coe.mp hyT) with rfl | rfl
    · exact absurd (mem_openHemisphere.mpr <| by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]; exact zero_lt_one) hynot
    · exact Finset.mem_coe.mp hyT
  ext y; rw [mem_antipodalPair]
  exact ⟨hsub y, fun h ↦ h.elim (fun hy ↦ hy ▸ hx₀) (fun hy ↦ hy ▸ hneg_mem)⟩

/-- **Superlevel measure comparison.** For every `t : ℝ`,
`σ {ω | t < sphereSetDist T ω} ≤ σ {ω | t < antipodalDist e ω}`. -/
theorem measure_setOf_sphereSetDist_gt_le (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    (e : sphere (0 : E) 1) (t : ℝ) :
    (volume : Measure E).toSphere {ω | t < sphereSetDist T ω} ≤
      (volume : Measure E).toSphere {ω | t < antipodalDist e ω} := by
  set σ := (volume : Measure E).toSphere
  let h : ℝ → ℝ := (Ioi t).indicator (fun _ ↦ 1)
  have hh : MonotoneOn h (Icc 0 (Real.pi / 2)) := fun a _ b _ hab ↦ by
    dsimp only [h]; by_cases ha : a ∈ Ioi t
    · rw [indicator_of_mem ha, indicator_of_mem (lt_of_lt_of_le ha hab : b ∈ Ioi t)]
    · rw [indicator_of_notMem ha]; by_cases hb : b ∈ Ioi t <;> simp [hb]
  have hle := integral_sphereSetDist_le_antipodalDist hd hT hT_hemi e hh
  have hind : ∀ g : sphere (0 : E) 1 → ℝ, Continuous g →
      ∫ ω, h (g ω) ∂σ = σ.real {ω | t < g ω} := fun g hg ↦ by
    rw [show (fun ω ↦ h (g ω)) = {ω | t < g ω}.indicator (fun _ ↦ (1 : ℝ)) from
        funext fun ω ↦ by by_cases hω : t < g ω <;> simp [h, hω],
      integral_indicator_const _ (isOpen_lt continuous_const hg).measurableSet,
      smul_eq_mul, mul_one]
  rw [hind _ (continuous_sphereSetDist T),
    hind (antipodalDist e) (continuous_sphereSetDist (antipodalPair e))] at hle
  exact (ENNReal.toReal_le_toReal (measure_lt_top σ _).ne (measure_lt_top σ _).ne).mp hle

/-- **Spherical neighborhood measure comparison (`ENNReal` version).** For every `ε : ℝ`,
`σ (sphereNbhd (antipodalPair e) ε) ≤ σ (sphereNbhd T ε)`. -/
theorem measure_antipodalNbhd_le_sphereNbhd (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    (e : sphere (0 : E) 1) (ε : ℝ) :
    (volume : Measure E).toSphere (sphereNbhd (antipodalPair e) ε) ≤
      (volume : Measure E).toSphere (sphereNbhd T ε) := by
  set σ := (volume : Measure E).toSphere
  have hc1 : (sphereNbhd T ε)ᶜ = {ω | ε < sphereSetDist T ω} := by ext ω; simp
  have hc2 : (sphereNbhd (antipodalPair e) ε)ᶜ = {ω | ε < antipodalDist e ω} := by
    ext ω; simp [antipodalDist_def]
  exact (ENNReal.add_le_add_iff_right (measure_lt_top σ _).ne).mp <|
    calc σ (sphereNbhd (antipodalPair e) ε) + σ {ω | ε < sphereSetDist T ω}
        ≤ σ (sphereNbhd (antipodalPair e) ε) + σ {ω | ε < antipodalDist e ω} :=
          add_le_add_right (measure_setOf_sphereSetDist_gt_le hd hT hT_hemi e ε) _
      _ = σ Set.univ := by
          rw [← hc2, measure_add_measure_compl (measurableSet_sphereNbhd (antipodalPair e) ε)]
      _ = σ (sphereNbhd T ε) + σ {ω | ε < sphereSetDist T ω} := by
          rw [← hc1, measure_add_measure_compl (measurableSet_sphereNbhd T ε)]

/-- **Spherical neighborhood measure comparison (`.real` version).** For every `ε : ℝ`,
`σ.real (sphereNbhd (antipodalPair e) ε) ≤ σ.real (sphereNbhd T ε)`. -/
theorem measureReal_antipodalNbhd_le_sphereNbhd (hd : 2 ≤ Module.finrank ℝ E)
    {T : Finset (sphere (0 : E) 1)} (hT : T.Nonempty)
    (hT_hemi : ∀ u : sphere (0 : E) 1, ¬ (T : Set (sphere (0 : E) 1)) ⊆ openHemisphere (u : E))
    (e : sphere (0 : E) 1) (ε : ℝ) :
    (volume : Measure E).toSphere.real (sphereNbhd (antipodalPair e) ε) ≤
      (volume : Measure E).toSphere.real (sphereNbhd T ε) :=
  ENNReal.toReal_mono (measure_lt_top _ _).ne
    (measure_antipodalNbhd_le_sphereNbhd hd hT hT_hemi e ε)

end SphericalComparisonMain

/-! ### Concrete Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- Positive equality witness on `EuclideanSpace ℝ (Fin 2)`: `{e₀, -e₀}` attains equality in
`Metric.integral_sphereSetDist_le_antipodalDist`. -/
theorem exists_antipodal_equality_witness_euclideanFinTwo :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (antipodalPair e₀).Nonempty ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ¬ (antipodalPair e₀ : Set _) ⊆ openHemisphere (u : EuclideanSpace ℝ (Fin 2))) ∧
      ∫ ω, sphereSetDist (antipodalPair e₀) ω
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        ∫ ω, antipodalDist e₀ ω ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  intro e₀; exact ⟨antipodalPair_nonempty e₀, antipodalPair_not_subset_openHemisphere e₀, rfl⟩

/-- Strict-inequality witness on `EuclideanSpace ℝ (Fin 2)`: the three-point set `{e₀, -e₀, e₁}`
on `S¹` gives strict inequality for `h = id`. -/
theorem exists_strict_voronoiComparison_witness_euclideanFinTwo :
    ∃ T : Finset (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      T.Nonempty ∧
        (∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ¬ (T : Set _) ⊆ openHemisphere (u : EuclideanSpace ℝ (Fin 2))) ∧
        ∫ ω, sphereSetDist T ω ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere <
          ∫ ω, antipodalDist ⟨EuclideanSpace.single 0 1, by simp⟩ ω
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  classical
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  let T : Finset (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {e₀, -e₀, e₁}
  have hT_hemi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ¬ (T : Set _) ⊆ openHemisphere (u : EuclideanSpace ℝ (Fin 2)) := fun u hsub ↦
    antipodalPair_not_subset_openHemisphere e₀ u fun x hx ↦
      hsub (by rcases mem_antipodalPair.mp hx with rfl | rfl <;> simp [T])
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [finrank_euclideanSpace_fin]
  refine ⟨T, ⟨e₀, by simp [T]⟩, hT_hemi, lt_of_le_of_ne
    (integral_sphereSetDist_le_antipodalDist hd ⟨e₀, by simp [T]⟩ hT_hemi e₀ (h := id)
      monotoneOn_id) fun heq ↦ ?_⟩
  obtain ⟨e', hTe'⟩ := eq_antipodal_pair_of_integral_sphereSetDist_eq hd ⟨e₀, by simp [T]⟩
    hT_hemi e₀ (h := id) strictMonoOn_id heq
  have hp0 := mem_antipodalPair.mp (hTe' ▸ show e₀ ∈ T by simp [T])
  have hp1 := mem_antipodalPair.mp (hTe' ▸ show e₁ ∈ T by simp [T])
  have heq01 : e₁ = e₀ ∨ e₁ = -e₀ := by
    rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> simp [h0, h1]
  rcases heq01 with h | h <;>
    simpa [e₀, e₁] using congr_arg (fun v ↦ v.val 0) h

end ConcreteWitnesses

end Metric

end
