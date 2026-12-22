module

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hyperbolic Trapezoids, Semi-Ideal Prisms, and Dihedral Right Triangles

Hyperbolic geometry of ultraparallel and semi-ideal trapezoids, dihedral right-angled triangles for
intersecting planes in $\mathbb{H}^3$, and
small hyperbolic triangle angle-sum defect bounds on `TauCeti.hyperboloid`.

## Main declarations

- `TauCeti.Hyperboloid.baseNormalH2`, `TauCeti.Hyperboloid.fermiPointH2`,
  `TauCeti.Hyperboloid.fermiIdealLightH2`, `TauCeti.Hyperboloid.upperGeodesicPointH2`,
  `TauCeti.Hyperboloid.upperGeodesicIdealH2`, `TauCeti.Hyperboloid.upperGeodesicIdealOppH2`:
  Fermi coordinates and upper ultraparallel geodesics in $\mathbb{H}^2$.
- `TauCeti.Hyperboloid.SemiIdealTrapezoid`, `TauCeti.Hyperboloid.semiIdealLowerEdge`,
  `TauCeti.Hyperboloid.semiIdealMinDist`, `TauCeti.Hyperboloid.trapezoidHorocycleArcSq`,
  `TauCeti.Hyperboloid.trapezoidHorocycleArc`, `TauCeti.Hyperboloid.sinh_dist_upperGeodesicPointH2`,
  `TauCeti.Hyperboloid.exp_sdistPlaneHorosphere_upperGeodesicIdealH2`,
  `TauCeti.Hyperboloid.existsUnique_semiIdealTrapezoid_params`,
  `TauCeti.Hyperboloid.idealTriangleHorocycleArcSq_fermiIdealLightH2`: finite, one-ideal, and
  semi-ideal trapezoid formulas, uniqueness, horocycle arcs, and partial derivatives.
- `TauCeti.Hyperboloid.dihedralPlaneNormal`, `TauCeti.Hyperboloid.dihedralLineProj`,
  `TauCeti.Hyperboloid.dihedralPlanePoint`,
  `TauCeti.Hyperboloid.sinh_hyperboloidDist_dihedralPlaneProjM2`: intersecting-plane right-triangle
  law of sines and strict monotonicity in $\mathbb{H}^3$.
- `TauCeti.Hyperboloid.hyperbolicLawCosAngle`, `TauCeti.Hyperboloid.hyperbolicLawAngle`,
  `TauCeti.Hyperboloid.sin_half_hyperbolicLawAngle_defect`,
  `TauCeti.Hyperboloid.exists_delta_hyperbolicTriangle_angle_sum_gt_pi_sub`: Cagnoli's half-defect
  formula and uniform angle-sum lower bounds for small hyperbolic triangles.
-/

public section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.Hyperboloid

open Filter Set Topology
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid

section Helpers
private lemma lorentzForm_fin2 (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm u v = u.2 0 * v.2 0 + u.2 1 * v.2 1 - u.1 * v.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma lorentzForm_fin3 (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    lorentzForm u v = u.2 0 * v.2 0 + u.2 1 * v.2 1 + u.2 2 * v.2 2 - u.1 * v.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma mem_hyperboloid_fin2 {t x y : ℝ} (ht : 0 < t) (hsq : t ^ 2 - (x ^ 2 + y ^ 2) = 1) :
    (t, WithLp.toLp 2 ![x, y]) ∈ hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  refine mem_hyperboloid.mpr ⟨ht, ?_⟩
  have h := lorentzForm_self (t, WithLp.toLp 2 ![x, y]); rw [lorentzForm_fin2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linarith [sq x, sq y, sq t]

private lemma mem_hyperboloid_fin3 {t x y z : ℝ} (ht : 0 < t)
    (hsq : t ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) = 1) :
    (t, WithLp.toLp 2 ![x, y, z]) ∈ hyperboloid (EuclideanSpace ℝ (Fin 3)) := by
  refine mem_hyperboloid.mpr ⟨ht, ?_⟩
  have h := lorentzForm_self (t, WithLp.toLp 2 ![x, y, z]); rw [lorentzForm_fin3] at h
  have h2 : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2] at h; linarith [sq x, sq y, sq z, sq t]

private lemma mem_positiveLightCone_fin2 {t x y : ℝ} (ht : 0 < t) (hsq : t ^ 2 = x ^ 2 + y ^ 2) :
    (t, WithLp.toLp 2 ![x, y]) ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) := by
  refine mem_positiveLightCone.mpr ⟨ht, ?_⟩
  have h := lorentzForm_self (t, WithLp.toLp 2 ![x, y]); rw [lorentzForm_fin2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linarith [sq x, sq y, sq t]

private lemma sinh_abs_eq_abs_sinh (x : ℝ) : Real.sinh |x| = |Real.sinh x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
  · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]

private lemma cosh_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.cosh (Real.artanh x) = (Real.sqrt (1 - x ^ 2))⁻¹ := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hc := Real.cosh_pos (Real.artanh x)
  have ht := Real.tanh_artanh hx; rw [Real.tanh_eq_sinh_div_cosh] at ht
  have hsh : Real.sinh (Real.artanh x) = x * Real.cosh (Real.artanh x) := by
    simpa [div_mul_cancel₀ _ hc.ne'] using congrArg (· * Real.cosh (Real.artanh x)) ht
  have hid := Real.cosh_sq_sub_sinh_sq (Real.artanh x); rw [hsh] at hid
  exact eq_inv_of_mul_eq_one_left ((sq_eq_sq₀ (by positivity) zero_le_one).mp
    (by rw [mul_pow, Real.sq_sqrt h1.le, one_pow]; linear_combination hid))

private lemma sinh_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.sinh (Real.artanh x) = x / Real.sqrt (1 - x ^ 2) := by
  have ht := Real.tanh_artanh hx; rw [Real.tanh_eq_sinh_div_cosh] at ht
  rw [← div_mul_cancel₀ (Real.sinh (Real.artanh x)) (Real.cosh_pos _).ne', ht,
    cosh_artanh_of_mem_Ioo hx, div_eq_mul_inv]

private lemma artanh_nonneg_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ Real.artanh x := by
  by_contra hlt; push Not at hlt
  have hneg : Real.tanh (Real.artanh x) < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hlt) (Real.cosh_pos _)
  rw [Real.tanh_artanh ⟨by linarith, hx1⟩] at hneg; linarith

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x), ← sinh_abs_eq_abs_sinh, ← Real.cosh_abs]
  exact Real.sinh_lt_cosh _

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [← Real.cosh_zero]; exact Real.cosh_lt_cosh.mpr (by rw [abs_zero, abs_of_pos hx]; exact hx)

private lemma hasDerivAt_exp_affine (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * t + b)) (a * Real.exp (a * x + b)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    have h := ((hasDerivAt_id x).const_mul a).add (hasDerivAt_const x b)
    rwa [mul_one, add_zero] at h
  have hc := HasDerivAt.comp x (Real.hasDerivAt_exp (a * x + b)) hlin
  rwa [mul_comm] at hc
end Helpers

/-! ### Fermi coordinates and upper ultraparallel geodesics in `ℍ²` -/

section FermiH2
/-- Unit spacelike normal `(0, (0, 1))` defining the horizontal baseline geodesic in `ℍ²`. -/
def baseNormalH2 : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![0, 1])

lemma baseNormalH2_def : baseNormalH2 = (0, WithLp.toLp 2 ![0, 1]) := by rfl

/-- `baseNormalH2` is a unit spacelike normal in `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem isSpacelikeUnit_baseNormalH2 : IsSpacelikeUnit baseNormalH2 := by
  rw [isSpacelikeUnit_iff, baseNormalH2_def, lorentzForm_fin2]; simp

/-- Point in `hyperboloid (EuclideanSpace ℝ (Fin 2))` with Fermi coordinates `(a, r)` along
`hyperboloidGeodesic baseNormalH2`. -/
noncomputable def fermiPointH2 (a r : ℝ) : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(Real.cosh r * Real.cosh a, WithLp.toLp 2 ![Real.cosh r * Real.sinh a, Real.sinh r]),
    mem_hyperboloid_fin2 (mul_pos (Real.cosh_pos r) (Real.cosh_pos a)) (by
      linear_combination Real.cosh r ^ 2 * Real.cosh_sq_sub_sinh_sq a +
        Real.cosh_sq_sub_sinh_sq r)⟩

lemma fermiPointH2_def (a r : ℝ) :
    (fermiPointH2 a r : ℝ × EuclideanSpace ℝ (Fin 2)) =
      (Real.cosh r * Real.cosh a, WithLp.toLp 2 ![Real.cosh r * Real.sinh a, Real.sinh r]) := by rfl

/-- Lorentz pairing of `fermiPointH2 a r` with `baseNormalH2` equals `sinh r`. -/
theorem lorentzForm_fermiPointH2_baseNormalH2 (a r : ℝ) :
    lorentzForm (fermiPointH2 a r : ℝ × EuclideanSpace ℝ (Fin 2)) baseNormalH2 = Real.sinh r := by
  rw [fermiPointH2_def, baseNormalH2_def, lorentzForm_fin2]; simp

@[simp, grind =] theorem sdistPointPlane_fermiPointH2 (a r : ℝ) :
    sdistPointPlane (fermiPointH2 a r) baseNormalH2 = -r := by
  rw [sdistPointPlane_def, lorentzForm_fermiPointH2_baseNormalH2, ← Real.sinh_neg, Real.arsinh_sinh]

private lemma fermiPointH2_zero_mem_hyperboloidGeodesic (a : ℝ) :
    fermiPointH2 a 0 ∈ hyperboloidGeodesic baseNormalH2 := by
  rw [mem_hyperboloidGeodesic, lorentzForm_fermiPointH2_baseNormalH2, Real.sinh_zero]

/-- Lorentz pairing between two Fermi points in `ℍ²`. -/
theorem lorentzForm_fermiPointH2 (a₁ r₁ a₂ r₂ : ℝ) :
    lorentzForm (fermiPointH2 a₁ r₁ : ℝ × EuclideanSpace ℝ (Fin 2)) (fermiPointH2 a₂ r₂) =
      Real.sinh r₁ * Real.sinh r₂ - Real.cosh r₁ * Real.cosh r₂ * Real.cosh (a₁ - a₂) := by
  rw [fermiPointH2_def, fermiPointH2_def, lorentzForm_fin2, Real.cosh_sub]; simp; ring

/-- Hyperbolic cosine of the distance between two Fermi points in `ℍ²`. -/
theorem cosh_hyperboloidDist_fermiPointH2 (a₁ r₁ a₂ r₂ : ℝ) :
    Real.cosh (hyperboloidDist (fermiPointH2 a₁ r₁) (fermiPointH2 a₂ r₂)) =
      Real.cosh r₁ * Real.cosh r₂ * Real.cosh (a₁ - a₂) - Real.sinh r₁ * Real.sinh r₂ := by
  rw [cosh_hyperboloidDist, lorentzForm_fermiPointH2]; ring

@[simp, grind =] theorem hyperboloidDist_fermiPointH2_zero (a₁ a₂ : ℝ) :
    hyperboloidDist (fermiPointH2 a₁ 0) (fermiPointH2 a₂ 0) = |a₁ - a₂| := by
  rw [hyperboloidDist_def, lorentzForm_fermiPointH2]
  simp only [Real.sinh_zero, Real.cosh_zero, mul_zero, one_mul, zero_sub, neg_neg]
  rw [← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

@[simp, grind =] theorem hyperboloidDist_fermiPointH2_same (a r₁ r₂ : ℝ) :
    hyperboloidDist (fermiPointH2 a r₁) (fermiPointH2 a r₂) = |r₁ - r₂| := by
  rw [hyperboloidDist_def, lorentzForm_fermiPointH2]
  have hsub := Real.cosh_sub r₁ r₂; simp only [sub_self, Real.cosh_zero, mul_one]
  rw [show -(Real.sinh r₁ * Real.sinh r₂ - Real.cosh r₁ * Real.cosh r₂) = Real.cosh |r₁ - r₂| by
    rw [Real.cosh_abs]; linarith, Real.arcosh_cosh (abs_nonneg _)]

@[simp, grind =] theorem geodesicProj_fermiPointH2 (a r : ℝ) :
    geodesicProj isSpacelikeUnit_baseNormalH2 (fermiPointH2 a r) = fermiPointH2 a 0 := by
  symm
  refine (hyperboloidDist_eq_hyperboloidDist_geodesicProj_iff isSpacelikeUnit_baseNormalH2
    (fermiPointH2 a r) (fermiPointH2_zero_mem_hyperboloidGeodesic a)).mp ?_
  rw [hyperboloidDist_fermiPointH2_same, sub_zero,
    ← abs_sdistPointPlane_eq_hyperboloidDist_geodesicProj _ isSpacelikeUnit_baseNormalH2,
    sdistPointPlane_fermiPointH2, abs_neg]

/-- The hyperbolic distance from `fermiPointH2 a r` to its base projection equals `|r|`. -/
@[grind =] theorem hyperboloidDist_fermiPointH2_geodesicProj (a r : ℝ) :
    hyperboloidDist (fermiPointH2 a r)
      (geodesicProj isSpacelikeUnit_baseNormalH2 (fermiPointH2 a r)) = |r| := by
  rw [geodesicProj_fermiPointH2, hyperboloidDist_fermiPointH2_same, sub_zero]

/-- Positive light-cone vector whose baseline projection is `fermiPointH2 a 0` and whose horocycle
lies at signed distance `r` from the baseline. -/
noncomputable def fermiIdealLightH2 (a r : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (Real.exp r * Real.cosh a, WithLp.toLp 2 ![Real.exp r * Real.sinh a, Real.exp r])

lemma fermiIdealLightH2_def (a r : ℝ) :
    fermiIdealLightH2 a r =
      (Real.exp r * Real.cosh a, WithLp.toLp 2 ![Real.exp r * Real.sinh a, Real.exp r]) := by rfl

/-- `fermiIdealLightH2 a r` lies in `positiveLightCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem fermiIdealLightH2_mem_positiveLightCone (a r : ℝ) :
    fermiIdealLightH2 a r ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) :=
  mem_positiveLightCone_fin2 (mul_pos (Real.exp_pos r) (Real.cosh_pos a))
    (by linear_combination Real.exp r ^ 2 * Real.cosh_sq_sub_sinh_sq a)

private lemma lorentzForm_baseNormalH2_fermiIdealLightH2 (a r : ℝ) :
    lorentzForm baseNormalH2 (fermiIdealLightH2 a r) = Real.exp r := by
  rw [baseNormalH2_def, fermiIdealLightH2_def, lorentzForm_fin2]; simp

/-- Nonvanishing of `lorentzForm baseNormalH2 (fermiIdealLightH2 a r)`. -/
theorem lorentzForm_baseNormalH2_fermiIdealLightH2_ne_zero (a r : ℝ) :
    lorentzForm baseNormalH2 (fermiIdealLightH2 a r) ≠ 0 := by
  rw [lorentzForm_baseNormalH2_fermiIdealLightH2]; exact (Real.exp_pos r).ne'

@[simp, grind =] theorem sdistPlaneHorosphere_fermiIdealLightH2 (a r : ℝ) :
    sdistPlaneHorosphere baseNormalH2 (fermiIdealLightH2 a r) = r := by
  rw [sdistPlaneHorosphere_def, lorentzForm_baseNormalH2_fermiIdealLightH2,
    abs_of_pos (Real.exp_pos r), Real.log_exp]

@[simp, grind =] theorem planeHorosphereProj_fermiIdealLightH2 (a r : ℝ) :
    planeHorosphereProj isSpacelikeUnit_baseNormalH2
      (fermiIdealLightH2_mem_positiveLightCone a r)
      (lorentzForm_baseNormalH2_fermiIdealLightH2_ne_zero a r) = fermiPointH2 a 0 := by
  apply Subtype.ext
  rw [coe_planeHorosphereProj, lorentzForm_baseNormalH2_fermiIdealLightH2,
    abs_of_pos (Real.exp_pos r), fermiIdealLightH2_def, baseNormalH2_def, fermiPointH2_def]
  apply Prod.ext; · simp [(Real.exp_pos r).ne']
  · ext i; fin_cases i <;> simp [(Real.exp_pos r).ne']

private lemma lorentzForm_fermiIdealLightH2 (a₁ r₁ a₂ r₂ : ℝ) :
    lorentzForm (fermiIdealLightH2 a₁ r₁) (fermiIdealLightH2 a₂ r₂) =
      Real.exp (r₁ + r₂) * (1 - Real.cosh (a₁ - a₂)) := by
  rw [fermiIdealLightH2_def, fermiIdealLightH2_def, lorentzForm_fin2, Real.cosh_sub, Real.exp_add]
  simp; ring

private lemma areNonConcentric_fermiIdealLightH2_iff (a₁ r₁ a₂ r₂ : ℝ) :
    AreNonConcentric (fermiIdealLightH2 a₁ r₁) (fermiIdealLightH2 a₂ r₂) ↔ a₁ ≠ a₂ := by
  rw [← lorentzForm_lt_zero_iff_areNonConcentric (fermiIdealLightH2_mem_positiveLightCone a₁ r₁)
    (fermiIdealLightH2_mem_positiveLightCone a₂ r₂), lorentzForm_fermiIdealLightH2]
  refine ⟨fun hlt heq ↦ by subst heq; simp at hlt, fun hne ↦ ?_⟩
  have hgt : 1 < Real.cosh (a₁ - a₂) := by
    rw [← Real.cosh_abs]; exact one_lt_cosh_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  nlinarith [Real.exp_pos (r₁ + r₂)]

private lemma lorentzForm_fermiPointH2_fermiIdealLightH2 (a₂ r₂ a₁ r₁ : ℝ) :
    lorentzForm (fermiPointH2 a₂ r₂ : ℝ × EuclideanSpace ℝ (Fin 2)) (fermiIdealLightH2 a₁ r₁) =
      Real.exp r₁ * (Real.sinh r₂ - Real.cosh r₂ * Real.cosh (a₁ - a₂)) := by
  rw [fermiPointH2_def, fermiIdealLightH2_def, lorentzForm_fin2, Real.cosh_sub]; simp; ring

private lemma sdistPointHorosphere_fermiPointH2_zero_fermiIdealLightH2 (a₁ a₂ r₂ : ℝ) :
    sdistPointHorosphere (fermiPointH2 a₁ 0) (fermiIdealLightH2 a₂ r₂) =
      r₂ + Real.log (Real.cosh (a₁ - a₂)) := by
  rw [sdistPointHorosphere_def, lorentzForm_fermiPointH2_fermiIdealLightH2]
  simp only [Real.sinh_zero, Real.cosh_zero, zero_sub, one_mul, mul_neg, neg_neg]
  rw [Real.cosh_sub, Real.cosh_sub, Real.log_mul (Real.exp_pos r₂).ne'
    (by rw [← Real.cosh_sub]; exact (Real.cosh_pos _).ne'), Real.log_exp]
  congr 2; ring

/-- Point at signed arc length `l` along the upper geodesic at height `ρ`. -/
noncomputable def upperGeodesicPointH2 (ρ l : ℝ) : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(Real.cosh ρ * Real.cosh l, WithLp.toLp 2 ![Real.sinh l, Real.sinh ρ * Real.cosh l]),
    mem_hyperboloid_fin2 (mul_pos (Real.cosh_pos ρ) (Real.cosh_pos l)) (by
      linear_combination Real.cosh l ^ 2 * Real.cosh_sq_sub_sinh_sq ρ + Real.cosh_sq_sub_sinh_sq l)⟩

lemma upperGeodesicPointH2_def (ρ l : ℝ) :
    (upperGeodesicPointH2 ρ l : ℝ × EuclideanSpace ℝ (Fin 2)) =
      (Real.cosh ρ * Real.cosh l, WithLp.toLp 2 ![Real.sinh l, Real.sinh ρ * Real.cosh l]) := by rfl

@[simp, grind =] theorem hyperboloidDist_upperGeodesicPointH2 (ρ l₁ l₂ : ℝ) :
    hyperboloidDist (upperGeodesicPointH2 ρ l₁) (upperGeodesicPointH2 ρ l₂) = |l₁ - l₂| := by
  rw [hyperboloidDist_def, upperGeodesicPointH2_def, upperGeodesicPointH2_def, lorentzForm_fin2]
  convert Real.arcosh_cosh (abs_nonneg (l₁ - l₂)) using 2; rw [Real.cosh_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination Real.cosh l₁ * Real.cosh l₂ * Real.cosh_sq_sub_sinh_sq ρ - Real.cosh_sub l₁ l₂

/-- The upper geodesic meets the vertical geodesic through `fermiPointH2 0 ρ` orthogonally. -/
theorem hyperboloidAngle_upperGeodesicPointH2_eq_pi_div_two (ρ l : ℝ) :
    hyperboloidAngle (fermiPointH2 0 ρ) (fermiPointH2 0 0) (upperGeodesicPointH2 ρ l) =
      Real.pi / 2 := by
  rw [hyperboloidAngle_def, hyperboloidCosAngle_eq_cosh]
  suffices Real.cosh (hyperboloidDist (fermiPointH2 0 ρ) (fermiPointH2 0 0)) *
      Real.cosh (hyperboloidDist (fermiPointH2 0 ρ) (upperGeodesicPointH2 ρ l)) -
      Real.cosh (hyperboloidDist (fermiPointH2 0 0) (upperGeodesicPointH2 ρ l)) = 0 by
    rw [this, zero_div, Real.arccos_zero]
  rw [cosh_hyperboloidDist, cosh_hyperboloidDist, cosh_hyperboloidDist, fermiPointH2_def,
    fermiPointH2_def, upperGeodesicPointH2_def, lorentzForm_fin2, lorentzForm_fin2,
    lorentzForm_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sinh_zero, Real.cosh_zero]
  linear_combination Real.cosh ρ * Real.cosh l * Real.cosh_sq_sub_sinh_sq ρ

private lemma upperGeodesicPointH2_eq_fermiPointH2 (ρ l : ℝ) :
    upperGeodesicPointH2 ρ l =
      fermiPointH2 (Real.artanh (Real.tanh l / Real.cosh ρ))
        (Real.arsinh (Real.sinh ρ * Real.cosh l)) := by
  set x : ℝ := Real.tanh l / Real.cosh ρ; set r₁ : ℝ := Real.arsinh (Real.sinh ρ * Real.cosh l)
  have hx : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    rw [abs_div, abs_of_pos (Real.cosh_pos ρ), div_lt_one (Real.cosh_pos ρ)]
    exact (abs_tanh_lt_one l).trans_le (Real.one_le_cosh ρ))
  have hcρ := Real.cosh_pos ρ; have hcl := Real.cosh_pos l; have hcr₁ := Real.cosh_pos r₁
  have hsqrt : Real.sqrt (1 - x ^ 2) = Real.cosh r₁ / (Real.cosh ρ * Real.cosh l) := by
    have hr₁_sq : Real.cosh r₁ ^ 2 = 1 + (Real.sinh ρ * Real.cosh l) ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq r₁; rw [Real.sinh_arsinh] at h; linarith
    have h1x : 1 - x ^ 2 = Real.cosh r₁ ^ 2 / (Real.cosh ρ * Real.cosh l) ^ 2 := by
      rw [show x = Real.sinh l / (Real.cosh ρ * Real.cosh l) by
        simp only [x, Real.tanh_eq_sinh_div_cosh, div_div, mul_comm (Real.cosh l)], hr₁_sq]
      field_simp [hcρ.ne', hcl.ne']
      linear_combination Real.cosh l ^ 2 * Real.cosh_sq_sub_sinh_sq ρ + Real.cosh_sq_sub_sinh_sq l
    rw [h1x, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hcr₁.le, Real.sqrt_sq (mul_pos hcρ hcl).le]
  apply Subtype.ext; rw [upperGeodesicPointH2_def, fermiPointH2_def]; apply Prod.ext
  · rw [cosh_artanh_of_mem_Ioo hx, hsqrt, inv_div]; field_simp [hcr₁.ne']
  · ext i; fin_cases i
    · change Real.sinh l = Real.cosh r₁ * Real.sinh (Real.artanh x)
      rw [sinh_artanh_of_mem_Ioo hx, hsqrt, show x = Real.sinh l / (Real.cosh ρ * Real.cosh l) by
        simp only [x, Real.tanh_eq_sinh_div_cosh, div_div, mul_comm (Real.cosh l)]]
      field_simp [hcρ.ne', hcl.ne', hcr₁.ne']
    · simp [r₁]

/-- Positive ideal endpoint `exp t • (cosh ρ, (1, sinh ρ))` of the upper geodesic at height `ρ`. -/
noncomputable def upperGeodesicIdealH2 (ρ t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  Real.exp t • (Real.cosh ρ, WithLp.toLp 2 ![1, Real.sinh ρ])

lemma upperGeodesicIdealH2_def (ρ t : ℝ) :
    upperGeodesicIdealH2 ρ t = Real.exp t • (Real.cosh ρ, WithLp.toLp 2 ![1, Real.sinh ρ]) := by rfl

/-- Opposite ideal endpoint `exp t • (cosh ρ, (-1, sinh ρ))` of the upper geodesic at height `ρ`. -/
noncomputable def upperGeodesicIdealOppH2 (ρ t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  Real.exp t • (Real.cosh ρ, WithLp.toLp 2 ![-1, Real.sinh ρ])

lemma upperGeodesicIdealOppH2_def (ρ t : ℝ) :
    upperGeodesicIdealOppH2 ρ t =
      Real.exp t • (Real.cosh ρ, WithLp.toLp 2 ![-1, Real.sinh ρ]) := by rfl

/-- `upperGeodesicIdealH2 ρ t` lies in `positiveLightCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem upperGeodesicIdealH2_mem_positiveLightCone (ρ t : ℝ) :
    upperGeodesicIdealH2 ρ t ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) :=
  smul_mem_positiveLightCone (Real.exp_pos t)
    (mem_positiveLightCone_fin2 (Real.cosh_pos ρ) (by linarith [Real.cosh_sq_sub_sinh_sq ρ]))

/-- `upperGeodesicIdealOppH2 ρ t` lies in `positiveLightCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem upperGeodesicIdealOppH2_mem_positiveLightCone (ρ t : ℝ) :
    upperGeodesicIdealOppH2 ρ t ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) :=
  smul_mem_positiveLightCone (Real.exp_pos t)
    (mem_positiveLightCone_fin2 (Real.cosh_pos ρ) (by linarith [Real.cosh_sq_sub_sinh_sq ρ]))

/-- Nonvanishing of `lorentzForm baseNormalH2 (upperGeodesicIdealH2 ρ t)` when `0 < ρ`. -/
theorem lorentzForm_baseNormalH2_upperGeodesicIdealH2_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    lorentzForm baseNormalH2 (upperGeodesicIdealH2 ρ t) ≠ 0 := by
  rw [baseNormalH2_def, upperGeodesicIdealH2_def, lorentzForm_fin2]; simp [hρ.ne']

@[simp, grind =] theorem sdistHorosphere_upperGeodesicIdealH2_opp (ρ t₁ t₂ : ℝ) :
    sdistHorosphere (upperGeodesicIdealH2 ρ t₁) (upperGeodesicIdealOppH2 ρ t₂) = t₁ + t₂ := by
  rw [sdistHorosphere_def, upperGeodesicIdealH2_def, upperGeodesicIdealOppH2_def, lorentzForm_fin2]
  convert Real.log_exp (t₁ + t₂) using 2; rw [Real.exp_add]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (Real.exp t₁ * Real.exp t₂ / 2) * Real.cosh_sq_sub_sinh_sq ρ

private lemma upperGeodesicIdealH2_eq_fermiIdealLightH2 {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    upperGeodesicIdealH2 ρ t =
      fermiIdealLightH2 (Real.artanh (Real.cosh ρ)⁻¹) (Real.log (Real.sinh ρ * Real.exp t)) := by
  have hsρ := Real.sinh_pos_iff.mpr hρ; have hcρ := Real.cosh_pos ρ
  have hx : (Real.cosh ρ)⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [inv_pos.mpr hcρ], inv_lt_one_of_one_lt₀ (one_lt_cosh_of_pos hρ)⟩
  have hsqrt : Real.sqrt (1 - (Real.cosh ρ)⁻¹ ^ 2) = Real.sinh ρ / Real.cosh ρ := by
    rw [show 1 - (Real.cosh ρ)⁻¹ ^ 2 = (Real.sinh ρ / Real.cosh ρ) ^ 2 by
      field_simp [hcρ.ne']; linarith [Real.cosh_sq_sub_sinh_sq ρ],
      Real.sqrt_sq (div_pos hsρ hcρ).le]
  have hexp := Real.exp_log (mul_pos hsρ (Real.exp_pos t))
  rw [upperGeodesicIdealH2_def, fermiIdealLightH2_def]; apply Prod.ext
  · rw [Prod.smul_fst, smul_eq_mul, hexp, cosh_artanh_of_mem_Ioo hx, hsqrt, inv_div]
    field_simp [hsρ.ne']
  · ext i; fin_cases i
    · change Real.exp t * 1 = Real.exp (Real.log (Real.sinh ρ * Real.exp t)) *
        Real.sinh (Real.artanh (Real.cosh ρ)⁻¹)
      rw [hexp, sinh_artanh_of_mem_Ioo hx, hsqrt]; field_simp [hcρ.ne', hsρ.ne']
    · change Real.exp t * Real.sinh ρ = Real.exp (Real.log (Real.sinh ρ * Real.exp t))
      rw [hexp, mul_comm]
end FermiH2

/-! ### Ultraparallel and semi-ideal trapezoids -/

section Trapezoids
/-- **Right-angled finite trapezoid height law**: `sinh r₁ = sinh r₂ * cosh l₁₂`. -/
theorem sinh_dist_upperGeodesicPointH2 {r₂ : ℝ} (hr₂ : 0 < r₂) (l₁₂ : ℝ) :
    Real.sinh (hyperboloidDist (upperGeodesicPointH2 r₂ l₁₂)
      (geodesicProj isSpacelikeUnit_baseNormalH2 (upperGeodesicPointH2 r₂ l₁₂))) =
      Real.sinh r₂ * Real.cosh l₁₂ := by
  rw [sinh_hyperboloidDist_geodesicProj, upperGeodesicPointH2_def, baseNormalH2_def,
    lorentzForm_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
    zero_add, sub_zero]
  exact abs_of_pos (mul_pos (Real.sinh_pos_iff.mpr hr₂) (Real.cosh_pos l₁₂))

/-- **Right-angled finite trapezoid base law**: `tanh a₁₂ = tanh l₁₂ / cosh r₂`. -/
theorem tanh_projDist_upperGeodesicPointH2 (r₂ : ℝ) {l₁₂ : ℝ} (hl₁₂ : 0 ≤ l₁₂) :
    Real.tanh (hyperboloidDist (fermiPointH2 0 0)
      (geodesicProj isSpacelikeUnit_baseNormalH2 (upperGeodesicPointH2 r₂ l₁₂))) =
      Real.tanh l₁₂ / Real.cosh r₂ := by
  have htl : 0 ≤ Real.tanh l₁₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hl₁₂) (Real.cosh_pos l₁₂).le
  have hdiv_lt : Real.tanh l₁₂ / Real.cosh r₂ < 1 :=
    (div_lt_one (Real.cosh_pos r₂)).mpr
      (((le_abs_self _).trans_lt (abs_tanh_lt_one l₁₂)).trans_le (Real.one_le_cosh r₂))
  have hx0 : 0 ≤ Real.tanh l₁₂ / Real.cosh r₂ := div_nonneg htl (Real.cosh_pos r₂).le
  rw [upperGeodesicPointH2_eq_fermiPointH2, geodesicProj_fermiPointH2,
    hyperboloidDist_fermiPointH2_zero, zero_sub, abs_neg,
    abs_of_nonneg (artanh_nonneg_of_mem hx0 hdiv_lt), Real.tanh_artanh ⟨by linarith, hdiv_lt⟩]

/-- **Right-angled semi-ideal trapezoid height law**: `exp r₁ = sinh r₂ * exp l₁₂`. -/
theorem exp_sdistPlaneHorosphere_upperGeodesicIdealH2 {r₂ : ℝ} (hr₂ : 0 < r₂) (l₁₂ : ℝ) :
    Real.exp (sdistPlaneHorosphere baseNormalH2 (upperGeodesicIdealH2 r₂ l₁₂)) =
      Real.sinh r₂ * Real.exp l₁₂ := by
  rw [upperGeodesicIdealH2_eq_fermiIdealLightH2 hr₂ l₁₂, sdistPlaneHorosphere_fermiIdealLightH2,
    Real.exp_log (mul_pos (Real.sinh_pos_iff.mpr hr₂) (Real.exp_pos l₁₂))]

/-- **Right-angled semi-ideal trapezoid base law**: `tanh a₁₂ = (cosh r₂)⁻¹`. -/
theorem tanh_projDist_upperGeodesicIdealH2 {r₂ : ℝ} (hr₂ : 0 < r₂) (l₁₂ : ℝ) :
    Real.tanh (hyperboloidDist (fermiPointH2 0 0)
      (planeHorosphereProj isSpacelikeUnit_baseNormalH2
        (upperGeodesicIdealH2_mem_positiveLightCone r₂ l₁₂)
        (lorentzForm_baseNormalH2_upperGeodesicIdealH2_ne_zero hr₂ l₁₂))) =
      (Real.cosh r₂)⁻¹ := by
  have hx1 : (Real.cosh r₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_cosh_of_pos hr₂)
  have hx0 : 0 ≤ (Real.cosh r₂)⁻¹ := (inv_pos.mpr (Real.cosh_pos r₂)).le
  have hproj : planeHorosphereProj isSpacelikeUnit_baseNormalH2
      (upperGeodesicIdealH2_mem_positiveLightCone r₂ l₁₂)
      (lorentzForm_baseNormalH2_upperGeodesicIdealH2_ne_zero hr₂ l₁₂) =
      fermiPointH2 (Real.artanh (Real.cosh r₂)⁻¹) 0 := by
    simp only [upperGeodesicIdealH2_eq_fermiIdealLightH2 hr₂ l₁₂,
      planeHorosphereProj_fermiIdealLightH2]
  rw [hproj, hyperboloidDist_fermiPointH2_zero, zero_sub, abs_neg,
    abs_of_nonneg (artanh_nonneg_of_mem hx0 hx1), Real.tanh_artanh ⟨by linarith, hx1⟩]

/-- Asymptotic ratio limit `sinh (r₁ + x) / cosh (l₁₂ + x) → exp (r₁ - l₁₂)` as `x → +∞`. -/
theorem tendsto_sinh_add_div_cosh_add_eq_exp_sub (r₁ l₁₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sinh (r₁ + x) / Real.cosh (l₁₂ + x)) atTop
      (𝓝 (Real.exp (r₁ - l₁₂))) := by
  have heq : (fun x : ℝ ↦ Real.sinh (r₁ + x) / Real.cosh (l₁₂ + x)) =
      fun x : ℝ ↦ (Real.exp r₁ - Real.exp (-r₁) * Real.exp (-(2 * x))) /
        (Real.exp l₁₂ + Real.exp (-l₁₂) * Real.exp (-(2 * x))) := by
    ext x; rw [Real.sinh_eq, Real.cosh_eq, Real.exp_add, Real.exp_add]
    have h1 : Real.exp (-(r₁ + x)) = Real.exp (-r₁) * Real.exp (-(2 * x)) * Real.exp x := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(l₁₂ + x)) = Real.exp (-l₁₂) * Real.exp (-(2 * x)) * Real.exp x := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]; field_simp [(Real.exp_pos x).ne']
  rw [heq, Real.exp_sub]
  have h2x := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hnum : Tendsto (fun x : ℝ ↦ Real.exp r₁ - Real.exp (-r₁) * Real.exp (-(2 * x))) atTop
      (𝓝 (Real.exp r₁)) := by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h2x)
  have hden : Tendsto (fun x : ℝ ↦ Real.exp l₁₂ + Real.exp (-l₁₂) * Real.exp (-(2 * x))) atTop
      (𝓝 (Real.exp l₁₂)) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h2x)
  exact hnum.div hden (Real.exp_pos l₁₂).ne'

/-- Asymptotic limit `tanh (l₁₂ + x) / cosh r₂ → (cosh r₂)⁻¹` as `x → +∞`. -/
theorem tendsto_tanh_add_div_cosh_eq_inv_cosh (l₁₂ r₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.tanh (l₁₂ + x) / Real.cosh r₂) atTop (𝓝 (Real.cosh r₂)⁻¹) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.tanh (l₁₂ + x)) atTop (𝓝 1) := by
    simpa [Real.tanh_eq_sinh_div_cosh, sub_self, Real.exp_zero] using
      tendsto_sinh_add_div_cosh_add_eq_exp_sub l₁₂ l₁₂
  simpa [one_div] using h1.div_const (Real.cosh r₂)

/-- Lower-edge hyperbolic cosine law for an ordinary trapezoid with finite lateral edges. -/
theorem cosh_lowerEdge_ordinaryTrapezoid {r₁ r₂ a₁₂ l₁₂ : ℝ}
    (h : hyperboloidDist (fermiPointH2 0 r₁) (fermiPointH2 a₁₂ r₂) = l₁₂) :
    Real.cosh a₁₂ =
      (Real.cosh l₁₂ + Real.sinh r₁ * Real.sinh r₂) / (Real.cosh r₁ * Real.cosh r₂) := by
  have hcosh := congrArg Real.cosh h
  rw [cosh_hyperboloidDist_fermiPointH2, zero_sub, Real.cosh_neg] at hcosh
  rw [eq_div_iff (mul_pos (Real.cosh_pos r₁) (Real.cosh_pos r₂)).ne']; linarith

/-- **Existence and uniqueness** of the lower edge length `a₁₂ > 0` of an ordinary trapezoid. -/
theorem existsUnique_ordinaryTrapezoid_lowerEdge {r₁ r₂ l₁₂ : ℝ} (h : |r₁ - r₂| < l₁₂) :
    ∃! a₁₂ : ℝ, 0 < a₁₂ ∧ hyperboloidDist (fermiPointH2 0 r₁) (fermiPointH2 a₁₂ r₂) = l₁₂ := by
  set c : ℝ := (Real.cosh l₁₂ + Real.sinh r₁ * Real.sinh r₂) / (Real.cosh r₁ * Real.cosh r₂)
  have hden : 0 < Real.cosh r₁ * Real.cosh r₂ := mul_pos (Real.cosh_pos r₁) (Real.cosh_pos r₂)
  have hl_pos : 0 < l₁₂ := (abs_nonneg _).trans_lt h
  have hc_gt : 1 < c := by
    rw [one_lt_div hden]
    have hlt : Real.cosh (r₁ - r₂) < Real.cosh l₁₂ :=
      Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos hl_pos])
    rw [Real.cosh_sub] at hlt; linarith
  refine ⟨Real.arcosh c, ⟨Real.arcosh_pos hc_gt, ?_⟩, fun a ⟨ha, hdist⟩ ↦ ?_⟩
  · have hcc : Real.cosh (hyperboloidDist (fermiPointH2 0 r₁) (fermiPointH2 (Real.arcosh c) r₂)) =
        Real.cosh l₁₂ := by
      rw [cosh_hyperboloidDist_fermiPointH2, zero_sub, Real.cosh_neg, Real.cosh_arcosh hc_gt.le]
      dsimp only [c]; field_simp [hden.ne']; ring
    have h := congrArg Real.arcosh hcc
    rwa [Real.arcosh_cosh (hyperboloidDist_nonneg _ _), Real.arcosh_cosh hl_pos.le] at h
  · rw [← Real.arcosh_cosh ha.le, cosh_lowerEdge_ordinaryTrapezoid hdist]

/-- Lower-edge hyperbolic cosine law for a one-ideal trapezoid. -/
theorem cosh_lowerEdge_oneIdealTrapezoid {r₁ r₂ a₁₂ l₁₂ : ℝ}
    (h : sdistPointHorosphere (fermiPointH2 a₁₂ r₂) (fermiIdealLightH2 0 r₁) = l₁₂) :
    Real.cosh a₁₂ = (Real.exp (l₁₂ - r₁) + Real.sinh r₂) / Real.cosh r₂ := by
  have hexp := congrArg Real.exp h
  rw [← neg_inj, ← lorentzForm_eq_neg_exp_sdistPointHorosphere _
    (fermiIdealLightH2_mem_positiveLightCone 0 r₁), lorentzForm_fermiPointH2_fermiIdealLightH2,
    zero_sub, Real.cosh_neg] at hexp
  rw [Real.exp_sub, eq_div_iff (Real.cosh_pos r₂).ne']
  have h1 : Real.cosh r₂ * Real.cosh a₁₂ - Real.sinh r₂ = Real.exp l₁₂ / Real.exp r₁ := by
    rw [eq_div_iff (Real.exp_pos r₁).ne']; linarith
  linarith

/-- **Existence and uniqueness** of the lower edge length `a₁₂ > 0` of a one-ideal trapezoid. -/
theorem existsUnique_oneIdealTrapezoid_lowerEdge {r₁ r₂ l₁₂ : ℝ} (h : r₁ - r₂ < l₁₂) :
    ∃! a₁₂ : ℝ, 0 < a₁₂ ∧
      sdistPointHorosphere (fermiPointH2 a₁₂ r₂) (fermiIdealLightH2 0 r₁) = l₁₂ := by
  set c : ℝ := (Real.exp (l₁₂ - r₁) + Real.sinh r₂) / Real.cosh r₂
  have hc₂ := Real.cosh_pos r₂
  have hc_gt : 1 < c := by
    rw [one_lt_div hc₂]
    have hdiff : Real.cosh r₂ - Real.sinh r₂ = Real.exp (-r₂) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [Real.exp_lt_exp.mpr (show -r₂ < l₁₂ - r₁ by linarith)]
  refine ⟨Real.arcosh c, ⟨Real.arcosh_pos hc_gt, ?_⟩, fun a ⟨ha, hdist⟩ ↦ ?_⟩
  · rw [sdistPointHorosphere_def, lorentzForm_fermiPointH2_fermiIdealLightH2, zero_sub,
      Real.cosh_neg, Real.cosh_arcosh hc_gt.le]
    convert Real.log_exp l₁₂ using 2
    dsimp only [c]; rw [Real.exp_sub]; field_simp [hc₂.ne', (Real.exp_pos r₁).ne']; ring
  · rw [← Real.arcosh_cosh ha.le, cosh_lowerEdge_oneIdealTrapezoid hdist]

/-- Canonical lower edge length `arcosh (1 + 2 * exp (l₁₂ - r₁ - r₂))` of a semi-ideal trapezoid. -/
noncomputable def semiIdealLowerEdge (r₁ r₂ l₁₂ : ℝ) : ℝ :=
  Real.arcosh (1 + 2 * Real.exp (l₁₂ - r₁ - r₂))

lemma semiIdealLowerEdge_def (r₁ r₂ l₁₂ : ℝ) :
    semiIdealLowerEdge r₁ r₂ l₁₂ = Real.arcosh (1 + 2 * Real.exp (l₁₂ - r₁ - r₂)) := by rfl

/-- Canonical minimum distance `arsinh (exp ((r₁ + r₂ - l₁₂) / 2))` to the baseline. -/
noncomputable def semiIdealMinDist (r₁ r₂ l₁₂ : ℝ) : ℝ :=
  Real.arsinh (Real.exp ((r₁ + r₂ - l₁₂) / 2))

lemma semiIdealMinDist_def (r₁ r₂ l₁₂ : ℝ) :
    semiIdealMinDist r₁ r₂ l₁₂ = Real.arsinh (Real.exp ((r₁ + r₂ - l₁₂) / 2)) := by rfl

/-- Squared horocycle arc length `exp (r₂ - r₁ - l₁₂) + exp (-2 * r₁)` at the first ideal vertex. -/
noncomputable def trapezoidHorocycleArcSq (r₁ r₂ l₁₂ : ℝ) : ℝ :=
  Real.exp (r₂ - r₁ - l₁₂) + Real.exp (-2 * r₁)

lemma trapezoidHorocycleArcSq_def (r₁ r₂ l₁₂ : ℝ) :
    trapezoidHorocycleArcSq r₁ r₂ l₁₂ = Real.exp (r₂ - r₁ - l₁₂) + Real.exp (-2 * r₁) := by rfl

/-- Horocycle arc length `√(exp (r₂ - r₁ - l₁₂) + exp (-2 * r₁))` at the first ideal vertex. -/
noncomputable def trapezoidHorocycleArc (r₁ r₂ l₁₂ : ℝ) : ℝ :=
  Real.sqrt (trapezoidHorocycleArcSq r₁ r₂ l₁₂)

lemma trapezoidHorocycleArc_def (r₁ r₂ l₁₂ : ℝ) :
    trapezoidHorocycleArc r₁ r₂ l₁₂ = Real.sqrt (trapezoidHorocycleArcSq r₁ r₂ l₁₂) := by rfl

/-- Positivity of `semiIdealLowerEdge`. -/
theorem semiIdealLowerEdge_pos (r₁ r₂ l₁₂ : ℝ) : 0 < semiIdealLowerEdge r₁ r₂ l₁₂ :=
  Real.arcosh_pos (by linarith [Real.exp_pos (l₁₂ - r₁ - r₂)])

/-- Positivity of `semiIdealMinDist`. -/
theorem semiIdealMinDist_pos (r₁ r₂ l₁₂ : ℝ) : 0 < semiIdealMinDist r₁ r₂ l₁₂ := by
  rw [semiIdealMinDist_def, Real.arsinh_pos_iff]; exact Real.exp_pos _

/-- Positivity of `trapezoidHorocycleArcSq`. -/
theorem trapezoidHorocycleArcSq_pos (r₁ r₂ l₁₂ : ℝ) : 0 < trapezoidHorocycleArcSq r₁ r₂ l₁₂ := by
  rw [trapezoidHorocycleArcSq_def]; positivity

/-- Positivity of `trapezoidHorocycleArc`. -/
theorem trapezoidHorocycleArc_pos (r₁ r₂ l₁₂ : ℝ) : 0 < trapezoidHorocycleArc r₁ r₂ l₁₂ :=
  Real.sqrt_pos.mpr (trapezoidHorocycleArcSq_pos r₁ r₂ l₁₂)

@[simp, grind =] theorem sq_trapezoidHorocycleArc (r₁ r₂ l₁₂ : ℝ) :
    trapezoidHorocycleArc r₁ r₂ l₁₂ ^ 2 = trapezoidHorocycleArcSq r₁ r₂ l₁₂ :=
  Real.sq_sqrt (trapezoidHorocycleArcSq_pos r₁ r₂ l₁₂).le

/-- Strict lower bound `exp (-r₁) < trapezoidHorocycleArc r₁ r₂ l₁₂`. -/
theorem exp_neg_lt_trapezoidHorocycleArc (r₁ r₂ l₁₂ : ℝ) :
    Real.exp (-r₁) < trapezoidHorocycleArc r₁ r₂ l₁₂ := by
  refine (sq_lt_sq₀ (Real.exp_pos _).le (trapezoidHorocycleArc_pos r₁ r₂ l₁₂).le).mp ?_
  rw [sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def, ← Real.exp_natCast_mul,
    show (2 : ℕ) * (-r₁) = -2 * r₁ by push_cast; ring]
  linarith [Real.exp_pos (r₂ - r₁ - l₁₂)]

@[simp, grind =] theorem sinh_semiIdealMinDist (r₁ r₂ l₁₂ : ℝ) :
    Real.sinh (semiIdealMinDist r₁ r₂ l₁₂) = Real.exp ((r₁ + r₂ - l₁₂) / 2) := Real.sinh_arsinh _

/-- **Semi-ideal trapezoid lower-edge cosine law**: `cosh a₁₂ = 1 + 2 * exp (l₁₂ - r₁ - r₂)`. -/
theorem cosh_semiIdealLowerEdge (r₁ r₂ l₁₂ : ℝ) :
    Real.cosh (semiIdealLowerEdge r₁ r₂ l₁₂) = 1 + 2 * Real.exp (l₁₂ - r₁ - r₂) :=
  Real.cosh_arcosh (by linarith [Real.exp_pos (l₁₂ - r₁ - r₂)])

/-- **Semi-ideal trapezoid half-edge sine law**: `sinh (a₁₂ / 2) = exp ((l₁₂ - r₁ - r₂) / 2)`. -/
theorem sinh_half_semiIdealLowerEdge (r₁ r₂ l₁₂ : ℝ) :
    Real.sinh (semiIdealLowerEdge r₁ r₂ l₁₂ / 2) = Real.exp ((l₁₂ - r₁ - r₂) / 2) := by
  have hpos := Real.sinh_pos_iff.mpr (half_pos (semiIdealLowerEdge_pos r₁ r₂ l₁₂))
  have h := Real.cosh_two_mul (semiIdealLowerEdge r₁ r₂ l₁₂ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  refine (sq_eq_sq₀ hpos.le (Real.exp_pos _).le).mp ?_
  rw [← Real.exp_natCast_mul, show (2 : ℕ) * ((l₁₂ - r₁ - r₂) / 2) =
      l₁₂ - r₁ - r₂ by push_cast; ring]
  linarith [cosh_semiIdealLowerEdge r₁ r₂ l₁₂,
    Real.cosh_sq_sub_sinh_sq (semiIdealLowerEdge r₁ r₂ l₁₂ / 2)]

/-- General half-angle identity: `tanh (a₁₂ / 2) = (cosh ρ₁₂)⁻¹` implies
`cosh a₁₂ = 1 + 2 / sinh² ρ₁₂`. -/
theorem cosh_eq_one_add_two_div_sinh_sq_of_tanh_half {a₁₂ ρ₁₂ : ℝ} (hρ : 0 < ρ₁₂)
    (htanh : Real.tanh (a₁₂ / 2) = (Real.cosh ρ₁₂)⁻¹) :
    Real.cosh a₁₂ = 1 + 2 / Real.sinh ρ₁₂ ^ 2 := by
  have hsρ := (Real.sinh_pos_iff.mpr hρ).ne'; have hcρ := (Real.cosh_pos ρ₁₂).ne'
  have hhalf : Real.cosh a₁₂ =
      (1 + Real.tanh (a₁₂ / 2) ^ 2) / (1 - Real.tanh (a₁₂ / 2) ^ 2) := by
    have h2 := Real.cosh_two_mul (a₁₂ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (a₁₂ / 2)).ne']
    rw [Real.cosh_sq_sub_sinh_sq]; linarith
  rw [hhalf, htanh, inv_pow, show 1 + (Real.cosh ρ₁₂ ^ 2)⁻¹ =
      (Real.cosh ρ₁₂ ^ 2 + 1) / Real.cosh ρ₁₂ ^ 2 by field_simp [hcρ],
    show 1 - (Real.cosh ρ₁₂ ^ 2)⁻¹ = Real.sinh ρ₁₂ ^ 2 / Real.cosh ρ₁₂ ^ 2 by
      field_simp [hcρ]; linarith [Real.cosh_sq_sub_sinh_sq ρ₁₂],
    div_div_div_cancel_right₀ (pow_ne_zero 2 hcρ)]
  field_simp [hsρ]; linarith [Real.cosh_sq_sub_sinh_sq ρ₁₂]

/-- **Semi-ideal trapezoid minimum-distance law**: `cosh a₁₂ = 1 + 2 / sinh² ρ₁₂`. -/
theorem cosh_semiIdealLowerEdge_eq_one_add_two_div_sinh_sq (r₁ r₂ l₁₂ : ℝ) :
    Real.cosh (semiIdealLowerEdge r₁ r₂ l₁₂) =
      1 + 2 / Real.sinh (semiIdealMinDist r₁ r₂ l₁₂) ^ 2 := by
  rw [cosh_semiIdealLowerEdge, sinh_semiIdealMinDist, ← Real.exp_natCast_mul,
    show (2 : ℕ) * ((r₁ + r₂ - l₁₂) / 2) = -(l₁₂ - r₁ - r₂) by push_cast; ring, Real.exp_neg,
    div_inv_eq_mul]

/-- **Semi-ideal trapezoid half-edge tangent law**: `tanh (a₁₂ / 2) = (cosh ρ₁₂)⁻¹`. -/
theorem tanh_half_semiIdealLowerEdge (r₁ r₂ l₁₂ : ℝ) :
    Real.tanh (semiIdealLowerEdge r₁ r₂ l₁₂ / 2) =
      (Real.cosh (semiIdealMinDist r₁ r₂ l₁₂))⁻¹ := by
  have hsh := sinh_half_semiIdealLowerEdge r₁ r₂ l₁₂
  have hch_sq : Real.cosh (semiIdealLowerEdge r₁ r₂ l₁₂ / 2) ^ 2 =
      1 + Real.exp (l₁₂ - r₁ - r₂) := by
    have h := Real.cosh_sq_sub_sinh_sq (semiIdealLowerEdge r₁ r₂ l₁₂ / 2)
    rw [hsh, ← Real.exp_natCast_mul,
      show (2 : ℕ) * ((l₁₂ - r₁ - r₂) / 2) = l₁₂ - r₁ - r₂ by push_cast; ring] at h
    linarith
  have hρ_sq : Real.cosh (semiIdealMinDist r₁ r₂ l₁₂) ^ 2 = 1 + Real.exp (r₁ + r₂ - l₁₂) := by
    have h := Real.cosh_sq_sub_sinh_sq (semiIdealMinDist r₁ r₂ l₁₂)
    rw [sinh_semiIdealMinDist, ← Real.exp_natCast_mul,
      show (2 : ℕ) * ((r₁ + r₂ - l₁₂) / 2) = r₁ + r₂ - l₁₂ by push_cast; ring] at h
    linarith
  have hpos₁ : 0 ≤ Real.tanh (semiIdealLowerEdge r₁ r₂ l₁₂ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_pos_iff.mpr (half_pos (semiIdealLowerEdge_pos r₁ r₂ l₁₂))).le
      (Real.cosh_pos _).le
  refine (sq_eq_sq₀ hpos₁ (inv_pos.mpr (Real.cosh_pos _)).le).mp ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow, hsh, hch_sq, hρ_sq, ← Real.exp_natCast_mul,
    show (2 : ℕ) * ((l₁₂ - r₁ - r₂) / 2) = l₁₂ - r₁ - r₂ by push_cast; ring,
    show r₁ + r₂ - l₁₂ = -(l₁₂ - r₁ - r₂) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos (l₁₂ - r₁ - r₂)).ne']; ring

/-- **Existence and uniqueness** of the lower edge length `a₁₂ > 0` of a semi-ideal trapezoid. -/
theorem existsUnique_semiIdealTrapezoid_lowerEdge (r₁ r₂ l₁₂ : ℝ) :
    ∃! a₁₂ : ℝ, 0 < a₁₂ ∧
      sdistHorosphere (fermiIdealLightH2 0 r₁) (fermiIdealLightH2 a₁₂ r₂) = l₁₂ := by
  refine ⟨semiIdealLowerEdge r₁ r₂ l₁₂, ⟨semiIdealLowerEdge_pos r₁ r₂ l₁₂, ?_⟩,
    fun a ⟨ha, hsd⟩ ↦ ?_⟩
  · rw [sdistHorosphere_def, lorentzForm_fermiIdealLightH2, zero_sub, Real.cosh_neg,
      cosh_semiIdealLowerEdge]
    convert Real.log_exp l₁₂ using 2
    rw [show l₁₂ - r₁ - r₂ = l₁₂ - (r₁ + r₂) by ring, Real.exp_sub]
    field_simp [(Real.exp_pos (r₁ + r₂)).ne']; ring
  · have hpair := lorentzForm_eq_neg_two_mul_exp_sdistHorosphere
      (fermiIdealLightH2_mem_positiveLightCone 0 r₁)
      (fermiIdealLightH2_mem_positiveLightCone a r₂)
      ((areNonConcentric_fermiIdealLightH2_iff 0 r₁ a r₂).mpr ha.ne)
    rw [lorentzForm_fermiIdealLightH2, zero_sub, Real.cosh_neg, hsd] at hpair
    have hcosh : Real.cosh a = 1 + 2 * Real.exp (l₁₂ - r₁ - r₂) := by
      rw [show l₁₂ - r₁ - r₂ = l₁₂ - (r₁ + r₂) by ring, Real.exp_sub]
      field_simp [(Real.exp_pos (r₁ + r₂)).ne']; linarith
    rw [semiIdealLowerEdge_def, ← hcosh, Real.arcosh_cosh ha.le]

/-- **Uniqueness of glued semi-ideal trapezoid parameters** `(a₁₂, ρ₁₂)` from `(r₁, r₂, l₁₂)`. -/
theorem existsUnique_semiIdealTrapezoid_params (r₁ r₂ l₁₂ : ℝ) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      ∃ t₁ t₂ : ℝ, t₁ + t₂ = l₁₂ ∧
        Real.exp r₁ = Real.sinh p.2 * Real.exp t₁ ∧
        Real.exp r₂ = Real.sinh p.2 * Real.exp t₂ ∧
        Real.tanh (p.1 / 2) = (Real.cosh p.2)⁻¹ := by
  refine ⟨(semiIdealLowerEdge r₁ r₂ l₁₂, semiIdealMinDist r₁ r₂ l₁₂),
    ⟨semiIdealLowerEdge_pos r₁ r₂ l₁₂, semiIdealMinDist_pos r₁ r₂ l₁₂,
      r₁ - (r₁ + r₂ - l₁₂) / 2, r₂ - (r₁ + r₂ - l₁₂) / 2, by ring, ?_, ?_,
      tanh_half_semiIdealLowerEdge r₁ r₂ l₁₂⟩, ?_⟩
  · rw [sinh_semiIdealMinDist, ← Real.exp_add]; congr 1; ring
  · rw [sinh_semiIdealMinDist, ← Real.exp_add]; congr 1; ring
  · rintro ⟨a, ρ⟩ ⟨ha, hρ, t₁, t₂, hsum, hr₁, hr₂, htanh⟩
    have hsinh_sq : Real.sinh ρ ^ 2 = Real.exp ((r₁ + r₂ - l₁₂) / 2) ^ 2 := by
      have hprod : Real.exp (r₁ + r₂) = Real.sinh ρ ^ 2 * Real.exp l₁₂ := by
        rw [Real.exp_add, hr₁, hr₂, ← hsum, Real.exp_add]; ring
      rw [← Real.exp_natCast_mul, show (2 : ℕ) * ((r₁ + r₂ - l₁₂) / 2) = (r₁ + r₂) - l₁₂ by
        push_cast; ring, Real.exp_sub]
      field_simp [(Real.exp_pos l₁₂).ne']; linarith
    have hρ_eq : ρ = semiIdealMinDist r₁ r₂ l₁₂ := by
      rw [semiIdealMinDist_def, ← (sq_eq_sq₀ (Real.sinh_pos_iff.mpr hρ).le
        (Real.exp_pos _).le).mp hsinh_sq, Real.arsinh_sinh]
    have hc := cosh_eq_one_add_two_div_sinh_sq_of_tanh_half hρ htanh
    rw [hρ_eq, ← cosh_semiIdealLowerEdge_eq_one_add_two_div_sinh_sq r₁ r₂ l₁₂,
      cosh_semiIdealLowerEdge] at hc
    exact Prod.ext (by rw [semiIdealLowerEdge_def, ← hc, Real.arcosh_cosh ha.le]) hρ_eq

/-- **Horocycle-arc formula for a semi-ideal trapezoid**: squared horocycle arc at `A₁` equals
`exp (r₂ - r₁ - l₁₂) + exp (-2 * r₁)`. -/
theorem idealTriangleHorocycleArcSq_fermiIdealLightH2 {a₁ a₂ : ℝ} (hne : a₁ ≠ a₂) (r₁ r₂ : ℝ) :
    idealTriangleHorocycleArcSq (fermiIdealLightH2 a₁ r₁) (fermiIdealLightH2 a₂ r₂)
      (semiIdealRayLightVec (fermiPointH2 a₁ 0) (fermiIdealLightH2 a₁ r₁)) =
      trapezoidHorocycleArcSq r₁ r₂
        (sdistHorosphere (fermiIdealLightH2 a₁ r₁) (fermiIdealLightH2 a₂ r₂)) := by
  have h₁ := fermiIdealLightH2_mem_positiveLightCone a₁ r₁
  have h₂ := fermiIdealLightH2_mem_positiveLightCone a₂ r₂
  have hnc := (areNonConcentric_fermiIdealLightH2_iff a₁ r₁ a₂ r₂).mpr hne
  rw [semiIdealTriangle_horocycleArcSq_eq _ h₁ h₂ hnc,
    sdistPointHorosphere_fermiPointH2_zero_fermiIdealLightH2 a₁ a₂ r₂,
    sdistPointHorosphere_fermiPointH2_zero_fermiIdealLightH2 a₁ a₁ r₁]
  simp only [sub_self, Real.cosh_zero, Real.log_one, add_zero]
  set l₁₂ : ℝ := sdistHorosphere (fermiIdealLightH2 a₁ r₁) (fermiIdealLightH2 a₂ r₂)
  have hcosh : Real.cosh (a₁ - a₂) = 1 + 2 * Real.exp (l₁₂ - r₁ - r₂) := by
    have hpair := lorentzForm_eq_neg_two_mul_exp_sdistHorosphere h₁ h₂ hnc
    rw [lorentzForm_fermiIdealLightH2] at hpair
    rw [show l₁₂ - r₁ - r₂ = l₁₂ - (r₁ + r₂) by ring, Real.exp_sub]
    field_simp [(Real.exp_pos (r₁ + r₂)).ne']; linarith
  rw [show r₂ + Real.log (Real.cosh (a₁ - a₂)) - r₁ - l₁₂ =
      (r₂ - r₁ - l₁₂) + Real.log (Real.cosh (a₁ - a₂)) by ring, Real.exp_add,
    Real.exp_log (Real.cosh_pos _), hcosh, trapezoidHorocycleArcSq_def, mul_add, mul_one,
    mul_left_comm, ← Real.exp_add, show (r₂ - r₁ - l₁₂) + (l₁₂ - r₁ - r₂) = -2 * r₁ by ring]
  ring

/-- A **semi-ideal ultraparallel hyperbolic trapezoid** determined up to isometry by
`(r₁, r₂, l₁₂)`. -/
@[ext]
structure SemiIdealTrapezoid where
  /-- Signed distance from the first ideal vertex's canonical horocycle to the baseline. -/
  r₁ : ℝ
  /-- Signed distance from the second ideal vertex's canonical horocycle to the baseline. -/
  r₂ : ℝ
  /-- Signed horocycle-to-horocycle distance along the upper geodesic edge. -/
  l₁₂ : ℝ

namespace SemiIdealTrapezoid
/-- Lower edge length `a₁₂` of `T`. -/
noncomputable def lowerEdge (T : SemiIdealTrapezoid) : ℝ := semiIdealLowerEdge T.r₁ T.r₂ T.l₁₂

/-- Minimum distance `ρ₁₂` from the upper geodesic of `T` to its baseline. -/
noncomputable def minDist (T : SemiIdealTrapezoid) : ℝ := semiIdealMinDist T.r₁ T.r₂ T.l₁₂

/-- Squared horocycle arc length at the first ideal vertex of `T`. -/
noncomputable def horocycleArcSq (T : SemiIdealTrapezoid) : ℝ :=
  trapezoidHorocycleArcSq T.r₁ T.r₂ T.l₁₂

/-- Horocycle arc length at the first ideal vertex of `T`. -/
noncomputable def horocycleArc (T : SemiIdealTrapezoid) : ℝ :=
  trapezoidHorocycleArc T.r₁ T.r₂ T.l₁₂

/-- Canonical realization of the first ideal vertex in `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def upperIdeal₁ (T : SemiIdealTrapezoid) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  fermiIdealLightH2 0 T.r₁

/-- Canonical realization of the second ideal vertex in `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def upperIdeal₂ (T : SemiIdealTrapezoid) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  fermiIdealLightH2 T.lowerEdge T.r₂

/-- Canonical first lower vertex (baseline foot of `T.upperIdeal₁`). -/
noncomputable def lowerFoot₁ (_T : SemiIdealTrapezoid) : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  fermiPointH2 0 0

/-- Canonical second lower vertex (baseline foot of `T.upperIdeal₂`). -/
noncomputable def lowerFoot₂ (T : SemiIdealTrapezoid) : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  fermiPointH2 T.lowerEdge 0

lemma lowerEdge_def (T : SemiIdealTrapezoid) :
    T.lowerEdge = semiIdealLowerEdge T.r₁ T.r₂ T.l₁₂ := by rfl

lemma minDist_def (T : SemiIdealTrapezoid) : T.minDist = semiIdealMinDist T.r₁ T.r₂ T.l₁₂ := by rfl

lemma horocycleArcSq_def (T : SemiIdealTrapezoid) :
    T.horocycleArcSq = trapezoidHorocycleArcSq T.r₁ T.r₂ T.l₁₂ := by rfl

lemma horocycleArc_def (T : SemiIdealTrapezoid) :
    T.horocycleArc = trapezoidHorocycleArc T.r₁ T.r₂ T.l₁₂ := by rfl

@[simp, grind =] theorem sdistHorosphere_upperIdeals (T : SemiIdealTrapezoid) :
    sdistHorosphere T.upperIdeal₁ T.upperIdeal₂ = T.l₁₂ := by
  rw [upperIdeal₁, upperIdeal₂, lowerEdge_def, sdistHorosphere_def, lorentzForm_fermiIdealLightH2,
    zero_sub, Real.cosh_neg, cosh_semiIdealLowerEdge]
  convert Real.log_exp T.l₁₂ using 2
  rw [show T.l₁₂ - T.r₁ - T.r₂ = T.l₁₂ - (T.r₁ + T.r₂) by ring, Real.exp_sub]
  field_simp [(Real.exp_pos (T.r₁ + T.r₂)).ne']; ring

@[simp, grind =] theorem hyperboloidDist_lowerFeet (T : SemiIdealTrapezoid) :
    hyperboloidDist T.lowerFoot₁ T.lowerFoot₂ = T.lowerEdge := by
  rw [lowerFoot₁, lowerFoot₂, hyperboloidDist_fermiPointH2_zero, zero_sub, abs_neg,
    lowerEdge_def, abs_of_pos (semiIdealLowerEdge_pos T.r₁ T.r₂ T.l₁₂)]

/-- The canonical realization of `T` has squared horocycle arc `T.horocycleArcSq`. -/
theorem idealTriangleHorocycleArcSq_eq (T : SemiIdealTrapezoid) :
    idealTriangleHorocycleArcSq T.upperIdeal₁ T.upperIdeal₂
      (semiIdealRayLightVec T.lowerFoot₁ T.upperIdeal₁) = T.horocycleArcSq := by
  have hne : (0 : ℝ) ≠ T.lowerEdge := (semiIdealLowerEdge_pos T.r₁ T.r₂ T.l₁₂).ne
  have hsd := T.sdistHorosphere_upperIdeals
  rw [upperIdeal₁, upperIdeal₂, lowerFoot₁,
    idealTriangleHorocycleArcSq_fermiIdealLightH2 hne T.r₁ T.r₂]
  rw [upperIdeal₁, upperIdeal₂] at hsd; rw [hsd, horocycleArcSq_def]
end SemiIdealTrapezoid

/-- Exact partial derivative of `trapezoidHorocycleArc` with respect to `r₁`. -/
theorem hasDerivAt_trapezoidHorocycleArc_r₁ (r₁ r₂ l₁₂ : ℝ) :
    HasDerivAt (fun x ↦ trapezoidHorocycleArc x r₂ l₁₂)
      ((-(trapezoidHorocycleArc r₁ r₂ l₁₂) ^ 2 - Real.exp (-2 * r₁)) /
        (2 * trapezoidHorocycleArc r₁ r₂ l₁₂)) r₁ := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ Real.exp (r₂ - x - l₁₂)) (-Real.exp (r₂ - r₁ - l₁₂)) r₁ := by
    have h := hasDerivAt_exp_affine (-1) (r₂ - l₁₂) r₁
    rwa [show (fun t : ℝ ↦ Real.exp (-1 * t + (r₂ - l₁₂))) = fun x ↦ Real.exp (r₂ - x - l₁₂) by
      ext x; congr 1; ring, show -1 * r₁ + (r₂ - l₁₂) = r₂ - r₁ - l₁₂ by ring, neg_one_mul] at h
  have h₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * r₁)) r₁ := by
    have h := hasDerivAt_exp_affine (-2) 0 r₁
    rwa [show (fun t : ℝ ↦ Real.exp (-2 * t + 0)) = fun x ↦ Real.exp (-2 * x) by
      ext x; rw [add_zero], add_zero] at h
  have hsq : HasDerivAt (fun x ↦ trapezoidHorocycleArcSq x r₂ l₁₂)
      (-(trapezoidHorocycleArc r₁ r₂ l₁₂) ^ 2 - Real.exp (-2 * r₁)) r₁ := by
    have hadd := h₁.add h₂
    rwa [show -Real.exp (r₂ - r₁ - l₁₂) + -2 * Real.exp (-2 * r₁) =
        -(trapezoidHorocycleArc r₁ r₂ l₁₂) ^ 2 - Real.exp (-2 * r₁) by
      rw [sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def]; ring] at hadd
  exact hsq.sqrt (trapezoidHorocycleArcSq_pos r₁ r₂ l₁₂).ne'

/-- Exact partial derivative of `trapezoidHorocycleArc` with respect to `r₂`. -/
theorem hasDerivAt_trapezoidHorocycleArc_r₂ (r₁ r₂ l₁₂ : ℝ) :
    HasDerivAt (fun y ↦ trapezoidHorocycleArc r₁ y l₁₂)
      (((trapezoidHorocycleArc r₁ r₂ l₁₂) ^ 2 - Real.exp (-2 * r₁)) /
        (2 * trapezoidHorocycleArc r₁ r₂ l₁₂)) r₂ := by
  have h₁ : HasDerivAt (fun y : ℝ ↦ Real.exp (y - r₁ - l₁₂)) (Real.exp (r₂ - r₁ - l₁₂)) r₂ := by
    have h := hasDerivAt_exp_affine 1 (-r₁ - l₁₂) r₂
    rwa [show (fun t : ℝ ↦ Real.exp (1 * t + (-r₁ - l₁₂))) = fun y ↦ Real.exp (y - r₁ - l₁₂) by
      ext y; congr 1; ring, show 1 * r₂ + (-r₁ - l₁₂) = r₂ - r₁ - l₁₂ by ring, one_mul] at h
  have hsq : HasDerivAt (fun y ↦ trapezoidHorocycleArcSq r₁ y l₁₂)
      ((trapezoidHorocycleArc r₁ r₂ l₁₂) ^ 2 - Real.exp (-2 * r₁)) r₂ := by
    have hadd := h₁.add (hasDerivAt_const r₂ (Real.exp (-2 * r₁)))
    rwa [show Real.exp (r₂ - r₁ - l₁₂) + 0 =
        (trapezoidHorocycleArc r₁ r₂ l₁₂) ^ 2 - Real.exp (-2 * r₁) by
      rw [sq_trapezoidHorocycleArc, trapezoidHorocycleArcSq_def]; ring] at hadd
  exact hsq.sqrt (trapezoidHorocycleArcSq_pos r₁ r₂ l₁₂).ne'

/-- Uniform upper-to-lower decay: large `semiIdealMinDist` forces arbitrarily small lower edge. -/
theorem exists_semiIdealLowerEdge_lt_of_minDist_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r₁ r₂ l₁₂ : ℝ,
      C < semiIdealMinDist r₁ r₂ l₁₂ → semiIdealLowerEdge r₁ r₂ l₁₂ < ε := by
  have hcε := one_lt_cosh_of_pos hε
  refine ⟨Real.arsinh (Real.sqrt (2 / (Real.cosh ε - 1))),
    Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (div_pos two_pos (by linarith))),
    fun r₁ r₂ l₁₂ hC ↦ ?_⟩
  have hsh : Real.sqrt (2 / (Real.cosh ε - 1)) < Real.sinh (semiIdealMinDist r₁ r₂ l₁₂) := by
    rw [← Real.sinh_arsinh (Real.sqrt (2 / (Real.cosh ε - 1)))]; exact Real.sinh_strictMono hC
  have hsh_sq : 2 / (Real.cosh ε - 1) < Real.sinh (semiIdealMinDist r₁ r₂ l₁₂) ^ 2 := by
    rw [← Real.sq_sqrt (div_pos two_pos (by linarith)).le]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _)
      (Real.sinh_pos_iff.mpr (semiIdealMinDist_pos r₁ r₂ l₁₂)).le).mpr hsh
  have hcosh_lt : Real.cosh (semiIdealLowerEdge r₁ r₂ l₁₂) < Real.cosh ε := by
    rw [cosh_semiIdealLowerEdge_eq_one_add_two_div_sinh_sq]
    have hdiv : 2 / Real.sinh (semiIdealMinDist r₁ r₂ l₁₂) ^ 2 < Real.cosh ε - 1 := by
      rw [div_lt_iff₀ (sq_pos_of_pos (Real.sinh_pos_iff.mpr (semiIdealMinDist_pos r₁ r₂ l₁₂)))]
      rw [div_lt_iff₀ (by linarith)] at hsh_sq; linarith
    linarith
  have hlt := Real.cosh_lt_cosh.mp hcosh_lt
  rwa [abs_of_pos (semiIdealLowerEdge_pos r₁ r₂ l₁₂), abs_of_pos hε] at hlt
end Trapezoids

/-! ### Dihedral intersecting-planes right-triangle law of sines in `ℍ³` -/

section DihedralH3
/-- Unit spacelike normal `(0, (0, -sin χ, cos χ))` to a plane `M₁ ⊂ ℍ³` at dihedral angle `χ`. -/
noncomputable def dihedralPlaneNormal (χ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (0, WithLp.toLp 2 ![0, -Real.sin χ, Real.cos χ])

lemma dihedralPlaneNormal_def (χ : ℝ) :
    dihedralPlaneNormal χ = (0, WithLp.toLp 2 ![0, -Real.sin χ, Real.cos χ]) := by rfl

/-- `dihedralPlaneNormal χ` is a unit spacelike normal. -/
theorem isSpacelikeUnit_dihedralPlaneNormal (χ : ℝ) :
    IsSpacelikeUnit (dihedralPlaneNormal χ) := by
  rw [isSpacelikeUnit_iff, dihedralPlaneNormal_def, lorentzForm_fin3]
  have h2 : (![0, -Real.sin χ, Real.cos χ] : Fin 3 → ℝ) 2 = Real.cos χ := rfl
  simp [h2, ← sq, Real.sin_sq_add_cos_sq]

/-- Lorentz pairing between `dihedralPlaneNormal χ` and `unitNormalH2` equals `cos χ`. -/
theorem lorentzForm_dihedralPlaneNormal_unitNormalH2 (χ : ℝ) :
    lorentzForm (dihedralPlaneNormal χ) unitNormalH2 = Real.cos χ := by
  rw [dihedralPlaneNormal_def, lorentzForm_fin3]
  have h2 : (![0, -Real.sin χ, Real.cos χ] : Fin 3 → ℝ) 2 = Real.cos χ := rfl; simp [h2]

/-- Point `(cosh s, (sinh s, 0, 0))` at arc length `s` along `l = M₁ ∩ M₂`. -/
noncomputable def dihedralLineProj (s : ℝ) : hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(Real.cosh s, WithLp.toLp 2 ![Real.sinh s, 0, 0]),
    mem_hyperboloid_fin3 (Real.cosh_pos s) (by linarith [Real.cosh_sq_sub_sinh_sq s])⟩

lemma dihedralLineProj_def (s : ℝ) :
    (dihedralLineProj s : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.cosh s, WithLp.toLp 2 ![Real.sinh s, 0, 0]) := by rfl

/-- Point on `M₁ = hyperboloidGeodesic (dihedralPlaneNormal χ)` at `(s, d_l)`. -/
noncomputable def dihedralPlanePoint (s d_l χ : ℝ) : hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(Real.cosh d_l * Real.cosh s,
      WithLp.toLp 2 ![Real.cosh d_l * Real.sinh s, Real.sinh d_l * Real.cos χ,
        Real.sinh d_l * Real.sin χ]),
    mem_hyperboloid_fin3 (mul_pos (Real.cosh_pos d_l) (Real.cosh_pos s)) (by
      linear_combination Real.cosh d_l ^ 2 * Real.cosh_sq_sub_sinh_sq s -
        Real.sinh d_l ^ 2 * Real.sin_sq_add_cos_sq χ + Real.cosh_sq_sub_sinh_sq d_l)⟩

lemma dihedralPlanePoint_def (s d_l χ : ℝ) :
    (dihedralPlanePoint s d_l χ : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (Real.cosh d_l * Real.cosh s,
        WithLp.toLp 2 ![Real.cosh d_l * Real.sinh s, Real.sinh d_l * Real.cos χ,
          Real.sinh d_l * Real.sin χ]) := by rfl

/-- `dihedralPlanePoint s d_l χ` lies in `hyperboloidGeodesic (dihedralPlaneNormal χ)`. -/
theorem dihedralPlanePoint_mem_dihedralPlaneNormal (s d_l χ : ℝ) :
    dihedralPlanePoint s d_l χ ∈ hyperboloidGeodesic (dihedralPlaneNormal χ) := by
  rw [mem_hyperboloidGeodesic, dihedralPlanePoint_def, dihedralPlaneNormal_def, lorentzForm_fin3]
  have h2a : (![Real.cosh d_l * Real.sinh s, Real.sinh d_l * Real.cos χ,
    Real.sinh d_l * Real.sin χ] : Fin 3 → ℝ) 2 = Real.sinh d_l * Real.sin χ := rfl
  have h2b : (![0, -Real.sin χ, Real.cos χ] : Fin 3 → ℝ) 2 = Real.cos χ := rfl
  simp [h2a, h2b]; ring

@[simp, grind =] theorem hyperboloidDist_dihedralLineProj (s d_l χ : ℝ) :
    hyperboloidDist (dihedralPlanePoint s d_l χ) (dihedralLineProj s) = |d_l| := by
  rw [hyperboloidDist_def, dihedralPlanePoint_def, dihedralLineProj_def, lorentzForm_fin3]
  convert Real.arcosh_cosh (abs_nonneg d_l) using 2
  have h2a : (![Real.cosh d_l * Real.sinh s, Real.sinh d_l * Real.cos χ,
    Real.sinh d_l * Real.sin χ] : Fin 3 → ℝ) 2 = Real.sinh d_l * Real.sin χ := rfl
  have h2b : (![Real.sinh s, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  rw [Real.cosh_abs]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2a, h2b]
  linear_combination Real.cosh d_l * Real.cosh_sq_sub_sinh_sq s

/-- `dihedralLineProj s` minimizes distance along the intersection geodesic `l`. -/
theorem le_hyperboloidDist_dihedralLineProj (s t d_l χ : ℝ) :
    |d_l| ≤ hyperboloidDist (dihedralPlanePoint s d_l χ) (dihedralLineProj t) := by
  have hcosh : Real.cosh |d_l| ≤
      Real.cosh (hyperboloidDist (dihedralPlanePoint s d_l χ) (dihedralLineProj t)) := by
    rw [cosh_hyperboloidDist, dihedralPlanePoint_def, dihedralLineProj_def, lorentzForm_fin3,
      Real.cosh_abs]
    have h2a : (![Real.cosh d_l * Real.sinh s, Real.sinh d_l * Real.cos χ,
      Real.sinh d_l * Real.sin χ] : Fin 3 → ℝ) 2 = Real.sinh d_l * Real.sin χ := rfl
    have h2b : (![Real.sinh t, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2a, h2b, mul_zero, add_zero]
    nlinarith [Real.cosh_pos d_l, Real.cosh_sub s t, Real.one_le_cosh (s - t)]
  rw [← Real.arcosh_cosh (abs_nonneg d_l), ← Real.arcosh_cosh (hyperboloidDist_nonneg _ _)]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr hcosh

/-- **Dihedral right-triangle law of sines**: `sinh dist(x, M₂) = sinh |d_l| * |sin χ|`. -/
theorem sinh_hyperboloidDist_dihedralPlaneProjM2 (s d_l χ : ℝ) :
    Real.sinh (hyperboloidDist (dihedralPlanePoint s d_l χ)
      (geodesicProj isSpacelikeUnit_unitNormalH2 (dihedralPlanePoint s d_l χ))) =
      Real.sinh |d_l| * |Real.sin χ| := by
  rw [sinh_hyperboloidDist_geodesicProj, dihedralPlanePoint_def, lorentzForm_fin3]
  have h2 : (![Real.cosh d_l * Real.sinh s, Real.sinh d_l * Real.cos χ,
    Real.sinh d_l * Real.sin χ] : Fin 3 → ℝ) 2 = Real.sinh d_l * Real.sin χ := rfl
  simp [h2, abs_mul, sinh_abs_eq_abs_sinh]

/-- Strict monotonicity of `dist(x, M₂)` in `d_l` when `0 < sin χ`. -/
theorem hyperboloidDist_dihedralPlaneProjM2_lt {s₁ s₂ d₁ d₂ χ : ℝ}
    (hχ : 0 < Real.sin χ) (hd₁ : 0 ≤ d₁) (hd : d₁ < d₂) :
    hyperboloidDist (dihedralPlanePoint s₁ d₁ χ)
        (geodesicProj isSpacelikeUnit_unitNormalH2 (dihedralPlanePoint s₁ d₁ χ)) <
      hyperboloidDist (dihedralPlanePoint s₂ d₂ χ)
        (geodesicProj isSpacelikeUnit_unitNormalH2 (dihedralPlanePoint s₂ d₂ χ)) := by
  refine Real.sinh_strictMono.lt_iff_lt.mp ?_
  rw [sinh_hyperboloidDist_dihedralPlaneProjM2, sinh_hyperboloidDist_dihedralPlaneProjM2,
    abs_of_nonneg hd₁, abs_of_pos (hd₁.trans_lt hd), abs_of_pos hχ]
  exact mul_lt_mul_of_pos_right (Real.sinh_strictMono hd) hχ
end DihedralH3

/-! ### Small hyperbolic triangle angle-sum lower bound -/

section SmallHyperbolicTriangle
/-- Hyperbolic law-of-cosines vertex cosine `(cosh a * cosh b - cosh c) / (sinh a * sinh b)`. -/
noncomputable def hyperbolicLawCosAngle (a b c : ℝ) : ℝ :=
  (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b)

lemma hyperbolicLawCosAngle_def (a b c : ℝ) :
    hyperbolicLawCosAngle a b c =
      (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := by rfl

/-- Hyperbolic law-of-cosines vertex angle `arccos (hyperbolicLawCosAngle a b c)`. -/
noncomputable def hyperbolicLawAngle (a b c : ℝ) : ℝ := Real.arccos (hyperbolicLawCosAngle a b c)

lemma hyperbolicLawAngle_def (a b c : ℝ) :
    hyperbolicLawAngle a b c = Real.arccos (hyperbolicLawCosAngle a b c) := by rfl

/-- Bridge from intrinsic `hyperboloidCosAngle` to `hyperbolicLawCosAngle`. -/
theorem hyperboloidCosAngle_eq_hyperbolicLawCosAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q r : hyperboloid E) :
    hyperboloidCosAngle p q r =
      hyperbolicLawCosAngle (hyperboloidDist p q) (hyperboloidDist p r) (hyperboloidDist q r) := by
  rw [hyperboloidCosAngle_eq_cosh, hyperbolicLawCosAngle_def]

/-- Bridge from intrinsic `hyperboloidAngle` to `hyperbolicLawAngle`. -/
theorem hyperboloidAngle_eq_hyperbolicLawAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q r : hyperboloid E) :
    hyperboloidAngle p q r =
      hyperbolicLawAngle (hyperboloidDist p q) (hyperboloidDist p r) (hyperboloidDist q r) := by
  rw [hyperboloidAngle_def, hyperbolicLawAngle_def, hyperboloidCosAngle_eq_hyperbolicLawCosAngle]

private lemma cosh_sub_cosh_eq_two_mul_sinh_mul_sinh (x y : ℝ) :
    Real.cosh x - Real.cosh y = 2 * Real.sinh ((x + y) / 2) * Real.sinh ((x - y) / 2) := by
  have h1 := Real.cosh_add ((x + y) / 2) ((x - y) / 2)
  have h2 := Real.cosh_sub ((x + y) / 2) ((x - y) / 2)
  rw [show (x + y) / 2 + (x - y) / 2 = x by ring] at h1
  rw [show (x + y) / 2 - (x - y) / 2 = y by ring] at h2; linarith

private lemma sinh_sum_sub_three_eq_four_mul_sinh (a b c : ℝ) :
    Real.sinh ((a + b + c) / 2) - Real.sinh ((a + b - c) / 2) - Real.sinh ((a - b + c) / 2) -
      Real.sinh ((-a + b + c) / 2) =
      4 * Real.sinh (a / 2) * Real.sinh (b / 2) * Real.sinh (c / 2) := by
  have sub_sh : ∀ u v : ℝ, Real.sinh (u + v) - Real.sinh (u - v) = 2 * Real.cosh u * Real.sinh v :=
    fun u v ↦ by linarith [Real.sinh_add u v, Real.sinh_sub u v]
  have hdiff₁ := sub_sh ((a + b) / 2) (c / 2); have hdiff₂ := sub_sh ((b - a) / 2) (c / 2)
  rw [show (a + b) / 2 + c / 2 = (a + b + c) / 2 by ring,
    show (a + b) / 2 - c / 2 = (a + b - c) / 2 by ring] at hdiff₁
  rw [show (b - a) / 2 + c / 2 = (-a + b + c) / 2 by ring,
    show (b - a) / 2 - c / 2 = -((a - b + c) / 2) by ring, Real.sinh_neg, sub_neg_eq_add] at hdiff₂
  have hcosh := cosh_sub_cosh_eq_two_mul_sinh_mul_sinh ((a + b) / 2) ((b - a) / 2)
  rw [show ((a + b) / 2 + (b - a) / 2) / 2 = b / 2 by ring,
    show ((a + b) / 2 - (b - a) / 2) / 2 = a / 2 by ring] at hcosh
  linear_combination hdiff₁ - hdiff₂ + 2 * Real.sinh (c / 2) * hcosh

private lemma half_hyperbolicLawAngle_sin_cos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    let s := (a + b + c) / 2
    hyperbolicLawAngle b c a ∈ Ioo 0 Real.pi ∧
      Real.sin (hyperbolicLawAngle b c a / 2) =
        Real.sqrt (Real.sinh (s - b) * Real.sinh (s - c) / (Real.sinh b * Real.sinh c)) ∧
      Real.cos (hyperbolicLawAngle b c a / 2) =
        Real.sqrt (Real.sinh s * Real.sinh (s - a) / (Real.sinh b * Real.sinh c)) := by
  intro s
  have hden := mul_pos (Real.sinh_pos_iff.mpr hb) (Real.sinh_pos_iff.mpr hc)
  have hsub : 1 - hyperbolicLawCosAngle b c a =
      2 * (Real.sinh (s - b) * Real.sinh (s - c) / (Real.sinh b * Real.sinh c)) := by
    rw [hyperbolicLawCosAngle_def, one_sub_div hden.ne',
      show Real.sinh b * Real.sinh c - (Real.cosh b * Real.cosh c - Real.cosh a) =
        Real.cosh a - Real.cosh (b - c) by rw [Real.cosh_sub]; ring,
      cosh_sub_cosh_eq_two_mul_sinh_mul_sinh a (b - c),
      show (a + (b - c)) / 2 = s - c by dsimp only [s]; ring,
      show (a - (b - c)) / 2 = s - b by dsimp only [s]; ring]; ring
  have hadd : 1 + hyperbolicLawCosAngle b c a =
      2 * (Real.sinh s * Real.sinh (s - a) / (Real.sinh b * Real.sinh c)) := by
    rw [hyperbolicLawCosAngle_def, one_add_div hden.ne',
      show Real.sinh b * Real.sinh c + (Real.cosh b * Real.cosh c - Real.cosh a) =
        Real.cosh (b + c) - Real.cosh a by rw [Real.cosh_add]; ring,
      cosh_sub_cosh_eq_two_mul_sinh_mul_sinh (b + c) a,
      show (b + c + a) / 2 = s by dsimp only [s]; ring,
      show (b + c - a) / 2 = s - a by dsimp only [s]; ring]; ring
  have hs_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hsa_pos : 0 < Real.sinh (s - a) := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hsb_pos : 0 < Real.sinh (s - b) := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hsc_pos : 0 < Real.sinh (s - c) := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hcos_mem : hyperbolicLawCosAngle b c a ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos (mul_pos hs_pos hsa_pos) hden],
      by linarith [div_pos (mul_pos hsb_pos hsc_pos) hden]⟩
  have hα_mem : hyperbolicLawAngle b c a ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hcos_mem.2, Real.arccos_lt_pi.mpr hcos_mem.1⟩
  have hcos_eq := Real.cos_arccos hcos_mem.1.le hcos_mem.2.le
  rw [← hyperbolicLawAngle_def] at hcos_eq
  have hh_mem : hyperbolicLawAngle b c a / 2 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
  have h2cos := Real.cos_two_mul (hyperbolicLawAngle b c a / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, hcos_eq] at h2cos
  have h2sin : Real.sin (hyperbolicLawAngle b c a / 2) ^ 2 =
      Real.sinh (s - b) * Real.sinh (s - c) / (Real.sinh b * Real.sinh c) := by
    linarith [Real.sin_sq_add_cos_sq (hyperbolicLawAngle b c a / 2)]
  have h2cos' : Real.cos (hyperbolicLawAngle b c a / 2) ^ 2 =
      Real.sinh s * Real.sinh (s - a) / (Real.sinh b * Real.sinh c) := by linarith
  exact ⟨hα_mem, (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hh_mem.1
      (hh_mem.2.trans (half_lt_self Real.pi_pos))).le (Real.sqrt_nonneg _)).mp
      (by rw [h2sin, Real.sq_sqrt (by positivity)]),
    (sq_eq_sq₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hh_mem.1, Real.pi_pos], hh_mem.2⟩).le
      (Real.sqrt_nonneg _)).mp (by rw [h2cos', Real.sq_sqrt (by positivity)])⟩

/-- **Cagnoli's formula** for the half-defect `sin ((π - α - β - γ) / 2)` of a hyperbolic triangle
with strictly positive side lengths `a, b, c` satisfying the strict triangle inequalities. -/
theorem sin_half_hyperbolicLawAngle_defect {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    let s := (a + b + c) / 2
    Real.sin ((Real.pi - hyperbolicLawAngle b c a - hyperbolicLawAngle c a b -
        hyperbolicLawAngle a b c) / 2) =
      Real.sqrt (Real.sinh s * Real.sinh (s - a) * Real.sinh (s - b) * Real.sinh (s - c)) /
        (2 * Real.cosh (a / 2) * Real.cosh (b / 2) * Real.cosh (c / 2)) := by
  intro s
  obtain ⟨_, hsinA, hcosA⟩ := half_hyperbolicLawAngle_sin_cos ha hb hc hab hbc hca
  obtain ⟨_, hsinB, hcosB⟩ := half_hyperbolicLawAngle_sin_cos hb hc ha hbc hca hab
  obtain ⟨_, hsinC, hcosC⟩ := half_hyperbolicLawAngle_sin_cos hc ha hb hca hab hbc
  have hsA : (a + b + c) / 2 = s := rfl
  have hsB : (b + c + a) / 2 = s := by dsimp only [s]; ring
  have hsC : (c + a + b) / 2 = s := by dsimp only [s]; ring
  simp only [hsA] at hsinA hcosA; simp only [hsB] at hsinB hcosB; simp only [hsC] at hsinC hcosC
  have hs_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hsa : 0 < Real.sinh (s - a) := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hsb : 0 < Real.sinh (s - b) := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hsc : 0 < Real.sinh (s - c) := Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)
  have hshA := Real.sinh_pos_iff.mpr ha; have hshB := Real.sinh_pos_iff.mpr hb
  have hshC := Real.sinh_pos_iff.mpr hc
  set Δ := Real.sqrt (Real.sinh s * Real.sinh (s - a) * Real.sinh (s - b) * Real.sinh (s - c))
  have sqrt3 : ∀ (x y z w : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
      x * y * z = (w * Δ) ^ 2 / (Real.sinh a * Real.sinh b * Real.sinh c) ^ 2 →
      Real.sqrt x * Real.sqrt y * Real.sqrt z =
        w * Δ / (Real.sinh a * Real.sinh b * Real.sinh c) := by
    intro x y z w hx hy hz hw heq
    rw [← Real.sqrt_mul hx, ← Real.sqrt_mul (mul_nonneg hx hy)]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hw (Real.sqrt_nonneg _))
      (by positivity))).mp (by rw [Real.sq_sqrt (by positivity), div_pow, heq])
  have hCCC : Real.cos (hyperbolicLawAngle b c a / 2) * Real.cos (hyperbolicLawAngle c a b / 2) *
      Real.cos (hyperbolicLawAngle a b c / 2) =
      Real.sinh s * Δ / (Real.sinh a * Real.sinh b * Real.sinh c) := by
    rw [hcosA, hcosB, hcosC]
    exact sqrt3 _ _ _ _ (by positivity) (by positivity) (by positivity) hs_pos.le
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hshA.ne', hshB.ne', hshC.ne'])
  have hSSC : Real.sin (hyperbolicLawAngle b c a / 2) * Real.sin (hyperbolicLawAngle c a b / 2) *
      Real.cos (hyperbolicLawAngle a b c / 2) =
      Real.sinh (s - c) * Δ / (Real.sinh a * Real.sinh b * Real.sinh c) := by
    rw [hsinA, hsinB, hcosC]
    exact sqrt3 _ _ _ _ (by positivity) (by positivity) (by positivity) hsc.le
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hshA.ne', hshB.ne', hshC.ne'])
  have hSCS : Real.sin (hyperbolicLawAngle b c a / 2) * Real.cos (hyperbolicLawAngle c a b / 2) *
      Real.sin (hyperbolicLawAngle a b c / 2) =
      Real.sinh (s - b) * Δ / (Real.sinh a * Real.sinh b * Real.sinh c) := by
    rw [hsinA, hcosB, hsinC]
    exact sqrt3 _ _ _ _ (by positivity) (by positivity) (by positivity) hsb.le
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hshA.ne', hshB.ne', hshC.ne'])
  have hCSS : Real.cos (hyperbolicLawAngle b c a / 2) * Real.sin (hyperbolicLawAngle c a b / 2) *
      Real.sin (hyperbolicLawAngle a b c / 2) =
      Real.sinh (s - a) * Δ / (Real.sinh a * Real.sinh b * Real.sinh c) := by
    rw [hcosA, hsinB, hsinC]
    exact sqrt3 _ _ _ _ (by positivity) (by positivity) (by positivity) hsa.le
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hshA.ne', hshB.ne', hshC.ne'])
  rw [show (Real.pi - hyperbolicLawAngle b c a - hyperbolicLawAngle c a b -
      hyperbolicLawAngle a b c) / 2 = Real.pi / 2 -
      ((hyperbolicLawAngle b c a / 2 + hyperbolicLawAngle c a b / 2) +
        hyperbolicLawAngle a b c / 2) by ring,
    Real.sin_pi_div_two_sub, Real.cos_add, Real.cos_add, Real.sin_add, sub_mul, add_mul,
    hCCC, hSSC, hSCS, hCSS]
  have hnum := sinh_sum_sub_three_eq_four_mul_sinh a b c
  rw [hsA, show (a + b - c) / 2 = s - c by dsimp only [s]; ring,
    show (a - b + c) / 2 = s - b by dsimp only [s]; ring,
    show (-a + b + c) / 2 = s - a by dsimp only [s]; ring] at hnum
  have hsh2 : ∀ x : ℝ, Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := fun x ↦ by
    have h := Real.sinh_two_mul (x / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hne := (mul_pos (mul_pos (Real.sinh_pos_iff.mpr (half_pos ha))
    (Real.sinh_pos_iff.mpr (half_pos hb))) (Real.sinh_pos_iff.mpr (half_pos hc))).ne'
  rw [hsh2 a, hsh2 b, hsh2 c]; field_simp [hne, (by positivity :
    Real.cosh (a / 2) * Real.cosh (b / 2) * Real.cosh (c / 2) ≠ 0)]
  linear_combination Δ * hnum

/-- **Strict angle-sum defect**: the interior angle sum of any nondegenerate hyperbolic triangle
is strictly less than `π`. -/
theorem hyperbolicLawAngle_sum_lt_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    hyperbolicLawAngle b c a + hyperbolicLawAngle c a b + hyperbolicLawAngle a b c < Real.pi := by
  have hsin := sin_half_hyperbolicLawAngle_defect ha hb hc hab hbc hca; dsimp only at hsin
  set s := (a + b + c) / 2
  have hs : 0 < Real.sinh s * Real.sinh (s - a) * Real.sinh (s - b) * Real.sinh (s - c) :=
    mul_pos (mul_pos (mul_pos (Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith))
      (Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)))
      (Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith)))
      (Real.sinh_pos_iff.mpr (by dsimp only [s]; linarith))
  have hpos : 0 < Real.sin ((Real.pi - hyperbolicLawAngle b c a - hyperbolicLawAngle c a b -
      hyperbolicLawAngle a b c) / 2) := by
    rw [hsin]; exact div_pos (Real.sqrt_pos.mpr hs) (by positivity)
  have hA := (half_hyperbolicLawAngle_sin_cos ha hb hc hab hbc hca).1
  have hB := (half_hyperbolicLawAngle_sin_cos hb hc ha hbc hca hab).1
  have hC := (half_hyperbolicLawAngle_sin_cos hc ha hb hca hab hbc).1
  by_contra hle; push Not at hle
  have hnonpos : Real.sin ((Real.pi - hyperbolicLawAngle b c a - hyperbolicLawAngle c a b -
      hyperbolicLawAngle a b c) / 2) ≤ 0 := by
    rw [← neg_neg ((Real.pi - hyperbolicLawAngle b c a - hyperbolicLawAngle c a b -
        hyperbolicLawAngle a b c) / 2), Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [hA.2, hB.2, hC.2]))
  linarith

/-- Explicit upper bound `π - (α + β + γ) ≤ (π / 2) * sinh (3 * δ / 2) ^ 2` for any hyperbolic
triangle whose sides are bounded by `δ`. -/
theorem pi_sub_hyperbolicLawAngle_sum_le {a b c δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) (haδ : a ≤ δ) (hbδ : b ≤ δ)
    (hcδ : c ≤ δ) :
    Real.pi - (hyperbolicLawAngle b c a + hyperbolicLawAngle c a b + hyperbolicLawAngle a b c) ≤
      (Real.pi / 2) * Real.sinh (3 * δ / 2) ^ 2 := by
  set θ := (Real.pi - hyperbolicLawAngle b c a - hyperbolicLawAngle c a b -
    hyperbolicLawAngle a b c) / 2
  have hlt := hyperbolicLawAngle_sum_lt_pi ha hb hc hab hbc hca
  have hA := (half_hyperbolicLawAngle_sin_cos ha hb hc hab hbc hca).1
  have hB := (half_hyperbolicLawAngle_sin_cos hb hc ha hbc hca hab).1
  have hC := (half_hyperbolicLawAngle_sin_cos hc ha hb hca hab hbc).1
  have hsin_lb := Real.mul_le_sin (by dsimp only [θ]; linarith : 0 ≤ θ)
    (by dsimp only [θ]; linarith [hA.1, hB.1, hC.1] : θ ≤ Real.pi / 2)
  set s := (a + b + c) / 2
  have hsh : ∀ {x : ℝ}, x ≤ 3 * δ / 2 → Real.sinh x ≤ Real.sinh (3 * δ / 2) :=
    fun hx ↦ Real.sinh_le_sinh.mpr hx
  have hsa0 : 0 ≤ Real.sinh (s - a) := Real.sinh_nonneg_iff.mpr (by dsimp only [s]; linarith)
  have hsb0 : 0 ≤ Real.sinh (s - b) := Real.sinh_nonneg_iff.mpr (by dsimp only [s]; linarith)
  have hsc0 : 0 ≤ Real.sinh (s - c) := Real.sinh_nonneg_iff.mpr (by dsimp only [s]; linarith)
  have h30 : 0 ≤ Real.sinh (3 * δ / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have h1 : Real.sinh s * Real.sinh (s - a) ≤ Real.sinh (3 * δ / 2) ^ 2 := by
    rw [sq]; exact mul_le_mul (hsh (by dsimp only [s]; linarith))
      (hsh (by dsimp only [s]; linarith)) hsa0 h30
  have h2 : Real.sinh (s - b) * Real.sinh (s - c) ≤ Real.sinh (3 * δ / 2) ^ 2 := by
    rw [sq]; exact mul_le_mul (hsh (by dsimp only [s]; linarith))
      (hsh (by dsimp only [s]; linarith)) hsc0 h30
  have hprod_le : Real.sinh s * Real.sinh (s - a) * Real.sinh (s - b) * Real.sinh (s - c) ≤
      (Real.sinh (3 * δ / 2) ^ 2) ^ 2 := by
    rw [sq, mul_assoc (Real.sinh s * Real.sinh (s - a))]
    exact mul_le_mul h1 h2 (mul_nonneg hsb0 hsc0) (sq_nonneg _)
  have hsqrt_le : Real.sqrt (Real.sinh s * Real.sinh (s - a) * Real.sinh (s - b) *
      Real.sinh (s - c)) ≤ Real.sinh (3 * δ / 2) ^ 2 := by
    simpa [Real.sqrt_sq (sq_nonneg _)] using Real.sqrt_le_sqrt hprod_le
  have hden_ge : 2 ≤ 2 * Real.cosh (a / 2) * Real.cosh (b / 2) * Real.cosh (c / 2) := by
    nlinarith [Real.one_le_cosh (a / 2), Real.one_le_cosh (b / 2), Real.one_le_cosh (c / 2),
      mul_le_mul (Real.one_le_cosh (a / 2)) (Real.one_le_cosh (b / 2)) zero_le_one
        (Real.cosh_pos _).le]
  have hsin_ub : Real.sin θ ≤ Real.sinh (3 * δ / 2) ^ 2 / 2 := by
    dsimp only [θ]; rw [sin_half_hyperbolicLawAngle_defect ha hb hc hab hbc hca]
    exact (div_le_div_of_nonneg_right hsqrt_le (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) two_pos hden_ge)
  have hmul := mul_le_mul_of_nonneg_right (hsin_lb.trans hsin_ub) Real.pi_pos.le
  rw [show 2 / Real.pi * θ * Real.pi = 2 * θ by field_simp [Real.pi_pos.ne']] at hmul
  have h2θ : Real.pi - (hyperbolicLawAngle b c a + hyperbolicLawAngle c a b +
      hyperbolicLawAngle a b c) = 2 * θ := by dsimp only [θ]; ring
  linarith

/-- **Uniform small hyperbolic triangle angle-sum bound**: for every `ν > 0`, there exists `δ > 0`
such that every nondegenerate hyperbolic triangle with sides `< δ` has angle sum `> π - ν`. -/
theorem exists_delta_hyperbolicTriangle_angle_sum_gt_pi_sub {ν : ℝ} (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b c : ℝ,
      0 < a → 0 < b → 0 < c → c < a + b → a < b + c → b < c + a → a < δ → b < δ → c < δ →
      Real.pi - ν <
        hyperbolicLawAngle b c a + hyperbolicLawAngle c a b + hyperbolicLawAngle a b c := by
  set t := Real.arsinh (Real.sqrt (ν / Real.pi))
  have ht : 0 < t := Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (div_pos hν Real.pi_pos))
  refine ⟨2 * t / 3, by positivity, fun a b c ha hb hc hab hbc hca haδ hbδ hcδ ↦ ?_⟩
  have hmax : max a (max b c) < 2 * t / 3 := max_lt haδ (max_lt hbδ hcδ)
  have hdef := pi_sub_hyperbolicLawAngle_sum_le ha hb hc hab hbc hca
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have hsh_lt : Real.sinh (3 * max a (max b c) / 2) ^ 2 < ν / Real.pi := by
    have h1 : Real.sinh (3 * max a (max b c) / 2) < Real.sqrt (ν / Real.pi) := by
      simpa [t, Real.sinh_arsinh] using Real.sinh_strictMono (by linarith :
        3 * max a (max b c) / 2 < t)
    have hpos : 0 < Real.sinh (3 * max a (max b c) / 2) :=
      Real.sinh_pos_iff.mpr (by linarith [le_max_left a (max b c)])
    simpa [Real.sq_sqrt (div_pos hν Real.pi_pos).le] using
      (sq_lt_sq₀ hpos.le (Real.sqrt_nonneg _)).mpr h1
  have hprod : (Real.pi / 2) * Real.sinh (3 * max a (max b c) / 2) ^ 2 < ν / 2 := by
    have h := mul_lt_mul_of_pos_left hsh_lt (half_pos Real.pi_pos)
    rwa [show Real.pi / 2 * (ν / Real.pi) = ν / 2 by field_simp [Real.pi_pos.ne']] at h
  linarith
end SmallHyperbolicTriangle


/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- `SemiIdealTrapezoid` admits distinct parameter configurations. -/
instance instNontrivialSemiIdealTrapezoid : Nontrivial SemiIdealTrapezoid :=
  ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, fun h ↦ zero_ne_one (congrArg SemiIdealTrapezoid.r₁ h)⟩

/-- Concrete non-vacuity witness for `SemiIdealTrapezoid` at `(r₁, r₂, l₁₂) = (0, 0, 0)`. -/
theorem exists_semiIdealTrapezoid_witness :
    ∃ T : SemiIdealTrapezoid, 0 < T.lowerEdge ∧ 0 < T.minDist ∧
      Real.cosh T.lowerEdge = 3 ∧ T.horocycleArcSq = 2 ∧
      sdistHorosphere T.upperIdeal₁ T.upperIdeal₂ = 0 := by
  refine ⟨⟨0, 0, 0⟩, semiIdealLowerEdge_pos 0 0 0, semiIdealMinDist_pos 0 0 0, ?_, ?_,
    SemiIdealTrapezoid.sdistHorosphere_upperIdeals _⟩
  · rw [SemiIdealTrapezoid.lowerEdge_def, cosh_semiIdealLowerEdge]; norm_num
  · rw [SemiIdealTrapezoid.horocycleArcSq_def, trapezoidHorocycleArcSq_def]; norm_num

/-- Concrete non-vacuity witness for strict monotonicity of intersecting-plane distances in `ℍ³`. -/
theorem exists_dihedralPlanePoint_strictMono_witness :
    ∃ χ d₁ d₂ : ℝ, 0 < Real.sin χ ∧ 0 ≤ d₁ ∧ d₁ < d₂ ∧
      hyperboloidDist (dihedralPlanePoint 0 d₁ χ)
          (geodesicProj isSpacelikeUnit_unitNormalH2 (dihedralPlanePoint 0 d₁ χ)) <
        hyperboloidDist (dihedralPlanePoint 0 d₂ χ)
          (geodesicProj isSpacelikeUnit_unitNormalH2 (dihedralPlanePoint 0 d₂ χ)) :=
  ⟨Real.pi / 2, 1, 2, by simp, zero_le_one, one_lt_two,
    hyperboloidDist_dihedralPlaneProjM2_lt (by simp) zero_le_one one_lt_two⟩

/-- Concrete non-vacuity witness of an equilateral hyperbolic triangle in `ℍ²` with angle sum
strictly in `(π - 1/2, π)`. -/
theorem exists_smallHyperbolicTriangle_witness :
    ∃ p q r : hyperboloid (EuclideanSpace ℝ (Fin 2)),
      p ≠ q ∧ q ≠ r ∧ r ≠ p ∧
      Real.pi - 1 / 2 <
        hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q ∧
      hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q < Real.pi := by
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_delta_hyperbolicTriangle_angle_sum_gt_pi_sub (show (0 : ℝ) < 1 / 2 by norm_num)
  set a := min (δ / 2) 1
  have ha : 0 < a := lt_min (half_pos hδ) zero_lt_one
  have haδ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc : 1 < Real.cosh a / Real.cosh (a / 2) := by
    rw [one_lt_div (Real.cosh_pos _)]
    exact Real.cosh_lt_cosh.mpr (by rw [abs_of_pos (half_pos ha), abs_of_pos ha]; linarith)
  set r₀ := Real.arcosh (Real.cosh a / Real.cosh (a / 2))
  set p := fermiPointH2 (-a / 2) 0; set q := fermiPointH2 (a / 2) 0; set r := fermiPointH2 0 r₀
  have hpq : hyperboloidDist p q = a := by
    rw [hyperboloidDist_fermiPointH2_zero, show -a / 2 - a / 2 = -a by ring, abs_neg, abs_of_pos ha]
  have hpr : hyperboloidDist p r = a := by
    have hcc : Real.cosh (hyperboloidDist p r) = Real.cosh a := by
      rw [cosh_hyperboloidDist_fermiPointH2, show -a / 2 - 0 = -(a / 2) by ring, Real.cosh_neg,
        Real.cosh_zero, Real.sinh_zero, zero_mul, sub_zero, one_mul, Real.cosh_arcosh hc.le,
        div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    have h := congrArg Real.arcosh hcc
    rwa [Real.arcosh_cosh (hyperboloidDist_nonneg _ _), Real.arcosh_cosh ha.le] at h
  have hqr : hyperboloidDist q r = a := by
    have hcc : Real.cosh (hyperboloidDist q r) = Real.cosh a := by
      rw [cosh_hyperboloidDist_fermiPointH2, sub_zero, Real.cosh_zero, Real.sinh_zero, zero_mul,
        sub_zero, one_mul, Real.cosh_arcosh hc.le, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    have h := congrArg Real.arcosh hcc
    rwa [Real.arcosh_cosh (hyperboloidDist_nonneg _ _), Real.arcosh_cosh ha.le] at h
  refine ⟨p, q, r, fun h ↦ ha.ne (by simpa [h] using hpq), fun h ↦ ha.ne (by simpa [h] using hqr),
    fun h ↦ ha.ne (by simpa [h, hyperboloidDist_comm] using hpr), ?_, ?_⟩
  · rw [hyperboloidAngle_eq_hyperbolicLawAngle, hyperboloidAngle_eq_hyperbolicLawAngle,
      hyperboloidAngle_eq_hyperbolicLawAngle, hpq, hpr, hqr, hyperboloidDist_comm q p,
      hyperboloidDist_comm r p, hyperboloidDist_comm r q, hpq, hpr, hqr]
    exact hbound a a a ha ha ha (by linarith) (by linarith) (by linarith) haδ haδ haδ
  · rw [hyperboloidAngle_eq_hyperbolicLawAngle, hyperboloidAngle_eq_hyperbolicLawAngle,
      hyperboloidAngle_eq_hyperbolicLawAngle, hpq, hpr, hqr, hyperboloidDist_comm q p,
      hyperboloidDist_comm r p, hyperboloidDist_comm r q, hpq, hpr, hqr]
    exact hyperbolicLawAngle_sum_lt_pi ha ha ha (by linarith) (by linarith) (by linarith)

end Witnesses

end TauCeti.Hyperboloid
