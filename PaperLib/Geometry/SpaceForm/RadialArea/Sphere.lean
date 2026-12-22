module

public import PaperLib.Geometry.SpaceForm.LambdaBall
public import PaperLib.Geometry.SpaceForm.RadialArea.Conformal
public import PaperLib.Geometry.SpaceForm.RadialCalculus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Radial Parametrization, Volume, Surface Area, and Angle Comparison

Northern gnomonic coordinates, exact spherical radial volume and surface area formulas, and
the spherical radial angle comparison theorem for geodesically convex bodies in
`SpaceForm.SphereSpace n c` ($c > 0$, $n \ge 2$).

## Main declarations

* **Northern gnomonic chart**: `SpaceForm.sphereGnomonicNorth`,
  `SpaceForm.sphereGnomonicNorth_def`, `SpaceForm.sphereGnomonicNorthInv`,
  `SpaceForm.coe_sphereGnomonicNorthInv`, `SpaceForm.sphereGnomonicNorth_northPole`,
  `SpaceForm.sphereGnomonicNorthInv_zero`, `SpaceForm.sphereGnomonicNorth_inv`,
  `SpaceForm.sphereGnomonicNorthInv_gnomonic`,
  `SpaceForm.sphereGnomonicNorth_sphereNorthExp`, `SpaceForm.dist_northPole_sphereNorthExp`,
  `SpaceForm.isCompact_convex_zero_mem_interior_sphereGnomonicNorth`.
* **Spherical radial function & angle cosine**: `SpaceForm.sphereRadialFun`,
  `SpaceForm.sphereRadialFun_def`, `SpaceForm.sphereRadialFun_pos_and_lt`,
  `SpaceForm.sphereNorthExp_mem_iff_le_sphereRadialFun`, `SpaceForm.sphereRadialCosAngle`,
  `SpaceForm.sphereRadialCosAngle_def`, `SpaceForm.sphereRadialCosAngle_of_differentiableAt`,
  `SpaceForm.sphereRadialCosAngle_pos_and_le_one`.
* **Exact spherical radial volume & surface area formulas**:
  `SpaceForm.euclideanHausdorffMeasure_sphere_eq_integral_radial`,
  `SpaceForm.euclideanHausdorffMeasure_frontier_sphere_eq_integral_radial`.
* **Spherical radial angle comparison**: `SpaceForm.sphereRadialCosAngle_ge_cosPhi`.
* **Non-vacuity witnesses**: `SpaceForm.sphereRadialCosAngle_closedBall_fin_two`,
  `SpaceForm.euclideanHausdorffMeasure_frontier_sphere_closedBall_fin_two`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Private Ambient Coordinate Helpers -/

private lemma ne_zero_of_mem_unit_sphere {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
  fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma norm_smul_unit {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖a • (u : EuclideanSpace ℝ (Fin n))‖ = a := by
  rw [norm_smul, Real.norm_of_nonneg ha, norm_eq_of_mem_sphere u, mul_one]

private def embedFirst (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearMap :=
    { toFun := sphereEquatorialLift
      map_add' := fun _ _ ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def]
      map_smul' := fun _ _ ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def] }
  norm_map' := norm_sphereEquatorialLift

private def projFirst (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

private lemma lift_smul {n : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    sphereEquatorialLift (a • y) = a • sphereEquatorialLift y := (embedFirst n).map_smul a y

private lemma lift_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sphereEquatorialLift (x + y) = sphereEquatorialLift x + sphereEquatorialLift y :=
  (embedFirst n).map_add x y

private lemma lift_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sphereEquatorialLift (x - y) = sphereEquatorialLift x - sphereEquatorialLift y :=
  (embedFirst n).map_sub x y

private lemma lift_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    sphereEquatorialLift y (Fin.last n) = 0 := by simp [sphereEquatorialLift_def]

private lemma projFirst_lift {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    projFirst n (sphereEquatorialLift y) = y := by ext i; simp [projFirst, sphereEquatorialLift_def]

private lemma projFirst_single_last (n : ℕ) :
    projFirst n (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by ext i; simp [projFirst]

private lemma inner_lift_northPole {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪sphereEquatorialLift y, (EuclideanSpace.single (Fin.last n) (1 : ℝ))⟫ = 0 := by
  simpa [SphereSpace.coe_val_northPole] using inner_sphereEquatorialLift_northPole (c := 1) y

private lemma inner_northPole_lift {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪(EuclideanSpace.single (Fin.last n) (1 : ℝ)), sphereEquatorialLift y⟫ = 0 := by
  rw [real_inner_comm]; exact inner_lift_northPole y

private lemma vec_decomp_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x = sphereEquatorialLift (projFirst n x) +
      x (Fin.last n) • EuclideanSpace.single (Fin.last n) 1 := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def, projFirst]

private lemma inner_northPole_eq_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, (EuclideanSpace.single (Fin.last n) (1 : ℝ))⟫ = x (Fin.last n) := by
  rw [EuclideanSpace.inner_single_right]; simp

private lemma inner_single_last_left {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪(EuclideanSpace.single (Fin.last n) (1 : ℝ)), x⟫ = x (Fin.last n) := by
  rw [real_inner_comm]; exact inner_northPole_eq_last x

private lemma pyth_projFirst_last {n : ℕ} {c : ℝ} (x : SphereSpace n c) :
    ‖projFirst n x.val‖ ^ 2 + ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2 = 1 := by
  have hdec := congrArg (fun v ↦ ‖v‖ ^ 2) (vec_decomp_last (x.val : EuclideanSpace ℝ (Fin (n + 1))))
  rw [x.norm_val, one_pow, @norm_add_sq_real, inner_smul_right, inner_lift_northPole,
    mul_zero, mul_zero, add_zero, norm_sphereEquatorialLift, norm_smul, PiLp.norm_single,
    norm_one, mul_one, Real.norm_eq_abs, sq_abs] at hdec; linarith

private lemma continuous_sphereSpace_val (n : ℕ) (c : ℝ) :
    Continuous (fun x : SphereSpace n c ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1)))) := by
  simpa only [comp_def, SphereSpace.toSphereHomeomorph_apply] using
    continuous_subtypeVal.comp (SphereSpace.toSphereHomeomorph n c).continuous

private lemma continuous_mk_sphereSpace {n : ℕ} {c : ℝ} {X : Type*} [TopologicalSpace X]
    {f : X → SphereSpace n c}
    (hf : Continuous (fun x ↦ ((f x).val : EuclideanSpace ℝ (Fin (n + 1))))) : Continuous f :=
  ((SphereSpace.toSphereHomeomorph n c).symm.continuous.comp
    (hf.subtype_mk fun x ↦ (f x).val.property)).congr fun x ↦ by
    apply SphereSpace.ext; apply Subtype.ext; simp [SphereSpace.toSphereHomeomorph_symm_apply]

/-! ### Northern Gnomonic Chart and Spherical Radial Function -/

/-- Northern gnomonic chart `x ↦ (x_n)⁻¹ • (x_0, ..., x_{n-1})` sending the open northern
hemisphere of `SphereSpace n c` onto `EuclideanSpace ℝ (Fin n)`. -/
def sphereGnomonicNorth {n : ℕ} {c : ℝ} (x : SphereSpace n c) : EuclideanSpace ℝ (Fin n) :=
  ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹ •
    WithLp.toLp 2 (fun i : Fin n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc)

/-- Definitional unfolding of `SpaceForm.sphereGnomonicNorth`. -/
theorem sphereGnomonicNorth_def {n : ℕ} {c : ℝ} (x : SphereSpace n c) :
    sphereGnomonicNorth x = ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹ •
      WithLp.toLp 2 (fun i : Fin n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) := by rfl

private lemma sphereGnomonicNorth_eq_projFirst {n : ℕ} {c : ℝ} (x : SphereSpace n c) :
    sphereGnomonicNorth x =
      ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹ • projFirst n x.val := rfl

/-- Inverse northern gnomonic chart `y ↦ (1 + ‖y‖²)^{-1/2} • (y, 1)` into `SphereSpace n c`. -/
def sphereGnomonicNorthInv {n : ℕ} {c : ℝ} (y : EuclideanSpace ℝ (Fin n)) : SphereSpace n c :=
  ⟨⟨(Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ •
      (sphereEquatorialLift y + EuclideanSpace.single (Fin.last n) 1), by
    have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hnorm : ‖sphereEquatorialLift y + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ =
        Real.sqrt (1 + ‖y‖ ^ 2) := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp (by
      rw [@norm_add_sq_real, inner_lift_northPole, norm_sphereEquatorialLift,
        PiLp.norm_single, Real.sq_sqrt (by positivity)]; simp; ring)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hnorm,
      inv_mul_cancel₀ hs.ne']⟩⟩

/-- Definitional unfolding of `SpaceForm.sphereGnomonicNorthInv`. -/
theorem coe_sphereGnomonicNorthInv {n : ℕ} {c : ℝ} (y : EuclideanSpace ℝ (Fin n)) :
    ((sphereGnomonicNorthInv (c := c) y).val : EuclideanSpace ℝ (Fin (n + 1))) =
      (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ •
        (sphereEquatorialLift y + EuclideanSpace.single (Fin.last n) 1) := by rfl

@[simp, grind =] theorem sphereGnomonicNorth_northPole {n : ℕ} {c : ℝ} :
    sphereGnomonicNorth (SphereSpace.northPole : SphereSpace n c) = 0 := by
  ext i; simp [sphereGnomonicNorth_def]

@[simp, grind =] theorem sphereGnomonicNorthInv_zero {n : ℕ} {c : ℝ} :
    sphereGnomonicNorthInv (0 : EuclideanSpace ℝ (Fin n)) =
      (SphereSpace.northPole : SphereSpace n c) := by
  apply SphereSpace.ext; apply Subtype.ext; ext i
  rw [coe_sphereGnomonicNorthInv, SphereSpace.coe_val_northPole, norm_zero, zero_pow two_ne_zero,
    add_zero, Real.sqrt_one, inv_one, one_smul]
  refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def]

@[simp, grind =] theorem sphereGnomonicNorth_inv {n : ℕ} {c : ℝ}
    (y : EuclideanSpace ℝ (Fin n)) :
    sphereGnomonicNorth (sphereGnomonicNorthInv (c := c) y) = y := by
  have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [sphereGnomonicNorth_eq_projFirst, coe_sphereGnomonicNorthInv, map_smul, map_add,
    projFirst_lift, projFirst_single_last, add_zero, show ((Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ •
      (sphereEquatorialLift y + EuclideanSpace.single (Fin.last n) (1 : ℝ))) (Fin.last n) =
      (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ by simp [sphereEquatorialLift_def],
    inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Left-inverse property of `sphereGnomonicNorthInv` on the open northern hemisphere. -/
theorem sphereGnomonicNorthInv_gnomonic {n : ℕ} {c : ℝ} {x : SphereSpace n c}
    (hx : 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    sphereGnomonicNorthInv (sphereGnomonicNorth x) = x := by
  rw [SphereSpace.coe_val_northPole, inner_northPole_eq_last] at hx
  have hpyth : 1 + ‖sphereGnomonicNorth x‖ ^ 2 =
      ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹ ^ 2 := by
    have h1 := pyth_projFirst_last x
    rw [sphereGnomonicNorth_eq_projFirst, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
      mul_pow]; field_simp [hx.ne']; linarith
  apply SphereSpace.ext; apply Subtype.ext
  rw [coe_sphereGnomonicNorthInv, hpyth, Real.sqrt_sq (inv_nonneg.mpr hx.le), inv_inv]
  conv_rhs => rw [vec_decomp_last (x.val : EuclideanSpace ℝ (Fin (n + 1)))]
  rw [sphereGnomonicNorth_eq_projFirst, lift_smul, smul_add, smul_smul, mul_inv_cancel₀ hx.ne',
    one_smul]

private lemma continuous_sphereGnomonicNorthInv (n : ℕ) (c : ℝ) :
    Continuous (sphereGnomonicNorthInv (n := n) (c := c)) :=
  continuous_mk_sphereSpace <|
    ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      fun y ↦ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)).ne').smul
      ((embedFirst n).continuous.add continuous_const)

private lemma continuousOn_sphereGnomonicNorth {n : ℕ} {c : ℝ} {S : Set (SphereSpace n c)}
    (hhemi : ∀ x ∈ S, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    ContinuousOn (sphereGnomonicNorth (n := n) (c := c)) S := fun x hx ↦ by
  have hpos : (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ 0 := by
    have h := hhemi x hx; rw [SphereSpace.coe_val_northPole, inner_northPole_eq_last] at h
    exact h.ne'
  have h1 := ((PiLp.continuous_apply 2 _ (Fin.last n)).comp
    (continuous_sphereSpace_val n c)).continuousAt.inv₀ hpos
  exact (h1.smul ((projFirst n).continuous.comp
    (continuous_sphereSpace_val n c)).continuousAt).continuousWithinAt

private lemma sphereNorthExp_last {n : ℕ} (c t : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((sphereNorthExp c t u).val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
      Real.cos (Real.sqrt c * t) := by rw [coe_val_sphereNorthExp]; simp [sphereEquatorialLift_def]

@[simp, grind =] theorem sphereGnomonicNorth_sphereNorthExp {n : ℕ} {c t : ℝ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereGnomonicNorth (sphereNorthExp c t u) =
      Real.tan (Real.sqrt c * t) • (u : EuclideanSpace ℝ (Fin n)) := by
  rw [sphereGnomonicNorth_eq_projFirst, sphereNorthExp_last, coe_val_sphereNorthExp, map_add,
    map_smul, map_smul, projFirst_single_last, smul_zero, zero_add, projFirst_lift, smul_smul,
    Real.tan_eq_sin_div_cos, div_eq_inv_mul]

/-- Distance from `northPole` along `sphereNorthExp` for `t ∈ [0, π / √c]`. -/
theorem dist_northPole_sphereNorthExp {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / Real.sqrt c)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    dist (SphereSpace.northPole : SphereSpace n c) (sphereNorthExp c t u) = t := by
  have hk := Real.sqrt_pos.mpr hc
  rw [SphereSpace.dist_eq_of_pos hc, SphereSpace.coe_val_northPole, inner_single_last_left,
    sphereNorthExp_last, Real.arccos_cos (mul_nonneg hk.le ht0) ((le_div_iff₀' hk).mp ht),
    mul_div_cancel_left₀ _ hk.ne']

/-- Gnomonic convexity transfer: if `K ⊆ SphereSpace n c` is a spherical convex body in the open
northern hemisphere with `northPole ∈ interior K`, then `sphereGnomonicNorth '' K` is a compact
Euclidean convex body with `0 ∈ interior (sphereGnomonicNorth '' K)`. -/
theorem isCompact_convex_zero_mem_interior_sphereGnomonicNorth {n : ℕ} {c : ℝ}
    {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    IsCompact (sphereGnomonicNorth '' K) ∧ Convex ℝ (sphereGnomonicNorth '' K) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (sphereGnomonicNorth '' K) := by
  rcases isSphereConvexBody_iff.mp hK with ⟨hKcpt, hKconv, _, _⟩
  refine ⟨hKcpt.image_of_continuousOn (continuousOn_sphereGnomonicNorth hhemi), ?_, ?_⟩
  · have himg : sphereGnomonicNorth '' K =
        (projFirst n) '' (sphereGnomonic SphereSpace.northPole '' K) := by
      rw [← image_comp]; refine image_congr fun x _ ↦ ?_
      rw [comp_apply, sphereGnomonicNorth_eq_projFirst, sphereGnomonic_def,
        SphereSpace.coe_val_northPole, inner_northPole_eq_last, map_smul]
    rw [himg]
    exact ((isSphereConvex_iff_convex_gnomonic hhemi).mp hKconv).linear_image
      (projFirst n).toLinearMap
  · have hsub : sphereGnomonicNorthInv (c := c) ⁻¹' interior K ⊆ sphereGnomonicNorth '' K :=
      fun y hy ↦ ⟨sphereGnomonicNorthInv y, interior_subset hy, sphereGnomonicNorth_inv y⟩
    exact interior_maximal hsub (isOpen_interior.preimage (continuous_sphereGnomonicNorthInv n c))
      (by simpa [sphereGnomonicNorthInv_zero] using h0)

/-- The spherical radial function `ρ_K(u) := arctan(ρ_{K̃}(u)) / √c` of `K ⊆ SphereSpace n c`
from `northPole`, where `K̃ = sphereGnomonicNorth '' K`. -/
def sphereRadialFun {n : ℕ} (c : ℝ) (K : Set (SphereSpace n c))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  Real.arctan (Convex.radialFun (sphereGnomonicNorth '' K) (u : EuclideanSpace ℝ (Fin n))) /
    Real.sqrt c

/-- Definitional unfolding of `SpaceForm.sphereRadialFun`. -/
theorem sphereRadialFun_def {n : ℕ} (c : ℝ) (K : Set (SphereSpace n c))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereRadialFun c K u =
      Real.arctan (Convex.radialFun (sphereGnomonicNorth '' K) (u : EuclideanSpace ℝ (Fin n))) /
        Real.sqrt c := by rfl

/-- For `c > 0`, `0 < sphereRadialFun c K u < π / (2 √c)` whenever `K` is a spherical convex body
in the open northern hemisphere containing `northPole` in its interior. -/
theorem sphereRadialFun_pos_and_lt {n : ℕ} {c : ℝ} (hc : 0 < c)
    {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < sphereRadialFun c K u ∧ sphereRadialFun c K u < Real.pi / (2 * Real.sqrt c) := by
  obtain ⟨hKc, _, h0c⟩ := isCompact_convex_zero_mem_interior_sphereGnomonicNorth hK h0 hhemi
  have hk := Real.sqrt_pos.mpr hc
  have hρ := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  rw [sphereRadialFun_def]
  exact ⟨div_pos (Real.arctan_pos.mpr hρ) hk,
    by rw [← div_div]; exact div_lt_div_of_pos_right (Real.arctan_lt_pi_div_two _) hk⟩

/-- Ray membership characterization on `SphereSpace n c`: for `t ∈ [0, π / (2 √c))`,
`sphereNorthExp c t u ∈ K ↔ t ≤ sphereRadialFun c K u`. -/
theorem sphereNorthExp_mem_iff_le_sphereRadialFun {n : ℕ} {c : ℝ} (hc : 0 < c)
    {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / (2 * Real.sqrt c)) :
    sphereNorthExp c t u ∈ K ↔ t ≤ sphereRadialFun c K u := by
  obtain ⟨hKc, hconv, h0c⟩ := isCompact_convex_zero_mem_interior_sphereGnomonicNorth hK h0 hhemi
  have hk := Real.sqrt_pos.mpr hc; have hkt_nn : 0 ≤ Real.sqrt c * t := mul_nonneg hk.le ht0
  have hkt_lt : Real.sqrt c * t < Real.pi / 2 := by
    have := (lt_div_iff₀ (mul_pos two_pos hk)).mp ht; linarith
  have hcos_pos : 0 < Real.cos (Real.sqrt c * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkt_lt⟩
  have htan_nn := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hkt_nn hkt_lt.le
  have hmem_iff : sphereNorthExp c t u ∈ K ↔
      Real.tan (Real.sqrt c * t) • (u : EuclideanSpace ℝ (Fin n)) ∈ sphereGnomonicNorth '' K := by
    refine ⟨fun hx ↦ ⟨_, hx, sphereGnomonicNorth_sphereNorthExp u⟩, fun ⟨x, hxK, hxeq⟩ ↦ ?_⟩
    have hpos_e : 0 < ⟪((sphereNorthExp c t u).val : EuclideanSpace ℝ (Fin (n + 1))),
        ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
      rwa [SphereSpace.coe_val_northPole, inner_northPole_eq_last, sphereNorthExp_last]
    have heq : sphereNorthExp c t u = x := by
      rw [← sphereGnomonicNorthInv_gnomonic hpos_e, ← sphereGnomonicNorthInv_gnomonic (hhemi x hxK),
        sphereGnomonicNorth_sphereNorthExp, hxeq]
    rwa [heq]
  rw [hmem_iff]
  have hstar := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).starConvex
  have hrad_iff : Real.tan (Real.sqrt c * t) • (u : EuclideanSpace ℝ (Fin n)) ∈
      sphereGnomonicNorth '' K ↔
      Real.tan (Real.sqrt c * t) ≤
        Convex.radialFun (sphereGnomonicNorth '' K) (u : EuclideanSpace ℝ (Fin n)) := by
    rcases eq_or_lt_of_le htan_nn with h0t | hpt
    · rw [← h0t, zero_smul]
      exact ⟨fun _ ↦ Convex.radialFun_nonneg _ _, fun _ ↦ interior_subset h0c⟩
    · have hiff := Convex.mem_iff_norm_le_radialFun hKc hstar
        (smul_ne_zero hpt.ne' (ne_zero_of_mem_unit_sphere u))
      rwa [norm_smul_unit hpt.le u, inv_smul_smul₀ hpt.ne'] at hiff
  rw [hrad_iff, sphereRadialFun_def, le_div_iff₀' hk,
    ← Real.arctan_strictMono.le_iff_le, Real.arctan_tan (by linarith [Real.pi_pos]) hkt_lt]

/-- Intrinsic spherical radial angle cosine `cos φ_K(u)` at `u ∈ S^{n-1}`: at differentiability
points of `radialExt (sphereGnomonicNorth '' K)`,
`cos φ_K(u) = √(1 + t²) * t / √(t²(1 + t²) + ‖∇ radialExt‖²)` where `t = tan(√c ρ_K(u))`,
and `1` elsewhere. -/
def sphereRadialCosAngle {n : ℕ} (c : ℝ) (K : Set (SphereSpace n c))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ := by
  classical
  let K' := sphereGnomonicNorth '' K
  let t := Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n))
  exact if DifferentiableAt ℝ (Convex.radialExt K') (u : EuclideanSpace ℝ (Fin n)) then
    Real.sqrt (1 + t ^ 2) * t /
      Real.sqrt (t ^ 2 * (1 + t ^ 2) +
        ‖fderiv ℝ (Convex.radialExt K') (u : EuclideanSpace ℝ (Fin n))‖ ^ 2)
  else 1

/-- Definitional unfolding of `SpaceForm.sphereRadialCosAngle`. -/
theorem sphereRadialCosAngle_def {n : ℕ} (c : ℝ) (K : Set (SphereSpace n c))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereRadialCosAngle c K u =
      @ite _ (DifferentiableAt ℝ (Convex.radialExt (sphereGnomonicNorth '' K))
          (u : EuclideanSpace ℝ (Fin n))) (Classical.propDecidable _)
        (Real.sqrt (1 + Convex.radialFun (sphereGnomonicNorth '' K) u.val ^ 2) *
          Convex.radialFun (sphereGnomonicNorth '' K) u.val /
          Real.sqrt (Convex.radialFun (sphereGnomonicNorth '' K) u.val ^ 2 *
            (1 + Convex.radialFun (sphereGnomonicNorth '' K) u.val ^ 2) +
            ‖fderiv ℝ (Convex.radialExt (sphereGnomonicNorth '' K)) u.val‖ ^ 2)) 1 := by rfl

/-- Explicit gradient formula for `sphereRadialCosAngle` at differentiability points. -/
theorem sphereRadialCosAngle_of_differentiableAt {n : ℕ} {c : ℝ} {K : Set (SphereSpace n c)}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hd : DifferentiableAt ℝ (Convex.radialExt (sphereGnomonicNorth '' K))
      (u : EuclideanSpace ℝ (Fin n))) :
    let K' := sphereGnomonicNorth '' K
    let t := Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n))
    sphereRadialCosAngle c K u =
      Real.sqrt (1 + t ^ 2) * t /
        Real.sqrt (t ^ 2 * (1 + t ^ 2) +
          ‖fderiv ℝ (Convex.radialExt K') (u : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  rw [sphereRadialCosAngle_def]; simp only [hd, ↓reduceIte]

/-- Positivity and upper bound `0 < sphereRadialCosAngle c K u ≤ 1`. -/
theorem sphereRadialCosAngle_pos_and_le_one {n : ℕ} {c : ℝ} {K : Set (SphereSpace n c)}
    (hK : IsSphereConvexBody K) (h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < sphereRadialCosAngle c K u ∧ sphereRadialCosAngle c K u ≤ 1 := by
  obtain ⟨hKc, _, h0c⟩ := isCompact_convex_zero_mem_interior_sphereGnomonicNorth hK h0 hhemi
  rw [sphereRadialCosAngle_def]; split_ifs with hd
  · set t := Convex.radialFun (sphereGnomonicNorth '' K) u.val
    set gn := ‖fderiv ℝ (Convex.radialExt (sphereGnomonicNorth '' K)) u.val‖
    have ht := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
    have hnum : 0 < Real.sqrt (1 + t ^ 2) * t := mul_pos (Real.sqrt_pos.mpr (by positivity)) ht
    have hden : 0 < Real.sqrt (t ^ 2 * (1 + t ^ 2) + gn ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨div_pos hnum hden, (div_le_one hden).mpr ((sq_le_sq₀ hnum.le hden.le).mp ?_)⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg gn]
  · exact ⟨zero_lt_one, le_rfl⟩

/-! ### Stereographic Conformal Chart and Radial Volume / Area Formulas -/

private def sphereStereoInv {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) : SphereSpace n c :=
  ⟨⟨(1 + ‖w‖ ^ 2)⁻¹ •
      ((2 : ℝ) • sphereEquatorialLift w +
        (1 - ‖w‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1), by
    have ha : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow, @norm_add_sq_real, inner_smul_left,
      inner_smul_right, inner_lift_northPole, mul_zero, mul_zero, mul_zero, add_zero,
      norm_smul, norm_smul, norm_sphereEquatorialLift, PiLp.norm_single]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, norm_one, mul_one]; field_simp [ha.ne']; ring⟩⟩

private def sphereStereoTo {n : ℕ} {c : ℝ} (x : SphereSpace n c) : EuclideanSpace ℝ (Fin n) :=
  (1 + (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹ • projFirst n x.val

private lemma sphereStereoInv_to {n : ℕ} {c : ℝ} {x : SphereSpace n c}
    (hx : 0 < (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) :
    sphereStereoInv c (sphereStereoTo x) = x := by
  have hpyth := pyth_projFirst_last x
  set z := (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
  have h1z : 0 < 1 + z := by linarith
  have hnw : ‖sphereStereoTo x‖ ^ 2 = (1 - z) / (1 + z) := by
    dsimp only [sphereStereoTo]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1z.le), mul_pow]
    field_simp [h1z.ne']; nlinarith [hpyth]
  apply SphereSpace.ext; apply Subtype.ext
  change (1 + ‖sphereStereoTo x‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift (sphereStereoTo x) +
      (1 - ‖sphereStereoTo x‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1) = _
  rw [hnw, show sphereStereoTo x = (1 + z)⁻¹ • projFirst n x.val from rfl,
    lift_smul, smul_add, smul_smul, smul_smul, smul_smul]
  conv_rhs => rw [vec_decomp_last (x.val : EuclideanSpace ℝ (Fin (n + 1)))]
  congr 1
  · rw [show (1 + (1 - z) / (1 + z))⁻¹ * 2 * (1 + z)⁻¹ = 1 by field_simp [h1z.ne']; ring, one_smul]
  · congr 1; field_simp [h1z.ne']; ring

private lemma norm_sub_sphereStereoInv {n : ℕ} {c : ℝ} (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    ‖((sphereStereoInv c w₁).val : EuclideanSpace ℝ (Fin (n + 1))) -
      ((sphereStereoInv c w₂).val : EuclideanSpace ℝ (Fin (n + 1)))‖ =
      2 / Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)) * ‖w₁ - w₂‖ := by
  have ha₁ : 0 < 1 + ‖w₁‖ ^ 2 := by positivity
  have ha₂ : 0 < 1 + ‖w₂‖ ^ 2 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hinner : ⟪((sphereStereoInv c w₁).val : EuclideanSpace ℝ (Fin (n + 1))),
      ((sphereStereoInv c w₂).val : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
      ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2))⁻¹ * (4 * ⟪w₁, w₂⟫ + (1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2)) := by
    change ⟪(1 + ‖w₁‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift w₁ +
          (1 - ‖w₁‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1),
      (1 + ‖w₂‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift w₂ +
          (1 - ‖w₂‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1)⟫ = _
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sphereEquatorialLift, inner_lift_northPole, inner_northPole_lift,
      real_inner_self_eq_norm_sq, PiLp.norm_single, RCLike.conj_to_real, norm_one, one_pow,
      mul_one, mul_zero, add_zero, zero_add]
    field_simp [ha₁.ne', ha₂.ne']; ring
  rw [@norm_sub_sq_real, (sphereStereoInv c w₁).norm_val, (sphereStereoInv c w₂).norm_val, hinner,
    mul_pow, div_pow, Real.sq_sqrt (mul_pos ha₁ ha₂).le, @norm_sub_sq_real]
  field_simp [ha₁.ne', ha₂.ne']; ring

private lemma euclideanHausdorffMeasure_sphereStereoInv_image {n : ℕ} {c : ℝ} (hc : 0 < c)
    (k : ℕ) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) :
    μHE[k] (sphereStereoInv c '' S) =
      ∫⁻ w in S, ENNReal.ofReal ((2 / (Real.sqrt c * (1 + ‖w‖ ^ 2))) ^ k) ∂μHE[k] := by
  let E := EuclideanSpace ℝ (Fin n); let F := EuclideanSpace ℝ (Fin (n + 1))
  have hk := Real.sqrt_pos.mpr hc
  rw [← euclideanHausdorffMeasure_sphereSpace_eq hc k (sphereStereoInv c '' S), ← image_comp]
  set φ : E → Metric.sphere (0 : F) (1 / Real.sqrt c) :=
    SphereSpace.toScaledSphere hc ∘ sphereStereoInv c
  have hdist : ∀ w₁ w₂ : E, dist (φ w₁) (φ w₂) =
      (2 / (Real.sqrt c * Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)))) * dist w₁ w₂ := by
    intro w₁ w₂; rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; dsimp only [φ, comp_apply]
    rw [SphereSpace.coe_toScaledSphere_apply, SphereSpace.coe_toScaledSphere_apply,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_sphereStereoInv]; ring
  have hφ_inj : InjOn φ S := fun w₁ _ w₂ _ h ↦ by
    have h0 : dist (φ w₁) (φ w₂) = 0 := by rw [h, dist_self]
    rw [hdist] at h0; exact dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
  have hφ_cont : ContinuousOn φ S :=
    ((SphereSpace.toScaledSphere hc).continuous.comp
      (continuous_mk_sphereSpace (f := sphereStereoInv (n := n) c)
        (((continuous_const.add (continuous_norm.pow 2)).inv₀
          fun w ↦ (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2).ne').smul
          (((embedFirst n).continuous.const_smul (2 : ℝ)).add
            ((continuous_const.sub (continuous_norm.pow 2)).smul continuous_const))))).continuousOn
  set lam : E → ℝ := fun w ↦ 2 / (Real.sqrt c * (1 + ‖w‖ ^ 2))
  have hlam_cont : ContinuousOn lam S :=
    (continuous_const.div (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))
      fun w ↦ (mul_pos hk (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2)).ne').continuousOn
  refine euclideanHausdorffMeasure_conformal_eq_lintegral k hS hφ_inj hφ_cont hlam_cont
    (fun _ _ ↦ by positivity) fun ε hε p _ ↦ ?_
  have hpair : ContinuousAt (fun q : E × E ↦
      2 / (Real.sqrt c * Real.sqrt ((1 + ‖q.1‖ ^ 2) * (1 + ‖q.2‖ ^ 2)))) (p, p) :=
    continuousAt_const.div (continuousAt_const.mul (ContinuousAt.sqrt
      ((continuous_const.add ((continuous_norm.comp continuous_fst).pow 2)).mul
        (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2))).continuousAt))
      (mul_pos hk (Real.sqrt_pos.mpr (by positivity))).ne'
  obtain ⟨δ, hδ, hspec⟩ := Metric.continuousAt_iff.mp hpair ε hε
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  have hlt := hspec (show dist (x, y) (p, p) < δ by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball.mp hx.2, mem_ball.mp hy.2⟩)
  rw [show 2 / (Real.sqrt c * Real.sqrt ((1 + ‖p‖ ^ 2) * (1 + ‖p‖ ^ 2))) = lam p by
      rw [← sq, Real.sqrt_sq (by positivity)], Real.dist_eq, abs_lt] at hlt; rw [hdist x y]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) dist_nonneg,
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg⟩

private lemma sphereStereoInv_radial_eq {n : ℕ} {c t : ℝ} (ht : 0 ≤ t)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereStereoInv c ((t / (1 + Real.sqrt (1 + t ^ 2))) • (u : EuclideanSpace ℝ (Fin n))) =
      sphereGnomonicNorthInv (t • (u : EuclideanSpace ℝ (Fin n))) := by
  set s := Real.sqrt (1 + t ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity); have h1s : 0 < 1 + s := by linarith
  set r := t / (1 + s)
  have hden : 1 + r ^ 2 = 2 * s / (1 + s) := by dsimp only [r]; field_simp [h1s.ne']; linarith [hs2]
  have hnum : 1 - r ^ 2 = 2 / (1 + s) := by dsimp only [r]; field_simp [h1s.ne']; linarith [hs2]
  apply SphereSpace.ext; apply Subtype.ext
  change (1 + ‖r • u.val‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift (r • u.val) +
      (1 - ‖r • u.val‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1) =
    (Real.sqrt (1 + ‖t • u.val‖ ^ 2))⁻¹ •
      (sphereEquatorialLift (t • u.val) + EuclideanSpace.single (Fin.last n) 1)
  rw [norm_smul_unit (div_nonneg ht h1s.le) u, norm_smul_unit ht u, hden, hnum, lift_smul,
    lift_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> congr 1
  · change (2 * s / (1 + s))⁻¹ * 2 * (t / (1 + s)) = s⁻¹ * t; field_simp [hs.ne', h1s.ne']
  · change (2 * s / (1 + s))⁻¹ * (2 / (1 + s)) = s⁻¹; field_simp [hs.ne', h1s.ne']

private lemma sphereStereoInv_eq_sphereNorthExp {n : ℕ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereStereoInv c (r • (u : EuclideanSpace ℝ (Fin n))) =
      sphereNorthExp c (2 * Real.arctan r / Real.sqrt c) u := by
  have hk := Real.sqrt_pos.mpr hc
  have hcos2 : Real.cos (2 * Real.arctan r) = (1 - r ^ 2) / (1 + r ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : (0 : ℝ) < 1 + r ^ 2).ne']; ring
  have hsin2 : Real.sin (2 * Real.arctan r) = 2 * r / (1 + r ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + r ^ 2)).ne']; linarith
  apply SphereSpace.ext; apply Subtype.ext
  rw [coe_val_sphereNorthExp, show Real.sqrt c * (2 * Real.arctan r / Real.sqrt c) =
      2 * Real.arctan r by field_simp [hk.ne'], hcos2, hsin2]
  change (1 + ‖r • u.val‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift (r • u.val) +
      (1 - ‖r • u.val‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1) = _
  rw [norm_smul_unit hr.le u, lift_smul, smul_add, smul_smul, smul_smul, smul_smul,
    add_comm (((1 + r ^ 2)⁻¹ * 2 * r) • sphereEquatorialLift u.val)]
  congr 1 <;> congr 1 <;> ring

/-- **Exact spherical radial volume formula**: for `2 ≤ n`, `c > 0`, and any spherical convex body
`K ⊆ SphereSpace n c` in the open northern hemisphere with `northPole ∈ interior K`,
`(μHE[n] K).toReal = ∫ u, (∫ t in 0..sphereRadialFun c K u, curvatureSine c t ^ (n - 1)) dσ(u)`. -/
theorem euclideanHausdorffMeasure_sphere_eq_integral_radial {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 < c) {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    (μHE[n] K).toReal =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ t in (0 : ℝ)..sphereRadialFun c K u, curvatureSine c t ^ (n - 1))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n); have hk := Real.sqrt_pos.mpr hc
  have hKcpt : IsCompact K := (isSphereConvexBody_iff.mp hK).1
  obtain ⟨hKc, hconv, h0c⟩ := isCompact_convex_zero_mem_interior_sphereGnomonicNorth hK h0 hhemi
  have hlast_pos : ∀ x ∈ K, 0 < (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) :=
    fun x hx ↦ by simpa [SphereSpace.coe_val_northPole, inner_northPole_eq_last] using hhemi x hx
  have htoS_cont : ContinuousOn (sphereStereoTo (n := n) (c := c)) K := fun x hx ↦
    (((continuousAt_const.add ((PiLp.continuous_apply 2 _ (Fin.last n)).comp
      (continuous_sphereSpace_val n c)).continuousAt).inv₀
      (by change 1 + (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ 0
          linarith [hlast_pos x hx])).smul ((projFirst n).continuous.comp
      (continuous_sphereSpace_val n c)).continuousAt).continuousWithinAt
  set S := sphereStereoTo '' K; have hS_cpt : IsCompact S := hKcpt.image_of_continuousOn htoS_cont
  have hS_img : sphereStereoInv c '' S = K := by
    ext x; exact ⟨fun ⟨_, ⟨y, hyK, rfl⟩, h⟩ ↦ h ▸ (sphereStereoInv_to (hlast_pos y hyK)).symm ▸ hyK,
      fun hxK ↦ ⟨sphereStereoTo x, mem_image_of_mem _ hxK, sphereStereoInv_to (hlast_pos x hxK)⟩⟩
  set ρS : Metric.sphere (0 : E) 1 → ℝ :=
    fun u ↦ Real.tan (Real.sqrt c * sphereRadialFun c K u / 2)
  have hS_iff : ∀ u : Metric.sphere (0 : E) 1, ∀ r : ℝ, 0 < r →
      (r • (u : E) ∈ S ↔ r ≤ ρS u) := fun u r hr ↦ by
    have hρ := sphereRadialFun_pos_and_lt hc hK h0 hhemi u
    have hkt_lt : Real.sqrt c * sphereRadialFun c K u / 2 < Real.pi / 4 := by
      have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hρ.2; linarith
    have hρS_lt1 : ρS u < 1 := by
      dsimp only [ρS]; rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos, mul_pos hk hρ.1], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hkt_lt
    set t := 2 * Real.arctan r / Real.sqrt c
    have ht0 : 0 ≤ t := by have := Real.arctan_pos.mpr hr; positivity
    have hst_eq := sphereStereoInv_eq_sphereNorthExp hc hr u
    have htan_inv : Real.arctan (ρS u) = Real.sqrt c * sphereRadialFun c K u / 2 :=
      Real.arctan_tan (by linarith [Real.pi_pos, mul_pos hk hρ.1]) (by linarith [Real.pi_pos])
    have hst_last : ((sphereStereoInv c (r • (u : E))).val :
        EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = (1 + r ^ 2)⁻¹ * (1 - r ^ 2) := by
      simp [sphereStereoInv, norm_smul_unit hr.le u, lift_last]
    have ht_lt_of : r < 1 → t < Real.pi / (2 * Real.sqrt c) := fun h1 ↦ by
      have harc : Real.arctan r < Real.pi / 4 := by
        rw [← Real.arctan_one]; exact Real.arctan_strictMono h1
      dsimp only [t]; rw [div_lt_div_iff₀ hk (mul_pos two_pos hk)]; nlinarith
    constructor
    · rintro ⟨x, hxK, hxeq⟩
      have hx_eq : x = sphereStereoInv c (r • (u : E)) := by
        rw [← hxeq, sphereStereoInv_to (hlast_pos x hxK)]
      have hr_lt1 : r < 1 := by
        have hpos : 0 < (1 + r ^ 2)⁻¹ * (1 - r ^ 2) := hst_last ▸ hx_eq ▸ hlast_pos x hxK
        have := (mul_pos_iff_of_pos_left
          (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + r ^ 2))).mp hpos
        nlinarith
      have htle := (sphereNorthExp_mem_iff_le_sphereRadialFun hc hK h0 hhemi u ht0
        (ht_lt_of hr_lt1)).mp (hst_eq ▸ hx_eq ▸ hxK)
      exact Real.arctan_strictMono.le_iff_le.mp (by
        rw [htan_inv]; dsimp only [t] at htle; have := (div_le_iff₀ hk).mp htle; linarith)
    · intro hrle
      have htle : t ≤ sphereRadialFun c K u := by
        have harc := Real.arctan_strictMono.monotone hrle
        rw [htan_inv] at harc; dsimp only [t]; rw [div_le_iff₀ hk]; linarith
      refine ⟨sphereNorthExp c t u, (sphereNorthExp_mem_iff_le_sphereRadialFun hc hK h0 hhemi u ht0
        (ht_lt_of (hrle.trans_lt hρS_lt1))).mpr htle, ?_⟩
      rw [← hst_eq]; dsimp only [sphereStereoTo]
      have hproj : projFirst n ((sphereStereoInv c (r • (u : E))).val :
          EuclideanSpace ℝ (Fin (n + 1))) = (1 + r ^ 2)⁻¹ • ((2 : ℝ) • (r • (u : E))) := by
        change projFirst n ((1 + ‖r • u.val‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift (r • u.val) +
          (1 - ‖r • u.val‖ ^ 2) • EuclideanSpace.single (Fin.last n) 1)) = _
        rw [norm_smul_unit hr.le u, map_smul, map_add, map_smul, map_smul, projFirst_lift,
          projFirst_single_last, smul_zero, add_zero]
      rw [hst_last, hproj, smul_smul, smul_smul, smul_smul]; congr 1
      field_simp [(by positivity : (0 : ℝ) < 1 + r ^ 2).ne']; ring
  have hmeas_w : Measurable (fun r : ℝ ↦ 2 / (Real.sqrt c * (1 + r ^ 2))) :=
    measurable_const.div (measurable_const.mul (measurable_const.add (measurable_id.pow_const 2)))
  have hlint : μHE[n] K = ∫⁻ u : Metric.sphere (0 : E) 1,
      ENNReal.ofReal (∫ t in (0 : ℝ)..sphereRadialFun c K u, curvatureSine c t ^ (n - 1))
      ∂(volume : Measure E).toSphere := by
    conv_lhs => rw [← hS_img]
    rw [euclideanHausdorffMeasure_sphereStereoInv_image hc n hS_cpt,
      weighted_radial_volume_lintegral (by omega) hS_cpt.isClosed.measurableSet hS_iff hmeas_w]
    refine lintegral_congr fun u ↦ ?_
    have hρ := sphereRadialFun_pos_and_lt hc hK h0 hhemi u
    have hρS_nn : 0 ≤ ρS u := Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      (by have := hρ.1; positivity)
      (by have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hρ.2; linarith [Real.pi_pos])
    have hcont_r : Continuous (fun r : ℝ ↦ r ^ (n - 1) * (2 / (Real.sqrt c * (1 + r ^ 2))) ^ n) :=
      (continuous_id.pow _).mul ((continuous_const.div
        (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
        fun r ↦ (mul_pos hk (by positivity : (0 : ℝ) < 1 + r ^ 2)).ne').pow n)
    rw [← ofReal_integral_eq_lintegral_ofReal hcont_r.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by have := hr.1; positivity),
      ← intervalIntegral.integral_of_le hρS_nn]
    congr 1
    set f : ℝ → ℝ := fun t ↦ Real.tan (Real.sqrt c * t / 2)
    set f' : ℝ → ℝ := fun t ↦ Real.sqrt c / (2 * Real.cos (Real.sqrt c * t / 2) ^ 2)
    have hcos_pos_uIcc : ∀ t ∈ Icc (0 : ℝ) (sphereRadialFun c K u),
        0 < Real.cos (Real.sqrt c * t / 2) := fun t ht ↦ by
      have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hρ.2
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hk.le ht.1],
        by nlinarith [Real.pi_pos, ht.2]⟩
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := sphereRadialFun c K u)
      (f := f) (f' := f') (g := fun r ↦ r ^ (n - 1) * (2 / (Real.sqrt c * (1 + r ^ 2))) ^ n)
      (fun t ht ↦ by
        rw [uIcc_of_le hρ.1.le] at ht
        have hd1 : HasDerivAt (fun x ↦ Real.sqrt c * x / 2) (Real.sqrt c / 2) t := by
          simpa using ((hasDerivAt_id t).const_mul (Real.sqrt c)).div_const 2
        change HasDerivAt (Real.tan ∘ fun x ↦ Real.sqrt c * x / 2) (f' t) t
        exact ((Real.hasDerivAt_tan (hcos_pos_uIcc t ht).ne').comp t hd1).congr_deriv
          (by dsimp only [f']; ring))
      (by
        rw [uIcc_of_le hρ.1.le]
        exact ContinuousOn.div continuousOn_const (ContinuousOn.mul continuousOn_const
          ((Real.continuous_cos.comp
            ((continuous_const.mul continuous_id).div_const 2)).pow 2).continuousOn)
          fun t ht ↦ by have := hcos_pos_uIcc t ht; positivity)
      hcont_r.continuousOn
    rw [show f 0 = 0 by simp [f], show f (sphereRadialFun c K u) = ρS u from rfl] at hsub
    rw [← hsub]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hρ.1.le] at ht; have hcos := hcos_pos_uIcc t ht
    have hstep : 2 / (Real.sqrt c * (1 + Real.tan (Real.sqrt c * t / 2) ^ 2)) =
        2 * Real.cos (Real.sqrt c * t / 2) ^ 2 / Real.sqrt c := by
      rw [show 1 + Real.tan (Real.sqrt c * t / 2) ^ 2 =
          1 / Real.cos (Real.sqrt c * t / 2) ^ 2 by
        rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos.ne']
        linarith [Real.sin_sq_add_cos_sq (Real.sqrt c * t / 2)]]
      field_simp [hk.ne', hcos.ne']
    have hpow : (2 * Real.cos (Real.sqrt c * t / 2) ^ 2 / Real.sqrt c) ^ n =
        (2 * Real.cos (Real.sqrt c * t / 2) ^ 2 / Real.sqrt c) ^ (n - 1) *
          (2 * Real.cos (Real.sqrt c * t / 2) ^ 2 / Real.sqrt c) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    dsimp only [f, f', comp_apply]; rw [hstep, hpow, curvatureSine_of_pos hc]
    have hsin2 : Real.sin (Real.sqrt c * t) =
        2 * Real.sin (Real.sqrt c * t / 2) * Real.cos (Real.sqrt c * t / 2) := by
      simpa [show 2 * (Real.sqrt c * t / 2) = Real.sqrt c * t by ring] using
        Real.sin_two_mul (Real.sqrt c * t / 2)
    have hcomb : Real.tan (Real.sqrt c * t / 2) ^ (n - 1) *
        (2 * Real.cos (Real.sqrt c * t / 2) ^ 2 / Real.sqrt c) ^ (n - 1) =
        (Real.sin (Real.sqrt c * t) / Real.sqrt c) ^ (n - 1) := by
      rw [← mul_pow, hsin2]; congr 1; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    rw [← mul_assoc, hcomb, mul_assoc, show (2 * Real.cos (Real.sqrt c * t / 2) ^ 2 / Real.sqrt c) *
        (Real.sqrt c / (2 * Real.cos (Real.sqrt c * t / 2) ^ 2)) = 1 by
      field_simp [hk.ne', hcos.ne'], mul_one]
  have hcont_int : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
      ∫ t in (0 : ℝ)..sphereRadialFun c K u, curvatureSine c t ^ (n - 1)) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ (((contDiff_curvatureSine c).continuous).pow (n - 1)).intervalIntegrable a b)
      0).comp ((Real.continuous_arctan.comp
        (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).continuous_radialFun).div_const _)
  have hnonneg : ∀ u : Metric.sphere (0 : E) 1,
      0 ≤ ∫ t in (0 : ℝ)..sphereRadialFun c K u, curvatureSine c t ^ (n - 1) := fun u ↦ by
    have hρ := sphereRadialFun_pos_and_lt hc hK h0 hhemi u
    refine intervalIntegral.integral_nonneg hρ.1.le fun t ht ↦ pow_nonneg ?_ _
    rw [curvatureSine_of_pos hc]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk.le ht.1)
      (by have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hρ.2; nlinarith [Real.pi_pos, ht.2])) hk.le
  have : IsFiniteMeasure (volume : Measure E).toSphere :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal (hcont_int.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

private lemma sphereGnomonicNorthInv_frontier {n : ℕ} {c : ℝ} {K : Set (SphereSpace n c)}
    (hKcpt : IsCompact K) (hKc : IsCompact (sphereGnomonicNorth '' K))
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    sphereGnomonicNorthInv (c := c) '' frontier (sphereGnomonicNorth '' K) = frontier K := by
  set K' := sphereGnomonicNorth '' K
  have hK_eq : sphereGnomonicNorthInv (c := c) '' K' = K := by
    ext x; exact ⟨fun ⟨_, ⟨y, hyK, rfl⟩, h⟩ ↦
        h ▸ (sphereGnomonicNorthInv_gnomonic (hhemi y hyK)).symm ▸ hyK,
      fun hxK ↦ ⟨sphereGnomonicNorth x, mem_image_of_mem _ hxK,
        sphereGnomonicNorthInv_gnomonic (hhemi x hxK)⟩⟩
  have hopen : IsOpen {x : SphereSpace n c | 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫} :=
    isOpen_lt continuous_const ((continuous_sphereSpace_val n c).inner continuous_const)
  have hgnom_cont := continuousOn_sphereGnomonicNorth (n := n) (c := c)
    (S := {x | 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫})
    fun _ hx ↦ hx
  ext x; rw [hKcpt.isClosed.frontier_eq]; constructor
  · rintro ⟨y, hy, rfl⟩; rw [hKc.isClosed.frontier_eq] at hy
    refine ⟨hK_eq ▸ mem_image_of_mem _ hy.1, fun hint ↦ hy.2 ?_⟩
    have hsub : sphereGnomonicNorthInv (c := c) ⁻¹' interior K ⊆ K' := fun z hz ↦
      ⟨sphereGnomonicNorthInv z, interior_subset (mem_preimage.mp hz), sphereGnomonicNorth_inv z⟩
    exact interior_maximal hsub (isOpen_interior.preimage (continuous_sphereGnomonicNorthInv n c))
      hint
  · rintro ⟨hxK, hxni⟩
    refine ⟨sphereGnomonicNorth x, ?_, sphereGnomonicNorthInv_gnomonic (hhemi x hxK)⟩
    rw [hKc.isClosed.frontier_eq]; refine ⟨mem_image_of_mem _ hxK, fun hint ↦ hxni ?_⟩
    refine interior_maximal (fun z hz ↦ ?_)
      (hgnom_cont.isOpen_inter_preimage hopen isOpen_interior) ⟨hhemi x hxK, hint⟩
    rcases interior_subset hz.2 with ⟨w, hwK, hweq⟩
    rwa [← sphereGnomonicNorthInv_gnomonic hz.1, ← hweq,
      sphereGnomonicNorthInv_gnomonic (hhemi w hwK)]

/-- **Exact spherical radial surface area formula**: for `2 ≤ n`, `c > 0`, and any spherical convex
body `K ⊆ SphereSpace n c` in the open northern hemisphere with `northPole ∈ interior K`,
`(μHE[n - 1] (frontier K)).toReal =
  ∫ u, curvatureSine c (sphereRadialFun c K u) ^ (n - 1) / sphereRadialCosAngle c K u dσ(u)`. -/
theorem euclideanHausdorffMeasure_frontier_sphere_eq_integral_radial {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    (μHE[n - 1] (frontier K)).toReal =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        curvatureSine c (sphereRadialFun c K u) ^ (n - 1) / sphereRadialCosAngle c K u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  classical
  let E := EuclideanSpace ℝ (Fin n); have hk := Real.sqrt_pos.mpr hc
  have hKcpt : IsCompact K := (isSphereConvexBody_iff.mp hK).1
  obtain ⟨hKc, hconv, h0c⟩ := isCompact_convex_zero_mem_interior_sphereGnomonicNorth hK h0 hhemi
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall (0 : E)
  set K' := sphereGnomonicNorth '' K
  set h : ℝ → ℝ := fun r ↦ r / (1 + Real.sqrt (1 + r ^ 2))
  set h' : ℝ → ℝ := fun r ↦ 1 / (Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2)))
  set w : ℝ → ℝ := fun r ↦ 2 / (Real.sqrt c * (1 + r ^ 2))
  set Φ : Metric.sphere (0 : E) 1 → E := fun u ↦ h (Convex.radialFun K' (u : E)) • (u : E)
  have hfr_eq : sphereStereoInv c '' range Φ = frontier K := by
    rw [← sphereGnomonicNorthInv_frontier hKcpt hKc hhemi,
      ← Convex.range_radialBoundaryMap hKc hconv h0c]
    ext x; exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨Convex.radialBoundaryMap K' u, mem_range_self u,
        h ▸ (sphereStereoInv_radial_eq (Convex.radialFun_nonneg _ _) u).symm⟩,
      fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨Φ u, mem_range_self u,
        h ▸ sphereStereoInv_radial_eq (Convex.radialFun_nonneg _ _) u⟩⟩
  have hh_deriv : ∀ r ∈ Ioc (0 : ℝ) R, HasDerivAt h (h' r) r := fun r _ ↦ by
    set s := Real.sqrt (1 + r ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity); have h1s : 0 < 1 + s := by linarith
    have hd_s : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (r / s) r :=
      (((hasDerivAt_pow 2 r).const_add 1).sqrt (by positivity)).congr_deriv (by
        change 2 * r ^ (2 - 1) / (2 * s) = r / s; simp only [Nat.reduceSub, pow_one]
        field_simp [hs.ne'])
    refine ((hasDerivAt_id r).div (hd_s.const_add 1) h1s.ne').congr_deriv ?_
    have hs2 : s ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    change (1 * (1 + s) - r * (r / s)) / (1 + s) ^ 2 = 1 / (s * (1 + s))
    field_simp [hs.ne', h1s.ne']; nlinarith [hs2]
  have hsc : Continuous (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hh'_cont : ContinuousOn h' (Ioc 0 R) :=
    (continuous_const.div (hsc.mul (continuous_const.add hsc)) fun r ↦ by
      have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      change Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2)) ≠ 0
      exact (mul_pos hs (by linarith)).ne').continuousOn
  have hΦ_cpt : IsCompact (range Φ) := by
    have hrad := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).continuous_radialFun
    have hh_c : Continuous h := continuous_id.div (continuous_const.add hsc) fun r ↦ by
      have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      change 1 + Real.sqrt (1 + r ^ 2) ≠ 0; linarith
    rw [← image_univ]; exact isCompact_univ.image ((hh_c.comp hrad).smul continuous_subtypeVal)
  have hh_pos : ∀ r ∈ Ioc (0 : ℝ) R, 0 < h r := fun r hr ↦
    div_pos hr.1 (by have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + r ^ 2); positivity)
  have hlint : μHE[n - 1] (frontier K) = ∫⁻ u : Metric.sphere (0 : E) 1,
      ENNReal.ofReal (curvatureSine c (sphereRadialFun c K u) ^ (n - 1) /
        sphereRadialCosAngle c K u) ∂(volume : Measure E).toSphere := by
    have hstep1 : μHE[n - 1] (frontier K) =
        ∫⁻ y in range Φ, ENNReal.ofReal (w ‖y‖ ^ (n - 1)) ∂μHE[n - 1] := by
      rw [← hfr_eq, euclideanHausdorffMeasure_sphereStereoInv_image hc (n - 1) hΦ_cpt]
    rw [hstep1, weighted_radial_frontier_lintegral hn hKc hconv h0c hKR hh_pos hh_deriv hh'_cont]
    refine lintegral_congr_ae ?_
    filter_upwards [Convex.ae_differentiableAt_radialExt hKc hconv h0c] with u hd
    set t := Convex.radialFun K' (u : E); set gnorm := ‖fderiv ℝ (Convex.radialExt K') (u : E)‖
    have ht : 0 < t :=
      Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
    set s := Real.sqrt (1 + t ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have h1s : 0 < 1 + s := by linarith
    have hsn : curvatureSine c (sphereRadialFun c K u) = t / (Real.sqrt c * s) := by
      rw [curvatureSine_of_pos hc, sphereRadialFun_def, mul_div_cancel₀ _ hk.ne', Real.sin_arctan]
      ring
    have hwh : w (h t) = (1 + s) / (Real.sqrt c * s) := by
      dsimp only [w, h]
      rw [show 1 + (t / (1 + s)) ^ 2 = 2 * s / (1 + s) by field_simp [h1s.ne']; linarith [hs2]]
      field_simp [hk.ne', hs.ne', h1s.ne']
    rw [sphereRadialCosAngle_of_differentiableAt hd, hsn, hwh]; congr 1
    have hsq : Real.sqrt ((t / (1 + s)) ^ 2 + (1 / (s * (1 + s))) ^ 2 * gnorm ^ 2) =
        Real.sqrt (t ^ 2 * (1 + t ^ 2) + gnorm ^ 2) / (s * (1 + s)) := by
      rw [show (t / (1 + s)) ^ 2 + (1 / (s * (1 + s))) ^ 2 * gnorm ^ 2 =
          (t ^ 2 * (1 + t ^ 2) + gnorm ^ 2) / (s * (1 + s)) ^ 2 by
        field_simp [hs.ne', h1s.ne']; nlinarith [hs2],
        Real.sqrt_div (by positivity), Real.sqrt_sq (mul_pos hs h1s).le]
    change ((1 + s) / (Real.sqrt c * s)) ^ (n - 1) * (t / (1 + s)) ^ (n - 2) *
        Real.sqrt ((t / (1 + s)) ^ 2 + (1 / (s * (1 + s))) ^ 2 * gnorm ^ 2) =
      (t / (Real.sqrt c * s)) ^ (n - 1) / (s * t / Real.sqrt (t ^ 2 * (1 + t ^ 2) + gnorm ^ 2))
    rw [hsq, div_pow, div_pow, div_pow,
      show (1 + s) ^ (n - 1) = (1 + s) ^ (n - 2) * (1 + s) by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ],
      show t ^ (n - 1) = t ^ (n - 2) * t by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]
    have hrad_pos : 0 < Real.sqrt (t ^ 2 * (1 + t ^ 2) + gnorm ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    field_simp [hk.ne', hs.ne', h1s.ne', ht.ne', hrad_pos.ne']
  have hf_meas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦
      curvatureSine c (sphereRadialFun c K u) ^ (n - 1) / sphereRadialCosAngle c K u) := by
    have hrad_cont := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).continuous_radialFun
    have hcos_meas : Measurable (sphereRadialCosAngle c K) := by
      rw [funext (sphereRadialCosAngle_def c K)]
      refine Measurable.ite ((measurableSet_of_differentiableAt ℝ (Convex.radialExt K')).preimage
        measurable_subtypeVal) ?_ measurable_const
      have hfd : Measurable (fun u : Metric.sphere (0 : E) 1 ↦
          ‖fderiv ℝ (Convex.radialExt K') (u : E)‖) :=
        ((measurable_fderiv ℝ (Convex.radialExt K')).comp measurable_subtypeVal).norm
      exact (((measurable_const.add (hrad_cont.measurable.pow_const 2)).sqrt).mul
        hrad_cont.measurable).div ((((hrad_cont.measurable.pow_const 2).mul
          (measurable_const.add (hrad_cont.measurable.pow_const 2))).add (hfd.pow_const 2)).sqrt)
    exact ((((contDiff_curvatureSine c).continuous.measurable).comp
      ((Real.continuous_arctan.comp hrad_cont).measurable.div_const _)).pow_const (n - 1)).div
      hcos_meas
  have hf_nn : ∀ u : Metric.sphere (0 : E) 1,
      0 ≤ curvatureSine c (sphereRadialFun c K u) ^ (n - 1) /
        sphereRadialCosAngle c K u := fun u ↦ by
    have hρ := sphereRadialFun_pos_and_lt hc hK h0 hhemi u
    have hsn := curvatureSine_pos hρ.1 fun _ ↦ hρ.2.trans (by
      rw [div_lt_div_iff₀ (mul_pos two_pos hk) hk]; nlinarith [Real.pi_pos])
    exact div_nonneg (pow_nonneg hsn.le _) (sphereRadialCosAngle_pos_and_le_one hK h0 hhemi u).1.le
  have hint : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      curvatureSine c (sphereRadialFun c K u) ^ (n - 1) / sphereRadialCosAngle c K u)
      (volume : Measure E).toSphere := by
    refine ((Convex.integrable_radial_surface_density hn hKc hconv h0c).const_mul
      ((1 / Real.sqrt c) ^ (n - 1))).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn u)]; set t := Convex.radialFun K' (u : E)
    have ht : 0 < t :=
      Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
    set s := Real.sqrt (1 + t ^ 2); have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
    have hsn : curvatureSine c (sphereRadialFun c K u) = t / (Real.sqrt c * s) := by
      rw [curvatureSine_of_pos hc, sphereRadialFun_def, mul_div_cancel₀ _ hk.ne', Real.sin_arctan]
      ring
    have hcos_ge : Convex.radialCosAngle K' u ≤ sphereRadialCosAngle c K u := by
      rw [Convex.radialCosAngle_def, sphereRadialCosAngle_def]; split_ifs with hd
      · set gn := ‖fderiv ℝ (Convex.radialExt K') (u : E)‖
        change t / Real.sqrt (t ^ 2 + gn ^ 2) ≤ s * t / Real.sqrt (t ^ 2 * (1 + t ^ 2) + gn ^ 2)
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]; nlinarith [mul_nonneg (sq_nonneg (t ^ 2)) (sq_nonneg gn)]
      · exact le_rfl
    have hsn_le : curvatureSine c (sphereRadialFun c K u) ≤ t / Real.sqrt c := by
      rw [hsn]; exact div_le_div_of_nonneg_left ht.le hk (le_mul_of_one_le_right hk.le hs1)
    calc curvatureSine c (sphereRadialFun c K u) ^ (n - 1) / sphereRadialCosAngle c K u
        ≤ (t / Real.sqrt c) ^ (n - 1) / Convex.radialCosAngle K' u :=
          div_le_div₀ (pow_nonneg (div_nonneg ht.le hk.le) _)
            (pow_le_pow_left₀ (by rw [hsn]; positivity) hsn_le _)
            (Convex.radialCosAngle_pos hKc h0c u) hcos_ge
      _ = (1 / Real.sqrt c) ^ (n - 1) * (t ^ (n - 1) / Convex.radialCosAngle K' u) := by
          rw [div_pow, div_pow, one_pow]; ring
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn)]

/-! ### Spherical Radial Angle Comparison -/

private lemma dist_northPole_le_sub_of_closedBall_subset_sphereLambdaBall {n : ℕ} {c lam r : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hr : AdmissibleRadius c lam r) {z : SphereSpace n c}
    (hsub : Metric.closedBall (SphereSpace.northPole : SphereSpace n c) r ⊆
      sphereLambdaBall c lam z) :
    dist (SphereSpace.northPole : SphereSpace n c) z ≤ sphereLambdaRadius c lam - r := by
  let E := EuclideanSpace ℝ (Fin n); let F := EuclideanSpace ℝ (Fin (n + 1))
  have hk := Real.sqrt_pos.mpr hc; obtain ⟨hr_pos, hr_lt⟩ := (admissibleRadius_iff c lam r).mp hr
  have hr_lt_R : r < sphereLambdaRadius c lam := by
    have h := hr_lt (by positivity)
    rwa [lambdaBallRadius_def, ite_eq_left hc, ← sphereLambdaRadius_def] at h
  have hR_pos := sphereLambdaRadius_pos hc hlam
  have hR_lt := sphereLambdaRadius_lt_pi_div_two_sqrt (lam := lam) hc
  have hR_lt_pi : Real.sqrt c * sphereLambdaRadius c lam < Real.pi / 2 := by
    have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hR_lt; linarith
  by_cases hzn : z = SphereSpace.northPole
  · rw [hzn, dist_self]; linarith
  by_cases hza : z = -SphereSpace.northPole
  · exfalso; have hd := mem_sphereLambdaBall.mp (hsub (mem_closedBall_self hr_pos.le))
    rw [hza, SphereSpace.dist_eq_of_pos hc, SphereSpace.coe_val_neg, inner_neg_right,
      real_inner_self_eq_norm_sq, SphereSpace.norm_val, one_pow, Real.arccos_neg_one] at hd
    have := (div_le_iff₀ hk).mp hd; linarith [Real.pi_pos]
  set p : E := projFirst n z.val
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hdec := vec_decomp_last (z.val : F)
    rw [show projFirst n z.val = 0 from h0,
      show sphereEquatorialLift (0 : E) = 0 from (embedFirst n).map_zero, zero_add] at hdec
    have h1 := congrArg norm hdec
    rw [z.norm_val, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
    rcases (abs_eq zero_le_one).mp h1.symm with h1 | h1
    · exact hzn (SphereSpace.ext (Subtype.ext
        (by rw [hdec, h1, one_smul, SphereSpace.coe_val_northPole])))
    · exact hza (SphereSpace.ext (Subtype.ext
        (by rw [hdec, h1, neg_one_smul, SphereSpace.coe_val_neg, SphereSpace.coe_val_northPole])))
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  let v : Metric.sphere (0 : E) 1 := ⟨-(‖p‖⁻¹ • p), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']⟩
  set q := sphereNorthExp c r v
  have hqz : dist q z ≤ sphereLambdaRadius c lam :=
    mem_sphereLambdaBall.mp (hsub (mem_closedBall.mpr (by
      rw [dist_comm, dist_northPole_sphereNorthExp hc hr_pos.le (hr_lt_R.le.trans (hR_lt.le.trans
        (by rw [div_le_div_iff₀ (mul_pos two_pos hk) hk]; nlinarith [Real.pi_pos])))])))
  have hinner_qz : ⟪(q.val : F), (z.val : F)⟫ =
      Real.cos (Real.sqrt c * r +
        Real.sqrt c * dist (SphereSpace.northPole : SphereSpace n c) z) := by
    have hcos_nz := SphereSpace.cos_sqrt_mul_dist hc (SphereSpace.northPole : SphereSpace n c) z
    rw [SphereSpace.coe_val_northPole, inner_single_last_left] at hcos_nz
    have hsin_nz : Real.sin (Real.sqrt c * dist (SphereSpace.northPole : SphereSpace n c) z) =
        ‖p‖ := (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk.le dist_nonneg)
      ((le_div_iff₀' hk).mp
        (SphereSpace.dist_le_pi_div_sqrt hc (SphereSpace.northPole : SphereSpace n c) z)))
      (norm_nonneg _)).mp (by
      have hsc := Real.sin_sq_add_cos_sq
        (Real.sqrt c * dist (SphereSpace.northPole : SphereSpace n c) z)
      rw [hcos_nz] at hsc; linarith [pyth_projFirst_last z])
    rw [Real.cos_add, hcos_nz, hsin_nz, coe_val_sphereNorthExp, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_single_last_left]
    have hvp : ⟪sphereEquatorialLift (v : E), (z.val : F)⟫ = -‖p‖ := by
      rw [vec_decomp_last (z.val : F), inner_add_right, inner_smul_right, inner_lift_northPole,
        mul_zero, add_zero, inner_sphereEquatorialLift]
      change ⟪-(‖p‖⁻¹ • p), p⟫ = -‖p‖
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hp_pos.ne']
    rw [hvp]; ring
  have hcos_ge : Real.cos (Real.sqrt c * sphereLambdaRadius c lam) ≤
      Real.cos (Real.sqrt c * r +
        Real.sqrt c * dist (SphereSpace.northPole : SphereSpace n c) z) := by
    rw [← hinner_qz, ← SphereSpace.cos_sqrt_mul_dist hc q z]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hk.le dist_nonneg,
        (mul_le_mul_of_nonneg_left hqz hk.le).trans (by linarith [Real.pi_pos])⟩
      ⟨mul_nonneg hk.le hR_pos.le, by linarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left hqz hk.le)
  have hdnz_le : dist (SphereSpace.northPole : SphereSpace n c) z ≤ sphereLambdaRadius c lam :=
    mem_sphereLambdaBall.mp (hsub (mem_closedBall_self hr_pos.le))
  have hle_ang := (Real.strictAntiOn_cos.le_iff_ge
    ⟨mul_nonneg hk.le hR_pos.le, by linarith [Real.pi_pos]⟩
    ⟨by have := dist_nonneg (x := (SphereSpace.northPole : SphereSpace n c)) (y := z); positivity,
     by have := (mul_lt_mul_of_pos_left hr_lt_R hk).trans hR_lt_pi
        have := (mul_le_mul_of_nonneg_left hdnz_le hk.le).trans_lt hR_lt_pi; linarith⟩).mp hcos_ge
  nlinarith

private lemma sphereRadial_first_order_orth {n : ℕ} {c ρ t : ℝ}
    {K : Set (SphereSpace n c)} (hKc : IsCompact (sphereGnomonicNorth '' K))
    (h0c : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (sphereGnomonicNorth '' K))
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hd : DifferentiableAt ℝ (Convex.radialExt (sphereGnomonicNorth '' K))
      (u : EuclideanSpace ℝ (Fin n)))
    (ht_eq : Convex.radialFun (sphereGnomonicNorth '' K) (u : EuclideanSpace ℝ (Fin n)) = t)
    (ht : 0 < t) (hcos_ρ : Real.cos (Real.sqrt c * ρ) = 1 / Real.sqrt (1 + t ^ 2))
    (hsin_ρ : Real.sin (Real.sqrt c * ρ) = t / Real.sqrt (1 + t ^ 2))
    {w : EuclideanSpace ℝ (Fin (n + 1))} {μ : ℝ}
    (hw_ge : ∀ y ∈ K, μ ≤ ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), w⟫)
    (hx_eq : ⟪((sphereNorthExp c ρ u).val : EuclideanSpace ℝ (Fin (n + 1))), w⟫ = μ)
    {v : EuclideanSpace ℝ (Fin n)} (huv : ⟪(u : EuclideanSpace ℝ (Fin n)), v⟫ = 0) :
    let s := Real.sqrt (1 + t ^ 2)
    let g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (Convex.radialExt (sphereGnomonicNorth '' K)) (u : EuclideanSpace ℝ (Fin n)))
    let e_r : EuclideanSpace ℝ (Fin (n + 1)) :=
      -Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
        Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : EuclideanSpace ℝ (Fin n))
    (t / s) * ⟪sphereEquatorialLift v, w⟫ - (1 / s ^ 2) * ⟪g, v⟫ * (-⟪e_r, w⟫) = 0 := by
  let E := EuclideanSpace ℝ (Fin n); let F := EuclideanSpace ℝ (Fin (n + 1))
  set K' := sphereGnomonicNorth '' K; set s := Real.sqrt (1 + t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Convex.radialExt K') (u : E))
  set e_r : F := -Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
      Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : E)
  let γ : ℝ → E := fun τ ↦ (u : E) + τ • v
  let ycurve : ℝ → E := fun τ ↦ Convex.radialExt K' (γ τ) • (‖γ τ‖⁻¹ • γ τ)
  let φ : ℝ → ℝ := fun τ ↦ ⟪((sphereGnomonicNorthInv (c := c) (ycurve τ)).val : F), w⟫
  have hγ0 : γ 0 = (u : E) := by simp [γ]
  have hγn0 : ‖γ 0‖ = 1 := by rw [hγ0]; exact norm_eq_of_mem_sphere u
  have hγd : HasDerivAt γ v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (u : E)
  have hψd : HasDerivAt (fun τ ↦ ‖γ τ‖⁻¹ • γ τ) v 0 := by
    have h1 : HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) 0 0 := by simpa [hγ0, huv] using hγd.norm_sq
    have h2 : HasDerivAt (fun τ ↦ ‖γ τ‖) 0 0 := by
      simpa [zero_div] using (h1.sqrt (by rw [hγn0]; norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (Real.sqrt_sq (norm_nonneg (γ τ))).symm)
    have h3 : HasDerivAt (fun τ ↦ ‖γ τ‖⁻¹) 0 0 :=
      (h2.inv (by rw [hγn0]; norm_num)).congr_deriv (by simp)
    exact (h3.smul hγd).congr_deriv (by simp [hγn0])
  have hρd : HasDerivAt (fun τ ↦ Convex.radialExt K' (γ τ)) ⟪g, v⟫ 0 := by
    have hd0 : HasFDerivAt (Convex.radialExt K')
        (fderiv ℝ (Convex.radialExt K') (u : E)) (γ 0) := by rw [hγ0]; exact hd.hasFDerivAt
    have h1 := hd0.comp_hasDerivAt 0 hγd; rwa [← InnerProductSpace.toDual_symm_apply] at h1
  have hy0 : ycurve 0 = t • (u : E) := by simp [ycurve, hγ0, ht_eq]
  have hyd : HasDerivAt ycurve (⟪g, v⟫ • (u : E) + t • v) 0 :=
    (hρd.smul hψd).congr_deriv (by simp [hγ0, ht_eq, add_comm])
  have hyn0 : ‖ycurve 0‖ = t := by rw [hy0, norm_smul_unit ht.le u]
  have hnsq_d : HasDerivAt (fun τ ↦ 1 + ‖ycurve τ‖ ^ 2) (2 * t * ⟪g, v⟫) 0 := by
    have h1 := hyd.norm_sq.const_add 1
    rw [hy0, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one, huv, mul_zero, mul_zero, add_zero] at h1
    exact h1.congr_deriv (by ring)
  have hinv_s : HasDerivAt (fun τ ↦ (Real.sqrt (1 + ‖ycurve τ‖ ^ 2))⁻¹)
      (-(t * ⟪g, v⟫ / s ^ 3)) 0 := by
    have hsq_d : HasDerivAt (fun τ ↦ Real.sqrt (1 + ‖ycurve τ‖ ^ 2)) (t * ⟪g, v⟫ / s) 0 :=
      (hnsq_d.sqrt (by positivity)).congr_deriv (by
        rw [hyn0]; change 2 * t * ⟪g, v⟫ / (2 * s) = t * ⟪g, v⟫ / s; field_simp [hs.ne'])
    exact (hsq_d.inv (by rw [hyn0]; exact hs.ne')).congr_deriv (by
      rw [hyn0]; change -(t * ⟪g, v⟫ / s) / s ^ 2 = -(t * ⟪g, v⟫ / s ^ 3); field_simp [hs.ne'])
  have hsph_d : HasDerivAt (fun τ ↦ ((sphereGnomonicNorthInv (c := c) (ycurve τ)).val : F))
      ((t / s) • sphereEquatorialLift v + ((1 / s ^ 2) * ⟪g, v⟫) • e_r) 0 := by
    have hemb_d :
        HasDerivAt (fun τ ↦ sphereEquatorialLift (ycurve τ) + EuclideanSpace.single (Fin.last n) 1)
          (sphereEquatorialLift (⟪g, v⟫ • (u : E) + t • v)) 0 :=
      ((embedFirst n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hyd).add_const _
    refine (hinv_s.smul hemb_d).congr_deriv ?_
    rw [hyn0, hy0, lift_add, lift_smul, lift_smul, lift_smul]
    change s⁻¹ • (⟪g, v⟫ • sphereEquatorialLift (u : E) + t • sphereEquatorialLift v) +
      (-(t * ⟪g, v⟫ / s ^ 3)) •
        (t • sphereEquatorialLift (u : E) + EuclideanSpace.single (Fin.last n) 1) =
      (t / s) • sphereEquatorialLift v + ((1 / s ^ 2) * ⟪g, v⟫) •
        (-Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
          Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : E))
    rw [hcos_ρ, hsin_ρ, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul]
    calc (s⁻¹ * ⟪g, v⟫) • sphereEquatorialLift (u : E) + (s⁻¹ * t) • sphereEquatorialLift v +
          ((-(t * ⟪g, v⟫ / s ^ 3) * t) • sphereEquatorialLift (u : E) +
            (-(t * ⟪g, v⟫ / s ^ 3)) • EuclideanSpace.single (Fin.last n) 1)
        = (s⁻¹ * t) • sphereEquatorialLift v +
          ((-(t * ⟪g, v⟫ / s ^ 3)) • EuclideanSpace.single (Fin.last n) 1 +
            (s⁻¹ * ⟪g, v⟫ + -(t * ⟪g, v⟫ / s ^ 3) * t) • sphereEquatorialLift (u : E)) := by
            rw [add_smul]; abel
      _ = _ := by
          rw [show s⁻¹ * t = t / s by ring,
            show s⁻¹ * ⟪g, v⟫ + -(t * ⟪g, v⟫ / s ^ 3) * t = 1 / s ^ 2 * ⟪g, v⟫ * (1 / s) by
              field_simp [hs.ne']; linear_combination ⟪g, v⟫ * hs2,
            show -(t * ⟪g, v⟫ / s ^ 3) = 1 / s ^ 2 * ⟪g, v⟫ * -(t / s) by field_simp [hs.ne']]
  have hφ_d : HasDerivAt φ
      ((t / s) * ⟪sphereEquatorialLift v, w⟫ - (1 / s ^ 2) * ⟪g, v⟫ * (-⟪e_r, w⟫)) 0 := by
    have h1 := ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hsph_d)
    rw [show ((innerSL ℝ w : F → ℝ) ∘
        fun τ ↦ ((sphereGnomonicNorthInv (c := c) (ycurve τ)).val : F)) = φ from
      funext fun τ ↦ by simp [φ, real_inner_comm]] at h1
    exact h1.congr_deriv (by
      simp only [innerSL_apply_apply, inner_add_right, real_inner_smul_right, real_inner_comm w]
      ring)
  have hmin : IsLocalMin φ 0 := by
    filter_upwards [hγd.continuousAt.eventually (isOpen_ne.mem_nhds
      (by rw [hγ0]; exact ne_zero_of_mem_unit_sphere u))] with τ hτ
    rcases (show ycurve τ ∈ K' by
      dsimp only [ycurve]; rw [Convex.radialExt_def]
      exact Convex.radialFun_smul_mem hKc (interior_subset h0c)
        (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hτ)) hτ)) with ⟨p, hpK, hpeq⟩
    have hinv0 : sphereGnomonicNorthInv (c := c) (t • (u : E)) = sphereNorthExp c ρ u := by
      apply SphereSpace.ext; apply Subtype.ext
      rw [coe_sphereGnomonicNorthInv, coe_val_sphereNorthExp, hcos_ρ, hsin_ρ,
        norm_smul_unit ht.le u, lift_smul, smul_add, smul_smul,
        add_comm (((Real.sqrt (1 + t ^ 2))⁻¹ * t) • sphereEquatorialLift (u : E))]
      congr 1 <;> congr 1 <;> ring
    dsimp only [φ]
    rw [hy0, hinv0, hx_eq, ← hpeq, sphereGnomonicNorthInv_gnomonic (hhemi p hpK)]
    exact hw_ge p hpK
  exact hmin.hasDerivAt_eq_zero hφ_d

private lemma sphereRadial_support_decomp {n : ℕ} {c ρ t μ : ℝ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {g : EuclideanSpace ℝ (Fin n)} (hgu : ⟪g, (u : EuclideanSpace ℝ (Fin n))⟫ = 0)
    (ht : 0 < t) {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hx_eq : ⟪((sphereNorthExp c ρ u).val : EuclideanSpace ℝ (Fin (n + 1))), w⟫ = μ)
    (horth : ∀ v : EuclideanSpace ℝ (Fin n), ⟪(u : EuclideanSpace ℝ (Fin n)), v⟫ = 0 →
      (t / Real.sqrt (1 + t ^ 2)) * ⟪sphereEquatorialLift v, w⟫ -
        (1 / Real.sqrt (1 + t ^ 2) ^ 2) * ⟪g, v⟫ *
          (-⟪-Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
            Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : EuclideanSpace ℝ (Fin n)), w⟫)
        = 0) :
    let s := Real.sqrt (1 + t ^ 2)
    let e_r : EuclideanSpace ℝ (Fin (n + 1)) :=
      -Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
        Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : EuclideanSpace ℝ (Fin n))
    let X := -⟪e_r, w⟫
    w (Fin.last n) = μ * Real.cos (Real.sqrt c * ρ) + X * Real.sin (Real.sqrt c * ρ) ∧
    ‖w‖ ^ 2 = μ ^ 2 + X ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n); let F := EuclideanSpace ℝ (Fin (n + 1))
  set s := Real.sqrt (1 + t ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set x := sphereNorthExp c ρ u
  set e_r : F := -Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
      Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : E)
  set X : ℝ := -⟪e_r, w⟫
  have hx_er : ⟪(x.val : F), e_r⟫ = 0 := by
    rw [coe_val_sphereNorthExp]
    simp only [e_r, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, PiLp.norm_single, norm_sphereEquatorialLift,
      norm_eq_of_mem_sphere u, inner_lift_northPole, inner_northPole_lift, norm_one]; ring
  have her_norm : ‖e_r‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      inner_northPole_lift, norm_smul, norm_smul, PiLp.norm_single, norm_sphereEquatorialLift,
      norm_eq_of_mem_sphere u]; simp [Real.sin_sq_add_cos_sq])
  have horth_xe : ∀ v : E, ⟪(u : E), v⟫ = 0 →
      ⟪sphereEquatorialLift v, (x.val : F)⟫ = 0 ∧ ⟪sphereEquatorialLift v, e_r⟫ = 0 := by
    intro v huv; have hvu : ⟪v, (u : E)⟫ = 0 := by rw [real_inner_comm]; exact huv
    exact ⟨by rw [coe_val_sphereNorthExp]; simp only [inner_add_right, real_inner_smul_right,
        inner_lift_northPole, inner_sphereEquatorialLift, hvu]; ring,
      by simp only [e_r, inner_add_right, real_inner_smul_right, inner_lift_northPole,
        inner_sphereEquatorialLift, hvu]; ring⟩
  have hxg_er := horth_xe g (by rw [real_inner_comm]; exact hgu)
  have hxg : ⟪(x.val : F), sphereEquatorialLift g⟫ = 0 := by rw [real_inner_comm]; exact hxg_er.1
  have herg : ⟪e_r, sphereEquatorialLift g⟫ = 0 := by rw [real_inner_comm]; exact hxg_er.2
  have hw_decomp : w = μ • (x.val : F) - X • e_r + (X / (t * s)) • sphereEquatorialLift g := by
    set d : F := w - (μ • (x.val : F) - X • e_r + (X / (t * s)) • sphereEquatorialLift g)
    have hdx : ⟪(x.val : F), d⟫ = 0 := by
      simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, x.norm_val, hx_er, hxg, hx_eq]; ring
    have hder : ⟪e_r, d⟫ = 0 := by
      have herx : ⟪e_r, (x.val : F)⟫ = 0 := by rw [real_inner_comm]; exact hx_er
      simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right, herx,
        real_inner_self_eq_norm_sq, her_norm, herg, show ⟪e_r, w⟫ = -X by dsimp only [X]; ring]
      ring
    have hdv : ∀ v : E, ⟪(u : E), v⟫ = 0 → ⟪sphereEquatorialLift v, d⟫ = 0 := fun v huv ↦ by
      have hv := horth_xe v huv
      simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right, hv.1, hv.2,
        inner_sphereEquatorialLift]; rw [real_inner_comm g v]
      have h1 : (t / s) * ⟪sphereEquatorialLift v, w⟫ = (1 / s ^ 2) * ⟪g, v⟫ * X := by
        linarith [horth v huv]
      have hmul : ⟪sphereEquatorialLift v, w⟫ = X / (t * s) * ⟪g, v⟫ := by
        calc ⟪sphereEquatorialLift v, w⟫ = (t / s)⁻¹ * ((t / s) * ⟪sphereEquatorialLift v, w⟫) :=
              (inv_mul_cancel_left₀ (div_pos ht hs).ne' _).symm
          _ = (t / s)⁻¹ * ((1 / s ^ 2) * ⟪g, v⟫ * X) := by rw [h1]
          _ = X / (t * s) * ⟪g, v⟫ := by field_simp [ht.ne', hs.ne']
      linarith
    have hd_all : ∀ a : F, ⟪a, d⟫ = 0 := fun a ↦ by
      set v₀ : E := projFirst n a - ⟪(u : E), projFirst n a⟫ • (u : E)
      have hv₀u : ⟪(u : E), v₀⟫ = 0 := by
        simp [v₀, inner_sub_right, real_inner_smul_right, norm_eq_of_mem_sphere u]
      have ha_dec : a = sphereEquatorialLift v₀ +
          (Real.cos (Real.sqrt c * ρ) * a (Fin.last n) +
            Real.sin (Real.sqrt c * ρ) * ⟪(u : E), projFirst n a⟫) • (x.val : F) +
          (-Real.sin (Real.sqrt c * ρ) * a (Fin.last n) +
            Real.cos (Real.sqrt c * ρ) * ⟪(u : E), projFirst n a⟫) • e_r := by
        have hp : sphereEquatorialLift (projFirst n a) =
            sphereEquatorialLift v₀ + ⟪(u : E), projFirst n a⟫ • sphereEquatorialLift (u : E) := by
          dsimp only [v₀]; rw [lift_sub, lift_smul]; abel
        have htrig := Real.sin_sq_add_cos_sq (Real.sqrt c * ρ)
        conv_lhs => rw [vec_decomp_last a, hp]
        rw [coe_val_sphereNorthExp]
        set α := a (Fin.last n); set β := ⟪(u : E), projFirst n a⟫
        set C := Real.cos (Real.sqrt c * ρ); set S := Real.sin (Real.sqrt c * ρ)
        simp only [e_r, smul_add, smul_smul]
        calc sphereEquatorialLift v₀ + β • sphereEquatorialLift (u : E) +
              α • EuclideanSpace.single (Fin.last n) 1
            = sphereEquatorialLift v₀ + ((C * α + S * β) * S + (-S * α + C * β) * C) •
                sphereEquatorialLift (u : E) + ((C * α + S * β) * C + (-S * α + C * β) * (-S)) •
                EuclideanSpace.single (Fin.last n) 1 := by
                  rw [show (C * α + S * β) * C + (-S * α + C * β) * (-S) = α by
                        linear_combination α * htrig,
                      show (C * α + S * β) * S + (-S * α + C * β) * C = β by
                        linear_combination β * htrig]
          _ = _ := by rw [add_smul, add_smul]; abel
      rw [ha_dec]; simp only [inner_add_left, real_inner_smul_left, hdv v₀ hv₀u, hdx, hder]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd_all d))
  refine ⟨?_, ?_⟩
  · change w (Fin.last n) = μ * Real.cos (Real.sqrt c * ρ) + X * Real.sin (Real.sqrt c * ρ)
    have her_last : ⟪e_r, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫ =
        -Real.sin (Real.sqrt c * ρ) := by
      dsimp only [e_r]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        PiLp.norm_single, norm_one, one_pow, inner_lift_northPole]; ring
    rw [← inner_northPole_eq_last, hw_decomp, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_lift_northPole, inner_northPole_eq_last,
      sphereNorthExp_last, her_last]; ring
  · have hsq : ‖μ • (x.val : F) - X • e_r‖ ^ 2 = μ ^ 2 + X ^ 2 := by
      rw [@norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hx_er, norm_smul,
        norm_smul, x.norm_val, her_norm, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
        sq_abs, sq_abs]; ring
    have hinner_g : ⟪μ • (x.val : F) - X • e_r, (X / (t * s)) • sphereEquatorialLift g⟫ = 0 := by
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, hxg, herg]; ring
    change ‖w‖ ^ 2 = μ ^ 2 + X ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2
    conv_lhs => rw [hw_decomp]
    rw [@norm_add_sq_real, hsq, hinner_g, norm_smul, norm_sphereEquatorialLift,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- **Spherical radial angle comparison (`Eq:ModelRAC`, $c > 0$)**: if $K \subseteq \mathbb{S}^n(c)$
is a spherical convex body in the open northern hemisphere satisfying
$\overline{B}(\mathrm{northPole}, r) \subseteq K \subseteq \mathrm{sphereLambdaBall}\,c\,\lambda\,z$
for $\lambda > 0$ and admissible $r$ ($0 < r < R_\lambda$), and at a differentiability point
$u \in S^{n-1}$ of `radialExt (sphereGnomonicNorth '' K)` the boundary point
$x = \mathrm{sphereNorthExp}\,c\,\rho_K(u)\,u$ lies on the bounding sphere
$\mathrm{dist}(x, z) = R_\lambda$, then for $\theta \in [0, \theta_{\max}]$ with
$\ell_r(\theta) = \rho_K(u)$ we have `cosPhi c lam r θ ≤ sphereRadialCosAngle c K u`. -/
theorem sphereRadialCosAngle_ge_cosPhi {n : ℕ} {c lam r θ : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hr : AdmissibleRadius c lam r)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam r)
    {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (hhemi : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))⟫)
    {z : SphereSpace n c}
    (hrK : Metric.closedBall (SphereSpace.northPole : SphereSpace n c) r ⊆ K)
    (hKz : K ⊆ sphereLambdaBall c lam z)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hd : DifferentiableAt ℝ (Convex.radialExt (sphereGnomonicNorth '' K))
      (u : EuclideanSpace ℝ (Fin n)))
    (hbd : dist (sphereNorthExp c (sphereRadialFun c K u) u) z = sphereLambdaRadius c lam)
    (hlen : radialLen c lam r θ = sphereRadialFun c K u) :
    cosPhi c lam r θ ≤ sphereRadialCosAngle c K u := by
  let E := EuclideanSpace ℝ (Fin n); let F := EuclideanSpace ℝ (Fin (n + 1))
  have hk := Real.sqrt_pos.mpr hc; obtain ⟨hr_pos, hr_lt⟩ := (admissibleRadius_iff c lam r).mp hr
  have hr_lt_R : r < sphereLambdaRadius c lam := by
    have h := hr_lt (by positivity)
    rwa [lambdaBallRadius_def, ite_eq_left hc, ← sphereLambdaRadius_def] at h
  have h0 : (SphereSpace.northPole : SphereSpace n c) ∈ interior K :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds _ hr_pos) hrK)
  obtain ⟨hKc, _, h0c⟩ := isCompact_convex_zero_mem_interior_sphereGnomonicNorth hK h0 hhemi
  set K' := sphereGnomonicNorth '' K; set ρ := sphereRadialFun c K u
  have hρ := sphereRadialFun_pos_and_lt hc hK h0 hhemi u
  set t := Convex.radialFun K' (u : E)
  have ht : 0 < t :=
    Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  set s := Real.sqrt (1 + t ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hcos_ρ : Real.cos (Real.sqrt c * ρ) = 1 / s := by
    rw [show ρ = Real.arctan t / Real.sqrt c from sphereRadialFun_def c K u,
      mul_div_cancel₀ _ hk.ne', Real.cos_arctan]
  have hsin_ρ : Real.sin (Real.sqrt c * ρ) = t / s := by
    rw [show ρ = Real.arctan t / Real.sqrt c from sphereRadialFun_def c K u,
      mul_div_cancel₀ _ hk.ne', Real.sin_arctan]
  set μ := lam / Real.sqrt c; have hμ : 0 < μ := div_pos hlam hk
  have hR_lt := sphereLambdaRadius_lt_pi_div_two_sqrt (lam := lam) hc
  have h1μ : 1 + (Real.sqrt c / lam) ^ 2 = (1 + μ ^ 2) / μ ^ 2 := by
    dsimp only [μ]; field_simp [hk.ne', hlam.ne']; ring
  have hcos_R : Real.cos (Real.sqrt c * sphereLambdaRadius c lam) = μ / Real.sqrt (1 + μ ^ 2) := by
    rw [sphereLambdaRadius_def, mul_div_cancel₀ _ hk.ne', Real.cos_arctan, h1μ,
      Real.sqrt_div (by positivity), Real.sqrt_sq hμ.le]; field_simp [hμ.ne']
  have hsin_R : Real.sin (Real.sqrt c * sphereLambdaRadius c lam) = 1 / Real.sqrt (1 + μ ^ 2) := by
    rw [sphereLambdaRadius_def, mul_div_cancel₀ _ hk.ne', Real.sin_arctan, h1μ,
      Real.sqrt_div (by positivity), Real.sqrt_sq hμ.le]
    dsimp only [μ]; field_simp [hk.ne', hlam.ne']
  set w : F := Real.sqrt (1 + μ ^ 2) • (z.val : F)
  have hw_norm : ‖w‖ ^ 2 = 1 + μ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), z.norm_val, mul_one,
      Real.sq_sqrt (by positivity)]
  have hw_ge : ∀ y ∈ K, μ ≤ ⟪(y.val : F), w⟫ := fun y hy ↦ by
    have hmem := (mem_sphereLambdaBall_iff_inner hc hlam).mp (hKz hy)
    have hsq : μ ^ 2 = lam ^ 2 / c := by dsimp only [μ]; rw [div_pow, Real.sq_sqrt hc.le]
    simpa only [w, hsq] using hmem
  have hx_eq : ⟪((sphereNorthExp c ρ u).val : F), w⟫ = μ := by
    rw [real_inner_smul_right, ← SphereSpace.cos_sqrt_mul_dist hc _ z, hbd, hcos_R,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + μ ^ 2)).ne']
  have hw_last : radialB c lam r / Real.sqrt c ≤ w (Fin.last n) := by
    have hdist_nz := dist_northPole_le_sub_of_closedBall_subset_sphereLambdaBall hc hlam hr
      (hrK.trans hKz)
    have hcos_nz := Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hk.le dist_nonneg, (mul_le_mul_of_nonneg_left hdist_nz hk.le).trans
        (by have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hR_lt; nlinarith [Real.pi_pos, hr_pos])⟩
      ⟨mul_nonneg hk.le (sub_nonneg.mpr hr_lt_R.le),
        by have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hR_lt; nlinarith [Real.pi_pos, hr_pos]⟩
      (mul_le_mul_of_nonneg_left hdist_nz hk.le)
    rw [SphereSpace.cos_sqrt_mul_dist hc, SphereSpace.coe_val_northPole, inner_single_last_left,
      mul_sub, Real.cos_sub, hcos_R, hsin_R] at hcos_nz
    rw [show w (Fin.last n) = Real.sqrt (1 + μ ^ 2) * (z.val : F) (Fin.last n) from rfl,
      radialB_def, curvatureCosine_of_pos hc, curvatureSine_of_pos hc]
    have hpos := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + μ ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hcos_nz hpos.le
    have hlhs : Real.sqrt (1 + μ ^ 2) *
        (μ / Real.sqrt (1 + μ ^ 2) * Real.cos (Real.sqrt c * r) +
          1 / Real.sqrt (1 + μ ^ 2) * Real.sin (Real.sqrt c * r)) =
        (lam * Real.cos (Real.sqrt c * r) + c * (Real.sin (Real.sqrt c * r) / Real.sqrt c)) /
          Real.sqrt c := by
      dsimp only [μ]; field_simp [hk.ne', hpos.ne']
      linear_combination Real.sin (Real.sqrt c * r) * Real.mul_self_sqrt hc.le
    linarith
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Convex.radialExt K') (u : E))
  obtain ⟨hw_last_X, hnw_sq⟩ := sphereRadial_support_decomp u
    (Convex.inner_fderiv_radialExt_self K' u) ht hx_eq fun _ huv ↦
    sphereRadial_first_order_orth hKc h0c hhemi hd rfl ht hcos_ρ hsin_ρ hw_ge hx_eq huv
  set X : ℝ := -⟪-Real.sin (Real.sqrt c * ρ) • EuclideanSpace.single (Fin.last n) 1 +
      Real.cos (Real.sqrt c * ρ) • sphereEquatorialLift (u : E), w⟫
  have hid2 := radialLen_identity_two hlam hr hθ0 hθ
    (fun hb ↦ absurd (radialB_pos_of_add_nonneg hlam (by positivity) hr) hb.not_gt)
  rw [hlen, curvatureCosine_of_pos hc, curvatureSine_of_pos hc] at hid2
  have hsn_pos : 0 < Real.sin (Real.sqrt c * ρ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hρ.1)
    (by have := (lt_div_iff₀ (mul_pos two_pos hk)).mp hρ.2; linarith [Real.pi_pos])
  have hX_ge : cosPhi c lam r θ ≤ X := by
    have h1 : radialB c lam r / Real.sqrt c ≤
        μ * Real.cos (Real.sqrt c * ρ) + X * Real.sin (Real.sqrt c * ρ) := hw_last_X ▸ hw_last
    have h2 : radialB c lam r / Real.sqrt c =
        μ * Real.cos (Real.sqrt c * ρ) + cosPhi c lam r θ * Real.sin (Real.sqrt c * ρ) := by
      rw [← hid2]; dsimp only [μ]; field_simp [hk.ne']
      linear_combination -Real.sin (Real.sqrt c * ρ) * cosPhi c lam r θ * Real.mul_self_sqrt hc.le
    nlinarith
  have hX_pos : 0 < X := lt_of_lt_of_le (cosPhi_pos hlam hr hθ0 hθ) hX_ge
  have hcos_eq_X : sphereRadialCosAngle c K u = X := by
    have h1 : X ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2 = 1 := by
      have : 1 + μ ^ 2 = μ ^ 2 + X ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2 := hw_norm ▸ hnw_sq
      linarith
    have hXsq : X ^ 2 * (t ^ 2 * (1 + t ^ 2) + ‖g‖ ^ 2) = (s * t) ^ 2 := by
      have hmul : (X ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2) * (t * s) ^ 2 = (t * s) ^ 2 := by
        rw [h1, one_mul]
      have hdiv : (X / (t * s)) ^ 2 * ‖g‖ ^ 2 * (t * s) ^ 2 = X ^ 2 * ‖g‖ ^ 2 := by
        rw [div_pow]; field_simp [ht.ne', hs.ne']
      linear_combination hmul - hdiv - X ^ 2 * t ^ 2 * hs2
    have hg_norm : ‖g‖ = ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ :=
      LinearIsometryEquiv.norm_map _ _
    have hden_pos : 0 < Real.sqrt (t ^ 2 * (1 + t ^ 2) +
        ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [sphereRadialCosAngle_of_differentiableAt hd]
    change s * t / Real.sqrt (t ^ 2 * (1 + t ^ 2) +
        ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2) = X
    rw [div_eq_iff hden_pos.ne']
    refine (sq_eq_sq₀ (mul_pos hs ht).le (mul_pos hX_pos hden_pos).le).mp ?_
    conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity), ← hg_norm]
    exact hXsq.symm
  rwa [hcos_eq_X]

/-! ### Non-Vacuity Witnesses on `SphereSpace 2 1` -/

private lemma sphereGnomonicNorth_closedBall_fin_two {R : ℝ} (hR : 0 < R) (hRlt : R < Real.pi / 2) :
    sphereGnomonicNorth '' Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.tan R) := by
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR hRlt
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have hdx : dist x SphereSpace.northPole ≤ R := mem_closedBall.mp hx
    have hcos_le : Real.cos R ≤ (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) := by
      have h := Real.strictAntiOn_cos.antitoneOn
        ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hR.le, by linarith [Real.pi_pos]⟩ hdx
      have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
      rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole, inner_northPole_eq_last] at hdist
      rwa [hdist] at h
    have hx_pos : 0 < (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) := hcosR.trans_le hcos_le
    rw [mem_closedBall_zero_iff, sphereGnomonicNorth_eq_projFirst, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    refine (sq_le_sq₀ (by positivity) htanR.le).mp ?_
    rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow,
      show Real.sin R ^ 2 = 1 - Real.cos R ^ 2 by linarith [Real.sin_sq_add_cos_sq R]]
    have hsq_le := pow_le_pow_left₀ hcosR.le hcos_le 2
    field_simp [hx_pos.ne', hcosR.ne']; nlinarith [pyth_projFirst_last x, hsq_le]
  · intro hy; rw [mem_closedBall_zero_iff] at hy
    refine ⟨sphereGnomonicNorthInv (c := 1) y, mem_closedBall.mpr ?_, sphereGnomonicNorth_inv y⟩
    have hlast : ((sphereGnomonicNorthInv (c := 1) y).val :
        EuclideanSpace ℝ (Fin 3)) (Fin.last 2) = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
      rw [← inner_northPole_eq_last, coe_sphereGnomonicNorthInv, real_inner_smul_left,
        inner_add_left, inner_lift_northPole, zero_add, real_inner_self_eq_norm_sq,
        PiLp.norm_single]; simp
    have hcos_ge : Real.cos R ≤
        ((sphereGnomonicNorthInv (c := 1) y).val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) := by
      rw [hlast]; have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [le_inv_comm₀ hcosR hs]; refine (sq_le_sq₀ hs.le (inv_nonneg.mpr hcosR.le)).mp ?_
      rw [Real.sq_sqrt (by positivity), inv_pow]
      have hy2 : ‖y‖ ^ 2 ≤ Real.tan R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [Real.tan_eq_sin_div_cos, div_pow] at hy2
      have h1 : 1 + Real.sin R ^ 2 / Real.cos R ^ 2 = (Real.cos R ^ 2)⁻¹ := by
        field_simp [hcosR.ne']; linarith [Real.sin_sq_add_cos_sq R]
      linarith
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one
      (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
    rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole, inner_northPole_eq_last] at hdist
    have hle_pi : dist (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole ≤ Real.pi := by
      simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
        (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
    rw [← hdist] at hcos_ge
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hR.le, by linarith [Real.pi_pos]⟩
      ⟨dist_nonneg, hle_pi⟩).mp hcos_ge

/-- Non-vacuity witness: for any spherical cap `closedBall northPole R ⊆ SphereSpace 2 1`
with `0 < R < π / 2`, the spherical radial angle cosine equals `1` at every direction `u ∈ S¹`. -/
theorem sphereRadialCosAngle_closedBall_fin_two {R : ℝ} (hR : 0 < R) (hRlt : R < Real.pi / 2)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereRadialCosAngle 1
        (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R) u = 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR hRlt
  have hgnom := sphereGnomonicNorth_closedBall_fin_two hR hRlt
  have heq : Convex.radialExt (Metric.closedBall (0 : E) (Real.tan R)) =ᶠ[𝓝 (u : E)]
      fun _ ↦ Real.tan R := by
    filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere u)] with x hx
    rw [Convex.radialExt_def, Convex.radialFun_closedBall htanR.le
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])]
  have hderiv : HasFDerivAt (Convex.radialExt (Metric.closedBall (0 : E) (Real.tan R)))
      (0 : E →L[ℝ] ℝ) (u : E) :=
    (hasFDerivAt_const (Real.tan R) (u : E)).congr_of_eventuallyEq heq
  rw [sphereRadialCosAngle_of_differentiableAt (hgnom ▸ hderiv.differentiableAt)]
  simp only [hgnom, hderiv.fderiv, norm_zero, zero_pow two_ne_zero, add_zero,
    Convex.radialFun_closedBall htanR.le (norm_eq_of_mem_sphere u)]
  have hden : 0 < Real.sqrt (Real.tan R ^ 2 * (1 + Real.tan R ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_one_iff_eq hden.ne']
  refine (sq_eq_sq₀ (by positivity) hden.le).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

/-- Non-vacuity witness: for any spherical cap `closedBall northPole R ⊆ SphereSpace 2 1`
with `0 < R < π / 2`, the `1`-dimensional Hausdorff measure of its boundary equals `2 π sin R`. -/
theorem euclideanHausdorffMeasure_frontier_sphere_closedBall_fin_two {R : ℝ}
    (hR : 0 < R) (hRlt : R < Real.pi / 2) :
    (μHE[1] (frontier (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R))).toReal =
      2 * Real.pi * Real.sin R := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hK : IsSphereConvexBody (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R) :=
    isSphereConvexBody_closedBall zero_lt_one hR (by simpa using hRlt) SphereSpace.northPole
  have h0 : (SphereSpace.northPole : SphereSpace 2 1) ∈
      interior (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR)
  have hhemi : ∀ x ∈ Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R,
      0 < ⟪(x.val : EuclideanSpace ℝ (Fin 3)),
        ((SphereSpace.northPole : SphereSpace 2 1).val : EuclideanSpace ℝ (Fin 3))⟫ := fun x hx ↦ by
    have hdx : dist x SphereSpace.northPole ≤ R := mem_closedBall.mp hx
    have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn
      ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hR.le, by linarith [Real.pi_pos]⟩ hdx
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
    rw [Real.sqrt_one, one_mul] at hdist; linarith
  have harea := euclideanHausdorffMeasure_frontier_sphere_eq_integral_radial (n := 2) le_rfl
    zero_lt_one hK h0 hhemi
  rw [show (2 - 1 : ℕ) = 1 from rfl] at harea; rw [harea]
  have hgnom := sphereGnomonicNorth_closedBall_fin_two hR hRlt
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR hRlt
  have hfun : (fun u : Metric.sphere (0 : E) 1 ↦
      curvatureSine 1 (sphereRadialFun 1
        (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R) u) ^ 1 /
      sphereRadialCosAngle 1
        (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) R) u) =
      fun _ ↦ Real.sin R := funext fun u ↦ by
    rw [pow_one, sphereRadialCosAngle_closedBall_fin_two hR hRlt u, div_one,
      sphereRadialFun_def, hgnom, Convex.radialFun_closedBall htanR.le (norm_eq_of_mem_sphere u),
      Real.arctan_tan (by linarith [Real.pi_pos]) hRlt, Real.sqrt_one, div_one,
      curvatureSine_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
  rw [hfun, integral_const, smul_eq_mul]
  have huniv : ((volume : Measure E).toSphere univ).toReal = 2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hsimp :
        (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi := by
      norm_num [Real.Gamma_one]
    rw [Nat.cast_ofNat, hsimp, ENNReal.toReal_ofReal (by positivity)]
  change ((volume : Measure E).toSphere univ).toReal * Real.sin R = 2 * Real.pi * Real.sin R
  rw [huniv]

end SpaceForm
