/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Hyperbolic Polar Coordinates, Volume Density, and Polar Calculus on `HypSpace m`

Global geodesic polar coordinates centered at an arbitrary pole `x₀ : HypSpace m`, hyperboloid
graph Riemannian volume density and polar integration formulas, and polar decompositions of the
Riemannian gradient and Laplace–Beltrami operator on `HypSpace m`.

## Main declarations

* `hypPolarOrigin`, `hypCenterIsom`, `hypPolarAt`, `hypPolarDir`, `hypBall`, `hypDist_hypPolarAt`,
  `hypPolarAt_hypDist_hypPolarDir`, `existsUnique_hypPolarAt`, `contMDiff_hypPolarAt`,
  `contMDiffAt_hypDist_right`, `hypBall_eq_metric_ball`.
* `map_ofWithMetric_riemannianVolume_hypSpace`, `map_hypPolarAt_eq_riemannianVolume`,
  `lintegral_hypSpace_eq_polar`, `integral_hypSpace_eq_polar`, `setIntegral_hypBall_eq_polar`.
* `hypRadialVec`, `hypRadialDeriv`, `hypRadialGrad`, `hypRadialLaplace`,
  `hypRadialDeriv_hypPolarAt`, `hypRadialLaplace_hypPolarAt`, `norm_sq_mgradient_hypPolarAt`,
  `laplaceBeltrami_hypPolarAt`, `exists_Icc_support_hypPolarAt`, `contMDiff_hypRadialDeriv`,
  `contMDiff_comp_hypDist`, `mgradient_comp_hypDist`, `laplaceBeltrami_comp_hypDist`,
  `laplaceBeltrami_hypTime_witness`, `polar_nonradial_sq_witness`.

## References

* Elvise Berchio, Debdip Ganguly, Prasun Roychowdhury, *Hardy-Rellich and second order
  Poincar\'e identities on the hyperbolic space via Bessel pairs*, arXiv:2106.03166 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Manifold MeasureTheory Metric Set Filter Topology TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Matrix Real

noncomputable section

namespace TauCeti.Mostow

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Part 1: Hyperbolic Polar Coordinates Centered at Any Pole `x₀` -/

section PolarCoordinates

variable {m : ℕ}
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- Geodesic polar parametrization of `HypSpace m` centered at `hypOrigin m`. -/
def hypPolarOrigin (r : ℝ) (θ : S) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m) (Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1))))

theorem hypPolarOrigin_def (r : ℝ) (θ : S) : hypPolarOrigin r θ =
    WithMetric.toWithMetric (hypMetric m) (Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
  (rfl)

@[simp] theorem ofWithMetric_hypPolarOrigin (r : ℝ) (θ : S) :
    (hypPolarOrigin r θ).ofWithMetric = Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1))) := (rfl)

@[simp] theorem hypPolarOrigin_zero (θ : S) : hypPolarOrigin 0 θ = hypOrigin m :=
  WithMetric.ofWithMetric_injective (by simp)

/-- Time coordinate `cosh r` of `hypPolarOrigin r θ` on the upper hyperboloid sheet. -/
theorem hypTime_hypPolarOrigin (r : ℝ) (θ : S) :
    hypTime (hypPolarOrigin r θ).ofWithMetric = Real.cosh r := by
  rw [ofWithMetric_hypPolarOrigin, hypTime_def, norm_smul, Real.norm_eq_abs,
    norm_eq_of_mem_sphere θ, mul_one, sq_abs, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos r).le]

/-- Hyperboloid lift `(cosh r, sinh r • θ)` of `hypPolarOrigin r θ`. -/
theorem hypLift_hypPolarOrigin (r : ℝ) (θ : S) : hypLift (hypPolarOrigin r θ).ofWithMetric =
    (Real.cosh r, Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
  Prod.ext (by rw [hypLift_fst]; exact hypTime_hypPolarOrigin r θ)
    (by rw [hypLift_snd, ofWithMetric_hypPolarOrigin])

/-- The canonical pure Lorentz boost isometry of `HypSpace m` mapping `hypOrigin m` to `x₀`. -/
def hypCenterIsom (x₀ : HypSpace m) : Isom (𝓡 (m + 1)) (HypSpace m) :=
  (LorentzGroup.boostTo x₀.ofWithMetric).toIsom

theorem hypCenterIsom_def (x₀ : HypSpace m) :
    hypCenterIsom x₀ = (LorentzGroup.boostTo x₀.ofWithMetric).toIsom := (rfl)

@[simp] theorem hypCenterIsom_apply (x₀ x : HypSpace m) :
    hypCenterIsom x₀ x = LorentzGroup.boostTo x₀.ofWithMetric • x := by simp [hypCenterIsom]

@[simp] theorem hypCenterIsom_symm_apply (x₀ x : HypSpace m) :
    (hypCenterIsom x₀).symm x = (LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x := by
  rw [← (hypCenterIsom x₀).symm_apply_apply ((LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x),
    hypCenterIsom_apply, smul_inv_smul]

theorem hypCenterIsom_hypOrigin_apply (x₀ : HypSpace m) :
    hypCenterIsom x₀ (hypOrigin m) = x₀ := by simp

theorem hypCenterIsom_origin_apply (x : HypSpace m) :
    hypCenterIsom (hypOrigin m) x = x := by simp

/-- Geodesic polar parametrization of `HypSpace m` centered at an arbitrary pole `x₀`. -/
def hypPolarAt (x₀ : HypSpace m) (r : ℝ) (θ : S) : HypSpace m :=
  LorentzGroup.boostTo x₀.ofWithMetric • hypPolarOrigin r θ

theorem hypPolarAt_def (x₀ : HypSpace m) (r : ℝ) (θ : S) :
    hypPolarAt x₀ r θ = LorentzGroup.boostTo x₀.ofWithMetric • hypPolarOrigin r θ := (rfl)

/-- `hypPolarAt x₀` factors as `hypCenterIsom x₀` composed with `hypPolarOrigin`. -/
theorem hypPolarAt_eq_hypCenterIsom (x₀ : HypSpace m) (r : ℝ) (θ : S) :
    hypPolarAt x₀ r θ = hypCenterIsom x₀ (hypPolarOrigin r θ) := by simp [hypPolarAt]

@[simp] theorem hypPolarAt_zero (x₀ : HypSpace m) (θ : S) : hypPolarAt x₀ 0 θ = x₀ := by
  simp [hypPolarAt]

@[simp] theorem hypPolarAt_hypOrigin (r : ℝ) (θ : S) :
    hypPolarAt (hypOrigin m) r θ = hypPolarOrigin r θ := by simp [hypPolarAt]

/-- Distance along a radial ray `r ↦ hypPolarOrigin r θ` equals `|s - t|`. -/
theorem hypDist_hypPolarOrigin (s t : ℝ) (θ : S) :
    hypDist (hypPolarOrigin s θ) (hypPolarOrigin t θ) = |s - t| :=
  Real.cosh_injOn (hypDist_nonneg _ _) (abs_nonneg _) <| by
    rw [cosh_hypDist, lorentzForm_apply, hypLift_hypPolarOrigin, hypLift_hypPolarOrigin,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ,
      one_pow, mul_one, conj_trivial, neg_sub, Real.cosh_abs, Real.cosh_sub]

/-- Distance along a radial ray `r ↦ hypPolarAt x₀ r θ` equals `|s - t|`. -/
theorem hypDist_hypPolarAt_self_dir (x₀ : HypSpace m) (s t : ℝ) (θ : S) :
    hypDist (hypPolarAt x₀ s θ) (hypPolarAt x₀ t θ) = |s - t| := by
  rw [hypPolarAt, hypPolarAt, hypDist_smul, hypDist_hypPolarOrigin]

@[simp] theorem hypDist_hypOrigin_hypPolarOrigin {r : ℝ} (hr : 0 ≤ r) (θ : S) :
    hypDist (hypOrigin m) (hypPolarOrigin r θ) = r := by
  rw [← hypPolarOrigin_zero θ, hypDist_hypPolarOrigin, zero_sub, abs_neg, abs_of_nonneg hr]

@[simp] theorem hypDist_hypPolarAt {r : ℝ} (hr : 0 ≤ r) (x₀ : HypSpace m) (θ : S) :
    hypDist x₀ (hypPolarAt x₀ r θ) = r := by
  simpa only [hypPolarAt_zero, zero_sub, abs_neg, abs_of_nonneg hr] using
    hypDist_hypPolarAt_self_dir x₀ 0 r θ

/-- Radial unit direction of `x` viewed from pole `x₀` in `S^m` (defaulting to `e₀` at `x₀`). -/
def hypPolarDir (x₀ x : HypSpace m) : S :=
  let y := ((LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x).ofWithMetric
  if hy : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']⟩

private lemma boostTo_inv_smul_ofWithMetric_eq_zero_iff (x₀ x : HypSpace m) :
    ((LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x).ofWithMetric = 0 ↔ x = x₀ := by
  rw [← ofWithMetric_hypOrigin m, WithMetric.ofWithMetric_inj, inv_smul_eq_iff,
    LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric, eq_comm]

private lemma boostTo_inv_smul_self (x₀ : HypSpace m) :
    (LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x₀ = hypOrigin m := by
  rw [inv_smul_eq_iff, LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]

/-- Explicit unit-vector formula for `hypPolarDir x₀ x` when `x ≠ x₀`. -/
theorem hypPolarDir_of_ne {x₀ x : HypSpace m} (hx : x ≠ x₀) :
    (hypPolarDir x₀ x : EuclideanSpace ℝ (Fin (m + 1))) =
      ‖((LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x).ofWithMetric‖⁻¹ •
        ((LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x).ofWithMetric := by
  have hy := (boostTo_inv_smul_ofWithMetric_eq_zero_iff x₀ x).not.mpr hx
  simp only [hypPolarDir, hy, ↓reduceDIte]

@[simp] theorem hypDist_pos_iff {x y : HypSpace m} : 0 < hypDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (hypDist_nonneg x y), ne_comm, ne_eq, hypDist_eq_zero]

/-- Polar reconstruction: any `x ≠ x₀` equals `hypPolarAt x₀ (hypDist x₀ x) (hypPolarDir x₀ x)`. -/
@[simp] theorem hypPolarAt_hypDist_hypPolarDir {x₀ x : HypSpace m} (hx : x ≠ x₀) :
    hypPolarAt x₀ (hypDist x₀ x) (hypPolarDir x₀ x) = x := by
  set y := (LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ • x
  have hnorm : ‖y.ofWithMetric‖ ≠ 0 := norm_ne_zero_iff.mpr <| by
    simpa [y] using (boostTo_inv_smul_ofWithMetric_eq_zero_iff x₀ x).not.mpr hx
  have hd : hypDist x₀ x = hypDist (hypOrigin m) y := by
    rw [← hypDist_smul (LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ x₀ x, boostTo_inv_smul_self]
  have hpol : hypPolarOrigin (hypDist (hypOrigin m) y) (hypPolarDir x₀ x) = y := by
    apply WithMetric.ofWithMetric_injective
    rw [ofWithMetric_hypPolarOrigin, sinh_hypDist_hypOrigin, hypPolarDir_of_ne hx]
    change ‖y.ofWithMetric‖ • (‖y.ofWithMetric‖⁻¹ • y.ofWithMetric) = y.ofWithMetric
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  rw [hypPolarAt, hd, hpol, smul_inv_smul]

theorem hypPolarAt_eq_iff {x₀ x : HypSpace m} {r : ℝ} (hr : 0 < r) {θ : S} :
    hypPolarAt x₀ r θ = x ↔ r = hypDist x₀ x ∧ θ = hypPolarDir x₀ x := by
  refine ⟨fun h ↦ ?_, fun ⟨hr_eq, hθ_eq⟩ ↦ ?_⟩
  · subst h; have hdist := hypDist_hypPolarAt hr.le x₀ θ
    have hx : hypPolarAt x₀ r θ ≠ x₀ := by rw [← hypDist_pos_iff, hypDist_comm, hdist]; exact hr
    have hs : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
    refine ⟨hdist.symm, Subtype.ext ?_⟩
    rw [hypPolarDir_of_ne hx, show ((LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ •
        hypPolarAt x₀ r θ).ofWithMetric = Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1))) by
        rw [hypPolarAt, inv_smul_smul, ofWithMetric_hypPolarOrigin],
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_eq_of_mem_sphere θ, mul_one, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  · rw [hr_eq, hθ_eq]
    exact hypPolarAt_hypDist_hypPolarDir
      (by rw [← hypDist_pos_iff, hypDist_comm, ← hr_eq]; exact hr)

/-- Existence and uniqueness of the polar direction for any point `x ≠ x₀`. -/
theorem existsUnique_hypPolarAt {x₀ x : HypSpace m} (hx : x ≠ x₀) :
    ∃! θ : S, hypPolarAt x₀ (hypDist x₀ x) θ = x :=
  ⟨hypPolarDir x₀ x, hypPolarAt_hypDist_hypPolarDir hx, fun _ hθ ↦
    ((hypPolarAt_eq_iff (hypDist_pos_iff.mpr hx.symm)).1 hθ).2⟩

/-- `hypPolarAt x₀` is smooth on `ℝ × S^m`. -/
theorem contMDiff_hypPolarAt (x₀ : HypSpace m) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ (fun p : ℝ × S ↦ hypPolarAt x₀ p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ (fun p : ℝ × S ↦ hypPolarOrigin p.1 p.2) :=
    WithMetric.contMDiff_toWithMetric.comp ((Real.contDiff_sinh.contMDiff.comp contMDiff_fst).smul
      ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd))
  simpa only [Function.comp_def, RiemannianIsometry.coe_toDiffeomorph,
    ← hypPolarAt_eq_hypCenterIsom] using ((hypCenterIsom x₀).toDiffeomorph.contMDiff).comp h1

/-- Extended-radius open hyperbolic ball `{x | ENNReal.ofReal (hypDist x₀ x) < R}`. -/
def hypBall (x₀ : HypSpace m) (R : ℝ≥0∞) : Set (HypSpace m) :=
  {x : HypSpace m | ENNReal.ofReal (hypDist x₀ x) < R}

@[simp] theorem mem_hypBall_iff (x₀ x : HypSpace m) (R : ℝ≥0∞) :
    x ∈ hypBall x₀ R ↔ ENNReal.ofReal (hypDist x₀ x) < R := Iff.rfl

@[simp] theorem hypBall_top (x₀ : HypSpace m) : hypBall x₀ ⊤ = Set.univ := by
  ext x; simp [ENNReal.ofReal_lt_top]

@[simp] theorem hypBall_zero (x₀ : HypSpace m) : hypBall x₀ 0 = ∅ := by ext x; simp

/-- For finite `r ≥ 0`, `hypBall x₀ (ENNReal.ofReal r)` is `{x | hypDist x₀ x < r}`. -/
theorem hypBall_ofReal (x₀ : HypSpace m) {r : ℝ} (hr : 0 ≤ r) :
    hypBall x₀ (ENNReal.ofReal r) = {x : HypSpace m | hypDist x₀ x < r} := by
  ext x; rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [hypDist_nonneg x₀ x]
  · simp [ENNReal.ofReal_lt_ofReal_iff hrpos]

/-- `hypBall x₀ (ENNReal.ofReal r)` coincides with `Metric.ball x₀ r` under the Riemannian
metric distance on `HypSpace m`. -/
theorem hypBall_eq_metric_ball (x₀ : HypSpace m) {r : ℝ} (hr : 0 ≤ r) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    hypBall x₀ (ENNReal.ofReal r) = Metric.ball x₀ r := by
  ext x; simp [hypBall_ofReal x₀ hr, Metric.mem_ball, dist_comm, hypDist_eq_dist]

theorem hypPolarAt_mem_hypBall_iff {x₀ : HypSpace m} {r : ℝ} (hr : 0 ≤ r) (θ : S) (R : ℝ≥0∞) :
    hypPolarAt x₀ r θ ∈ hypBall x₀ R ↔ ENNReal.ofReal r < R := by simp [hypDist_hypPolarAt hr]

/-- Continuity of `x ↦ hypDist x₀ x` on `HypSpace m`. -/
theorem continuous_hypDist_right (x₀ : HypSpace m) : Continuous (hypDist x₀) := by
  have harg : Continuous (fun x : HypSpace m ↦
      hypTime x₀.ofWithMetric * hypTime x.ofWithMetric - ⟪x₀.ofWithMetric, x.ofWithMetric⟫_ℝ) :=
    (continuous_const.mul (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric)).sub
      (continuous_const.inner WithMetric.continuous_ofWithMetric)
  refine (Real.continuousOn_arcosh.comp_continuous harg fun x ↦ ?_).congr fun x ↦ ?_
  · simpa [lorentzForm_apply] using one_le_neg_lorentzForm_hypLift x₀.ofWithMetric x.ofWithMetric
  · dsimp only [Function.comp_apply]
    rw [← cosh_hypDist_eq x₀ x, Real.arcosh_cosh (hypDist_nonneg x₀ x)]

/-- Every extended-radius hyperbolic ball `hypBall x₀ R` is open. -/
theorem isOpen_hypBall (x₀ : HypSpace m) (R : ℝ≥0∞) : IsOpen (hypBall x₀ R) :=
  (ENNReal.continuous_ofReal.comp (continuous_hypDist_right x₀)).isOpen_preimage _ isOpen_Iio

/-- `hypDist x₀` is smooth away from `x₀`. -/
theorem contMDiffAt_hypDist_right {x₀ x : HypSpace m} (hx : x ≠ x₀) :
    ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) ∞ (hypDist x₀) x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  rw [show hypDist x₀ = fun z ↦
      Real.arsinh (Real.sqrt (‖((hypCenterIsom x₀).symm z).ofWithMetric‖ ^ 2)) from funext fun z ↦
      by rw [Real.sqrt_sq (norm_nonneg _), ← hypDist_hypOrigin, hypCenterIsom_symm_apply,
        ← hypDist_smul (LorentzGroup.boostTo x₀.ofWithMetric)⁻¹ x₀ z, boostTo_inv_smul_self]]
  set y : E := ((hypCenterIsom x₀).symm x).ofWithMetric
  have hy : y ≠ 0 := by
    simpa [y, hypCenterIsom_symm_apply] using
      (boostTo_inv_smul_ofWithMetric_eq_zero_iff x₀ x).not.mpr hx
  have harsinh : ContDiffAt ℝ ∞ (fun v : E ↦ Real.arsinh (Real.sqrt (‖v‖ ^ 2))) y :=
    Real.contDiff_arsinh.contDiffAt.comp y <|
      (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).comp y
        (contDiff_id.norm_sq ℝ).contDiffAt
  exact ContMDiffAt.comp (g := fun v : E ↦ Real.arsinh (Real.sqrt (‖v‖ ^ 2))) x harsinh.contMDiffAt
    ((WithMetric.contMDiff_ofWithMetric (g := hypMetric m)).contMDiffAt.comp x
      (hypCenterIsom x₀).symm.toDiffeomorph.contMDiff.contMDiffAt)

end PolarCoordinates

/-! ### Part 2: Riemannian Volume Density and Polar Integration Formula -/

section VolumeAndPolarIntegration

private def hypOrthonormalMap {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := x + (⟪v, x⟫_ℝ / (1 + hypTime v)) • v
  map_add' x y := by rw [inner_add_right, add_div]; module
  map_smul' c x := by rw [inner_smul_right, mul_div_assoc, RingHom.id_apply]; module

private lemma hypMetric_inner_hypOrthonormalMap {m : ℕ} (v x y : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypMetric m).inner v (hypOrthonormalMap v x) (hypOrthonormalMap v y) = ⟪x, y⟫_ℝ := by
  have hsq : hypTime v ^ 2 = 1 + ‖v‖ ^ 2 := hypTime_sq v
  simp only [hypMetric_inner, hypOrthonormalMap, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm x v, real_inner_comm y v]
  field_simp [(add_pos zero_lt_one (hypTime_pos v)).ne', (by positivity : 1 + ‖v‖ ^ 2 ≠ 0)]
  rw [show ‖v‖ ^ 2 = hypTime v ^ 2 - 1 by linarith]; ring

private lemma det_hypOrthonormalMap {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypOrthonormalMap v).det = hypTime v := by
  let o := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1)))).reindex
    (finCongr finrank_euclideanSpace_fin)
  let u : Fin (m + 1) → ℝ := fun i ↦ ⟪o i, v⟫_ℝ
  let c : ℝ := (1 + hypTime v)⁻¹
  have hmat : LinearMap.toMatrix o.toBasis o.toBasis (hypOrthonormalMap v) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
        Matrix.replicateCol Unit u * Matrix.replicateRow Unit (c • u) := by
    ext i j
    rw [LinearMap.toMatrix_apply, o.coe_toBasis, o.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    simp only [hypOrthonormalMap, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
      inner_smul_right, o.inner_eq_ite, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul, u, c, real_inner_comm v (o j),
      eq_comm (a := i) (b := j), div_eq_mul_inv]; ring
  rw [← LinearMap.det_toMatrix o.toBasis, hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hsum : (c • u) ⬝ᵥ u = c * ‖v‖ ^ 2 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, u]
    congr 1; simpa [real_inner_self_eq_norm_sq, real_inner_comm v] using o.sum_inner_mul_inner v v
  rw [hsum]; have hsq := hypTime_sq v; dsimp only [c]
  field_simp [(add_pos zero_lt_one (hypTime_pos v)).ne']; linarith

/-- In hyperboloid graph coordinates `ℝ^{m+1}`, the Riemannian volume of `HypSpace m` pushes
forward to `(hypTime v)⁻¹ dv`. -/
theorem map_ofWithMetric_riemannianVolume_hypSpace (m : ℕ) :
    Measure.map WithMetric.ofWithMetric (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity
        (fun v ↦ ENNReal.ofReal (hypTime v)⁻¹) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let _ : RiemannianBundle (fun x : E ↦ TangentSpace (𝓡 (m + 1)) x) :=
    ⟨(hypMetric m).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace (𝓡 (m + 1)) x) :=
    Bundle.instIsContinuousRiemannianBundle (hypMetric m).toContinuousRiemannianMetric
  rw [(TauCeti.WithMetric.measurePreserving_ofWithMetric (hypMetric m)).map_eq]
  change riemannianVolume (𝓡 (m + 1)) E =
    (volume : Measure E).withDensity (fun v ↦ ENNReal.ofReal (hypTime v)⁻¹)
  symm; rw [TauCeti.eq_riemannianVolume_iff]; intro α
  rw [show (chartAt E α).source = Set.univ from rfl, Measure.restrict_univ]
  have hsymmL : ∀ β y w : E, (trivializationAt E (TangentSpace (𝓡 (m + 1))) β).symmL ℝ y w = w :=
    fun β y w ↦ by rw [TangentBundle.symmL_model_space]; rfl
  let b := Module.finBasis ℝ E
  let ρ₀ : ℝ := chartVolumeDensity (I := 𝓡 (m + 1)) (0 : E) (0 : E)
  have hρ₀ : 0 < ρ₀ := chartVolumeDensity_pos (0 : E) (mem_baseSet_trivializationAt E _ (0 : E))
  have hdens : ∀ y : E, chartVolumeDensity (I := 𝓡 (m + 1)) α y = (hypTime y)⁻¹ * ρ₀ := fun y ↦ by
    let M := LinearMap.toMatrix b b (hypOrthonormalMap y)
    have hM_sum : ∀ i, ∑ k, M k i • b k = hypOrthonormalMap y (b i) := fun i ↦ by
      simp [M, LinearMap.toMatrix_apply]
    have hgram_eq : Mᵀ * Riemannian.Tensor.chartGramMatrix (I := 𝓡 (m + 1)) α y * M =
        Riemannian.Tensor.chartGramMatrix (I := 𝓡 (m + 1)) (0 : E) (0 : E) := by
      ext i j
      have hentry : ∀ (β z : E) k x, (Riemannian.Tensor.chartGramMatrix (I := 𝓡 (m + 1)) β z) k x =
          (hypMetric m).inner z (b k) (b x) := fun β z k x ↦ by
        simp only [Riemannian.Tensor.chartGramMatrix_apply,
          Riemannian.Tensor.chartLocalFrame_eq_symmL]
        change (hypMetric m).inner z ((trivializationAt E _ β).symmL ℝ z (b k))
          ((trivializationAt E _ β).symmL ℝ z (b x)) = _
        rw [hsymmL, hsymmL]
      rw [hentry (0 : E) (0 : E) i j]
      change ∑ x, (∑ k, Mᵀ i k * (Riemannian.Tensor.chartGramMatrix (I := 𝓡 (m + 1)) α y) k x) *
          M x j = (hypMetric m).inner (0 : E) (b i) (b j)
      simp_rw [Matrix.transpose_apply, hentry α y]
      let Mf : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := M
      have hM_sum' : ∀ idx, ∑ k, Mf k idx • b k = hypOrthonormalMap y (b idx) := hM_sum
      have hinner_eq : ∀ u w : E, (hypMetric m).inner y u w =
          ⟪u, w⟫_ℝ - ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ / (1 + ‖y‖ ^ 2) := hypMetric_inner y
      simp_rw [hinner_eq]
      have hL : ⟪∑ k, Mf k i • b k, ∑ x, Mf x j • b x⟫_ℝ -
            ⟪y, ∑ k, Mf k i • b k⟫_ℝ * ⟪y, ∑ x, Mf x j • b x⟫_ℝ / (1 + ‖y‖ ^ 2) =
          ∑ x, (∑ k, Mf k i * (⟪b k, b x⟫_ℝ - ⟪y, b k⟫_ℝ * ⟪y, b x⟫_ℝ / (1 + ‖y‖ ^ 2))) *
            Mf x j := by
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
          Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_div]; rw [Finset.sum_comm]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      change ∑ x, (∑ k, Mf k i * (⟪b k, b x⟫_ℝ - ⟪y, b k⟫_ℝ * ⟪y, b x⟫_ℝ / (1 + ‖y‖ ^ 2))) *
          Mf x j = (hypMetric m).inner (0 : E) (b i) (b j)
      rw [← hL, hM_sum' i, hM_sum' j, ← hinner_eq, hypMetric_inner_hypOrthonormalMap,
        hypMetric_inner]; simp
    have hdet_eq : (Riemannian.Tensor.chartGramMatrix (I := 𝓡 (m + 1)) (0 : E) (0 : E)).det =
        hypTime y ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := 𝓡 (m + 1)) α y).det := by
      have h := congrArg Matrix.det hgram_eq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
        det_hypOrthonormalMap] at h; linarith
    have hmul : ρ₀ = hypTime y * chartVolumeDensity (I := 𝓡 (m + 1)) α y := by
      dsimp only [ρ₀]; rw [chartVolumeDensity_def, chartVolumeDensity_def, hdet_eq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hypTime_pos y).le]
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ (hypTime_pos y).ne', one_mul]
  let μ0 : @Measure E TauCeti.extChartAtMeasurableSpaceE := @Module.Basis.addHaar _ E _ _ _
    TauCeti.extChartAtMeasurableSpaceE (TauCeti.extChartAtBorelSpaceE (E := E)) b
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hhaar := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓡 (m + 1)) (F := E) (0 : E) L fun v w ↦ by
      change ⟪v, w⟫_ℝ = (hypMetric m).inner (0 : E) _ _; rw [hsymmL, hsymmL, hypMetric_inner]; simp
  have hmeq : (inferInstance : MeasurableSpace E) = TauCeti.extChartAtMeasurableSpaceE (E := E) :=
    BorelSpace.measurable_eq.trans
      (@BorelSpace.measurable_eq E _ _ (TauCeti.extChartAtBorelSpaceE (E := E))).symm
  ext s hs
  have hdm : Measurable (fun v : E ↦ ENNReal.ofReal (hypTime v)⁻¹) :=
    (ENNReal.continuous_ofReal.comp
      (contDiff_hypTime.continuous.inv₀ fun v ↦ (hypTime_pos v).ne')).measurable
  rw [withDensity_apply _ hs, TauCeti.chartRiemannianVolume_apply (I := 𝓡 (m + 1)) α hs]
  simp_rw [show (extChartAt (𝓡 (m + 1)) α) '' (s ∩ (extChartAt (𝓡 (m + 1)) α).source) = s by
    simp [extChartAt], show ∀ y : E, (extChartAt (𝓡 (m + 1)) α).symm y = y from fun _ ↦ rfl, hdens]
  let f : E → ℝ≥0∞ := s.indicator (fun v ↦ ENNReal.ofReal (hypTime v)⁻¹)
  have hf_meas : Measurable f := hdm.indicator hs
  have hset : @lintegral E TauCeti.extChartAtMeasurableSpaceE
      (@Measure.restrict E TauCeti.extChartAtMeasurableSpaceE μ0 s)
      (fun y ↦ ENNReal.ofReal ((hypTime y)⁻¹ * ρ₀)) =
      (@lintegral E TauCeti.extChartAtMeasurableSpaceE μ0 f) * ENNReal.ofReal ρ₀ := by
    rw [← @lintegral_mul_const E TauCeti.extChartAtMeasurableSpaceE μ0 _ f (hmeq ▸ hf_meas),
      ← @lintegral_indicator E TauCeti.extChartAtMeasurableSpaceE μ0 s (hmeq ▸ hs)]
    refine @lintegral_congr E TauCeti.extChartAtMeasurableSpaceE μ0 _ _ fun y ↦ ?_
    by_cases hy : y ∈ s <;> simp [f, hy, ENNReal.ofReal_mul (inv_nonneg.mpr (hypTime_pos y).le)]
  have hmap : @lintegral E TauCeti.extChartAtMeasurableSpaceE μ0 f =
      ∫⁻ y, f y ∂(@Measure.map E E TauCeti.extChartAtMeasurableSpaceE inferInstance L μ0) := by
    rw [@lintegral_map E E TauCeti.extChartAtMeasurableSpaceE inferInstance
      μ0 f L hf_meas (hmeq ▸ L.continuous.measurable)]; rfl
  rw [hset, hmap, hhaar, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    show (ρ₀⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal ρ₀⁻¹ from rfl,
    mul_comm (ENNReal.ofReal ρ₀⁻¹), mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hρ₀.le),
    inv_mul_cancel₀ hρ₀.ne', ENNReal.ofReal_one, mul_one]
  exact (lintegral_indicator hs (fun v ↦ ENNReal.ofReal (hypTime v)⁻¹)).symm

private lemma sinh_image_Ioi : Real.sinh '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext t; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ Real.sinh_pos_iff.mpr hr,
    fun ht ↦ ⟨Real.arsinh t, Real.arsinh_zero ▸ Real.arsinh_strictMono ht, Real.sinh_arsinh t⟩⟩

private lemma lintegral_hypSpace_eq_polar_origin {m : ℕ} {F : HypSpace m → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫⁻ r in Ioi (0 : ℝ),
        (∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          F (hypPolarOrigin r θ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) *
          ENNReal.ofReal (Real.sinh r ^ m) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := sphere (0 : E) 1
  have hF' : Measurable (fun v : E ↦ F (WithMetric.toWithMetric (hypMetric m) v)) :=
    hF.comp WithMetric.continuous_toWithMetric.measurable
  have hdm : Measurable (fun v : E ↦ ENNReal.ofReal (hypTime v)⁻¹) :=
    (ENNReal.continuous_ofReal.comp
      (contDiff_hypTime.continuous.inv₀ fun v ↦ (hypTime_pos v).ne')).measurable
  let g : E → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (hypTime v)⁻¹ * F (WithMetric.toWithMetric (hypMetric m) v)
  have hcomp : ∫⁻ x, F x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = ∫⁻ v : E, g v ∂volume := by
    rw [← lintegral_map (f := fun v ↦ F (WithMetric.toWithMetric (hypMetric m) v))
        hF' WithMetric.continuous_ofWithMetric.measurable,
      map_ofWithMetric_riemannianVolume_hypSpace,
      lintegral_withDensity_eq_lintegral_mul₀' hdm.aemeasurable hF'.aemeasurable]; rfl
  have hdrop0 : ∫⁻ v : E, g v ∂volume =
      ∫⁻ v : ({(0 : E)}ᶜ : Set E), g v.val ∂((volume : Measure E).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl g,
      restrict_compl_singleton (μ := (volume : Measure E)) (0 : E)]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure E))
  rw [show Module.finrank ℝ E - 1 = m by simp [E]] at hmp
  let G : S × Ioi (0 : ℝ) → ℝ≥0∞ := fun p ↦ g (p.2.val • (p.1 : E))
  have hG : Measurable G := (hdm.mul hF').comp (((continuous_subtypeVal.comp continuous_snd).smul
    (continuous_subtypeVal.comp continuous_fst)).measurable)
  have hd : Measurable (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal (t.val ^ m)) :=
    (ENNReal.continuous_ofReal.comp (continuous_subtypeVal.pow m)).measurable
  rw [hcomp, hdrop0,
    show (fun z : ({(0 : E)}ᶜ : Set E) ↦ g z.val) = fun z ↦ G (homeomorphUnitSphereProd E z) from
      funext fun z ↦ congrArg g <| by
        rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.property), one_smul],
    hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) G,
    lintegral_prod_symm G hG.aemeasurable,
    show Measure.volumeIoiPow m =
        ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
          (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal (t.val ^ m)) from rfl,
    lintegral_withDensity_eq_lintegral_mul₀' hd.aemeasurable hG.lintegral_prod_left.aemeasurable]
  let H : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (t ^ m) * ∫⁻ θ : S, g (t • (θ : E)) ∂(volume : Measure E).toSphere
  rw [show ∫⁻ t : Ioi (0 : ℝ), ((fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal (t.val ^ m)) *
        fun t : Ioi (0 : ℝ) ↦ ∫⁻ θ : S, G (θ, t) ∂(volume : Measure E).toSphere) t
      ∂((volume : Measure ℝ).comap Subtype.val) = ∫⁻ t in Ioi (0 : ℝ), H t by
      rw [← lintegral_subtype_comap measurableSet_Ioi H]; rfl,
    ← sinh_image_Ioi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun r _ ↦ (Real.hasDerivAt_sinh r).hasDerivWithinAt) Real.sinh_strictMono.injective.injOn H,
    sinh_image_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hch : 0 < Real.cosh r := Real.cosh_pos r
  have hpc : Continuous (hypPolarOrigin (m := m) r) := WithMetric.continuous_toWithMetric.comp
    ((continuous_const (y := Real.sinh r)).smul continuous_subtypeVal)
  have hθ : ∫⁻ θ : S, g (Real.sinh r • (θ : E)) ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (Real.cosh r)⁻¹ *
        ∫⁻ θ : S, F (hypPolarOrigin r θ) ∂(volume : Measure E).toSphere := by
    simp_rw [show ∀ θ : S, g (Real.sinh r • (θ : E)) =
        ENNReal.ofReal (Real.cosh r)⁻¹ * F (hypPolarOrigin r θ) from fun θ ↦ by
      have ht : hypTime (Real.sinh r • (θ : E)) = Real.cosh r := hypTime_hypPolarOrigin r θ
      simp only [g, ht, hypPolarOrigin_def]]
    exact lintegral_const_mul _ (hF.comp hpc.measurable)
  simp only [H, abs_of_pos hch, hθ]
  rw [show ENNReal.ofReal (Real.cosh r) * (ENNReal.ofReal (Real.sinh r ^ m) *
        (ENNReal.ofReal (Real.cosh r)⁻¹ *
          ∫⁻ θ : S, F (hypPolarOrigin r θ) ∂(volume : Measure E).toSphere)) =
      (ENNReal.ofReal (Real.cosh r) * ENNReal.ofReal (Real.cosh r)⁻¹) *
        ((∫⁻ θ : S, F (hypPolarOrigin r θ) ∂(volume : Measure E).toSphere) *
          ENNReal.ofReal (Real.sinh r ^ m)) by ring,
    ← ENNReal.ofReal_mul hch.le, mul_inv_cancel₀ hch.ne', ENNReal.ofReal_one, one_mul]

/-- **Hyperbolic polar integration formula** (Lebesgue integral) centered at any pole `x₀`. -/
theorem lintegral_hypSpace_eq_polar {m : ℕ} (x₀ : HypSpace m) {F : HypSpace m → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫⁻ r in Ioi (0 : ℝ),
        (∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          F (hypPolarAt x₀ r θ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) *
          ENNReal.ofReal (Real.sinh r ^ m) := by
  have hmp := (hypCenterIsom x₀).measurePreserving_riemannianVolume
  rw [← hmp.lintegral_comp_emb (hypCenterIsom x₀).toDiffeomorph.toHomeomorph.measurableEmbedding F]
  simpa only [Function.comp_apply, RiemannianIsometry.coe_toDiffeomorph,
    hypPolarAt_eq_hypCenterIsom] using lintegral_hypSpace_eq_polar_origin
      (hF.comp (hypCenterIsom x₀).toDiffeomorph.continuous.measurable)

/-- Pushforward of the hyperbolic polar product measure under `hypPolarAt x₀` equals
`riemannianVolume (𝓡 (m + 1)) (HypSpace m)`. -/
theorem map_hypPolarAt_eq_riemannianVolume {m : ℕ} (x₀ : HypSpace m) :
    Measure.map (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ hypPolarAt x₀ p.1 p.2)
        ((((volume : Measure ℝ).restrict (Ioi 0)).withDensity
          (fun r ↦ ENNReal.ofReal (Real.sinh r ^ m))).prod
          (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) =
      riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  let Φ : ℝ × S → HypSpace m := fun p ↦ hypPolarAt x₀ p.1 p.2
  have hΦ : Measurable Φ := (contMDiff_hypPolarAt x₀).continuous.measurable
  have hd : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.sinh r ^ m)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_sinh.pow m)).measurable
  ext s hs
  let ind_s : HypSpace m → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind_s := measurable_one.indicator hs
  have hg : Measurable (fun p : ℝ × S ↦ ind_s (Φ p)) := hind.comp hΦ
  rw [Measure.map_apply hΦ hs, ← lintegral_indicator_one (hΦ hs), ← lintegral_indicator_one hs,
    lintegral_hypSpace_eq_polar x₀ hind, show (Φ ⁻¹' s).indicator (1 : ℝ × S → ℝ≥0∞) =
      fun p ↦ ind_s (Φ p) from funext fun p ↦ by by_cases hp : Φ p ∈ s <;> simp [ind_s, hp],
    lintegral_prod _ hg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀' hd.aemeasurable hg.lintegral_prod_right'.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _

/-- **Hyperbolic polar integration formula** (Bochner integral) centered at any pole `x₀`. -/
theorem integral_hypSpace_eq_polar {m : ℕ} (x₀ : HypSpace m) {f : HypSpace m → ℝ}
    (hf : Integrable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m))) :
    ∫ x, f x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫ r in Ioi (0 : ℝ),
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          f (hypPolarAt x₀ r θ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) *
          Real.sinh r ^ m := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  let Φ : ℝ × S → HypSpace m := fun p ↦ hypPolarAt x₀ p.1 p.2
  have hΦ : Measurable Φ := (contMDiff_hypPolarAt x₀).continuous.measurable
  have hd : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.sinh r ^ m)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_sinh.pow m)).measurable
  rw [← map_hypPolarAt_eq_riemannianVolume x₀] at hf ⊢
  rw [integral_map hΦ.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun p : ℝ × S ↦ f (Φ p))
      ((integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).1 hf),
    integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg (Real.sinh_pos_iff.mpr hr).le m), smul_eq_mul, mul_comm]

/-- **Hyperbolic polar integration on open balls** `hypBall x₀ R` (including `R = ⊤`). -/
theorem setIntegral_hypBall_eq_polar {m : ℕ} (x₀ : HypSpace m) (R : ℝ≥0∞) {f : HypSpace m → ℝ}
    (hf : IntegrableOn f (hypBall x₀ R) (riemannianVolume (𝓡 (m + 1)) (HypSpace m))) :
    ∫ x in hypBall x₀ R, f x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫ r in {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R},
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          f (hypPolarAt x₀ r θ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) *
          Real.sinh r ^ m := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  let S_r : Set ℝ := {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}
  let f_ind : HypSpace m → ℝ := (hypBall x₀ R).indicator f
  have hS_meas : MeasurableSet S_r :=
    measurableSet_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal).measurableSet
  have hres : ∫ r in S_r, (∫ θ : S, f (hypPolarAt x₀ r θ) ∂volume.toSphere) * Real.sinh r ^ m =
      ∫ r in Ioi (0 : ℝ), S_r.indicator
        (fun r ↦ (∫ θ : S, f (hypPolarAt x₀ r θ) ∂volume.toSphere) * Real.sinh r ^ m) r := by
    rw [setIntegral_indicator hS_meas, inter_eq_self_of_subset_right fun _ (h : _ ∈ S_r) ↦ h.1]
  rw [← integral_indicator (isOpen_hypBall x₀ R).measurableSet,
    integral_hypSpace_eq_polar x₀ ((integrable_indicator_iff (isOpen_hypBall x₀ R).measurableSet).2
      hf), hres]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  by_cases hR : ENNReal.ofReal r < R
  · rw [indicator_of_mem (⟨hr, hR⟩ : r ∈ S_r)]
    exact congrArg (· * Real.sinh r ^ m) <| integral_congr_ae <| Filter.Eventually.of_forall
      fun θ ↦ indicator_of_mem ((hypPolarAt_mem_hypBall_iff hr.le θ R).2 hR) f
  · rw [indicator_of_notMem (fun (h : r ∈ S_r) ↦ hR h.2)]
    have hzero : ∀ θ : S, (hypBall x₀ R).indicator f (hypPolarAt x₀ r θ) = 0 := fun θ ↦
      indicator_of_notMem (by rwa [hypPolarAt_mem_hypBall_iff hr.le θ R]) f
    rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero, zero_mul]

end VolumeAndPolarIntegration

/-! ### Part 3: Radial Operators, Polar Decompositions, Compact Support, and Witnesses -/

section RadialAndPolarCalculus

variable {m : ℕ}
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

private def hypRadialVecOrigin (x : HypSpace m) : TangentSpace (𝓡 (m + 1)) x :=
  if x.ofWithMetric = 0 then 0
  else (tangentSpaceCastModel (𝓡 (m + 1)) x).symm
    ((hypTime x.ofWithMetric / ‖x.ofWithMetric‖) • x.ofWithMetric)

/-- Unit radial vector field on `HypSpace m` centered at `x₀` (vanishing at `x = x₀`). -/
def hypRadialVec (x₀ x : HypSpace m) : TangentSpace (𝓡 (m + 1)) x :=
  VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCenterIsom x₀).symm hypRadialVecOrigin x

private lemma hypRadialVec_hypOrigin (y : HypSpace m) :
    hypRadialVec (hypOrigin m) y = hypRadialVecOrigin y := by
  apply ((hypCenterIsom (hypOrigin m)).symm.isLocalRiemannianIsometry.mfderiv_injective y)
  rw [hypRadialVec,
    (hypCenterIsom (hypOrigin m)).symm.isLocalRiemannianIsometry.mfderiv_apply_mpullback,
    show (hypCenterIsom (hypOrigin m)).symm y = y by simp,
    show mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCenterIsom (hypOrigin m)).symm y =
      ContinuousLinearMap.id ℝ _ by
      rw [show ⇑(hypCenterIsom (hypOrigin m)).symm = id from funext fun _ ↦ by simp, mfderiv_id]]
  rfl

@[simp] theorem hypRadialVec_self (x₀ : HypSpace m) : hypRadialVec x₀ x₀ = 0 := by
  apply ((hypCenterIsom x₀).symm.isLocalRiemannianIsometry.mfderiv_injective x₀)
  rw [hypRadialVec, (hypCenterIsom x₀).symm.isLocalRiemannianIsometry.mfderiv_apply_mpullback,
    map_zero, hypCenterIsom_symm_apply, boostTo_inv_smul_self]; simp [hypRadialVecOrigin]

/-- Away from `x₀`, `hypRadialVec x₀ x` has unit Riemannian inner product with itself. -/
theorem inner_hypRadialVec_self {x₀ x : HypSpace m} (hx : x ≠ x₀) :
    inner ℝ (hypRadialVec x₀ x) (hypRadialVec x₀ x) = 1 := by
  rw [hypRadialVec, (hypCenterIsom x₀).symm.isLocalRiemannianIsometry.inner_mpullback]
  set y := (hypCenterIsom x₀).symm x
  have hy : y.ofWithMetric ≠ 0 := by
    simpa [y, hypCenterIsom_symm_apply] using
      (boostTo_inv_smul_ofWithMetric_eq_zero_iff x₀ x).not.mpr hx
  have hsq : hypTime y.ofWithMetric ^ 2 = 1 + ‖y.ofWithMetric‖ ^ 2 := hypTime_sq _
  rw [hypRadialVecOrigin, ite_eq_right_iff.2 fun h ↦ (hy h).elim, hypSpace_inner_def,
    ContinuousLinearEquiv.apply_symm_apply, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hy, (by positivity : 1 + ‖y.ofWithMetric‖ ^ 2 ≠ 0)]; linarith

@[simp] theorem norm_hypRadialVec {x₀ x : HypSpace m} (hx : x ≠ x₀) : ‖hypRadialVec x₀ x‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_hypRadialVec_self hx, Real.sqrt_one]

/-- Radial directional derivative `u_r = ⟪∇ u, ∂_r⟫` centered at `x₀` (vanishing at `x = x₀`). -/
def hypRadialDeriv (x₀ : HypSpace m) (u : HypSpace m → ℝ) (x : HypSpace m) : ℝ :=
  inner ℝ (mgradient (𝓡 (m + 1)) u x) (hypRadialVec x₀ x)

theorem hypRadialDeriv_def (x₀ : HypSpace m) (u : HypSpace m → ℝ) (x : HypSpace m) :
    hypRadialDeriv x₀ u x = inner ℝ (mgradient (𝓡 (m + 1)) u x) (hypRadialVec x₀ x) := (rfl)

@[simp] theorem hypRadialDeriv_self (x₀ : HypSpace m) (u : HypSpace m → ℝ) :
    hypRadialDeriv x₀ u x₀ = 0 := by simp [hypRadialDeriv]

/-- Radial gradient `∇_{r, H} u = u_r • ∂_r` centered at `x₀`. -/
def hypRadialGrad (x₀ : HypSpace m) (u : HypSpace m → ℝ) (x : HypSpace m) :
    TangentSpace (𝓡 (m + 1)) x :=
  hypRadialDeriv x₀ u x • hypRadialVec x₀ x

theorem hypRadialGrad_def (x₀ : HypSpace m) (u : HypSpace m → ℝ) (x : HypSpace m) :
    hypRadialGrad x₀ u x = hypRadialDeriv x₀ u x • hypRadialVec x₀ x := (rfl)

@[simp] theorem hypRadialGrad_self (x₀ : HypSpace m) (u : HypSpace m → ℝ) :
    hypRadialGrad x₀ u x₀ = 0 := by simp [hypRadialGrad]

@[simp] theorem norm_hypRadialGrad_sq (x₀ : HypSpace m) (u : HypSpace m → ℝ) (x : HypSpace m) :
    ‖hypRadialGrad x₀ u x‖ ^ 2 = hypRadialDeriv x₀ u x ^ 2 := by
  by_cases hx : x = x₀
  · subst hx; simp
  · rw [hypRadialGrad, norm_smul, norm_hypRadialVec hx, mul_one, Real.norm_eq_abs, sq_abs]

/-- Radial contribution `Δ_{r, H} u = u_{rr} + m coth(r) u_r` of the Laplace–Beltrami operator. -/
def hypRadialLaplace (x₀ : HypSpace m) (u : HypSpace m → ℝ) (x : HypSpace m) : ℝ :=
  if x.ofWithMetric = x₀.ofWithMetric then 0
  else hypRadialDeriv x₀ (hypRadialDeriv x₀ u) x +
    (m : ℝ) * (Real.cosh (hypDist x₀ x) / Real.sinh (hypDist x₀ x)) * hypRadialDeriv x₀ u x

@[simp] theorem hypRadialLaplace_self (x₀ : HypSpace m) (u : HypSpace m → ℝ) :
    hypRadialLaplace x₀ u x₀ = 0 := by simp [hypRadialLaplace]

theorem hypRadialLaplace_of_ne {x₀ x : HypSpace m} (hx : x ≠ x₀) (u : HypSpace m → ℝ) :
    hypRadialLaplace x₀ u x = hypRadialDeriv x₀ (hypRadialDeriv x₀ u) x +
      (m : ℝ) * (Real.cosh (hypDist x₀ x) / Real.sinh (hypDist x₀ x)) * hypRadialDeriv x₀ u x := by
  simp only [hypRadialLaplace, WithMetric.ofWithMetric_inj.not.mpr hx, ↓reduceIte]

/-- `hypRadialVec x₀` is smooth (`C^∞`) away from `x₀`. -/
theorem contMDiffAt_hypRadialVec {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {x₀ x : HypSpace m}
    (hx : x ≠ x₀) : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)).tangent n
      (fun z ↦ (⟨z, hypRadialVec x₀ z⟩ : TangentBundle (𝓡 (m + 1)) (HypSpace m))) x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set y₀ := (hypCenterIsom x₀).symm x
  have hy₀ : y₀.ofWithMetric ≠ 0 := by
    simpa [y₀, hypCenterIsom_symm_apply] using
      (boostTo_inv_smul_ofWithMetric_eq_zero_iff x₀ x).not.mpr hx
  have hnorm : ContDiffAt ℝ ∞ (fun v : E ↦ ‖v‖) y₀.ofWithMetric := by
    simpa only [Function.comp_def, id_eq, Real.sqrt_sq (norm_nonneg _)] using
      (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy₀))).comp y₀.ofWithMetric
        (contDiff_id.norm_sq ℝ).contDiffAt
  have hfn := (contDiff_hypTime.contDiffAt.div hnorm (norm_ne_zero_iff.mpr hy₀)).smul contDiffAt_id
  have hmfn : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)).tangent ∞
      (fun z : HypSpace m ↦ (⟨z, (tangentSpaceCastModel (𝓡 (m + 1)) z).symm
        ((hypTime z.ofWithMetric / ‖z.ofWithMetric‖) • z.ofWithMetric)⟩ :
        TangentBundle (𝓡 (m + 1)) (HypSpace m))) y₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    rw [show (fun z : HypSpace m ↦ (trivializationAt E (TangentSpace (𝓡 (m + 1))) y₀
          ⟨z, (tangentSpaceCastModel (𝓡 (m + 1)) z).symm
            ((hypTime z.ofWithMetric / ‖z.ofWithMetric‖) • z.ofWithMetric)⟩).2) =
        (fun v ↦ (hypTime v / ‖v‖) • v) ∘ WithMetric.ofWithMetric from funext fun z ↦ by
        rw [WithMetric.trivializationAt_apply_snd, trivializationAt_model_space_apply]; rfl]
    exact hfn.contMDiffAt.comp y₀ (WithMetric.contMDiff_ofWithMetric (k := ∞) y₀)
  have hvec_orig : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)).tangent ∞
      (fun y ↦ (⟨y, hypRadialVecOrigin y⟩ : TangentBundle (𝓡 (m + 1)) (HypSpace m))) y₀ :=
    hmfn.congr_of_eventuallyEq <| Filter.eventually_of_mem
      ((isOpen_compl_singleton.preimage WithMetric.continuous_ofWithMetric).mem_nhds hy₀)
      fun z (hz : _ ≠ 0) ↦ by simp only [hypRadialVecOrigin, hz, ↓reduceIte]
  exact (hvec_orig.mpullback_vectorField_preimage
    (hypCenterIsom x₀).symm.toDiffeomorph.contMDiff.contMDiffAt
    ((hypCenterIsom x₀).symm.isLocalRiemannianIsometry.isInvertible_mfderiv _) (by simp)).of_le hn

/-- `hypCenterIsom x₀` intertwines `hypRadialDeriv (hypOrigin m)` and `hypRadialDeriv x₀`. -/
theorem hypRadialDeriv_comp_hypCenterIsom (x₀ : HypSpace m) {u : HypSpace m → ℝ} {y : HypSpace m}
    (hu : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) u (hypCenterIsom x₀ y)) :
    hypRadialDeriv (hypOrigin m) (u ∘ hypCenterIsom x₀) y =
      hypRadialDeriv x₀ u (hypCenterIsom x₀ y) := by
  rw [hypRadialDeriv, hypRadialDeriv, hypRadialVec_hypOrigin,
    ← (hypCenterIsom x₀).mpullback_mgradient_comp hu]
  have h2 : VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCenterIsom x₀)
      (hypRadialVec x₀) y = hypRadialVecOrigin y := by
    rw [(hypCenterIsom x₀).isLocalRiemannianIsometry.mpullback_apply_eq_iff]
    apply ((hypCenterIsom x₀).symm.isLocalRiemannianIsometry.mfderiv_injective _)
    have h1 := (hypCenterIsom x₀).symm.isLocalRiemannianIsometry.mfderiv_apply_mpullback
      hypRadialVecOrigin (hypCenterIsom x₀ y)
    change mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCenterIsom x₀).symm (hypCenterIsom x₀ y)
      (hypRadialVec x₀ (hypCenterIsom x₀ y)) = _ at h1
    rw [(hypCenterIsom x₀).symm_apply_apply y, RiemannianIsometry.coe_symm] at h1
    rw [RiemannianIsometry.coe_symm]
    have hsymm := (hypCenterIsom x₀).toDiffeomorph.mfderiv_symm_apply_mfderiv_apply (by simp) y
      (hypRadialVecOrigin y)
    simp only [RiemannianIsometry.coe_toDiffeomorph] at hsymm; exact h1.trans hsymm.symm
  rw [← h2, (hypCenterIsom x₀).isLocalRiemannianIsometry.inner_mpullback]

/-- Polar expression of `hypRadialDeriv`: for `r > 0`, `u_r(r, θ) = ∂_r (u(r, θ))`. -/
theorem hypRadialDeriv_hypPolarAt {x₀ : HypSpace m} {u : HypSpace m → ℝ} {r : ℝ} (hr : 0 < r)
    (θ : S) (hu : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) u (hypPolarAt x₀ r θ)) :
    hypRadialDeriv x₀ u (hypPolarAt x₀ r θ) = deriv (fun t ↦ u (hypPolarAt x₀ t θ)) r := by
  suffices horig : ∀ {v : HypSpace m → ℝ},
      MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) v (hypPolarOrigin r θ) →
      hypRadialDeriv (hypOrigin m) v (hypPolarOrigin r θ) =
        deriv (fun t ↦ v (hypPolarOrigin t θ)) r by
    rw [hypPolarAt_eq_hypCenterIsom] at hu ⊢
    rw [← hypRadialDeriv_comp_hypCenterIsom x₀ hu, horig
      (hu.comp _ ((hypCenterIsom x₀).toDiffeomorph.contMDiff.mdifferentiableAt (by simp)))]
    simp only [Function.comp_apply, hypPolarAt_eq_hypCenterIsom]
  intro v hv; let E := EuclideanSpace ℝ (Fin (m + 1))
  set g : E → ℝ := v ∘ WithMetric.toWithMetric (hypMetric m)
  have hg : DifferentiableAt ℝ g (Real.sinh r • (θ : E)) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    have hv' : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) v
      (WithMetric.toWithMetric (hypMetric m) (Real.sinh r • (θ : E))) := hv
    exact hv'.comp _ (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
  have hs : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hp_ne : (hypPolarOrigin r θ).ofWithMetric ≠ 0 := by
    rw [ofWithMetric_hypPolarOrigin]; exact smul_ne_zero hs.ne' (norm_ne_zero_iff.mp (by simp))
  have hvec : hypRadialVec (hypOrigin m) (hypPolarOrigin r θ) =
      (tangentSpaceCastModel (𝓡 (m + 1)) (hypPolarOrigin r θ)).symm (Real.cosh r • (θ : E)) := by
    rw [hypRadialVec_hypOrigin, hypRadialVecOrigin, ite_eq_right_iff.2 fun h ↦ (hp_ne h).elim,
      hypTime_hypPolarOrigin, ofWithMetric_hypPolarOrigin, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, norm_eq_of_mem_sphere θ, mul_one, smul_smul, div_mul_cancel₀ _ hs.ne']
  rw [hypRadialDeriv, hvec, inner_mgradient,
    show v = g ∘ WithMetric.ofWithMetric from funext fun x ↦ by simp [g],
    WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
    mvfderiv_eq_fderiv, show (fun t ↦ (g ∘ WithMetric.ofWithMetric) (hypPolarOrigin t θ)) =
      g ∘ fun t ↦ Real.sinh t • (θ : E) from funext fun _ ↦ rfl]
  change fderiv ℝ g (Real.sinh r • (θ : E)) (Real.cosh r • (θ : E)) = _
  rw [(hg.hasFDerivAt.comp_hasDerivAt r ((Real.hasDerivAt_sinh r).smul_const _)).deriv]

/-- Polar expression of `hypRadialLaplace`: for `r > 0` and `C²` `u`,
`Δ_{r, H} u (r, θ) = ∂_rr u (r, θ) + m coth(r) ∂_r u (r, θ)`. -/
theorem hypRadialLaplace_hypPolarAt {x₀ : HypSpace m} {u : HypSpace m → ℝ} {r : ℝ} (hr : 0 < r)
    (θ : S) (hu : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 u (hypPolarAt x₀ r θ)) :
    hypRadialLaplace x₀ u (hypPolarAt x₀ r θ) =
      deriv (deriv (fun t ↦ u (hypPolarAt x₀ t θ))) r +
        (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv (fun t ↦ u (hypPolarAt x₀ t θ)) r := by
  have hne : hypPolarAt x₀ r θ ≠ x₀ := by
    rw [← hypDist_pos_iff, hypDist_comm, hypDist_hypPolarAt hr.le]; exact hr
  rw [hypRadialLaplace_of_ne hne, hypDist_hypPolarAt hr.le,
    hypRadialDeriv_hypPolarAt hr θ (hu.mdifferentiableAt (by simp))]
  congr 1
  have hcur : ContinuousAt (fun t ↦ hypPolarAt x₀ t θ) r :=
    ((contMDiff_hypPolarAt x₀).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hev_t : (fun t ↦ hypRadialDeriv x₀ u (hypPolarAt x₀ t θ)) =ᶠ[𝓝 r]
      deriv (fun t ↦ u (hypPolarAt x₀ t θ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr,
      hcur.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu)] with t ht hut
    exact hypRadialDeriv_hypPolarAt ht θ (hut.mdifferentiableAt (by simp))
  let _ : IsManifold (𝓡 (m + 1)) ((1 : ℕ∞ω) + 1) (HypSpace m) := inferInstance
  have hdiff_ur : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) (hypRadialDeriv x₀ u) (hypPolarAt x₀ r θ) :=
    (ContMDiffAt.inner_bundle (IB := 𝓡 (m + 1)) (F := EuclideanSpace ℝ (Fin (m + 1)))
      (E := fun z : HypSpace m ↦ TangentSpace (𝓡 (m + 1)) z) (b := id)
      (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu))
      (contMDiffAt_hypRadialVec (by simp) hne)).mdifferentiableAt one_ne_zero
  rw [hypRadialDeriv_hypPolarAt hr θ hdiff_ur, hev_t.deriv_eq]

/-- **Polar decomposition of the squared Riemannian gradient** on `HypSpace m`. -/
theorem norm_sq_mgradient_hypPolarAt {x₀ : HypSpace m} {u : HypSpace m → ℝ} {r : ℝ} (hr : 0 < r)
    (θ : S) (hu : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) u (hypPolarAt x₀ r θ)) :
    ‖mgradient (𝓡 (m + 1)) u (hypPolarAt x₀ r θ)‖ ^ 2 =
      deriv (fun t ↦ u (hypPolarAt x₀ t θ)) r ^ 2 +
        (Real.sinh r)⁻¹ ^ 2 * ‖mgradient (𝓡 m) (fun q : S ↦ u (hypPolarAt x₀ r q)) θ‖ ^ 2 := by
  suffices horig : ∀ {w : HypSpace m → ℝ},
      MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) w (hypPolarOrigin r θ) →
      ‖mgradient (𝓡 (m + 1)) w (hypPolarOrigin r θ)‖ ^ 2 =
        deriv (fun t ↦ w (hypPolarOrigin t θ)) r ^ 2 +
          (Real.sinh r)⁻¹ ^ 2 * ‖mgradient (𝓡 m) (fun q : S ↦ w (hypPolarOrigin r q)) θ‖ ^ 2 by
    rw [hypPolarAt_eq_hypCenterIsom] at hu ⊢
    rw [show ‖mgradient (𝓡 (m + 1)) u (hypCenterIsom x₀ (hypPolarOrigin r θ))‖ =
        ‖mgradient (𝓡 (m + 1)) (u ∘ hypCenterIsom x₀) (hypPolarOrigin r θ)‖ by
      rw [← (hypCenterIsom x₀).mpullback_mgradient_comp hu, norm_eq_sqrt_real_inner,
        norm_eq_sqrt_real_inner, (hypCenterIsom x₀).isLocalRiemannianIsometry.inner_mpullback],
      horig (hu.comp _ ((hypCenterIsom x₀).toDiffeomorph.contMDiff.mdifferentiableAt (by simp)))]
    simp only [Function.comp_apply, hypPolarAt_eq_hypCenterIsom]
  intro w hw; let E := EuclideanSpace ℝ (Fin (m + 1))
  set g : E → ℝ := w ∘ WithMetric.toWithMetric (hypMetric m)
  set s := Real.sinh r; have hs : 0 < s := Real.sinh_pos_iff.mpr hr; set v : E := s • (θ : E)
  have hg : DifferentiableAt ℝ g v := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    have hw' : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) w (WithMetric.toWithMetric (hypMetric m) v) := hw
    exact hw'.comp _ (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
  set a : E := gradient g v
  have ha : ∀ z : E, ⟪a, z⟫_ℝ = fderiv ℝ g v z := fun z ↦ by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hgrad_w : mgradient (𝓡 (m + 1)) w (hypPolarOrigin r θ) =
      (tangentSpaceCastModel (𝓡 (m + 1)) (hypPolarOrigin r θ)).symm (a + ⟪v, a⟫_ℝ • v) := by
    symm; rw [eq_mgradient_iff]; intro ξ
    set z : E := tangentSpaceCastModel (𝓡 (m + 1)) (hypPolarOrigin r θ) ξ
    have hmvf : mvfderiv (𝓡 (m + 1)) w (hypPolarOrigin r θ) ξ = fderiv ℝ g v z := by
      rw [show w = g ∘ WithMetric.ofWithMetric from funext fun x ↦ by simp [g],
        WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
        mvfderiv_eq_fderiv]; rfl
    rw [hmvf, ← ha z, hypSpace_inner_def, ContinuousLinearEquiv.apply_symm_apply]
    change ⟪a + ⟪v, a⟫_ℝ • v, z⟫_ℝ - ⟪v, a + ⟪v, a⟫_ℝ • v⟫_ℝ * ⟪v, z⟫_ℝ / (1 + ‖v‖ ^ 2) = ⟪a, z⟫_ℝ
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq]; field_simp [(by positivity : 1 + ‖v‖ ^ 2 ≠ 0)]; ring
  have hnorm_w : ‖mgradient (𝓡 (m + 1)) w (hypPolarOrigin r θ)‖ ^ 2 = ‖a‖ ^ 2 + ⟪v, a⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hgrad_w, hypSpace_inner_def,
      ContinuousLinearEquiv.apply_symm_apply]
    change ⟪a + ⟪v, a⟫_ℝ • v, a + ⟪v, a⟫_ℝ • v⟫_ℝ -
      ⟪v, a + ⟪v, a⟫_ℝ • v⟫_ℝ * ⟪v, a + ⟪v, a⟫_ℝ • v⟫_ℝ / (1 + ‖v‖ ^ 2) = ‖a‖ ^ 2 + ⟪v, a⟫_ℝ ^ 2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm a v]
    field_simp [(by positivity : 1 + ‖v‖ ^ 2 ≠ 0)]; ring
  have hrad : deriv (fun t ↦ w (hypPolarOrigin t θ)) r = Real.cosh r * ⟪a, (θ : E)⟫_ℝ := by
    rw [show (fun t ↦ w (hypPolarOrigin t θ)) = g ∘ fun t ↦ Real.sinh t • (θ : E) from
      funext fun t ↦ by simp [g, hypPolarOrigin_def],
      (hg.hasFDerivAt.comp_hasDerivAt r ((Real.hasDerivAt_sinh r).smul_const (θ : E))).deriv,
      map_smul, smul_eq_mul, ha]
  have hsph_eq : mgradient (𝓡 m) (fun q : S ↦ w (hypPolarOrigin r q)) θ =
      s • mgradient (𝓡 m) (fun q : S ↦ inner ℝ a (q : E)) θ := by
    symm; rw [eq_mgradient_iff]; intro ξ
    have hsmul_d : DifferentiableAt ℝ (fun x : E ↦ s • x) (θ : E) :=
      differentiableAt_id.const_smul s
    have hι_md := (contMDiff_coe_sphere (n := m) (m := 1) θ).mdifferentiableAt one_ne_zero
    have hfder_s : fderiv ℝ (fun x : E ↦ s • x) (θ : E) = s • ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id (θ : E)).const_smul s).fderiv
    rw [real_inner_smul_left, inner_mgradient, mvfderiv_inner_coe_sphere,
      show (fun q : S ↦ w (hypPolarOrigin r q)) = (g ∘ fun x : E ↦ s • x) ∘ ((↑) : S → E) from
        funext fun q ↦ by simp [g, s, hypPolarOrigin_def],
      mvfderiv_comp_apply_of_differentiableAt (hg.comp (θ : E) hsmul_d) hι_md ξ,
      fderiv_comp (θ : E) hg hsmul_d, ContinuousLinearMap.comp_apply, hfder_s, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, ha]
  have hsph_norm : (Real.sinh r)⁻¹ ^ 2 *
      ‖mgradient (𝓡 m) (fun q : S ↦ w (hypPolarOrigin r q)) θ‖ ^ 2 =
      ‖a‖ ^ 2 - ⟪a, (θ : E)⟫_ℝ ^ 2 := by
    rw [hsph_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, ← mul_assoc]
    change s⁻¹ ^ 2 * s ^ 2 * _ = _
    rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul, norm_mgradient_inner_coe_sphere_sq]
  have hch_sq : Real.cosh r ^ 2 = 1 + s ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq r; dsimp only [s]; linarith
  rw [hnorm_w, hrad, hsph_norm, show ⟪v, a⟫_ℝ = s * ⟪a, (θ : E)⟫_ℝ by
    simp only [v, inner_smul_left, conj_trivial, real_inner_comm (θ : E) a],
    mul_pow, mul_pow, hch_sq]; ring

/-- **Polar decomposition of the Laplace–Beltrami operator** on `HypSpace m`. -/
theorem laplaceBeltrami_hypPolarAt {x₀ : HypSpace m} {u : HypSpace m → ℝ} {r : ℝ} (hr : 0 < r)
    (θ : S) (hu : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 u (hypPolarAt x₀ r θ)) :
    laplaceBeltrami (𝓡 (m + 1)) u (hypPolarAt x₀ r θ) =
      deriv (deriv (fun t ↦ u (hypPolarAt x₀ t θ))) r +
        (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv (fun t ↦ u (hypPolarAt x₀ t θ)) r +
        (Real.sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) (fun q : S ↦ u (hypPolarAt x₀ r q)) θ := by
  suffices horig : ∀ {w : HypSpace m → ℝ},
      ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 w (hypPolarOrigin r θ) →
      laplaceBeltrami (𝓡 (m + 1)) w (hypPolarOrigin r θ) =
        deriv (deriv (fun t ↦ w (hypPolarOrigin t θ))) r +
          (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv (fun t ↦ w (hypPolarOrigin t θ)) r +
          (Real.sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) (fun q : S ↦ w (hypPolarOrigin r q)) θ by
    rw [hypPolarAt_eq_hypCenterIsom] at hu ⊢
    rw [← (hypCenterIsom x₀).laplaceBeltrami_comp hu,
      horig (hu.comp _ ((hypCenterIsom x₀).toDiffeomorph.contMDiff.contMDiffAt.of_le (by simp)))]
    simp only [Function.comp_apply, hypPolarAt_eq_hypCenterIsom]
  intro w hw; let E := EuclideanSpace ℝ (Fin (m + 1))
  set g : E → ℝ := w ∘ WithMetric.toWithMetric (hypMetric m)
  set s := Real.sinh r; have hs : 0 < s := Real.sinh_pos_iff.mpr hr; set v : E := s • (θ : E)
  have hw' : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 w (WithMetric.toWithMetric (hypMetric m) v) := hw
  have hg : ContDiffAt ℝ 2 g v := contMDiffAt_iff_contDiffAt.1 <|
    hw'.comp v (WithMetric.contMDiff_toWithMetric (k := 2) v)
  have hlap_h := hypSpace_laplaceBeltrami_comp_ofWithMetric hg
  rw [show g ∘ WithMetric.ofWithMetric = w from funext fun x ↦ by simp [g]] at hlap_h
  have hpol := TauCeti.laplacian_polar_decomp (n := m) (F := g) (p := θ) hs hg
  set ψ : ℝ → ℝ := fun τ ↦ g (τ • (θ : E))
  have hsmul_hd : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ t • (θ : E)) (θ : E) τ := fun τ ↦ by
    simpa only [id_eq, one_smul] using (hasDerivAt_id τ).smul_const (θ : E)
  have hψ_d1 : ∀ᶠ τ in 𝓝 s, HasDerivAt ψ (fderiv ℝ g (τ • (θ : E)) (θ : E)) τ := by
    filter_upwards [((continuous_id.smul (continuous_const (y := (θ : E)))).continuousAt).eventually
      ((hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp))] with τ hτ
    exact hτ.hasFDerivAt.comp_hasDerivAt τ (hsmul_hd τ)
  have hψ1 : deriv ψ s = fderiv ℝ g v (θ : E) := hψ_d1.self_of_nhds.deriv
  have hDF : DifferentiableAt ℝ (fderiv ℝ g) v :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hψ2 : deriv (deriv ψ) s = fderiv ℝ (fderiv ℝ g) v (θ : E) (θ : E) := by
    have hev : deriv ψ =ᶠ[𝓝 s] fun τ ↦ fderiv ℝ g (τ • (θ : E)) (θ : E) :=
      hψ_d1.mono fun _ h ↦ h.deriv
    have hd2 : HasDerivAt (fun τ ↦ fderiv ℝ g (τ • (θ : E)) (θ : E))
        (fderiv ℝ (fderiv ℝ g) v (θ : E) (θ : E)) s :=
      (ContinuousLinearMap.apply ℝ ℝ (θ : E)).hasFDerivAt.comp_hasDerivAt s
        (hDF.hasFDerivAt.comp_hasDerivAt s (hsmul_hd s))
    rw [hev.deriv_eq, hd2.deriv]
  set φ : ℝ → ℝ := fun t ↦ w (hypPolarOrigin t θ)
  have hφ_eq : φ = ψ ∘ Real.sinh := funext fun t ↦ by simp [φ, ψ, g, hypPolarOrigin_def]
  have hψ_cd2 : ContDiffAt ℝ 2 ψ s :=
    ContDiffAt.comp (g := g) s hg (contDiff_id.smul (contDiff_const (c := (θ : E)))).contDiffAt
  have hφ_d1 : ∀ᶠ t in 𝓝 r, HasDerivAt φ (Real.cosh t * deriv ψ (Real.sinh t)) t := by
    filter_upwards [(Real.continuous_sinh.continuousAt).eventually
      ((hψ_cd2.eventually (by simp)).mono fun τ hτ ↦ hτ.differentiableAt (by simp))] with t ht
    rw [hφ_eq, mul_comm]; exact ht.hasDerivAt.comp t (Real.hasDerivAt_sinh t)
  have hψ'_d : DifferentiableAt ℝ (deriv ψ) s :=
    (hψ_cd2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφ2 : deriv (deriv φ) r = s * deriv ψ s + Real.cosh r ^ 2 * deriv (deriv ψ) s := by
    have hev : deriv φ =ᶠ[𝓝 r] fun t ↦ Real.cosh t * deriv ψ (Real.sinh t) :=
      hφ_d1.mono fun _ h ↦ h.deriv
    have hd_comp : HasDerivAt (fun t ↦ deriv ψ (Real.sinh t))
        (deriv (deriv ψ) s * Real.cosh r) r := by
      simpa only [Function.comp_def] using hψ'_d.hasDerivAt.comp r (Real.hasDerivAt_sinh r)
    have hd : HasDerivAt (fun t ↦ Real.cosh t * deriv ψ (Real.sinh t))
        (s * deriv ψ s + Real.cosh r * (deriv (deriv ψ) s * Real.cosh r)) r :=
      (Real.hasDerivAt_cosh r).mul hd_comp
    rw [hev.deriv_eq, hd.deriv]; ring
  have hch_sq : Real.cosh r ^ 2 = 1 + s ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq r; dsimp only [s]; linarith
  rw [show (fun q : S ↦ w (hypPolarOrigin r q)) = fun q : S ↦ g (s • (q : E)) from
    funext fun q ↦ by simp [g, s, hypPolarOrigin_def]]
  change laplaceBeltrami (𝓡 (m + 1)) w (WithMetric.toWithMetric (hypMetric m) v) =
    deriv (deriv φ) r + (m : ℝ) * (Real.cosh r / s) * deriv φ r +
      s⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) (fun q : S ↦ g (s • (q : E))) θ
  rw [hlap_h, hpol, show fderiv ℝ g v v = s * deriv ψ s by rw [hψ1, map_smul, smul_eq_mul],
    show fderiv ℝ (fderiv ℝ g) v v v = s ^ 2 * deriv (deriv ψ) s by
      rw [hψ2]; simp only [v, map_smul, smul_apply, smul_eq_mul]; ring,
    hφ_d1.self_of_nhds.deriv, hφ2]
  push_cast; field_simp [hs.ne']; rw [hch_sq]; ring

/-! ### Compact Support Away from `x₀`, Radial Profiles, and Concrete Witnesses -/

/-- If `u` has compact support on `HypSpace m` and `x₀ ∉ tsupport u`, then `hypDist x₀` on
`tsupport u` is bounded in `[a, b] ⊂ (0, ∞)`, and `u (hypPolarAt x₀ r θ) = 0` outside `[a, b]`. -/
theorem exists_Icc_support_hypPolarAt {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hcomp : HasCompactSupport u) (h0 : tsupport u ⊆ {x₀}ᶜ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (∀ x ∈ tsupport u, hypDist x₀ x ∈ Icc a b) ∧
      ∀ r : ℝ, 0 ≤ r → r ∉ Icc a b → ∀ θ, u (hypPolarAt x₀ r θ) = 0 := by
  rcases (tsupport u).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ hx ↦ (hemp ▸ hx).elim,
      fun _ _ _ _ ↦ image_eq_zero_of_notMem_tsupport (by simp [hemp])⟩
  · obtain ⟨x_min, hmin_mem, hmin⟩ :=
      hcomp.exists_isMinOn hne (continuous_hypDist_right x₀).continuousOn
    obtain ⟨x_max, _, hmax⟩ :=
      hcomp.exists_isMaxOn hne (continuous_hypDist_right x₀).continuousOn
    have hmem : ∀ x ∈ tsupport u, hypDist x₀ x ∈ Icc (hypDist x₀ x_min) (hypDist x₀ x_max) :=
      fun x hx ↦ ⟨hmin hx, hmax hx⟩
    exact ⟨hypDist x₀ x_min, hypDist x₀ x_max, hypDist_pos_iff.mpr (Ne.symm (h0 hmin_mem)),
      (hmem x_max ‹_›).1, hmem, fun r hr hr_out θ ↦
      image_eq_zero_of_notMem_tsupport fun hp ↦ hr_out (hypDist_hypPolarAt hr x₀ θ ▸ hmem _ hp)⟩

/-- The topological support of `hypRadialDeriv x₀ u` is contained in `tsupport u`. -/
theorem tsupport_hypRadialDeriv_subset (x₀ : HypSpace m) (u : HypSpace m → ℝ) :
    tsupport (hypRadialDeriv x₀ u) ⊆ tsupport u :=
  (isClosed_tsupport u).closure_subset_iff.2 fun _ (hy : hypRadialDeriv x₀ u _ ≠ 0) ↦
    by_contra fun hnot ↦ hy <| by
      rw [hypRadialDeriv, mgradient_eq_zero_iff.2
        ((notMem_tsupport_iff_eventuallyEq.1 hnot).mvfderiv_eq.trans mvfderiv_zero),
        inner_zero_left]

/-- Compact support of `u` transfers to `hypRadialDeriv x₀ u`. -/
theorem hasCompactSupport_hypRadialDeriv (x₀ : HypSpace m) {u : HypSpace m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (hypRadialDeriv x₀ u) :=
  hu.inner_mgradient (hypRadialVec x₀)

/-- If `u` is smooth (`C^∞`) on `HypSpace m` and `x₀ ∉ tsupport u`, then `hypRadialDeriv x₀ u`
is globally smooth (`C^∞`) on `HypSpace m`. -/
theorem contMDiff_hypRadialDeriv {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ u) (h0 : tsupport u ⊆ {x₀}ᶜ) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ (hypRadialDeriv x₀ u) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  let _ : IsManifold (𝓡 (m + 1)) ((∞ : ℕ∞ω) + 1) (HypSpace m) := inferInstance
  exact ContMDiffAt.inner_bundle (IB := 𝓡 (m + 1)) (F := EuclideanSpace ℝ (Fin (m + 1)))
    (E := fun z : HypSpace m ↦ TangentSpace (𝓡 (m + 1)) z) (b := id)
    (contMDiffAt_mgradient (n := ∞) (by simpa using hu.contMDiffAt))
    (contMDiffAt_hypRadialVec le_rfl (h0 (tsupport_hypRadialDeriv_subset x₀ u hx)))

/-- If `tsupport g ⊆ (0, ∞)`, `x ↦ g (hypDist x₀ x)` is supported away from `x₀`. -/
theorem tsupport_comp_hypDist_subset (x₀ : HypSpace m) {g : ℝ → ℝ} (h0 : tsupport g ⊆ Ioi 0) :
    tsupport (fun x ↦ g (hypDist x₀ x)) ⊆ {x₀}ᶜ :=
  (((isClosed_tsupport g).preimage (continuous_hypDist_right x₀)).closure_subset_iff.2
    fun _ hx ↦ subset_tsupport g hx).trans fun _ hx ↦ Ne.symm (hypDist_pos_iff.mp (h0 hx))

/-- If `g : ℝ → ℝ` is `C^∞` and `tsupport g ⊆ (0, ∞)`, then `x ↦ g (hypDist x₀ x)` is globally
`C^∞` on `HypSpace m`. -/
theorem contMDiff_comp_hypDist (x₀ : HypSpace m) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h0 : tsupport g ⊆ Ioi 0) : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ (fun x ↦ g (hypDist x₀ x)) :=
  contMDiff_of_tsupport fun x hx ↦ hg.contDiffAt.contMDiffAt.comp x
    (contMDiffAt_hypDist_right (tsupport_comp_hypDist_subset x₀ h0 hx))

/-- If `g : ℝ → ℝ` has compact support, then `x ↦ g (hypDist x₀ x)` has compact support on
`HypSpace m`. -/
theorem hasCompactSupport_comp_hypDist (x₀ : HypSpace m) {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ g (hypDist x₀ x)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨R, hR⟩ := hg.isBounded.subset_closedBall (0 : ℝ)
  have hK : IsCompact ((fun v : E ↦ hypCenterIsom x₀ (WithMetric.toWithMetric (hypMetric m) v)) ''
      Metric.closedBall 0 (Real.sinh (max R 0))) :=
    (isCompact_closedBall (0 : E) _).image
      ((hypCenterIsom x₀).toDiffeomorph.continuous.comp WithMetric.continuous_toWithMetric)
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  have hmem := hR (subset_tsupport g hx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hypDist_nonneg x₀ x)] at hmem
  refine ⟨((hypCenterIsom x₀).symm x).ofWithMetric, ?_, by
    dsimp only; rw [WithMetric.toWithMetric_ofWithMetric, (hypCenterIsom x₀).apply_symm_apply]⟩
  rw [mem_closedBall_zero_iff, ← sinh_hypDist_hypOrigin, hypCenterIsom_symm_apply,
    ← boostTo_inv_smul_self x₀, hypDist_smul]
  exact Real.sinh_le_sinh.mpr (hmem.trans (le_max_left R 0))

/-- Radial derivative of a `C¹` radial profile `u(x) = g(hypDist x₀ x)`. -/
theorem hypRadialDeriv_comp_hypDist (x₀ : HypSpace m) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : HypSpace m) : hypRadialDeriv x₀ (fun z ↦ g (hypDist x₀ z)) x =
      if x.ofWithMetric = x₀.ofWithMetric then 0 else deriv g (hypDist x₀ x) := by
  by_cases hx : x = x₀
  · rw [hx]; simp
  · simp only [WithMetric.ofWithMetric_inj.not.mpr hx, ↓reduceIte]
    have hr : 0 < hypDist x₀ x := hypDist_pos_iff.mpr (Ne.symm hx)
    have hmd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) (fun z ↦ g (hypDist x₀ z)) x :=
      (hg.contDiffAt.contMDiffAt.comp x ((contMDiffAt_hypDist_right hx).of_le (by simp))
        ).mdifferentiableAt one_ne_zero
    conv_lhs => rw [← hypPolarAt_hypDist_hypPolarDir hx]
    rw [hypRadialDeriv_hypPolarAt hr (hypPolarDir x₀ x)
      (by rwa [hypPolarAt_hypDist_hypPolarDir hx])]
    have hev : (fun t ↦ g (hypDist x₀ (hypPolarAt x₀ t (hypPolarDir x₀ x)))) =ᶠ[𝓝 (hypDist x₀ x)]
        g := by filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht; rw [hypDist_hypPolarAt ht.le]
    rw [hev.deriv_eq]

/-- For a `C¹` radial profile `u = g ∘ hypDist x₀` supported in `(0, ∞)`, the full Riemannian
gradient equals `hypRadialGrad x₀ u` everywhere on `HypSpace m`. -/
theorem mgradient_comp_hypDist (x₀ : HypSpace m) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (h0 : tsupport g ⊆ Ioi 0) (x : HypSpace m) :
    mgradient (𝓡 (m + 1)) (fun z ↦ g (hypDist x₀ z)) x =
      hypRadialGrad x₀ (fun z ↦ g (hypDist x₀ z)) x := by
  by_cases hx : x = x₀
  · rw [hx]; have hnot : x₀ ∉ tsupport (fun z ↦ g (hypDist x₀ z)) :=
      fun h ↦ tsupport_comp_hypDist_subset x₀ h0 h rfl
    rw [hypRadialGrad_self, mgradient_eq_zero_iff,
      (notMem_tsupport_iff_eventuallyEq.1 hnot).mvfderiv_eq, mvfderiv_zero]
  · have hd_md := (contMDiffAt_hypDist_right hx).mdifferentiableAt (by simp)
    have hr : 0 < hypDist x₀ x := hypDist_pos_iff.mpr (Ne.symm hx)
    have hev_id : (fun t ↦ hypDist x₀ (hypPolarAt x₀ t (hypPolarDir x₀ x))) =ᶠ[𝓝 (hypDist x₀ x)]
        id := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht; exact hypDist_hypPolarAt ht.le _ _
    have hgrad_d : mgradient (𝓡 (m + 1)) (hypDist x₀) x = hypRadialVec x₀ x := by
      have hnorm1 : ‖mgradient (𝓡 (m + 1)) (hypDist x₀) x‖ ^ 2 = 1 := by
        conv_lhs => rw [← hypPolarAt_hypDist_hypPolarDir hx]
        rw [norm_sq_mgradient_hypPolarAt hr (hypPolarDir x₀ x)
            (by rwa [hypPolarAt_hypDist_hypPolarDir hx]), hev_id.deriv_eq, deriv_id,
          show (fun q : S ↦ hypDist x₀ (hypPolarAt x₀ (hypDist x₀ x) q)) = fun _ ↦ hypDist x₀ x
            from funext fun q ↦ hypDist_hypPolarAt hr.le x₀ q, mgradient_const]; simp
      have hin1 : inner ℝ (mgradient (𝓡 (m + 1)) (hypDist x₀) x) (hypRadialVec x₀ x) = 1 := by
        rw [← hypRadialDeriv_def]; conv_lhs => rw [← hypPolarAt_hypDist_hypPolarDir hx]
        rw [hypRadialDeriv_hypPolarAt hr (hypPolarDir x₀ x)
          (by rwa [hypPolarAt_hypDist_hypPolarDir hx]), hev_id.deriv_eq, deriv_id]
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖), norm_sub_sq_real,
        hnorm1, norm_hypRadialVec hx, hin1]; ring
    rw [hypRadialGrad_def, hypRadialDeriv_comp_hypDist x₀ hg x,
      ite_eq_right_iff.2 fun h ↦ (WithMetric.ofWithMetric_inj.not.mpr hx h).elim, ← hgrad_d]
    exact mgradient_comp_deriv (I := 𝓡 (m + 1)) (f := hypDist x₀)
      (hg.contDiffAt.differentiableAt one_ne_zero) hd_md

/-- For a `C²` radial profile `u = g ∘ hypDist x₀` supported in `(0, ∞)`, the Laplace–Beltrami
operator equals `hypRadialLaplace x₀ u` everywhere on `HypSpace m`. -/
theorem laplaceBeltrami_comp_hypDist (x₀ : HypSpace m) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : tsupport g ⊆ Ioi 0) (x : HypSpace m) :
    laplaceBeltrami (𝓡 (m + 1)) (fun z ↦ g (hypDist x₀ z)) x =
      hypRadialLaplace x₀ (fun z ↦ g (hypDist x₀ z)) x := by
  set u : HypSpace m → ℝ := fun z ↦ g (hypDist x₀ z)
  by_cases hx : x = x₀
  · rw [hx]
    have hsub_grad : tsupport (α := EuclideanSpace ℝ (Fin (m + 1)))
        (mgradient (𝓡 (m + 1)) u) ⊆ tsupport u :=
      (isClosed_tsupport u).closure_subset_iff.2 fun _ (hy : mgradient (𝓡 (m + 1)) u _ ≠ 0) ↦
        by_contra fun hy0 ↦ hy <| mgradient_eq_zero_iff.2
          ((notMem_tsupport_iff_eventuallyEq.1 hy0).mvfderiv_eq.trans mvfderiv_zero)
    rw [hypRadialLaplace_self, laplaceBeltrami_def, divergence_eq_zero_of_notMem_tsupport _
      fun h ↦ tsupport_comp_hypDist_subset x₀ h0 (hsub_grad h) rfl]
  · have hr : 0 < hypDist x₀ x := hypDist_pos_iff.mpr (Ne.symm hx)
    have hu_pol : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 u
        (hypPolarAt x₀ (hypDist x₀ x) (hypPolarDir x₀ x)) := by
      rw [hypPolarAt_hypDist_hypPolarDir hx]
      exact hg.contDiffAt.contMDiffAt.comp x ((contMDiffAt_hypDist_right hx).of_le (by simp))
    conv_lhs => rw [← hypPolarAt_hypDist_hypPolarDir hx]
    conv_rhs => rw [← hypPolarAt_hypDist_hypPolarDir hx]
    rw [laplaceBeltrami_hypPolarAt hr (hypPolarDir x₀ x) hu_pol,
      hypRadialLaplace_hypPolarAt hr (hypPolarDir x₀ x) hu_pol,
      show (fun q : S ↦ u (hypPolarAt x₀ (hypDist x₀ x) q)) = fun _ ↦ g (hypDist x₀ x) from
        funext fun q ↦ by simp [u, hypDist_hypPolarAt hr.le], laplaceBeltrami_const]; simp

/-- **Concrete radial witness (`cosh r` eigenfunction):**
`Δ_{H^{m+1}} hypTime = (m + 1) hypTime`. -/
theorem laplaceBeltrami_hypTime_witness (x : HypSpace m) :
    laplaceBeltrami (𝓡 (m + 1)) (fun z : HypSpace m ↦ hypTime z.ofWithMetric) x =
      ((m + 1 : ℕ) : ℝ) * hypTime x.ofWithMetric := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set u : HypSpace m → ℝ := fun z ↦ hypTime z.ofWithMetric
  have hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 u :=
    (contDiff_hypTime.of_le (by simp)).contMDiff.comp WithMetric.contMDiff_ofWithMetric
  by_cases hx : x = hypOrigin m
  · rw [hx, show u = hypTime ∘ WithMetric.ofWithMetric from rfl,
      hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin
        (contDiff_hypTime.of_le (by simp)).contDiffAt]
    let ρ : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s)
    let q : E → ℝ := fun y ↦ ‖y‖ ^ 2
    have hρ_cd : ContDiffAt ℝ 2 ρ (q 0) :=
      (Real.contDiffAt_sqrt (by simp [q])).comp _ (contDiff_const.add contDiff_id).contDiffAt
    have hρ1 : deriv ρ 0 = 2⁻¹ := by
      have hd : HasDerivAt ρ (1 / (2 * Real.sqrt (1 + 0)) * 1) 0 :=
        (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp (0 : ℝ)
          ((hasDerivAt_id 0).const_add 1)
      simpa using hd.deriv
    have hg0 : gradient q 0 = 0 := ext_inner_right ℝ fun w ↦ by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
        (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.fderiv]; simp
    have hlap0 := ContDiffAt.laplacian_comp (F := ρ) (q := q) (x := (0 : E)) hρ_cd
      (contDiff_norm_sq ℝ).contDiffAt
    have hq0 : q 0 = 0 := by simp [q]
    rw [hq0, hρ1, hg0, norm_zero, show (0 : ℝ) ^ 2 = 0 by ring, mul_zero, zero_add,
      show q = fun y : E ↦ ‖y‖ ^ 2 from rfl, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin] at hlap0
    rw [ofWithMetric_hypOrigin, hypTime_zero,
      show (hypTime : E → ℝ) = ρ ∘ fun y : E ↦ ‖y‖ ^ 2 from funext hypTime_def, hlap0]
    push_cast; ring
  · have hr : 0 < hypDist (hypOrigin m) x := hypDist_pos_iff.mpr (Ne.symm hx)
    set r := hypDist (hypOrigin m) x; set θ := hypPolarDir (hypOrigin m) x
    rw [← hypPolarAt_hypDist_hypPolarDir hx, laplaceBeltrami_hypPolarAt hr θ hu.contMDiffAt,
      show (fun t ↦ u (hypPolarAt (hypOrigin m) t θ)) = Real.cosh from
        funext fun t ↦ by simp [u, hypTime_hypPolarOrigin],
      Real.deriv_cosh, Real.deriv_sinh,
      show (fun q : S ↦ u (hypPolarAt (hypOrigin m) r q)) = fun _ ↦ Real.cosh r from
        funext fun q ↦ by simp [u, hypTime_hypPolarOrigin],
      laplaceBeltrami_const, mul_zero, add_zero, hypPolarAt_hypOrigin, hypTime_hypPolarOrigin]
    field_simp [(Real.sinh_pos_iff.mpr hr).ne']; push_cast; ring

/-- **Concrete non-radial witness on `HypSpace 1` (`H²`):** for `u(x) = (x.ofWithMetric 0)²` at
`hypPolarOrigin r θ` (`r > 0`), `u_r = 2 sinh r cosh r θ₀²` and `Δ_{H²} u = 2 + 6 sinh² r θ₀²`. -/
theorem polar_nonradial_sq_witness {r : ℝ} (hr : 0 < r)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let u : HypSpace 1 → ℝ := fun x ↦ (x.ofWithMetric 0) ^ 2
    hypRadialDeriv (hypOrigin 1) u (hypPolarOrigin r θ) =
        2 * Real.sinh r * Real.cosh r * (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 ∧
      laplaceBeltrami (𝓡 2) u (hypPolarOrigin r θ) =
        2 + 6 * Real.sinh r ^ 2 * (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := by
  intro u; let E2 := EuclideanSpace ℝ (Fin 2)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let g : E2 → ℝ := fun v ↦ (p0 v) ^ 2
  have hg : ContDiff ℝ ∞ g := p0.contDiff.pow 2
  have hu_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u :=
    hg.contMDiff.comp (WithMetric.contMDiff_ofWithMetric (g := hypMetric 1))
  refine ⟨?_, ?_⟩
  · have h1 := hypRadialDeriv_hypPolarAt (x₀ := hypOrigin 1) (u := u) hr θ
      (hu_cd.contMDiffAt.mdifferentiableAt (by simp))
    simp only [hypPolarAt_hypOrigin] at h1
    rw [h1, show (fun t ↦ u (hypPolarOrigin t θ)) = fun t ↦ Real.sinh t ^ 2 * (θ : E2) 0 ^ 2 from
      funext fun t ↦ by simp [u, ofWithMetric_hypPolarOrigin, mul_pow],
      (show HasDerivAt (fun t ↦ Real.sinh t ^ 2 * (θ : E2) 0 ^ 2)
        (2 * Real.sinh r * Real.cosh r * (θ : E2) 0 ^ 2) r by
        simpa [mul_assoc] using ((Real.hasDerivAt_sinh r).pow 2).mul_const ((θ : E2) 0 ^ 2)).deriv]
  · set v : E2 := Real.sinh r • (θ : E2)
    have hlap := hypSpace_laplaceBeltrami_comp_ofWithMetric (m := 1) (g := g) (v := v)
      (hg.contDiffAt.of_le (by simp))
    have hfg : ∀ y : E2, fderiv ℝ g y = (2 * p0 y) • (p0 : E2 →L[ℝ] ℝ) := fun y ↦ by
      simpa [g] using (p0.hasFDerivAt (x := y).pow 2).fderiv
    have hfg2 : fderiv ℝ (fderiv ℝ g) v =
        ((2 : ℝ) • (p0 : E2 →L[ℝ] ℝ)).smulRight (p0 : E2 →L[ℝ] ℝ) := by
      rw [funext hfg]; exact ((p0.hasFDerivAt.const_mul 2).smul_const (p0 : E2 →L[ℝ] ℝ)).fderiv
    have hΔg : Δ g v = 2 := by
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b) v,
        Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfg2]
      have hb0 : p0 (b 0) = 1 := by change (b 0) 0 = 1; simp [b]
      have hb1 : p0 (b 1) = 0 := by change (b 1) 0 = 0; simp [b]
      simp [hb0, hb1]
    have hp0v : p0 v = Real.sinh r * (θ : E2) 0 := by rw [map_smul, smul_eq_mul]; rfl
    change laplaceBeltrami (𝓡 2) (g ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric (hypMetric 1) v) = _
    rw [hlap, hΔg, show fderiv ℝ g v v = 2 * Real.sinh r ^ 2 * (θ : E2) 0 ^ 2 by
      rw [hfg v, smul_apply, smul_eq_mul, hp0v]; ring,
      show fderiv ℝ (fderiv ℝ g) v v v = 2 * Real.sinh r ^ 2 * (θ : E2) 0 ^ 2 by
      rw [hfg2, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, smul_eq_mul, hp0v]
      ring]
    push_cast; ring

end RadialAndPolarCalculus

end TauCeti.Mostow

end
