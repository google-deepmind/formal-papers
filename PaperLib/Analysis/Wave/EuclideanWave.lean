/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.SphericalMean
public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Kirchhoff Waves, Archimedes Cap Measure, and Sharp Huygens Decay in Euclidean Three-Space

In a three-dimensional real inner product space `E` (`Module.finrank ℝ E = 3`), the 3D Darboux
factorization `∂_r² (r • M_f(r, x)) = r • Δ_x M_f(r, x)` yields Kirchhoff's explicit solution of
the Cauchy problem `∂_τ² u - Δ_x u = 0` in a real Banach space `F`, its `2`-dimensional Hausdorff
surface integral form, `C^k` regularity, singular-time Cauchy limits, Archimedes' spherical cap
measure `σ(C(u, t)) = 2π(1 - t)`, sphere-ball intersection area bounds, uniform `O(|τ - τ₀|⁻¹)`
compact-support decay, and the sharp Huygens principle.

## Main declarations

* `TauCeti.toSphere_univ_of_finrank_three`, `TauCeti.volume_toSphere_univ_of_finrank_three`,
  `TauCeti.sphericalMean_eq_surfaceIntegral_of_finrank_three`
* `TauCeti.kirchhoffWaveOp`, `TauCeti.kirchhoffWaveOpExpanded`, `TauCeti.kirchhoffWaveOpSurface`,
  `TauCeti.kirchhoffWaveOp_eq_expanded`, `TauCeti.kirchhoffWaveOp_eq_surface`,
  `TauCeti.kirchhoffWaveOp_shift`, `TauCeti.kirchhoffWaveOp_self`
* `TauCeti.contDiff_radialDerivSphericalMean`, `TauCeti.contDiff_kirchhoffWaveOp`,
  `TauCeti.deriv_kirchhoffWaveOp`, `TauCeti.deriv_kirchhoffWaveOp_self`,
  `TauCeti.laplacian_radialDerivSphericalMean`, `TauCeti.kirchhoffWaveOp_waveEq`,
  `TauCeti.kirchhoffWaveOp_zero_waveEq`, `TauCeti.tendsto_kirchhoffWaveOp_initialTime`,
  `TauCeti.tendsto_deriv_kirchhoffWaveOp_initialTime`, `TauCeti.tendsto_kirchhoffWaveOp_zero_right`,
  `TauCeti.tendsto_deriv_kirchhoffWaveOp_zero_right`
* `TauCeti.toSphere_closedSphericalCap_of_finrank_three`,
  `TauCeti.toSphere_real_closedSphericalCap_of_finrank_three`,
  `TauCeti.euclideanHausdorffMeasure_closedSphericalCap_of_finrank_three`,
  `TauCeti.toSphere_sphere_inter_closedBall_le`,
  `TauCeti.toSphere_real_sphere_inter_closedBall_le`,
  `TauCeti.euclideanHausdorffMeasure_sphere_inter_closedBall_le`,
  `TauCeti.norm_kirchhoffWaveOp_le_of_support_subset`,
  `TauCeti.kirchhoffWaveOp_eq_zero_of_disjoint_sphere`,
  `TauCeti.kirchhoffWaveOp_eq_zero_of_lt_abs_sub`,
  `TauCeti.kirchhoffWaveOp_eq_zero_of_abs_sub_lt`, `TauCeti.kirchhoffWaveOp_witness_norm_sq_fin3`
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Three-dimensional sphere area and surface integral bridge -/

section SphereAreaThree

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a three-dimensional real inner product space, the unit sphere has surface measure `4π`. -/
theorem toSphere_univ_of_finrank_three (hdim : Module.finrank ℝ E = 3) :
    (volume : Measure E).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by omega) (0 : E) 1, hdim]
  norm_num [Nat.doubleFactorial]
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- In three dimensions, the real surface measure of the unit sphere equals `4π`. -/
theorem volume_toSphere_univ_of_finrank_three (hdim : Module.finrank ℝ E = 3) :
    (volume : Measure E).toSphere.real univ = 4 * Real.pi := by
  rw [measureReal_def, toSphere_univ_of_finrank_three hdim, ENNReal.toReal_ofReal (by positivity)]

/-- In three dimensions, for `r > 0`, the spherical mean equals the normalized `2`-dimensional
Hausdorff surface integral over `sphere x r`. -/
theorem sphericalMean_eq_surfaceIntegral_of_finrank_three (hdim : Module.finrank ℝ E = 3)
    (f : E → F) {r : ℝ} (hr : 0 < r) (x : E) :
    sphericalMean f r x = (4 * Real.pi * r ^ 2)⁻¹ • ∫ y in sphere x r, f y ∂μHE[2] := by
  have hres : (μHE[2] : Measure E).restrict (sphere 0 1) = (volume : Measure E).toSphere.map (↑) :=
    by simpa [hdim] using (euclideanHausdorffMeasure_restrict_sphere (E := E))
  rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 x hr, hres,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map,
    sphericalMean_eq_integral, volume_toSphere_univ_of_finrank_three hdim, smul_smul]
  congr 1; field_simp [hr.ne', Real.pi_ne_zero]

end SphereAreaThree

/-! ### Kirchhoff wave operator and representation equivalence -/

section KirchhoffSurfaceDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **outward-normal Hausdorff surface integral representation** of the Kirchhoff wave operator
on `sphere x (τ - τ₀)` against `μHE[2]`. -/
def kirchhoffWaveOpSurface (f g : E → F) (τ₀ τ : ℝ) (x : E) : F :=
  (4 * Real.pi * (τ - τ₀) ^ 2)⁻¹ • ∫ y in sphere x (τ - τ₀),
    (f y + (τ - τ₀) • fderiv ℝ f y ((‖y - x‖)⁻¹ • (y - x)) + (τ - τ₀) • g y) ∂μHE[2]

theorem kirchhoffWaveOpSurface_def (f g : E → F) (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOpSurface f g τ₀ τ x = (4 * Real.pi * (τ - τ₀) ^ 2)⁻¹ •
      ∫ y in sphere x (τ - τ₀),
        (f y + (τ - τ₀) • fderiv ℝ f y ((‖y - x‖)⁻¹ • (y - x)) + (τ - τ₀) • g y) ∂μHE[2] := by
  rfl

end KirchhoffSurfaceDef

section KirchhoffDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Kirchhoff spherical-means wave operator** for initial data `(f, g)` at initial time `τ₀`,
evaluated at time `τ` and spatial point `x`. -/
def kirchhoffWaveOp (f g : E → F) (τ₀ τ : ℝ) (x : E) : F :=
  deriv (fun s ↦ (s - τ₀) • sphericalMean f (s - τ₀) x) τ +
    (τ - τ₀) • sphericalMean g (τ - τ₀) x

/-- The **expanded radial-derivative representation** of the Kirchhoff wave operator. -/
def kirchhoffWaveOpExpanded (f g : E → F) (τ₀ τ : ℝ) (x : E) : F :=
  sphericalMean f (τ - τ₀) x + (τ - τ₀) • radialDerivSphericalMean f (τ - τ₀) x +
    (τ - τ₀) • sphericalMean g (τ - τ₀) x

theorem kirchhoffWaveOp_def (f g : E → F) (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp f g τ₀ τ x = deriv (fun s ↦ (s - τ₀) • sphericalMean f (s - τ₀) x) τ +
      (τ - τ₀) • sphericalMean g (τ - τ₀) x := by rfl

theorem kirchhoffWaveOpExpanded_def (f g : E → F) (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOpExpanded f g τ₀ τ x = sphericalMean f (τ - τ₀) x +
      (τ - τ₀) • radialDerivSphericalMean f (τ - τ₀) x +
      (τ - τ₀) • sphericalMean g (τ - τ₀) x := by rfl

@[simp]
theorem kirchhoffWaveOp_zero (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp (0 : E → F) 0 τ₀ τ x = 0 := by simp [kirchhoffWaveOp_def]

@[simp]
theorem kirchhoffWaveOpExpanded_zero (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOpExpanded (0 : E → F) 0 τ₀ τ x = 0 := by simp [kirchhoffWaveOpExpanded_def]

/-- Time-translation invariance: `K_{f,g}(τ₀, τ, x)` depends only on `τ - τ₀`. -/
theorem kirchhoffWaveOp_shift (f g : E → F) (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp f g τ₀ τ x = kirchhoffWaveOp f g 0 (τ - τ₀) x := by
  simp only [kirchhoffWaveOp_def, sub_zero]; congr 1
  simpa only [Function.comp_def] using
    deriv_comp_sub_const (f := fun r ↦ r • sphericalMean f r x) τ₀ τ

@[simp]
theorem kirchhoffWaveOp_neg (f g : E → F) (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp (-f) (-g) τ₀ τ x = -kirchhoffWaveOp f g τ₀ τ x := by
  rw [kirchhoffWaveOp_def, kirchhoffWaveOp_def,
    show (fun s ↦ (s - τ₀) • sphericalMean (-f) (s - τ₀) x) =
      -(fun s ↦ (s - τ₀) • sphericalMean f (s - τ₀) x) from
      funext fun s ↦ by simp [sphericalMean_neg],
    deriv.neg, sphericalMean_neg, smul_neg, neg_add]

private lemma hasDerivAt_sub_smul_sphericalMean {f : E → F} (hf : ContDiff ℝ 1 f)
    (τ₀ τ : ℝ) (x : E) :
    HasDerivAt (fun s ↦ (s - τ₀) • sphericalMean f (s - τ₀) x)
      (sphericalMean f (τ - τ₀) x + (τ - τ₀) • radialDerivSphericalMean f (τ - τ₀) x) τ := by
  have hsub := (hasDerivAt_id' τ).sub_const τ₀
  have hM : HasDerivAt (fun s ↦ sphericalMean f (s - τ₀) x)
      (radialDerivSphericalMean f (τ - τ₀) x) τ := by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_sphericalMean hf (τ - τ₀) x).scomp τ hsub
  refine (hsub.smul hM).congr_deriv ?_; rw [one_smul, add_comm]

/-- For `f ∈ C^1(E, F)`, `kirchhoffWaveOp` equals `kirchhoffWaveOpExpanded` everywhere. -/
theorem kirchhoffWaveOp_eq_expanded {f : E → F} (hf : ContDiff ℝ 1 f) (g : E → F)
    (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp f g τ₀ τ x = kirchhoffWaveOpExpanded f g τ₀ τ x := by
  rw [kirchhoffWaveOp_def, kirchhoffWaveOpExpanded_def,
    (hasDerivAt_sub_smul_sphericalMean hf τ₀ τ x).deriv]

/-- Scaling invariance of the Kirchhoff wave operator for `f ∈ C^1(E, F)`. -/
theorem kirchhoffWaveOp_smul (c : ℝ) {f : E → F} (hf : ContDiff ℝ 1 f) (g : E → F)
    (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp (c • f) (c • g) τ₀ τ x = c • kirchhoffWaveOp f g τ₀ τ x := by
  have h1 := hasDerivAt_sub_smul_sphericalMean hf τ₀ τ x
  have h2 : (fun s ↦ (s - τ₀) • sphericalMean (c • f) (s - τ₀) x) =
      c • fun s ↦ (s - τ₀) • sphericalMean f (s - τ₀) x := funext fun s ↦ by
    change (s - τ₀) • sphericalMean (c • f) (s - τ₀) x =
      c • ((s - τ₀) • sphericalMean f (s - τ₀) x)
    rw [sphericalMean_smul, smul_comm]
  rw [kirchhoffWaveOp_def, kirchhoffWaveOp_def, h2, (h1.const_smul c).deriv, h1.deriv,
    sphericalMean_smul, smul_comm (τ - τ₀) c, smul_add, smul_add, smul_add]

/-- Additivity of the Kirchhoff wave operator for `C^1` positions and continuous velocities. -/
theorem kirchhoffWaveOp_add {f₁ f₂ g₁ g₂ : E → F} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (τ₀ τ : ℝ) (x : E) :
    kirchhoffWaveOp (f₁ + f₂) (g₁ + g₂) τ₀ τ x =
      kirchhoffWaveOp f₁ g₁ τ₀ τ x + kirchhoffWaveOp f₂ g₂ τ₀ τ x := by
  have hi {h : E → F} (hh : Continuous h) (s : ℝ) :
      Integrable (fun θ : sphere (0 : E) 1 ↦ h (x + (s - τ₀) • (θ : E)))
        (volume : Measure E).toSphere :=
    (hh.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun s ↦ (s - τ₀) • sphericalMean (f₁ + f₂) (s - τ₀) x) =
      (fun s ↦ (s - τ₀) • sphericalMean f₁ (s - τ₀) x) +
        fun s ↦ (s - τ₀) • sphericalMean f₂ (s - τ₀) x := funext fun s ↦ by
    simp [sphericalMean_add (hi hf₁.continuous s) (hi hf₂.continuous s), smul_add]
  rw [kirchhoffWaveOp_def, kirchhoffWaveOp_def, kirchhoffWaveOp_def, hfun,
    deriv_add (hasDerivAt_sub_smul_sphericalMean hf₁ τ₀ τ x).differentiableAt
      (hasDerivAt_sub_smul_sphericalMean hf₂ τ₀ τ x).differentiableAt,
    sphericalMean_add (hi hg₁ τ) (hi hg₂ τ), smul_add]; abel

/-- **Initial value evaluation.** In positive dimension with values in a Banach space,
`kirchhoffWaveOp f g τ₀ τ₀ x = f x` whenever `f ∈ C^1(E, F)`. -/
theorem kirchhoffWaveOp_self [Nontrivial E] [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f)
    (g : E → F) (τ₀ : ℝ) (x : E) :
    kirchhoffWaveOp f g τ₀ τ₀ x = f x := by
  rw [kirchhoffWaveOp_eq_expanded hf, kirchhoffWaveOpExpanded_def]; simp

/-- **Equivalence with the outward-normal Hausdorff surface integral representation.** In three
dimensions, for `f ∈ C^1(E, F)`, `g ∈ C^0(E, F)`, and `τ₀ < τ`, the Kirchhoff wave operator equals
its surface integral over `sphere x (τ - τ₀)` against `μHE[2]`. -/
theorem kirchhoffWaveOp_eq_surface (hdim : Module.finrank ℝ E = 3) {f g : E → F}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) {τ₀ τ : ℝ} (hτ : τ₀ < τ) (x : E) :
    kirchhoffWaveOp f g τ₀ τ x = kirchhoffWaveOpSurface f g τ₀ τ x := by
  set r : ℝ := τ - τ₀
  have hr : 0 < r := sub_pos.mpr hτ
  have hm : Continuous fun θ : sphere (0 : E) 1 ↦ x + r • (θ : E) :=
    continuous_const.add (continuous_const.smul continuous_subtypeVal)
  have hi {h : sphere (0 : E) 1 → F} (hc : Continuous h) :
      Integrable h (volume : Measure E).toSphere :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hif : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere := hi (hf.continuous.comp hm)
  have hidf : Integrable (fun θ : sphere (0 : E) 1 ↦ r • fderiv ℝ f (x + r • (θ : E)) (θ : E))
      (volume : Measure E).toSphere := hi (continuous_const.smul
    (((hf.continuous_fderiv one_ne_zero).comp hm).clm_apply continuous_subtypeVal))
  have hig : Integrable (fun θ : sphere (0 : E) 1 ↦ r • g (x + r • (θ : E)))
      (volume : Measure E).toSphere := hi (continuous_const.smul (hg.comp hm))
  rw [kirchhoffWaveOp_eq_expanded hf, kirchhoffWaveOpExpanded_def, kirchhoffWaveOpSurface_def,
    ← sphericalMean_eq_surfaceIntegral_of_finrank_three hdim _ hr x,
    sphericalMean_eq_integral, sphericalMean_eq_integral, radialDerivSphericalMean_eq_integral,
    sphericalMean_eq_integral]
  have hcongr : (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)) +
      r • fderiv ℝ f (x + r • (θ : E)) ((‖(x + r • (θ : E)) - x‖)⁻¹ • ((x + r • (θ : E)) - x)) +
      r • g (x + r • (θ : E))) = fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)) +
        r • fderiv ℝ f (x + r • (θ : E)) (θ : E) + r • g (x + r • (θ : E)) := funext fun θ ↦ by
    have hnorm : ‖(x + r • (θ : E)) - x‖ = r := by
      rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hr.le]
    rw [hnorm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hif_df : Integrable (fun θ : sphere (0 : E) 1 ↦
      f (x + r • (θ : E)) + r • fderiv ℝ f (x + r • (θ : E)) (θ : E))
      (volume : Measure E).toSphere := hif.add hidf
  rw [hcongr, integral_add hif_df hig, integral_add hif hidf, integral_smul,
    integral_smul, smul_add, smul_add, smul_comm _ r, smul_comm _ r]

end KirchhoffDefs

/-! ### Regularity, Cauchy problem, and singular origin limits -/

section CauchyProblem

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint `C^k` regularity of the radial derivative spherical mean when `f ∈ C^(k + 1)(E, F)`. -/
theorem contDiff_radialDerivSphericalMean {k : ℕ∞} {f : E → F} (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (fun p : ℝ × E ↦ radialDerivSphericalMean f p.1 p.2) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast le_add_left (a := (1 : ℕ∞)) (b := k) le_rfl
  set M : ℝ × E → F := fun q ↦ sphericalMean f q.1 q.2
  have hM : ContDiff ℝ (k + 1) M := contDiff_sphericalMean hf
  rw [show (fun p : ℝ × E ↦ radialDerivSphericalMean f p.1 p.2) =
      fun p : ℝ × E ↦ fderiv ℝ M p ((1 : ℝ), (0 : E)) from funext fun p ↦
    (hasDerivAt_sphericalMean (hf.of_le h1) p.1 p.2).unique <| by
      simpa only [Function.comp_def] using (hM.differentiable
        (ne_of_gt (lt_of_lt_of_le (by norm_num) h1)) p).hasFDerivAt.comp_hasDerivAt p.1
        (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))]
  exact (hM.fderiv_right le_rfl).clm_apply contDiff_const

/-- **Joint `C^k` regularity of the Kirchhoff wave operator.** If `f ∈ C^(k + 1)(E, F)` and
`g ∈ C^k(E, F)` (`k : ℕ∞`), then `(τ, x) ↦ kirchhoffWaveOp f g τ₀ τ x` belongs to `C^k`. -/
theorem contDiff_kirchhoffWaveOp {k : ℕ∞} {f g : E → F} (hf : ContDiff ℝ (k + 1) f)
    (hg : ContDiff ℝ k g) (τ₀ : ℝ) :
    ContDiff ℝ k (fun p : ℝ × E ↦ kirchhoffWaveOp f g τ₀ p.1 p.2) := by
  have hf1 : ContDiff ℝ 1 f :=
    hf.of_le (by exact_mod_cast le_add_left (a := (1 : ℕ∞)) (b := k) le_rfl)
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast le_self_add (a := k) (b := (1 : ℕ∞)))
  have hsh : ContDiff ℝ k (fun p : ℝ × E ↦ (p.1 - τ₀, p.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  rw [show (fun p : ℝ × E ↦ kirchhoffWaveOp f g τ₀ p.1 p.2) = fun p ↦
      sphericalMean f (p.1 - τ₀) p.2 + (p.1 - τ₀) • radialDerivSphericalMean f (p.1 - τ₀) p.2 +
      (p.1 - τ₀) • sphericalMean g (p.1 - τ₀) p.2 from
    funext fun p ↦ kirchhoffWaveOp_eq_expanded hf1 g τ₀ p.1 p.2]
  exact (((contDiff_sphericalMean hfk).comp hsh).add ((contDiff_fst.sub contDiff_const).smul
    ((contDiff_radialDerivSphericalMean hf).comp hsh))).add
      ((contDiff_fst.sub contDiff_const).smul ((contDiff_sphericalMean hg).comp hsh))

/-- Explicit time derivative of `kirchhoffWaveOp` under `f ∈ C^2(E, F)` and `g ∈ C^1(E, F)`. -/
theorem deriv_kirchhoffWaveOp {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (τ₀ τ : ℝ) (x : E) :
    deriv (fun s ↦ kirchhoffWaveOp f g τ₀ s x) τ =
      (2 : ℝ) • deriv (fun t ↦ sphericalMean f t x) (τ - τ₀) +
        (τ - τ₀) • deriv (deriv (fun t ↦ sphericalMean f t x)) (τ - τ₀) +
        sphericalMean g (τ - τ₀) x +
        (τ - τ₀) • deriv (fun t ↦ sphericalMean g t x) (τ - τ₀) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hMf2 : ContDiff ℝ 2 (fun t ↦ sphericalMean f t x) :=
    (contDiff_sphericalMean hf).comp (contDiff_id.prodMk contDiff_const)
  have hMg1 : ContDiff ℝ 1 (fun t ↦ sphericalMean g t x) :=
    (contDiff_sphericalMean hg).comp (contDiff_id.prodMk contDiff_const)
  have hsub := (hasDerivAt_id' τ).sub_const τ₀
  have hsc {h : ℝ → F} {a : F} (hd : HasDerivAt h a (τ - τ₀)) :
      HasDerivAt (fun s ↦ h (s - τ₀)) a τ := by
    simpa only [Function.comp_def, one_smul] using hd.scomp τ hsub
  rw [show (fun s ↦ kirchhoffWaveOp f g τ₀ s x) = fun s ↦ sphericalMean f (s - τ₀) x +
      (s - τ₀) • deriv (fun t ↦ sphericalMean f t x) (s - τ₀) +
      (s - τ₀) • sphericalMean g (s - τ₀) x from funext fun s ↦ by
    rw [kirchhoffWaveOp_eq_expanded hf1, kirchhoffWaveOpExpanded_def, deriv_sphericalMean hf1]]
  refine ((((hsc (hMf2.differentiable (by norm_num) (τ - τ₀)).hasDerivAt).add
    (hsub.smul (hsc (hMf2.deriv'.differentiable one_ne_zero (τ - τ₀)).hasDerivAt))).add
    (hsub.smul (hsc (hMg1.differentiable one_ne_zero (τ - τ₀)).hasDerivAt))).congr_deriv ?_).deriv
  rw [one_smul, one_smul, two_smul]; abel

/-- **Initial velocity evaluation.** In positive dimension with values in a Banach space,
`∂_τ K_{f,g}(τ₀, τ₀, x) = g x` for `f ∈ C^2(E, F)` and `g ∈ C^1(E, F)`. -/
theorem deriv_kirchhoffWaveOp_self [Nontrivial E] [CompleteSpace F] {f g : E → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (τ₀ : ℝ) (x : E) :
    deriv (fun s ↦ kirchhoffWaveOp f g τ₀ s x) τ₀ = g x := by
  rw [deriv_kirchhoffWaveOp hf hg τ₀ τ₀ x, sub_self,
    deriv_sphericalMean_zero
      (hasDerivAt_sphericalMean (hf.of_le (by norm_num)) 0 x).differentiableAt]
  simp

/-- **Spatial Laplacian commutation with the radial derivative mean.** For `f ∈ C^3(E, F)` with
values in a Banach space, `Δ (fun y ↦ R_f(r, y)) x = R_{Δ f}(r, x)`. -/
theorem laplacian_radialDerivSphericalMean [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 3 f)
    (r : ℝ) (x : E) :
    Δ (fun y ↦ radialDerivSphericalMean f r y) x = radialDerivSphericalMean (Δ f) r x := by
  have hF : ContDiffOn ℝ 2 (fun q : E × E ↦ fderiv ℝ f (q.1 + r • q.2) q.2) univ :=
    (((hf.fderiv_right (by norm_num)).comp
      (contDiff_fst.add (contDiff_const.smul contDiff_snd))).clm_apply contDiff_snd).contDiffOn
  have hc2 : ContDiff ℝ 2 (fun y ↦ ∫ θ : sphere (0 : E) 1,
      (1 : ℝ) • fderiv ℝ f (y + r • (θ : E)) (θ : E) ∂(volume : Measure E).toSphere) :=
    contDiffOn_univ.mp (contDiffOn_integral_smul_of_contDiffOn (n := 2) (g := fun _ ↦ (1 : ℝ))
      (ι := (Subtype.val : sphere (0 : E) 1 → E)) (integrable_const (1 : ℝ))
      continuous_subtypeVal isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _))
  rw [show (fun y ↦ radialDerivSphericalMean f r y) = ((volume : Measure E).toSphere.real univ)⁻¹ •
      fun y ↦ ∫ θ : sphere (0 : E) 1, (1 : ℝ) • fderiv ℝ f (y + r • (θ : E)) (θ : E)
        ∂(volume : Measure E).toSphere from
      funext fun y ↦ by simp [radialDerivSphericalMean_eq_integral],
    laplacian_smul _ hc2.contDiffAt, laplacian_integral_smul_of_contDiffOn (g := fun _ ↦ (1 : ℝ))
      (ι := (Subtype.val : sphere (0 : E) 1 → E)) (integrable_const (1 : ℝ))
      continuous_subtypeVal isOpen_univ hF (fun _ ↦ mem_univ _),
    radialDerivSphericalMean_eq_integral]
  simp only [one_smul]; congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  change Δ (fun y ↦ fderiv ℝ f (y + r • (θ : E)) (θ : E)) x = _
  rw [laplacian_comp_add_right (f := fun y ↦ fderiv ℝ f y (θ : E))]
  have hclm := ((hf.fderiv_right (by norm_num)).contDiffAt
    (x := x + r • (θ : E))).laplacian_CLM_comp_left (l := ContinuousLinearMap.apply ℝ F (θ : E))
  simpa [Function.comp_def, hf.contDiffAt.laplacian_fderiv] using hclm

/-- **Classical three-dimensional wave equation (Cauchy problem).** In three dimensions, if
`f ∈ C^3(E, F)` and `g ∈ C^2(E, F)`, then `u(τ, x) = kirchhoffWaveOp f g τ₀ τ x` solves
`∂_τ² u - Δ_x u = 0` everywhere on `ℝ × E`. -/
theorem kirchhoffWaveOp_waveEq [CompleteSpace F] (hdim : Module.finrank ℝ E = 3)
    {f g : E → F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (τ₀ τ : ℝ) (x : E) :
    deriv (deriv (fun s ↦ kirchhoffWaveOp f g τ₀ s x)) τ -
      Δ (fun y ↦ kirchhoffWaveOp f g τ₀ τ y) x = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  set u₁ : ℝ → E → F := fun s y ↦ deriv (fun t ↦ (t - τ₀) • sphericalMean f (t - τ₀) y) s
  set u₂ : ℝ → E → F := fun s y ↦ (s - τ₀) • sphericalMean g (s - τ₀) y
  have hu₁_eq (s : ℝ) : u₁ s x = deriv (fun t ↦ t • sphericalMean f t x) (s - τ₀) := by
    simpa only [u₁, Function.comp_def] using
      deriv_comp_sub_const (f := fun t ↦ t • sphericalMean f t x) τ₀ s
  have hu₁_d1 (s : ℝ) : HasDerivAt (fun t ↦ u₁ t x)
      ((s - τ₀) • sphericalMean (Δ f) (s - τ₀) x) s := by
    simpa only [Function.comp_def, ← hu₁_eq, one_smul] using
      (hasDerivAt_deriv_mul_sphericalMean_three hdim hf2 x (s - τ₀)).scomp s
        ((hasDerivAt_id' s).sub_const τ₀)
  have hu₁_d2 : HasDerivAt (deriv (fun t ↦ u₁ t x))
      (sphericalMean (Δ f) (τ - τ₀) x +
        (τ - τ₀) • radialDerivSphericalMean (Δ f) (τ - τ₀) x) τ := by
    rw [show deriv (fun t ↦ u₁ t x) = fun s ↦ (s - τ₀) • sphericalMean (Δ f) (s - τ₀) x from
      funext fun s ↦ (hu₁_d1 s).deriv]
    exact hasDerivAt_sub_smul_sphericalMean (hf.laplacian (by norm_num)) τ₀ τ x
  have hu₂_d2 : HasDerivAt (deriv (fun t ↦ u₂ t x))
      ((τ - τ₀) • sphericalMean (Δ g) (τ - τ₀) x) τ := by
    rw [show deriv (fun t ↦ u₂ t x) = fun s ↦ deriv (fun t ↦ t • sphericalMean g t x) (s - τ₀) from
      funext fun s ↦ by
        simpa only [u₂, Function.comp_def] using
          deriv_comp_sub_const (f := fun t ↦ t • sphericalMean g t x) τ₀ s]
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_deriv_mul_sphericalMean_three hdim hg x (τ - τ₀)).scomp τ
        ((hasDerivAt_id' τ).sub_const τ₀)
  have hu_d1 : deriv (fun t ↦ kirchhoffWaveOp f g τ₀ t x) =
      deriv (fun t ↦ u₁ t x) + deriv (fun t ↦ u₂ t x) := funext fun s ↦
    deriv_add (hu₁_d1 s).differentiableAt
      (hasDerivAt_sub_smul_sphericalMean (hg.of_le (by norm_num)) τ₀ s x).differentiableAt
  set Mf : E → F := fun y ↦ sphericalMean f (τ - τ₀) y
  set Rf : E → F := fun y ↦ radialDerivSphericalMean f (τ - τ₀) y
  set Mg : E → F := fun y ↦ sphericalMean g (τ - τ₀) y
  have hMf : ContDiff ℝ 2 Mf :=
    (contDiff_sphericalMean hf2).comp (contDiff_const.prodMk contDiff_id)
  have hRf : ContDiff ℝ 2 Rf :=
    (contDiff_radialDerivSphericalMean (k := 2) hf).comp (contDiff_const.prodMk contDiff_id)
  have hMg : ContDiff ℝ 2 Mg :=
    (contDiff_sphericalMean hg).comp (contDiff_const.prodMk contDiff_id)
  have hRfS : ContDiffAt ℝ 2 ((τ - τ₀) • Rf) x := (hRf.const_smul (τ - τ₀)).contDiffAt
  have hMgS : ContDiffAt ℝ 2 ((τ - τ₀) • Mg) x := (hMg.const_smul (τ - τ₀)).contDiffAt
  have hMfRf : ContDiffAt ℝ 2 (Mf + (τ - τ₀) • Rf) x := hMf.contDiffAt.add hRfS
  have hfun : (fun y ↦ kirchhoffWaveOp f g τ₀ τ y) = (Mf + (τ - τ₀) • Rf) + (τ - τ₀) • Mg :=
    funext fun y ↦ by rw [kirchhoffWaveOp_eq_expanded hf1, kirchhoffWaveOpExpanded_def]; rfl
  rw [hu_d1, (hu₁_d2.add hu₂_d2).deriv, hfun, hMfRf.laplacian_add hMgS,
    hMf.contDiffAt.laplacian_add hRfS, laplacian_smul _ hRf.contDiffAt,
    laplacian_smul _ hMg.contDiffAt, laplacian_sphericalMean hf2,
    laplacian_radialDerivSphericalMean hf, laplacian_sphericalMean hg, sub_self]

/-- **Classical three-dimensional wave equation with zero initial position** (`g ∈ C^2(E, F)`). -/
theorem kirchhoffWaveOp_zero_waveEq [CompleteSpace F] (hdim : Module.finrank ℝ E = 3)
    {g : E → F} (hg : ContDiff ℝ 2 g) (τ₀ τ : ℝ) (x : E) :
    deriv (deriv (fun s ↦ kirchhoffWaveOp (0 : E → F) g τ₀ s x)) τ -
      Δ (fun y ↦ kirchhoffWaveOp (0 : E → F) g τ₀ τ y) x = 0 :=
  kirchhoffWaveOp_waveEq hdim contDiff_const hg τ₀ τ x

private lemma continuous_deriv_kirchhoffWaveOp_zero {f g : E → F} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (x : E) :
    Continuous fun r : ℝ ↦ deriv (fun s ↦ kirchhoffWaveOp f g 0 s x) r := by
  have hMf2 : ContDiff ℝ 2 (fun t ↦ sphericalMean f t x) :=
    (contDiff_sphericalMean hf).comp (contDiff_id.prodMk contDiff_const)
  have hMg1 : ContDiff ℝ 1 (fun t ↦ sphericalMean g t x) :=
    (contDiff_sphericalMean hg).comp (contDiff_id.prodMk contDiff_const)
  rw [show (fun r : ℝ ↦ deriv (fun s ↦ kirchhoffWaveOp f g 0 s x) r) = fun r ↦
      (2 : ℝ) • deriv (fun t ↦ sphericalMean f t x) r +
      r • deriv (deriv (fun t ↦ sphericalMean f t x)) r +
      sphericalMean g r x + r • deriv (fun t ↦ sphericalMean g t x) r from
    funext fun r ↦ by simpa only [sub_zero] using deriv_kirchhoffWaveOp hf hg 0 r x]
  exact (((continuous_const.smul (hMf2.continuous_deriv (by norm_num))).add
    (continuous_id.smul (hMf2.deriv'.continuous_deriv le_rfl))).add
    hMg1.continuous).add (continuous_id.smul (hMg1.continuous_deriv le_rfl))

private lemma tendsto_sub_nhdsWithin_zero (τ : ℝ) :
    Tendsto (fun τ₀ : ℝ ↦ τ - τ₀) (𝓝[>] 0) (𝓝 τ) := by
  simpa only [sub_zero] using
    ((continuous_sub_left τ).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- **Singular initial-time limit for the wave solution** (`τ₀ → 0⁺`, `C^1 × C^0`). -/
theorem tendsto_kirchhoffWaveOp_initialTime {f g : E → F} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (τ : ℝ) (x : E) :
    Tendsto (fun τ₀ ↦ kirchhoffWaveOp f g τ₀ τ x) (𝓝[>] 0) (𝓝 (kirchhoffWaveOp f g 0 τ x)) := by
  have hcont : Continuous fun r : ℝ ↦ kirchhoffWaveOp f g 0 r x :=
    (contDiff_kirchhoffWaveOp (k := 0) hf (contDiff_zero.mpr hg) 0).continuous.comp
      (continuous_id.prodMk continuous_const)
  simpa only [Function.comp_def, ← kirchhoffWaveOp_shift] using
    (hcont.continuousAt (x := τ)).tendsto.comp (tendsto_sub_nhdsWithin_zero τ)

/-- **Singular initial-time limit for the time derivative** (`τ₀ → 0⁺`, `C^2 × C^1`). -/
theorem tendsto_deriv_kirchhoffWaveOp_initialTime {f g : E → F} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (τ : ℝ) (x : E) :
    Tendsto (fun τ₀ ↦ deriv (fun s ↦ kirchhoffWaveOp f g τ₀ s x) τ)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ kirchhoffWaveOp f g 0 s x) τ)) := by
  have hshift (τ₀ : ℝ) : deriv (fun s ↦ kirchhoffWaveOp f g τ₀ s x) τ =
      deriv (fun s ↦ kirchhoffWaveOp f g 0 s x) (τ - τ₀) := by
    rw [deriv_kirchhoffWaveOp hf hg τ₀ τ x, deriv_kirchhoffWaveOp hf hg 0 (τ - τ₀) x, sub_zero]
  simpa only [Function.comp_def, ← hshift] using
    ((continuous_deriv_kirchhoffWaveOp_zero hf hg x).continuousAt (x := τ)).tendsto.comp
      (tendsto_sub_nhdsWithin_zero τ)

/-- **Right-hand Cauchy position limit at `τ = 0`** (`C^1 × C^0`). -/
theorem tendsto_kirchhoffWaveOp_zero_right [Nontrivial E] [CompleteSpace F] {f g : E → F}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (x : E) :
    Tendsto (fun τ ↦ kirchhoffWaveOp f g 0 τ x) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [← kirchhoffWaveOp_self hf g 0 x]
  exact ((contDiff_kirchhoffWaveOp (k := 0) hf (contDiff_zero.mpr hg) 0).continuous.comp
    (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **Right-hand Cauchy velocity limit at `τ = 0`** (`C^2 × C^1`). -/
theorem tendsto_deriv_kirchhoffWaveOp_zero_right [Nontrivial E] [CompleteSpace F] {f g : E → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x : E) :
    Tendsto (fun τ ↦ deriv (fun s ↦ kirchhoffWaveOp f g 0 s x) τ) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [← deriv_kirchhoffWaveOp_self hf hg 0 x]
  exact (continuous_deriv_kirchhoffWaveOp_zero hf hg x).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

end CauchyProblem

/-! ### Archimedean hat-box formula, cap area bound, decay, and sharp Huygens -/

section CapAndHuygens

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma finrank_model_three :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private lemma toSphere_closedSphericalCap_model_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).toSphere
        (closedSphericalCap (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  set W := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))
  set e₀ : W := WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  set K : Set W := Ioo (0 : ℝ) 1 • (Subtype.val '' closedSphericalCap e₀ t)
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {p | p.1 ∈ Ioo 0 1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ t ^ 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2) ≤ p.1 ^ 2}
  have hnorm_sq (p : W) : ‖p‖ ^ 2 = (WithLp.ofLp p).1 ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hinner (p : W) : ⟪p, e₀⟫_ℝ = (WithLp.ofLp p).1 := by
    rw [WithLp.prod_inner_apply]; simp [e₀]
  have hS_meas : MeasurableSet S := by
    have hq : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt hq measurable_const).inter
        (measurableSet_le (measurable_const.mul hq) (measurable_fst.pow_const 2)))
  have hae_K : K =ᵐ[volume] WithLp.ofLp ⁻¹' S := by
    have hnull : volume {p : W | (WithLp.ofLp p).1 = 0} = 0 := by
      have hpl : volume {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 = 0} = 0 := by
        rw [show {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 = 0} = ({(0 : ℝ)} : Set ℝ) ×ˢ univ from
            by ext ⟨z, y⟩; simp,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      simpa only [preimage_ofPred_eq] using
        ((WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin 2))).measure_preimage
          (measurableSet_eq_fun measurable_fst measurable_const).nullMeasurableSet).trans hpl
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp0
    have hp0' : (WithLp.ofLp p).1 ≠ 0 := hp0
    simp only [K, Set.mem_smul, mem_preimage, S, mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, -, ⟨ω, hω, rfl⟩, rfl⟩
      have hsq : (WithLp.ofLp (r • (ω : W))).1 ^ 2 + ‖(WithLp.ofLp (r • (ω : W))).2‖ ^ 2 =
          r ^ 2 := by
        rw [← hnorm_sq, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0.le]
      have hz : (WithLp.ofLp (r • (ω : W))).1 = r * ⟪(ω : W), e₀⟫_ℝ := by
        rw [← hinner, real_inner_smul_left]
      have hcap := mem_closedSphericalCap.mp hω
      refine ⟨⟨lt_of_le_of_ne (hz ▸ mul_nonneg hr0.le (ht0.trans hcap)) (Ne.symm hp0'),
        by nlinarith [sq_nonneg ‖(WithLp.ofLp (r • (ω : W))).2‖]⟩, by nlinarith, ?_⟩
      rw [hsq, hz, mul_pow, mul_comm (t ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hcap 2) (sq_nonneg r)
    · rintro ⟨⟨hz0, -⟩, hlt1, hcone⟩
      have hp_pos : 0 < ‖p‖ := by rw [norm_pos_iff]; rintro rfl; simp at hz0
      have hunit : ‖p‖⁻¹ • p ∈ sphere (0 : W) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
          inv_mul_cancel₀ hp_pos.ne']
      refine ⟨‖p‖, ⟨hp_pos, by have : ‖p‖ ^ 2 < 1 ^ 2 := by rw [hnorm_sq]; linarith
                               nlinarith [norm_nonneg p]⟩,
        ‖p‖⁻¹ • p, ⟨⟨‖p‖⁻¹ • p, hunit⟩, ?_, rfl⟩, smul_inv_smul₀ hp_pos.ne' p⟩
      rw [mem_closedSphericalCap, real_inner_smul_left, hinner, le_inv_mul_iff₀ hp_pos]
      rw [← hnorm_sq] at hcone
      have : (t * ‖p‖) ^ 2 ≤ (WithLp.ofLp p).1 ^ 2 := by rw [mul_pow]; exact hcone
      nlinarith [norm_nonneg p]
  have hslice_lo : ∀ z ∈ Ioo (0 : ℝ) t,
      volume (Prod.mk z ⁻¹' S) = ENNReal.ofReal (Real.pi * ((1 - t ^ 2) / t ^ 2) * z ^ 2) := by
    intro z ⟨hz0, hzt⟩; have ht_pos : 0 < t := hz0.trans hzt
    set ρ : ℝ := (√(1 - t ^ 2) / t) * z
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ_sq : ρ ^ 2 = ((1 - t ^ 2) / t ^ 2) * z ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by nlinarith)]
    have hsec : Prod.mk z ⁻¹' S = closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_closedBall_zero_iff]; constructor
      · rintro ⟨-, -, hcone⟩
        have : ‖y‖ ^ 2 ≤ ρ ^ 2 := by
          rw [hρ_sq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht_pos)]; nlinarith
        nlinarith [norm_nonneg y, hρ0]
      · intro hy
        have hty : t ^ 2 * ‖y‖ ^ 2 ≤ (1 - t ^ 2) * z ^ 2 := by
          have := hρ_sq ▸ pow_le_pow_left₀ (norm_nonneg y) hy 2
          rwa [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht_pos), mul_comm] at this
        have := pow_lt_pow_left₀ hzt hz0.le (by norm_num : 2 ≠ 0)
        exact ⟨⟨hz0, hzt.trans_le ht1⟩, by nlinarith [sq_pos_of_pos ht_pos], by linarith⟩
    rw [hsec, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hρ0, hρ_sq,
      ← ENNReal.ofReal_mul (hρ_sq ▸ sq_nonneg ρ)]; congr 1; ring
  have hslice_hi : ∀ z ∈ Ioo t (1 : ℝ),
      volume (Prod.mk z ⁻¹' S) = ENNReal.ofReal (Real.pi * (1 - z ^ 2)) := by
    intro z ⟨htz, hz1⟩; set ρ : ℝ := √(1 - z ^ 2)
    have hρ_sq : ρ ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [ht0.trans_lt htz])
    have hsec : Prod.mk z ⁻¹' S = ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_ball_zero_iff]; constructor
      · rintro ⟨-, hlt1, -⟩
        have : ‖y‖ ^ 2 < ρ ^ 2 := by rw [hρ_sq]; linarith
        nlinarith [norm_nonneg y, Real.sqrt_nonneg (1 - z ^ 2)]
      · intro hy
        have : ‖y‖ ^ 2 < 1 - z ^ 2 := hρ_sq ▸ pow_lt_pow_left₀ hy (norm_nonneg y) (by norm_num)
        exact ⟨⟨ht0.trans_lt htz, hz1⟩, by linarith, by nlinarith [ht0.trans_lt htz]⟩
    rw [hsec, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hρ_sq,
      ← ENNReal.ofReal_mul (by nlinarith [ht0.trans_lt htz])]; congr 1; ring
  have hIoo {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hc : Continuous g) (hg : ∀ z ∈ Ioo a b, 0 ≤ g z) :
      ∫⁻ z in Ioo a b, ENNReal.ofReal (g z) = ENNReal.ofReal (∫ z in a..b, g z) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hg),
      ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab]
  have htonelli : volume S = ENNReal.ofReal (Real.pi * (1 - t ^ 2) * t / 3) +
      ENNReal.ofReal (Real.pi * (2 - 3 * t + t ^ 3) / 3) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    have hind : (∫⁻ z : ℝ, volume (Prod.mk z ⁻¹' S)) =
        ∫⁻ z in Ioo (0 : ℝ) 1, volume (Prod.mk z ⁻¹' S) := by
      rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Ioo (0 : ℝ) 1
      · simp [hz]
      · rw [indicator_of_notMem hz,
          show Prod.mk z ⁻¹' S = ∅ from by ext y; exact ⟨fun h ↦ hz h.1, False.elim⟩, measure_empty]
    have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo 0 t ∪ Ioo t 1 := by
      filter_upwards [show ∀ᵐ z : ℝ, z ≠ t by simp [ae_iff]] with z hzt
      simp only [mem_Ioo, mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne hzt).elim (fun h ↦ Or.inl ⟨h1, h⟩)
          (fun h ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le ht1⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨ht0.trans_lt h1, h2⟩)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) t) (Ioo t 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
    rw [hind, setLIntegral_congr hae, lintegral_union measurableSet_Ioo hdisj,
      setLIntegral_congr_fun measurableSet_Ioo hslice_lo,
      setLIntegral_congr_fun measurableSet_Ioo hslice_hi]
    congr 1
    · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · rw [hIoo ht0 (by fun_prop) fun z _ ↦ mul_nonneg
            (mul_nonneg Real.pi_pos.le (div_nonneg (by nlinarith) (sq_nonneg t))) (sq_nonneg z),
          intervalIntegral.integral_const_mul, integral_pow]
        congr 1; field_simp [ht_pos.ne']; ring
    · rw [hIoo ht1 (by fun_prop) fun z hz ↦ mul_nonneg Real.pi_pos.le
          (by nlinarith [ht0.trans_lt hz.1, hz.2]),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_pow 2).intervalIntegrable t 1),
        intervalIntegral.integral_const, integral_pow]
      congr 1; simp only [smul_eq_mul, mul_one]; ring
  have h1nn : 0 ≤ Real.pi * (1 - t ^ 2) * t / 3 := by
    have : 0 ≤ 1 - t ^ 2 := by nlinarith
    positivity
  have h2nn : 0 ≤ Real.pi * (2 - 3 * t + t ^ 3) / 3 := by
    have : 0 ≤ 2 - 3 * t + t ^ 3 := by
      rw [show 2 - 3 * t + t ^ 3 = (1 - t) ^ 2 * (t + 2) by ring]; positivity
    positivity
  have hvolK : volume K = volume S := by
    rw [measure_congr hae_K,
      (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin 2))).measure_preimage
        hS_meas.nullMeasurableSet]
  rw [Measure.toSphere_apply' (volume : Measure W) (isClosed_closedSphericalCap e₀ t).measurableSet,
    finrank_model_three, show Ioo (0 : ℝ) 1 • (Subtype.val '' closedSphericalCap e₀ t) = K from rfl,
    hvolK, htonelli, ← ENNReal.ofReal_add h1nn h2nn, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Archimedes' spherical cap measure formula (`toSphere`, `ℝ≥0∞`).** In a three-dimensional real
inner product space `E`, for any unit vector `u` and `t ∈ [-1, 1]`,
`(volume : Measure E).toSphere (closedSphericalCap u t) = ENNReal.ofReal (2π(1 - t))`. -/
theorem toSphere_closedSphericalCap_of_finrank_three (hdim : Module.finrank ℝ E = 3)
    {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (volume : Measure E).toSphere (closedSphericalCap u t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  have hnonneg {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      (volume : Measure E).toSphere (closedSphericalCap v s) =
        ENNReal.ofReal (2 * Real.pi * (1 - s)) := by
    set W := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))
    set e₀ : W := WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
    let eW : W ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ W).reindex (finCongr finrank_model_three)).repr
      |>.trans ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr.symm
    have he0 : ‖eW e₀‖ = 1 := by
      rw [eW.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [e₀]
    obtain ⟨R, hR⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ)
      (mem_sphere_zero_iff_norm.mpr he0) (mem_sphere_zero_iff_norm.mpr hv)
    let T : W ≃ₗᵢ[ℝ] E := eW.trans R
    have hmp : MeasurePreserving (Subtype.map T fun θ hθ ↦ by
          rwa [mem_sphere_zero_iff_norm, T.norm_map, ← mem_sphere_zero_iff_norm])
        (volume : Measure W).toSphere (volume : Measure E).toSphere :=
      ⟨T.continuous.measurable.subtype_map _, by
        rw [LinearIsometryEquiv.map_toSphere, T.measurePreserving.map_eq]⟩
    have hpre : (Subtype.map T fun θ hθ ↦ by
        rwa [mem_sphere_zero_iff_norm, T.norm_map, ← mem_sphere_zero_iff_norm]) ⁻¹'
          closedSphericalCap v s = closedSphericalCap e₀ s := by
      ext θ; simp only [mem_preimage, mem_closedSphericalCap, Subtype.map_coe]
      rw [show v = T e₀ from hR.symm, T.inner_map_map]
    rw [← hmp.measure_preimage (isClosed_closedSphericalCap v s).measurableSet.nullMeasurableSet,
      hpre]
    exact toSphere_closedSphericalCap_model_nonneg hs.1 hs.2
  rcases le_or_gt 0 t with ht0 | ht0
  · exact hnonneg hu ⟨ht0, ht.2⟩
  · have hneg_u : ‖-u‖ = 1 := by rwa [norm_neg]
    have hopen : (volume : Measure E).toSphere (openSphericalCap (-u) (-t)) =
        ENNReal.ofReal (2 * Real.pi * (1 + t)) := by
      rcases eq_or_lt_of_le (show -t ≤ 1 by linarith [ht.1]) with ht_eq | ht_lt
      · rw [ht_eq,
          openSphericalCap_eq_empty_of_one_le ⟨-u, mem_sphere_zero_iff_norm.mpr hneg_u⟩ le_rfl,
          measure_empty, show t = -1 by linarith]
        simp
      · set a : ℕ → ℝ := fun n ↦ min 1 (-t + 1 / ((n : ℝ) + 1))
        have ha_anti : Antitone a := fun m n hmn ↦ by dsimp only [a]; gcongr
        have ha_mem (n : ℕ) : a n ∈ Icc (0 : ℝ) 1 := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
        have hunion : (⋃ n, closedSphericalCap (-u) (a n)) = openSphericalCap (-u) (-t) := by
          ext θ; simp only [mem_iUnion, mem_closedSphericalCap, mem_openSphericalCap]; constructor
          · rintro ⟨n, hn⟩
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact lt_of_lt_of_le (lt_min ht_lt (by linarith)) hn
          · intro hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            exact ⟨n, (min_le_right _ _).trans (by linarith)⟩
        rw [← hunion,
          Monotone.measure_iUnion (fun m n hmn ↦ closedSphericalCap_anti (-u) (ha_anti hmn))]
        simp_rw [hnonneg hneg_u (ha_mem _)]
        have ha_lim : Tendsto a atTop (𝓝 (-t)) := by
          simpa only [add_zero, min_eq_right ht_lt.le] using
            (tendsto_const_nhds (x := (1 : ℝ))).min ((tendsto_const_nhds (x := -t)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        have hcf : Continuous fun s : ℝ ↦ ENNReal.ofReal (2 * Real.pi * (1 - s)) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub continuous_id))
        exact tendsto_nhds_unique
          (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (sub_le_sub_left (ha_anti hmn) 1) (by positivity)))
          (by simpa only [Function.comp_def, sub_neg_eq_add] using
            (hcf.continuousAt (x := -t)).tendsto.comp ha_lim)
    rw [show closedSphericalCap u t = (openSphericalCap (-u) (-t))ᶜ by
        rw [compl_openSphericalCap, neg_neg, neg_neg],
      measure_compl (isOpen_openSphericalCap (-u) (-t)).measurableSet (measure_ne_top _ _),
      toSphere_univ_of_finrank_three hdim, hopen,
      ← ENNReal.ofReal_sub _ (by nlinarith [Real.pi_pos, ht.1])]
    congr 1; ring

/-- **Archimedes' spherical cap measure formula (real-valued `toSphere.real`).** -/
theorem toSphere_real_closedSphericalCap_of_finrank_three (hdim : Module.finrank ℝ E = 3)
    {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (volume : Measure E).toSphere.real (closedSphericalCap u t) = 2 * Real.pi * (1 - t) := by
  rw [measureReal_def, toSphere_closedSphericalCap_of_finrank_three hdim hu ht,
    ENNReal.toReal_ofReal (by nlinarith [Real.pi_pos, ht.2])]

/-- **Archimedes' spherical cap measure formula (`μHE[2]`).** -/
theorem euclideanHausdorffMeasure_closedSphericalCap_of_finrank_three
    (hdim : Module.finrank ℝ E = 3) {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    μHE[2] (Subtype.val '' closedSphericalCap u t) = ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  have h := toSphere_closedSphericalCap_of_finrank_three hdim hu ht
  rwa [toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).comap_apply, hdim] at h

/-- **Normalized sphere-ball intersection bound (`toSphere`, `ℝ≥0∞`).** In three dimensions, for
`r > 0` and `R ≥ 0`, the unit-sphere measure of `{θ | x + r • θ ∈ closedBall x₀ R}` is at most
`4π min(1, R² / r²)`. -/
theorem toSphere_sphere_inter_closedBall_le (hdim : Module.finrank ℝ E = 3)
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (x x₀ : E) :
    (volume : Measure E).toSphere {θ : sphere (0 : E) 1 | x + r • (θ : E) ∈ closedBall x₀ R} ≤
      ENNReal.ofReal (4 * Real.pi * min 1 (R ^ 2 / r ^ 2)) := by
  set S : Set (sphere (0 : E) 1) := {θ | x + r • (θ : E) ∈ closedBall x₀ R}
  rcases le_or_gt r R with hrR | hRr
  · rw [min_eq_left ((one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hrR 2)), mul_one,
      ← toSphere_univ_of_finrank_three hdim]
    exact measure_mono (subset_univ S)
  · rw [min_eq_right ((div_le_one (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hR hRr.le 2))]
    set v : E := x - x₀
    by_cases hv : v = 0
    · have : S = ∅ := by
        ext θ
        simp only [S, mem_ofPred_eq, mem_closedBall, dist_eq_norm, mem_empty_iff_false, iff_false]
        rw [show x + r • (θ : E) - x₀ = r • (θ : E) by
            rw [add_sub_right_comm, show x - x₀ = 0 from hv, zero_add],
          norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le]
        linarith
      rw [this, measure_empty]; exact bot_le
    · set d : ℝ := ‖v‖; have hd : 0 < d := norm_pos_iff.mpr hv
      set u : E := (-d⁻¹) • v
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hd),
          inv_mul_cancel₀ hd.ne']
      set t : ℝ := (d ^ 2 + r ^ 2 - R ^ 2) / (2 * r * d)
      have hScap : S = closedSphericalCap u t := by
        ext θ; simp only [S, mem_ofPred_eq, mem_closedBall, dist_eq_norm, mem_closedSphericalCap]
        rw [add_sub_right_comm, ← sq_le_sq₀ (norm_nonneg _) hR, norm_add_sq_real, norm_smul,
          norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
          show ⟪(θ : E), u⟫_ℝ = -(d⁻¹ * ⟪v, (θ : E)⟫_ℝ) by
            rw [real_inner_comm, real_inner_smul_left, neg_mul], div_le_iff₀ (by positivity)]
        have hinv : d * (d⁻¹ * ⟪v, (θ : E)⟫_ℝ) = ⟪v, (θ : E)⟫_ℝ := by
          rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
        change d ^ 2 + 2 * (r * ⟪v, (θ : E)⟫_ℝ) + r ^ 2 ≤ R ^ 2 ↔ _
        constructor <;> intro h <;> nlinarith [hinv]
      rw [hScap]
      rcases lt_or_ge 1 t with ht1 | ht1
      · rw [closedSphericalCap_eq_empty_of_one_lt ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ ht1,
          measure_empty]; exact bot_le
      · have ht_ge : -1 ≤ t := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (d + r)]
        rw [toSphere_closedSphericalCap_of_finrank_three hdim hu ⟨ht_ge, ht1⟩]
        refine ENNReal.ofReal_le_ofReal ?_
        have halg : r * (R ^ 2 - (d - r) ^ 2) ≤ 4 * d * R ^ 2 := by
          rcases le_or_gt (r / 2) d with hdhalf | hdhalf
          · nlinarith [sq_nonneg (d - r), sq_nonneg R]
          · have : d ^ 2 + r ^ 2 - R ^ 2 ≤ 2 * r * d := (div_le_one (by positivity)).mp ht1
            have hrd : r - d ≤ R := by nlinarith
            rw [show R ^ 2 - (d - r) ^ 2 = (R - (r - d)) * (R + (r - d)) by ring]
            calc r * ((R - (r - d)) * (R + (r - d)))
                ≤ (2 * R) * (d * (2 * R)) :=
                  mul_le_mul (by linarith)
                    (mul_le_mul (by linarith) (by linarith) (by linarith) hd.le)
                    (mul_nonneg (by linarith) (by linarith)) (by linarith)
              _ = 4 * d * R ^ 2 := by ring
        have h1mt : 1 - t = (R ^ 2 - (d - r) ^ 2) / (2 * r * d) := by
          dsimp only [t]; field_simp [hr.ne', hd.ne']; ring
        have hdiv : (R ^ 2 - (d - r) ^ 2) / (2 * r * d) ≤ 2 * (R ^ 2 / r ^ 2) := by
          rw [div_le_iff₀ (by positivity),
            show 2 * (R ^ 2 / r ^ 2) * (2 * r * d) = 4 * d * R ^ 2 / r by field_simp [hr.ne']; ring,
            le_div_iff₀ hr]; linarith
        rw [h1mt]; nlinarith [Real.pi_pos]

/-- **Normalized sphere-ball intersection bound (real-valued `toSphere.real`).** -/
theorem toSphere_real_sphere_inter_closedBall_le (hdim : Module.finrank ℝ E = 3)
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (x x₀ : E) :
    (volume : Measure E).toSphere.real
        {θ : sphere (0 : E) 1 | x + r • (θ : E) ∈ closedBall x₀ R} ≤
      4 * Real.pi * min 1 (R ^ 2 / r ^ 2) := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (toSphere_sphere_inter_closedBall_le hdim hr hR x x₀)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (le_min zero_le_one (by positivity))))

/-- **Sphere-ball intersection area bound (`μHE[2]`).** In three dimensions, for `r > 0` and
`R ≥ 0`, `μHE[2] (sphere x r ∩ closedBall x₀ R) ≤ 4π min(r², R²)`. -/
theorem euclideanHausdorffMeasure_sphere_inter_closedBall_le (hdim : Module.finrank ℝ E = 3)
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (x x₀ : E) :
    μHE[2] (sphere x r ∩ closedBall x₀ R) ≤
      ENNReal.ofReal (4 * Real.pi * min (r ^ 2) (R ^ 2)) := by
  have hres : (μHE[2] : Measure E).restrict (sphere 0 1) = (volume : Measure E).toSphere.map (↑) :=
    by simpa [hdim] using (euclideanHausdorffMeasure_restrict_sphere (E := E))
  have hmeas : μHE[2] (sphere x r ∩ closedBall x₀ R) = ENNReal.ofReal r ^ 2 *
      (volume : Measure E).toSphere {θ : sphere (0 : E) 1 | x + r • (θ : E) ∈ closedBall x₀ R} := by
    rw [inter_comm, ← Measure.restrict_apply isClosed_closedBall.measurableSet,
      euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 2 x hr, smul_apply,
      Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet, hres,
      Measure.map_apply measurable_subtypeVal
        (isClosed_closedBall.measurableSet.preimage (by fun_prop)),
      smul_eq_mul]; rfl
  rw [hmeas]
  refine (mul_le_mul_right (toSphere_sphere_inter_closedBall_le hdim hr hR x x₀) _).trans_eq ?_
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1; rw [← mul_assoc, mul_comm (r ^ 2), mul_assoc, mul_min_of_nonneg _ _ (sq_nonneg r),
    mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_eq_zero_of_notMem_closedBall {f : E → F} {x₀ : E} {R : ℝ}
    (hf : Function.support f ⊆ closedBall x₀ R) {y : E} (hy : y ∉ closedBall x₀ R) :
    fderiv ℝ f y = 0 := by
  have hev : f =ᶠ[𝓝 y] (0 : E → F) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
    exact Function.notMem_support.mp fun h ↦ hz (hf h)
  rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : F)

private lemma norm_average_le_of_support_ball (hdim : Module.finrank ℝ E = 3)
    {r R C : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 ≤ C) (x x₀ : E) {h : sphere (0 : E) 1 → F}
    (hvan : ∀ θ : sphere (0 : E) 1, x + r • (θ : E) ∉ closedBall x₀ R → h θ = 0)
    (hbd : ∀ θ : sphere (0 : E) 1, ‖h θ‖ ≤ C) :
    ‖⨍ θ : sphere (0 : E) 1, h θ ∂(volume : Measure E).toSphere‖ ≤ (R ^ 2 / r ^ 2) * C := by
  set A : Set (sphere (0 : E) 1) := {θ | x + r • (θ : E) ∈ closedBall x₀ R}
  have h1 : ∫ θ : sphere (0 : E) 1, h θ ∂(volume : Measure E).toSphere =
      ∫ θ in A, h θ ∂(volume : Measure E).toSphere :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ hvan θ hθ).symm
  have h2 : ‖∫ θ in A, h θ ∂(volume : Measure E).toSphere‖ ≤
      C * (volume : Measure E).toSphere.real A :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ A) fun θ _ ↦ hbd θ
  have h3 : (volume : Measure E).toSphere.real A ≤ 4 * Real.pi * (R ^ 2 / r ^ 2) :=
    (toSphere_real_sphere_inter_closedBall_le hdim hr hR x x₀).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  rw [average_eq, volume_toSphere_univ_of_finrank_three hdim, norm_smul,
    Real.norm_of_nonneg (by positivity), h1]
  calc (4 * Real.pi)⁻¹ * ‖∫ θ in A, h θ ∂(volume : Measure E).toSphere‖
      ≤ (4 * Real.pi)⁻¹ * (C * (4 * Real.pi * (R ^ 2 / r ^ 2))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) (by positivity)
    _ = (R ^ 2 / r ^ 2) * C := by field_simp [Real.pi_ne_zero]

/-- **Uniform `O(|τ - τ₀|⁻¹)` compact-support decay for Kirchhoff waves.** If `f ∈ C^1(E, F)` and
`g : E → F` are supported in `closedBall x₀ R` (`0 ≤ R`) with uniform bounds `C₀, C₁, Cg`, then
for all `τ ≠ τ₀` and `x : E`,
`‖K_{f,g}(τ₀, τ, x)‖ ≤ (R² / |τ - τ₀|²) C₀ + (R² / |τ - τ₀|) (C₁ + Cg)`. -/
theorem norm_kirchhoffWaveOp_le_of_support_subset (hdim : Module.finrank ℝ E = 3)
    {f g : E → F} (hf : ContDiff ℝ 1 f) {x₀ : E} {R C₀ C₁ Cg : ℝ}
    (hR : 0 ≤ R) (hsupp_f : Function.support f ⊆ closedBall x₀ R)
    (hsupp_g : Function.support g ⊆ closedBall x₀ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCg : 0 ≤ Cg)
    (hf_bd : ∀ y, ‖f y‖ ≤ C₀) (hdf_bd : ∀ y, ‖fderiv ℝ f y‖ ≤ C₁) (hg_bd : ∀ y, ‖g y‖ ≤ Cg)
    {τ₀ τ : ℝ} (hτ : τ ≠ τ₀) (x : E) :
    ‖kirchhoffWaveOp f g τ₀ τ x‖ ≤
      (R ^ 2 / |τ - τ₀| ^ 2) * C₀ + (R ^ 2 / |τ - τ₀|) * (C₁ + Cg) := by
  set s : ℝ := τ - τ₀; set r : ℝ := |s|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hτ)
  have hmean_abs (h : E → F) : ‖sphericalMean h s x‖ = ‖sphericalMean h r x‖ := by
    rcases le_or_gt 0 s with hs | hs
    · rw [show r = s from abs_of_nonneg hs]
    · rw [show r = -s from abs_of_neg hs, sphericalMean_neg_radius]
  have hRf_eq : ‖radialDerivSphericalMean f s x‖ = ‖radialDerivSphericalMean f r x‖ := by
    rcases le_or_gt 0 s with hs | hs
    · rw [show r = s from abs_of_nonneg hs]
    · rw [show r = -s from abs_of_neg hs, radialDerivSphericalMean_neg_radius hf, norm_neg]
  have hb1 : ‖sphericalMean f r x‖ ≤ (R ^ 2 / r ^ 2) * C₀ :=
    sphericalMean_def f r x ▸ norm_average_le_of_support_ball hdim hr hR hC₀ x x₀
      (fun θ hθ ↦ Function.notMem_support.mp fun h ↦ hθ (hsupp_f h)) (fun _ ↦ hf_bd _)
  have hb2 : ‖radialDerivSphericalMean f r x‖ ≤ (R ^ 2 / r ^ 2) * C₁ :=
    radialDerivSphericalMean_def f r x ▸ norm_average_le_of_support_ball hdim hr hR hC₁ x x₀
      (fun θ hθ ↦ by rw [fderiv_eq_zero_of_notMem_closedBall hsupp_f hθ]; simp)
      (fun θ ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [norm_eq_of_mem_sphere θ, mul_one]; exact hdf_bd _))
  have hb3 : ‖sphericalMean g r x‖ ≤ (R ^ 2 / r ^ 2) * Cg :=
    sphericalMean_def g r x ▸ norm_average_le_of_support_ball hdim hr hR hCg x x₀
      (fun θ hθ ↦ Function.notMem_support.mp fun h ↦ hθ (hsupp_g h)) (fun _ ↦ hg_bd _)
  rw [kirchhoffWaveOp_eq_expanded hf, kirchhoffWaveOpExpanded_def]
  calc ‖sphericalMean f s x + s • radialDerivSphericalMean f s x + s • sphericalMean g s x‖
      ≤ ‖sphericalMean f s x‖ + ‖s • radialDerivSphericalMean f s x‖ +
          ‖s • sphericalMean g s x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖sphericalMean f r x‖ + r * ‖radialDerivSphericalMean f r x‖ +
          r * ‖sphericalMean g r x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, hmean_abs f, hRf_eq, hmean_abs g]
    _ ≤ (R ^ 2 / r ^ 2) * C₀ + r * ((R ^ 2 / r ^ 2) * C₁) + r * ((R ^ 2 / r ^ 2) * Cg) := by gcongr
    _ = (R ^ 2 / r ^ 2) * C₀ + (R ^ 2 / r) * (C₁ + Cg) := by field_simp [hr.ne']; ring

/-- **Sharp Huygens Principle.** If `f ∈ C^1(E, F)` and `g : E → F` have supports in
`closedBall x₀ R` and `sphere x |τ - τ₀|` is disjoint from `closedBall x₀ R`, then
`kirchhoffWaveOp f g τ₀ τ x = 0`. -/
theorem kirchhoffWaveOp_eq_zero_of_disjoint_sphere {f g : E → F} (hf : ContDiff ℝ 1 f)
    {x₀ : E} {R : ℝ} (hsupp_f : Function.support f ⊆ closedBall x₀ R)
    (hsupp_g : Function.support g ⊆ closedBall x₀ R) {τ₀ τ : ℝ} {x : E}
    (hdisj : Disjoint (sphere x |τ - τ₀|) (closedBall x₀ R)) :
    kirchhoffWaveOp f g τ₀ τ x = 0 := by
  have hnm (θ : sphere (0 : E) 1) : x + (τ - τ₀) • (θ : E) ∉ closedBall x₀ R :=
    Set.disjoint_left.mp hdisj (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_eq_abs])
  rw [kirchhoffWaveOp_eq_expanded hf, kirchhoffWaveOpExpanded_def, sphericalMean_def,
    radialDerivSphericalMean_def, sphericalMean_def,
    show (fun θ : sphere (0 : E) 1 ↦ f (x + (τ - τ₀) • (θ : E))) = fun _ ↦ 0 from
      funext fun θ ↦ Function.notMem_support.mp fun h ↦ hnm θ (hsupp_f h),
    show (fun θ : sphere (0 : E) 1 ↦ fderiv ℝ f (x + (τ - τ₀) • (θ : E)) (θ : E)) = fun _ ↦ 0 from
      funext fun θ ↦ by rw [fderiv_eq_zero_of_notMem_closedBall hsupp_f (hnm θ)]; simp,
    show (fun θ : sphere (0 : E) 1 ↦ g (x + (τ - τ₀) • (θ : E))) = fun _ ↦ 0 from
      funext fun θ ↦ Function.notMem_support.mp fun h ↦ hnm θ (hsupp_g h)]
  simp

/-- **Sharp Huygens Principle (interior of the light cone):** `|τ - τ₀| > ‖x - x₀‖ + R`. -/
theorem kirchhoffWaveOp_eq_zero_of_lt_abs_sub {f g : E → F} (hf : ContDiff ℝ 1 f)
    {x₀ : E} {R : ℝ} (hsupp_f : Function.support f ⊆ closedBall x₀ R)
    (hsupp_g : Function.support g ⊆ closedBall x₀ R) {τ₀ τ : ℝ} {x : E}
    (hlt : ‖x - x₀‖ + R < |τ - τ₀|) :
    kirchhoffWaveOp f g τ₀ τ x = 0 :=
  kirchhoffWaveOp_eq_zero_of_disjoint_sphere hf hsupp_f hsupp_g <|
    Set.disjoint_left.mpr fun y hyS hyB ↦ by
      have := dist_triangle y x₀ x; rw [dist_comm x₀ x, dist_eq_norm x x₀] at this
      linarith [mem_sphere.mp hyS, mem_closedBall.mp hyB]

/-- **Finite speed of propagation (exterior of the light cone):** `|τ - τ₀| < ‖x - x₀‖ - R`. -/
theorem kirchhoffWaveOp_eq_zero_of_abs_sub_lt {f g : E → F} (hf : ContDiff ℝ 1 f)
    {x₀ : E} {R : ℝ} (hsupp_f : Function.support f ⊆ closedBall x₀ R)
    (hsupp_g : Function.support g ⊆ closedBall x₀ R) {τ₀ τ : ℝ} {x : E}
    (hlt : |τ - τ₀| < ‖x - x₀‖ - R) :
    kirchhoffWaveOp f g τ₀ τ x = 0 :=
  kirchhoffWaveOp_eq_zero_of_disjoint_sphere hf hsupp_f hsupp_g <|
    Set.disjoint_left.mpr fun y hyS hyB ↦ by
      have := dist_triangle x y x₀; rw [dist_comm x y, dist_eq_norm x x₀] at this
      linarith [mem_sphere.mp hyS, mem_closedBall.mp hyB]

end CapAndHuygens

/-! ### Non-vacuity witness -/

section Witness

/-- Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: for `f y = ‖y‖ ^ 2` and `g = 0`,
`kirchhoffWaveOp f 0 0 τ x = ‖x‖ ^ 2 + 3 * τ ^ 2` solves `∂_τ² u - Δ_x u = 0`. -/
theorem kirchhoffWaveOp_witness_norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    kirchhoffWaveOp (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) 0 0 τ x =
      ‖x‖ ^ 2 + 3 * τ ^ 2 ∧
      deriv (deriv (fun s ↦
        kirchhoffWaveOp (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) 0 0 s x)) τ -
        Δ (fun y ↦
          kirchhoffWaveOp (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) 0 0 τ y) x = 0 := by
  refine ⟨?_, kirchhoffWaveOp_waveEq (by simp) (contDiff_norm_sq ℝ) contDiff_const 0 τ x⟩
  have hfun : (fun s : ℝ ↦ (s - 0) •
      sphericalMean (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) (s - 0) x) =
      fun s ↦ s * ‖x‖ ^ 2 + s ^ 3 :=
    funext fun s ↦ by rw [sub_zero, sphericalMean_norm_sq, smul_eq_mul]; ring
  rw [kirchhoffWaveOp_def, sphericalMean_zero, smul_zero, add_zero, hfun]
  exact (((hasDerivAt_id' τ).mul_const (‖x‖ ^ 2)).add (hasDerivAt_pow 3 τ)).congr_deriv
    (by ring) |>.deriv

end Witness

end TauCeti
