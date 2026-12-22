module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.SchwarzRearrangement
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Function.Coarea.DistributionFunction
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Function.Coarea.Bochner
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.CriticalValues
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz
import TauCeti.MeasureTheory.Integral.ReciprocalWeight
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The $W^{1,2}$ Pólya–Szegő Inequality for Compactly Supported Lipschitz Functions

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 1`, and let
`u : E → ℝ` be a nonnegative compactly supported `K`-Lipschitz function. Its real-valued
Schwarz symmetric decreasing rearrangement is

`u*(x) = (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal`.

This module establishes the structural properties of `u*`, its one-dimensional radial profile
`TauCeti.radialProfile e₀ u r = u*(r • e₀)` (for a unit vector `e₀ : E`), polar integral
identities expressing `∫ (u*)^p` and `∫ ‖Du*‖^2` in terms of `radialProfile e₀ u`, and the
$W^{1,2}$ Pólya–Szegő inequality

`∫ x, ‖fderiv ℝ u* x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2`.

## Proof strategy

1. **Structural properties & equimeasurability**: `u*` is radial, radially antitone, nonnegative,
   `K`-Lipschitz (`TauCeti.lipschitzWith_toReal_schwarzRearrangement`), and compactly supported.
   Layer-cake equimeasurability (`TauCeti.lintegral_rpow_schwarzRearrangement`) yields
   `∫ (u*)^p = ∫ u^p` for all `p > 0`.
2. **Perimeter = Hausdorff measure of regular fibers**: applying both the BV coarea formula
   (`LocallyLipschitzOn.lintegral_perimeter_eq_setLIntegral_enorm_fderiv`) and the geometric
   coarea formula (`lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber`)
   to the truncations `x ↦ min (max (u x) a) b` shows that for a.e. `t`,
   `perimeter volume ⊤ {x | t < u x} = μHE[n - 1] ({x | fderiv ℝ u x ≠ 0} ∩ u ⁻¹' {t})`.
3. **Level-set comparison**: at a.e. level `t > 0`, `t` is a regular value of `u*`
   (`LipschitzWith.volume_image_setOf_fderiv_toReal_schwarzRearrangement_eq_zero`), the
   distribution function `μ(s) = volume.real {x | s < u x}` is differentiable at `t`, and on
   nonempty levels `{u* = t}` is a sphere `sphere 0 r` on which `‖Du*‖ = -g'(r)` is constant and
   satisfies `(-μ'(t)) * (-g'(r)) = P({u* > t}) = μHE[n - 1] (sphere 0 r)`. Applying the
   reciprocal-weighted Jensen inequality (`ConvexOn.mul_map_div_le_integral_div`) with
   `Φ(s) = s ^ 2`, perimeter comparison (`perimeter_setOf_lt_schwarzRearrangement_le`), and the
   distribution-function derivative bound (`ae_setLIntegral_inv_enorm_fderiv_le_ofReal_neg_deriv`)
   yields the fiberwise inequality
   `∫_{R_{u*} ∩ {u* = t}} ‖Du*‖ dH^{n-1} ≤ ∫_{R_u ∩ {u = t}} ‖Du‖ dH^{n-1}`,
   which integrates via real weighted coarea to `∫ ‖Du*‖^2 ≤ ∫ ‖Du‖^2`.

## Main declarations

* `TauCeti.radialProfile`: the 1D radial profile `r ↦ u*(r • e₀)` of the real Schwarz rearrangement.
* `TauCeti.radialProfile_def`, `TauCeti.radialProfile_nonneg`,
  `TauCeti.radialProfile_eq_toReal_schwarzRearrangement`, `TauCeti.lipschitzWith_radialProfile`,
  `TauCeti.antitoneOn_radialProfile`, `TauCeti.radialProfile_eq_zero_of_le`,
  `TauCeti.exists_radialProfile_eq_zero_of_le`: complete API for `radialProfile`.
* `TauCeti.integral_toReal_schwarzRearrangement_rpow`: equimeasurability `∫ (u*)^p = ∫ u^p`.
* `TauCeti.integral_toReal_schwarzRearrangement_rpow_eq_roundSphereVolume_mul`: polar formula for
  `∫ (u*)^p`.
* `TauCeti.integral_norm_fderiv_toReal_schwarzRearrangement_sq_eq_roundSphereVolume_mul`: polar
  formula for `∫ ‖Du*‖^2`.
* `TauCeti.integral_norm_fderiv_toReal_schwarzRearrangement_sq_le`: the $W^{1,2}$ Pólya–Szegő
  inequality `∫ ‖Du*‖^2 ≤ ∫ ‖Du‖^2`.
* `TauCeti.roundSphereVolume_mul_integral_deriv_radialProfile_sq_le`: the 1D radial form of the
  Pólya–Szegő inequality.

## References

* Juncheng Wei, Zetian Yan, Zikai Ye, *Sharp improved Sobolev inequalities on $\mathbb{S}^n$*,
  arXiv:2610.23069 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter Function TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Basic properties of real Schwarz rearrangement and its radial profile -/

/-- The one-dimensional radial profile `r ↦ u*(r • e₀)` of the real-valued Schwarz rearrangement
of `u : E → ℝ` along a direction `e₀ : E`. When `‖e₀‖ = 1`, `u*(x) = radialProfile e₀ u ‖x‖`
for all `x : E`. -/
def radialProfile (e₀ : E) (u : E → ℝ) (r : ℝ) : ℝ :=
  (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) (r • e₀)).toReal

/-- Unfolding lemma for `TauCeti.radialProfile`. -/
theorem radialProfile_def (e₀ : E) (u : E → ℝ) (r : ℝ) :
    radialProfile e₀ u r =
      (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) (r • e₀)).toReal :=
  (rfl)

/-- The radial profile of a Schwarz rearrangement is everywhere nonnegative. -/
@[simp]
theorem radialProfile_nonneg (e₀ : E) (u : E → ℝ) (r : ℝ) : 0 ≤ radialProfile e₀ u r :=
  ENNReal.toReal_nonneg

/-- The real-valued Schwarz rearrangement is radial. -/
theorem toReal_schwarzRearrangement_eq_of_norm_eq (u : E → ℝ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    (schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (u z)) x).toReal =
      (schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (u z)) y).toReal :=
  congrArg ENNReal.toReal (schwarzRearrangement_eq_of_norm_eq volume _ hxy)

/-- For any unit vector `e₀`, evaluating `radialProfile e₀ u` at `‖x‖` recovers the real-valued
Schwarz rearrangement at `x`. -/
theorem radialProfile_eq_toReal_schwarzRearrangement {e₀ : E} (he₀ : ‖e₀‖ = 1) (u : E → ℝ)
    (x : E) :
    radialProfile e₀ u ‖x‖ =
      (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal := by
  rw [radialProfile_def]
  exact toReal_schwarzRearrangement_eq_of_norm_eq u (by simp [norm_smul, he₀])

/-- For a continuous compactly supported function, the extended Schwarz rearrangement is finite
everywhere. -/
theorem schwarzRearrangement_ofReal_ne_top_of_continuous_hasCompactSupport {u : E → ℝ}
    (hu : Continuous u) (huc : HasCompactSupport u) (x : E) :
    schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ∞ := by
  obtain ⟨M, hM⟩ := hu.bounded_above_of_compact_support huc
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  calc schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x
      ≤ essSup (fun y ↦ ENNReal.ofReal (u y)) volume := schwarzRearrangement_le_essSup volume _ x
    _ ≤ ENNReal.ofReal M := essSup_le_of_ae_le _ (.of_forall fun y ↦
        ENNReal.ofReal_le_ofReal
          ((le_abs_self (u y)).trans (by simpa [Real.norm_eq_abs] using hM y)))

/-- For a continuous compactly supported function, the real-valued Schwarz rearrangement is
radially antitone. -/
theorem toReal_schwarzRearrangement_le_of_norm_le {u : E → ℝ} (hu : Continuous u)
    (huc : HasCompactSupport u) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    (schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (u z)) y).toReal ≤
      (schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (u z)) x).toReal :=
  ENNReal.toReal_mono
    (schwarzRearrangement_ofReal_ne_top_of_continuous_hasCompactSupport hu huc x)
    (schwarzRearrangement_le_of_norm_le volume _ hxy)

/-- For a `K`-Lipschitz function `u` and a unit vector `e₀`, `radialProfile e₀ u` is
`K`-Lipschitz. -/
theorem lipschitzWith_radialProfile {e₀ : E} (he₀ : ‖e₀‖ = 1) {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) : LipschitzWith K (radialProfile e₀ u) := by
  rw [show radialProfile e₀ u = fun r ↦
      (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) (r • e₀)).toReal from
    funext (radialProfile_def e₀ u)]
  simpa only [Function.comp_def, LinearIsometry.toSpanSingleton_apply, mul_one] using
    (lipschitzWith_toReal_schwarzRearrangement volume hu).comp
      (LinearIsometry.toSpanSingleton ℝ E he₀).isometry.lipschitzWith

/-- For a continuous compactly supported function `u` and a unit vector `e₀`,
`radialProfile e₀ u` is antitone on `[0, ∞)`. -/
theorem antitoneOn_radialProfile {e₀ : E} (he₀ : ‖e₀‖ = 1) {u : E → ℝ} (hu : Continuous u)
    (huc : HasCompactSupport u) : AntitoneOn (radialProfile e₀ u) (Ici 0) := by
  intro r hr s hs hrs
  rw [radialProfile_def, radialProfile_def]
  exact toReal_schwarzRearrangement_le_of_norm_le hu huc (by
    simpa only [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs] using hrs)

/-- If `u` vanishes outside `ball 0 R`, then its Schwarz rearrangement also vanishes outside
`ball 0 R`. -/
theorem schwarzRearrangement_ofReal_eq_zero_of_le {u : E → ℝ} {R : ℝ}
    (huR : ∀ x, R ≤ ‖x‖ → u x = 0) {x : E} (hx : R ≤ ‖x‖) :
    schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x = 0 := by
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x :=
    pos_iff_ne_zero.mpr hne
  rw [lt_schwarzRearrangement_iff] at hpos
  have hsub : {y : E | (0 : ℝ≥0∞) < ENNReal.ofReal (u y)} ⊆ ball (0 : E) R := by
    intro y hy
    rw [mem_ball_zero_iff]
    by_contra hge
    have h0 : u y = 0 := huR y (not_lt.mp hge)
    simp [h0] at hy
  exact hpos.not_ge ((measure_mono hsub).trans (measure_mono (ball_subset_ball hx)))

/-- If `u` vanishes outside `ball 0 R` (`R ≥ 0`) and `‖e₀‖ = 1`, then `radialProfile e₀ u r = 0`
for all `r ≥ R`. -/
theorem radialProfile_eq_zero_of_le {e₀ : E} (he₀ : ‖e₀‖ = 1) {u : E → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (huR : ∀ x, R ≤ ‖x‖ → u x = 0) {r : ℝ} (hr : R ≤ r) :
    radialProfile e₀ u r = 0 := by
  rw [radialProfile_def, schwarzRearrangement_ofReal_eq_zero_of_le huR]
  · simp
  · simpa [norm_smul, he₀, Real.norm_of_nonneg (hR.trans hr)] using hr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every compactly supported function vanishes outside some ball `ball 0 R` with `R > 0`. -/
private theorem exists_pos_forall_norm_ge_eq_zero {u : E → ℝ} (huc : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → u x = 0 := by
  obtain ⟨R₀, hR₀⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E)
  refine ⟨max R₀ 0 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem : x ∈ closedBall (0 : E) R₀ := hR₀ (subset_tsupport u hne)
  rw [mem_closedBall_zero_iff] at hmem
  linarith [le_max_left R₀ 0]

/-- The radial profile of a compactly supported function vanishes on `[R, ∞)` for some `R > 0`. -/
theorem exists_radialProfile_eq_zero_of_le {e₀ : E} (he₀ : ‖e₀‖ = 1) {u : E → ℝ}
    (huc : HasCompactSupport u) : ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → radialProfile e₀ u r = 0 := by
  obtain ⟨R, hR, huR⟩ := exists_pos_forall_norm_ge_eq_zero huc
  exact ⟨R, hR, fun r hr ↦ radialProfile_eq_zero_of_le he₀ hR.le huR hr⟩

/-! ### Equimeasurability and polar integral formulas -/

/-- The surface area of the unit sphere `S^{n-1} ⊆ E` equals `n * ω_n` for `1 ≤ finrank ℝ E`. -/
private theorem finrank_mul_volume_real_unitBall_eq_roundSphereVolume
    (hn : 1 ≤ finrank ℝ E) :
    (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) = roundSphereVolume (finrank ℝ E - 1) := by
  have h1 := euclideanHausdorffMeasure_sphere_zero_one (E := E)
  have h2 := euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume (E := E)
    (n := finrank ℝ E - 1) (by omega)
  have h3 := congrArg ENNReal.toReal (h1.symm.trans h2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (roundSphereVolume_pos _).le] at h3
  exact h3

/-- **Equimeasurability of real $L^p$ norms.** For any nonnegative continuous compactly supported
function `u` and any `p > 0`, `∫ (u*)^p = ∫ u^p`. -/
theorem integral_toReal_schwarzRearrangement_rpow {u : E → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (huc : HasCompactSupport u) {p : ℝ} (hp : 0 < p) :
    ∫ x, (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal ^ p =
      ∫ x, u x ^ p := by
  set f : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u y)
  set v : E → ℝ := fun x ↦ (schwarzRearrangement volume f x).toReal
  have hfin (x : E) : schwarzRearrangement volume f x ≠ ∞ :=
    schwarzRearrangement_ofReal_ne_top_of_continuous_hasCompactSupport hu huc x
  have hv_meas : Measurable (fun x ↦ v x ^ p) :=
    ((measurable_schwarzRearrangement volume f).ennreal_toReal).pow_const p
  have hu_meas : Measurable (fun x ↦ u x ^ p) := hu.measurable.pow_const p
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) hv_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x ↦ Real.rpow_nonneg (hu0 x) p) hu_meas.aestronglyMeasurable]
  congr 1
  have hlhs : (fun x ↦ ENNReal.ofReal (v x ^ p)) = fun x ↦ schwarzRearrangement volume f x ^ p := by
    ext x
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (hfin x)]
  have hrhs : (fun x ↦ ENNReal.ofReal (u x ^ p)) = fun x ↦ f x ^ p := by
    ext x
    exact (ENNReal.ofReal_rpow_of_nonneg (hu0 x) hp.le).symm
  rw [hlhs, hrhs]
  exact lintegral_rpow_schwarzRearrangement volume (hu.measurable.ennreal_ofReal.aemeasurable) hp

/-- Polar integral identity for `∫ (u*)^p` in terms of `radialProfile e₀ u`. -/
theorem integral_toReal_schwarzRearrangement_rpow_eq_roundSphereVolume_mul
    (hn : 1 ≤ finrank ℝ E) {e₀ : E} (he₀ : ‖e₀‖ = 1) (u : E → ℝ) (p : ℝ) :
    ∫ x, (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal ^ p =
      roundSphereVolume (finrank ℝ E - 1) *
        ∫ r in Ioi (0 : ℝ), radialProfile e₀ u r ^ p * r ^ (finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn
  have heq : (fun x : E ↦
      (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal ^ p) =
      fun x ↦ (radialProfile e₀ u ‖x‖) ^ p := by
    ext x
    rw [radialProfile_eq_toReal_schwarzRearrangement he₀]
  rw [heq, integral_fun_norm_addHaar volume (fun r ↦ radialProfile e₀ u r ^ p)]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    finrank_mul_volume_real_unitBall_eq_roundSphereVolume hn]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _

/-- A radial function `x ↦ g ‖x‖` whose profile `g` is antitone on `[0, ∞)` satisfies
`‖fderiv ℝ (fun y ↦ g ‖y‖) x‖ = |deriv g ‖x‖|` for Lebesgue-almost every `x : E`. -/
private theorem ae_norm_fderiv_comp_norm_eq_abs_deriv (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Ici 0)) :
    ∀ᵐ x : E, ‖fderiv ℝ (fun y : E ↦ g ‖y‖) x‖ = |deriv g ‖x‖| := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn
  -- Nondifferentiability points of `g` on `(0, ∞)` form a Lebesgue-null set.
  let N : Set ℝ := {r | 0 < r ∧ ¬ DifferentiableAt ℝ g r}
  have hN_null : volume N = 0 := by
    have hdiff := hg_anti.neg.ae_differentiableWithinAt_of_mem
    refine measure_mono_null (fun r hr ↦ ?_) hdiff
    change ¬ (r ∈ Ici (0 : ℝ) → DifferentiableWithinAt ℝ (-g) (Ici 0) r)
    intro h
    have h1 : DifferentiableAt ℝ (-g) r := (h hr.1.le).differentiableAt (Ici_mem_nhds hr.1)
    exact hr.2 (by simpa using h1.neg)
  -- The preimage `{x | ‖x‖ ∈ N}` has measure zero in `E` by polar coordinates.
  have hpre_null : volume {x : E | ‖x‖ ∈ N} = 0 := by
    obtain ⟨B, hNB, hBm, hB0⟩ := exists_measurable_superset_of_null hN_null
    refine measure_mono_null (t := (fun x : E ↦ ‖x‖) ⁻¹' B) (fun x hx ↦ hNB hx) ?_
    have hmeas : MeasurableSet ((fun x : E ↦ ‖x‖) ⁻¹' B) := hBm.preimage measurable_norm
    have hB_ae0 : ∀ᵐ r : ℝ, r ∉ B := measure_eq_zero_iff_ae_notMem.mp hB0
    have hball (k : ℕ) : volume (((fun x : E ↦ ‖x‖) ⁻¹' B) ∩ ball (0 : E) k) = 0 := by
      have hmk : MeasurableSet (((fun x : E ↦ ‖x‖) ⁻¹' B) ∩ ball (0 : E) k) :=
        hmeas.inter measurableSet_ball
      have hfin_k : volume (((fun x : E ↦ ‖x‖) ⁻¹' B) ∩ ball (0 : E) k) ≠ ∞ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
      by_contra hne
      refine (ENNReal.toReal_pos hne hfin_k).ne' ?_
      rw [← measureReal_def, ← integral_indicator_one hmk]
      have hfn : (((fun x : E ↦ ‖x‖) ⁻¹' B) ∩ ball (0 : E) k).indicator (1 : E → ℝ) =
          fun x ↦ (B ∩ Iio (k : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ‖x‖ := by
        ext x; by_cases hx : ‖x‖ ∈ B <;> by_cases hk : ‖x‖ < k <;> simp [hx, hk]
      rw [hfn, integral_fun_norm_addHaar volume]
      have h0 : ∫ r in Ioi (0 : ℝ),
          r ^ (finrank ℝ E - 1) • (B ∩ Iio (k : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae hB_ae0] with r hr
        simp [indicator_of_notMem (fun h : r ∈ B ∩ Iio (k : ℝ) ↦ hr h.1)]
      rw [h0, smul_zero, smul_zero]
    have hunion : (fun x : E ↦ ‖x‖) ⁻¹' B =
        ⋃ k : ℕ, ((fun x : E ↦ ‖x‖) ⁻¹' B) ∩ ball (0 : E) k := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
      exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt ‖x‖; ⟨k, hx, hk⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hunion]
    exact measure_iUnion_null hball
  filter_upwards [volume.ae_ne (0 : E), (measure_eq_zero_iff_ae_notMem.mp hpre_null)] with x hx0 hxN
  have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hgd : DifferentiableAt ℝ g ‖x‖ := by
    by_contra hnd
    exact hxN ⟨hrpos, hnd⟩
  have hn_diff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x := differentiableAt_id.norm ℝ hx0
  have hd := hgd.hasDerivAt.comp_hasFDerivAt x hn_diff.hasFDerivAt
  change ‖fderiv ℝ (g ∘ norm) x‖ = |deriv g ‖x‖|
  rw [hd.fderiv, norm_smul, Real.norm_eq_abs, norm_fderiv_norm hn_diff, mul_one]

/-- Polar integral identity for `∫ ‖Du*‖^2` in terms of `deriv (radialProfile e₀ u)`. -/
theorem integral_norm_fderiv_toReal_schwarzRearrangement_sq_eq_roundSphereVolume_mul
    (hn : 1 ≤ finrank ℝ E) {e₀ : E} (he₀ : ‖e₀‖ = 1) {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) (huc : HasCompactSupport u) :
    ∫ x, ‖fderiv ℝ (fun z ↦ (schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (u y)) z).toReal) x‖ ^ 2 =
      roundSphereVolume (finrank ℝ E - 1) *
        ∫ r in Ioi (0 : ℝ), deriv (radialProfile e₀ u) r ^ 2 * r ^ (finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn
  set g := radialProfile e₀ u
  have hv_eq : (fun z : E ↦ (schwarzRearrangement volume
      (fun y ↦ ENNReal.ofReal (u y)) z).toReal) = fun z ↦ g ‖z‖ := by
    ext z; exact (radialProfile_eq_toReal_schwarzRearrangement he₀ u z).symm
  rw [hv_eq]
  have hae := ae_norm_fderiv_comp_norm_eq_abs_deriv hn
    (antitoneOn_radialProfile he₀ hu.continuous huc)
  have hsq : (fun x : E ↦ ‖fderiv ℝ (fun y : E ↦ g ‖y‖) x‖ ^ 2) =ᵐ[volume]
      fun x : E ↦ deriv g ‖x‖ ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, sq_abs]
  rw [integral_congr_ae hsq, integral_fun_norm_addHaar volume (fun r ↦ deriv g r ^ 2)]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    finrank_mul_volume_real_unitBall_eq_roundSphereVolume hn]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _

/-! ### Coarea, perimeter-Hausdorff identification, and the Pólya–Szegő inequality -/

/-- The gradient norm of a compactly supported `K`-Lipschitz function is integrable. -/
private theorem integrable_norm_fderiv_of_lipschitzWith_hasCompactSupport {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) (huc : HasCompactSupport u) :
    Integrable (fun x ↦ ‖fderiv ℝ u x‖) volume := by
  obtain ⟨R, _, huR⟩ := exists_pos_forall_norm_ge_eq_zero huc
  have hbound : ∀ x : E,
      ‖‖fderiv ℝ u x‖‖ ≤ (closedBall (0 : E) R).indicator (fun _ ↦ (K : ℝ)) x := by
    intro x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hx : x ∈ closedBall (0 : E) R
    · rw [indicator_of_mem hx]
      exact norm_fderiv_le_of_lipschitz ℝ hu
    · rw [indicator_of_notMem hx]
      have hopen : IsOpen (closedBall (0 : E) R)ᶜ := isClosed_closedBall.isOpen_compl
      have hloc : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
        exact huR y hy.le
      rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero]
  exact ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall).mono' (measurable_fderiv ℝ u).norm.aestronglyMeasurable
    (.of_forall hbound)

/-- The squared gradient norm of a compactly supported `K`-Lipschitz function is integrable. -/
private theorem integrable_norm_fderiv_sq_of_lipschitzWith_hasCompactSupport {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) (huc : HasCompactSupport u) :
    Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) volume := by
  refine ((integrable_norm_fderiv_of_lipschitzWith_hasCompactSupport hu huc).const_mul
    (K : ℝ)).mono' ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _)

/-- For a compactly supported `K`-Lipschitz function `u : E → ℝ`, the De Giorgi perimeter of
the superlevel set `{u > t}` agrees almost everywhere in `t` with the `(n - 1)`-dimensional
Hausdorff measure of the regular part of the level surface `{Du ≠ 0} ∩ {u = t}`. -/
private theorem ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure_regular_fiber
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith K u) (huc : HasCompactSupport u) :
    ∀ᵐ t : ℝ, perimeter volume ⊤ {x | t < u x} =
      μHE[finrank ℝ E - 1] ({x | fderiv ℝ u x ≠ 0} ∩ u ⁻¹' {t}) := by
  set R := {x : E | fderiv ℝ u x ≠ 0}
  have hRm : MeasurableSet R := (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ u)
  have hsurj (x : E) (hx : x ∈ R) : Surjective (fderiv ℝ u x) :=
    surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ) (f := (fderiv ℝ u x).toLinearMap)
      ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hx)
  set P : ℝ → ℝ≥0∞ := fun t ↦ perimeter volume ⊤ {x | t < u x}
  set H : ℝ → ℝ≥0∞ := fun t ↦ μHE[finrank ℝ E - 1] (R ∩ u ⁻¹' {t})
  have hPm : AEMeasurable P volume :=
    (measurable_perimeter_setOf_lt hu.continuous.aemeasurable).aemeasurable
  have hHm : AEMeasurable H volume := by
    have := aemeasurable_euclideanHausdorffMeasure_inter_preimage_of_hasFDerivWithinAt
      (F := ℝ) volume hRm.nullMeasurableSet
      (fun x hx ↦ (TauCeti.differentiableAt_of_fderiv_ne_zero hx).hasFDerivAt.hasFDerivWithinAt)
    simpa only [finrank_self, H] using this
  -- Both `P` and `H` have total integral `∫⁻ x, ‖Du x‖ₑ < ∞`.
  have hgrad_fin : (∫⁻ x : E, ‖fderiv ℝ u x‖ₑ) ≠ ∞ := by
    have hi := integrable_norm_fderiv_of_lipschitzWith_hasCompactSupport hu huc
    simpa [ofReal_norm] using hi.lintegral_lt_top.ne
  have hP_fin : (∫⁻ t : ℝ, P t) ≠ ∞ := by
    have h := (hu.locallyLipschitz.locallyLipschitzOn
      (s := (⊤ : Opens E))).lintegral_perimeter_eq_setLIntegral_enorm_fderiv (μ := volume)
    rw [Opens.coe_top, Measure.restrict_univ] at h
    exact h.symm ▸ hgrad_fin
  have hH_fin : (∫⁻ t : ℝ, H t) ≠ ∞ := by
    have h := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      (f := u) hRm.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
      hsurj (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const.aemeasurable
    rw [finrank_self] at h
    have hlhs : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ u x).adjoint.normDet * 1 =
        ∫⁻ x : E, ‖fderiv ℝ u x‖ₑ := by
      rw [← lintegral_indicator hRm]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ R
      · rw [indicator_of_mem hx, mul_one, ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm]
      · have h0 : fderiv ℝ u x = 0 := not_not.mp hx
        rw [indicator_of_notMem hx, h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    have hrhs : (fun t : ℝ ↦ ∫⁻ _ in R ∩ u ⁻¹' {t}, (1 : ℝ≥0∞) ∂μHE[finrank ℝ E - 1]) = H := by
      ext t; simp [H]
    rw [hlhs, hrhs] at h
    exact h ▸ hgrad_fin
  -- For every open interval `(a, b)`, `∫⁻_{a}^b P = ∫⁻_{a}^b H` via clamping `u` to `[a, b]`.
  have hIoo (a b : ℝ) (hab : a < b) : ∫⁻ t in Ioo a b, P t = ∫⁻ t in Ioo a b, H t := by
    let w : E → ℝ := fun x ↦ min (max (u x) a) b
    have hwLip : LipschitzWith K w := by
      have hmin : LipschitzWith 1 (fun t : ℝ ↦ min t b) := LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq] using abs_min_sub_min_le_max x b y b
      have hmax : LipschitzWith 1 (fun t : ℝ ↦ max t a) := LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq] using abs_max_sub_max_le_max x a y a
      simpa [w, Function.comp_def] using (hmin.comp hmax).comp hu
    -- `fderiv ℝ w x = fderiv ℝ u x` on `u ⁻¹' Ioo a b`, and `0` elsewhere.
    have hfw (x : E) : ‖fderiv ℝ w x‖ₑ = (u ⁻¹' Ioo a b).indicator (fun y ↦ ‖fderiv ℝ u y‖ₑ) x := by
      by_cases hx : x ∈ u ⁻¹' Ioo a b
      · rw [indicator_of_mem hx]
        have hloc : w =ᶠ[𝓝 x] u := by
          filter_upwards [(hu.continuous.isOpen_preimage _ isOpen_Ioo).mem_nhds hx] with y hy
          simp [w, max_eq_left hy.1.le, min_eq_left hy.2.le]
        rw [hloc.fderiv_eq]
      · rw [indicator_of_notMem hx]
        have h0 : fderiv ℝ w x = 0 := by
          rcases le_or_gt (u x) a with hle | hgt
          · have hmin : IsLocalMin w x := Filter.Eventually.of_forall fun y ↦ by
              simp only [w, max_eq_right hle, min_eq_left hab.le]
              exact le_min (le_max_right _ _) hab.le
            exact hmin.fderiv_eq_zero
          · have hge : b ≤ u x := not_lt.mp fun hlt ↦ hx ⟨hgt, hlt⟩
            have hmax : IsLocalMax w x := Filter.Eventually.of_forall fun y ↦ by
              simp only [w, max_eq_left (hab.le.trans hge), min_eq_right hge]
              exact min_le_right _ _
            exact hmax.fderiv_eq_zero
        rw [h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    -- BV coarea for `w`:
    have hbv := (hwLip.locallyLipschitz.locallyLipschitzOn
      (s := (⊤ : Opens E))).lintegral_perimeter_eq_setLIntegral_enorm_fderiv (μ := volume)
    have hbv_lhs : ∫⁻ t : ℝ, perimeter volume ⊤ {x | t < w x} = ∫⁻ t in Ioo a b, P t := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      filter_upwards [volume.ae_ne a] with t hta
      by_cases ht : t ∈ Ioo a b
      · rw [indicator_of_mem ht]
        congr 1; ext x
        simp only [w, mem_ofPred_eq, lt_min_iff, lt_max_iff]
        exact ⟨fun h ↦ h.1.resolve_right (not_lt.mpr ht.1.le), fun h ↦ ⟨Or.inl h, ht.2⟩⟩
      · rw [indicator_of_notMem ht]
        rcases lt_or_ge t a with hlt | hge
        · have huniv : {x | t < w x} = univ := eq_univ_of_forall fun x ↦
            hlt.trans_le (le_min (le_max_right _ _) hab.le)
          simp [huniv]
        · have hb : b ≤ t := not_lt.mp fun hlt ↦ ht ⟨lt_of_le_of_ne hge (Ne.symm hta), hlt⟩
          have hempty : {x | t < w x} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
            (hx.trans_le (min_le_right _ _)).not_ge hb
          simp [hempty]
    have hbv_rhs : ∫⁻ x in ((⊤ : Opens E) : Set E), ‖fderiv ℝ w x‖ₑ =
        ∫⁻ x in u ⁻¹' Ioo a b, ‖fderiv ℝ u x‖ₑ := by
      simp only [Opens.coe_top, Measure.restrict_univ]
      rw [← lintegral_indicator (hu.continuous.measurable measurableSet_Ioo)]
      exact lintegral_congr hfw
    -- Geometric coarea on `R` with indicator weight `1_{u ⁻¹' Ioo a b}`:
    have hgeo := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      (f := u) hRm.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
      hsurj (g := (u ⁻¹' Ioo a b).indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator (hu.continuous.measurable measurableSet_Ioo)).aemeasurable
    rw [finrank_self] at hgeo
    have hgeo_lhs : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ u x).adjoint.normDet *
        (u ⁻¹' Ioo a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
        ∫⁻ x in u ⁻¹' Ioo a b, ‖fderiv ℝ u x‖ₑ := by
      rw [← lintegral_indicator hRm,
        ← lintegral_indicator (hu.continuous.measurable measurableSet_Ioo)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxR : x ∈ R <;> by_cases hxI : x ∈ u ⁻¹' Ioo a b
      · simp [hxR, hxI, ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm]
      · simp [hxR, hxI]
      · simp only [hxR, hxI, not_false_eq_true, indicator_of_notMem, indicator_of_mem]
        have h0 : fderiv ℝ u x = 0 := not_not.mp hxR
        rw [h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
      · simp [hxR, hxI]
    have hgeo_rhs : ∫⁻ t : ℝ, ∫⁻ x in R ∩ u ⁻¹' {t},
        (u ⁻¹' Ioo a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μHE[finrank ℝ E - 1] =
        ∫⁻ t in Ioo a b, H t := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      have hfib : MeasurableSet (R ∩ u ⁻¹' {t}) :=
        hRm.inter (hu.continuous.measurable (measurableSet_singleton t))
      by_cases ht : t ∈ Ioo a b
      · rw [indicator_of_mem ht]
        calc ∫⁻ x in R ∩ u ⁻¹' {t}, (u ⁻¹' Ioo a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
              ∂μHE[finrank ℝ E - 1]
            = ∫⁻ _ in R ∩ u ⁻¹' {t}, (1 : ℝ≥0∞) ∂μHE[finrank ℝ E - 1] := by
              refine setLIntegral_congr_fun hfib fun x hx ↦ ?_
              have hxt : u x = t := hx.2
              exact indicator_of_mem (by rwa [mem_preimage, hxt]) _
          _ = H t := by simp [H]
      · rw [indicator_of_notMem ht]
        refine (setLIntegral_congr_fun hfib fun x hx ↦ ?_).trans lintegral_zero
        have hxt : u x = t := hx.2
        exact indicator_of_notMem (by rwa [mem_preimage, hxt]) _
    rw [hbv_lhs, hbv_rhs] at hbv
    rw [hgeo_lhs, hgeo_rhs] at hgeo
    exact hbv.trans hgeo
  -- Pass to real-valued integrable functions and apply Lebesgue differentiation on `ℝ`.
  have hP_ae_lt : ∀ᵐ t : ℝ, P t < ∞ := ae_lt_top' hPm hP_fin
  have hH_ae_lt : ∀ᵐ t : ℝ, H t < ∞ := ae_lt_top' hHm hH_fin
  have hf_int : Integrable (fun t ↦ (P t).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hPm hP_fin
  have hg_int : Integrable (fun t ↦ (H t).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hHm hH_fin
  have hprim : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (P t).toReal) =
      fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (H t).toReal := by
    have hle {a b : ℝ} (hab : a ≤ b) :
        ∫ t in a..b, (P t).toReal = ∫ t in a..b, (H t).toReal := by
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
          integral_toReal hPm.restrict (ae_restrict_of_ae hP_ae_lt),
          integral_toReal hHm.restrict (ae_restrict_of_ae hH_ae_lt), hIoo a b hlt]
    ext x
    rcases le_total 0 x with hx | hx
    · exact hle hx
    · rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_symm x 0, hle hx]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf_int.locallyIntegrable,
    LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable, hP_ae_lt, hH_ae_lt] with
    t hdtP hdtH hPt hHt
  have h1 := hdtP 0
  have h2 := hdtH 0
  rw [hprim] at h1
  have heq : (P t).toReal = (H t).toReal := h1.unique h2
  change P t = H t
  rw [← ENNReal.ofReal_toReal hPt.ne, ← ENNReal.ofReal_toReal hHt.ne, heq]

/-- At a regular value `t > 0` of the real Schwarz rearrangement `v` where the distribution
function `μ(s) = volume.real {x | s < v x}` is differentiable and `{v = t}` is nonempty,
`{v = t}` is a sphere `sphere 0 r`, `{v > t} = ball 0 r`, `‖Dv‖ = c > 0` is constant on
`sphere 0 r`, and `(-deriv μ t) * c = P({v > t}) = μHE[n - 1] (sphere 0 r)`. -/
private theorem regular_level_schwarzRearrangement_identity (hn : 1 ≤ finrank ℝ E)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith K u)
    (huc : HasCompactSupport u) {t : ℝ} (ht : 0 < t)
    (hreg : t ∉ (fun x ↦ (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal) ''
      {x | fderiv ℝ (fun z ↦ (schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (u y)) z).toReal) x = 0})
    (hμdiff : DifferentiableAt ℝ (fun s ↦ volume.real {x : E | s < u x}) t)
    (hne : ((fun x ↦ (schwarzRearrangement volume
      (fun y ↦ ENNReal.ofReal (u y)) x).toReal) ⁻¹' {t}).Nonempty) :
    let v : E → ℝ := fun x ↦ (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal
    let P_v : ℝ := (perimeter volume ⊤ {x | t < v x}).toReal
    let M : ℝ := -deriv (fun s ↦ volume.real {x : E | s < u x}) t
    0 < M ∧
      ∫ x in {x | fderiv ℝ v x ≠ 0} ∩ v ⁻¹' {t}, ‖fderiv ℝ v x‖ ∂μHE[finrank ℝ E - 1] =
        M * (P_v / M) ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn
  set v : E → ℝ := fun x ↦ (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal
  set g : ℝ → ℝ := radialProfile e₀ u
  set μ : ℝ → ℝ := fun s ↦ volume.real {x : E | s < u x}
  have hv_eq : ∀ x, v x = g ‖x‖ :=
    fun x ↦ (radialProfile_eq_toReal_schwarzRearrangement he₀ u x).symm
  have hv_fun : v = g ∘ norm := funext hv_eq
  have hv_anti : ∀ {x y : E}, ‖x‖ ≤ ‖y‖ → v y ≤ v x :=
    fun hxy ↦ toReal_schwarzRearrangement_le_of_norm_le hu.continuous huc hxy
  have hg_anti : AntitoneOn g (Ici 0) := antitoneOn_radialProfile he₀ hu.continuous huc
  have hg_cont : Continuous g := (lipschitzWith_radialProfile he₀ hu).continuous
  -- On `(0, ∞)`, `μ` also equals `s ↦ volume.real {x | s < v x}`.
  have hμ_eq_v : ∀ s > 0, volume.real {x : E | s < v x} = μ s := by
    intro s hs
    have hfin :=
      schwarzRearrangement_ofReal_ne_top_of_continuous_hasCompactSupport hu.continuous huc
    have hset : {x : E | s < v x} = {x : E | ENNReal.ofReal s <
        schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x} := by
      ext x
      exact (ENNReal.ofReal_lt_iff_lt_toReal hs.le (hfin x)).symm
    have hsrc : {y : E | ENNReal.ofReal s < ENNReal.ofReal (u y)} = {y : E | s < u y} := by
      ext y; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
    simp only [μ, measureReal_def, hset, addHaar_setOf_lt_schwarzRearrangement, hsrc]
  obtain ⟨x₀, hx₀⟩ := hne
  have hvx₀ : v x₀ = t := hx₀
  have hfx₀ : fderiv ℝ v x₀ ≠ 0 := fun h0 ↦ hreg ⟨x₀, h0, hvx₀⟩
  -- `0` is a global max of `v`, so `fderiv ℝ v 0 = 0`, hence `x₀ ≠ 0`.
  have hx₀_ne : x₀ ≠ 0 := by
    rintro rfl
    have hmax : IsLocalMax v 0 := Filter.Eventually.of_forall fun y ↦ hv_anti (by simp)
    exact hfx₀ hmax.fderiv_eq_zero
  set r : ℝ := ‖x₀‖
  have hr : 0 < r := norm_pos_iff.mpr hx₀_ne
  have hgr : g r = t := by rw [← hv_eq, hvx₀]
  -- `g` is differentiable at `r` with `deriv g r < 0`.
  have hgd : DifferentiableAt ℝ g r := by
    have hvd : DifferentiableAt ℝ v x₀ := TauCeti.differentiableAt_of_fderiv_ne_zero hfx₀
    let γ : ℝ → E := fun ρ ↦ ρ • (r⁻¹ • x₀)
    have hγr : γ r = x₀ := by simp [γ, smul_smul, mul_inv_cancel₀ hr.ne']
    have hγd : DifferentiableAt ℝ γ r := differentiableAt_id.smul_const (r⁻¹ • x₀)
    have hcomp : DifferentiableAt ℝ (v ∘ γ) r := (hγr.symm ▸ hvd).comp r hγd
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    have hnorm : ‖γ ρ‖ = ρ := by
      simp only [γ, norm_smul, Real.norm_of_nonneg (hρ : 0 < ρ).le,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), r]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne), mul_one]
    change g ρ = v (γ ρ)
    rw [hv_eq, hnorm]
  have hdg_ne : deriv g r ≠ 0 := by
    intro h0
    have hn_diff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x₀ := differentiableAt_id.norm ℝ hx₀_ne
    have hfv : HasFDerivAt v (deriv g r • fderiv ℝ (fun y : E ↦ ‖y‖) x₀) x₀ := by
      rw [hv_fun]
      exact hgd.hasDerivAt.comp_hasFDerivAt x₀ hn_diff.hasFDerivAt
    rw [hfv.fderiv, h0, zero_smul] at hfx₀
    exact hfx₀ rfl
  have hdg_nonpos : deriv g r ≤ 0 :=
    hgd.hasDerivAt.hasDerivWithinAt.nonpos_of_antitoneOn (isOpen_Ioi.preperfect r hr)
      (hg_anti.mono Ioi_subset_Ici_self)
  have hdg_neg : deriv g r < 0 := lt_of_le_of_ne hdg_nonpos hdg_ne
  set c : ℝ := -deriv g r
  have hc : 0 < c := neg_pos.mpr hdg_neg
  -- Level set `{v = t} = sphere 0 r` and superlevel set `{v > t} = ball 0 r`.
  have hlevel : v ⁻¹' {t} = sphere (0 : E) r := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_sphere_zero_iff_norm]
    constructor
    · intro hvx
      rw [hv_eq] at hvx
      rcases lt_trichotomy ‖x‖ r with hlt | heq | hgt
      · exfalso
        have hconst : EqOn g (fun _ ↦ t) (Icc ‖x‖ r) := fun ρ hρ ↦
          le_antisymm (hvx ▸ hg_anti (norm_nonneg x) (norm_nonneg x |>.trans hρ.1) hρ.1)
            (hgr ▸ hg_anti (norm_nonneg x |>.trans hρ.1) hr.le hρ.2)
        have hhd : HasDerivWithinAt g 0 (Icc ‖x‖ r) r :=
          (hasDerivWithinAt_const r (Icc ‖x‖ r) t).congr hconst (hconst (right_mem_Icc.mpr hlt.le))
        have huI := uniqueDiffOn_Icc hlt r (right_mem_Icc.mpr hlt.le)
        have h0 : deriv g r = 0 :=
          (hgd.hasDerivAt.hasDerivWithinAt.derivWithin huI).symm.trans (hhd.derivWithin huI)
        exact hdg_ne h0
      · exact heq
      · exfalso
        have hconst : EqOn g (fun _ ↦ t) (Icc r ‖x‖) := fun ρ hρ ↦
          le_antisymm (hgr ▸ hg_anti hr.le (hr.le.trans hρ.1) hρ.1)
            (hvx ▸ hg_anti (hr.le.trans hρ.1) (norm_nonneg x) hρ.2)
        have hhd : HasDerivWithinAt g 0 (Icc r ‖x‖) r :=
          (hasDerivWithinAt_const r (Icc r ‖x‖) t).congr hconst (hconst (left_mem_Icc.mpr hgt.le))
        have huI := uniqueDiffOn_Icc hgt r (left_mem_Icc.mpr hgt.le)
        have h0 : deriv g r = 0 :=
          (hgd.hasDerivAt.hasDerivWithinAt.derivWithin huI).symm.trans (hhd.derivWithin huI)
        exact hdg_ne h0
    · intro hnorm
      rw [hv_eq, hnorm, hgr]
  have hsuper : {x : E | t < v x} = ball (0 : E) r := by
    ext x
    simp only [mem_ofPred_eq, mem_ball_zero_iff, hv_eq]
    constructor
    · intro hlt
      by_contra hge
      exact hlt.not_ge (hgr ▸ hg_anti hr.le (norm_nonneg x) (not_lt.mp hge))
    · intro hlt
      have hle : t ≤ g ‖x‖ := hgr ▸ hg_anti (norm_nonneg x) hr.le hlt.le
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hx_mem : x ∈ v ⁻¹' {t} := by simpa [hv_eq] using heq.symm
      rw [hlevel, mem_sphere_zero_iff_norm] at hx_mem
      exact hlt.ne hx_mem
  -- Compute `deriv μ t` via the local maximum of `ρ ↦ μ (g ρ) - volume.real (ball 0 1) * ρ ^ n`.
  let ω : ℝ := volume.real (ball (0 : E) 1)
  have hlocal_max : IsLocalMax (fun ρ : ℝ ↦ μ (g ρ) - ω * ρ ^ finrank ℝ E) r := by
    have hnhds : {ρ : ℝ | 0 < ρ ∧ 0 < g ρ} ∈ 𝓝 r :=
      (isOpen_Ioi.inter (hg_cont.isOpen_preimage _ isOpen_Ioi)).mem_nhds
        ⟨hr, by simpa [hgr] using ht⟩
    filter_upwards [hnhds] with ρ ⟨hρpos, hgρpos⟩
    have hsub : {x : E | g ρ < v x} ⊆ ball (0 : E) ρ := by
      intro x hx
      rw [mem_ball_zero_iff]
      by_contra hge
      exact (hx : g ρ < v x).not_ge (hv_eq x ▸ hg_anti hρpos.le (norm_nonneg x) (not_lt.mp hge))
    have hle : μ (g ρ) ≤ ω * ρ ^ finrank ℝ E := by
      rw [← hμ_eq_v (g ρ) hgρpos]
      calc volume.real {x : E | g ρ < v x}
          ≤ volume.real (ball (0 : E) ρ) := measureReal_mono hsub measure_ball_lt_top.ne
        _ = ω * ρ ^ finrank ℝ E := by
            rw [volume.addHaar_real_ball_of_pos 0 hρpos, mul_comm]
    have heq_r : μ (g r) - ω * r ^ finrank ℝ E = 0 := by
      rw [hgr, ← hμ_eq_v t ht, hsuper, volume.addHaar_real_ball_of_pos 0 hr, mul_comm, sub_self]
    linarith
  have hd_sub : HasDerivAt (fun ρ : ℝ ↦ μ (g ρ) - ω * ρ ^ finrank ℝ E)
      (deriv μ t * deriv g r - ω * ((finrank ℝ E : ℝ) * r ^ (finrank ℝ E - 1))) r := by
    have h1 : HasDerivAt (fun ρ : ℝ ↦ μ (g ρ)) (deriv μ t * deriv g r) r := by
      have h1' := (hgr.symm ▸ hμdiff.hasDerivAt).comp r hgd.hasDerivAt
      rwa [hgr] at h1'
    have h2 : HasDerivAt (fun ρ : ℝ ↦ ω * ρ ^ finrank ℝ E)
        (ω * ((finrank ℝ E : ℝ) * r ^ (finrank ℝ E - 1))) r :=
      (hasDerivAt_pow (finrank ℝ E) r).const_mul ω
    exact h1.sub h2
  have hderiv_eq : deriv μ t * deriv g r = (finrank ℝ E : ℝ) * ω * r ^ (finrank ℝ E - 1) := by
    have h0 := hd_sub.deriv.symm.trans hlocal_max.deriv_eq_zero
    linarith
  -- Compute `P_v`, `M`, and the fiber integral on `sphere 0 r`.
  set P_v : ℝ := (perimeter volume ⊤ {x | t < v x}).toReal
  set M : ℝ := -deriv μ t
  have hPv_eq : P_v = (finrank ℝ E : ℝ) * ω * r ^ (finrank ℝ E - 1) := by
    simp only [P_v, hsuper, perimeter_ball hr, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rw [← measureReal_def]; ring
  have hMC : M * c = P_v := by
    rw [hPv_eq]
    simp only [M, c, neg_mul_neg]
    exact hderiv_eq
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hPv_pos : 0 < P_v := by
    rw [hPv_eq]
    have hn_pos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
    positivity
  have hM_pos : 0 < M := by
    by_contra hle
    have h1 : M * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hc.le
    linarith
  -- Every point `x ∈ sphere 0 r` is regular and has `‖fderiv ℝ v x‖ = c`.
  have hnorm_on_sphere : ∀ x ∈ sphere (0 : E) r, ‖fderiv ℝ v x‖ = c := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    have hx0 : x ≠ 0 := by rintro rfl; simp [hr.ne] at hx
    have hn_diff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x := differentiableAt_id.norm ℝ hx0
    have hfv : HasFDerivAt v (deriv g ‖x‖ • fderiv ℝ (fun y : E ↦ ‖y‖) x) x := by
      rw [hv_fun]
      exact (hx.symm ▸ hgd).hasDerivAt.comp_hasFDerivAt x hn_diff.hasFDerivAt
    rw [hfv.fderiv, hx, norm_smul, Real.norm_eq_abs, norm_fderiv_norm hn_diff, mul_one,
      abs_of_neg hdg_neg]
  have hfib_eq : {x : E | fderiv ℝ v x ≠ 0} ∩ v ⁻¹' {t} = sphere (0 : E) r := by
    rw [hlevel, inter_eq_right]
    intro x hx h0
    have := hnorm_on_sphere x hx
    rw [h0, norm_zero] at this
    exact hc.ne this
  have hH_sphere : (μHE[finrank ℝ E - 1]).real (sphere (0 : E) r) = P_v := by
    rw [measureReal_def, euclideanHausdorffMeasure_sphere 0 hr, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, hPv_eq, ← measureReal_def]
  refine ⟨hM_pos, ?_⟩
  rw [hfib_eq, setIntegral_congr_fun isClosed_sphere.measurableSet hnorm_on_sphere,
    setIntegral_const, smul_eq_mul, hH_sphere]
  have hdiv : P_v / M = c := by rw [← hMC, mul_div_cancel_left₀ c hM_pos.ne']
  rw [hdiv, ← hMC]
  ring

/-- **The $W^{1,2}$ Pólya–Szegő inequality.** For any compactly supported `K`-Lipschitz
function `u` on a finite-dimensional real inner product space of dimension `n ≥ 1`, the real-valued
Schwarz symmetric decreasing rearrangement `u*` of `max u 0` satisfies
`∫ x, ‖fderiv ℝ u* x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2`. -/
theorem integral_norm_fderiv_toReal_schwarzRearrangement_sq_le (hn : 1 ≤ finrank ℝ E)
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith K u) (huc : HasCompactSupport u) :
    ∫ x, ‖fderiv ℝ (fun z ↦ (schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (u y)) z).toReal) x‖ ^ 2 ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  set v : E → ℝ := fun x ↦ (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal
  have hvLip : LipschitzWith K v := lipschitzWith_toReal_schwarzRearrangement volume hu
  have hvc : HasCompactSupport v := hasCompactSupport_toReal_schwarzRearrangement volume
    (ne_top_of_le_ne_top huc.isCompact.measure_lt_top.ne
      (measure_mono fun y (hy : 0 < u y) ↦ subset_tsupport u hy.ne'))
  have hfin_sv (x : E) : schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ∞ :=
    schwarzRearrangement_ofReal_ne_top_of_continuous_hasCompactSupport hu.continuous huc x
  -- Apply real weighted coarea to both `u` and `v` on their regular sets.
  set R_u := {x : E | fderiv ℝ u x ≠ 0}
  set R_v := {x : E | fderiv ℝ v x ≠ 0}
  have hRu_m : MeasurableSet R_u :=
    (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ u)
  have hRv_m : MeasurableSet R_v :=
    (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ v)
  have hsurj_u (x : E) (hx : x ∈ R_u) : Surjective (fderiv ℝ u x) :=
    surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ) (f := (fderiv ℝ u x).toLinearMap)
      ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hx)
  have hsurj_v (x : E) (hx : x ∈ R_v) : Surjective (fderiv ℝ v x) :=
    surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ) (f := (fderiv ℝ v x).toLinearMap)
      ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hx)
  have hu_sq_int := integrable_norm_fderiv_sq_of_lipschitzWith_hasCompactSupport hu huc
  have hv_sq_int := integrable_norm_fderiv_sq_of_lipschitzWith_hasCompactSupport hvLip hvc
  have hu_coarea_int : IntegrableOn
      (fun x ↦ (fderiv ℝ u x).adjoint.normDet • ‖fderiv ℝ u x‖) R_u := by
    refine hu_sq_int.integrableOn.congr_fun (fun x _ ↦ ?_) hRu_m
    dsimp only
    rw [smul_eq_mul, ContinuousLinearMap.normDet_adjoint_eq_norm, sq]
  have hv_coarea_int : IntegrableOn
      (fun x ↦ (fderiv ℝ v x).adjoint.normDet • ‖fderiv ℝ v x‖) R_v := by
    refine hv_sq_int.integrableOn.congr_fun (fun x _ ↦ ?_) hRv_m
    dsimp only
    rw [smul_eq_mul, ContinuousLinearMap.normDet_adjoint_eq_norm, sq]
  have hcoarea_u := integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
    (f := u) hRu_m.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
    hsurj_u hu_coarea_int
  have hcoarea_v := integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
    (f := v) hRv_m.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
    hsurj_v hv_coarea_int
  have houter_u := integrable_setIntegral_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    (f := u) hRu_m.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
    hsurj_u hu_coarea_int
  have houter_v := integrable_setIntegral_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    (f := v) hRv_m.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
    hsurj_v hv_coarea_int
  have hfiber_u := ae_integrableOn_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    (f := u) hRu_m.nullMeasurableSet (fun _ hx ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hx)
    hsurj_u hu_coarea_int
  rw [finrank_self] at hcoarea_u hcoarea_v houter_u houter_v hfiber_u
  simp only [smul_eq_mul] at hcoarea_u hcoarea_v
  have hlhs_u : ∫ x, ‖fderiv ℝ u x‖ ^ 2 =
      ∫ t : ℝ, ∫ x in R_u ∩ u ⁻¹' {t}, ‖fderiv ℝ u x‖ ∂μHE[finrank ℝ E - 1] := by
    rw [← hcoarea_u, ← integral_indicator hRu_m]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ R_u
    · rw [indicator_of_mem hx, ContinuousLinearMap.normDet_adjoint_eq_norm, sq]
    · have h0 : fderiv ℝ u x = 0 := not_not.mp hx
      rw [indicator_of_notMem hx, h0, norm_zero, zero_pow two_ne_zero]
  have hlhs_v : ∫ x, ‖fderiv ℝ v x‖ ^ 2 =
      ∫ t : ℝ, ∫ x in R_v ∩ v ⁻¹' {t}, ‖fderiv ℝ v x‖ ∂μHE[finrank ℝ E - 1] := by
    rw [← hcoarea_v, ← integral_indicator hRv_m]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ R_v
    · rw [indicator_of_mem hx, ContinuousLinearMap.normDet_adjoint_eq_norm, sq]
    · have h0 : fderiv ℝ v x = 0 := not_not.mp hx
      rw [indicator_of_notMem hx, h0, norm_zero, zero_pow two_ne_zero]
  rw [hlhs_u, hlhs_v]
  refine integral_mono_ae houter_v houter_u ?_
  -- Gather all almost-everywhere level hypotheses on `t : ℝ`.
  have hfin_super : ∀ t : ℝ, 0 < t → volume {x : E | t < u x} ≠ ∞ := by
    intro t ht
    exact ((hu.continuous.integrable_of_hasCompactSupport huc).measure_gt_lt_top ht).ne
  have hμ_anti : AntitoneOn (fun s ↦ volume.real {x : E | s < u x}) (Ioi 0) :=
    fun s₁ hs₁ s₂ _ h12 ↦ measureReal_mono (fun x hx ↦ h12.trans_lt hx) (hfin_super s₁ hs₁)
  have hμ_diff := hμ_anti.neg.ae_differentiableWithinAt_of_mem
  have hrecip := ae_setLIntegral_inv_enorm_fderiv_le_ofReal_neg_deriv hfin_super
  have hcrit_u := hu.volume_image_setOf_fderiv_toReal_schwarzRearrangement_eq_zero volume
  have hperim_eq := ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure_regular_fiber hu huc
  have hperim_fin : ∀ᵐ t : ℝ, perimeter volume ⊤ {x | t < u x} < ∞ := by
    have hgrad_fin : (∫⁻ x : E, ‖fderiv ℝ u x‖ₑ) ≠ ∞ := by
      have hi := integrable_norm_fderiv_of_lipschitzWith_hasCompactSupport hu huc
      simpa [ofReal_norm] using hi.lintegral_lt_top.ne
    have h1 := (hu.locallyLipschitz.locallyLipschitzOn
      (s := (⊤ : Opens E))).lintegral_perimeter_eq_setLIntegral_enorm_fderiv (μ := volume)
    rw [Opens.coe_top, Measure.restrict_univ] at h1
    refine ae_lt_top' (measurable_perimeter_setOf_lt hu.continuous.aemeasurable).aemeasurable ?_
    exact h1.symm ▸ hgrad_fin
  have hcrit_ae : ∀ᵐ t : ℝ, t ∉ v '' {x | fderiv ℝ v x = 0} :=
    measure_eq_zero_iff_ae_notMem.mp hcrit_u
  filter_upwards [volume.ae_ne (0 : ℝ), hμ_diff, hrecip, hcrit_ae, hperim_eq, hperim_fin,
    hfiber_u] with t ht0 hμd hrec hreg hpeq hpfin hfu
  -- Negative levels are empty since `v ≥ 0`.
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have hempty : v ⁻¹' {t} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (htneg.trans_le ENNReal.toReal_nonneg).ne' hx
    rw [hempty, inter_empty, setIntegral_empty]
    exact setIntegral_nonneg (hRu_m.inter (hu.continuous.measurable (measurableSet_singleton t)))
      fun _ _ ↦ norm_nonneg _
  -- Empty levels of `v` are trivial.
  by_cases hne : (v ⁻¹' {t}).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, inter_empty, setIntegral_empty]
    exact setIntegral_nonneg (hRu_m.inter (hu.continuous.measurable (measurableSet_singleton t)))
      fun _ _ ↦ norm_nonneg _
  have hμd_at : DifferentiableAt ℝ (fun s ↦ volume.real {x : E | s < u x}) t := by
    simpa using ((hμd htpos).differentiableAt (Ioi_mem_nhds htpos)).neg
  obtain ⟨hM_pos, hv_fib_eq⟩ := regular_level_schwarzRearrangement_identity hn he₀ hu huc htpos
    hreg hμd_at hne
  rw [hv_fib_eq]
  -- Apply `ConvexOn.mul_map_div_le_integral_div` to `ν = (μHE[n - 1]).restrict (R_u ∩ u ⁻¹' {t})`.
  set ν : Measure E := (μHE[finrank ℝ E - 1] : Measure E).restrict (R_u ∩ u ⁻¹' {t})
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, ← hpeq]
    exact hpfin
  have hΦ_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ s ^ 2) := convexOn_pow 2
  have hΦ_mono : MonotoneOn (fun s : ℝ ↦ s ^ 2) (Ici (0 : ℝ)) :=
    fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab 2
  have hfib_m : MeasurableSet (R_u ∩ u ⁻¹' {t}) :=
    hRu_m.inter (hu.continuous.measurable (measurableSet_singleton t))
  have hg_pos : ∀ᵐ x ∂ν, 0 < ‖fderiv ℝ u x‖ := by
    filter_upwards [ae_restrict_mem hfib_m] with x hx
    exact norm_pos_iff.mpr hx.1
  set M : ℝ := -deriv (fun s ↦ volume.real {x : E | s < u x}) t
  have hrec_t := hrec htpos
  have hrec_lt_top : ∫⁻ x, ‖fderiv ℝ u x‖ₑ⁻¹ ∂ν < ∞ :=
    hrec_t.trans_lt ENNReal.ofReal_lt_top
  have hinv_meas : Measurable (fun x : E ↦ ‖fderiv ℝ u x‖ₑ⁻¹) :=
    (measurable_fderiv ℝ u).eNorm.inv
  have hinv_int : Integrable (fun x : E ↦ ‖fderiv ℝ u x‖⁻¹) ν := by
    refine (integrable_toReal_of_lintegral_ne_top hinv_meas.aemeasurable hrec_lt_top.ne).congr ?_
    filter_upwards [hg_pos] with x _
    simp [ENNReal.toReal_inv]
  have hinv_le : (∫ x, ‖fderiv ℝ u x‖⁻¹ ∂ν) ≤ M := by
    have heq : (∫ x, ‖fderiv ℝ u x‖⁻¹ ∂ν) = (∫⁻ x, ‖fderiv ℝ u x‖ₑ⁻¹ ∂ν).toReal := by
      rw [← integral_toReal hinv_meas.aemeasurable (ae_lt_top hinv_meas hrec_lt_top.ne)]
      refine integral_congr_ae ?_
      filter_upwards [hg_pos] with x _
      simp [ENNReal.toReal_inv]
    rw [heq, ← ENNReal.toReal_ofReal hM_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hrec_t
  have hPv_le_Pu : perimeter volume ⊤ {x | t < v x} ≤ perimeter volume ⊤ {x | t < u x} := by
    have hset : {x : E | t < v x} = {x : E | ENNReal.ofReal t <
        schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x} := by
      ext x
      exact (ENNReal.ofReal_lt_iff_lt_toReal htpos.le (hfin_sv x)).symm
    have hsrc : {x : E | ENNReal.ofReal t < ENNReal.ofReal (u x)} = {x : E | t < u x} := by
      ext x; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg htpos.le
    rw [hset]
    have hs : NullMeasurableSet {x : E | ENNReal.ofReal t < ENNReal.ofReal (u x)} volume :=
      (measurableSet_lt measurable_const hu.continuous.measurable.ennreal_ofReal).nullMeasurableSet
    simpa only [hsrc] using hs.perimeter_setOf_lt_schwarzRearrangement_le
  have hPν : (perimeter volume ⊤ {x | t < v x}).toReal ≤ ν.real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← hpeq]
    exact ENNReal.toReal_mono hpfin.ne hPv_le_Pu
  have hΦ_eq : (fun x : E ↦ ‖fderiv ℝ u x‖ ^ 2 / ‖fderiv ℝ u x‖) =ᵐ[ν]
      fun x : E ↦ ‖fderiv ℝ u x‖ := by
    filter_upwards [hg_pos] with x hx
    rw [sq, mul_div_cancel_right₀ _ hx.ne']
  have hΦi : Integrable (fun x : E ↦ ‖fderiv ℝ u x‖ ^ 2 / ‖fderiv ℝ u x‖) ν :=
    hfu.congr hΦ_eq.symm
  have hjensen := hΦ_conv.mul_map_div_le_integral_div hΦ_mono (by norm_num) hg_pos hinv_int hΦi
    ENNReal.toReal_nonneg hPν hinv_le
  exact hjensen.trans_eq (integral_congr_ae hΦ_eq)

/-- **Radial form of the $W^{1,2}$ Pólya–Szegő inequality.** For any compactly supported
`K`-Lipschitz function `u` on a finite-dimensional real inner product space of dimension `n ≥ 1`
and any unit vector `e₀`,
`|S^{n-1}| ∫_0^∞ (radialProfile e₀ u)'(r)^2 r^{n-1} dr ≤ ∫_E ‖Du(x)‖^2 dx`. -/
theorem roundSphereVolume_mul_integral_deriv_radialProfile_sq_le (hn : 1 ≤ finrank ℝ E)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith K u)
    (huc : HasCompactSupport u) :
    roundSphereVolume (finrank ℝ E - 1) *
        ∫ r in Ioi (0 : ℝ), deriv (radialProfile e₀ u) r ^ 2 * r ^ (finrank ℝ E - 1) ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  rw [← integral_norm_fderiv_toReal_schwarzRearrangement_sq_eq_roundSphereVolume_mul hn he₀ hu huc]
  exact integral_norm_fderiv_toReal_schwarzRearrangement_sq_le hn hu huc

end TauCeti
