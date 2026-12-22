module

public import PaperLib.Geometry.Convex.InnerParallel.LambdaConvexBody
public import PaperLib.Geometry.SpaceForm.RadialCalculus
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Geometry.SpaceForm.CutoffVariation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# General-$n$ and Planar Radial Formulas for Euclidean $\lambda$-Convex Lenses

This module derives the exact radial function, boundary Hausdorff measure, and volume formulas for
Euclidean $\lambda$-convex lenses in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), establishes
strict monotonicity of the lens area and volume functionals in the inradius, and proves the
closed-form planar ($n = 2$) trigonometric perimeter, inradius, area, and perimeter-realization
formulas.

## Main declarations

- `Convex.radialFun_euclideanLens_zero`, `Convex.volume_real_eq_integral_radialFun`,
  `Convex.euclideanHausdorffMeasure_frontier_isLambdaLens`, `Convex.volume_real_isLambdaLens`.
- `Convex.strictMonoOn_cutoffArea_zero_pi_div_two`,
  `Convex.strictMonoOn_cutoffVol_zero_pi_div_two`,
  `Convex.frontier_and_volume_eq_of_isLambdaLens_eq_inradius`,
  `Convex.frontier_and_volume_lt_of_isLambdaLens_lt_inradius`,
  `Convex.inradius_le_iff_frontier_le_of_isLambdaLens`,
  `Convex.inradius_le_iff_volume_real_le_of_isLambdaLens`.
- Planar ($n = 2$) closed-form trigonometric identities:
  `Convex.frontier_planar_isLambdaLens_eq`, `Convex.frontier_planar_isLambdaLens_mem_Ioc`,
  `Convex.inradius_planar_isLambdaLens_eq`, `Convex.volume_real_planar_isLambdaLens_eq`,
  `Convex.exists_planar_isLambdaLens_with_perimeter`.
- Non-vacuity witness on $\mathbb{R}^2$: `Convex.euclideanLens_finTwo_witness`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Convex

section RadialFormulas

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h] at h1

private def translateIso {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := IsometryEquiv.addLeft v

private lemma translateIso_apply {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    translateIso v x = v + x := rfl

private lemma isometryEquiv_image_frontier {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (K : Set E) : Φ '' frontier K = frontier (Φ '' K) :=
  Φ.toHomeomorph.image_frontier K

private lemma isometryEquiv_image_closedBall {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (z : E) (r : ℝ) : Φ '' Metric.closedBall z r = Metric.closedBall (Φ z) r := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩⟩
  · rw [← hxy, mem_closedBall, Φ.dist_eq]; exact mem_closedBall.mp hx
  · rw [mem_closedBall, ← Φ.dist_eq, Φ.apply_symm_apply]; exact mem_closedBall.mp hy

private lemma euclideanLens_translate {n : ℕ} (lam : ℝ) (o : EuclideanSpace ℝ (Fin n))
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    (translateIso o) '' euclideanLens lam 0 e r = euclideanLens lam o e r := by
  rw [euclideanLens_def, euclideanLens_def, image_inter (translateIso o).injective,
    isometryEquiv_image_closedBall, isometryEquiv_image_closedBall]
  simp [translateIso_apply, sub_eq_add_neg]

private lemma radialA_zero_eq (lam s : ℝ) : SpaceForm.radialA 0 lam s = 1 - lam * s := by
  simp [SpaceForm.radialA_def]

private lemma radialB_zero_eq (lam s : ℝ) : SpaceForm.radialB 0 lam s = lam := by
  simp [SpaceForm.radialB_def]

private lemma radialLen_zero_eq (lam s θ : ℝ) :
    SpaceForm.radialLen 0 lam s θ =
      (Real.sqrt (1 - (1 - lam * s) ^ 2 * Real.sin θ ^ 2) - (1 - lam * s) * Real.cos θ) / lam := by
  simp [SpaceForm.radialLen_def, SpaceForm.cosPhi_def, SpaceForm.radialA_def]

private lemma cosPhi_zero_eq (lam s θ : ℝ) :
    SpaceForm.cosPhi 0 lam s θ = Real.sqrt (1 - (1 - lam * s) ^ 2 * Real.sin θ ^ 2) := by
  simp [SpaceForm.cosPhi_def, SpaceForm.radialA_def]

private lemma areaDensity_zero_eq (n : ℕ) (lam s θ : ℝ) :
    SpaceForm.areaDensity n 0 lam s θ =
      SpaceForm.radialLen 0 lam s θ ^ (n - 1) / SpaceForm.cosPhi 0 lam s θ := by
  simp [SpaceForm.areaDensity_def]

private lemma volDensity_zero_eq {n : ℕ} (hn : 1 ≤ n) (lam s θ : ℝ) :
    SpaceForm.volDensity n 0 lam s θ = SpaceForm.radialLen 0 lam s θ ^ n / (n : ℝ) := by
  rw [SpaceForm.volDensity_def]
  simp only [TauCeti.curvatureSine_zero_left]
  rw [integral_pow]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
  rw [hsub, hcast, zero_pow (by omega : n ≠ 0), sub_zero]

private lemma admissibleRadius_zero {lam s : ℝ} (hs0 : 0 < s) (hs : s < 1 / lam) :
    SpaceForm.AdmissibleRadius 0 lam s :=
  (SpaceForm.admissibleRadius_iff 0 lam s).mpr ⟨hs0, fun _ ↦ by
    simpa [SpaceForm.lambdaBallRadius_def] using hs⟩

private lemma radialFun_shifted_ball_eq {n : ℕ} {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (q u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialFun (closedBall ((1 / lam - r) • (q : EuclideanSpace ℝ (Fin n))) (1 / lam))
        (u : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - (1 - lam * r) ^ 2 * Real.sin (Metric.sphericalDist u q) ^ 2) +
        (1 - lam * r) * ⟪(u : EuclideanSpace ℝ (Fin n)), (q : EuclideanSpace ℝ (Fin n))⟫) /
        lam := by
  let E := EuclideanSpace ℝ (Fin n)
  set R : ℝ := 1 / lam
  set d : ℝ := R - r
  have hd0 : 0 ≤ d := sub_nonneg.mpr hr
  set a : ℝ := 1 - lam * r
  have ha_eq : a = lam * d := by simp only [a, d, R]; field_simp [hlam.ne']
  have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
  have ha1 : a < 1 := by linarith [mul_pos hlam hr0]
  set c : ℝ := ⟪(u : E), (q : E)⟫
  set θ : ℝ := Metric.sphericalDist u q
  have hcos : Real.cos θ = c := Metric.cos_sphericalDist u q
  have hsin2 : Real.sin θ ^ 2 = 1 - c ^ 2 := by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ]
  have hrad_pos : 0 < 1 - a ^ 2 * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ), sq_nonneg a]
  set sroot : ℝ := Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) / lam
  have hsroot_pos : 0 < sroot := div_pos (Real.sqrt_pos.mpr hrad_pos) hlam
  set ρ : ℝ := (Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) + a * c) / lam
  have hρ_pos : 0 < ρ := by
    have hsq_gt : (a * c) ^ 2 < 1 - a ^ 2 * Real.sin θ ^ 2 := by rw [hsin2]; nlinarith [sq_nonneg a]
    have h1 : |a * c| < Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
    exact div_pos (by linarith [neg_abs_le (a * c)]) hlam
  have hquad : ∀ t : ℝ, ‖t • (u : E) - d • (q : E)‖ ^ 2 - R ^ 2 = (t - d * c) ^ 2 - sroot ^ 2 :=
    fun t ↦ by
      have hsroot_sq : sroot ^ 2 = (1 - a ^ 2 * Real.sin θ ^ 2) / lam ^ 2 := by
        dsimp only [sroot]; rw [div_pow, Real.sq_sqrt hrad_pos.le]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hd0,
        norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere q, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, sq_abs, hsroot_sq, hsin2, ha_eq]
      dsimp only [R]; field_simp [hlam.ne']; ring
  have hρ_eq : ρ = d * c + sroot := by
    dsimp only [ρ, sroot]; rw [ha_eq]; field_simp [hlam.ne']; ring
  have hset : {t : ℝ | 0 ≤ t ∧ t • (u : E) ∈ closedBall (d • (q : E)) R} = Icc 0 ρ := by
    ext t
    simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm]
    refine and_congr_right fun ht0 ↦ ?_
    have hiff : ‖t • (u : E) - d • (q : E)‖ ≤ R ↔ ‖t • (u : E) - d • (q : E)‖ ^ 2 - R ^ 2 ≤ 0 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg (t • (u : E) - d • (q : E)), one_div_pos.mpr hlam],
       fun h ↦ by nlinarith [norm_nonneg (t • (u : E) - d • (q : E)), one_div_pos.mpr hlam]⟩
    rw [hiff, hquad t, sub_nonpos]
    have hlow : -sroot ≤ t - d * c := by
      have hroot : d * c ≤ sroot := by
        dsimp only [sroot]
        rw [le_div_iff₀ hlam, mul_comm (d * c) lam, ← mul_assoc, ← ha_eq]
        have hsq : (a * c) ^ 2 ≤ 1 - a ^ 2 * Real.sin θ ^ 2 := by rw [hsin2]; nlinarith
        exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs (a * c)) ▸ Real.sqrt_le_sqrt hsq)
      linarith
    have hsq_iff : (t - d * c) ^ 2 ≤ sroot ^ 2 ↔ |t - d * c| ≤ sroot := by
      rw [sq_le_sq, abs_of_pos hsroot_pos]
    rw [hsq_iff, abs_le, hρ_eq]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hlow, by linarith⟩⟩
  rw [radialFun_def, hset, csSup_Icc hρ_pos.le]

/-- Exact radial function of the canonical Euclidean $\lambda$-convex lens centered at the origin:
$\rho_{L_\lambda(0, e, r)}(u) = \ell_{0, \lambda, r}(d_{\pm e}(u))$. -/
theorem radialFun_euclideanLens_zero {n : ℕ} {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 0 < r) (hr : r ≤ 1 / lam) (e u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialFun (euclideanLens lam 0 e r) (u : EuclideanSpace ℝ (Fin n)) =
      SpaceForm.radialLen 0 lam r (Metric.antipodalDist e u) := by
  let E := EuclideanSpace ℝ (Fin n)
  set R : ℝ := 1 / lam
  set d : ℝ := R - r
  set z₁ : E := d • (e : E)
  set z₂ : E := d • ((-e : sphere (0 : E) 1) : E)
  have hz₂_eq : z₂ = -z₁ := by simp [z₁, z₂]
  have hL_eq : euclideanLens lam 0 e r = closedBall z₁ R ∩ closedBall z₂ R := by
    simp [euclideanLens_def, z₁, hz₂_eq, d, R]
  have hstar1 : StarConvex ℝ (0 : E) (closedBall z₁ R) :=
    (convex_closedBall z₁ R).starConvex (by
      rw [mem_closedBall, dist_zero_left, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere e, mul_one]; linarith)
  have hstar2 : StarConvex ℝ (0 : E) (closedBall z₂ R) :=
    (convex_closedBall z₂ R).starConvex (by
      rw [mem_closedBall, dist_zero_left, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere (-e), mul_one]; linarith)
  rw [hL_eq, radialFun_inter (isCompact_closedBall z₁ R) hstar1
    (isCompact_closedBall z₂ R) hstar2 (ne_zero_of_sphere u),
    radialFun_shifted_ball_eq hlam hr0 hr e u,
    radialFun_shifted_ball_eq hlam hr0 hr (-e) u, radialLen_zero_eq]
  have hsin_neg : Real.sin (Metric.sphericalDist u (-e)) = Real.sin (Metric.sphericalDist u e) := by
    rw [Metric.sphericalDist_neg_right, Real.sin_pi_sub]
  have hcos_anti : Real.cos (Metric.antipodalDist e u) = |⟪(u : E), (e : E)⟫| := by
    rw [Metric.antipodalDist_eq_arccos_abs_inner]
    have habs : |⟪(u : E), (e : E)⟫| ≤ 1 := by
      simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere e] using
        abs_real_inner_le_norm (u : E) (e : E)
    exact Real.cos_arccos (by linarith [abs_nonneg ⟪(u : E), (e : E)⟫]) habs
  have hsin_anti : Real.sin (Metric.antipodalDist e u) ^ 2 =
      Real.sin (Metric.sphericalDist u e) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (Metric.antipodalDist e u)
    have h2 := Real.sin_sq_add_cos_sq (Metric.sphericalDist u e)
    rw [hcos_anti, sq_abs] at h1; rw [Metric.cos_sphericalDist] at h2; linarith
  have ha0 : 0 ≤ 1 - lam * r := by
    have := mul_le_mul_of_nonneg_left hr hlam.le
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  rw [hsin_neg, hsin_anti, hcos_anti, coe_neg_sphere, inner_neg_right,
    min_div_div_right hlam.le, min_add_add_left]
  congr 1
  rcases le_total 0 ⟪(u : E), (e : E)⟫ with h | h
  · rw [abs_of_nonneg h, min_eq_right (by nlinarith)]; ring
  · rw [abs_of_nonpos h, min_eq_left (by nlinarith)]; ring

/-- Exact radial volume formula for any compact convex body $K \subseteq \mathbb{R}^n$ ($n \ge 1$)
with $0 \in \mathrm{int}(K)$: `volume.real K = ∫ u, radialFun K u ^ n / n ∂volume.toSphere`. -/
theorem volume_real_eq_integral_radialFun {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    volume.real K =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        radialFun K (u : EuclideanSpace ℝ (Fin n)) ^ n / (n : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hstar : StarConvex ℝ (0 : E) K := hconv.starConvex (interior_subset h0)
  have hsb : IsStarBody K := isStarBody_of_isCompact_convex hK hconv h0
  have hvol_eq : volume K =
      ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal (radialFun K (u : E) ^ n / (n : ℝ))
        ∂(volume : Measure E).toSphere := by
    rw [← lintegral_indicator_one hK.isClosed.measurableSet,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (measurable_one.indicator hK.isClosed.measurableSet)]
    refine lintegral_congr fun u ↦ ?_
    rw [finrank_euclideanSpace_fin]
    have hslice : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * K.indicator (1 : E → ℝ≥0∞) (r • (u : E)) =
          (Iic (radialFun K (u : E))).indicator
            (fun t ↦ ENNReal.ofReal (t ^ (n - 1))) r := fun r hr ↦ by
      have hmem : r • (u : E) ∈ K ↔ r ≤ radialFun K (u : E) :=
        smul_mem_iff_le_radialFun hK hstar (interior_subset h0) (ne_zero_of_sphere u)
          (le_of_lt hr)
      by_cases hle : r ≤ radialFun K (u : E)
      · rw [indicator_of_mem (hmem.mpr hle), indicator_of_mem hle, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem (fun hm ↦ hle (hmem.mp hm)), indicator_of_notMem hle, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hslice,
      lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      TauCeti.lintegral_ofReal_pow_Ioo (n - 1) (radialFun_nonneg K _),
      Nat.sub_add_cancel hn]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [hcast]
  have hint : Integrable (fun u : sphere (0 : E) 1 ↦ radialFun K (u : E) ^ n / (n : ℝ))
      (volume : Measure E).toSphere :=
    ((hsb.continuous_radialFun.pow n).div_const (n : ℝ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ u : sphere (0 : E) 1, 0 ≤ radialFun K (u : E) ^ n / (n : ℝ) := fun u ↦
    div_nonneg (pow_nonneg (radialFun_nonneg K _) n) (Nat.cast_nonneg n)
  rw [measureReal_def, hvol_eq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma radialCos_eq_cosPhi_zero {lam r θ ρ : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (hρ_pos : 0 < ρ) (hρ_eq : ρ = SpaceForm.radialLen 0 lam r θ) :
    (lam ^ 2 * ρ ^ 2 + 1 - (1 - lam * r) ^ 2) / (2 * lam * ρ) = SpaceForm.cosPhi 0 lam r θ := by
  set a := 1 - lam * r
  set p := SpaceForm.cosPhi 0 lam r θ
  have hℓ : ρ = (p - a * Real.cos θ) / lam := by
    dsimp only [p, a]; rw [hρ_eq, radialLen_zero_eq, cosPhi_zero_eq]
  have hp_sq : p ^ 2 = 1 - a ^ 2 * Real.sin θ ^ 2 := by
    dsimp only [p, a]; rw [cosPhi_zero_eq, Real.sq_sqrt]
    have ha0 : 0 ≤ 1 - lam * r := by
      have := mul_le_mul_of_nonneg_left hr hlam.le
      rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have ha1 : 1 - lam * r < 1 := by linarith [mul_pos hlam hr0]
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  rw [div_eq_iff (by positivity : 2 * lam * ρ ≠ 0), hℓ]
  field_simp [hlam.ne']
  linear_combination (a ^ 2 * Real.sin_sq_add_cos_sq θ) - hp_sq

private lemma radialCosAngle_euclideanLens_zero {n : ℕ} {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 0 < r) (hr : r ≤ 1 / lam) (e u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hd : DifferentiableAt ℝ (radialExt (euclideanLens lam 0 e r))
      (u : EuclideanSpace ℝ (Fin n))) :
    radialCosAngle (euclideanLens lam 0 e r) u =
      SpaceForm.cosPhi 0 lam r (Metric.antipodalDist e u) := by
  let E := EuclideanSpace ℝ (Fin n)
  set L := euclideanLens lam 0 e r
  have hL := isLambdaLens_euclideanLens hlam hr0 hr 0 e
  have h0_int : (0 : E) ∈ interior L :=
    interior_mono (closedBall_subset_euclideanLens hr 0 e)
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr0))
  set R : ℝ := 1 / lam
  set d : ℝ := R - r
  have hd0 : 0 ≤ d := sub_nonneg.mpr hr
  set z₁ : E := d • (e : E)
  set z₂ : E := -(d • (e : E))
  have hL_eq : L = closedBall z₁ R ∩ closedBall z₂ R := by
    rw [show L = euclideanLens lam 0 e r from rfl, euclideanLens_def, zero_add, zero_sub]
  set x := radialBoundaryMap L u
  set ρ := radialFun L (u : E)
  have hx_fr : x ∈ frontier L := by
    rw [← range_radialBoundaryMap hL.1.1 hL.1.2.1 h0_int]; exact mem_range_self u
  have hx_eq_len : ρ = SpaceForm.radialLen 0 lam r (Metric.antipodalDist e u) :=
    radialFun_euclideanLens_zero hlam hr0 hr e u
  have hρ_pos : 0 < ρ := radialFun_pos_of_zero_mem_interior hL.1.1 h0_int (ne_zero_of_sphere u)
  have hx_on : x ∈ sphere z₁ R ∨ x ∈ sphere z₂ R := by
    have hxL : x ∈ closedBall z₁ R ∩ closedBall z₂ R :=
      hL_eq ▸ frontier_subset_iff_isClosed.mpr hL.1.1.isClosed hx_fr
    by_contra hnot; push Not at hnot
    have hR : 0 < R := one_div_pos.mpr hlam
    refine hx_fr.2 ?_
    rw [hL_eq, interior_inter, interior_closedBall z₁ hR.ne', interior_closedBall z₂ hR.ne']
    exact ⟨lt_of_le_of_ne hxL.1 (by simpa [mem_sphere] using hnot.1),
      lt_of_le_of_ne hxL.2 (by simpa [mem_sphere] using hnot.2)⟩
  have hcos_formula : ∀ z : E, L ⊆ closedBall z R → x ∈ sphere z R → ‖z‖ = d →
      radialCosAngle L u = (lam ^ 2 * ρ ^ 2 + 1 - (1 - lam * r) ^ 2) / (2 * lam * ρ) := by
    intro z hLz hxz hzn
    have hxz_norm : ‖x - z‖ = R := by rw [mem_sphere, dist_eq_norm] at hxz; exact hxz
    set ν : E := lam • (x - z)
    have hν : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, hxz_norm, mul_one_div_cancel hlam.ne']
    have hsupp : ∀ y ∈ L, ⟪y - x, ν⟫ ≤ 0 := fun y hy ↦ by
      have hyz : ‖y - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hLz hy
      have hin : ⟪y - z, x - z⟫ ≤ R ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          rw [hxz_norm, sq]; exact mul_le_mul_of_nonneg_right hyz (by positivity))
      rw [show y - x = (y - z) - (x - z) by abel, inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq, hxz_norm]
      exact mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hin)
    have hcos := radialCosAngle_eq_inner_of_support hL.1.1 h0_int hd hν hsupp
    have hz_sq : ‖z‖ ^ 2 = ρ ^ 2 - 2 * ρ * (⟪(u : E), ν⟫ / lam) + R ^ 2 := by
      have huxz : ⟪x, x - z⟫ = ρ * (⟪(u : E), ν⟫ / lam) := by
        have hν_eq : x - z = lam⁻¹ • ν := by simp [ν, inv_smul_smul₀ hlam.ne']
        rw [hν_eq]; change ⟪ρ • (u : E), lam⁻¹ • ν⟫ = _
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      conv_lhs => rw [show z = x - (x - z) by abel]
      rw [norm_sub_sq_real, norm_radialBoundaryMap, hxz_norm, huxz]; ring
    rw [hzn] at hz_sq
    rw [hcos, eq_div_iff (by positivity : 2 * lam * ρ ≠ 0)]
    have h1 : lam ^ 2 * d ^ 2 = (1 - lam * r) ^ 2 := by dsimp only [d, R]; field_simp [hlam.ne']
    have h2 : lam ^ 2 * (ρ ^ 2 - 2 * ρ * (⟪(u : E), ν⟫ / lam) + R ^ 2) =
        lam ^ 2 * ρ ^ 2 - 2 * lam * ρ * ⟪(u : E), ν⟫ + 1 := by dsimp only [R]; field_simp [hlam.ne']
    have h3 := congrArg (lam ^ 2 * ·) hz_sq
    rw [h1, h2] at h3; linarith
  have hcos_eq : radialCosAngle L u =
      (lam ^ 2 * ρ ^ 2 + 1 - (1 - lam * r) ^ 2) / (2 * lam * ρ) := by
    rcases hx_on with h1 | h2
    · exact hcos_formula z₁ (hL_eq ▸ inter_subset_left) h1 (by
        simp [z₁, norm_smul, Real.norm_of_nonneg hd0, norm_eq_of_mem_sphere e])
    · exact hcos_formula z₂ (hL_eq ▸ inter_subset_right) h2 (by
        simp [z₂, norm_smul, Real.norm_of_nonneg hd0, norm_eq_of_mem_sphere e])
  exact hcos_eq.trans (radialCos_eq_cosPhi_zero hlam hr0 hr hρ_pos hx_eq_len)

private lemma areaDensity_zero_strictMono_theta {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ}
    (hlam : 0 < lam) (hr0 : 0 < r) (hr : r < 1 / lam) :
    StrictMonoOn (SpaceForm.areaDensity n 0 lam r) (Icc 0 (Real.pi / 2)) := by
  have hadm := admissibleRadius_zero hr0 hr
  have hb : 0 < SpaceForm.radialB 0 lam r := by simpa [radialB_zero_eq] using hlam
  have htm : SpaceForm.thetaMax 0 lam r = Real.pi / 2 := SpaceForm.thetaMax_of_radialB_nonneg hb.le
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (fun θ hθ ↦ (SpaceForm.hasDerivAt_areaDensity_theta hn hlam hadm hθ.1
      (by rw [htm]; exact hθ.2) (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt)
    fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      exact SpaceForm.deriv_areaDensity_pos hn hlam hadm hθ.1 (by rw [htm]; exact hθ.2.le)
        (fun h ↦ absurd h hb.not_ge)

/-- Exact surface area formula for any Euclidean $\lambda$-convex lens $L \subseteq \mathbb{R}^n$
($n \ge 2$, $\lambda > 0$):
$(\mu_{\mathrm{HE}}^{n-1}(\partial L)).\mathrm{toReal} =
  \mathrm{cutoffArea}(n, 0, \lambda, r(L), \pi / 2)$. -/
theorem euclideanHausdorffMeasure_frontier_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L) :
    (μHE[n - 1] (frontier L)).toReal =
      SpaceForm.cutoffArea n 0 lam (SpaceForm.inradius L) (Real.pi / 2) := by
  obtain ⟨hr0, hr, o, e, hEq⟩ := exists_euclideanLens_of_isLambdaLens (by omega) hlam hL
  set r := SpaceForm.inradius L
  rw [hEq, ← euclideanLens_translate lam o e r, ← isometryEquiv_image_frontier (translateIso o),
    (translateIso o).isometry.euclideanHausdorffMeasure_image]
  set L₀ := euclideanLens lam 0 e r
  have hL₀ := isLambdaLens_euclideanLens hlam hr0 hr 0 e
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior L₀ :=
    interior_mono (closedBall_subset_euclideanLens hr 0 e)
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr0))
  rw [euclideanHausdorffMeasure_frontier_eq_integral_radial hn hL₀.1.1 hL₀.1.2.1 h0_int]
  have hae : ∀ᵐ (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      radialFun L₀ (u : EuclideanSpace ℝ (Fin n)) ^ (n - 1) / radialCosAngle L₀ u =
        SpaceForm.areaDensity n 0 lam r (Metric.antipodalDist e u) := by
    filter_upwards [ae_differentiableAt_radialExt hL₀.1.1 hL₀.1.2.1 h0_int] with u hd
    rw [areaDensity_zero_eq, radialFun_euclideanLens_zero hlam hr0 hr e u,
      radialCosAngle_euclideanLens_zero hlam hr0 hr e u hd]
  rw [integral_congr_ae hae]
  have hmono : MonotoneOn (SpaceForm.areaDensity n 0 lam r) (Icc 0 (Real.pi / 2)) := by
    rcases hr.lt_or_eq with hrlt | hr_eq
    · exact (areaDensity_zero_strictMono_theta hn hlam hr0 hrlt).monotoneOn
    · have hconst : ∀ θ, SpaceForm.areaDensity n 0 lam r θ = (1 / lam) ^ (n - 1) := fun θ ↦ by
        rw [hr_eq, areaDensity_zero_eq, radialLen_zero_eq, cosPhi_zero_eq,
          mul_one_div_cancel hlam.ne']
        simp
      intro a _ b _ _; rw [hconst a, hconst b]
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  rw [Metric.integral_antipodalDist_eq hfin e hmono, finrank_euclideanSpace_fin,
    SpaceForm.cutoffArea_pi_div_two]

/-- Exact volume formula for any Euclidean $\lambda$-convex lens $L \subseteq \mathbb{R}^n$
($n \ge 2$, $\lambda > 0$): `volume.real L = SpaceForm.cutoffVol n 0 lam (inradius L) (π / 2)`. -/
theorem volume_real_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L) :
    volume.real L = SpaceForm.cutoffVol n 0 lam (SpaceForm.inradius L) (Real.pi / 2) := by
  obtain ⟨hr0, hr, o, e, hEq⟩ := exists_euclideanLens_of_isLambdaLens (by omega) hlam hL
  set r := SpaceForm.inradius L
  have hvol_trans : volume.real ((translateIso o) '' euclideanLens lam 0 e r) =
      volume.real (euclideanLens lam 0 e r) := by
    simp only [measureReal_def, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      (translateIso o).isometry.euclideanHausdorffMeasure_image]
  rw [hEq, ← euclideanLens_translate lam o e r, hvol_trans]
  set L₀ := euclideanLens lam 0 e r
  have hL₀ := isLambdaLens_euclideanLens hlam hr0 hr 0 e
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior L₀ :=
    interior_mono (closedBall_subset_euclideanLens hr 0 e)
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr0))
  rw [volume_real_eq_integral_radialFun (by omega) hL₀.1.1 hL₀.1.2.1 h0_int]
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      radialFun L₀ (u : EuclideanSpace ℝ (Fin n)) ^ n / (n : ℝ)) =
      fun u ↦ SpaceForm.volDensity n 0 lam r (Metric.antipodalDist e u) := funext fun u ↦ by
    rw [volDensity_zero_eq (by omega), radialFun_euclideanLens_zero hlam hr0 hr e u]
  rw [hfun]
  have hmono : MonotoneOn (SpaceForm.volDensity n 0 lam r) (Icc 0 (Real.pi / 2)) := by
    rcases hr.lt_or_eq with hrlt | hr_eq
    · have hadm := admissibleRadius_zero hr0 hrlt
      have hb : 0 < SpaceForm.radialB 0 lam r := by simpa [radialB_zero_eq] using hlam
      have hstrict := SpaceForm.radialLen_strictMono_theta hlam hadm hb
      intro a ha b hb' hab
      rw [volDensity_zero_eq (by omega), volDensity_zero_eq (by omega)]
      have hℓ0 : 0 ≤ SpaceForm.radialLen 0 lam r a :=
        (SpaceForm.radialLen_pos hlam hadm ha.1
          (by rw [SpaceForm.thetaMax_of_radialB_nonneg hb.le]; exact ha.2)
          (fun h ↦ absurd h hb.not_ge)).le
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hℓ0 (hstrict.monotoneOn ha hb' hab) n) (Nat.cast_nonneg n)
    · have hconst : ∀ θ, SpaceForm.volDensity n 0 lam r θ = (1 / lam) ^ n / (n : ℝ) := fun θ ↦ by
        rw [hr_eq, volDensity_zero_eq (by omega), radialLen_zero_eq,
          mul_one_div_cancel hlam.ne']
        simp
      intro a _ b _ _; rw [hconst a, hconst b]
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  rw [Metric.integral_antipodalDist_eq hfin e hmono, finrank_euclideanSpace_fin,
    SpaceForm.cutoffVol_def, intervalIntegral.integral_same, mul_zero, add_zero]

private lemma areaDensity_zero_mono_s {n : ℕ} (hn : 2 ≤ n) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    MonotoneOn (fun s ↦ SpaceForm.areaDensity n 0 lam s θ) (Ioc 0 (1 / lam)) ∧
      (θ < Real.pi / 2 →
        StrictMonoOn (fun s ↦ SpaceForm.areaDensity n 0 lam s θ) (Ioc 0 (1 / lam))) := by
  have hrad_pos : ∀ s ∈ Ioc 0 (1 / lam), 0 < 1 - (1 - lam * s) ^ 2 * Real.sin θ ^ 2 := fun s hs ↦ by
    have h1 : 0 ≤ 1 - lam * s := by
      have := mul_le_mul_of_nonneg_left hs.2 hlam.le
      rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have h2 : 1 - lam * s < 1 := by linarith [mul_pos hlam hs.1]
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  have hcont : ContinuousOn (fun s ↦ SpaceForm.areaDensity n 0 lam s θ) (Ioc 0 (1 / lam)) := by
    have hlen : ContinuousOn (fun s ↦ SpaceForm.radialLen 0 lam s θ) (Ioc 0 (1 / lam)) := by
      refine Continuous.continuousOn ?_; simp_rw [radialLen_zero_eq]; fun_prop
    have hphi : ContinuousOn (fun s ↦ SpaceForm.cosPhi 0 lam s θ) (Ioc 0 (1 / lam)) := by
      refine Continuous.continuousOn ?_; simp_rw [cosPhi_zero_eq]; fun_prop
    simp_rw [areaDensity_zero_eq]
    exact (hlen.pow _).div hphi fun s hs ↦ by
      rw [cosPhi_zero_eq]; exact (Real.sqrt_pos.mpr (hrad_pos s hs)).ne'
  have hderiv : ∀ s ∈ Ioo 0 (1 / lam),
      DifferentiableAt ℝ (fun s' ↦ SpaceForm.areaDensity n 0 lam s' θ) s ∧
        0 ≤ deriv (fun s' ↦ SpaceForm.areaDensity n 0 lam s' θ) s ∧
        (θ < Real.pi / 2 → 0 < deriv (fun s' ↦ SpaceForm.areaDensity n 0 lam s' θ) s) := by
    intro s hs
    have hadm := admissibleRadius_zero hs.1 hs.2
    have hb : 0 < SpaceForm.radialB 0 lam s := by simpa [radialB_zero_eq] using hlam
    have htm : SpaceForm.thetaMax 0 lam s = Real.pi / 2 :=
      SpaceForm.thetaMax_of_radialB_nonneg hb.le
    have hθle : θ ≤ SpaceForm.thetaMax 0 lam s := by rw [htm]; exact hθ
    have hθlt : SpaceForm.radialB 0 lam s ≤ 0 → θ < SpaceForm.thetaMax 0 lam s :=
      fun h ↦ absurd h hb.not_ge
    have hAs := SpaceForm.hasDerivAt_areaDensity_s hn hlam hadm hθ0 hθle hθlt
    have h1 := SpaceForm.radialLen_identity_one hlam hadm hθ0 hθle hθlt
    have hp_pos := SpaceForm.cosPhi_pos hlam hadm hθ0 hθle
    have hℓ_pos := SpaceForm.radialLen_pos hlam hadm hθ0 hθle hθlt
    have ha_pos : 0 < 1 - lam * s := by
      have := mul_lt_mul_of_pos_left hs.2 hlam; rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
    simp only [TauCeti.curvatureCosine_zero_left, TauCeti.curvatureSine_zero_left, one_mul,
      one_pow, mul_one, radialA_zero_eq, radialB_zero_eq] at hAs h1
    have hn2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hterm2_factor : 0 ≤ ((n : ℝ) - 1) - lam * SpaceForm.radialLen 0 lam s θ /
        SpaceForm.cosPhi 0 lam s θ := by
      have : lam * SpaceForm.radialLen 0 lam s θ / SpaceForm.cosPhi 0 lam s θ ≤ 1 :=
        (div_le_one hp_pos).mpr (by nlinarith)
      linarith
    have hterm2_nn : 0 ≤ (1 - lam * s) * SpaceForm.radialLen 0 lam s θ ^ (n - 2) *
        Real.sin θ ^ 2 / SpaceForm.cosPhi 0 lam s θ ^ 2 *
        (((n : ℝ) - 1) - lam * SpaceForm.radialLen 0 lam s θ / SpaceForm.cosPhi 0 lam s θ) := by
      positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hterm1_nn : 0 ≤ ((n : ℝ) - 1) * SpaceForm.radialLen 0 lam s θ ^ (n - 2) /
        SpaceForm.cosPhi 0 lam s θ * Real.cos θ := by positivity
    refine ⟨hAs.differentiableAt, by rw [hAs.deriv]; linarith, fun hθ_lt ↦ ?_⟩
    rw [hAs.deriv]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    have hterm1_pos : 0 < ((n : ℝ) - 1) * SpaceForm.radialLen 0 lam s θ ^ (n - 2) /
        SpaceForm.cosPhi 0 lam s θ * Real.cos θ := by positivity
    linarith
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / lam)) hcont
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact (hderiv s hs).1.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact (hderiv s hs).2.1),
    fun hθ_lt ↦ strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / lam)) hcont
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact (hderiv s hs).2.2 hθ_lt)⟩

private lemma volDensity_zero_mono_s {n : ℕ} (hn : 2 ≤ n) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    MonotoneOn (fun s ↦ SpaceForm.volDensity n 0 lam s θ) (Ioc 0 (1 / lam)) ∧
      (θ < Real.pi / 2 →
        StrictMonoOn (fun s ↦ SpaceForm.volDensity n 0 lam s θ) (Ioc 0 (1 / lam))) := by
  have hcont : ContinuousOn (fun s ↦ SpaceForm.volDensity n 0 lam s θ) (Ioc 0 (1 / lam)) := by
    have hlen : ContinuousOn (fun s ↦ SpaceForm.radialLen 0 lam s θ) (Ioc 0 (1 / lam)) := by
      refine Continuous.continuousOn ?_; simp_rw [radialLen_zero_eq]; fun_prop
    simp_rw [volDensity_zero_eq (by omega : 1 ≤ n)]
    exact (hlen.pow n).div_const (n : ℝ)
  have hderiv : ∀ s ∈ Ioo 0 (1 / lam),
      DifferentiableAt ℝ (fun s' ↦ SpaceForm.volDensity n 0 lam s' θ) s ∧
        0 ≤ deriv (fun s' ↦ SpaceForm.volDensity n 0 lam s' θ) s ∧
        (θ < Real.pi / 2 → 0 < deriv (fun s' ↦ SpaceForm.volDensity n 0 lam s' θ) s) := by
    intro s hs
    have hadm := admissibleRadius_zero hs.1 hs.2
    have hb : 0 < SpaceForm.radialB 0 lam s := by simpa [radialB_zero_eq] using hlam
    have htm : SpaceForm.thetaMax 0 lam s = Real.pi / 2 :=
      SpaceForm.thetaMax_of_radialB_nonneg hb.le
    have hθle : θ ≤ SpaceForm.thetaMax 0 lam s := by rw [htm]; exact hθ
    have hθlt : SpaceForm.radialB 0 lam s ≤ 0 → θ < SpaceForm.thetaMax 0 lam s :=
      fun h ↦ absurd h hb.not_ge
    have hVs := SpaceForm.hasDerivAt_volDensity_s (n := n) hlam hadm hθ0 hθle hθlt
    have hp_pos := SpaceForm.cosPhi_pos hlam hadm hθ0 hθle
    have hℓ_pos := SpaceForm.radialLen_pos hlam hadm hθ0 hθle hθlt
    have ha_pos : 0 < 1 - lam * s := by
      have := mul_lt_mul_of_pos_left hs.2 hlam; rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
    simp only [TauCeti.curvatureCosine_zero_left, TauCeti.curvatureSine_zero_left, mul_one,
      radialA_zero_eq] at hVs
    refine ⟨hVs.differentiableAt, by rw [hVs.deriv]; positivity, fun hθ_lt ↦ ?_⟩
    rw [hVs.deriv]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    positivity
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / lam)) hcont
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact (hderiv s hs).1.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact (hderiv s hs).2.1),
    fun hθ_lt ↦ strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / lam)) hcont
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact (hderiv s hs).2.2 hθ_lt)⟩

/-- Strict monotonicity of the Euclidean lens surface area functional
`s ↦ SpaceForm.cutoffArea n 0 lam s (π / 2)` on `(0, 1 / lam]` for $n \ge 2$ and $\lambda > 0$. -/
theorem strictMonoOn_cutoffArea_zero_pi_div_two {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun s ↦ SpaceForm.cutoffArea n 0 lam s (Real.pi / 2)) (Ioc 0 (1 / lam)) := by
  intro s₁ hs₁ s₂ hs₂ hs_lt
  dsimp only
  rw [SpaceForm.cutoffArea_pi_div_two, SpaceForm.cutoffArea_pi_div_two]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos two_pos (TauCeti.roundSphereVolume_pos (n - 2)))
  have hcont_integrand : ∀ s ∈ Ioc 0 (1 / lam),
      ContinuousOn (fun θ ↦ SpaceForm.areaDensity n 0 lam s θ * Real.sin θ ^ (n - 2))
        (Icc 0 (Real.pi / 2)) := fun s hs ↦ by
    have hrad_pos : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        0 < 1 - (1 - lam * s) ^ 2 * Real.sin θ ^ 2 := fun θ _ ↦ by
      have h1 : 0 ≤ 1 - lam * s := by
        have := mul_le_mul_of_nonneg_left hs.2 hlam.le
        rw [mul_one_div_cancel hlam.ne'] at this; linarith
      have h2 : 1 - lam * s < 1 := by linarith [mul_pos hlam hs.1]
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
    have hlen : ContinuousOn (fun θ ↦ SpaceForm.radialLen 0 lam s θ) (Icc 0 (Real.pi / 2)) := by
      refine Continuous.continuousOn ?_; simp_rw [radialLen_zero_eq]; fun_prop
    have hphi : ContinuousOn (fun θ ↦ SpaceForm.cosPhi 0 lam s θ) (Icc 0 (Real.pi / 2)) := by
      refine Continuous.continuousOn ?_; simp_rw [cosPhi_zero_eq]; fun_prop
    simp_rw [areaDensity_zero_eq]
    exact ((hlen.pow _).div hphi fun θ hθ ↦ by
      rw [cosPhi_zero_eq]; exact (Real.sqrt_pos.mpr (hrad_pos θ hθ)).ne').mul
      (Real.continuous_sin.pow _).continuousOn
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity : (0 : ℝ) < Real.pi / 2) (hcont_integrand s₁ hs₁) (hcont_integrand s₂ hs₂)
    (fun θ hθ ↦ mul_le_mul_of_nonneg_right
      ((areaDensity_zero_mono_s hn hlam hθ.1.le hθ.2).1 hs₁ hs₂ hs_lt.le)
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩) _))
    ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  exact mul_lt_mul_of_pos_right
    ((areaDensity_zero_mono_s hn hlam (by positivity) (by linarith [Real.pi_pos])).2
      (by linarith [Real.pi_pos]) hs₁ hs₂ hs_lt)
    (pow_pos hsin_pos _)

/-- Strict monotonicity of the Euclidean lens volume functional
`s ↦ SpaceForm.cutoffVol n 0 lam s (π / 2)` on `(0, 1 / lam]` for $n \ge 2$ and $\lambda > 0$. -/
theorem strictMonoOn_cutoffVol_zero_pi_div_two {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun s ↦ SpaceForm.cutoffVol n 0 lam s (Real.pi / 2)) (Ioc 0 (1 / lam)) := by
  intro s₁ hs₁ s₂ hs₂ hs_lt
  dsimp only
  rw [SpaceForm.cutoffVol_def, SpaceForm.cutoffVol_def, intervalIntegral.integral_same,
    mul_zero, add_zero, mul_zero, add_zero]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos two_pos (TauCeti.roundSphereVolume_pos (n - 2)))
  have hcont_integrand : ∀ s : ℝ,
      ContinuousOn (fun θ ↦ SpaceForm.volDensity n 0 lam s θ * Real.sin θ ^ (n - 2))
        (Icc 0 (Real.pi / 2)) := fun s ↦ by
    refine Continuous.continuousOn ?_
    simp_rw [volDensity_zero_eq (by omega : 1 ≤ n), radialLen_zero_eq]; fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity : (0 : ℝ) < Real.pi / 2) (hcont_integrand s₁) (hcont_integrand s₂)
    (fun θ hθ ↦ mul_le_mul_of_nonneg_right
      ((volDensity_zero_mono_s hn hlam hθ.1.le hθ.2).1 hs₁ hs₂ hs_lt.le)
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩) _))
    ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  exact mul_lt_mul_of_pos_right
    ((volDensity_zero_mono_s hn hlam (by positivity) (by linarith [Real.pi_pos])).2
      (by linarith [Real.pi_pos]) hs₁ hs₂ hs_lt)
    (pow_pos hsin_pos _)

/-- Two Euclidean $\lambda$-convex lenses in $\mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$) with equal
inradii have equal boundary surface area and equal volume. -/
theorem frontier_and_volume_eq_of_isLambdaLens_eq_inradius {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L₁ L₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hL₁ : IsLambdaLens lam L₁) (hL₂ : IsLambdaLens lam L₂)
    (hinr : SpaceForm.inradius L₁ = SpaceForm.inradius L₂) :
    (μHE[n - 1] (frontier L₁)).toReal = (μHE[n - 1] (frontier L₂)).toReal ∧
      volume.real L₁ = volume.real L₂ :=
  ⟨by rw [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₁,
        euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₂, hinr],
   by rw [volume_real_isLambdaLens hn hlam hL₁, volume_real_isLambdaLens hn hlam hL₂, hinr]⟩

/-- Strict monotonicity of boundary surface area and volume in the inradius among Euclidean
$\lambda$-convex lenses in $\mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$). -/
theorem frontier_and_volume_lt_of_isLambdaLens_lt_inradius {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L₁ L₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hL₁ : IsLambdaLens lam L₁) (hL₂ : IsLambdaLens lam L₂)
    (hlt : SpaceForm.inradius L₁ < SpaceForm.inradius L₂) :
    (μHE[n - 1] (frontier L₁)).toReal < (μHE[n - 1] (frontier L₂)).toReal ∧
      volume.real L₁ < volume.real L₂ := by
  have hm₁ : SpaceForm.inradius L₁ ∈ Ioc 0 (1 / lam) :=
    ⟨inradius_pos_of_isLambdaConvexBody (by omega) hL₁.1,
      inradius_le_one_div_of_isLambdaConvexBody hn hlam hL₁.1⟩
  have hm₂ : SpaceForm.inradius L₂ ∈ Ioc 0 (1 / lam) :=
    ⟨inradius_pos_of_isLambdaConvexBody (by omega) hL₂.1,
      inradius_le_one_div_of_isLambdaConvexBody hn hlam hL₂.1⟩
  refine ⟨?_, ?_⟩
  · rw [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₁,
      euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₂]
    exact strictMonoOn_cutoffArea_zero_pi_div_two hn hlam hm₁ hm₂ hlt
  · rw [volume_real_isLambdaLens hn hlam hL₁, volume_real_isLambdaLens hn hlam hL₂]
    exact strictMonoOn_cutoffVol_zero_pi_div_two hn hlam hm₁ hm₂ hlt

/-- For Euclidean $\lambda$-convex lenses $L_1, L_2 \subseteq \mathbb{R}^n$ ($n \ge 2$,
$\lambda > 0$), $r(L_1) \le r(L_2)$ if and only if
$(\mu_{\mathrm{HE}}^{n-1}(\partial L_1)).\mathrm{toReal} \le
  (\mu_{\mathrm{HE}}^{n-1}(\partial L_2)).\mathrm{toReal}$. -/
theorem inradius_le_iff_frontier_le_of_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L₁ L₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hL₁ : IsLambdaLens lam L₁) (hL₂ : IsLambdaLens lam L₂) :
    SpaceForm.inradius L₁ ≤ SpaceForm.inradius L₂ ↔
      (μHE[n - 1] (frontier L₁)).toReal ≤ (μHE[n - 1] (frontier L₂)).toReal := by
  rw [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₁,
    euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₂]
  exact ((strictMonoOn_cutoffArea_zero_pi_div_two hn hlam).le_iff_le
    ⟨inradius_pos_of_isLambdaConvexBody (by omega) hL₁.1,
      inradius_le_one_div_of_isLambdaConvexBody hn hlam hL₁.1⟩
    ⟨inradius_pos_of_isLambdaConvexBody (by omega) hL₂.1,
      inradius_le_one_div_of_isLambdaConvexBody hn hlam hL₂.1⟩).symm

/-- For Euclidean $\lambda$-convex lenses $L_1, L_2 \subseteq \mathbb{R}^n$ ($n \ge 2$,
$\lambda > 0$), $r(L_1) \le r(L_2)$ if and only if
$\mathrm{vol}_n(L_1) \le \mathrm{vol}_n(L_2)$. -/
theorem inradius_le_iff_volume_real_le_of_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L₁ L₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hL₁ : IsLambdaLens lam L₁) (hL₂ : IsLambdaLens lam L₂) :
    SpaceForm.inradius L₁ ≤ SpaceForm.inradius L₂ ↔ volume.real L₁ ≤ volume.real L₂ := by
  rw [volume_real_isLambdaLens hn hlam hL₁, volume_real_isLambdaLens hn hlam hL₂]
  exact ((strictMonoOn_cutoffVol_zero_pi_div_two hn hlam).le_iff_le
    ⟨inradius_pos_of_isLambdaConvexBody (by omega) hL₁.1,
      inradius_le_one_div_of_isLambdaConvexBody hn hlam hL₁.1⟩
    ⟨inradius_pos_of_isLambdaConvexBody (by omega) hL₂.1,
      inradius_le_one_div_of_isLambdaConvexBody hn hlam hL₂.1⟩).symm

end RadialFormulas

/-! ### Section 2: Planar ($n = 2$) closed-form trigonometric identities -/

section PlanarLens

private lemma roundSphereVolume_zero_eq_two : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_zero, zero_add,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  exact mul_div_cancel_right₀ 2 (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- Closed-form perimeter identity for any planar $\lambda$-convex lens $L \subseteq \mathbb{R}^2$
($\lambda > 0$):
$\mathcal{H}^1(\partial L) = \frac{4}{\lambda} \arccos(1 - \lambda r(L))$. -/
theorem frontier_planar_isLambdaLens_eq {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsLambdaLens lam L) :
    (μHE[1] (frontier L)).toReal =
      (4 / lam) * Real.arccos (1 - lam * SpaceForm.inradius L) := by
  have hfront := euclideanHausdorffMeasure_frontier_isLambdaLens (n := 2) le_rfl hlam hL
  rw [show (2 - 1 : ℕ) = 1 from rfl] at hfront
  rw [hfront, SpaceForm.cutoffArea_pi_div_two, show (2 - 2 : ℕ) = 0 from rfl,
    roundSphereVolume_zero_eq_two]
  set r := SpaceForm.inradius L
  have hr0 : 0 < r := inradius_pos_of_isLambdaConvexBody (by norm_num) hL.1
  have hr : r ≤ 1 / lam := inradius_le_one_div_of_isLambdaConvexBody le_rfl hlam hL.1
  set a : ℝ := 1 - lam * r
  have ha0 : 0 ≤ a := by
    have := mul_le_mul_of_nonneg_left hr hlam.le
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith [mul_pos hlam hr0]
  have hasin_lt : ∀ θ : ℝ, |a * Real.sin θ| < 1 := fun θ ↦ by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_right ha0 (Real.abs_sin_le_one θ)).trans_lt ha1
  let F : ℝ → ℝ := fun θ ↦ (θ - Real.arcsin (a * Real.sin θ)) / lam
  have hderiv : ∀ θ : ℝ,
      HasDerivAt F (SpaceForm.areaDensity 2 0 lam r θ * Real.sin θ ^ 0) θ := fun θ ↦ by
    have hlt := abs_lt.mp (hasin_lt θ)
    have hrad : 0 < 1 - (a * Real.sin θ) ^ 2 := by nlinarith [hlt.1, hlt.2]
    have hd_asin := (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp θ
      ((Real.hasDerivAt_sin θ).const_mul a)
    refine (((hasDerivAt_id θ).sub hd_asin).div_const lam).congr_deriv ?_
    rw [pow_zero, mul_one, areaDensity_zero_eq, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
      radialLen_zero_eq, cosPhi_zero_eq]
    have hsq : 1 - (a * Real.sin θ) ^ 2 = 1 - a ^ 2 * Real.sin θ ^ 2 := by ring
    rw [hsq]
    have hrt : Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (hsq ▸ hrad)).ne'
    dsimp only [a] at hrt ⊢
    field_simp [hlam.ne', hrt]
  have hint : IntervalIntegrable
      (fun θ ↦ SpaceForm.areaDensity 2 0 lam r θ * Real.sin θ ^ 0) volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp_rw [pow_zero, mul_one, areaDensity_zero_eq, radialLen_zero_eq, cosPhi_zero_eq]
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ (Real.sqrt_pos.mpr ?_).ne'
    have := abs_lt.mp (hasin_lt θ); dsimp only [a] at this; nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) hint]
  dsimp only [F]
  rw [Real.sin_pi_div_two, mul_one, Real.sin_zero, mul_zero, Real.arcsin_zero, sub_zero, zero_div,
    sub_zero, ← Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- The perimeter of any planar $\lambda$-convex lens $L \subseteq \mathbb{R}^2$ ($\lambda > 0$)
lies in $(0, 2 \pi / \lambda]$. -/
theorem frontier_planar_isLambdaLens_mem_Ioc {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsLambdaLens lam L) :
    (μHE[1] (frontier L)).toReal ∈ Set.Ioc 0 (2 * Real.pi / lam) := by
  rw [frontier_planar_isLambdaLens_eq hlam hL]
  have hr0 : 0 < SpaceForm.inradius L := inradius_pos_of_isLambdaConvexBody (by norm_num) hL.1
  have hr : SpaceForm.inradius L ≤ 1 / lam :=
    inradius_le_one_div_of_isLambdaConvexBody le_rfl hlam hL.1
  have ha0 : 0 ≤ 1 - lam * SpaceForm.inradius L := by
    have := mul_le_mul_of_nonneg_left hr hlam.le
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  have ha1 : 1 - lam * SpaceForm.inradius L < 1 := by linarith [mul_pos hlam hr0]
  have hpos : 0 < Real.arccos (1 - lam * SpaceForm.inradius L) := Real.arccos_pos.mpr ha1
  have hle : Real.arccos (1 - lam * SpaceForm.inradius L) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr ha0
  refine ⟨by positivity, ?_⟩
  calc (4 / lam) * Real.arccos (1 - lam * SpaceForm.inradius L)
      ≤ (4 / lam) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * Real.pi / lam := by ring

/-- Closed-form inradius-from-perimeter identity for any planar $\lambda$-convex lens
$L \subseteq \mathbb{R}^2$ ($\lambda > 0$):
$r(L) = \frac{1}{\lambda} (1 - \cos(\lambda \mathcal{H}^1(\partial L) / 4))$. -/
theorem inradius_planar_isLambdaLens_eq {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsLambdaLens lam L) :
    SpaceForm.inradius L =
      (1 / lam) * (1 - Real.cos (lam * (μHE[1] (frontier L)).toReal / 4)) := by
  have hr0 : 0 < SpaceForm.inradius L := inradius_pos_of_isLambdaConvexBody (by norm_num) hL.1
  have hr : SpaceForm.inradius L ≤ 1 / lam :=
    inradius_le_one_div_of_isLambdaConvexBody le_rfl hlam hL.1
  have ha0 : 0 ≤ 1 - lam * SpaceForm.inradius L := by
    have := mul_le_mul_of_nonneg_left hr hlam.le
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  have ha1 : 1 - lam * SpaceForm.inradius L < 1 := by linarith [mul_pos hlam hr0]
  rw [frontier_planar_isLambdaLens_eq hlam hL,
    show lam * ((4 / lam) * Real.arccos (1 - lam * SpaceForm.inradius L)) / 4 =
      Real.arccos (1 - lam * SpaceForm.inradius L) by field_simp [hlam.ne'],
    Real.cos_arccos (by linarith) ha1.le]
  field_simp [hlam.ne']; ring

/-- Closed-form area-from-perimeter identity for any planar $\lambda$-convex lens
$L \subseteq \mathbb{R}^2$ ($\lambda > 0$):
$\mathrm{vol}_2(L) = \frac{1}{\lambda^2}(\frac{\lambda P}{2} - \sin\frac{\lambda P}{2})$ where
$P = \mathcal{H}^1(\partial L)$. -/
theorem volume_real_planar_isLambdaLens_eq {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsLambdaLens lam L) :
    volume.real L =
      (1 / lam ^ 2) *
        (lam * (μHE[1] (frontier L)).toReal / 2 -
          Real.sin (lam * (μHE[1] (frontier L)).toReal / 2)) := by
  rw [volume_real_isLambdaLens (n := 2) le_rfl hlam hL, SpaceForm.cutoffVol_def,
    intervalIntegral.integral_same, mul_zero, add_zero, show (2 - 2 : ℕ) = 0 from rfl,
    roundSphereVolume_zero_eq_two]
  set r := SpaceForm.inradius L
  have hr0 : 0 < r := inradius_pos_of_isLambdaConvexBody (by norm_num) hL.1
  have hr : r ≤ 1 / lam := inradius_le_one_div_of_isLambdaConvexBody le_rfl hlam hL.1
  set a : ℝ := 1 - lam * r
  have ha0 : 0 ≤ a := by
    have := mul_le_mul_of_nonneg_left hr hlam.le
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith [mul_pos hlam hr0]
  have hasin_lt : ∀ θ : ℝ, |a * Real.sin θ| < 1 := fun θ ↦ by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_right ha0 (Real.abs_sin_le_one θ)).trans_lt ha1
  let F : ℝ → ℝ := fun θ ↦
    (θ + a ^ 2 * (Real.sin θ * Real.cos θ) -
      a * Real.sin θ * Real.sqrt (1 - (a * Real.sin θ) ^ 2) -
      Real.arcsin (a * Real.sin θ)) / (2 * lam ^ 2)
  have hderiv : ∀ θ : ℝ,
      HasDerivAt F (SpaceForm.volDensity 2 0 lam r θ * Real.sin θ ^ 0) θ := fun θ ↦ by
    have hlt := abs_lt.mp (hasin_lt θ)
    have hrad : 0 < 1 - (a * Real.sin θ) ^ 2 := by nlinarith [hlt.1, hlt.2]
    have hd_u : HasDerivAt (fun t ↦ a * Real.sin t) (a * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul a
    have hd_sc : HasDerivAt (fun t ↦ Real.sin t * Real.cos t)
        (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have hd_in : HasDerivAt (fun t ↦ 1 - (a * Real.sin t) ^ 2)
        (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ))) θ :=
      ((hasDerivAt_const θ 1).sub (hd_u.pow 2)).congr_deriv (by simp)
    have hd_rt : HasDerivAt (fun t ↦ Real.sqrt (1 - (a * Real.sin t) ^ 2))
        (1 / (2 * Real.sqrt (1 - (a * Real.sin θ) ^ 2)) *
          (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ)))) θ :=
      (Real.hasDerivAt_sqrt hrad.ne').comp θ hd_in
    have hd_asin := (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp θ hd_u
    refine (((((hasDerivAt_id θ).add (hd_sc.const_mul (a ^ 2))).sub
      (hd_u.mul hd_rt)).sub hd_asin).div_const (2 * lam ^ 2)).congr_deriv ?_
    rw [pow_zero, mul_one, volDensity_zero_eq (by norm_num), Nat.cast_ofNat, radialLen_zero_eq]
    have hsq : 1 - (a * Real.sin θ) ^ 2 = 1 - a ^ 2 * Real.sin θ ^ 2 := by ring
    set s := Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (hsq ▸ hrad)
    have hs_sq : s ^ 2 = 1 - a ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt (hsq ▸ hrad.le)
    rw [hsq]
    change (1 + a ^ 2 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) -
        (a * Real.cos θ * s + a * Real.sin θ * (1 / (2 * s) *
          (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ))))) -
        1 / s * (a * Real.cos θ)) / (2 * lam ^ 2) =
      ((s - a * Real.cos θ) / lam) ^ 2 / 2
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    have hlhs : 1 + a ^ 2 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) -
        (a * Real.cos θ * s + a * Real.sin θ * (1 / (2 * s) *
          (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ))))) -
        1 / s * (a * Real.cos θ) = (s - a * Real.cos θ) ^ 2 := by
      have h1 : a * Real.cos θ * s + a * Real.sin θ * (1 / (2 * s) *
          (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ)))) + 1 / s * (a * Real.cos θ) =
          a * Real.cos θ * (s ^ 2 - a ^ 2 * Real.sin θ ^ 2 + 1) / s := by
        field_simp [hs_pos.ne']; ring
      have h2 : s ^ 2 - a ^ 2 * Real.sin θ ^ 2 + 1 = 2 * s ^ 2 := by
        rw [hs_sq]; ring
      have h3 : 1 + a ^ 2 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) =
          s ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
        rw [hs_sq]; linarith
      calc 1 + a ^ 2 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) -
            (a * Real.cos θ * s + a * Real.sin θ * (1 / (2 * s) *
              (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ))))) -
            1 / s * (a * Real.cos θ)
          = (1 + a ^ 2 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ)) -
              (a * Real.cos θ * s + a * Real.sin θ * (1 / (2 * s) *
                (-(2 * (a * Real.sin θ) ^ 1 * (a * Real.cos θ)))) +
                1 / s * (a * Real.cos θ)) := by ring
        _ = (s ^ 2 + a ^ 2 * Real.cos θ ^ 2) -
              (a * Real.cos θ * (2 * s ^ 2) / s) := by rw [h3, h1, h2]
        _ = (s - a * Real.cos θ) ^ 2 := by field_simp [hs_pos.ne']; ring
    rw [hlhs]; ring
  have hint : IntervalIntegrable
      (fun θ ↦ SpaceForm.volDensity 2 0 lam r θ * Real.sin θ ^ 0) volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp_rw [pow_zero, mul_one, volDensity_zero_eq (by omega : 1 ≤ 2), radialLen_zero_eq]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) hint]
  dsimp only [F]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, mul_zero, mul_one,
    add_zero, zero_mul, sub_zero, Real.arcsin_zero, zero_div,
    frontier_planar_isLambdaLens_eq hlam hL]
  set φ := Real.arccos a
  have hφ_eq : Real.pi / 2 - Real.arcsin a = φ := (Real.arccos_eq_pi_div_two_sub_arcsin a).symm
  have hlamP : lam * ((4 / lam) * φ) / 2 = 2 * φ := by field_simp [hlam.ne']; ring
  have hsin2 : Real.sin (2 * φ) = 2 * a * Real.sqrt (1 - a ^ 2) := by
    rw [Real.sin_two_mul, show φ = Real.arccos a from rfl, Real.sin_arccos,
      Real.cos_arccos (by linarith) ha1.le]
    ring
  rw [hlamP, hsin2, show Real.pi / 2 - a * Real.sqrt (1 - a ^ 2) - Real.arcsin a =
    (Real.pi / 2 - Real.arcsin a) - a * Real.sqrt (1 - a ^ 2) by ring, hφ_eq]
  field_simp [hlam.ne']

/-- Every target perimeter $P_0 \in (0, 2 \pi / \lambda]$ ($\lambda > 0$) is realized by a planar
$\lambda$-convex lens $L \subseteq \mathbb{R}^2$. -/
theorem exists_planar_isLambdaLens_with_perimeter {lam P₀ : ℝ} (hlam : 0 < lam)
    (hP₀ : P₀ ∈ Set.Ioc 0 (2 * Real.pi / lam)) :
    ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
      IsLambdaLens lam L ∧ (μHE[1] (frontier L)).toReal = P₀ := by
  set θ := lam * P₀ / 4
  have hθ0 : 0 < θ := by dsimp only [θ]; exact div_pos (mul_pos hlam hP₀.1) (by norm_num)
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have h1 := mul_le_mul_of_nonneg_left hP₀.2 hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at h1; linarith
  have hcos1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hθ0
  set r := (1 / lam) * (1 - Real.cos θ)
  have hr0 : 0 < r := mul_pos (one_div_pos.mpr hlam) (sub_pos.mpr hcos1)
  have hr : r ≤ 1 / lam := mul_le_of_le_one_right (one_div_nonneg.mpr hlam.le)
    (by linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩])
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  have hL := isLambdaLens_euclideanLens hlam hr0 hr 0 e₀
  refine ⟨euclideanLens lam 0 e₀ r, hL, ?_⟩
  rw [frontier_planar_isLambdaLens_eq hlam hL,
    inradius_euclideanLens (by norm_num) hlam hr0 hr 0 e₀,
    show 1 - lam * r = Real.cos θ by dsimp only [r]; field_simp [hlam.ne']; ring,
    Real.arccos_cos hθ0.le (by linarith [Real.pi_pos])]
  dsimp only [θ]; field_simp [hlam.ne']

end PlanarLens

/-! ### Section 3: Non-vacuity witness on $\mathbb{R}^2$ -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the canonical $1$-convex lens
`euclideanLens 1 0 e₀ (1 / 2)` is a $1$-convex lens of inradius $1 / 2$, perimeter $4 \pi / 3$,
and area $2 \pi / 3 - \sqrt{3} / 2$. -/
theorem euclideanLens_finTwo_witness :
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let L := euclideanLens 1 0 e₀ (1 / 2)
    IsLambdaLens 1 L ∧ SpaceForm.inradius L = 1 / 2 ∧
      (μHE[1] (frontier L)).toReal = 4 * Real.pi / 3 ∧
      volume.real L = 2 * Real.pi / 3 - Real.sqrt 3 / 2 := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  let L := euclideanLens 1 0 e₀ (1 / 2)
  have hL := isLambdaLens_euclideanLens (n := 2) (lam := 1) (r := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hinr : SpaceForm.inradius L = 1 / 2 :=
    inradius_euclideanLens (by norm_num) zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hperim : (μHE[1] (frontier L)).toReal = 4 * Real.pi / 3 := by
    rw [frontier_planar_isLambdaLens_eq zero_lt_one hL, hinr]
    have hcos : (1 - 1 * (1 / 2) : ℝ) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; norm_num
    rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring
  have hvol : volume.real L = 2 * Real.pi / 3 - Real.sqrt 3 / 2 := by
    rw [volume_real_planar_isLambdaLens_eq zero_lt_one hL, hperim]
    have hsin : Real.sin (1 * (4 * Real.pi / 3) / 2) = Real.sqrt 3 / 2 := by
      rw [show (1 * (4 * Real.pi / 3) / 2 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hsin]; ring
  exact ⟨hL, hinr, hperim, hvol⟩

end Witnesses

end Convex

end
