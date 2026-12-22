module

public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.SpecialFunctions.Sinc
import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Fourier and Cumulant-Ratio Representations of Squared Energy Distance

This module establishes the Fourier-analytic theory of Euclidean energy distance:

1. **Dirichlet cosine-difference integral**:
   $$\int_0^\infty \frac{1 - \cos r}{r^2}\,dr = \frac{\pi}{2}$$
   (`ProbabilityTheory.integral_Ioi_one_sub_cos_div_sq`), proved via the fundamental theorem of
   calculus on $r \mapsto \frac{\cos r - 1}{r} + \mathrm{Si}(r)$ using
   `PaperLib.Analysis.SpecialFunctions.SineIntegral`, together with its dilation scaling law
   (`ProbabilityTheory.integral_Ioi_one_sub_cos_mul_div_sq`).
2. **First absolute spherical moment**: for all $d \ge 1$ and $u \in \mathbb{R}^d$,
   $$\int_{\theta \in S^{d-1}} |\langle \theta, u \rangle|\,d\sigma(\theta) =
   \|u\| \cdot \frac{2\pi^{(d-1)/2}}{\Gamma((d+1)/2)}$$
   (`ProbabilityTheory.integral_abs_inner_toSphere_volume`), proved via direct discrete evaluation
   for $d = 1$ and orthogonal Householder invariance plus Beta moments for $d \ge 2$.
3. **Euclidean norm Fourier integral representation**: for all $d \ge 1$ and $x \in \mathbb{R}^d$,
   $\omega \mapsto (1 - \cos\langle \omega, x \rangle) / \|\omega\|^{d + 1}$ is Lebesgue integrable
   (`ProbabilityTheory.integrable_one_sub_cos_inner_div_norm_rpow`) and
   $$\|x\| = 2 \, |S^d|^{-1} \int_{\mathbb{R}^d}
   \frac{1 - \cos\langle \omega, x \rangle}{\|\omega\|^{d + 1}}\,d\omega$$
   (`ProbabilityTheory.norm_eq_two_mul_inv_roundSphereVolume_mul_integral`), where
   $|S^d| = \mathrm{TauCeti.roundSphereVolume}(d) = 2\pi^{(d+1)/2}/\Gamma((d+1)/2)$.
4. **Characteristic-function and cumulant-ratio representations of squared energy distance**:
   for probability measures $\mu, \nu$ on $\mathbb{R}^d$ ($d \ge 1$) with finite first moments,
   $$D^2(\mu, \nu) = |S^d|^{-1} \int_{\mathbb{R}^d}
   \frac{\|\hat{\mu}(\omega) - \hat{\nu}(\omega)\|^2}{\|\omega\|^{d + 1}}\,d\omega \ge 0$$
   (`ProbabilityTheory.energyDistanceSq_eq_fourier`, `ProbabilityTheory.energyDistanceSq_nonneg`),
   together with the exponential cumulant-ratio factorization
   (`ProbabilityTheory.norm_charFun_sub_sq_eq`,
   `ProbabilityTheory.energyDistanceSq_eq_cumulant_ratio`)
   and concrete positive and negative witnesses.

## References

- G. J. Székely and M. L. Rizzo, *Energy statistics: A class of statistics based on distances*,
  J. Statist. Plann. Inference 143 (2013), 1249–1272.
* Ian Langmore, *Moment Expansions of the Energy Distance*, arXiv:2505.20647 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

/-! ### Dirichlet Cosine-Difference Integral -/

section CosineIntegral

private lemma tendsto_cos_sub_one_div_atTop :
    Tendsto (fun r : ℝ ↦ (Real.cos r - 1) / r) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ ↦ (2 : ℝ) / r) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hr]
  refine div_le_div_of_nonneg_right ?_ hr.le
  calc
    |Real.cos r - 1| ≤ |Real.cos r| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one r) (by simp)
    _ = 2 := by norm_num

private lemma continuousWithinAt_cos_sub_one_div_add_sineIntegral :
    ContinuousWithinAt (fun r : ℝ ↦ (Real.cos r - 1) / r + Real.sineIntegral r) (Ici 0) 0 := by
  have hslope : Tendsto (fun r : ℝ ↦ (Real.cos r - 1) / r) (𝓝[≠] 0) (𝓝 0) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos 0)).congr
      (f₂ := fun r : ℝ ↦ (Real.cos r - 1) / r) fun r ↦ by simp [slope_def_field]
    simpa using hd
  have hcont1 : ContinuousAt (fun r : ℝ ↦ (Real.cos r - 1) / r) 0 :=
    continuousAt_iff_punctured_nhds.mpr (by simpa using hslope)
  exact (hcont1.add Real.continuous_sineIntegral.continuousAt).continuousWithinAt

private lemma hasDerivAt_cos_sub_one_div_add_sineIntegral {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t - 1) / t + Real.sineIntegral t)
      ((1 - Real.cos r) / r ^ 2) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.cos t - 1) / t)
      (((-Real.sin r) * r - (Real.cos r - 1) * 1) / r ^ 2) r :=
    ((Real.hasDerivAt_cos r).sub_const 1).div (hasDerivAt_id r) hr.ne'
  have h2 : HasDerivAt Real.sineIntegral (Real.sin r / r) r := by
    simpa [Real.sinc_of_ne_zero hr.ne'] using Real.hasDerivAt_sineIntegral r
  refine (h1.add h2).congr_deriv ?_
  field_simp [hr.ne']
  ring

/-- The improper integral $\int_0^\infty \frac{1 - \cos r}{r^2}\,dr$ exists on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_sub_cos_div_sq :
    IntegrableOn (fun r : ℝ ↦ (1 - Real.cos r) / r ^ 2) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (l := Real.pi / 2)
    continuousWithinAt_cos_sub_one_div_add_sineIntegral
    (fun r hr ↦ hasDerivAt_cos_sub_one_div_add_sineIntegral hr)
    (fun r _ ↦ div_nonneg (sub_nonneg.mpr (Real.cos_le_one r)) (sq_nonneg r)) ?_
  simpa only [zero_add] using tendsto_cos_sub_one_div_atTop.add Real.tendsto_sineIntegral_atTop

/-- Exact evaluation of the Dirichlet cosine-difference integral:
$\int_0^\infty \frac{1 - \cos r}{r^2}\,dr = \frac{\pi}{2}$. -/
theorem integral_Ioi_one_sub_cos_div_sq :
    ∫ r in Ioi (0 : ℝ), (1 - Real.cos r) / r ^ 2 = Real.pi / 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    continuousWithinAt_cos_sub_one_div_add_sineIntegral
    (fun r hr ↦ hasDerivAt_cos_sub_one_div_add_sineIntegral hr)
    integrableOn_Ioi_one_sub_cos_div_sq
    (by simpa only [zero_add] using
      tendsto_cos_sub_one_div_atTop.add Real.tendsto_sineIntegral_atTop)
  simpa using h

private lemma one_sub_cos_mul_div_sq_eq_sinc_sq {c r : ℝ} (hr : r ≠ 0) :
    (1 - Real.cos (r * c)) / r ^ 2 = (c ^ 2 / 2) * Real.sinc (r * c / 2) ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hrc : r * c / 2 ≠ 0 := by positivity [hr, hc]
    rw [Real.sinc_of_ne_zero hrc]
    have hcos : Real.cos (r * c) = 1 - 2 * Real.sin (r * c / 2) ^ 2 := by
      have h := Real.cos_two_mul' (r * c / 2)
      rw [show 2 * (r * c / 2) = r * c by ring, Real.cos_sq'] at h
      linarith
    rw [hcos]
    field_simp [hr, hc]
    ring

private lemma intervalIntegrable_one_sub_cos_mul_div_sq (c R : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ (1 - Real.cos (r * c)) / r ^ 2) volume 0 R := by
  have hcont : Continuous (fun r : ℝ ↦ (c ^ 2 / 2) * Real.sinc (r * c / 2) ^ 2) :=
    continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).pow 2)
  refine (hcont.intervalIntegrable 0 R).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr
  exact (one_sub_cos_mul_div_sq_eq_sinc_sq (by simpa using hr)).symm

private lemma integrableOn_Ioi_one_sub_cos_mul_div_sq_of_pos {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ (1 - Real.cos (r * c)) / r ^ 2) (Ioi 0) := by
  have htend : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, ‖(1 - Real.cos (r * c)) / r ^ 2‖)
      atTop (𝓝 (c * (Real.pi / 2))) := by
    have hbase : Tendsto (fun R : ℝ ↦ c * ∫ u in (0 : ℝ)..(R * c), (1 - Real.cos u) / u ^ 2)
        atTop (𝓝 (c * (Real.pi / 2))) := by
      rw [← integral_Ioi_one_sub_cos_div_sq]
      exact (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_Ioi_one_sub_cos_div_sq
        (tendsto_id.atTop_mul_const hc)).const_mul c
    refine hbase.congr fun R ↦ ?_
    have h1 : ∫ r in (0 : ℝ)..R, ‖(1 - Real.cos (r * c)) / r ^ 2‖ =
        ∫ r in (0 : ℝ)..R, (1 - Real.cos (r * c)) / r ^ 2 := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      exact Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))
    have h2 : ∫ r in (0 : ℝ)..R, (1 - Real.cos (r * c)) / r ^ 2 =
        c ^ 2 * ∫ r in (0 : ℝ)..R, (1 - Real.cos (r * c)) / (r * c) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · field_simp [hr, hc.ne']
    rw [h1, h2, intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ (1 - Real.cos u) / u ^ 2) hc.ne', zero_mul, smul_eq_mul]
    field_simp [hc.ne']
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (c * (Real.pi / 2)) 0 (fun R ↦ ?_)
    tendsto_id htend
  exact (intervalIntegrable_one_sub_cos_mul_div_sq c R).1

/-- Integrability on `(0, ∞)` of the dilated cosine-difference kernel
$r \mapsto \frac{1 - \cos(r a)}{r^2}$ for every real $a$. -/
theorem integrableOn_Ioi_one_sub_cos_mul_div_sq (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ (1 - Real.cos (r * a)) / r ^ 2) (Ioi 0) := by
  have hcos : (fun r : ℝ ↦ (1 - Real.cos (r * a)) / r ^ 2) =
      fun r : ℝ ↦ (1 - Real.cos (r * |a|)) / r ^ 2 := by
    funext r
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, mul_neg, Real.cos_neg]
  rw [hcos]
  rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha_pos
  · simp [← ha0]
  · exact integrableOn_Ioi_one_sub_cos_mul_div_sq_of_pos ha_pos

/-- Exact evaluation of the dilated cosine-difference integral on `(0, ∞)`:
$\int_0^\infty \frac{1 - \cos(r a)}{r^2}\,dr = |a| \cdot \frac{\pi}{2}$. -/
theorem integral_Ioi_one_sub_cos_mul_div_sq (a : ℝ) :
    ∫ r in Ioi (0 : ℝ), (1 - Real.cos (r * a)) / r ^ 2 = |a| * (Real.pi / 2) := by
  have hcos : (fun r : ℝ ↦ (1 - Real.cos (r * a)) / r ^ 2) =
      fun r : ℝ ↦ (1 - Real.cos (r * |a|)) / r ^ 2 := by
    funext r
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, mul_neg, Real.cos_neg]
  rw [hcos]
  rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | hc
  · simp [← ha0]
  · have htend : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (1 - Real.cos (r * |a|)) / r ^ 2)
        atTop (𝓝 (|a| * (Real.pi / 2))) := by
      have hbase : Tendsto (fun R : ℝ ↦ |a| * ∫ u in (0 : ℝ)..(R * |a|), (1 - Real.cos u) / u ^ 2)
          atTop (𝓝 (|a| * (Real.pi / 2))) := by
        rw [← integral_Ioi_one_sub_cos_div_sq]
        exact (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_Ioi_one_sub_cos_div_sq
          (tendsto_id.atTop_mul_const hc)).const_mul |a|
      refine hbase.congr fun R ↦ ?_
      have h2 : ∫ r in (0 : ℝ)..R, (1 - Real.cos (r * |a|)) / r ^ 2 =
          |a| ^ 2 * ∫ r in (0 : ℝ)..R, (1 - Real.cos (r * |a|)) / (r * |a|) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · field_simp [hr, hc.ne']
      rw [h2, intervalIntegral.integral_comp_mul_right
        (fun u : ℝ ↦ (1 - Real.cos u) / u ^ 2) hc.ne', zero_mul, smul_eq_mul]
      field_simp [hc.ne']
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_Ioi_one_sub_cos_mul_div_sq_of_pos hc)
        tendsto_id)
      htend

end CosineIntegral

/-! ### First Absolute Spherical Moment -/

section SphericalMoment

private lemma norm_euclideanSpace_single_one {d : ℕ} [NeZero d] :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp

private lemma integral_abs_inner_toSphere_volume_fin_one (u : EuclideanSpace ℝ (Fin 1)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, |⟪θ.val, u⟫_ℝ|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      ‖u‖ * (2 * Real.pi ^ (((1 : ℝ) - 1) / 2) / Real.Gamma (((1 : ℝ) + 1) / 2)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hePos : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := norm_euclideanSpace_single_one
  have heNeg : ‖(EuclideanSpace.single 0 (-1 : ℝ) : E)‖ = 1 := by simp
  let ePos : sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr hePos⟩
  let eNeg : sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single 0 (-1 : ℝ), mem_sphere_zero_iff_norm.mpr heNeg⟩
  have hne : ePos ≠ eNeg := by
    intro h
    have h0 := congrArg (fun θ : sphere (0 : E) 1 ↦ θ.val 0) h
    simp [ePos, eNeg] at h0
    norm_num at h0
  have hcover : ∀ θ : sphere (0 : E) 1, θ = ePos ∨ θ = eNeg := by
    intro θ
    have hsq : (θ.val 0) ^ 2 = 1 := by
      have hn : ‖θ.val‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp θ.property]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn
      exact hn
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left
      ext i
      fin_cases i
      simp [ePos, h1]
    · right
      ext i
      fin_cases i
      simp [eNeg, h1]
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have huniv : σ univ = 2 := by
    rw [TauCeti.toSphere_volume_apply_univ (E := E), finrank_euclideanSpace_fin]
    have hpi : Real.pi ^ ((1 : ℝ) / 2) = √Real.pi := (Real.sqrt_eq_rpow Real.pi).symm
    have hgam : Real.Gamma ((1 : ℝ) / 2) = √Real.pi := Real.Gamma_one_half_eq
    have h2 : 2 * Real.pi ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) = 2 := by
      rw [hpi, hgam]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Nat.cast_one, h2]
    norm_num
  have hsymm : σ {eNeg} = σ {ePos} := by
    let fNeg : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      Subtype.map fNeg fun x hx ↦ by simpa using hx
    have hg_meas : Measurable g := fNeg.continuous.measurable.subtype_map _
    have hmap : σ.map g = σ := by
      simpa [σ, g, fNeg, Measure.map_neg_eq_self] using fNeg.map_toSphere (volume : Measure E)
    have hgePos : g ePos = eNeg := by
      ext i
      fin_cases i
      rfl
    have hgeNeg : g eNeg = ePos := by
      ext i
      fin_cases i
      change (-EuclideanSpace.single 0 (-1 : ℝ) : E) 0 = (EuclideanSpace.single 0 (1 : ℝ) : E) 0
      simp
    have hpre : g ⁻¹' {eNeg} = {ePos} := by
      ext θ
      rcases hcover θ with rfl | rfl <;> simp [hgePos, hgeNeg, hne, hne.symm]
    conv_lhs => rw [← hmap, Measure.map_apply hg_meas (measurableSet_singleton eNeg), hpre]
  have hpos_meas : σ {ePos} = 1 := by
    have hunion : (univ : Set (sphere (0 : E) 1)) = {ePos} ∪ {eNeg} := by
      ext θ
      simpa only [mem_univ, mem_union, mem_singleton_iff, true_iff] using hcover θ
    have hdisj : Disjoint ({ePos} : Set (sphere (0 : E) 1)) {eNeg} :=
      disjoint_singleton.mpr hne
    have hadd : σ univ = σ {ePos} + σ {eNeg} := by
      rw [hunion, measure_union hdisj (measurableSet_singleton eNeg)]
    rw [huniv, hsymm, ← two_mul] at hadd
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    exact (ENNReal.mul_right_inj h20 h2top).mp (by simpa using hadd.symm)
  have hneg_meas : σ {eNeg} = 1 := hsymm.trans hpos_meas
  have hσ_eq : σ = Measure.dirac ePos + Measure.dirac eNeg := by
    ext s hs
    have hs_eq : s = (s ∩ {ePos}) ∪ (s ∩ {eNeg}) := by
      ext θ
      rcases hcover θ with rfl | rfl <;> simp [hne, hne.symm]
    have hdisj : Disjoint (s ∩ {ePos}) (s ∩ {eNeg}) :=
      disjoint_singleton.mpr hne |>.mono inter_subset_right inter_subset_right
    have hm1 : σ (s ∩ {ePos}) = Measure.dirac ePos s := by
      by_cases h1 : ePos ∈ s
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h1), hpos_meas,
          Measure.dirac_apply' _ hs, indicator_of_mem h1, Pi.one_apply]
      · rw [disjoint_singleton_right.mpr h1 |>.inter_eq, measure_empty,
          Measure.dirac_apply' _ hs, indicator_of_notMem h1]
    have hm2 : σ (s ∩ {eNeg}) = Measure.dirac eNeg s := by
      by_cases h2 : eNeg ∈ s
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h2), hneg_meas,
          Measure.dirac_apply' _ hs, indicator_of_mem h2, Pi.one_apply]
      · rw [disjoint_singleton_right.mpr h2 |>.inter_eq, measure_empty,
          Measure.dirac_apply' _ hs, indicator_of_notMem h2]
    rw [add_apply, ← hm1, ← hm2,
      ← measure_union hdisj (hs.inter (measurableSet_singleton eNeg)), ← hs_eq]
  change ∫ θ : sphere (0 : E) 1, |⟪θ.val, u⟫_ℝ| ∂σ = _
  rw [hσ_eq, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  have hi1 : ⟪ePos.val, u⟫_ℝ = u 0 := by
    dsimp only [ePos]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hi2 : ⟪eNeg.val, u⟫_ℝ = -u 0 := by
    dsimp only [eNeg]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hnorm : ‖u‖ = |u 0| := by
    have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    nlinarith [norm_nonneg u, abs_nonneg (u 0)]
  have hrhs : (2 : ℝ) * Real.pi ^ (((1 : ℝ) - 1) / 2) / Real.Gamma (((1 : ℝ) + 1) / 2) = 2 := by
    norm_num
  rw [hi1, hi2, abs_neg, hnorm, hrhs]
  ring

private lemma integral_abs_inner_toSphere_volume_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |⟪θ.val, u⟫_ℝ|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ‖u‖ * (2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSpace_single_one
  let v : E := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₀ - v))ᗮ.reflection
  have hUe₀ : U e₀ = v := Submodule.reflection_sub (he₀.trans hv.symm)
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := U.continuous.measurable.subtype_map _
  have hunif_rot :
      ∫ θ : sphere (0 : E) 1, |⟪θ.val, v⟫_ℝ| ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ θ : sphere (0 : E) 1, |θ.val 0| ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hmap : (TauCeti.Probability.uniformSphereMeasure E).map g =
        TauCeti.Probability.uniformSphereMeasure E := U.map_uniformSphereMeasure
    conv_lhs => rw [← hmap]
    rw [integral_map (f := fun θ : sphere (0 : E) 1 ↦ |⟪θ.val, v⟫_ℝ|) hg_meas.aemeasurable
      (continuous_subtypeVal.inner continuous_const).abs.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hinner : ⟪(g θ).val, v⟫_ℝ = θ.val 0 := by
      simp only [g, Subtype.map_coe, ← hUe₀, U.inner_map_map, e₀]
      rw [EuclideanSpace.inner_single_right]
      simp
    dsimp only
    rw [hinner]
  let φ : sphere (0 : E) 1 → ℝ := fun θ ↦ (θ.val 0) ^ 2
  have hφ_meas : Measurable φ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).comp
      continuous_subtypeVal).measurable.pow_const 2
  have hbeta_eq : (TauCeti.Probability.uniformSphereMeasure E).map φ =
      betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
    simp [φ, E]
  have hunif_beta : ∫ θ : sphere (0 : E) 1, |θ.val 0| ∂TauCeti.Probability.uniformSphereMeasure E =
      beta (1 / 2 + 1 / 2) (((d : ℝ) - 1) / 2 + 0) / beta (1 / 2) (((d : ℝ) - 1) / 2) := by
    have hpow : (fun θ : sphere (0 : E) 1 ↦ |θ.val 0|) = fun θ ↦ (φ θ) ^ (1 / 2 : ℝ) := by
      funext θ
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    have hrpow_meas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (1 / 2 : ℝ))
        ((TauCeti.Probability.uniformSphereMeasure E).map φ) :=
      (by fun_prop : Measurable fun r : ℝ ↦ r ^ (1 / 2 : ℝ)).aestronglyMeasurable
    rw [hpow, ← integral_map (f := fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) hφ_meas.aemeasurable hrpow_meas,
      hbeta_eq]
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    have hd1 : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hq : (0 : ℝ) < 1 / 2 + 1 / 2 := by norm_num
    have hs : (0 : ℝ) < ((d : ℝ) - 1) / 2 + 0 := by linarith
    simpa only [Real.rpow_zero, mul_one] using
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure h12 hd1 hq hs
  have htoSphere : (volume : Measure E).toSphere =
      ((volume : Measure E).toSphere univ) • TauCeti.Probability.uniformSphereMeasure E := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _), one_smul]
  have hu_eq : u = ‖u‖ • v := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  have habs_u : (fun θ : sphere (0 : E) 1 ↦ |⟪θ.val, u⟫_ℝ|) =
      fun θ ↦ ‖u‖ * |⟪θ.val, v⟫_ℝ| := by
    funext θ
    conv_lhs => rw [hu_eq, real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg u)]
  change ∫ θ : sphere (0 : E) 1, |⟪θ.val, u⟫_ℝ| ∂(volume : Measure E).toSphere = _
  rw [habs_u, integral_const_mul, htoSphere, integral_smul_measure,
    TauCeti.toSphere_volume_apply_univ (E := E), finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hunif_rot, hunif_beta]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set m : ℝ := ((d : ℝ) - 1) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hd_pos : 0 < (d : ℝ) / 2 := by linarith
  have hd1_pos : 0 < ((d : ℝ) + 1) / 2 := by linarith
  have hG_m : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  have hG_d : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hG_d1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd1_pos).ne'
  have hsqrt_pi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1m : 1 + m = ((d : ℝ) + 1) / 2 := by dsimp [m]; ring
  have h2m : (1 : ℝ) / 2 + m = (d : ℝ) / 2 := by dsimp [m]; ring
  have hpi_pow : Real.pi ^ ((d : ℝ) / 2) / √Real.pi = Real.pi ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]
    congr 1
    ring
  simp only [beta, add_zero, h2m, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
    Real.Gamma_one, one_mul, Real.Gamma_one_half_eq]
  rw [h1m]
  congr 1
  calc
    2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (Real.Gamma m / Real.Gamma (((d : ℝ) + 1) / 2) /
          (√Real.pi * Real.Gamma m / Real.Gamma ((d : ℝ) / 2)))
        = 2 * (Real.pi ^ ((d : ℝ) / 2) / √Real.pi) / Real.Gamma (((d : ℝ) + 1) / 2) := by
          field_simp [hG_m, hG_d, hG_d1, hsqrt_pi]
    _ = 2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
          rw [hpi_pow]

/-- First absolute moment of a linear functional over the Euclidean unit sphere:
for every dimension `1 ≤ d` and `u : EuclideanSpace ℝ (Fin d)`,
`∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |⟪θ.val, u⟫_ℝ| ∂volume.toSphere`
equals `‖u‖ * (2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2))`. -/
theorem integral_abs_inner_toSphere_volume (d : ℕ) (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |⟪θ.val, u⟫_ℝ|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ‖u‖ * (2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simpa using integral_abs_inner_toSphere_volume_fin_one u
  · exact integral_abs_inner_toSphere_volume_of_two_le hd2 u

end SphericalMoment

/-! ### Euclidean Norm Fourier Integral Identity -/

section NormFourier

/-- Lebesgue integrability of `ξ ↦ (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1)` on
`EuclideanSpace ℝ (Fin d)` for every `1 ≤ d` and `x`. -/
theorem integrable_one_sub_cos_inner_div_norm_rpow (d : ℕ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1)) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have : NeZero d := ⟨by omega⟩
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  let f : E → ℝ := fun ξ ↦ (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1)
  have hf_meas : Measurable f := by fun_prop
  have hf_nonneg : ∀ ξ : E, 0 ≤ f ξ := fun ξ ↦
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hen : ∀ ξ : E, ‖(1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1)‖ₑ = ENNReal.ofReal (f ξ) :=
    fun ξ ↦ Real.eNorm_eq_ofReal (hf_nonneg ξ)
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [hen]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (hf := hf_meas.ennreal_ofReal)]
  have hray : ∀ θ : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (f (r • θ.val))) =
      ENNReal.ofReal (|⟪θ.val, x⟫_ℝ| * (Real.pi / 2)) := by
    intro θ
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (f (r • θ.val)) =
        ENNReal.ofReal ((1 - Real.cos (r * ⟪θ.val, x⟫_ℝ)) / r ^ 2) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      congr 1
      have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
      have hnorm : ‖r • θ.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ, mul_one]
      have hpow : r ^ (d + 1) = r ^ (d - 1) * r ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hdim]
      simp only [f, hnorm, real_inner_smul_left, hpow]
      field_simp [hr0.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_one_sub_cos_mul_div_sq ⟪θ.val, x⟫_ℝ)
        (Filter.Eventually.of_forall fun r ↦
          div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)),
      integral_Ioi_one_sub_cos_mul_div_sq]
  simp_rw [hray]
  have hle : (∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (|⟪θ.val, x⟫_ℝ| * (Real.pi / 2))
      ∂(volume : Measure E).toSphere) ≤
      ∫⁻ _ : sphere (0 : E) 1, ENNReal.ofReal (‖x‖ * (Real.pi / 2))
        ∂(volume : Measure E).toSphere := by
    refine lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    simpa [hθ] using abs_real_inner_le_norm θ.val x
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_const, TauCeti.toSphere_volume_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Exact Fourier integral evaluation for the Euclidean norm:
`∫ ξ : EuclideanSpace ℝ (Fin d), (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1)`
equals `(TauCeti.roundSphereVolume d / 2) * ‖x‖`. -/
theorem integral_one_sub_cos_inner_div_norm_rpow (d : ℕ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1) =
      (TauCeti.roundSphereVolume d / 2) * ‖x‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have : NeZero d := ⟨by omega⟩
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _
    (integrable_one_sub_cos_inner_div_norm_rpow d hd x)]
  have hray : ∀ θ : sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
        ((1 - Real.cos ⟪r • θ.val, x⟫_ℝ) / ‖r • θ.val‖ ^ (d + 1))) =
      |⟪θ.val, x⟫_ℝ| * (Real.pi / 2) := by
    intro θ
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ E - 1) •
          ((1 - Real.cos ⟪r • θ.val, x⟫_ℝ) / ‖r • θ.val‖ ^ (d + 1)) =
        (1 - Real.cos (r * ⟪θ.val, x⟫_ℝ)) / r ^ 2 := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
      have hnorm : ‖r • θ.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ, mul_one]
      have hpow : r ^ (d + 1) = r ^ (d - 1) * r ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hdim]
      simp only [smul_eq_mul, hnorm, real_inner_smul_left, hpow]
      field_simp [hr0.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_one_sub_cos_mul_div_sq]
  rw [integral_congr_ae (Filter.Eventually.of_forall hray)]
  rw [integral_mul_const, integral_abs_inner_toSphere_volume d hd x,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hpi : Real.pi ^ (((d : ℝ) - 1) / 2) * Real.pi = Real.pi ^ (((d : ℝ) + 1) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  calc
    ‖x‖ * (2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) *
        (Real.pi / 2)
        = (Real.pi ^ (((d : ℝ) - 1) / 2) * Real.pi) /
            Real.Gamma (((d : ℝ) + 1) / 2) * ‖x‖ := by ring
    _ = (2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) / 2) *
          ‖x‖ := by rw [hpi]; ring

/-- Euclidean norm Fourier representation: for every dimension `1 ≤ d` and
`x : EuclideanSpace ℝ (Fin d)`, `‖x‖` equals
`2 * (TauCeti.roundSphereVolume d)⁻¹ * ∫ ξ, (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1)`. -/
theorem norm_eq_two_mul_inv_roundSphereVolume_mul_integral (d : ℕ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ = 2 * (TauCeti.roundSphereVolume d)⁻¹ *
      ∫ ξ : EuclideanSpace ℝ (Fin d), (1 - Real.cos ⟪ξ, x⟫_ℝ) / ‖ξ‖ ^ (d + 1) := by
  rw [integral_one_sub_cos_inner_div_norm_rpow d hd x]
  have hpos : (TauCeti.roundSphereVolume d) ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  field_simp [hpos]

end NormFourier

/-! ### Characteristic-Function and Cumulant-Ratio Representations -/

section FourierEnergyDistance

private lemma integral_one_sub_cos_inner_prod_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (α β : Measure E) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (ξ : E) :
    ∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(α.prod β) =
      1 - (charFun α ξ * starRingEnd ℂ (charFun β ξ)).re := by
  have hconj : starRingEnd ℂ (charFun β ξ) =
      ∫ y : E, Complex.exp (-⟪y, ξ⟫_ℝ * Complex.I) ∂β := by
    rw [charFun_apply, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    simp
  have hprod_eq : charFun α ξ * starRingEnd ℂ (charFun β ξ) =
      ∫ p : E × E, Complex.exp (⟪p.1 - p.2, ξ⟫_ℝ * Complex.I) ∂(α.prod β) := by
    rw [charFun_apply, hconj, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    push_cast
    ring
  have hint_exp : Integrable (fun p : E × E ↦ Complex.exp (⟪p.1 - p.2, ξ⟫_ℝ * Complex.I))
      (α.prod β) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hre : (charFun α ξ * starRingEnd ℂ (charFun β ξ)).re =
      ∫ p : E × E, Real.cos ⟪ξ, p.1 - p.2⟫_ℝ ∂(α.prod β) := by
    rw [hprod_eq]
    change Complex.reCLM (∫ p : E × E, Complex.exp (⟪p.1 - p.2, ξ⟫_ℝ * Complex.I) ∂(α.prod β)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_exp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change (Complex.exp (⟪p.1 - p.2, ξ⟫_ℝ * Complex.I)).re = Real.cos ⟪ξ, p.1 - p.2⟫_ℝ
    rw [Complex.exp_ofReal_mul_I_re, real_inner_comm]
  have hint_cos : Integrable (fun p : E × E ↦ Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) (α.prod β) :=
    Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun p ↦ by simpa using Real.abs_cos_le_one _)
  rw [integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, probReal_univ,
    one_smul, hre]

/-- Pointwise characteristic-function identity for probability measures on a real inner product
space: `‖charFun μ ξ - charFun ν ξ‖ ^ 2` equals
`2 * ∫ (1 - cos ⟪ξ, x - y⟫) d(μ × ν) - ∫ (1 - cos ⟪ξ, x - x'⟫) d(μ × μ)` minus
`∫ (1 - cos ⟪ξ, y - y'⟫) d(ν × ν)`. -/
theorem norm_charFun_sub_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ξ : E) :
    ‖charFun μ ξ - charFun ν ξ‖ ^ 2 =
      2 * (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(μ.prod ν)) -
        (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(μ.prod μ)) -
        (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(ν.prod ν)) := by
  rw [integral_one_sub_cos_inner_prod_eq μ ν ξ,
    integral_one_sub_cos_inner_prod_eq μ μ ξ,
    integral_one_sub_cos_inner_prod_eq ν ν ξ]
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm_sq (charFun μ ξ - charFun ν ξ)]
  simp only [map_sub, sub_mul, mul_sub, Complex.sub_re]
  have hconj_symm : (charFun ν ξ * starRingEnd ℂ (charFun μ ξ)).re =
      (charFun μ ξ * starRingEnd ℂ (charFun ν ξ)).re := by
    rw [← Complex.conj_re (charFun ν ξ * starRingEnd ℂ (charFun μ ξ))]
    simp [mul_comm]
  linarith

private lemma integrable_and_integral_fourier_pair {d : ℕ} (hd : 1 ≤ d)
    {α β : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : Integrable id α) (hβ : Integrable id β) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(α.prod β)) / ‖ξ‖ ^ (d + 1)) volume ∧
      ∫ ξ : EuclideanSpace ℝ (Fin d),
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(α.prod β)) / ‖ξ‖ ^ (d + 1) =
        (TauCeti.roundSphereVolume d / 2) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖p.1 - p.2‖ ∂(α.prod β) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × (E × E) → ℝ := fun z ↦ (1 - Real.cos ⟪z.1, z.2.1 - z.2.2⟫_ℝ) / ‖z.1‖ ^ (d + 1)
  have hF_meas : Measurable F := by fun_prop
  have hF_prod_int : Integrable F (volume.prod (α.prod β)) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun p ↦
        integrable_one_sub_cos_inner_div_norm_rpow d hd (p.1 - p.2), ?_⟩
    have hinner_eq : (fun p : E × E ↦ ∫ ξ : E, ‖F (ξ, p)‖ ∂volume) =
        fun p : E × E ↦ (TauCeti.roundSphereVolume d / 2) * ‖p.1 - p.2‖ := by
      funext p
      have hnn : ∀ ξ : E, ‖F (ξ, p)‖ = (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) / ‖ξ‖ ^ (d + 1) :=
        fun ξ ↦ Real.norm_of_nonneg
          (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg _) _))
      simp only [hnn]
      exact integral_one_sub_cos_inner_div_norm_rpow d hd (p.1 - p.2)
    rw [hinner_eq]
    exact (integrable_norm_sub_prod hα hβ).const_mul (TauCeti.roundSphereVolume d / 2)
  refine ⟨?_, ?_⟩
  · have houter := hF_prod_int.integral_prod_left
    have heq : (fun ξ : E ↦ ∫ p : E × E, F (ξ, p) ∂(α.prod β)) =
        fun ξ : E ↦ (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(α.prod β)) /
          ‖ξ‖ ^ (d + 1) := by
      funext ξ
      dsimp only [F]
      exact integral_div _ _
    rwa [heq] at houter
  · have h1 := integral_prod F hF_prod_int
    have h2 := integral_prod_symm F hF_prod_int
    have hL : ∫ z, F z ∂(volume.prod (α.prod β)) =
        ∫ ξ : E, (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(α.prod β)) /
          ‖ξ‖ ^ (d + 1) := by
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [F]
      exact integral_div _ _
    have hR : ∫ z, F z ∂(volume.prod (α.prod β)) =
        (TauCeti.roundSphereVolume d / 2) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(α.prod β) := by
      rw [h2]
      have hcongr : (fun p : E × E ↦ ∫ ξ : E, F (ξ, p) ∂volume) =
          fun p : E × E ↦ (TauCeti.roundSphereVolume d / 2) * ‖p.1 - p.2‖ := by
        funext p
        exact integral_one_sub_cos_inner_div_norm_rpow d hd (p.1 - p.2)
      rw [hcongr, integral_const_mul]
    exact hL.symm.trans hR

/-- Bochner integrability of `ξ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1)` on
`EuclideanSpace ℝ (Fin d)` for probability measures `μ, ν` with finite first moments (`1 ≤ d`). -/
theorem integrable_norm_charFun_sub_sq_div_norm_rpow (d : ℕ) (hd : 1 ≤ d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1)) volume := by
  have hpair1 := integrable_and_integral_fourier_pair hd hμ hν
  have hpair2 := integrable_and_integral_fourier_pair hd hμ hμ
  have hpair3 := integrable_and_integral_fourier_pair hd hν hν
  refine (((hpair1.1.const_mul 2).sub hpair2.1).sub hpair3.1).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Pi.sub_apply]
  rw [norm_charFun_sub_sq_eq_integral μ ν ξ]
  ring

/-- **Fourier representation of squared energy distance**: for `1 ≤ d` and probability measures
`μ, ν` on `EuclideanSpace ℝ (Fin d)` with finite first moments, `energyDistanceSq μ ν` equals
`(TauCeti.roundSphereVolume d)⁻¹ * ∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1)`. -/
theorem energyDistanceSq_eq_fourier (d : ℕ) (hd : 1 ≤ d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    energyDistanceSq μ ν = (TauCeti.roundSphereVolume d)⁻¹ *
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpair1 := integrable_and_integral_fourier_pair hd hμ hν
  have hpair2 := integrable_and_integral_fourier_pair hd hμ hμ
  have hpair3 := integrable_and_integral_fourier_pair hd hν hν
  let g1 : E → ℝ := fun ξ ↦
    (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(μ.prod ν)) / ‖ξ‖ ^ (d + 1)
  let g2 : E → ℝ := fun ξ ↦
    (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(μ.prod μ)) / ‖ξ‖ ^ (d + 1)
  let g3 : E → ℝ := fun ξ ↦
    (∫ p : E × E, (1 - Real.cos ⟪ξ, p.1 - p.2⟫_ℝ) ∂(ν.prod ν)) / ‖ξ‖ ^ (d + 1)
  have hcongr : (fun ξ : E ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2 / ‖ξ‖ ^ (d + 1)) =
      fun ξ : E ↦ 2 * g1 ξ - g2 ξ - g3 ξ := by
    funext ξ
    dsimp only [g1, g2, g3]
    rw [norm_charFun_sub_sq_eq_integral μ ν ξ]
    ring
  rw [hcongr]
  rw [integral_sub (f := fun ξ : E ↦ 2 * g1 ξ - g2 ξ) (g := g3)
    ((hpair1.1.const_mul 2).sub hpair2.1) hpair3.1]
  rw [integral_sub (f := fun ξ : E ↦ 2 * g1 ξ) (g := g2) (hpair1.1.const_mul 2) hpair2.1]
  rw [integral_const_mul]
  rw [hpair1.2, hpair2.2, hpair3.2]
  have hvol : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  rw [energyDistanceSq_def]
  field_simp [hvol]

/-- Nonnegativity of squared energy distance for probability measures on `EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`) with finite first moments. -/
theorem energyDistanceSq_nonneg (d : ℕ) (hd : 1 ≤ d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    0 ≤ energyDistanceSq μ ν := by
  rw [energyDistanceSq_eq_fourier d hd hμ hν]
  refine mul_nonneg (inv_nonneg.mpr (TauCeti.roundSphereVolume_pos d).le) ?_
  exact integral_nonneg fun ξ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)

/-- Pointwise exponential cumulant-ratio factorization: if `charFun μ ξ = Complex.exp (U ξ)` and
`charFun ν ξ = Complex.exp (V ξ)`, then `‖charFun μ ξ - charFun ν ξ‖ ^ 2` equals
`‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2` times
`‖Complex.exp ((U ξ - V ξ) / 2) - Complex.exp (-(U ξ - V ξ) / 2)‖ ^ 2`. -/
theorem norm_charFun_sub_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ ν : Measure E)
    {U V : E → ℂ} (hU : ∀ ξ, charFun μ ξ = Complex.exp (U ξ))
    (hV : ∀ ξ, charFun ν ξ = Complex.exp (V ξ)) (ξ : E) :
    ‖charFun μ ξ - charFun ν ξ‖ ^ 2 =
      ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 *
        ‖Complex.exp ((U ξ - V ξ) / 2) - Complex.exp (-(U ξ - V ξ) / 2)‖ ^ 2 := by
  have h1 : Complex.exp (U ξ) =
      Complex.exp ((U ξ + V ξ) / 2) * Complex.exp ((U ξ - V ξ) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (V ξ) =
      Complex.exp ((U ξ + V ξ) / 2) * Complex.exp (-(U ξ - V ξ) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hU ξ, hV ξ, h1, h2, ← mul_sub, norm_mul, mul_pow]

/-- **Cumulant-ratio representation of squared energy distance**: if `charFun μ = Complex.exp ∘ U`
and `charFun ν = Complex.exp ∘ V`, then `energyDistanceSq μ ν` equals
`(TauCeti.roundSphereVolume d)⁻¹ * ∫ ξ, ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 / ‖ξ‖ ^ (d + 1)`
times `‖Complex.exp ((U ξ - V ξ) / 2) - Complex.exp (-(U ξ - V ξ) / 2)‖ ^ 2`. -/
theorem energyDistanceSq_eq_cumulant_ratio (d : ℕ) (hd : 1 ≤ d)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ∀ ξ, charFun μ ξ = Complex.exp (U ξ))
    (hV : ∀ ξ, charFun ν ξ = Complex.exp (V ξ)) :
    energyDistanceSq μ ν = (TauCeti.roundSphereVolume d)⁻¹ *
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 / ‖ξ‖ ^ (d + 1) *
          ‖Complex.exp ((U ξ - V ξ) / 2) - Complex.exp (-(U ξ - V ξ) / 2)‖ ^ 2 := by
  rw [energyDistanceSq_eq_fourier d hd hμ hν]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_charFun_sub_sq_eq μ ν hU hV ξ, mul_div_right_comm]

end FourierEnergyDistance

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: on `EuclideanSpace ℝ (Fin 2)`, distinct Dirac measures have strictly
positive squared energy distance `energyDistanceSq (Measure.dirac x) (Measure.dirac y) = 1 > 0`,
while identical Dirac measures have squared energy distance `0`. -/
theorem energyDistanceSq_dirac_fin_two_pos :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := 0
    energyDistanceSq (Measure.dirac x) (Measure.dirac y) = 1 ∧
      0 < energyDistanceSq (Measure.dirac x) (Measure.dirac y) ∧
      energyDistanceSq (Measure.dirac x) (Measure.dirac x) = 0 := by
  intro x y
  have hxy : energyDistanceSq (Measure.dirac x) (Measure.dirac y) = 1 := by
    rw [energyDistanceSq_dirac, sub_zero]
    exact norm_euclideanSpace_single_one
  exact ⟨hxy, by linarith, energyDistanceSq_self _⟩

/-- Negative witness: without equal total mass (`IsProbabilityMeasure`), `energyDistanceSq` can be
strictly negative (`energyDistanceSq 0 (dirac 0 + dirac x) = -1 < 0`). -/
theorem exists_not_isProbabilityMeasure_energyDistanceSq_neg :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)), energyDistanceSq μ ν < 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let x : E := EuclideanSpace.single 0 (1 : ℝ)
  let μ : Measure E := 0
  let ν : Measure E := Measure.dirac 0 + Measure.dirac x
  refine ⟨μ, ν, ?_⟩
  have hprod : ν.prod ν =
      Measure.dirac ((0 : E), (0 : E)) + Measure.dirac ((0 : E), x) +
        Measure.dirac (x, (0 : E)) + Measure.dirac (x, x) := by
    simp only [ν, Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac]
    abel
  have hint_ν : ∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod ν) = 2 := by
    have hd1 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (Measure.dirac ((0 : E), (0 : E))) :=
      integrable_dirac (by simp)
    have hd2 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (Measure.dirac ((0 : E), x)) :=
      integrable_dirac (by simp)
    have hd3 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (Measure.dirac (x, (0 : E))) :=
      integrable_dirac (by simp)
    have hd4 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (Measure.dirac (x, x)) :=
      integrable_dirac (by simp)
    rw [hprod,
      integral_add_measure ((hd1.add_measure hd2).add_measure hd3) hd4,
      integral_add_measure (hd1.add_measure hd2) hd3,
      integral_add_measure hd1 hd2,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    have hx : ‖x‖ = 1 := norm_euclideanSpace_single_one
    simp [hx]
    norm_num
  have hed : energyDistanceSq μ ν = -1 := by
    simp only [energyDistanceSq_def, μ, Measure.zero_prod, integral_zero_measure, hint_ν]
    norm_num
  linarith

/-- Positive witness for `exists_contDiff_log_of_ne_zero`: the characteristic function of a
shifted standard Gaussian `(stdGaussian (EuclideanSpace ℝ (Fin d))).map (· + m)` admits a smooth
(`ContDiff ℝ ⊤`) global logarithm `U` with `U 0 = 0` and `Complex.exp (U ξ) = charFun μ ξ`. -/
theorem exists_contDiff_log_charFun_shiftedStdGaussian (d : ℕ)
    (m : EuclideanSpace ℝ (Fin d)) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (· + m)
    ∃ U : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : WithTop ℕ∞) U ∧ U 0 = 0 ∧
      (∀ ξ, Complex.exp (U ξ) = charFun μ ξ) ∧
      (∀ ξ, fderiv ℝ U ξ = (charFun μ ξ)⁻¹ • fderiv ℝ (charFun μ) ξ) := by
  intro μ
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → ℂ := charFun μ
  have hF_eq : F = fun ξ : E ↦
      Complex.exp ((-(⟪ξ, ξ⟫_ℝ / 2 : ℝ) : ℂ) + (⟪m, ξ⟫_ℝ : ℂ) * Complex.I) := by
    funext ξ
    dsimp only [F, μ]
    rw [charFun_map_add_const, charFun_stdGaussian, ← Complex.exp_add]
    congr 1
    rw [real_inner_self_eq_norm_sq]
    push_cast
    ring
  have hF_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) F := by
    rw [hF_eq]
    have hquad : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ξ : E ↦ ⟪ξ, ξ⟫_ℝ) :=
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp (contDiff_id.prodMk contDiff_id)
    have hlin : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ξ : E ↦ ⟪m, ξ⟫_ℝ) :=
      (innerSL ℝ m).contDiff
    have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ξ : E ↦ (-(⟪ξ, ξ⟫_ℝ / 2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hquad.div_const 2)).neg
    have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ξ : E ↦ (⟪m, ξ⟫_ℝ : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const
    exact (h1.add h2).cexp
  have hF0 : F 0 = 1 := by
    simp [F, charFun_zero]
  have hF_ne : ∀ ξ : E, F ξ ≠ 0 := by
    intro ξ
    rw [hF_eq]
    exact Complex.exp_ne_zero _
  exact exists_contDiff_log_of_ne_zero (by norm_num) hF_smooth hF0 hF_ne

/-- Negative witness for `exists_contDiff_log_of_ne_zero`: the symmetric two-point probability
measure `(1 / 2) • dirac (-e₀) + (1 / 2) • dirac e₀` on `EuclideanSpace ℝ (Fin 1)` has
characteristic function vanishing at `(π / 2) • e₀`, so no global logarithm exists. -/
theorem not_exists_log_charFun_symmetricTwoPoint :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let μ : Measure E := (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
    IsProbabilityMeasure μ ∧
      ¬ ∃ U : E → ℂ, ∀ ξ : E, Complex.exp (U ξ) = charFun μ ξ := by
  intro E e₀ μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  refine ⟨hprob, ?_⟩
  rintro ⟨U, hU⟩
  let ξ₀ : E := (Real.pi / 2) • e₀
  have hchar : charFun μ ξ₀ = 0 := by
    have hd1 : Integrable (fun x : E ↦ Complex.exp (⟪x, ξ₀⟫_ℝ * Complex.I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hd2 : Integrable (fun x : E ↦ Complex.exp (⟪x, ξ₀⟫_ℝ * Complex.I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [charFun_apply, integral_add_measure hd1 hd2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    have h1 : ⟪-e₀, ξ₀⟫_ℝ = -(Real.pi / 2) := by
      rw [inner_neg_left]
      dsimp only [e₀, ξ₀]
      rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    have h2 : ⟪e₀, ξ₀⟫_ℝ = Real.pi / 2 := by
      dsimp only [e₀, ξ₀]
      rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    rw [h1, h2]
    have hhalf : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = 1 / 2 := by norm_num
    simp_rw [Complex.real_smul, hhalf]
    have hexp1 : Complex.exp ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      push_cast
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp
    have hexp2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      push_cast
      rw [Complex.exp_mul_I]
      simp
    rw [Complex.ofReal_neg, hexp1, hexp2]
    ring
  have hexp0 : Complex.exp (U ξ₀) = 0 := (hU ξ₀).trans hchar
  exact Complex.exp_ne_zero (U ξ₀) hexp0

end Witnesses

end ProbabilityTheory
