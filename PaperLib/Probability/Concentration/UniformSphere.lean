module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical Lipschitz Concentration and Quadratic-Form Quantile Bounds

On a nontrivial finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E ≥ 1`
equipped with the uniform probability measure `TauCeti.Probability.uniformSphereMeasure E`, every
`K`-Lipschitz function `f : sphere (0 : E) 1 → ℝ` satisfies sub-Gaussian-type two-sided and upper
concentration inequalities around its spherical mean `𝔼 f` with rate `d t² / (128 K²)`.

Specializing to the `2 ‖G‖`-Lipschitz spherical Rayleigh quotient `s ↦ ⟪s, G s⟫` of any real
matrix `G : Matrix ι ι ℝ` on a finite index type `ι`, and combining with the trace expectation
identity `𝔼[sᵀ G s] = tr(G) / d`, yields an explicit non-asymptotic upper quantile bound
`Q_{1 - δ}(sᵀ G s) ≤ tr(G) / d + √512 * ‖G‖ * √(log(2 / δ) / d)`.

## Main declarations

* `ProbabilityTheory.integrable_of_lipschitzWith_uniformSphereMeasure`: compact-sphere
  integrability of every real-valued Lipschitz function on `sphere (0 : E) 1`.
* `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_sub_integral_ge_le_of_lipschitzWith`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_sub_integral_ge_le_of_lipschitzWith`:
  two-sided and upper-tail Lipschitz concentration inequalities for `uniformSphereMeasure E`.
* `ProbabilityTheory.lipschitzWith_rayleighQuad_uniformSphereMeasure`,
  `ProbabilityTheory.integral_rayleighQuad_uniformSphereMeasure`,
  `ProbabilityTheory.measureReal_rayleighQuad_uniformSphereMeasure_ge_le`,
  `ProbabilityTheory.quantile_rayleighQuad_uniformSphereMeasure_le`: Lipschitz constant, mean,
  tail bound, and quantile upper bound for `s ↦ ⟪s, G.toEuclideanLin s⟫` on the Euclidean unit
  sphere.

## References

* Guy Hay, Nir Sharon, *Anchor-Based Function Extrapolation with Proven Bounds and Projection
  Guarantees*, arXiv:2603.09937 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. General Lipschitz Concentration on `uniformSphereMeasure E` -/

section UniformSphereLipschitz

private lemma algebraic_chi_variance_check (d : ℕ) (hd : 1 ≤ d) :
    2 - 2 * ((d : ℝ) / √((d : ℝ) + 1) / √(d : ℝ)) < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt1_pos : 0 < √((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hratio : (d : ℝ) / √((d : ℝ) + 1) / √(d : ℝ) = √(d : ℝ) / √((d : ℝ) + 1) := by
    rw [div_div, mul_comm √((d : ℝ) + 1), ← div_div, Real.div_sqrt]
  rw [hratio]
  have hnum : (2 - 1 / (d : ℝ)) * √((d : ℝ) + 1) < 2 * √(d : ℝ) := by
    have h2d : 0 < (2 - 1 / (d : ℝ)) := by
      have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le
      linarith
    have hsq : ((2 - 1 / (d : ℝ)) * √((d : ℝ) + 1)) ^ 2 < (2 * √(d : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
      have hhd : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hdiff : (2 - 1 / (d : ℝ)) ^ 2 * ((d : ℝ) + 1) =
          4 * (d : ℝ) - 3 / (d : ℝ) + 1 / (d : ℝ) ^ 2 := by
        field_simp; ring
      rw [hdiff]
      have hlt : 1 / (d : ℝ) ^ 2 < 3 / (d : ℝ) := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
        nlinarith
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hdiv : 2 - 1 / (d : ℝ) < 2 * (√(d : ℝ) / √((d : ℝ) + 1)) := by
    calc 2 - 1 / (d : ℝ)
        = (2 - 1 / (d : ℝ)) * √((d : ℝ) + 1) / √((d : ℝ) + 1) := by
          rw [mul_div_cancel_right₀ _ hsqrt1_pos.ne']
      _ < 2 * √(d : ℝ) / √((d : ℝ) + 1) := div_lt_div_of_pos_right hnum hsqrt1_pos
      _ = 2 * (√(d : ℝ) / √((d : ℝ) + 1)) := by ring
  linarith

private lemma integral_abs_div_sqrt_sub_one_chiMeasure_le (d : ℕ) (hd : 1 ≤ d) :
    ∫ r, |r / √(d : ℝ) - 1| ∂chiMeasure (d : ℝ) 1 ≤ 1 / √(d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hprob_chi : IsProbabilityMeasure (chiMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hd_pos.le one_pos
  have hR_mean_sq : ∫ r, (r / √(d : ℝ) - 1) ^ 2 ∂chiMeasure (d : ℝ) 1 < 1 / (d : ℝ) := by
    have hpoly : (fun r : ℝ ↦ (r / √(d : ℝ) - 1) ^ 2) =
        fun r ↦ (d : ℝ)⁻¹ * r ^ 2 - (2 / √(d : ℝ)) * r + 1 := by
      funext r
      rw [sub_sq, div_pow, Real.sq_sqrt hd_pos.le]
      ring
    have hint2 : Integrable (fun r : ℝ ↦ (d : ℝ)⁻¹ * r ^ 2) (chiMeasure (d : ℝ) 1) :=
      (integrable_pow_chiMeasure (d : ℝ) 1 2).const_mul _
    have hint1 : Integrable (fun r : ℝ ↦ (2 / √(d : ℝ)) * r) (chiMeasure (d : ℝ) 1) := by
      simpa only [pow_one] using (integrable_pow_chiMeasure (d : ℝ) 1 1).const_mul _
    rw [hpoly,
      integral_add (f := fun r : ℝ ↦ (d : ℝ)⁻¹ * r ^ 2 - (2 / √(d : ℝ)) * r)
        (g := fun _ ↦ (1 : ℝ)) (hint2.sub hint1) (integrable_const 1),
      integral_sub (f := fun r : ℝ ↦ (d : ℝ)⁻¹ * r ^ 2) (g := fun r ↦ (2 / √(d : ℝ)) * r)
        hint2 hint1,
      integral_const_mul, integral_const_mul,
      integral_sq_chiMeasure hd_pos.le one_pos, integral_const, smul_eq_mul,
      probReal_univ, one_mul, one_pow, one_mul, inv_mul_cancel₀ hd_pos.ne']
    have hlow := mul_div_sqrt_add_one_le_integral_id_chiMeasure hd_pos.le zero_le_one
    simp only [one_mul] at hlow
    have halg := algebraic_chi_variance_check d hd
    have hprod : 2 / √(d : ℝ) * ((d : ℝ) / √((d : ℝ) + 1)) ≤
        2 / √(d : ℝ) * ∫ r, r ∂chiMeasure (d : ℝ) 1 :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    have heq_prod : 2 / √(d : ℝ) * ((d : ℝ) / √((d : ℝ) + 1)) =
        2 * ((d : ℝ) / √((d : ℝ) + 1) / √(d : ℝ)) := by ring
    linarith
  have hR_int : Integrable (fun r : ℝ ↦ |r / √(d : ℝ) - 1|) (chiMeasure (d : ℝ) 1) := by
    have h1 : Integrable (fun r : ℝ ↦ r / √(d : ℝ)) (chiMeasure (d : ℝ) 1) := by
      simpa only [pow_one] using
        (integrable_pow_chiMeasure (d : ℝ) 1 1).div_const (√(d : ℝ))
    exact (h1.sub (integrable_const 1)).abs
  have hR_sq_int : Integrable (fun r : ℝ ↦ (r / √(d : ℝ) - 1) ^ 2) (chiMeasure (d : ℝ) 1) := by
    have : (fun r : ℝ ↦ (r / √(d : ℝ) - 1) ^ 2) =
        fun r ↦ (d : ℝ)⁻¹ * r ^ 2 - (2 / √(d : ℝ)) * r + 1 := by
      funext r; rw [sub_sq, div_pow, Real.sq_sqrt hd_pos.le]; ring
    rw [this]
    exact (((integrable_pow_chiMeasure (d : ℝ) 1 2).const_mul _).sub
      ((by simpa using (integrable_pow_chiMeasure (d : ℝ) 1 1).const_mul _))).add
      (integrable_const 1)
  have hmem : MemLp (fun r : ℝ ↦ |r / √(d : ℝ) - 1|) 2 (chiMeasure (d : ℝ) 1) :=
    (memLp_two_iff_integrable_sq hR_int.aestronglyMeasurable).mpr
      (by simpa [sq_abs] using hR_sq_int)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem
    (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, probReal_univ, sq_abs] at hcs
  have hsq_le : (∫ r, |r / √(d : ℝ) - 1| ∂chiMeasure (d : ℝ) 1) ^ 2 ≤ (1 / √(d : ℝ)) ^ 2 := by
    calc (∫ r, |r / √(d : ℝ) - 1| ∂chiMeasure (d : ℝ) 1) ^ 2
        ≤ ∫ r, (r / √(d : ℝ) - 1) ^ 2 ∂chiMeasure (d : ℝ) 1 := hcs
      _ ≤ 1 / (d : ℝ) := hR_mean_sq.le
      _ = (1 / √(d : ℝ)) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le

private lemma abs_scaled_sub_sphere_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} {g : E → ℝ} (hg_lip : LipschitzWith K g)
    (hg_sphere : ∀ s : sphere (0 : E) 1, g s = f s) (e : sphere (0 : E) 1) (c : ℝ)
    {x : E} (hx : x ≠ 0) :
    |g (c⁻¹ • x) - f (sphereDirection e x)| ≤ (K : ℝ) * |‖x‖ / c - 1| := by
  rw [← hg_sphere (sphereDirection e x)]
  have hlip := hg_lip.dist_le_mul (c⁻¹ • x) (sphereDirection e x : E)
  rw [Real.dist_eq] at hlip
  refine hlip.trans_eq ?_
  have hdir : (sphereDirection e x : E) = ‖x‖⁻¹ • x := by
    rw [coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize]
  rw [hdir, dist_eq_norm]
  have hvec : c⁻¹ • x - ‖x‖⁻¹ • x = (‖x‖ / c - 1) • (‖x‖⁻¹ • x) := by
    rw [sub_smul, smul_smul, one_smul]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    congr 1
    field_simp [hnx]
  rw [hvec, norm_smul, Real.norm_eq_abs, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every Lipschitz real-valued function on the unit sphere is integrable with respect to
`uniformSphereMeasure E`. -/
theorem integrable_of_lipschitzWith_uniformSphereMeasure {K : ℝ≥0}
    {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith K f) :
    Integrable f (uniformSphereMeasure E) :=
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma ae_ne_zero_stdGaussian [Nontrivial E] : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have h0 : (stdGaussian E) {0} = 0 := by
    have hnorm : {x : E | x = 0} = (fun x : E ↦ ‖x‖) ⁻¹' {0} := by ext x; simp
    change stdGaussian E {x : E | x = 0} = 0
    rw [hnorm, ← Measure.map_apply measurable_norm (measurableSet_singleton 0),
      stdGaussian_map_norm E, chiMeasure_eq_map_gammaMeasure hd_pos one_pos,
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hpre : (fun x : ℝ ↦ 1 * √x) ⁻¹' {0} ⊆ (Ioi 0)ᶜ := fun x hx ↦ by
      simp only [mem_preimage, mem_singleton_iff, one_mul, Real.sqrt_eq_zero',
        mem_compl_iff, mem_Ioi, not_lt] at hx ⊢
      exact hx
    exact measure_mono_null hpre (ae_pos_gammaMeasure _ _)
  exact ae_iff.mpr (by simpa using h0)

private lemma abs_integral_norm_stdGaussian_div_sqrt_sub_one_le [Nontrivial E] :
    |(∫ y : E, ‖y‖ ∂stdGaussian E) / √(Module.finrank ℝ E : ℝ) - 1| ≤
      1 / √(Module.finrank ℝ E : ℝ) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos_nat : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
  have hsqrt_d_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set μR : ℝ := ∫ y : E, ‖y‖ ∂stdGaussian E
  have hμR_eq : μR = ∫ r : ℝ, r ∂chiMeasure (d : ℝ) 1 := by
    dsimp [μR]
    rw [← stdGaussian_map_norm E,
      integral_map (f := fun r : ℝ ↦ r) measurable_norm.aemeasurable
        continuous_id.aestronglyMeasurable]
  have hμR_low : (d : ℝ) / √((d : ℝ) + 1) ≤ μR := by
    rw [hμR_eq]
    simpa only [one_mul] using mul_div_sqrt_add_one_le_integral_id_chiMeasure hd_pos.le zero_le_one
  have hμR_high : μR ≤ √(d : ℝ) := by
    rw [hμR_eq]
    simpa only [one_mul] using integral_id_chiMeasure_le (k := (d : ℝ)) zero_le_one
  rw [abs_le]
  constructor
  · have h1 : (1 - 1 / (d : ℝ)) ≤ μR / √(d : ℝ) := by
      have hlo := div_le_div_of_nonneg_right hμR_low hsqrt_d_pos.le
      have hratio : (d : ℝ) / √((d : ℝ) + 1) / √(d : ℝ) = √(d : ℝ) / √((d : ℝ) + 1) := by
        rw [div_div, mul_comm √((d : ℝ) + 1), ← div_div, Real.div_sqrt]
      rw [hratio] at hlo
      refine le_trans ?_ hlo
      have hsq : ((1 - 1 / (d : ℝ)) * √((d : ℝ) + 1)) ^ 2 ≤ (√(d : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
        have hhd : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos_nat
        have hid : (1 - 1 / (d : ℝ)) ^ 2 * ((d : ℝ) + 1) =
            (d : ℝ) - 1 - 1 / (d : ℝ) + 1 / (d : ℝ) ^ 2 := by
          field_simp; ring
        rw [hid]
        have hle : 1 / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
          nlinarith
        linarith
      have hmul : (1 - 1 / (d : ℝ)) * √((d : ℝ) + 1) ≤ √(d : ℝ) :=
        le_of_pow_le_pow_left₀ two_ne_zero hsqrt_d_pos.le hsq
      exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < (d : ℝ) + 1))).mpr hmul
    have h2 : 1 - 1 / √(d : ℝ) ≤ 1 - 1 / (d : ℝ) := by
      have hle : √(d : ℝ) ≤ d :=
        (Real.sqrt_le_sqrt (by
          have hhd : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos_nat
          nlinarith)).trans_eq (Real.sqrt_sq hd_pos.le)
      have : 1 / (d : ℝ) ≤ 1 / √(d : ℝ) := one_div_le_one_div_of_le hsqrt_d_pos hle
      linarith
    linarith
  · have hhi : μR / √(d : ℝ) ≤ 1 := (div_le_one hsqrt_d_pos).mpr hμR_high
    linarith [show 0 ≤ 1 / √(d : ℝ) by positivity]

private lemma abs_integral_scaled_sub_integral_uniformSphereMeasure_le [Nontrivial E]
    {K : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith K f)
    {g : E → ℝ} (hg_lip : LipschitzWith K g) (hg_sphere : ∀ s : sphere (0 : E) 1, g s = f s)
    (e : sphere (0 : E) 1) :
    |∫ x, g ((√(Module.finrank ℝ E : ℝ))⁻¹ • x) ∂stdGaussian E -
        ∫ s, f s ∂uniformSphereMeasure E| ≤
      (K : ℝ) / √(Module.finrank ℝ E : ℝ) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos_nat : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
  have hsqrt_d_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hprob_chi : IsProbabilityMeasure (chiMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hd_pos.le one_pos
  let c : ℝ≥0 := ⟨(√(d : ℝ))⁻¹, inv_nonneg.mpr hsqrt_d_pos.le⟩
  have hscale_lip : LipschitzWith c (fun x : E ↦ (√(d : ℝ))⁻¹ • x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_d_pos.le)]
    rfl
  let F : E → ℝ := fun x ↦ g ((√(d : ℝ))⁻¹ • x)
  have hF_lip : LipschitzWith (K * c) F := hg_lip.comp hscale_lip
  have hf_int : Integrable f (uniformSphereMeasure E) :=
    integrable_of_lipschitzWith_uniformSphereMeasure hf
  have hf_circ :
      ∫ x, f (sphereDirection e x) ∂stdGaussian E = ∫ s, f s ∂uniformSphereMeasure E := by
    rw [← stdGaussian_map_sphereDirection e]
    exact (integral_map (measurable_sphereDirection e).aemeasurable
      hf.continuous.aestronglyMeasurable).symm
  have hnorm_std : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) := by
    have hchi : Integrable (fun r : ℝ ↦ r) (chiMeasure (d : ℝ) 1) := by
      simpa only [pow_one] using integrable_pow_chiMeasure (d : ℝ) 1 1
    rw [← stdGaussian_map_norm E] at hchi
    simpa only [Function.comp_def] using hchi.comp_measurable measurable_norm
  have hF_int : Integrable F (stdGaussian E) := by
    refine ((integrable_const |F 0|).add
      (hnorm_std.const_mul ((K * c : ℝ≥0) : ℝ))).mono'
      hF_lip.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |F x| = |F 0 + (F x - F 0)| := by ring_nf
      _ ≤ |F 0| + |F x - F 0| := abs_add_le _ _
      _ ≤ |F 0| + ((K * c : ℝ≥0) : ℝ) * ‖x‖ := by
        gcongr
        simpa [Real.dist_eq, dist_zero_right] using hF_lip.dist_le_mul x 0
  have hfc_int : Integrable (fun x ↦ f (sphereDirection e x)) (stdGaussian E) := by
    refine Integrable.comp_aemeasurable ?_ (measurable_sphereDirection e).aemeasurable
    rwa [stdGaussian_map_sphereDirection e]
  have hnorm_diff_int :
      Integrable (fun x : E ↦ (K : ℝ) * |‖x‖ / √(d : ℝ) - 1|) (stdGaussian E) := by
    have h1 : Integrable (fun r : ℝ ↦ |r / √(d : ℝ) - 1|) (chiMeasure (d : ℝ) 1) := by
      have h1' : Integrable (fun r : ℝ ↦ r / √(d : ℝ)) (chiMeasure (d : ℝ) 1) := by
        simpa only [pow_one] using
          (integrable_pow_chiMeasure (d : ℝ) 1 1).div_const (√(d : ℝ))
      exact (h1'.sub (integrable_const 1)).abs
    have hmap :
        Integrable (fun r : ℝ ↦ (K : ℝ) * |r / √(d : ℝ) - 1|) (chiMeasure (d : ℝ) 1) :=
      h1.const_mul (K : ℝ)
    rw [← stdGaussian_map_norm E] at hmap
    exact hmap.comp_measurable measurable_norm
  rw [← hf_circ, ← integral_sub hF_int hfc_int]
  calc |∫ x, (F x - f (sphereDirection e x)) ∂stdGaussian E|
      ≤ ∫ x, |F x - f (sphereDirection e x)| ∂stdGaussian E := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ F x - f (sphereDirection e x))
    _ ≤ ∫ x, (K : ℝ) * |‖x‖ / √(d : ℝ) - 1| ∂stdGaussian E := by
        refine integral_mono_ae (hF_int.sub hfc_int).abs hnorm_diff_int ?_
        filter_upwards [ae_ne_zero_stdGaussian] with x hx
        exact abs_scaled_sub_sphere_le hg_lip hg_sphere e √(d : ℝ) hx
    _ = (K : ℝ) * ∫ r, |r / √(d : ℝ) - 1| ∂chiMeasure (d : ℝ) 1 := by
        rw [integral_const_mul, ← stdGaussian_map_norm E,
          integral_map (f := fun r : ℝ ↦ |r / √(d : ℝ) - 1|) measurable_norm.aemeasurable
            (((continuous_id.div_const _).sub continuous_const).abs.aestronglyMeasurable)]
    _ ≤ (K : ℝ) * (1 / √(d : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_abs_div_sqrt_sub_one_chiMeasure_le d hd_pos_nat)
          K.coe_nonneg
    _ = (K : ℝ) / √(d : ℝ) := by ring

/-- **Spherical Lipschitz concentration (two-sided)**: on a nontrivial finite-dimensional real inner
product space `E` of dimension `d = Module.finrank ℝ E`, for `K > 0`, every `K`-Lipschitz
observable `f : sphere (0 : E) 1 → ℝ` satisfies
`(uniformSphereMeasure E).real {s | t ≤ |f s - 𝔼 f|} ≤ 2 * exp (-d * t ^ 2 / (128 * K ^ 2))`
for all `t ≥ 0`. -/
theorem measureReal_uniformSphereMeasure_abs_sub_integral_ge_le_of_lipschitzWith
    [Nontrivial E] {K : ℝ≥0} (hK : 0 < K) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith K f)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real
        {s | t ≤ |f s - ∫ y, f y ∂uniformSphereMeasure E|} ≤
      2 * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2)) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsqrt_d_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 := ⟨‖e₀‖⁻¹ • e₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)⟩
  have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  by_cases hu : (d : ℝ) * t ^ 2 / (K : ℝ) ^ 2 < 64
  · calc (uniformSphereMeasure E).real
          {s | t ≤ |f s - ∫ y, f y ∂uniformSphereMeasure E|}
        ≤ (uniformSphereMeasure E).real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 2 * Real.exp (-(d : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2)) := by
          have hbound : -(2⁻¹ : ℝ) ≤ -(d : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2) := by
            rw [show -(d : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2) =
              -(((d : ℝ) * t ^ 2 / (K : ℝ) ^ 2) / 128) by ring]
            linarith
          have h1 : (2 : ℝ)⁻¹ ≤ Real.exp (-(2⁻¹ : ℝ)) := by
            linarith [Real.add_one_le_exp (-(2⁻¹ : ℝ))]
          linarith [h1.trans (Real.exp_le_exp.mpr hbound)]
  push Not at hu
  have hLipOn : LipschitzOnWith K
      (fun x : E ↦ if hx : x ∈ sphere (0 : E) 1 then f ⟨x, hx⟩ else 0) (sphere (0 : E) 1) := by
    intro x hx y hy; dsimp only; split_ifs; exact hf.edist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg_lip, hg_eq⟩ := hLipOn.extend_real
  have hg_sphere : ∀ s : sphere (0 : E) 1, g s = f s := fun s ↦ by
    simpa [s.property] using (hg_eq s.property).symm
  let c : ℝ≥0 := ⟨(√(d : ℝ))⁻¹, inv_nonneg.mpr hsqrt_d_pos.le⟩
  have hscale_lip : LipschitzWith c (fun x : E ↦ (√(d : ℝ))⁻¹ • x) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_d_pos.le)]
    rfl
  let F : E → ℝ := fun x ↦ g ((√(d : ℝ))⁻¹ • x)
  have hF_lip : LipschitzWith (K * c) F := hg_lip.comp hscale_lip
  let μF : ℝ := ∫ y, F y ∂stdGaussian E
  let μf : ℝ := ∫ s, f s ∂uniformSphereMeasure E
  let μR : ℝ := ∫ y : E, ‖y‖ ∂stdGaussian E
  have hmean_diff : |μF - μf| ≤ (K : ℝ) / √(d : ℝ) :=
    abs_integral_scaled_sub_integral_uniformSphereMeasure_le hf hg_lip hg_sphere e
  have hR_dev : |μR / √(d : ℝ) - 1| ≤ 1 / √(d : ℝ) :=
    abs_integral_norm_stdGaussian_div_sqrt_sub_one_le
  have hpre : (uniformSphereMeasure E).real {s | t ≤ |f s - μf|} =
      (stdGaussian E).real {x | t ≤ |f (sphereDirection e x) - μf|} := by
    have hm : MeasurableSet {s : sphere (0 : E) 1 | t ≤ |f s - μf|} :=
      (isClosed_le continuous_const (hf.continuous.sub continuous_const).abs).measurableSet
    rw [measureReal_def, ← stdGaussian_map_sphereDirection e,
      Measure.map_apply (measurable_sphereDirection e) hm, measureReal_def]; rfl
  have h2K_le : 2 * (K : ℝ) / √(d : ℝ) ≤ t / 4 := by
    have h64 : (8 * (K : ℝ)) ^ 2 ≤ (√(d : ℝ) * t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
      linarith [(le_div_iff₀ (sq_pos_of_pos hK_pos)).mp hu]
    rw [div_le_div_iff₀ hsqrt_d_pos (by norm_num)]
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h64]
  have hnorm_lip : LipschitzWith 1 (fun x : E ↦ ‖x‖) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hF_tail := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hF_lip
    (show 0 ≤ t / 4 by linarith)
  have hnorm_tail := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hnorm_lip
    (show 0 ≤ √(d : ℝ) * t / (4 * (K : ℝ)) by positivity)
  have hsub : {x : E | t ≤ |f (sphereDirection e x) - μf|} ⊆
      {x : E | x = 0} ∪
      ({x : E | t / 4 ≤ |F x - μF|} ∪
        {x : E | √(d : ℝ) * t / (4 * (K : ℝ)) ≤ |‖x‖ - μR|}) := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hpt := abs_scaled_sub_sphere_le hg_lip hg_sphere e √(d : ℝ) hx0
    have htri1 : |‖x‖ / √(d : ℝ) - 1| ≤ |‖x‖ - μR| / √(d : ℝ) + |μR / √(d : ℝ) - 1| := by
      rw [show ‖x‖ / √(d : ℝ) - 1 = (‖x‖ - μR) / √(d : ℝ) + (μR / √(d : ℝ) - 1) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos hsqrt_d_pos])
    have hmul2 : (K : ℝ) * (|‖x‖ - μR| / √(d : ℝ)) < t / 4 := by
      have hmul' := mul_lt_mul_of_pos_left h2 (div_pos hK_pos hsqrt_d_pos)
      have heq1 : (K : ℝ) / √(d : ℝ) * |‖x‖ - μR| = (K : ℝ) * (|‖x‖ - μR| / √(d : ℝ)) := by ring
      have heq2 : (K : ℝ) / √(d : ℝ) * (√(d : ℝ) * t / (4 * (K : ℝ))) = t / 4 := by
        field_simp [hK_pos.ne', hsqrt_d_pos.ne']
      linarith
    have htri2 : (K : ℝ) * |‖x‖ / √(d : ℝ) - 1| ≤
        (K : ℝ) * (|‖x‖ - μR| / √(d : ℝ)) + (K : ℝ) / √(d : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_left htri1 hK_pos.le
      have h2' : (K : ℝ) * |μR / √(d : ℝ) - 1| ≤ (K : ℝ) / √(d : ℝ) :=
        (mul_le_mul_of_nonneg_left hR_dev hK_pos.le).trans_eq (by ring)
      linarith
    have hbig : |f (sphereDirection e x) - μf| ≤
        |F x - f (sphereDirection e x)| + |F x - μF| + |μF - μf| := by
      rw [show f (sphereDirection e x) - μf =
        -(F x - f (sphereDirection e x)) + (F x - μF) + (μF - μf) by ring]
      have h1' := abs_add_le (-(F x - f (sphereDirection e x)) + (F x - μF)) (μF - μf)
      have h2' := abs_add_le (-(F x - f (sphereDirection e x))) (F x - μF)
      rw [abs_neg] at h2'; linarith
    have htx : t ≤ |f (sphereDirection e x) - μf| := hx
    linarith [show 2 * (K : ℝ) / √(d : ℝ) = (K : ℝ) / √(d : ℝ) + (K : ℝ) / √(d : ℝ) by ring]
  have hzero_null : (stdGaussian E).real {x : E | x = 0} = 0 := by
    have h0 : (stdGaussian E) {x : E | x = 0} = 0 := by simpa using ae_iff.mp ae_ne_zero_stdGaussian
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hexp_F : -(t / 4) ^ 2 / (2 * ((K * c : ℝ≥0) : ℝ) ^ 2) =
      -(d : ℝ) * t ^ 2 / (32 * (K : ℝ) ^ 2) := by
    have hc_coe : ((K * c : ℝ≥0) : ℝ) = (K : ℝ) * (√(d : ℝ))⁻¹ := rfl
    rw [hc_coe, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]; field_simp [hK_pos.ne', hd_pos.ne']; ring
  have hexp_norm : -(√(d : ℝ) * t / (4 * (K : ℝ))) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) =
      -(d : ℝ) * t ^ 2 / (32 * (K : ℝ) ^ 2) := by
    rw [NNReal.coe_one, one_pow, mul_one, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hK_pos.ne']; ring
  have h4exp : 4 * Real.exp (-(d : ℝ) * t ^ 2 / (32 * (K : ℝ) ^ 2)) ≤
      2 * Real.exp (-(d : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2)) := by
    set u : ℝ := (d : ℝ) * t ^ 2 / (K : ℝ) ^ 2
    rw [show -(d : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2) =
      -(d : ℝ) * t ^ 2 / (32 * (K : ℝ) ^ 2) + 3 * u / 128 by dsimp [u]; ring, Real.exp_add]
    have hexp_ge2 : 2 ≤ Real.exp (3 * u / 128) := by linarith [Real.add_one_le_exp (3 * u / 128)]
    nlinarith [Real.exp_pos (-(d : ℝ) * t ^ 2 / (32 * (K : ℝ) ^ 2))]
  calc (uniformSphereMeasure E).real {s | t ≤ |f s - μf|}
      = (stdGaussian E).real {x | t ≤ |f (sphereDirection e x) - μf|} := hpre
    _ ≤ (stdGaussian E).real ({x : E | x = 0} ∪
          ({x : E | t / 4 ≤ |F x - μF|} ∪
            {x : E | √(d : ℝ) * t / (4 * (K : ℝ)) ≤ |‖x‖ - μR|})) := measureReal_mono hsub
    _ ≤ (stdGaussian E).real {x : E | x = 0} +
          (stdGaussian E).real ({x : E | t / 4 ≤ |F x - μF|} ∪
            {x : E | √(d : ℝ) * t / (4 * (K : ℝ)) ≤ |‖x‖ - μR|}) :=
        measureReal_union_le _ _
    _ ≤ (stdGaussian E).real {x : E | x = 0} +
          ((stdGaussian E).real {x | t / 4 ≤ |F x - μF|} +
            (stdGaussian E).real {x | √(d : ℝ) * t / (4 * (K : ℝ)) ≤ |‖x‖ - μR|}) :=
        add_le_add_right (measureReal_union_le _ _) _
    _ = (stdGaussian E).real {x | t / 4 ≤ |F x - μF|} +
          (stdGaussian E).real {x | √(d : ℝ) * t / (4 * (K : ℝ)) ≤ |‖x‖ - μR|} := by
        rw [hzero_null, zero_add]
    _ ≤ 2 * Real.exp (-(t / 4) ^ 2 / (2 * ((K * c : ℝ≥0) : ℝ) ^ 2)) +
          2 * Real.exp (-(√(d : ℝ) * t / (4 * (K : ℝ))) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) :=
        add_le_add hF_tail hnorm_tail
    _ = 4 * Real.exp (-(d : ℝ) * t ^ 2 / (32 * (K : ℝ) ^ 2)) := by
        rw [hexp_F, hexp_norm]; ring
    _ ≤ 2 * Real.exp (-(d : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2)) := h4exp

/-- **Spherical Lipschitz concentration (upper tail)**: on a nontrivial finite-dimensional real
inner product space `E` of dimension `d = Module.finrank ℝ E`, for `K > 0`, every `K`-Lipschitz
observable `f : sphere (0 : E) 1 → ℝ` satisfies
`(uniformSphereMeasure E).real {s | 𝔼 f + t ≤ f s} ≤ 2 * exp (-d * t ^ 2 / (128 * K ^ 2))`
for all `t ≥ 0`. -/
theorem measureReal_uniformSphereMeasure_sub_integral_ge_le_of_lipschitzWith
    [Nontrivial E] {K : ℝ≥0} (hK : 0 < K) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith K f)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real
        {s | ∫ y, f y ∂uniformSphereMeasure E + t ≤ f s} ≤
      2 * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (128 * (K : ℝ) ^ 2)) := by
  have hsub : {s : sphere (0 : E) 1 | ∫ y, f y ∂uniformSphereMeasure E + t ≤ f s} ⊆
      {s : sphere (0 : E) 1 | t ≤ |f s - ∫ y, f y ∂uniformSphereMeasure E|} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    exact le_trans (by linarith) (le_abs_self _)
  exact (measureReal_mono hsub).trans
    (measureReal_uniformSphereMeasure_abs_sub_integral_ge_le_of_lipschitzWith hK hf ht)

end UniformSphereLipschitz

/-! ### 2. Quadratic-Form Concentration and Quantile Bounds on the Unit Sphere -/

section RayleighQuadConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spherical quadratic form `s ↦ ⟪s, G s⟫` is `2 * ‖G‖`-Lipschitz on the unit sphere in the
Euclidean operator norm. -/
theorem lipschitzWith_rayleighQuad_uniformSphereMeasure (G : Matrix ι ι ℝ) :
    LipschitzWith (2 * ‖G‖₊)
      (fun s : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        ⟪(s : EuclideanSpace ℝ ι), G.toEuclideanLin (s : EuclideanSpace ℝ ι)⟫_ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  set x : EuclideanSpace ℝ ι := (s₁ : EuclideanSpace ℝ ι)
  set y : EuclideanSpace ℝ ι := (s₂ : EuclideanSpace ℝ ι)
  have hx : ‖x‖ = 1 := norm_eq_of_mem_sphere s₁
  have hy : ‖y‖ = 1 := norm_eq_of_mem_sphere s₂
  have hsplit : ⟪x, G.toEuclideanLin x⟫_ℝ - ⟪y, G.toEuclideanLin y⟫_ℝ =
      ⟪x - y, G.toEuclideanLin x⟫_ℝ + ⟪y, G.toEuclideanLin (x - y)⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [Real.dist_eq, hsplit, Subtype.dist_eq, dist_eq_norm]
  have hG₁ : ‖G.toEuclideanLin x‖ ≤ ‖G‖ * 1 := by
    simpa [hx, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using G.l2_opNorm_mulVec x
  have hGxy : ‖G.toEuclideanLin (x - y)‖ ≤ ‖G‖ * ‖x - y‖ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using G.l2_opNorm_mulVec (x - y)
  have h1 : |⟪x - y, G.toEuclideanLin x⟫_ℝ| ≤ ‖x - y‖ * ‖G‖ := by
    calc |⟪x - y, G.toEuclideanLin x⟫_ℝ|
        ≤ ‖x - y‖ * ‖G.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - y‖ * (‖G‖ * 1) := mul_le_mul_of_nonneg_left hG₁ (norm_nonneg _)
      _ = ‖x - y‖ * ‖G‖ := by ring
  have h2 : |⟪y, G.toEuclideanLin (x - y)⟫_ℝ| ≤ ‖x - y‖ * ‖G‖ := by
    calc |⟪y, G.toEuclideanLin (x - y)⟫_ℝ|
        ≤ ‖y‖ * ‖G.toEuclideanLin (x - y)‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖G.toEuclideanLin (x - y)‖ := by rw [hy, one_mul]
      _ ≤ 1 * (‖G‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left hGxy zero_le_one
      _ = ‖x - y‖ * ‖G‖ := by ring
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hcoe : ((2 * ‖G‖₊ : ℝ≥0) : ℝ) = 2 * ‖G‖ := by push_cast; rfl
  rw [hcoe]
  linarith

/-- On a nonempty finite index type `ι`, the uniform-sphere expectation of `s ↦ ⟪s, G s⟫` equals
`G.trace / Fintype.card ι`. -/
theorem integral_rayleighQuad_uniformSphereMeasure [Nonempty ι] (G : Matrix ι ι ℝ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ ι) 1,
        ⟪(s : EuclideanSpace ℝ ι), G.toEuclideanLin (s : EuclideanSpace ℝ ι)⟫_ℝ
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      G.trace / (Fintype.card ι : ℝ) := by
  have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hd_ne]
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) G)
  have hB : ∀ s : sphere (0 : EuclideanSpace ℝ ι) 1,
      B (s : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) =
        ⟪(s : EuclideanSpace ℝ ι), G.toEuclideanLin (s : EuclideanSpace ℝ ι)⟫_ℝ := fun s ↦ by
    simp [B]
  simp_rw [← hB]
  rw [integral_bilinear_self_uniformSphereMeasure (EuclideanSpace.basisFun ι ℝ) B,
    finrank_euclideanSpace, div_mul_cancel₀ _ hd_ne, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [B, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Matrix.toEuclideanCLM_apply, EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.inner_single_left]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- **Spherical concentration for quadratic forms**: for any nonzero real matrix `G : Matrix ι ι ℝ`
on a nonempty finite index type `ι` of dimension `d = Fintype.card ι` and any `t ≥ 0`,
`(uniformSphereMeasure (EuclideanSpace ℝ ι)).real {s | G.trace / d + t ≤ ⟪s, G s⟫} ≤
  2 * exp (-d * t ^ 2 / (512 * ‖G‖ ^ 2))`. -/
theorem measureReal_rayleighQuad_uniformSphereMeasure_ge_le [Nonempty ι] {G : Matrix ι ι ℝ}
    (hG : G ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ ι)).real
        {s | G.trace / (Fintype.card ι : ℝ) + t ≤
          ⟪(s : EuclideanSpace ℝ ι), G.toEuclideanLin (s : EuclideanSpace ℝ ι)⟫_ℝ} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 / (512 * ‖G‖ ^ 2)) := by
  have hK_pos : 0 < 2 * ‖G‖₊ := mul_pos two_pos (nnNorm_pos.mpr hG)
  have htail := measureReal_uniformSphereMeasure_sub_integral_ge_le_of_lipschitzWith hK_pos
    (lipschitzWith_rayleighQuad_uniformSphereMeasure G) ht
  rw [integral_rayleighQuad_uniformSphereMeasure G, finrank_euclideanSpace] at htail
  have hden : 128 * ((2 * ‖G‖₊ : ℝ≥0) : ℝ) ^ 2 = 512 * ‖G‖ ^ 2 := by
    have : ((2 * ‖G‖₊ : ℝ≥0) : ℝ) = 2 * ‖G‖ := by push_cast; rfl
    rw [this]; ring
  rwa [hden] at htail

/-- **Generic sphere-concentration upper quantile bound for a Rayleigh quotient**: for any real
matrix `G : Matrix ι ι ℝ` on a nonempty finite index type `ι` of dimension `d = Fintype.card ι`
and any `δ ∈ Ioo 0 1`, the `(1 - δ)`-quantile of `s ↦ ⟪s, G s⟫` under
`uniformSphereMeasure (EuclideanSpace ℝ ι)` satisfies
`Q_{1 - δ}(sᵀ G s) ≤ G.trace / d + √512 * ‖G‖ * √(log (2 / δ) / d)`. -/
theorem quantile_rayleighQuad_uniformSphereMeasure_le [Nonempty ι] (G : Matrix ι ι ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((uniformSphereMeasure (EuclideanSpace ℝ ι)).map
        (fun s : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          ⟪(s : EuclideanSpace ℝ ι), G.toEuclideanLin (s : EuclideanSpace ℝ ι)⟫_ℝ)).quantile
        (1 - δ) ≤
      G.trace / (Fintype.card ι : ℝ) +
        Real.sqrt 512 * ‖G‖ * Real.sqrt (Real.log (2 / δ) / (Fintype.card ι : ℝ)) := by
  set d : ℕ := Fintype.card ι
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  set σ := uniformSphereMeasure (EuclideanSpace ℝ ι)
  set q : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun s ↦
    ⟪(s : EuclideanSpace ℝ ι), G.toEuclideanLin (s : EuclideanSpace ℝ ι)⟫_ℝ
  set μq : Measure ℝ := σ.map q
  have hq_cont : Continuous q :=
    continuous_subtypeVal.inner
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) G).continuous.comp continuous_subtypeVal)
  have hq_meas : Measurable q := hq_cont.measurable
  have hprob_μq : IsProbabilityMeasure μq :=
    (Measure.isProbabilityMeasure_map_iff hq_meas.aemeasurable).mpr inferInstance
  set t : ℝ := Real.sqrt 512 * ‖G‖ * Real.sqrt (Real.log (2 / δ) / (d : ℝ))
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by
    rw [one_lt_div hδ0]; linarith)
  have ht_nonneg : 0 ≤ t := by positivity
  rw [Measure.quantile_le_iff μq (by linarith) (by linarith)]
  rw [cdf_eq_real]
  set x : ℝ := G.trace / (d : ℝ) + t
  have hcompl : 1 - δ ≤ μq.real (Iic x) ↔ μq.real (Ioi x) ≤ δ := by
    have hm : MeasurableSet (Iic x) := measurableSet_Iic
    have hcomp := measureReal_compl (μ := μq) hm
    rw [Set.compl_Iic, probReal_univ] at hcomp
    constructor <;> intro h <;> linarith
  rw [hcompl]
  have hIoi : μq.real (Ioi x) = σ.real {s | x < q s} := by
    rw [measureReal_def, Measure.map_apply hq_meas measurableSet_Ioi, measureReal_def]
    rfl
  rw [hIoi]
  by_cases hG_eq : G = 0
  · have htr0 : G.trace = 0 := by simp [hG_eq]
    have ht0 : t = 0 := by simp [t, hG_eq]
    have hx0 : x = 0 := by simp [x, htr0, ht0]
    have hempty : {s | x < q s} = ∅ := by
      ext s
      simp [hx0, q, hG_eq]
    rw [hempty, measureReal_empty]
    exact hδ0.le
  have hsub : {s | x < q s} ⊆ {s | G.trace / (d : ℝ) + t ≤ q s} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    exact hs.le
  refine (measureReal_mono hsub).trans
    ((measureReal_rayleighQuad_uniformSphereMeasure_ge_le hG_eq ht_nonneg).trans ?_)
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_eq
  have hexp : -(d : ℝ) * t ^ 2 / (512 * ‖G‖ ^ 2) = -Real.log (2 / δ) := by
    dsimp [t]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (div_nonneg hlog_pos.le hd_pos.le)]
    field_simp [hG_pos.ne', hd_pos.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
  ring_nf
  exact le_rfl

end RayleighQuadConcentration

end ProbabilityTheory

