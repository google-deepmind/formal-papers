module

public import PaperLib.Probability.SteinMethod.NormalEquation.Basic

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Stein's Characterization of Real Gaussian Measures

Building on `PaperLib.Probability.SteinMethod.NormalEquation.Basic`, this module establishes
forward Stein expectation vanishing under `ProbabilityTheory.gaussianReal`, the Gaussian Stein
identity predicate `ProbabilityTheory.SatisfiesGaussianStein`, Stein's characterization of real
Gaussian measures (including the degenerate `v = 0` Dirac case and general affine scaling), and
non-vacuity witnesses including the symmetric Rademacher obstruction.

## Main declarations

* `ProbabilityTheory.integral_gaussianSteinOp_gaussianReal`,
  `ProbabilityTheory.integral_normalSteinOp_gaussianReal`: forward Stein expectation vanishing.
* `ProbabilityTheory.SatisfiesGaussianStein`,
  `ProbabilityTheory.satisfiesGaussianStein_gaussianReal`: Gaussian Stein identity predicate and
  Gaussian satisfaction.
* `ProbabilityTheory.eq_gaussianReal_iff_satisfiesGaussianStein`,
  `ProbabilityTheory.eq_gaussianReal_iff_integral_gaussianSteinOp_eq_zero`,
  `ProbabilityTheory.eq_gaussianReal_zero_one_iff_integral_normalSteinOp_eq_zero`: Stein's
  characterization of real Gaussian measures.
* `ProbabilityTheory.not_satisfiesGaussianStein_rademacher`,
  `ProbabilityTheory.exists_satisfiesGaussianStein`,
  `ProbabilityTheory.exists_not_satisfiesGaussianStein`: positive and negative non-vacuity
  witnesses.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory
/-! ### Stein's Characterization of Real Gaussian Measures -/
section GaussianCharacterization
/-- Forward Stein expectation vanishing under `gaussianReal m v`. -/
theorem integral_gaussianSteinOp_gaussianReal (m : ℝ) (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hxf : Integrable (fun x ↦ (x - m) * f x) (gaussianReal m v))
    (hdf : Integrable (deriv f) (gaussianReal m v)) :
    ∫ x, gaussianSteinOp m v f x ∂gaussianReal m v = 0 := by
  simp only [gaussianSteinOp_def]
  rw [integral_sub (hdf.const_mul (v : ℝ)) hxf, integral_const_mul,
    TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal m v f hf hxf hdf,
    sub_self]

/-- Standard-normal forward Stein expectation vanishing under `gaussianReal 0 1`. -/
theorem integral_normalSteinOp_gaussianReal {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ x * f x) (gaussianReal 0 1))
    (hdf : Integrable (deriv f) (gaussianReal 0 1)) :
    ∫ x, normalSteinOp f x ∂gaussianReal 0 1 = 0 := by
  simpa only [gaussianSteinOp_zero_one] using
    integral_gaussianSteinOp_gaussianReal 0 1 hf (by simpa using hxf) hdf

/-- A Borel measure `μ` on `ℝ` satisfies the `(m, v)`-Gaussian Stein identity if `id` is
`μ`-integrable and `∫ x, gaussianSteinOp m v f x ∂μ = 0` for bounded `f ∈ C¹` with `f'` bounded. -/
def SatisfiesGaussianStein (m : ℝ) (v : ℝ≥0) (μ : Measure ℝ) : Prop :=
  Integrable id μ ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ x, gaussianSteinOp m v f x ∂μ = 0

/-- Definitional equation for the Gaussian Stein identity predicate `SatisfiesGaussianStein`. -/
lemma satisfiesGaussianStein_def (m : ℝ) (v : ℝ≥0) (μ : Measure ℝ) :
    SatisfiesGaussianStein m v μ = (Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, gaussianSteinOp m v f x ∂μ = 0) := rfl

/-- Unfolding characterization of `SatisfiesGaussianStein m v μ`. -/
@[simp, grind =] theorem satisfiesGaussianStein_iff {m : ℝ} {v : ℝ≥0} {μ : Measure ℝ} :
    SatisfiesGaussianStein m v μ ↔ Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, gaussianSteinOp m v f x ∂μ = 0 := Iff.rfl

/-- Every real Gaussian measure `gaussianReal m v` satisfies `SatisfiesGaussianStein m v`. -/
theorem satisfiesGaussianStein_gaussianReal (m : ℝ) (v : ℝ≥0) :
    SatisfiesGaussianStein m v (gaussianReal m v) := by
  refine ⟨(TauCeti.Probability.integrable_abs_gaussianReal m v).mono'
    measurable_id.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl), ?_⟩
  rintro f hf ⟨A, hA⟩ ⟨B, hB⟩
  exact integral_gaussianSteinOp_gaussianReal m v hf.differentiable_one
    ((((TauCeti.Probability.integrable_abs_gaussianReal m v).add
      (integrable_const |m|)).mul_const A).mono'
      (((continuous_id.sub continuous_const).mul hf.continuous).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_sub x m) (hA x) (abs_nonneg _)
          (add_nonneg (abs_nonneg x) (abs_nonneg m))))
    (Integrable.of_bound (hf.continuous_deriv le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x))

private lemma eq_gaussianReal_zero_one_of_satisfiesGaussianStein {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : SatisfiesGaussianStein 0 1 ν) : ν = gaussianReal 0 1 := by
  obtain ⟨_, hν_stein⟩ := hν
  have hexpect_eq : ∀ h : ℝ → ℝ, Continuous h → (∃ B, ∀ u, |h u| ≤ B) →
      ∫ y, h y ∂ν = ∫ z, h z ∂gaussianReal 0 1 := by
    rintro h hcont ⟨B, hB⟩
    have hh_ν : Integrable h ν := Integrable.of_bound hcont.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
    have hh_γ : Integrable h (gaussianReal 0 1) := Integrable.of_bound hcont.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
    have hzero := hν_stein (normalSteinSol h) (contDiff_one_normalSteinSol hcont hh_γ)
      ⟨2 * sqrt (π / 2) * B, abs_normalSteinSol_le_of_abs_le hcont hB⟩
      ⟨4 * B, abs_deriv_normalSteinSol_le_of_abs_le hcont hB⟩
    simp_rw [gaussianSteinOp_zero_one, normalSteinOp_normalSteinSol hcont hh_γ] at hzero
    rw [integral_sub hh_ν (integrable_const _), integral_const] at hzero
    simp only [probReal_univ, one_smul] at hzero; linarith
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, charFun_apply_real]
  have hexp_eq : ∀ μ : Measure ℝ, [IsProbabilityMeasure μ] →
      (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ) =
        ((∫ y, cos (t * y) ∂μ : ℝ) : ℂ) + ((∫ y, sin (t * y) ∂μ : ℝ) : ℂ) * Complex.I := by
    intro μ _
    have hc_int : Integrable (fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ)) μ :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ cos (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_cos_le_one (t * y))).ofReal
    have hs_int : Integrable (fun y : ℝ ↦ ((sin (t * y) : ℝ) : ℂ)) μ :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ sin (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_sin_le_one (t * y))).ofReal
    rw [show (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ) + ((sin (t * y) : ℝ) : ℂ) * Complex.I
        from funext fun y ↦ by
      rw [show (t : ℂ) * (y : ℂ) * Complex.I = (((t * y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin],
      integral_add hc_int (hs_int.mul_const Complex.I), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  rw [hexp_eq ν, hexp_eq (gaussianReal 0 1),
    hexpect_eq (fun y ↦ cos (t * y)) (by fun_prop) ⟨1, fun y ↦ abs_cos_le_one (t * y)⟩,
    hexpect_eq (fun y ↦ sin (t * y)) (by fun_prop) ⟨1, fun y ↦ abs_sin_le_one (t * y)⟩]

/-- **Stein's Characterization of Real Gaussian Measures** (`SatisfiesGaussianStein` form). -/
theorem eq_gaussianReal_iff_satisfiesGaussianStein {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) (v : ℝ≥0) : μ = gaussianReal m v ↔ SatisfiesGaussianStein m v μ := by
  refine ⟨fun h ↦ h ▸ satisfiesGaussianStein_gaussianReal m v, fun ⟨hid, hstein⟩ ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · let f : ℝ → ℝ := fun x ↦ arctan (x - m)
    have hf_hd : ∀ x, HasDerivAt f ((1 + (x - m) ^ 2)⁻¹) x := fun x ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_arctan (x - m)).comp x ((hasDerivAt_id x).sub_const m)
    have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf_hd x).differentiableAt,
      (funext fun x ↦ (hf_hd x).deriv) ▸
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀
          fun x ↦ by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, id_eq]; positivity⟩
    have hzero := hstein f hf_c1 ⟨π / 2, fun x ↦ (abs_arctan_lt_pi_div_two (x - m)).le⟩
      ⟨1, fun x ↦ by
        rw [(hf_hd x).deriv, abs_of_pos (inv_pos.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x - m)])⟩
    simp only [gaussianSteinOp_zero_var] at hzero
    have hint_nn : Integrable (fun x ↦ (x - m) * arctan (x - m)) μ :=
      ((hid.sub (integrable_const m)).norm.const_mul (π / 2)).mono'
        (((continuous_id.sub continuous_const).mul
          (continuous_arctan.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs]
          linarith [mul_le_mul_of_nonneg_left (abs_arctan_lt_pi_div_two (x - m)).le
            (abs_nonneg (x - m))])
    have hzero' : ∫ x, (x - m) * arctan (x - m) ∂μ = 0 := by
      rw [show (fun x ↦ -(x - m) * f x) = fun x ↦ -((x - m) * arctan (x - m)) from
        funext fun _ ↦ by dsimp only [f]; ring, integral_neg] at hzero; linarith
    have hae_eq : ∀ᵐ x ∂μ, x = m :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦
        (le_or_gt (x - m) 0).elim
          (fun hxm ↦ mul_nonneg_of_nonpos_of_nonpos hxm (arctan_le_zero.mpr hxm))
          fun hxm ↦ mul_nonneg hxm.le (arctan_pos.mpr hxm).le) hint_nn).mp hzero').mono fun x hx ↦
        (mul_eq_zero.mp hx).elim (by intro; linarith)
          fun h2 ↦ by linarith [arctan_eq_zero_iff.mp h2]
    rw [gaussianReal_zero_var]; refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply_real, charFun_apply_real, integral_dirac]
    have hcongr : (∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ) =
        ∫ _x, Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I) ∂μ :=
      integral_congr_ae (hae_eq.mono fun x hx ↦ by rw [hx])
    rw [hcongr, integral_const]; simp
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set σ : ℝ := sqrt (v : ℝ); have hσ_pos : 0 < σ := sqrt_pos.mpr hv_pos
    have hσ_sq : σ ^ 2 = (v : ℝ) := sq_sqrt hv_pos.le
    let T : ℝ → ℝ := fun x ↦ (x - m) / σ; let ν : Measure ℝ := μ.map T
    have hT_meas : Measurable T := by dsimp only [T]; fun_prop
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      dsimp only [ν]; rw [Measure.map_apply hT_meas MeasurableSet.univ]; simp⟩
    have hν_stein : SatisfiesGaussianStein 0 1 ν := by
      refine ⟨(integrable_map_measure aestronglyMeasurable_id hT_meas.aemeasurable).mpr
        (((hid.sub (integrable_const m)).div_const σ).congr (ae_of_all _ fun _ ↦ rfl)), ?_⟩
      rintro g hg ⟨A, hA⟩ ⟨B, hB⟩; let f : ℝ → ℝ := fun x ↦ σ⁻¹ * g (T x)
      have hT_hd : ∀ x, HasDerivAt T σ⁻¹ x := fun x ↦
        (((hasDerivAt_id' x).sub_const m).div_const σ).congr_deriv (by ring)
      have hf_hd : ∀ x, HasDerivAt f (σ⁻¹ ^ 2 * deriv g (T x)) x := fun x ↦
        (((hg.differentiable_one (T x)).hasDerivAt.comp x (hT_hd x)).const_mul σ⁻¹).congr_deriv
          (by ring)
      have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
        ⟨fun x ↦ (hf_hd x).differentiableAt, (funext fun x ↦ (hf_hd x).deriv) ▸
          continuous_const.mul ((hg.continuous_deriv le_rfl).comp (by dsimp only [T]; fun_prop))⟩
      have hzero := hstein f hf_c1
        ⟨σ⁻¹ * A, fun x ↦ by
          dsimp only [f]; rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
          exact mul_le_mul_of_nonneg_left (hA _) (inv_nonneg.mpr hσ_pos.le)⟩
        ⟨σ⁻¹ ^ 2 * B, fun x ↦ by
          rw [(hf_hd x).deriv, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ_pos) 2)]
          exact mul_le_mul_of_nonneg_left (hB _) (by positivity)⟩
      rw [integral_map hT_meas.aemeasurable (gaussianSteinOp_def 0 1 g ▸
        ((continuous_const.mul (hg.continuous_deriv le_rfl)).sub
          ((continuous_id.sub continuous_const).mul hg.continuous)).aestronglyMeasurable)]
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hzero
      simp only [gaussianSteinOp_apply, NNReal.coe_one, one_mul, sub_zero, (hf_hd x).deriv, f, T]
      rw [← hσ_sq]; field_simp [hσ_pos.ne']
    have hrec : ν.map (fun y ↦ m + σ * y) = μ := by
      dsimp only [ν]; rw [Measure.map_map (by fun_prop) hT_meas,
        show (fun y ↦ m + σ * y) ∘ T = id from funext fun x ↦ by
          dsimp only [Function.comp_apply, T, id_eq]; field_simp [hσ_pos.ne']; ring,
        Measure.map_id]
    rw [← hrec, eq_gaussianReal_zero_one_of_satisfiesGaussianStein hν_stein,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]; congr 1; ext; simp [hσ_sq]

/-- **Stein's Characterization of Real Gaussian Measures** (explicit integral form). -/
theorem eq_gaussianReal_iff_integral_gaussianSteinOp_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (m : ℝ) (v : ℝ≥0) :
    μ = gaussianReal m v ↔ Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, gaussianSteinOp m v f x ∂μ = 0 :=
  eq_gaussianReal_iff_satisfiesGaussianStein m v

/-- **Stein's Standard-Normal Characterization**. -/
theorem eq_gaussianReal_zero_one_iff_integral_normalSteinOp_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    μ = gaussianReal 0 1 ↔ Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, normalSteinOp f x ∂μ = 0 := by
  simpa only [gaussianSteinOp_zero_one] using
    eq_gaussianReal_iff_integral_gaussianSteinOp_eq_zero (μ := μ) 0 1

/-- Negative witness: the symmetric Rademacher law fails `SatisfiesGaussianStein 0 1`. -/
theorem not_satisfiesGaussianStein_rademacher :
    ¬ SatisfiesGaussianStein 0 1
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
  let μ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← one_div]
    exact ENNReal.add_halves 1⟩
  intro hstein
  have heq : μ = gaussianReal 0 1 := (eq_gaussianReal_iff_satisfiesGaussianStein 0 1).mpr hstein
  have hmass_μ : μ {1} = 2⁻¹ := by
    dsimp only [μ]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), show (-1 : ℝ) ≠ 1 by norm_num]
  have hmass_γ : gaussianReal 0 1 {1} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton (1 : ℝ)
  rw [heq, hmass_γ] at hmass_μ
  exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hmass_μ.symm

/-- Positive non-vacuity witness for `SatisfiesGaussianStein`. -/
theorem exists_satisfiesGaussianStein (m : ℝ) (v : ℝ≥0) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ SatisfiesGaussianStein m v μ :=
  ⟨gaussianReal m v, inferInstance, satisfiesGaussianStein_gaussianReal m v⟩

/-- Negative non-vacuity witness for `SatisfiesGaussianStein` with mean `0` and variance `1`. -/
theorem exists_not_satisfiesGaussianStein :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable id μ ∧
      ∫ x, x ∂μ = 0 ∧ ∫ x, x ^ 2 ∂μ = 1 ∧ ¬ SatisfiesGaussianStein 0 1 μ := by
  let μ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← one_div]
    exact ENNReal.add_halves 1⟩
  have hdir : ∀ (g : ℝ → ℝ) (a : ℝ), Integrable g (Measure.dirac a) :=
    fun _ _ ↦ integrable_dirac (by simp)
  have h2_lt : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  refine ⟨μ, hprob, ((hdir id _).smul_measure h2_lt).add_measure ((hdir id _).smul_measure h2_lt),
    ?_, ?_, not_satisfiesGaussianStein_rademacher⟩
  · change ∫ x, id x ∂μ = 0; dsimp only [μ]
    rw [integral_add_measure ((hdir id _).smul_measure h2_lt) ((hdir id _).smul_measure h2_lt),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  · dsimp only [μ]
    rw [integral_add_measure ((hdir _ _).smul_measure h2_lt) ((hdir _ _).smul_measure h2_lt),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_inv]
end GaussianCharacterization
end ProbabilityTheory
