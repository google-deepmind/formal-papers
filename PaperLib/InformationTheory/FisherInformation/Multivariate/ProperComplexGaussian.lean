module

public import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multivariate Gaussian Fréchet Chain Rule and Slepian–Bangs Fisher Information

This module develops pushforward functoriality of score operators under measurable equivalences,
the nonlinear Fréchet chain rule for isotropic multivariate Gaussians, and the Slepian–Bangs
score operator and Fisher information formulas for isotropic proper complex Gaussian location
families (Slepian 1954; Bangs 1971; Kay 1993; Stoica–Moses 2005).

## Main declarations

- `InformationTheory.scoreOpMapEquiv`, `HasDirectionalScoreAt.map_measurableEquiv`,
  `HasLinearScoreOpAt.map_measurableEquiv`, `fisherBilin_scoreOpMapEquiv`,
  `fisherMatrix_scoreOpMapEquiv`: transport of score operators and Fisher information.
- `ProbabilityTheory.hasDirectionalScoreAt_multivariateGaussian_one_fderiv`,
  `ProbabilityTheory.hasLinearScoreOpAt_multivariateGaussian_one_fderiv`: Fréchet chain rule.
- `ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian`,
  `InformationTheory.properComplexGaussianIsotropicScoreOp`,
  `InformationTheory.hasLinearScoreOpAt_properComplexGaussian_isotropic`,
  `InformationTheory.fisherBilin_properComplexGaussianIsotropicScoreOp`,
  `InformationTheory.fisherMatrix_properComplexGaussianIsotropicScoreOp`,
  `InformationTheory.exists_properComplexGaussian_fisherMatrix_fin2`: Slepian–Bangs formulas.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace Matrix

/-! ### Pushforward Functoriality Under Measurable Equivalences -/

namespace InformationTheory

section MapEquiv

/-- The inverse of a measurable equivalence `e : Ω₁ ≃ᵐ Ω₂` is measure-preserving from `μ.map e`
to `μ`. -/
lemma measurePreserving_symm_map {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) :
    MeasurePreserving e.symm (μ.map e) μ :=
  ⟨e.symm.measurable, by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩

private lemma dqmRemainderSq_map_measurableEquiv {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P Q : Measure Ω₁) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (e : Ω₁ ≃ᵐ Ω₂) (t : ℝ) (u : Lp ℝ 2 P) (hmp : MeasurePreserving e.symm (P.map e) P) :
    MeasureTheory.dqmRemainderSq (P.map e) (Q.map e) t (Lp.compMeasurePreserving e.symm hmp u) =
      MeasureTheory.dqmRemainderSq P Q t u := by
  let w : Lp ℝ 2 (P.map e) := Lp.compMeasurePreserving e.symm hmp u
  let μ := P + Q
  have hmap_add : P.map e + Q.map e = μ.map e := (Measure.map_add P Q e.measurable).symm
  have hf_meas : AEStronglyMeasurable (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
        √(((P.map e).rnDeriv (μ.map e) y).toReal) -
          (t / 2) * w y * √(((P.map e).rnDeriv (μ.map e) y).toReal)) ^ 2) (μ.map e) :=
    (hmap_add ▸
      MeasureTheory.integrable_dqmIntegrand (P.map e) (Q.map e) t w).aestronglyMeasurable
  rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
  change (∫ y, (√(((Q.map e).rnDeriv (P.map e + Q.map e) y).toReal) -
      √(((P.map e).rnDeriv (P.map e + Q.map e) y).toReal) -
      (t / 2) * w y * √(((P.map e).rnDeriv (P.map e + Q.map e) y).toReal)) ^ 2
        ∂(P.map e + Q.map e)) =
    ∫ x, (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
      (t / 2) * u x * √((P.rnDeriv μ x).toReal)) ^ 2 ∂μ
  rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
  have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P] u := by
    filter_upwards [(ae_map_iff e.measurable.aemeasurable (measurableSet_eq_fun w.val.measurable
      (u.val.measurable.comp e.symm.measurable))).mp (Lp.coeFn_compMeasurePreserving u hmp)]
      with x hx; simpa using hx
  refine integral_congr_ae ?_
  filter_upwards [e.measurableEmbedding.rnDeriv_map P μ, e.measurableEmbedding.rnDeriv_map Q μ,
    Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
  rw [hPx, hQx]; by_cases h0 : P.rnDeriv μ x = 0 <;> simp [h0, hwx]

/-- Pushforward of a continuous linear score operator `S : E →L[ℝ] Lp ℝ 2 μ` along a measurable
equivalence `e : Ω₁ ≃ᵐ Ω₂`, defined by precomposition with `e.symm` on `Lp ℝ 2`. -/
noncomputable def scoreOpMapEquiv {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : E →L[ℝ] Lp ℝ 2 μ) : E →L[ℝ] Lp ℝ 2 (μ.map e) :=
  (MeasureTheory.Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) e.symm
    (measurePreserving_symm_map μ e)).toContinuousLinearMap.comp S

/-- Definitional unfolding of `scoreOpMapEquiv`. -/
lemma scoreOpMapEquiv_def {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : E →L[ℝ] Lp ℝ 2 μ) :
    scoreOpMapEquiv e S = (MeasureTheory.Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) e.symm
      (measurePreserving_symm_map μ e)).toContinuousLinearMap.comp S := by rfl

/-- Evaluation of `scoreOpMapEquiv e S` on a direction `v : E`. -/
@[simp, grind =]
theorem scoreOpMapEquiv_apply {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    scoreOpMapEquiv e S v =
      Lp.compMeasurePreserving e.symm (measurePreserving_symm_map μ e) (S v) := by rfl

/-- Almost-everywhere pointwise representation of `scoreOpMapEquiv e S v` under `μ.map e`. -/
theorem scoreOpMapEquiv_ae_eq {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    (scoreOpMapEquiv e S v : Ω₂ → ℝ) =ᵐ[μ.map e] fun y ↦ (S v) (e.symm y) :=
  Lp.coeFn_compMeasurePreserving (S v) (measurePreserving_symm_map μ e)

/-- Inner-product preservation for `scoreOpMapEquiv e S`. -/
theorem inner_scoreOpMapEquiv {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    ⟪scoreOpMapEquiv e S v, scoreOpMapEquiv e S w⟫_ℝ = ⟪S v, S w⟫_ℝ :=
  (MeasureTheory.Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) e.symm
    (measurePreserving_symm_map μ e)).inner_map_map (S v) (S w)

/-- Transport of directional quadratic-mean differentiability under a measurable equivalence
`e : Ω₁ ≃ᵐ Ω₂`. -/
private theorem HasDirectionalScoreAt.map_measurableEquiv {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Measure Ω₁} {θ v : E} {u : Lp ℝ 2 (P θ)}
    (hP : HasDirectionalScoreAt P θ v u) (e : Ω₁ ≃ᵐ Ω₂) :
    HasDirectionalScoreAt (fun η ↦ (P η).map e) θ v
      (Lp.compMeasurePreserving e.symm (measurePreserving_symm_map (P θ) e) u) := by
  obtain ⟨hP₀, hP_ev, hP_lim⟩ := hasDirectionalScoreAt_iff.mp hP
  have : IsProbabilityMeasure (P θ) := hP₀
  rw [hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, hP_ev.mono fun t ht ↦ by have := ht; exact inferInstance,
    hP_lim.congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds hP_ev] with t ht
  have : IsProbabilityMeasure (P (θ + t • v)) := ht
  rw [dqmRemainderSq_map_measurableEquiv (P θ) (P (θ + t • v)) e t u]

/-- Transport of continuous linear score operators under a measurable equivalence
`e : Ω₁ ≃ᵐ Ω₂`. -/
private theorem HasLinearScoreOpAt.map_measurableEquiv {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Measure Ω₁} {θ : E} {S : E →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (e : Ω₁ ≃ᵐ Ω₂) :
    HasLinearScoreOpAt (fun η ↦ (P η).map e) θ (scoreOpMapEquiv e S) :=
  hasLinearScoreOpAt_iff.mpr fun v ↦ (hasLinearScoreOpAt_iff.mp hP v).map_measurableEquiv e

/-- Invariance of the Fisher information bilinear form under measurable equivalence transport. -/
@[simp]
theorem fisherBilin_scoreOpMapEquiv {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : E →L[ℝ] Lp ℝ 2 μ) :
    fisherBilin (scoreOpMapEquiv e S) = fisherBilin S := by
  ext v w; rw [fisherBilin_apply, fisherBilin_apply, inner_scoreOpMapEquiv]

/-- Invariance of the coordinate Fisher information matrix under measurable equivalence
transport. -/
@[simp]
theorem fisherMatrix_scoreOpMapEquiv {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω₁}
    (e : Ω₁ ≃ᵐ Ω₂) (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    fisherMatrix (scoreOpMapEquiv e S) = fisherMatrix S := by
  ext i j; rw [fisherMatrix_apply, fisherMatrix_apply, inner_scoreOpMapEquiv]

end MapEquiv

end InformationTheory

/-! ### Nonlinear Fréchet Chain Rule on Isotropic Multivariate Gaussians -/

namespace ProbabilityTheory

section MultivariateGaussianFDeriv

private lemma volume_ac_multivariateGaussian_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) :
    (volume : Measure (EuclideanSpace ℝ κ)) ≪ multivariateGaussian μ 1 := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    TauCeti.Probability.multivariateGaussianPDF_def]
  exact absolutelyContinuous_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ 1).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_pos
      Matrix.PosDef.one.det_pos μ))

private lemma multivariateGaussianPDFReal_one_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (η y : EuclideanSpace ℝ κ) :
    TauCeti.Probability.multivariateGaussianPDFReal η 1 y =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Real.exp (-‖y - η‖ ^ 2 / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp [Matrix.toLpLin_one]

private lemma abs_exp_sub_one_sub_le (z : ℝ) :
    |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 2
  have hsum : ∑ m ∈ Finset.range 2, (z : ℂ) ^ m / m.factorial = 1 + (z : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, ← sub_sub] at h
  have hlhs : ‖Complex.exp (z : ℂ) - 1 - (z : ℂ)‖ = |Real.exp z - 1 - z| := by
    rw [show Complex.exp (z : ℂ) - 1 - (z : ℂ) = ((Real.exp z - 1 - z : ℝ) : ℂ) by
      push_cast; simp, Complex.norm_real, Real.norm_eq_abs]
  simpa [hlhs, Complex.norm_real, Real.norm_eq_abs] using h

private lemma abs_inner_le_norm_mul_sum_abs {κ : Type*} [Fintype κ]
    (u x : EuclideanSpace ℝ κ) : |⟪u, x⟫_ℝ| ≤ ‖u‖ * ∑ k : κ, |x k| := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  calc |∑ k : κ, u k * x k| ≤ ∑ k : κ, |u k * x k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : κ, |u k| * |x k| := by simp_rw [abs_mul]
    _ ≤ ∑ k : κ, ‖u‖ * |x k| := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k) (abs_nonneg _)
    _ = ‖u‖ * ∑ k : κ, |x k| := by rw [Finset.mul_sum]

private lemma integrable_exp_mul_sum_abs_multivariateGaussian {κ : Type*} [Fintype κ]
    [DecidableEq κ] (μ : EuclideanSpace ℝ κ) (c₀ : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ κ ↦
        TauCeti.Probability.multivariateGaussianPDFReal μ 1 y *
          Real.exp (c₀ * ∑ k : κ, |y k - μ k|)) volume := by
  let θ : Finset κ → EuclideanSpace ℝ κ :=
    fun t ↦ WithLp.toLp 2 (fun k ↦ if k ∈ t then c₀ else -c₀)
  have hexp_term : ∀ t : Finset κ,
      Integrable (fun y : EuclideanSpace ℝ κ ↦ Real.exp ⟪θ t, y - μ⟫_ℝ)
        (multivariateGaussian μ 1) := fun t ↦ by
    have h1 : (1 : ℝ) ∈ integrableExpSet (fun y ↦ ⟪θ t, y⟫_ℝ) (multivariateGaussian μ 1) := by
      rw [TauCeti.Probability.integrableExpSet_inner_multivariateGaussian]; exact Set.mem_univ 1
    rw [show (fun y : EuclideanSpace ℝ κ ↦ Real.exp ⟪θ t, y - μ⟫_ℝ) =
        fun y ↦ Real.exp (-⟪θ t, μ⟫_ℝ) * Real.exp (1 * ⟪θ t, y⟫_ℝ) by
      ext y; rw [← Real.exp_add, inner_sub_right]; ring_nf]
    exact h1.const_mul _
  have hmaj_s : ∀ s : Finset (Finset κ),
      Integrable (fun y : EuclideanSpace ℝ κ ↦ ∑ t ∈ s, Real.exp ⟪θ t, y - μ⟫_ℝ)
        (multivariateGaussian μ 1) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simp) fun t s ht hs ↦ ?_
    simp_rw [Finset.sum_insert ht]; exact (hexp_term t).add hs
  have hg_int : Integrable (fun y : EuclideanSpace ℝ κ ↦
      Real.exp (c₀ * ∑ k : κ, |y k - μ k|)) (multivariateGaussian μ 1) := by
    refine (hmaj_s (Finset.univ : Finset κ).powerset).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    let x : EuclideanSpace ℝ κ := y - μ
    calc Real.exp (c₀ * ∑ k : κ, |x k|) = ∏ k : κ, Real.exp (c₀ * |x k|) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ k : κ, (Real.exp (c₀ * x k) + Real.exp (-c₀ * x k)) :=
          Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦ by
            rcases abs_choice (x k) with h | h
            · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
            · rw [h, show c₀ * -x k = -c₀ * x k by ring]
              exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ = ∑ t ∈ (Finset.univ : Finset κ).powerset, Real.exp ⟪θ t, x⟫_ℝ := by
          rw [Finset.prod_add]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1
          rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, θ]
          rw [← Finset.sum_add_sum_compl t (fun k ↦ (if k ∈ t then c₀ else -c₀) * x k),
            Finset.compl_eq_univ_sdiff]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
            (Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_sdiff.mp hk).2])
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF μ 1)
      (ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top μ 1 y)] at hg_int
  refine hg_int.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm]

private lemma dqmRemainderSq_multivariateGaussian_one_gen {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ u w : EuclideanSpace ℝ κ) (t : ℝ) :
    t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (multivariateGaussian μ 1)
        (multivariateGaussian (μ + u) 1) t
        (PaperLib.ProbabilityTheory.gaussianLocationScoreOp μ w) =
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal μ 1 y *
        (t⁻¹ * (Real.exp ((⟪u, y - μ⟫_ℝ - ‖u‖ ^ 2 / 2) / 2) - 1 -
          t * ⟪w, y - μ⟫_ℝ / 2)) ^ 2 ∂volume := by
  let a : EuclideanSpace ℝ κ → ℝ := fun y ↦ ⟪u, y - μ⟫_ℝ
  let c : EuclideanSpace ℝ κ → ℝ := fun y ↦ ⟪w, y - μ⟫_ℝ
  let p : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ :=
    fun η y ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 y
  have hac : ∀ η : EuclideanSpace ℝ κ, multivariateGaussian η 1 ≪ volume := fun η ↦ by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one η]
    exact withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (hac μ) (hac (μ + u)), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one μ,
    TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one (μ + u),
    (volume_ac_multivariateGaussian_one μ).ae_le
      (PaperLib.ProbabilityTheory.gaussianLocationScoreOp_ae_eq μ w)]
    with y hμ ht hu
  rw [hμ, ht, TauCeti.Probability.toReal_multivariateGaussianPDF,
    TauCeti.Probability.toReal_multivariateGaussianPDF, hu,
    PaperLib.ProbabilityTheory.gaussianLocationScoreFun_apply]
  have hpμ_nn : 0 ≤ p μ y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ 1 y
  have hnorm : ‖y - (μ + u)‖ ^ 2 = ‖y - μ‖ ^ 2 - 2 * a y + ‖u‖ ^ 2 := by
    dsimp [a]; rw [show y - (μ + u) = (y - μ) - u by abel, norm_sub_sq_real, real_inner_comm]
  have hp_ratio : p (μ + u) y = p μ y * Real.exp (a y - ‖u‖ ^ 2 / 2) := by
    dsimp [p]; rw [multivariateGaussianPDFReal_one_apply, multivariateGaussianPDFReal_one_apply,
      hnorm, show -(‖y - μ‖ ^ 2 - 2 * a y + ‖u‖ ^ 2) / 2 =
        -‖y - μ‖ ^ 2 / 2 + (a y - ‖u‖ ^ 2 / 2) by ring, Real.exp_add]; ring
  have hsqrt_ratio : √(p (μ + u) y) = √(p μ y) * Real.exp ((a y - ‖u‖ ^ 2 / 2) / 2) := by
    rw [hp_ratio, Real.sqrt_mul hpμ_nn]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  change t⁻¹ ^ 2 * (√(p (μ + u) y) - √(p μ y) - (t / 2) * c y * √(p μ y)) ^ 2 =
    p μ y * (t⁻¹ * (Real.exp ((a y - ‖u‖ ^ 2 / 2) / 2) - 1 - t * c y / 2)) ^ 2
  rw [show √(p (μ + u) y) - √(p μ y) - (t / 2) * c y * √(p μ y) =
      √(p μ y) * (Real.exp ((a y - ‖u‖ ^ 2 / 2) / 2) - 1 - t * c y / 2) by
    rw [hsqrt_ratio]; ring, mul_pow, Real.sq_sqrt hpμ_nn]; ring

private lemma sq_fderiv_gaussian_ratio_le {κ : Type*} [Fintype κ]
    {Δ w x : EuclideanSpace ℝ κ} {t C₁ : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1)
    (hdiff : ‖t⁻¹ • Δ - w‖ ≤ 1) (hslope : ‖t⁻¹ • Δ‖ ≤ C₁) (hC₁ : 1 ≤ C₁) :
    (t⁻¹ * (Real.exp ((⟪Δ, x⟫_ℝ - ‖Δ‖ ^ 2 / 2) / 2) - 1 - t * ⟪w, x⟫_ℝ / 2)) ^ 2 ≤
      216 * Real.exp (2 * C₁ ^ 2 + 1) * Real.exp (2 * C₁ * ∑ k : κ, |x k|) := by
  set S : ℝ := ∑ k : κ, |x k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set R : ℝ := C₁ * S + C₁ ^ 2 + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; nlinarith only [hC₁, hS_nn]
  have hR24 : R ^ 2 ≤ R ^ 4 :=
    (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hR_ge1] : (1 : ℝ) ≤ R ^ 2)).trans_eq
      (by ring)
  have h_of_abs_le : ∀ {X : ℝ}, |X| ≤ R →
      X ^ 2 ≤ R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S)) := fun {X} hX ↦
    (((sq_abs X).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hX 2)).trans hR24).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (sq_nonneg _))
        (Real.one_le_exp (mul_nonneg (by linarith only [hC₁]) hS_nn))))
  have hΔ_norm : ‖Δ‖ ≤ C₁ := by
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    exact (mul_le_mul_of_nonneg_left hslope ht_pos.le |>.trans_eq' (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]; field_simp [ht_pos.ne'])).trans
      ((mul_le_mul_of_nonneg_right ht1 (by linarith only [hC₁])).trans_eq (one_mul C₁))
  set z : ℝ := (⟪Δ, x⟫_ℝ - ‖Δ‖ ^ 2 / 2) / 2
  set A : ℝ := t⁻¹ * (Real.exp z - 1 - z)
  set B : ℝ := ⟪t⁻¹ • Δ - w, x⟫_ℝ / 2
  set C : ℝ := -(t⁻¹ * ‖Δ‖ ^ 2 / 4)
  have hid : t⁻¹ * (Real.exp z - 1 - t * ⟪w, x⟫_ℝ / 2) = A + B + C := by
    dsimp [A, B, C, z]; rw [inner_sub_left, real_inner_smul_left]; field_simp [ht0]; ring
  have hz_abs : 2 * |z| ≤ C₁ * S + C₁ ^ 2 := by
    rw [show 2 * |z| = |⟪Δ, x⟫_ℝ - ‖Δ‖ ^ 2 / 2| by
      dsimp [z]; rw [← abs_of_pos (by positivity : (0 : ℝ) < 2), ← abs_mul]; congr 1; ring]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_inner_le_norm_mul_sum_abs Δ x).trans (mul_le_mul_of_nonneg_right hΔ_norm hS_nn))
      (by rw [abs_of_nonneg (by positivity)]; nlinarith only [hΔ_norm, norm_nonneg Δ]))
  have hA2 : A ^ 2 ≤ R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S)) := by
    set q : ℝ := ⟪t⁻¹ • Δ, x⟫_ℝ / 2 - t * ‖t⁻¹ • Δ‖ ^ 2 / 4
    have hz_val : z = t * q := by
      dsimp [z, q]
      rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs]
      field_simp [ht0]; ring
    have hq_le : |q| ≤ R := by
      have hq1 : |⟪t⁻¹ • Δ, x⟫_ℝ / 2| ≤ C₁ * S := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        have h1 := (abs_inner_le_norm_mul_sum_abs (t⁻¹ • Δ) x).trans
          (mul_le_mul_of_nonneg_right hslope hS_nn)
        linarith only [h1, abs_nonneg ⟪t⁻¹ • Δ, x⟫_ℝ]
      have hq2 : |t * ‖t⁻¹ • Δ‖ ^ 2 / 4| ≤ C₁ ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
          abs_of_nonneg (sq_nonneg ‖t⁻¹ • Δ‖)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hslope 2
        nlinarith only [ht1, hsq, abs_nonneg t, sq_nonneg ‖t⁻¹ • Δ‖]
      exact (abs_sub _ _).trans ((add_le_add hq1 hq2).trans (by dsimp [R]; linarith))
    have hA_le : |A| ≤ |t| * q ^ 2 * Real.exp |z| := by
      dsimp [A]; rw [abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le z) (by positivity)).trans_eq
        (by rw [hz_val, mul_pow]; field_simp [abs_ne_zero.mpr ht0]; rw [sq_abs])
    calc A ^ 2 ≤ (|t| * q ^ 2 * Real.exp |z|) ^ 2 :=
          (sq_abs A).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hA_le 2)
      _ = t ^ 2 * q ^ 4 * Real.exp (2 * |z|) := by
          rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← Real.exp_natCast_mul]; ring_nf
      _ ≤ 1 * R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S)) := by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht1, sq_abs t, abs_nonneg t]
          have hq4 : q ^ 4 ≤ R ^ 4 :=
            (by decide : Even 4).pow_abs q ▸ pow_le_pow_left₀ (abs_nonneg _) hq_le 4
          have hexp_2z : Real.exp (2 * |z|) ≤ Real.exp (C₁ ^ 2) * Real.exp (C₁ * S) :=
            (Real.exp_le_exp.mpr (by linarith only [hz_abs])).trans_eq (Real.exp_add _ _)
          gcongr
      _ = R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S)) := by rw [one_mul]
  have hB2 : B ^ 2 ≤ R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S)) := by
    refine h_of_abs_le ?_; dsimp [B]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have h1 := ((abs_inner_le_norm_mul_sum_abs _ _).trans
      ((mul_le_mul_of_nonneg_right hdiff hS_nn).trans_eq (one_mul S)))
    dsimp [R]; nlinarith only [h1, hC₁, hS_nn, abs_nonneg ⟪t⁻¹ • Δ - w, x⟫_ℝ]
  have hC2 : C ^ 2 ≤ R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S)) := by
    refine h_of_abs_le ?_
    rw [show C = -(t * ‖t⁻¹ • Δ‖ ^ 2 / 4) by
        dsimp [C]; rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs]
        field_simp [ht0], abs_neg, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg ‖t⁻¹ • Δ‖)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hslope 2
    dsimp [R]; nlinarith only [ht1, hsq, abs_nonneg t, sq_nonneg ‖t⁻¹ • Δ‖, hC₁, hS_nn]
  have hr4 : R ^ 4 ≤ 24 * Real.exp R := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hR_ge1] : 0 ≤ R) 5
    have hterm := Finset.single_le_sum (f := fun i : ℕ ↦ R ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 4 < 5))
    norm_num [Nat.factorial] at hterm; linarith [hterm.trans hsum]
  rw [hid]
  calc (A + B + C) ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := by
        nlinarith only [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
    _ ≤ 9 * (R ^ 4 * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S))) := by linarith only [hA2, hB2, hC2]
    _ ≤ 9 * ((24 * Real.exp R) * (Real.exp (C₁ ^ 2) * Real.exp (C₁ * S))) := by gcongr
    _ = 216 * Real.exp (2 * C₁ ^ 2 + 1) * Real.exp (2 * C₁ * S) := by
        dsimp [R]; rw [mul_assoc 24, ← Real.exp_add, ← Real.exp_add]
        rw [show C₁ * S + C₁ ^ 2 + 1 + (C₁ ^ 2 + C₁ * S) = (2 * C₁ ^ 2 + 1) + 2 * C₁ * S by ring,
          Real.exp_add]; ring

private lemma tendsto_sq_fderiv_gaussian_ratio {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {Φ : E → EuclideanSpace ℝ κ} {Φ' : E →L[ℝ] EuclideanSpace ℝ κ} {η₀ v : E}
    (hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (η₀ + t • v) - Φ η₀)) (𝓝[≠] 0) (𝓝 (Φ' v)))
    (x : EuclideanSpace ℝ κ) :
    Tendsto (fun t : ℝ ↦ (t⁻¹ * (Real.exp ((⟪Φ (η₀ + t • v) - Φ η₀, x⟫_ℝ -
        ‖Φ (η₀ + t • v) - Φ η₀‖ ^ 2 / 2) / 2) - 1 - t * ⟪Φ' v, x⟫_ℝ / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  let Δ : ℝ → EuclideanSpace ℝ κ := fun t ↦ Φ (η₀ + t • v) - Φ η₀
  let q : ℝ → ℝ := fun t ↦ ⟪t⁻¹ • Δ t, x⟫_ℝ / 2 - t * ‖t⁻¹ • Δ t‖ ^ 2 / 4
  let z : ℝ → ℝ := fun t ↦ (⟪Δ t, x⟫_ℝ - ‖Δ t‖ ^ 2 / 2) / 2
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnorm2 : Tendsto (fun t ↦ ‖t⁻¹ • Δ t‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (‖Φ' v‖ ^ 2)) :=
    hslope.norm.pow 2
  have hq_lim : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 (⟪Φ' v, x⟫_ℝ / 2)) := by
    simpa [q] using ((hslope.inner (tendsto_const_nhds (x := x))).div_const 2).sub
      ((hid.mul hnorm2).div_const 4)
  have hz_pt : ∀ t ≠ 0, z t = t * q t := fun t ht0 ↦ by
    dsimp [z, q]
    rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs]
    field_simp [ht0]; ring
  have hz_lim : Tendsto z (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (by simpa using hid.mul hq_lim : Tendsto (fun t ↦ t * q t) (𝓝[≠] 0) (𝓝 0)).congr'
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hz_pt t ht).symm)
  have hterm1 : Tendsto (fun t ↦ t⁻¹ * (Real.exp (z t) - 1 - z t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hexp_lim : Tendsto (fun t ↦ Real.exp |z t|) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa only [Function.comp_def, abs_zero, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp (by simpa only [abs_zero] using hz_lim.abs)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using (hid.abs.mul (hq_lim.pow 2)).mul hexp_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (z t)) (by positivity)).trans_eq
      (by rw [hz_pt t ht, mul_pow]; field_simp [abs_ne_zero.mpr ht]; rw [sq_abs])
  have hterm2 : Tendsto (fun t ↦ ⟪t⁻¹ • Δ t - Φ' v, x⟫_ℝ / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ t⁻¹ • Δ t - Φ' v) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hslope.sub (tendsto_const_nhds (x := Φ' v))
    simpa only [inner_zero_left, zero_div] using ((hsub.inner (tendsto_const_nhds (x := x)) :
      Tendsto (fun t ↦ ⟪t⁻¹ • Δ t - Φ' v, x⟫_ℝ) (𝓝[≠] (0 : ℝ))
        (𝓝 ⟪(0 : EuclideanSpace ℝ κ), x⟫_ℝ)).div_const (2 : ℝ))
  have hdiff : Tendsto (fun t ↦ t⁻¹ * (Real.exp (z t) - 1 - t * ⟪Φ' v, x⟫_ℝ / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hterm3 : Tendsto (fun t ↦ t * ‖t⁻¹ • Δ t‖ ^ 2 / 4) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (hid.mul hnorm2).div_const 4
    refine (by simpa using (hterm1.add hterm2).sub hterm3 :
      Tendsto (fun t ↦ t⁻¹ * (Real.exp (z t) - 1 - z t) +
        ⟪t⁻¹ • Δ t - Φ' v, x⟫_ℝ / 2 - t * ‖t⁻¹ • Δ t‖ ^ 2 / 4) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [hz_pt t ht0, inner_sub_left]; dsimp only [q]; field_simp [ht0]; ring
  simpa using hdiff.pow 2

/-- **Directional Fréchet chain rule for isotropic multivariate Gaussians**: if `Φ` is Fréchet
differentiable at `η₀` with derivative `Φ'`, then `η ↦ multivariateGaussian (Φ η) 1` admits
directional quadratic-mean score `gaussianLocationScoreOp (Φ η₀) (Φ' v)` along `v`. -/
theorem hasDirectionalScoreAt_multivariateGaussian_one_fderiv {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {Φ : E → EuclideanSpace ℝ κ} {Φ' : E →L[ℝ] EuclideanSpace ℝ κ} {η₀ : E}
    (hΦ : HasFDerivAt Φ Φ' η₀) (v : E) :
    InformationTheory.HasDirectionalScoreAt (fun η ↦ multivariateGaussian (Φ η) 1) η₀ v
      (PaperLib.ProbabilityTheory.gaussianLocationScoreOp (Φ η₀) (Φ' v)) := by
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let μ : EuclideanSpace ℝ κ := Φ η₀
  let w : EuclideanSpace ℝ κ := Φ' v
  let Δ : ℝ → EuclideanSpace ℝ κ := fun t ↦ Φ (η₀ + t • v) - μ
  let p : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ :=
    fun η y ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 y
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • Δ t) (𝓝[≠] 0) (𝓝 w) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Φ (η₀ + t • v)) w 0 := hΦ.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η₀) (by simp)
    simpa [Δ, μ, zero_add] using hd.tendsto_slope_zero
  let C₁ : ℝ := ‖w‖ + 1
  have hC₁ : 1 ≤ C₁ := by dsimp [C₁]; linarith [norm_nonneg w]
  let F : ℝ → EuclideanSpace ℝ κ → ℝ := fun t y ↦
    p μ y * (t⁻¹ * (Real.exp ((⟪Δ t, y - μ⟫_ℝ - ‖Δ t‖ ^ 2 / 2) / 2) - 1 -
      t * ⟪w, y - μ⟫_ℝ / 2)) ^ 2
  let dom : EuclideanSpace ℝ κ → ℝ := fun y ↦
    216 * Real.exp (2 * C₁ ^ 2 + 1) * (p μ y * Real.exp (2 * C₁ * ∑ k : κ, |y k - μ k|))
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ y, F t y ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : EuclideanSpace ℝ κ, (0 : ℝ) ∂volume) from by simp]
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
      (l := 𝓝[≠] (0 : ℝ)) dom (Eventually.of_forall fun t ↦ ?_) ?_
      ((integrable_exp_mul_sum_abs_multivariateGaussian μ (2 * C₁)).const_mul _)
      (ae_of_all _ fun y ↦ ?_)
    · have hcont : Continuous (F t) := by
        dsimp [F, p]; rw [funext (multivariateGaussianPDFReal_one_apply μ)]; fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one),
        hslope.eventually (Metric.closedBall_mem_nhds w zero_lt_one),
        self_mem_nhdsWithin] with t ht1 hdiff ht0
      have hdiff' : ‖t⁻¹ • Δ t - w‖ ≤ 1 := by simpa [dist_eq_norm] using hdiff
      have hslope_le : ‖t⁻¹ • Δ t‖ ≤ C₁ :=
        (norm_add_le (t⁻¹ • Δ t - w) w |>.trans_eq' (by simp)).trans
          (add_le_add hdiff' le_rfl |>.trans_eq (by dsimp [C₁]; ring))
      refine ae_of_all _ fun y ↦ ?_
      have hpμ_nn : 0 ≤ p μ y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ 1 y
      rw [Real.norm_of_nonneg (mul_nonneg hpμ_nn (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (sq_fderiv_gaussian_ratio_le (x := y - μ) ht0
        (by simpa [Real.dist_eq] using ht1) hdiff' hslope_le hC₁) hpμ_nn).trans_eq
        (by dsimp [dom]; ring)
    · dsimp only [F, Δ, μ, w]
      simpa only [mul_zero] using
        (tendsto_sq_fderiv_gaussian_ratio hslope (y - μ)).const_mul (p μ y)
  refine hlim_int.congr' (Eventually.of_forall fun t ↦ ?_)
  rw [← dqmRemainderSq_multivariateGaussian_one_gen μ (Δ t) w t,
    show μ + Δ t = Φ (η₀ + t • v) by dsimp [Δ]; abel]

/-- **Linear score operator Fréchet chain rule for isotropic multivariate Gaussians**: if `Φ` has
Fréchet derivative `Φ'` at `η₀`, then `η ↦ multivariateGaussian (Φ η) 1` admits continuous linear
score operator `(gaussianLocationScoreOp (Φ η₀)).comp Φ'` at `η₀`. -/
theorem hasLinearScoreOpAt_multivariateGaussian_one_fderiv {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {Φ : E → EuclideanSpace ℝ κ} {Φ' : E →L[ℝ] EuclideanSpace ℝ κ} {η₀ : E}
    (hΦ : HasFDerivAt Φ Φ' η₀) :
    InformationTheory.HasLinearScoreOpAt (fun η ↦ multivariateGaussian (Φ η) 1) η₀
      ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp (Φ η₀)).comp Φ') :=
  InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦
    hasDirectionalScoreAt_multivariateGaussian_one_fderiv hΦ v

/-- Rescaling and recombining real and imaginary coordinates pushes an isotropic real multivariate
Gaussian with mean `(|σ| / √2)⁻¹ • complexToRealEuclidean κ m` to the isotropic proper complex
Gaussian `properComplexGaussianMeasure m (((σ ^ 2 : ℝ) : ℂ) • 1)`. -/
theorem map_smul_complexToRealEuclidean_multivariateGaussian {κ : Type*} [Fintype κ]
    [DecidableEq κ] {σ : ℝ} (hσ : σ ≠ 0) (m : κ → ℂ) :
    (multivariateGaussian
        ((|σ| / Real.sqrt 2)⁻¹ • TauCeti.complexToRealEuclidean κ m) 1).map
      ((MeasurableEquiv.smul₀ (|σ| / Real.sqrt 2)
          (div_ne_zero (abs_ne_zero.mpr hσ) (Real.sqrt_ne_zero'.mpr two_pos))).trans
        (TauCeti.complexToRealEuclidean κ).symm.toHomeomorph.toMeasurableEquiv) =
      TauCeti.Probability.properComplexGaussianMeasure m (((σ ^ 2 : ℝ) : ℂ) • 1) := by
  let c : ℝ := |σ| / Real.sqrt 2
  have hc : c ≠ 0 := div_ne_zero (abs_ne_zero.mpr hσ) (Real.sqrt_ne_zero'.mpr two_pos)
  let e₁ : EuclideanSpace ℝ (κ ⊕ κ) ≃ᵐ EuclideanSpace ℝ (κ ⊕ κ) := MeasurableEquiv.smul₀ c hc
  let e₂ : EuclideanSpace ℝ (κ ⊕ κ) ≃ᵐ (κ → ℂ) :=
    (TauCeti.complexToRealEuclidean κ).symm.toHomeomorph.toMeasurableEquiv
  have hcov : c ^ 2 • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) =
      TauCeti.Probability.complexGaussianRealCovariance (((σ ^ 2 : ℝ) : ℂ) • 1) := by
    ext a b
    cases a with
    | inl i => cases b with
      | inl j => by_cases hij : i = j <;>
          simp [c, hij, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs,
            -Complex.ofReal_pow]
      | inr j => by_cases hij : i = j <;> simp [hij, -Complex.ofReal_pow]
    | inr i => cases b with
      | inl j => by_cases hij : i = j <;> simp [hij, -Complex.ofReal_pow]
      | inr j => by_cases hij : i = j <;>
          simp [c, hij, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs,
            -Complex.ofReal_pow]
  have hsmul : (multivariateGaussian (c⁻¹ • TauCeti.complexToRealEuclidean κ m) 1).map e₁ =
      multivariateGaussian (TauCeti.complexToRealEuclidean κ m)
        (TauCeti.Probability.complexGaussianRealCovariance (((σ ^ 2 : ℝ) : ℂ) • 1)) := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (c⁻¹ • TauCeti.complexToRealEuclidean κ m) Matrix.PosDef.one.posSemidef 0 c
    rw [show (fun z : EuclideanSpace ℝ (κ ⊕ κ) ↦ 0 + c • z) = e₁ by ext z k; simp [e₁],
      zero_add, smul_inv_smul₀ hc, hcov] at haff
    exact haff
  rw [show ((e₁.trans e₂ : EuclideanSpace ℝ (κ ⊕ κ) ≃ᵐ (κ → ℂ)) :
      EuclideanSpace ℝ (κ ⊕ κ) → (κ → ℂ)) = e₂ ∘ e₁ from rfl,
    ← Measure.map_map e₂.measurable e₁.measurable, hsmul,
    TauCeti.Probability.properComplexGaussianMeasure_def]
  rfl

end MultivariateGaussianFDeriv

end ProbabilityTheory

/-! ### Slepian–Bangs Theorem for Isotropic Proper Complex Gaussians -/

namespace InformationTheory

section ProperComplexGaussianSlepianBangs

private lemma inv_half_sq (σ : ℝ) :
    (|σ| / Real.sqrt 2)⁻¹ * (|σ| / Real.sqrt 2)⁻¹ = 2 / σ ^ 2 := by
  rw [← sq, inv_div, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]

private lemma fisherBilin_measure_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ₁ μ₂ : Measure Ω} (hμ : μ₁ = μ₂)
    (S : E →L[ℝ] Lp ℝ 2 μ₁) : fisherBilin (hμ ▸ S) = fisherBilin S := by cases hμ; rfl

private lemma eq_rec_continuousLinearMap_apply {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ₁ μ₂ : Measure Ω} (hμ : μ₁ = μ₂)
    (S : E →L[ℝ] Lp ℝ 2 μ₁) (v : E) : (hμ ▸ S) v = hμ ▸ (S v) := by cases hμ; rfl

private lemma ae_eq_measure_cast {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    (hμ : μ₁ = μ₂) (f : Lp ℝ 2 μ₁) (g : Ω → ℝ) (hf : (f : Ω → ℝ) =ᵐ[μ₁] g) :
    ((hμ ▸ f : Lp ℝ 2 μ₂) : Ω → ℝ) =ᵐ[μ₂] g := by cases hμ; exact hf

private lemma hasLinearScoreOpAt_congr {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P₁ P₂ : E → Measure Ω} (hP : ∀ η, P₁ η = P₂ η)
    {θ : E} {S : E →L[ℝ] Lp ℝ 2 (P₁ θ)} (h : HasLinearScoreOpAt P₁ θ S) :
    HasLinearScoreOpAt P₂ θ ((hP θ) ▸ S) := by
  have hfun : P₁ = P₂ := funext hP; cases hfun; exact h

@[reducible] private noncomputable def scaledComplexEquiv (κ : Type*) [Fintype κ]
    {σ : ℝ} (hσ : σ ≠ 0) : EuclideanSpace ℝ (κ ⊕ κ) ≃ᵐ (κ → ℂ) :=
  (MeasurableEquiv.smul₀ (|σ| / Real.sqrt 2)
    (div_ne_zero (abs_ne_zero.mpr hσ) (Real.sqrt_ne_zero'.mpr two_pos))).trans
    (TauCeti.complexToRealEuclidean κ).symm.toHomeomorph.toMeasurableEquiv

@[reducible] private noncomputable def scaledComplexCLM (κ : Type*) [Fintype κ] (σ : ℝ) :
    (κ → ℂ) →L[ℝ] EuclideanSpace ℝ (κ ⊕ κ) :=
  (|σ| / Real.sqrt 2)⁻¹ • (TauCeti.complexToRealEuclidean κ).toContinuousLinearMap

/-- Continuous linear score operator of the isotropic proper complex Gaussian location family
`η ↦ properComplexGaussianMeasure (u η) (((σ ^ 2 : ℝ) : ℂ) • 1)` at `η₀` for a map `u` with
Fréchet derivative `u'` at `η₀`. When `σ = 0`, it is totalized to `0`, matching `2 / 0 ^ 2 = 0` in
the Slepian–Bangs Fisher information formulas. -/
noncomputable def properComplexGaussianIsotropicScoreOp {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    (σ : ℝ) (u : E → (κ → ℂ)) (u' : E →L[ℝ] (κ → ℂ)) (η₀ : E) :
    E →L[ℝ] Lp ℝ 2
      (TauCeti.Probability.properComplexGaussianMeasure (u η₀) (((σ ^ 2 : ℝ) : ℂ) • 1)) := by
  classical
  exact if hσ : σ = 0 then 0 else
    (ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian hσ (u η₀)) ▸
      scoreOpMapEquiv
        ((MeasurableEquiv.smul₀ (|σ| / Real.sqrt 2)
            (div_ne_zero (abs_ne_zero.mpr hσ) (Real.sqrt_ne_zero'.mpr two_pos))).trans
          (TauCeti.complexToRealEuclidean κ).symm.toHomeomorph.toMeasurableEquiv)
        ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp
            ((|σ| / Real.sqrt 2)⁻¹ • TauCeti.complexToRealEuclidean κ (u η₀))).comp
          (((|σ| / Real.sqrt 2)⁻¹ •
            (TauCeti.complexToRealEuclidean κ).toContinuousLinearMap).comp u'))

/-- Definitional unfolding of `properComplexGaussianIsotropicScoreOp`. -/
lemma properComplexGaussianIsotropicScoreOp_def {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    (σ : ℝ) (u : E → (κ → ℂ)) (u' : E →L[ℝ] (κ → ℂ)) (η₀ : E) :
    properComplexGaussianIsotropicScoreOp σ u u' η₀ = (by
      classical
      exact if hσ : σ = 0 then 0 else
        (ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian hσ (u η₀)) ▸
          scoreOpMapEquiv
            ((MeasurableEquiv.smul₀ (|σ| / Real.sqrt 2)
                (div_ne_zero (abs_ne_zero.mpr hσ) (Real.sqrt_ne_zero'.mpr two_pos))).trans
              (TauCeti.complexToRealEuclidean κ).symm.toHomeomorph.toMeasurableEquiv)
            ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp
                ((|σ| / Real.sqrt 2)⁻¹ • TauCeti.complexToRealEuclidean κ (u η₀))).comp
              (((|σ| / Real.sqrt 2)⁻¹ •
                (TauCeti.complexToRealEuclidean κ).toContinuousLinearMap).comp u'))) := by rfl

/-- At `σ = 0`, `properComplexGaussianIsotropicScoreOp` vanishes. -/
@[simp]
theorem properComplexGaussianIsotropicScoreOp_zero {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    (u : E → (κ → ℂ)) (u' : E →L[ℝ] (κ → ℂ)) (η₀ : E) :
    properComplexGaussianIsotropicScoreOp 0 u u' η₀ = 0 := by
  rw [properComplexGaussianIsotropicScoreOp_def]; simp

private lemma properComplexGaussianIsotropicScoreOp_eq_of_ne_zero {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {σ : ℝ} (hσ : σ ≠ 0) (u : E → (κ → ℂ)) (u' : E →L[ℝ] (κ → ℂ)) (η₀ : E) :
    properComplexGaussianIsotropicScoreOp σ u u' η₀ =
      (ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian hσ (u η₀)) ▸
        scoreOpMapEquiv (scaledComplexEquiv κ hσ)
          ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp (scaledComplexCLM κ σ (u η₀))).comp
            ((scaledComplexCLM κ σ).comp u')) := by
  rw [properComplexGaussianIsotropicScoreOp_def]; exact dite_eq_right fun h ↦ absurd h hσ

/-- Almost-everywhere pointwise Slepian–Bangs score formula for
`properComplexGaussianIsotropicScoreOp`:
`(properComplexGaussianIsotropicScoreOp σ u u' η₀ v) z = (2 / σ ^ 2) * Re (u' v ᴴ ⬝ᵥ (z - u η₀))`
almost surely under `properComplexGaussianMeasure (u η₀) (((σ ^ 2 : ℝ) : ℂ) • 1)`. -/
theorem properComplexGaussianIsotropicScoreOp_ae_eq {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    (σ : ℝ) (u : E → (κ → ℂ)) (u' : E →L[ℝ] (κ → ℂ)) (η₀ v : E) :
    (properComplexGaussianIsotropicScoreOp σ u u' η₀ v : (κ → ℂ) → ℝ) =ᵐ[
        TauCeti.Probability.properComplexGaussianMeasure (u η₀) (((σ ^ 2 : ℝ) : ℂ) • 1)]
      fun z ↦ (2 / σ ^ 2) * (star (u' v) ⬝ᵥ (z - u η₀)).re := by
  by_cases hσ : σ = 0
  · subst hσ; rw [properComplexGaussianIsotropicScoreOp_zero, zero_apply]
    filter_upwards [Lp.coeFn_zero ℝ 2 _] with z hz; rw [hz]; simp
  · rw [properComplexGaussianIsotropicScoreOp_eq_of_ne_zero hσ]
    let e := scaledComplexEquiv κ hσ
    let L := scaledComplexCLM κ σ
    let μ₀ := L (u η₀)
    let S₀ := scoreOpMapEquiv e
      ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp μ₀).comp (L.comp u'))
    have hmap := ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian hσ (u η₀)
    change ((hmap ▸ S₀) v : (κ → ℂ) → ℝ) =ᵐ[_] _
    rw [eq_rec_continuousLinearMap_apply hmap S₀ v]
    refine ae_eq_measure_cast hmap (S₀ v) _ ?_
    have huae := (measurePreserving_symm_map (ProbabilityTheory.multivariateGaussian μ₀ 1)
      e).quasiMeasurePreserving.ae_eq_comp
      (PaperLib.ProbabilityTheory.gaussianLocationScoreOp_ae_eq μ₀ (L (u' v)))
    filter_upwards [scoreOpMapEquiv_ae_eq e
        ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp μ₀).comp (L.comp u')) v,
        huae] with z hz1 hz2
    dsimp only [Function.comp_apply] at hz2
    change (S₀ v) z = _; rw [hz1]
    change ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp μ₀) (L (u' v))) (e.symm z) = _
    rw [hz2, PaperLib.ProbabilityTheory.gaussianLocationScoreFun_apply, show e.symm z = L z by
      ext k; simp [e, L, scaledComplexEquiv, scaledComplexCLM, MeasurableEquiv.trans_symm,
        MeasurableEquiv.coe_smul₀]]
    simp only [μ₀, L, scaledComplexCLM, smul_apply, ContinuousLinearEquiv.coe_coe,
      real_inner_smul_left]
    rw [← smul_sub, ← map_sub, real_inner_smul_right, TauCeti.inner_complexToRealEuclidean,
      ← mul_assoc, inv_half_sq σ]

/-- **Slepian–Bangs theorem for isotropic proper complex Gaussians (quadratic-mean score)**:
if `σ ≠ 0` and `u : E → (κ → ℂ)` has Fréchet derivative `u'` at `η₀`, then
`η ↦ properComplexGaussianMeasure (u η) (((σ ^ 2 : ℝ) : ℂ) • 1)` admits continuous linear score
operator `properComplexGaussianIsotropicScoreOp σ u u' η₀` at `η₀`. -/
theorem hasLinearScoreOpAt_properComplexGaussian_isotropic {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {σ : ℝ} (hσ : σ ≠ 0) {u : E → (κ → ℂ)} {u' : E →L[ℝ] (κ → ℂ)} {η₀ : E}
    (hu : HasFDerivAt u u' η₀) :
    HasLinearScoreOpAt (fun η ↦ TauCeti.Probability.properComplexGaussianMeasure (u η)
        (((σ ^ 2 : ℝ) : ℂ) • 1))
      η₀ (properComplexGaussianIsotropicScoreOp σ u u' η₀) := by
  let e := scaledComplexEquiv κ hσ
  let L := scaledComplexCLM κ σ
  let Φ : E → EuclideanSpace ℝ (κ ⊕ κ) := fun η ↦ L (u η)
  have hΦ : HasFDerivAt Φ (L.comp u') η₀ := L.hasFDerivAt.comp η₀ hu
  have hmap : ∀ η : E, (ProbabilityTheory.multivariateGaussian (Φ η) 1).map e =
      TauCeti.Probability.properComplexGaussianMeasure (u η) (((σ ^ 2 : ℝ) : ℂ) • 1) :=
    fun η ↦ ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian hσ (u η)
  rw [← (properComplexGaussianIsotropicScoreOp_eq_of_ne_zero hσ u u' η₀).symm]
  exact hasLinearScoreOpAt_congr hmap
    ((ProbabilityTheory.hasLinearScoreOpAt_multivariateGaussian_one_fderiv hΦ).map_measurableEquiv
      e)

/-- **Slepian–Bangs bilinear Fisher information formula**: for every `v w : E`,
`fisherBilin (properComplexGaussianIsotropicScoreOp σ u u' η₀) v w` equals
`(2 / σ ^ 2) * (star (u' v) ⬝ᵥ u' w).re`. -/
theorem fisherBilin_properComplexGaussianIsotropicScoreOp {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    (σ : ℝ) (u : E → (κ → ℂ)) (u' : E →L[ℝ] (κ → ℂ)) (η₀ : E) (v w : E) :
    fisherBilin (properComplexGaussianIsotropicScoreOp σ u u' η₀) v w =
      (2 / σ ^ 2) * (star (u' v) ⬝ᵥ u' w).re := by
  by_cases hσ : σ = 0
  · subst hσ; simp
  · rw [properComplexGaussianIsotropicScoreOp_eq_of_ne_zero hσ]
    let e := scaledComplexEquiv κ hσ
    let L := scaledComplexCLM κ σ
    let μ₀ := L (u η₀)
    let S₀ := scoreOpMapEquiv e
      ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp μ₀).comp (L.comp u'))
    have hmap : (ProbabilityTheory.multivariateGaussian μ₀ 1).map e =
        TauCeti.Probability.properComplexGaussianMeasure (u η₀) (((σ ^ 2 : ℝ) : ℂ) • 1) :=
      ProbabilityTheory.map_smul_complexToRealEuclidean_multivariateGaussian hσ (u η₀)
    change fisherBilin (hmap ▸ S₀) v w = _
    rw [fisherBilin_measure_eq hmap S₀, fisherBilin_scoreOpMapEquiv, fisherBilin_comp,
      fisherBilin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      PaperLib.ProbabilityTheory.inner_gaussianLocationScoreOp]
    simp only [L, scaledComplexCLM, smul_apply, ContinuousLinearEquiv.coe_coe,
      real_inner_smul_left, real_inner_smul_right, TauCeti.inner_complexToRealEuclidean,
      ← mul_assoc, inv_half_sq σ]

/-- **Slepian–Bangs Fisher information matrix formula**: on coordinate parameter space `ι → ℝ`,
`fisherMatrix (properComplexGaussianIsotropicScoreOp σ u u' η₀) i j` equals
`(2 / σ ^ 2) * (star (u' (Pi.single i 1)) ⬝ᵥ u' (Pi.single j 1)).re`. -/
theorem fisherMatrix_properComplexGaussianIsotropicScoreOp {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (σ : ℝ) (u : (ι → ℝ) → (κ → ℂ)) (u' : (ι → ℝ) →L[ℝ] (κ → ℂ)) (η₀ : ι → ℝ) (i j : ι) :
    fisherMatrix (properComplexGaussianIsotropicScoreOp σ u u' η₀) i j =
      (2 / σ ^ 2) * (star (u' (Pi.single i 1)) ⬝ᵥ u' (Pi.single j 1)).re := by
  rw [fisherMatrix_apply, ← fisherBilin_apply, fisherBilin_properComplexGaussianIsotropicScoreOp]

/-! ### Nonlinear Two-Parameter Example and Cramér–Rao Applicability -/

/-- Concrete two-parameter example on `Fin 2 → ℝ` and `Fin 2 → ℂ`: the nonlinear phase-array
mean parametrization `u η k = exp (i * η k)` at `η₀ = 0` under isotropic proper complex Gaussian
noise of variance `σ ^ 2 > 0` satisfies `HasLinearScoreOpAt`, yields the exact positive-definite
diagonal Slepian–Bangs Fisher matrix `(2 / σ ^ 2) • 1`, and satisfies the matrix Cramér–Rao bound
for the unbiased imaginary-part estimator `T z i = (z i).im`. -/
theorem exists_properComplexGaussian_fisherMatrix_fin2 (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ (u : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (u' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ)) (η₀ : Fin 2 → ℝ),
      u' ≠ 0 ∧ HasFDerivAt u u' η₀ ∧
      HasLinearScoreOpAt (fun η ↦ TauCeti.Probability.properComplexGaussianMeasure (u η)
          (((σ ^ 2 : ℝ) : ℂ) • 1))
        η₀ (properComplexGaussianIsotropicScoreOp σ u u' η₀) ∧
      fisherMatrix (properComplexGaussianIsotropicScoreOp σ u u' η₀) =
        (2 / σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (fisherMatrix (properComplexGaussianIsotropicScoreOp σ u u' η₀)).PosDef ∧
      (∀ w : Fin 2 → ℝ, w ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (fisherMatrix (properComplexGaussianIsotropicScoreOp σ u u' η₀))⁻¹ *
            (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ w) ≤
          ∫ z, (w ⬝ᵥ fun i ↦ (z i).im -
            ∫ y, (y i).im ∂TauCeti.Probability.properComplexGaussianMeasure (u η₀)
              (((σ ^ 2 : ℝ) : ℂ) • 1)) ^ 2
            ∂TauCeti.Probability.properComplexGaussianMeasure (u η₀)
              (((σ ^ 2 : ℝ) : ℂ) • 1)) := by
  let u : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun η k ↦ Complex.exp (Complex.I * (η k : ℂ))
  let Lcoord : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℂ := fun k ↦
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.proj (R := ℝ) k)
  let u' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi Lcoord
  have hu'0 : u' ≠ 0 := fun h ↦ by
    have h0 := congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 0; simp [u', Lcoord] at h0
  have hu : HasFDerivAt u u' 0 := hasFDerivAt_pi.mpr fun k ↦ by
    have hlin : HasFDerivAt (fun η : Fin 2 → ℝ ↦ Complex.I * (η k : ℂ)) (Lcoord k) 0 := by
      rw [show (fun η : Fin 2 → ℝ ↦ Complex.I * (η k : ℂ)) = Lcoord k from
        funext fun η ↦ by simp [Lcoord, smul_eq_mul]]; exact (Lcoord k).hasFDerivAt
    exact (((Complex.hasDerivAt_exp
      (Complex.I * ((0 : Fin 2 → ℝ) k : ℂ))).hasFDerivAt.restrictScalars ℝ).comp
      (f := fun η : Fin 2 → ℝ ↦ Complex.I * (η k : ℂ)) 0 hlin).congr_fderiv (by ext z; simp)
  let S := properComplexGaussianIsotropicScoreOp σ u u' 0
  have hscore := hasLinearScoreOpAt_properComplexGaussian_isotropic hσ hu
  have hmat : fisherMatrix S = (2 / σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [fisherMatrix_properComplexGaussianIsotropicScoreOp]
    fin_cases i <;> fin_cases j <;> simp [u', Lcoord, dotProduct, Fin.sum_univ_two]
  have hpos : (fisherMatrix S).PosDef := by
    rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
  let μ := TauCeti.Probability.properComplexGaussianMeasure (u 0) (((σ ^ 2 : ℝ) : ℂ) • 1)
  let T : (Fin 2 → ℂ) → (Fin 2 → ℝ) := fun z i ↦ (z i).im
  have hT_memLp : ∀ a : Fin 2, MemLp (fun z ↦ T z a) 2 μ := fun a ↦
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) a))
  have hT_mean : ∀ a : Fin 2, ∫ y, T y a ∂μ = 0 := fun a ↦ by
    have hcomp := (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) a)).integral_comp_id_comm
      (ProbabilityTheory.IsGaussian.integrable_id (μ := μ))
    change ∫ y, (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) a)) y ∂μ = 0
    rw [hcomp, TauCeti.Probability.integral_id_properComplexGaussianMeasure]; simp [u]
  have hcov : ∀ (v w : Fin 2 → ℝ),
      w ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
        ∫ z, (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂μ)) * (S v) z ∂μ := fun v w ↦ by
    have hTz_eq : ∀ z : Fin 2 → ℂ,
        w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂μ) = (star (u' w) ⬝ᵥ (z - u 0)).re := fun z ↦ by
      simp [Pi.sub_apply, hT_mean, dotProduct, Fin.sum_univ_two, T, u', Lcoord, u, mul_comm]
      ring
    have hS_ae : (fun z : Fin 2 → ℂ ↦ (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂μ)) * (S v) z) =ᵐ[μ]
        fun z ↦ (σ ^ 2 / 2) * ((S w) z * (S v) z) := by
      filter_upwards [properComplexGaussianIsotropicScoreOp_ae_eq σ u u' 0 w] with z hzw
      rw [hTz_eq, hzw]; field_simp [hσ]
    rw [integral_congr_ae hS_ae, integral_const_mul, ← fisherBilin_apply_eq_integral S w v,
      fisherBilin_properComplexGaussianIsotropicScoreOp, Matrix.one_mulVec]
    have hdiv : (σ ^ 2 / 2) * (2 / σ ^ 2) = 1 := by field_simp [hσ]
    rw [← mul_assoc, hdiv, one_mul]
    simp [u', Lcoord, dotProduct, Fin.sum_univ_two]; ring
  exact ⟨u, u', 0, hu'0, hu, hscore, hmat, hpos, fun w ↦
    dotProduct_mulVec_fisherMatrix_inv_le_integral hpos hT_memLp hcov w⟩

end ProperComplexGaussianSlepianBangs

end InformationTheory
