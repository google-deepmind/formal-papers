module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Linear-Density LAN, Local Limiting Power, LAN Power Bound, and Pitman Efficiency

One-dimensional asymptotic testing theory built on `ProbabilityTheory.HasLAN`, Le Cam's third
lemma, and `TauCeti`'s Gaussian quantile/CDF API: linear-density perturbation i.i.d. LAN
(`linearPerturbPi`), scalar Le Cam third-lemma shift, Pitman local limiting power (van der Vaart
Thm. 14.7), LAN asymptotic power upper bound (van der Vaart Thm. 15.4), Pitman slope/ARE bounds,
and a sharp `[Nontrivial]` witness on `unitUniformMeasure`.

## Main declarations

* `ProbabilityTheory.linearPerturbMeasure`, `ProbabilityTheory.linearPerturbPi`,
  `ProbabilityTheory.hasLAN_linearPerturbPi`,
  `ProbabilityTheory.HasLAN.tendstoInDistribution_scalar_shift`.
* `ProbabilityTheory.normalUpperQuantile`, `ProbabilityTheory.cdf_normalUpperQuantile`,
  `ProbabilityTheory.tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal`,
  `ProbabilityTheory.tendsto_measureReal_pitman_local_power`,
  `ProbabilityTheory.tendsto_measureReal_pitman_local_power_std`.
* `ProbabilityTheory.HasLAN.limsup_integral_le_power_bound`,
  `ProbabilityTheory.HasLAN.pitman_slope_le_sqrt_fisherInfo`,
  `ProbabilityTheory.HasLAN.pitman_slope_sq_le_fisherInfo`,
  `ProbabilityTheory.pitmanARE`, `ProbabilityTheory.pitmanEfficiency`,
  `ProbabilityTheory.HasLAN.pitmanEfficiency_le_one`,
  `ProbabilityTheory.exists_linearPerturb_unitUniform_lan_power_sharp_witness`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Linear-Density Perturbation Measures and i.i.d. LAN Theorem -/

section LinearPerturbDefs

variable {α : Type*} [MeasurableSpace α]

/-- Linear-density perturbation of `μ` along `ω : α → ℝ` at `θ : ℝ`. Equals
`μ.withDensity (fun x ↦ ENNReal.ofReal (1 + θ * ω x))` when `1 + θ * ω` is an a.e.-nonnegative
integrable probability density and defaults to `μ` otherwise, so `IsProbabilityMeasure` holds
unconditionally for all `θ : ℝ`. -/
noncomputable def linearPerturbMeasure (μ : Measure α) (ω : α → ℝ) (θ : ℝ) : Measure α :=
  @ite (Measure α) ((∀ᵐ x ∂μ, 0 ≤ 1 + θ * ω x) ∧ Integrable (fun x ↦ 1 + θ * ω x) μ ∧
      ∫ x, (1 + θ * ω x) ∂μ = 1) (Classical.propDecidable _)
    (μ.withDensity (fun x ↦ ENNReal.ofReal (1 + θ * ω x))) μ

/-- Definitional unfolding of `ProbabilityTheory.linearPerturbMeasure`. -/
theorem linearPerturbMeasure_def (μ : Measure α) (ω : α → ℝ) (θ : ℝ) :
    linearPerturbMeasure μ ω θ =
      @ite (Measure α) ((∀ᵐ x ∂μ, 0 ≤ 1 + θ * ω x) ∧ Integrable (fun x ↦ 1 + θ * ω x) μ ∧
          ∫ x, (1 + θ * ω x) ∂μ = 1) (Classical.propDecidable _)
        (μ.withDensity (fun x ↦ ENNReal.ofReal (1 + θ * ω x))) μ := rfl

/-- When `1 + θ * ω` is a `μ`-probability density, `linearPerturbMeasure μ ω θ` equals
`μ.withDensity (fun x ↦ ENNReal.ofReal (1 + θ * ω x))`. -/
theorem linearPerturbMeasure_eq_withDensity {μ : Measure α} {ω : α → ℝ} {θ : ℝ}
    (hnn : ∀ᵐ x ∂μ, 0 ≤ 1 + θ * ω x) (hint : Integrable (fun x ↦ 1 + θ * ω x) μ)
    (h1 : ∫ x, (1 + θ * ω x) ∂μ = 1) :
    linearPerturbMeasure μ ω θ = μ.withDensity (fun x ↦ ENNReal.ofReal (1 + θ * ω x)) := by
  rw [linearPerturbMeasure_def, ite_eq_left ⟨hnn, hint, h1⟩]

/-- When `1 + θ * ω` fails to be a `μ`-probability density, `linearPerturbMeasure μ ω θ = μ`. -/
theorem linearPerturbMeasure_eq_self {μ : Measure α} {ω : α → ℝ} {θ : ℝ}
    (h : ¬ ((∀ᵐ x ∂μ, 0 ≤ 1 + θ * ω x) ∧ Integrable (fun x ↦ 1 + θ * ω x) μ ∧
      ∫ x, (1 + θ * ω x) ∂μ = 1)) :
    linearPerturbMeasure μ ω θ = μ := by rw [linearPerturbMeasure_def, ite_eq_right h]

@[simp, grind =] theorem linearPerturbMeasure_zero (μ : Measure α) [IsProbabilityMeasure μ]
    (ω : α → ℝ) : linearPerturbMeasure μ ω 0 = μ := by
  rw [linearPerturbMeasure_eq_withDensity (ae_of_all _ fun _ ↦ by norm_num) (by simp) (by simp)]
  simp

/-- `linearPerturbMeasure μ ω θ` is unconditionally a probability measure for every `θ : ℝ`. -/
instance instIsProbabilityMeasureLinearPerturbMeasure (μ : Measure α) [IsProbabilityMeasure μ]
    (ω : α → ℝ) (θ : ℝ) : IsProbabilityMeasure (linearPerturbMeasure μ ω θ) := by
  rw [linearPerturbMeasure_def]; split_ifs with h
  · exact isProbabilityMeasure_withDensity_of_integral_eq_one h.1 h.2.1 h.2.2
  · infer_instance

/-- Every `linearPerturbMeasure μ ω θ` is absolutely continuous with respect to `μ`. -/
theorem linearPerturbMeasure_absolutelyContinuous (μ : Measure α) (ω : α → ℝ) (θ : ℝ) :
    linearPerturbMeasure μ ω θ ≪ μ := by
  rw [linearPerturbMeasure_def]; split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

/-- The `n`-fold i.i.d. product family of `linearPerturbMeasure μ ω`, parameterized by
`θ : EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def linearPerturbPi (μ : Measure α) (ω : α → ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin 1)) : Measure (Fin n → α) :=
  Measure.pi (fun _ : Fin n ↦ linearPerturbMeasure μ ω (θ 0))

/-- Definitional unfolding of `ProbabilityTheory.linearPerturbPi`. -/
theorem linearPerturbPi_def (μ : Measure α) (ω : α → ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    linearPerturbPi μ ω n θ = Measure.pi (fun _ : Fin n ↦ linearPerturbMeasure μ ω (θ 0)) := rfl

@[simp, grind =] theorem linearPerturbPi_zero (μ : Measure α) [IsProbabilityMeasure μ]
    (ω : α → ℝ) (n : ℕ) : linearPerturbPi μ ω n 0 = Measure.pi (fun _ : Fin n ↦ μ) := by
  simp [linearPerturbPi_def]

/-- `linearPerturbPi μ ω n θ` is unconditionally a probability measure for every `n` and `θ`. -/
instance instIsProbabilityMeasureLinearPerturbPi (μ : Measure α) [IsProbabilityMeasure μ]
    (ω : α → ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    IsProbabilityMeasure (linearPerturbPi μ ω n θ) := by rw [linearPerturbPi_def]; infer_instance

/-- Every `linearPerturbPi μ ω n θ` is absolutely continuous w.r.t. `Measure.pi (fun _ ↦ μ)`. -/
theorem linearPerturbPi_absolutelyContinuous (μ : Measure α) [IsProbabilityMeasure μ]
    (ω : α → ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    linearPerturbPi μ ω n θ ≪ Measure.pi (fun _ : Fin n ↦ μ) :=
  Measure.AbsolutelyContinuous.pi fun _ ↦ linearPerturbMeasure_absolutelyContinuous μ ω (θ 0)

end LinearPerturbDefs

section LinearPerturbLANHelpers

private lemma quad_one_eq (I₀_mat : Matrix (Fin 1) (Fin 1) ℝ) (h : ℝ) (hI₀ : 0 ≤ I₀_mat 0 0) :
    ⟪(WithLp.toLp 2 ![h] : EuclideanSpace ℝ (Fin 1)),
      I₀_mat.toEuclideanLin (WithLp.toLp 2 ![h])⟫ = (h * √(I₀_mat 0 0)) ^ 2 := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.cons_val_zero,
    mul_pow, Real.sq_sqrt hI₀]; ring

private lemma posSemidef_matrix_one {c : ℝ} (hc : 0 ≤ c) : (Matrix.of ![![c]]).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i; fin_cases j; simp,
    fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, star_trivial]; nlinarith [sq_nonneg (x 0)]

private lemma continuous_toLp_one :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i; exact continuous_id

private lemma tendstoInDistribution_of_hasLaw {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    [MeasurableSpace F] [TopologicalSpace F] [BorelSpace F]
    {ν : Measure E} [IsProbabilityMeasure ν] {μ : Measure F} [IsProbabilityMeasure μ]
    {X : (i : ι) → Ω i → E} {g : E → F}
    (hX : TendstoInDistribution X l id P ν) (hg : Continuous g) (hlaw : HasLaw g μ ν) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l id P μ := by
  have hcomp := hX.continuous_comp hg
  have _ : IsProbabilityMeasure (ν.map (g ∘ id)) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  have hpm : (ν.map (g ∘ id)).toProbabilityMeasure = (μ.map id).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr <| by
      simpa only [Function.comp_id, Measure.map_id] using hlaw.map_eq
  exact ⟨hcomp.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp.tendsto⟩

private lemma integral_eval_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) {f : α → ℝ} (hf : AEMeasurable f μ) :
    ∫ x : Fin n → α, f (x i) ∂Measure.pi (fun _ : Fin n ↦ μ) = ∫ a, f a ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private lemma abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht; have hpos : 0 < 1 + t := by linarith [ht.1]
    exact (((by simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne' :
        HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t).sub
      ((hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)))).congr_deriv
      (by field_simp [hpos.ne']; ring)
  have hsign (σ s : ℝ) (hσ : |σ| = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) : |g (σ * s)| ≤ s ^ 3 := by
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) s, σ * t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun t ht ↦ by
      have habs : |σ * t| ≤ 1 / 2 := by
        rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]; linarith [ht.2]
      exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ g (σ * x)) (((σ * t) ^ 2 / (1 + σ * t)) * σ) t := fun t ht ↦ by
      simpa [Function.comp_def] using
        (hderiv (σ * t) (hmem t ht)).comp t ((hasDerivAt_id t).const_mul σ)
    have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x ↦ g (σ * x)) (f' := fun t ↦ ((σ * t) ^ 2 / (1 + σ * t)) * σ)
      (B := fun x : ℝ ↦ 2 / 3 * x ^ 3) (B' := fun t : ℝ ↦ 2 * t ^ 2)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [g])
      (fun t ↦ by convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1; ring)
      (fun t ht ↦ by
        have hmt := hmem t ⟨ht.1, ht.2.le⟩; have hpos : 0 < 1 + σ * t := by linarith [hmt.1]
        rw [Real.norm_eq_abs, abs_mul, hσ, mul_one, abs_div, abs_of_nonneg (sq_nonneg _),
          abs_of_pos hpos, div_le_iff₀ hpos, mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
        nlinarith [sq_nonneg t, hmt.1]) ⟨hs0, le_rfl⟩
    rw [Real.norm_eq_abs] at hle; nlinarith [pow_nonneg hs0 3]
  rcases le_or_gt 0 u with hu0 | hu0
  · simpa [abs_of_nonneg hu0] using hsign 1 u (by norm_num) hu0 (by rwa [abs_of_nonneg hu0] at hu)
  · simpa [abs_of_neg hu0] using hsign (-1) (-u) (by norm_num) (by linarith)
      (by linarith [(abs_le.mp hu).1])

private lemma hasLaw_eval_zero_multivariateGaussian_one (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (gaussianReal m (NNReal.mk v hv))
      (multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![v]])) := by
  refine ⟨(PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aemeasurable, ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (WithLp.toLp 2 ![m]) e
    (posSemidef_matrix_one hv)
  have hqe : ⟪e, (Matrix.of ![![v]]).toEuclideanLin e⟫ = v := by
    simpa [e, Real.sq_sqrt hv] using quad_one_eq (Matrix.of ![![v]]) 1 hv
  rwa [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪e, z⟫) = fun z ↦ z 0 by
        ext z; simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct],
      show ⟪e, WithLp.toLp 2 ![m]⟫ = m by
        simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct],
      show ⟪e, (Matrix.of ![![v]]).toEuclideanLin e⟫.toNNReal = NNReal.mk v hv by
        rw [hqe]; ext; exact Real.coe_toNNReal v hv] at hmap

private lemma map_toLp_one_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) =
      multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![(v : ℝ)]]) := by
  have hlaw : (multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![(v : ℝ)]])).map
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = gaussianReal m v :=
    (hasLaw_eval_zero_multivariateGaussian_one m v.val_nonneg).map_eq
  rw [← hlaw, Measure.map_map continuous_toLp_one.measurable
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable,
    show (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) ∘
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = id by ext z i; fin_cases i; simp, Measure.map_id]

private lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
    (le_max_left b 0).trans <| by
      rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hx⟩).comp
    tendsto_natCast_atTop_atTop

section PiHelpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {ω : α → ℝ}

private lemma integrable_sq_of_ae_abs_le {f : α → ℝ} (hf : AEMeasurable f μ) {C : ℝ}
    (hbdd : ∀ᵐ a ∂μ, |f a| ≤ C) : Integrable (fun a ↦ f a ^ 2) μ :=
  Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (C ^ 2) <|
    hbdd.mono fun _ ha ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2

private lemma tendsto_measureReal_avg_sq_sub_mean (hω_meas : AEMeasurable ω μ)
    {C : ℝ} (hω_bdd : ∀ᵐ x ∂μ, |ω x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi (fun _ : Fin n ↦ μ)).real
      {x : Fin n → α | δ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - ∫ a, ω a ^ 2 ∂μ|})
      atTop (𝓝 0) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  let g : α → ℝ := fun a ↦ ω a ^ 2 - I₀
  let V : ℝ := ∫ a, g a ^ 2 ∂μ
  have hg_aem : AEMeasurable g μ := (hω_meas.pow_const 2).sub_const I₀
  have hg_bdd : ∀ᵐ a ∂μ, |g a| ≤ C ^ 2 + |I₀| :=
    hω_bdd.mono fun a ha ↦ (abs_sub _ _).trans <| add_le_add (by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2) le_rfl
  have hg_mean : ∫ a, g a ∂μ = 0 := by
    rw [integral_sub (integrable_sq_of_ae_abs_le hω_meas hω_bdd) (integrable_const I₀)]; simp [I₀]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using ((tendsto_const_nhds (x := V / δ ^ 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by dsimp; ring :
      Tendsto (fun n : ℕ ↦ V / (δ ^ 2 * (n : ℝ))) atTop (𝓝 0))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P₀ : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μ)
  have hqmp (i : Fin n) := (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving
  have hg_c (i : Fin n) : AEMeasurable (fun x : Fin n → α ↦ g (x i)) P₀ :=
    hg_aem.comp_quasiMeasurePreserving (hqmp i)
  have hindep : iIndepFun (fun i (x : Fin n → α) ↦ g (x i)) P₀ :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ ↦ g) (fun _ ↦ hg_aem)
  let S : (Fin n → α) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i)
  have hcross (i j : Fin n) : Integrable (fun x : Fin n → α ↦ g (x i) * g (x j)) P₀ :=
    Integrable.of_bound ((hg_c i).mul (hg_c j)).aestronglyMeasurable ((C ^ 2 + |I₀|) ^ 2) <|
      ((hqmp i).ae hg_bdd).mp <| ((hqmp j).ae hg_bdd).mono fun x hj hi ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  have hS_sq_eq : (fun x ↦ S x ^ 2) =
      fun x ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g (x i) * g (x j) := by
    ext x; dsimp only [S]; rw [mul_pow, sq (∑ i : Fin n, g (x i)), Finset.sum_mul_sum]
  have hS_sq_int_val : ∫ x, S x ^ 2 ∂P₀ = V / (n : ℝ) := by
    rw [hS_sq_eq, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hcross i j]
    have hinner (i : Fin n) : (∫ x, ∑ j : Fin n, g (x i) * g (x j) ∂P₀) = V := by
      rw [integral_finsetSum _ fun j _ ↦ hcross i j, Finset.sum_eq_single i]
      · simp_rw [← sq]; exact integral_eval_pi i (hg_aem.pow_const 2)
      · intro j _ hji
        rw [(hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
            (hg_c i).aestronglyMeasurable (hg_c j).aestronglyMeasurable,
          integral_eval_pi i hg_aem, hg_mean, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmarkov : δ ^ 2 * P₀.real {x : Fin n → α | δ ^ 2 ≤ S x ^ 2} ≤ V / (n : ℝ) := by
    rw [← hS_sq_int_val]
    simpa [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P₀ fun x ↦ sq_nonneg (S x)) (by
        rw [hS_sq_eq]
        exact (integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hcross i j).const_mul _) (δ ^ 2)
  have hset : {x : Fin n → α | δ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀|} ⊆
      {x : Fin n → α | δ ^ 2 ≤ S x ^ 2} := fun x hx ↦ by
    have hSx : (n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀ = S x := by
      dsimp only [S, g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
    simp only [Set.mem_ofPred_eq, hSx] at hx ⊢
    rw [← sq_abs (S x)]; exact pow_le_pow_left₀ hδ.le hx 2
  have hle := (mul_le_mul_of_nonneg_left (measureReal_mono hset) (sq_nonneg δ)).trans hmarkov
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hδ) hn_pos)]; rw [le_div_iff₀ hn_pos] at hle; linarith

private lemma tendstoInDistribution_score_pi (hω_meas : AEMeasurable ω μ)
    (hω_mean : ∫ x, ω x ∂μ = 0) {C : ℝ} (hω_C : ∀ᵐ a ∂μ, |ω a| ≤ C) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))])
      atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ))
      (multivariateGaussian 0 (Matrix.of ![![∫ a, ω a ^ 2 ∂μ]])) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let P₀ : (n : ℕ) → Measure (Fin n → α) := fun n ↦ Measure.pi (fun _ : Fin n ↦ μ)
  let X : (n : ℕ) → ℕ → (Fin n → α) → ℝ :=
    fun n j x ↦ if hj : j < n then (√(n : ℝ))⁻¹ * ω (x ⟨j, hj⟩) else 0
  have hLind : IsLindebergArray X (fun n ↦ n) P₀ := by
    rw [isLindebergArray_iff]
    refine ⟨fun n j hj ↦ ?_, fun ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    · rw [show X n j = fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ * ω (x ⟨j, hj⟩) by ext x; simp [X, hj]]
      exact (((memLp_two_iff_integrable_sq hω_meas.aestronglyMeasurable).mpr
        (integrable_sq_of_ae_abs_le hω_meas hω_C)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) ⟨j, hj⟩)).const_mul _
    · filter_upwards [tendsto_sqrt_natCast_atTop.eventually_gt_atTop (C / ε),
        eventually_ge_atTop 1] with n hn_gt hn1
      have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
      symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < n := Finset.mem_range.mp hj
      have hzero : ∀ᵐ x ∂P₀ n, ¬ (ε < |X n j x|) :=
        ((measurePreserving_eval (fun _ : Fin n ↦ μ) ⟨j, hjk⟩).quasiMeasurePreserving.ae hω_C).mono
          fun x hx ↦ by
            simp only [X, hjk, ↓reduceDIte, abs_mul, abs_inv, abs_of_pos hn_pos, not_lt]
            exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hn_pos.le)).trans
              ((inv_mul_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hn_gt)).le
      exact setIntegral_measure_zero _ (by simpa only [not_not] using ae_iff.mp hzero)
  have hindep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) (P₀ n) := by
    let emb : Finset.range n → Fin n := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    rw [show (Finset.range n).restrict (X n) = fun j x ↦
        (fun (i : Fin n) (y : Fin n → α) ↦ (√(n : ℝ))⁻¹ * ω (y i)) (emb j) x by
      ext j x; simp [X, emb, Finset.mem_range.mp j.property]]
    exact iIndepFun.precomp (g := emb) (fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab))
      (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun (_ : Fin n) a ↦ (√(n : ℝ))⁻¹ * ω a)
        (fun _ ↦ hω_meas.const_mul _))
  have hmean (n j : ℕ) (hj : j < n) : ∫ x, X n j x ∂P₀ n = 0 := by
    rw [show X n j = fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ * ω (x ⟨j, hj⟩) by ext x; simp [X, hj],
      integral_const_mul, integral_eval_pi ⟨j, hj⟩ hω_meas, hω_mean, mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ x, X n j x ^ 2 ∂P₀ n) atTop
      (𝓝 ((NNReal.mk I₀ hI₀_nn : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only
    rw [Finset.sum_congr rfl fun j hj ↦ (by
        have hjk : j < n := Finset.mem_range.mp hj
        rw [show (fun x : Fin n → α ↦ X n j x ^ 2) = fun x ↦ (n : ℝ)⁻¹ * ω (x ⟨j, hjk⟩) ^ 2 by
            ext x; simp only [X, hjk, ↓reduceDIte, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le],
          integral_const_mul, integral_eval_pi ⟨j, hjk⟩ (hω_meas.pow_const 2)] :
        ∫ x, X n j x ^ 2 ∂P₀ n = (n : ℝ)⁻¹ * I₀),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel_left₀ hn_pos.ne']; rfl
  rw [show (fun (n : ℕ) (x : Fin n → α) ↦
        (WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))] : EuclideanSpace ℝ (Fin 1))) =
      fun n x ↦ WithLp.toLp 2 ![∑ j ∈ Finset.range n, X n j x] by
    ext n x i; fin_cases i; dsimp
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j ↦ X n j x)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [X, k.isLt]]
  exact tendstoInDistribution_of_hasLaw
    (g := fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)))
    (hLind.tendstoInDistribution_sum hindep hmean hvar
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk I₀ hI₀_nn)))) continuous_toLp_one
    ⟨continuous_toLp_one.measurable.aemeasurable,
      (map_toLp_one_gaussianReal 0 (NNReal.mk I₀ hI₀_nn)).trans <| by
        congr 1; ext i; fin_cases i; simp⟩

private lemma rnDeriv_linearPerturbPi (hω_meas : AEMeasurable ω μ) (hω_mean : ∫ x, ω x ∂μ = 0)
    {C : ℝ} (hω_C : ∀ᵐ a ∂μ, |ω a| ≤ C) (h : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ n : ℕ in atTop,
      (fun x : Fin n → α ↦
        ((linearPerturbPi μ ω n (0 + (√(n : ℝ))⁻¹ • h)).rnDeriv
          (linearPerturbPi μ ω n 0) x).toReal) =ᵐ[linearPerturbPi μ ω n 0]
      fun x ↦ Real.exp (∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω (x i))) := by
  have hω_int : Integrable ω μ := Integrable.of_bound hω_meas.aestronglyMeasurable C <|
    hω_C.mono fun a ha ↦ by rwa [Real.norm_eq_abs]
  filter_upwards [tendsto_sqrt_natCast_atTop.eventually_ge_atTop (2 * |h 0| * max C 0 + 1),
    eventually_ge_atTop 1] with n hn_ge hn1
  rw [linearPerturbPi_zero]
  let P₀ : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μ)
  let θ : ℝ := h 0 / √(n : ℝ)
  have hpos_ae : ∀ᵐ a ∂μ, 1 / 2 ≤ 1 + θ * ω a := hω_C.mono fun a ha ↦ by
    have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hle : |θ| * max C 0 ≤ 1 / 2 := by
      dsimp only [θ]; rw [abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      linarith
    have h1 : |θ * ω a| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (ha.trans (le_max_left C 0)) (abs_nonneg _)).trans hle
    linarith [(abs_le.mp h1).1]
  have hnn_ae : ∀ᵐ a ∂μ, 0 ≤ 1 + θ * ω a := hpos_ae.mono fun _ ha ↦ by linarith
  have hint_dens : Integrable (fun a ↦ 1 + θ * ω a) μ :=
    (integrable_const (1 : ℝ)).add (hω_int.const_mul θ)
  have hint_one : ∫ a, (1 + θ * ω a) ∂μ = 1 := by
    rw [integral_add (integrable_const (1 : ℝ)) (hω_int.const_mul θ), integral_const, probReal_univ,
      one_smul, integral_const_mul, hω_mean, mul_zero, add_zero]
  have _ : IsProbabilityMeasure (μ.withDensity (fun a ↦ ENNReal.ofReal (1 + θ * ω a))) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hnn_ae hint_dens hint_one
  have hf_aem : AEMeasurable
      (fun x : Fin n → α ↦ ∏ i : Fin n, ENNReal.ofReal (1 + θ * ω (x i))) P₀ :=
    Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (((hω_meas.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving).const_mul
        θ).const_add 1)
  rw [show linearPerturbPi μ ω n (0 + (√(n : ℝ))⁻¹ • h) =
        P₀.withDensity (fun x ↦ ∏ i : Fin n, ENNReal.ofReal (1 + θ * ω (x i))) by
      rw [linearPerturbPi_def, show (0 + (√(n : ℝ))⁻¹ • h) 0 = θ by simp [θ, div_eq_inv_mul],
        linearPerturbMeasure_eq_withDensity hnn_ae hint_dens hint_one]
      exact TauCeti.pi_withDensity₀ (fun _ : Fin n ↦ μ) fun _ ↦
        ENNReal.measurable_ofReal.comp_aemeasurable ((hω_meas.const_mul θ).const_add 1),
    withDensity_congr_ae hf_aem.ae_eq_mk]
  filter_upwards [P₀.rnDeriv_withDensity hf_aem.measurable_mk, hf_aem.ae_eq_mk, ae_all_iff.mpr
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hpos_ae]
    with x hx_rn hx_mk hx_pos
  rw [hx_rn, ← hx_mk, ENNReal.toReal_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi_pos : 0 < 1 + θ * ω (x i) := by linarith [hx_pos i]
  rw [ENNReal.toReal_ofReal hi_pos.le, Real.exp_log hi_pos]

private lemma tendsto_remainder_linearPerturbPi (hω_meas : AEMeasurable ω μ)
    {C : ℝ} (hω_C : ∀ᵐ a ∂μ, |ω a| ≤ C) (h : EuclideanSpace ℝ (Fin 1)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (linearPerturbPi μ ω n 0).real
      {x : Fin n → α | ε ≤ |∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω (x i)) -
        (⟪h, WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))]⟫ -
          (1 / 2) * ⟪h, (Matrix.of ![![∫ a, ω a ^ 2 ∂μ]]).toEuclideanLin h⟫)|}) atTop (𝓝 0) := by
  let I₀ : ℝ := ∫ a, ω a ^ 2 ∂μ
  let C' : ℝ := max C 0
  have hω_C' : ∀ᵐ a ∂μ, |ω a| ≤ C' := hω_C.mono fun a ha ↦ ha.trans (le_max_left C 0)
  have hquad : ⟪h, (Matrix.of ![![∫ a, ω a ^ 2 ∂μ]]).toEuclideanLin h⟫ = h 0 ^ 2 * I₀ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    simp only [I₀, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero]; ring
  simp_rw [linearPerturbPi_zero, hquad]
  by_cases hh0 : h 0 = 0
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {x : Fin n → α | ε ≤ |∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω (x i)) -
        (⟪h, WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))]⟫ -
          (1 / 2) * (h 0 ^ 2 * I₀))|} = ∅ by
      ext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hh0, hε], measureReal_empty]
  · have hh_sq_pos : 0 < h 0 ^ 2 := sq_pos_of_ne_zero hh0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measureReal_avg_sq_sub_mean hω_meas hω_C' (div_pos hε hh_sq_pos))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [tendsto_sqrt_natCast_atTop.eventually_ge_atTop (2 * |h 0| * C' + 1),
      eventually_ge_atTop 1,
      tendsto_sqrt_natCast_atTop.eventually_gt_atTop (2 * (|h 0| * C') ^ 3 / ε)] with
      n hn_ge hn1 hn_cube
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let θ : ℝ := h 0 / √(n : ℝ)
    have hle : |θ| * C' ≤ 1 / 2 := by
      dsimp only [θ]; rw [abs_div, abs_of_pos hsqrt_pos, div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]
      linarith
    have hcube_lt : (|h 0| * C') ^ 3 / √(n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hsqrt_pos]; linarith [(div_lt_iff₀ hε).mp hn_cube]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hω_C'] with
      x hx_C hx_mem
    change ε / h 0 ^ 2 ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀|
    let u : Fin n → ℝ := fun i ↦ θ * ω (x i)
    let rem : Fin n → ℝ := fun i ↦ Real.log (1 + u i) - (u i - u i ^ 2 / 2)
    have htaylor : |∑ i, rem i| ≤ (|h 0| * C') ^ 3 / √(n : ℝ) := by
      calc |∑ i, rem i| ≤ ∑ i, |rem i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |u i| ^ 3 := Finset.sum_le_sum fun i _ ↦ abs_log_one_add_sub_quad_le <| by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hx_C i) (abs_nonneg θ)).trans hle
        _ ≤ ∑ _i : Fin n, (|h 0| * C' / √(n : ℝ)) ^ 3 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (by
              rw [abs_mul, show |θ| = |h 0| / √(n : ℝ) by
                dsimp only [θ]; rw [abs_div, abs_of_pos hsqrt_pos], div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hx_C i) (abs_nonneg _)) hsqrt_pos.le) 3
        _ = (|h 0| * C') ^ 3 / √(n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              show √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) by rw [pow_succ, Real.sq_sqrt hn_pos.le]]
            field_simp [hn_pos.ne', hsqrt_pos.ne']
    have htri := abs_sub (∑ i, rem i)
      ((1 / 2) * h 0 ^ 2 * ((n : ℝ)⁻¹ * (∑ i : Fin n, ω (x i) ^ 2) - I₀))
    rw [show (∑ i, rem i) - (1 / 2) * h 0 ^ 2 * ((n : ℝ)⁻¹ * (∑ i, ω (x i) ^ 2) - I₀) =
        (∑ i, Real.log (1 + u i)) -
          (⟪h, WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i, ω (x i))]⟫ - (1 / 2) * (h 0 ^ 2 * I₀)) by
        have hinner : ⟪h, WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i, ω (x i))]⟫ = ∑ i, u i := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
            star_trivial, Matrix.cons_val_zero, Finset.mul_sum, Finset.sum_mul, u, θ]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hsq : ∑ i, u i ^ 2 = h 0 ^ 2 * ((n : ℝ)⁻¹ * ∑ i, ω (x i) ^ 2) := by
          simp_rw [show ∀ i : Fin n, u i ^ 2 = h 0 ^ 2 * (n : ℝ)⁻¹ * ω (x i) ^ 2 by
            intro i; dsimp only [u, θ]; rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring,
            ← Finset.mul_sum]; ring
        have hsub : ∑ i, rem i = (∑ i, Real.log (1 + u i)) - (∑ i, u i) + (∑ i, u i ^ 2) / 2 := by
          simp_rw [rem, sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_div]; ring
        rw [hinner, hsub, hsq]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * h 0 ^ 2)] at htri
    rw [div_le_iff₀ hh_sq_pos]
    linarith [show ε ≤ |∑ i, Real.log (1 + u i) -
      (⟪h, WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i, ω (x i))]⟫ - (1 / 2) * (h 0 ^ 2 * I₀))|
      from hx_mem]

end PiHelpers

end LinearPerturbLANHelpers

section LinearPerturbLAN

/-- **Linear-Density Perturbation i.i.d. LAN Theorem**: on any probability space `(α, μ)`, given
an almost everywhere measurable, centered (`∫ ω dμ = 0`), essentially bounded score function
`ω : α → ℝ`, the `n`-fold i.i.d. linear-density perturbation family `linearPerturbPi μ ω` satisfies
two-sided `ProbabilityTheory.HasLAN` at `θ₀ = 0` with rate `r n = √(n : ℝ)`, central score
`Δ n x = toLp 2 ![(√n)⁻¹ * ∑ i, ω (x i)]`, log-likelihood ratio
`Λ n h x = ∑ i, log (1 + (h 0 / √n) * ω (x i))`, and Fisher information matrix
`Matrix.of ![![∫ x, ω x ^ 2 ∂μ]]`. -/
theorem hasLAN_linearPerturbPi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {ω : α → ℝ} (hω_meas : AEMeasurable ω μ) (hω_mean : ∫ x, ω x ∂μ = 0)
    (hω_bdd : ∃ C : ℝ, ∀ᵐ x ∂μ, |ω x| ≤ C) :
    HasLAN atTop (linearPerturbPi μ ω) (0 : EuclideanSpace ℝ (Fin 1))
      (fun n ↦ √(n : ℝ))
      (fun n x ↦ WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))])
      (fun n h x ↦ ∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω (x i)))
      (Matrix.of ![![∫ x, ω x ^ 2 ∂μ]]) := by
  obtain ⟨C, hω_C⟩ := hω_bdd
  have hcoord (n : ℕ) (i : Fin n) :
      AEMeasurable (fun x : Fin n → α ↦ ω (x i)) (Measure.pi (fun _ : Fin n ↦ μ)) :=
    hω_meas.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving
  exact ⟨posSemidef_matrix_one (integral_nonneg fun _ ↦ sq_nonneg _),
    (eventually_ge_atTop 1).mono fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn),
    tendsto_sqrt_natCast_atTop,
    by simpa only [linearPerturbPi_zero] using tendstoInDistribution_score_pi hω_meas hω_mean hω_C,
    fun h n ↦ (continuous_toLp_one.measurable.comp_aemeasurable
      ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord n i).const_mul _)).mono_ac
      (linearPerturbPi_absolutelyContinuous μ ω n _),
    fun h n ↦ by
      rw [linearPerturbPi_zero]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        Real.measurable_log.comp_aemeasurable (((hcoord n i).const_mul _).const_add 1),
    fun h ↦ Eventually.of_forall fun n ↦ by
      rw [linearPerturbPi_zero]; exact linearPerturbPi_absolutelyContinuous μ ω n _,
    fun h ↦ rnDeriv_linearPerturbPi hω_meas hω_mean hω_C h,
    fun h _ hε ↦ tendsto_remainder_linearPerturbPi hω_meas hω_C h hε⟩

end LinearPerturbLAN

/-! ### 2. Scalar Le Cam Third-Lemma Shift Corollary Under 1D LAN -/

section ScalarLeCamShift

/-- **Scalar Le Cam Third-Lemma Shift under 1D LAN**: if `(P_i)` satisfies `HasLAN` on
`EuclideanSpace ℝ (Fin 1)` along a countably generated filter `l`, and `T i : Ω i → ℝ` converges
jointly with `Δ i · 0` under `P i θ₀` to a centered bivariate Gaussian with covariance
`Matrix.of ![![σ ^ 2, τ], ![τ, I₀_mat 0 0]]`, then under `P i (θ₀ + (r i)⁻¹ • toLp 2 ![h])`, `T`
converges in distribution to `gaussianReal (h * τ) (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem HasLAN.tendstoInDistribution_scalar_shift
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → EuclideanSpace ℝ (Fin 1) → Measure (Ω i)}
    [∀ i θ, IsProbabilityMeasure (P i θ)] {θ₀ : EuclideanSpace ℝ (Fin 1)} {r : ι → ℝ}
    {Δ : (i : ι) → Ω i → EuclideanSpace ℝ (Fin 1)}
    {Λ : (i : ι) → EuclideanSpace ℝ (Fin 1) → Ω i → ℝ} {I₀_mat : Matrix (Fin 1) (Fin 1) ℝ}
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) {T : (i : ι) → Ω i → ℝ} {σ τ : ℝ} (h : ℝ)
    (hS₂ : (Matrix.of ![![σ ^ 2, τ], ![τ, I₀_mat 0 0]]).PosSemidef)
    (hJoint : TendstoInDistribution (fun i ω ↦ WithLp.toLp 2 ![T i ω, Δ i ω 0]) l
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ P i θ₀) (multivariateGaussian 0 (Matrix.of ![![σ ^ 2, τ], ![τ, I₀_mat 0 0]])))
    (hT_loc : ∀ i, AEMeasurable (T i) (P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h]))) :
    TendstoInDistribution T l (id : ℝ → ℝ)
      (fun i ↦ P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h]))
      (gaussianReal (h * τ) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  let h_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![h]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![σ ^ 2, τ], ![τ, I₀_mat 0 0]]
  have hI₀_nn : 0 ≤ I₀_mat 0 0 := by
    have := hLAN.inner_toEuclideanLin_nonneg (WithLp.toLp 2 ![1])
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM] at this
    simpa [dotProduct, Matrix.mulVec] using this
  let v_nn : ℝ≥0 := NNReal.mk (h ^ 2 * I₀_mat 0 0) (mul_nonneg (sq_nonneg h) hI₀_nn)
  let S_mat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![σ ^ 2]]
  let g_map : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun z ↦ (WithLp.toLp 2 ![z 0], h * z 1 - (1 / 2) * (v_nn : ℝ))
  have hJoint0 := hJoint.continuous_comp (g := g_map) <|
    (continuous_toLp_one.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).prodMk
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).sub continuous_const)
  have hJointΛ : TendstoInDistribution (fun i ω ↦ (WithLp.toLp 2 ![T i ω], Λ i h_vec ω)) l
      g_map (fun i ↦ P i θ₀) (multivariateGaussian 0 S₂) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hJoint0
      (fun i ↦ (measurable_fst.comp_aemeasurable (hJoint0.forall_aemeasurable i)).prodMk
        (hLAN.aemeasurable_llr h_vec i)) fun ε hε ↦
          (hLAN.tendsto_remainder h_vec hε).congr fun i ↦ ?_
    congr 1; ext ω
    have h1 : ⟪h_vec, Δ i ω⟫ = h * Δ i ω 0 := by
      simp [h_vec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have h2 : ⟪h_vec, I₀_mat.toEuclideanLin h_vec⟫ = (v_nn : ℝ) := by
      rw [quad_one_eq I₀_mat h hI₀_nn, mul_pow, Real.sq_sqrt hI₀_nn]; rfl
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, Function.comp_apply, g_map, Real.dist_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, h1, h2]
    rw [max_eq_right (abs_nonneg _)]
  have hshift_vec : TendstoInDistribution (fun i ω ↦ WithLp.toLp 2 ![T i ω]) l
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fun i ↦ P i (θ₀ + (r i)⁻¹ • h_vec))
      (multivariateGaussian (0 + WithLp.toLp 2 ![h * τ]) S_mat) := by
    refine tendstoInDistribution_multivariateGaussian_shift_of_eventually_ac
      (μ := 0) (τ := WithLp.toLp 2 ![h * τ]) (S := S_mat) (v := v_nn)
      (posSemidef_matrix_one (sq_nonneg σ)) hJointΛ (fun u s ↦ ?_) HasLaw.id
      (fun i ↦ continuous_toLp_one.measurable.comp_aemeasurable (hT_loc i))
      (hLAN.eventually_ac h_vec) (hLAN.eventually_rnDeriv h_vec)
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u 0, s * h]
    refine ⟨⟪q, S₂.toEuclideanLin q⟫.toNNReal, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ (by
          rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
          exact hS₂.dotProduct_mulVec_nonneg q.ofLp),
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S_mat u,
        Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
      simp only [q, S₂, S_mat, v_nn, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, NNReal.coe_mk]; ring
    · have hsh := gaussianReal_add_const
        (⟨(continuous_const.inner continuous_id).measurable.aemeasurable, by
          simpa [inner_zero_right] using
            TauCeti.Probability.map_inner_multivariateGaussian 0 q hS₂⟩ :
          HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, z⟫)
            (gaussianReal 0 ⟪q, S₂.toEuclideanLin q⟫.toNNReal) (multivariateGaussian 0 S₂))
        (-(s * (v_nn : ℝ) / 2))
      rw [zero_add] at hsh
      rwa [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, z⟫ + -(s * (v_nn : ℝ) / 2)) =
          fun z ↦ ⟪u, WithLp.toLp 2 ![z 0]⟫ + s * (h * z 1 - (1 / 2) * (v_nn : ℝ)) by
            ext z; simp only [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
              Fin.sum_univ_two, Fin.sum_univ_one, star_trivial, Matrix.cons_val_zero,
              Matrix.cons_val_one]; ring,
        show -(s * (v_nn : ℝ) / 2) =
          ⟪u, (0 : EuclideanSpace ℝ (Fin 1))⟫ - s * (v_nn : ℝ) / 2 by simp] at hsh
  rw [zero_add] at hshift_vec
  simpa only [Matrix.cons_val_zero] using tendstoInDistribution_of_hasLaw hshift_vec
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    (hasLaw_eval_zero_multivariateGaussian_one (h * τ) (sq_nonneg σ))

end ScalarLeCamShift

/-! ### 3. Standard Normal Upper Quantile and Local Limiting Power -/

section NormalUpperQuantile

/-- The standard normal upper `α`-quantile `z_α := Φ⁻¹(1 - α)`, defined via `TauCeti`'s Gaussian
quantile function `(gaussianReal 0 1).quantile (1 - α)`. -/
noncomputable def normalUpperQuantile (α : ℝ) : ℝ := (gaussianReal 0 1).quantile (1 - α)

/-- Definitional unfolding of `ProbabilityTheory.normalUpperQuantile`. -/
theorem normalUpperQuantile_def (α : ℝ) :
    normalUpperQuantile α = (gaussianReal 0 1).quantile (1 - α) := rfl

/-- Closed-form inverse-error-function formula for `normalUpperQuantile α` when `α ∈ (0, 1)`. -/
theorem normalUpperQuantile_eq_sqrt_two_mul_erfInv {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    normalUpperQuantile α = √2 * Real.erfInv (1 - 2 * α) := by
  rw [normalUpperQuantile_def,
    TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  congr 2; ring

/-- For `α ∈ (0, 1)`, the standard Gaussian CDF at `normalUpperQuantile α` equals `1 - α`. -/
@[simp] theorem cdf_normalUpperQuantile {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) (normalUpperQuantile α) = 1 - α := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (by linarith [hα.2]) (by linarith [hα.1])

/-- For `α ∈ (0, 1)`, the upper-tail standard Gaussian mass above `normalUpperQuantile α` is `α`. -/
@[simp] theorem measureReal_Ioi_normalUpperQuantile {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (Set.Ioi (normalUpperQuantile α)) = α := by
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_normalUpperQuantile hα]; ring

/-- At level `α = 2⁻¹`, the standard normal upper quantile is `0`. -/
@[simp] theorem normalUpperQuantile_half : normalUpperQuantile 2⁻¹ = 0 := by
  apply (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective
  rw [cdf_normalUpperQuantile ⟨by norm_num, by norm_num⟩,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num

/-- `normalUpperQuantile` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_normalUpperQuantile :
    StrictAntiOn normalUpperQuantile (Set.Ioo (0 : ℝ) 1) := fun _ ha _ hb hab ↦ by
  by_contra! hle
  have := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hle
  rw [cdf_normalUpperQuantile ha, cdf_normalUpperQuantile hb] at this; linarith

end NormalUpperQuantile

section LocalLimitingPower

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {Q : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]

/-- **Upper-tail convergence for asymptotically Gaussian statistics**: if `T_i` converges in
distribution under `Q_i` along `l` to `gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))` with
`σ > 0`, then `(Q i).real {ω | c < T i ω} → 1 - cdf (gaussianReal 0 1) ((c - μ) / σ)`. -/
theorem tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal
    {T : (i : ι) → Ω i → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hT : TendstoInDistribution T l (id : ℝ → ℝ) Q
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) (c : ℝ) :
    Tendsto (fun i ↦ (Q i).real {ω | c < T i ω}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) ((c - μ) / σ))) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have _ : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hcdf : Tendsto (fun i ↦ cdf ((Q i).map (T i)) c) l (𝓝 (cdf (gaussianReal μ v) c)) := by
    simpa only [Measure.map_id] using
      hT.tendsto_cdf_of_continuousAt (by
        simpa only [Measure.map_id] using
          (Measure.continuous_cdf_of_noAtoms (gaussianReal μ v)).continuousAt)
  refine ((show cdf (gaussianReal μ v) c = cdf (gaussianReal 0 1) ((c - μ) / σ) by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv c]; simp [v, hσ.le]) ▸
    tendsto_const_nhds.sub hcdf).congr fun i ↦ ?_
  have _ : IsProbabilityMeasure ((Q i).map (T i)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.forall_aemeasurable i)).mpr inferInstance
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
    Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable i) measurableSet_Ioi,
    ← measureReal_def]; rfl

/-- **Pitman Local Limiting Power Formula (van der Vaart Thm. 14.7)**: if `r i * T i ω` converges
in distribution under `Q i` to `gaussianReal (h * μ') (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))` with
`σ₀ > 0`, then `(Q i).real {ω | normalUpperQuantile α < r i * T i ω / σ₀}` converges to
`1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * (μ' / σ₀))`. -/
theorem tendsto_measureReal_pitman_local_power {r : ι → ℝ} {T : (i : ι) → Ω i → ℝ}
    {h μ' σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hT : TendstoInDistribution (fun i ω ↦ r i * T i ω) l (id : ℝ → ℝ) Q
      (gaussianReal (h * μ') (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)))) (α : ℝ) :
    Tendsto (fun i ↦ (Q i).real {ω | normalUpperQuantile α < r i * T i ω / σ₀}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * (μ' / σ₀)))) := by
  have h1 := tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal hσ₀ hT
    (σ₀ * normalUpperQuantile α)
  rw [show (σ₀ * normalUpperQuantile α - h * μ') / σ₀ =
      normalUpperQuantile α - h * (μ' / σ₀) by field_simp [hσ₀.ne']] at h1
  refine h1.congr fun i ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, lt_div_iff₀ hσ₀, mul_comm (normalUpperQuantile α) σ₀]

/-- **Standardized Pitman Local Limiting Power Formula**: if `S_i` converges in distribution under
`Q_i` to `gaussianReal (h * c) 1`, then `(Q i).real {ω | normalUpperQuantile α < S i ω}` converges
to `1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * c)`. -/
theorem tendsto_measureReal_pitman_local_power_std {S : (i : ι) → Ω i → ℝ} {h c : ℝ}
    (hS : TendstoInDistribution S l (id : ℝ → ℝ) Q (gaussianReal (h * c) 1)) (α : ℝ) :
    Tendsto (fun i ↦ (Q i).real {ω | normalUpperQuantile α < S i ω}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * c))) := by
  simpa only [div_one] using
    tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal zero_lt_one
      ((show NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 by ext; norm_num).symm ▸ hS)
      (normalUpperQuantile α)

end LocalLimitingPower

/-! ### 4. LAN Asymptotic Power Upper Bound, Pitman Slope Bound, and Pitman ARE -/

section LANPowerBound

private lemma integral_eq_integral_mul_of_ac_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g L : Ω → ℝ}
    (hL_nn : ∀ ω, 0 ≤ L ω) (hac : Q ≪ P)
    (hrn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] L) : ∫ ω, g ω ∂Q = ∫ ω, g ω * L ω ∂P := by
  have hdens_ae : Q.rnDeriv P =ᵐ[P] fun ω ↦ ((L ω).toNNReal : ℝ≥0∞) := by
    filter_upwards [hrn, Q.rnDeriv_lt_top P] with ω hω hlt
    rw [← hω]; exact (ENNReal.ofReal_toReal hlt.ne).symm
  rw [(Measure.withDensity_rnDeriv_eq Q P hac).symm.trans (withDensity_congr_ae hdens_ae),
    integral_withDensity_eq_integral_smul₀
      ((Measure.measurable_rnDeriv Q P).ennreal_toReal.aemeasurable.congr hrn).real_toNNReal]
  exact integral_congr_ae (ae_of_all P fun ω ↦ by
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hL_nn ω), smul_eq_mul, mul_comm])

private lemma neyman_pearson_integral_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ Λ : Ω → ℝ} {c : ℝ}
    (hφ_meas : Measurable φ) (hφ_Icc : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1)
    (hΛ_aem : AEMeasurable Λ P) (hac : Q ≪ P)
    (hrn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] fun ω ↦ Real.exp (Λ ω)) :
    ∫ ω, φ ω ∂Q ≤
      Q.real {ω | c < Λ ω} + Real.exp c * (∫ ω, φ ω ∂P - P.real {ω | c < Λ ω}) := by
  let L : Ω → ℝ := fun ω ↦ Real.exp (Λ ω)
  let A : Set Ω := {ω | c < Λ ω}; let ψ : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hA : NullMeasurableSet A P := nullMeasurableSet_lt aemeasurable_const hΛ_aem
  have hL : Integrable L P := (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := P)).congr hrn
  have hφ_bdd : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hφ_Icc ω).1]; exact (hφ_Icc ω).2
  have hφ : Integrable φ P := Integrable.of_bound hφ_meas.aestronglyMeasurable 1 hφ_bdd
  have hψ : Integrable ψ P :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator₀ hA
  have hψL : Integrable (fun ω ↦ ψ ω * L ω) P :=
    hL.bdd_mul (c := 1) (aemeasurable_const.indicator₀ hA).aestronglyMeasurable <|
      ae_of_all _ fun ω ↦ by dsimp only [ψ]; by_cases hω : ω ∈ A <;> simp [hω]
  have hk_diff : Integrable (fun ω ↦ Real.exp c * (φ ω - ψ ω)) P := (hφ.sub hψ).const_mul _
  have hpt (ω : Ω) : φ ω * L ω ≤ ψ ω * L ω + Real.exp c * (φ ω - ψ ω) := by
    have : (φ ω - ψ ω) * (L ω - Real.exp c) ≤ 0 := by
      dsimp only [ψ, L]; by_cases hω : c < Λ ω
      · rw [Set.indicator_of_mem hω]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hφ_Icc ω).2])
          (by linarith [Real.exp_lt_exp.mpr hω])
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hφ_Icc ω).1])
          (by linarith [Real.exp_le_exp.mpr (not_lt.mp hω)])
    linarith
  rw [integral_eq_integral_mul_of_ac_rnDeriv (fun _ ↦ Real.exp_nonneg _) hac hrn,
    ← (by rw [integral_indicator₀ (hA.mono_ac hac), setIntegral_const, smul_eq_mul, mul_one] :
      ∫ ω, ψ ω ∂Q = Q.real A),
    ← (by rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one] :
      ∫ ω, ψ ω ∂P = P.real A),
    integral_eq_integral_mul_of_ac_rnDeriv (fun _ ↦ Real.exp_nonneg _) hac hrn]
  exact (integral_mono (hL.bdd_mul hφ_meas.aestronglyMeasurable hφ_bdd) (hψL.add hk_diff)
    hpt).trans_eq <| by
    simp only [Pi.add_apply]; rw [integral_add hψL hk_diff, integral_const_mul, integral_sub hφ hψ]

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → EuclideanSpace ℝ (Fin 1) → Measure (Ω i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
  {θ₀ : EuclideanSpace ℝ (Fin 1)} {r : ι → ℝ}
  {Δ : (i : ι) → Ω i → EuclideanSpace ℝ (Fin 1)}
  {Λ : (i : ι) → EuclideanSpace ℝ (Fin 1) → Ω i → ℝ} {I₀_mat : Matrix (Fin 1) (Fin 1) ℝ}

private lemma HasLAN.tendsto_measureReal_llr_gt_base [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) {h : ℝ} (hh : 0 < h) (hI₀ : 0 < I₀_mat 0 0) (c : ℝ) :
    Tendsto (fun i ↦ (P i θ₀).real {ω | c < Λ i (WithLp.toLp 2 ![h]) ω}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) ((c + (1 / 2) * (h * √(I₀_mat 0 0)) ^ 2) /
        (h * √(I₀_mat 0 0))))) := by
  let h_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![h]
  let s : ℝ := h * √(I₀_mat 0 0)
  have hv_eq : (⟨⟪h_vec, I₀_mat.toEuclideanLin h_vec⟫,
      hLAN.inner_toEuclideanLin_nonneg h_vec⟩ : ℝ≥0) = NNReal.mk (s ^ 2) (sq_nonneg s) := by
    ext; exact quad_one_eq I₀_mat h hI₀.le
  simpa only [sub_neg_eq_add, neg_mul] using
    tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal
      (mul_pos hh (Real.sqrt_pos.mpr hI₀)) (by
        simpa only [hv_eq, NNReal.coe_mk] using hLAN.tendstoInDistribution_llr h_vec :
        TendstoInDistribution (fun i ω ↦ Λ i h_vec ω) l (id : ℝ → ℝ) (fun i ↦ P i θ₀)
          (gaussianReal (-(1 / 2) * s ^ 2) (NNReal.mk (s ^ 2) (sq_nonneg s)))) c

private lemma HasLAN.tendsto_measureReal_llr_gt_alt [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) {h : ℝ} (hh : 0 < h) (hI₀ : 0 < I₀_mat 0 0) (c : ℝ) :
    Tendsto (fun i ↦ (P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h])).real
        {ω | c < Λ i (WithLp.toLp 2 ![h]) ω}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) ((c - (1 / 2) * (h * √(I₀_mat 0 0)) ^ 2) /
        (h * √(I₀_mat 0 0))))) := by
  classical
  let h_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![h]
  let Q : (i : ι) → Measure (Ω i) := fun i ↦ P i (θ₀ + (r i)⁻¹ • h_vec)
  let s : ℝ := h * √(I₀_mat 0 0)
  have hquad : ⟪h_vec, I₀_mat.toEuclideanLin h_vec⟫ = s ^ 2 := quad_one_eq I₀_mat h hI₀.le
  let lin_h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ⟪h_vec, z⟫ - (1 / 2) * s ^ 2
  have hlin_law : HasLaw lin_h
      (gaussianReal ((1 / 2) * s ^ 2) (NNReal.mk (s ^ 2) (sq_nonneg s)))
      (multivariateGaussian (I₀_mat.toEuclideanLin h_vec) I₀_mat) := by
    have hsh := gaussianReal_add_const
      (⟨(continuous_const.inner continuous_id).measurable.aemeasurable, by
        have hmap := TauCeti.Probability.map_inner_multivariateGaussian
          (I₀_mat.toEuclideanLin h_vec) h_vec hLAN.posSemidef
        rwa [hquad, show (s ^ 2).toNNReal = NNReal.mk (s ^ 2) (sq_nonneg s) by
          ext; exact Real.coe_toNNReal _ (sq_nonneg s)] at hmap⟩ :
        HasLaw (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪h_vec, z⟫)
          (gaussianReal (s ^ 2) (NNReal.mk (s ^ 2) (sq_nonneg s)))
          (multivariateGaussian (I₀_mat.toEuclideanLin h_vec) I₀_mat)) (-(1 / 2) * s ^ 2)
    rwa [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪h_vec, z⟫ + -(1 / 2) * s ^ 2) = lin_h by
        ext z; dsimp only [lin_h]; ring,
      show s ^ 2 + -(1 / 2) * s ^ 2 = (1 / 2) * s ^ 2 by ring] at hsh
  let Λ' : (i : ι) → Ω i → ℝ := fun i ↦ if Q i ≪ P i θ₀ then Λ i h_vec else fun _ ↦ 0
  have hΛ'_dist : TendstoInDistribution Λ' l (id : ℝ → ℝ) Q
      (gaussianReal ((1 / 2) * s ^ 2) (NNReal.mk (s ^ 2) (sq_nonneg s))) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge
      (tendstoInDistribution_of_hasLaw (g := lin_h)
        (hLAN.tendstoInDistribution_score_shift h_vec)
        ((continuous_const.inner continuous_id).sub continuous_const) hlin_law)
      (fun i ↦ by
        dsimp only [Λ']; split_ifs with hac_i
        · exact (hLAN.aemeasurable_llr h_vec i).mono_ac hac_i
        · exact aemeasurable_const) fun ε hε ↦ ?_
    refine ((isMutuallyContiguous_iff.mp
      (hLAN.isMutuallyContiguous_base h_vec)).1.tendsto_measureReal_dist_ge_outer
      (X := fun i ω ↦ Λ i h_vec ω - lin_h (Δ i ω)) (Y := fun _ _ ↦ (0 : ℝ)) (ε := ε) <|
      (hLAN.tendsto_remainder h_vec hε).congr fun i ↦ by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, lin_h, hquad]).congr'
      ?_
    filter_upwards [hLAN.eventually_ac h_vec] with i hac_i
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Λ', Q, hac_i, ↓reduceIte]
  refine (tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal
    (mul_pos hh (Real.sqrt_pos.mpr hI₀)) hΛ'_dist c).congr' ?_
  filter_upwards [hLAN.eventually_ac h_vec] with i hac_i
  simp only [Λ', Q, hac_i, ↓reduceIte]; rfl

/-- **LAN Asymptotic Power Upper Bound (van der Vaart Thm. 15.4)**: in any one-dimensional LAN
experiment `(P_i)` with positive Fisher information `I₀ := I₀_mat 0 0 > 0`, for any level
`α ∈ (0, 1)`, any local alternative `h ≥ 0`, and any sequence of measurable tests
`φ i : Ω i → ℝ` taking values in `[0, 1]` with asymptotic size
`limsup (∫ ω, φ i ω ∂(P i θ₀)) ≤ α`, the asymptotic local power satisfies
`limsup (∫ ω, φ i ω ∂(P i (θ₀ + (r i)⁻¹ • ![h]))) ≤ 1 - Φ(z_α - h * √I₀)`. -/
theorem HasLAN.limsup_integral_le_power_bound [l.IsCountablyGenerated] [l.NeBot]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (hI₀ : 0 < I₀_mat 0 0)
    {α h : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 ≤ h)
    {φ : (i : ι) → Ω i → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    (hφ_Icc : ∀ i ω, φ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hsize : Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i θ₀)) l ≤ α) :
    Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h]))) l ≤
      1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * √(I₀_mat 0 0)) := by
  let h_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![h]
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simpa only [show (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 by
      ext i; fin_cases i; simp, smul_zero, add_zero, zero_mul, sub_zero,
      cdf_normalUpperQuantile hα, sub_sub_cancel] using hsize
  · let s : ℝ := h * √(I₀_mat 0 0)
    have hs_pos : 0 < s := mul_pos hh_pos (Real.sqrt_pos.mpr hI₀)
    let c : ℝ := s * normalUpperQuantile α - (1 / 2) * s ^ 2
    let k : ℝ := Real.exp c; have hk_pos : 0 < k := Real.exp_pos c
    let Q : (i : ι) → Measure (Ω i) := fun i ↦ P i (θ₀ + (r i)⁻¹ • h_vec)
    let A : (i : ι) → Set (Ω i) := fun i ↦ {ω | c < Λ i h_vec ω}
    let L_Q : ℝ := 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - s)
    have hP_lim : Tendsto (fun i ↦ (P i θ₀).real (A i)) l (𝓝 α) := by
      simpa only [s, show (c + (1 / 2) * s ^ 2) / s = normalUpperQuantile α by
            dsimp only [c]; field_simp [hs_pos.ne']; ring,
          show 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α) = α by
            rw [cdf_normalUpperQuantile hα]; ring]
        using hLAN.tendsto_measureReal_llr_gt_base hh_pos hI₀ c
    have hQ_lim : Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 L_Q) := by
      simpa only [s, show (c - (1 / 2) * s ^ 2) / s = normalUpperQuantile α - s by
        dsimp only [c]; field_simp [hs_pos.ne']; ring, L_Q]
        using hLAN.tendsto_measureReal_llr_gt_alt hh_pos hI₀ c
    refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le l (x := 0) <|
        Eventually.of_forall fun i ↦ integral_nonneg fun ω ↦ (hφ_Icc i ω).1) ?_
    have hεk : 0 < ε / (3 * k) := div_pos hε (by positivity)
    filter_upwards [hLAN.eventually_ac h_vec, hLAN.eventually_rnDeriv h_vec,
      hQ_lim.eventually (gt_mem_nhds (by linarith : L_Q < L_Q + ε / 3)),
      hP_lim.eventually (lt_mem_nhds (by linarith : α - ε / (3 * k) < α)),
      Filter.eventually_lt_of_limsup_lt (hsize.trans_lt (by linarith : α < α + ε / (3 * k)))
        (Filter.isBoundedUnder_of ⟨1, fun i ↦
          (integral_mono (Integrable.of_bound (hφ_meas i).aestronglyMeasurable 1 <|
              ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hφ_Icc i ω).1]; exact (hφ_Icc i ω).2)
            (integrable_const 1) fun ω ↦ (hφ_Icc i ω).2).trans_eq (by simp)⟩)] with
      i hac_i hrn_i hi_Q hi_P hi_φP
    have hi_NP := neyman_pearson_integral_le (c := c) (hφ_meas i) (hφ_Icc i)
      (hLAN.aemeasurable_llr h_vec i) hac_i hrn_i
    have hdiff : k * (∫ ω, φ i ω ∂(P i θ₀) - (P i θ₀).real (A i)) ≤ 2 * ε / 3 := by
      rw [show 2 * ε / 3 = k * (2 * (ε / (3 * k))) by field_simp [hk_pos.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
    linarith

/-- **Pitman Slope Upper Bound (van der Vaart Thm. 15.4 corollary)**: if a sequence of measurable
tests `φ_i ∈ [0, 1]` has asymptotic size `≤ α ∈ (0, 1)` under a 1D LAN experiment with Fisher
information `I₀ := I₀_mat 0 0 > 0` and achieves asymptotic local power at least
`1 - Φ(z_α - h * s)` at some `h > 0`, then `s ≤ √I₀`. -/
theorem HasLAN.pitman_slope_le_sqrt_fisherInfo [l.IsCountablyGenerated] [l.NeBot]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (hI₀ : 0 < I₀_mat 0 0) {α h s : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h) {φ : (i : ι) → Ω i → ℝ}
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_Icc : ∀ i ω, φ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hsize : Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i θ₀)) l ≤ α)
    (hpower : 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * s) ≤
      Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h]))) l) :
    s ≤ √(I₀_mat 0 0) := by
  have := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
    (show cdf (gaussianReal 0 1) (normalUpperQuantile α - h * √(I₀_mat 0 0)) ≤
        cdf (gaussianReal 0 1) (normalUpperQuantile α - h * s) by
      linarith [hpower.trans
        (hLAN.limsup_integral_le_power_bound hI₀ hα hh.le hφ_meas hφ_Icc hsize)])
  exact le_of_mul_le_mul_left (by linarith) hh

/-- **Squared Pitman Slope Bound**: under the hypotheses of
`ProbabilityTheory.HasLAN.pitman_slope_le_sqrt_fisherInfo`, if `0 ≤ s` then `s ^ 2 ≤ I₀_mat 0 0`. -/
theorem HasLAN.pitman_slope_sq_le_fisherInfo [l.IsCountablyGenerated] [l.NeBot]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (hI₀ : 0 < I₀_mat 0 0) {α h s : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h) (hs : 0 ≤ s) {φ : (i : ι) → Ω i → ℝ}
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_Icc : ∀ i ω, φ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hsize : Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i θ₀)) l ≤ α)
    (hpower : 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * s) ≤
      Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h]))) l) :
    s ^ 2 ≤ I₀_mat 0 0 :=
  (pow_le_pow_left₀ hs
    (hLAN.pitman_slope_le_sqrt_fisherInfo hI₀ hα hh hφ_meas hφ_Icc hsize hpower) 2).trans_eq
    (Real.sq_sqrt hI₀.le)

/-- **Pitman asymptotic relative efficiency (ARE)** of a test with slope `slope₁` relative to a
test with slope `slope₂`, defined as `slope₁ ^ 2 / slope₂ ^ 2`. -/
noncomputable def pitmanARE (slope₁ slope₂ : ℝ) : ℝ := slope₁ ^ 2 / slope₂ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.pitmanARE`. -/
theorem pitmanARE_def (slope₁ slope₂ : ℝ) : pitmanARE slope₁ slope₂ = slope₁ ^ 2 / slope₂ ^ 2 := rfl

@[simp, grind =] theorem pitmanARE_self {s : ℝ} (hs : s ≠ 0) : pitmanARE s s = 1 :=
  div_self (pow_ne_zero 2 hs)

@[simp, grind =] theorem pitmanARE_zero_left (s : ℝ) : pitmanARE 0 s = 0 := by simp [pitmanARE_def]

theorem pitmanARE_nonneg (slope₁ slope₂ : ℝ) : 0 ≤ pitmanARE slope₁ slope₂ :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pitmanARE_pos {slope₁ slope₂ : ℝ} (h₁ : slope₁ ≠ 0) (h₂ : slope₂ ≠ 0) :
    0 < pitmanARE slope₁ slope₂ := div_pos (sq_pos_of_ne_zero h₁) (sq_pos_of_ne_zero h₂)

theorem pitmanARE_mul_symm {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) :
    pitmanARE s₁ s₂ * pitmanARE s₂ s₁ = 1 := by
  rw [pitmanARE_def, pitmanARE_def]; field_simp [h₁, h₂]

theorem pitmanARE_trans {s₁ s₂ s₃ : ℝ} (h₂ : s₂ ≠ 0) :
    pitmanARE s₁ s₂ * pitmanARE s₂ s₃ = pitmanARE s₁ s₃ := by
  rw [pitmanARE_def, pitmanARE_def, pitmanARE_def]; field_simp [h₂]

theorem pitmanARE_mono_left {s₁ s₁' s₂ : ℝ} (h0 : 0 ≤ s₁) (hle : s₁ ≤ s₁') :
    pitmanARE s₁ s₂ ≤ pitmanARE s₁' s₂ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) (sq_nonneg s₂)

theorem pitmanARE_anti_right {s₁ s₂ s₂' : ℝ} (h0 : 0 < s₂) (hle : s₂ ≤ s₂') :
    pitmanARE s₁ s₂' ≤ pitmanARE s₁ s₂ :=
  div_le_div_of_nonneg_left (sq_nonneg s₁) (sq_pos_of_pos h0) (pow_le_pow_left₀ h0.le hle 2)

/-- **Absolute Pitman efficiency** of a test with squared Pitman slope `slopeSq` relative to Fisher
information `fisherInfo`, defined as `slopeSq / fisherInfo`. -/
noncomputable def pitmanEfficiency (slopeSq fisherInfo : ℝ) : ℝ := slopeSq / fisherInfo

/-- Definitional unfolding of `ProbabilityTheory.pitmanEfficiency`. -/
theorem pitmanEfficiency_def (slopeSq fisherInfo : ℝ) :
    pitmanEfficiency slopeSq fisherInfo = slopeSq / fisherInfo := rfl

@[simp, grind =] theorem pitmanEfficiency_self {I₀ : ℝ} (hI₀ : I₀ ≠ 0) :
    pitmanEfficiency I₀ I₀ = 1 := div_self hI₀

@[simp, grind =] theorem pitmanEfficiency_zero_left (I₀ : ℝ) : pitmanEfficiency 0 I₀ = 0 := by
  simp [pitmanEfficiency_def]

theorem pitmanEfficiency_nonneg {slopeSq I₀ : ℝ} (hs : 0 ≤ slopeSq) (hI₀ : 0 ≤ I₀) :
    0 ≤ pitmanEfficiency slopeSq I₀ := div_nonneg hs hI₀

theorem pitmanEfficiency_mono_left {s₁ s₂ I₀ : ℝ} (hI₀ : 0 ≤ I₀) (hle : s₁ ≤ s₂) :
    pitmanEfficiency s₁ I₀ ≤ pitmanEfficiency s₂ I₀ := div_le_div_of_nonneg_right hle hI₀

theorem pitmanEfficiency_le_one {slopeSq I₀ : ℝ} (hI₀ : 0 < I₀) (hle : slopeSq ≤ I₀) :
    pitmanEfficiency slopeSq I₀ ≤ 1 := (div_le_one hI₀).mpr hle

/-- **LAN Absolute Pitman Efficiency Bound (`≤ 1`)**: every sequence of measurable level-`α`
tests in a 1D LAN experiment with `I₀ := I₀_mat 0 0 > 0` achieving nonnegative Pitman slope `s ≥ 0`
at some `h > 0` satisfies `pitmanEfficiency (s ^ 2) I₀ ≤ 1`. -/
theorem HasLAN.pitmanEfficiency_le_one [l.IsCountablyGenerated] [l.NeBot]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (hI₀ : 0 < I₀_mat 0 0) {α h s : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h) (hs : 0 ≤ s) {φ : (i : ι) → Ω i → ℝ}
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_Icc : ∀ i ω, φ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hsize : Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i θ₀)) l ≤ α)
    (hpower : 1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * s) ≤
      Filter.limsup (fun i ↦ ∫ ω, φ i ω ∂(P i (θ₀ + (r i)⁻¹ • WithLp.toLp 2 ![h]))) l) :
    pitmanEfficiency (s ^ 2) (I₀_mat 0 0) ≤ 1 :=
  ProbabilityTheory.pitmanEfficiency_le_one hI₀
    (hLAN.pitman_slope_sq_le_fisherInfo hI₀ hα hh hs hφ_meas hφ_Icc hsize hpower)

end LANPowerBound

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `unitUniformMeasure` -/

section NonVacuityWitnesses

private lemma not_hasLAN_unitUniform_const_one :
    ¬ HasLAN atTop (linearPerturbPi unitUniformMeasure (fun _ ↦ 1)) 0 (fun n ↦ √(n : ℝ))
      (fun n _x ↦ WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ _i : Fin n, (1 : ℝ))])
      (fun n h _x ↦ ∑ _i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * 1))
      (Matrix.of ![![(1 : ℝ)]]) := by
  intro hbad
  have hlim := tendsto_measureReal_gt_of_tendstoInDistribution_gaussianReal zero_lt_one
    ((show NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 by ext; norm_num).symm ▸ (by
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![0] := by ext i; fin_cases i; simp
      simpa only [Matrix.cons_val_zero] using tendstoInDistribution_of_hasLaw
        hbad.tendstoInDistribution_id (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0) (by
          simpa only [h0, show (NNReal.mk (1 : ℝ) zero_le_one) = 1 by ext; rfl] using
            hasLaw_eval_zero_multivariateGaussian_one 0 zero_le_one) :
      TendstoInDistribution (fun n (_ : Fin n → ℝ) ↦ (√(n : ℝ))⁻¹ * ∑ _i : Fin n, (1 : ℝ)) atTop
        (id : ℝ → ℝ) (fun n ↦ linearPerturbPi unitUniformMeasure (fun _ ↦ 1) n 0)
        (gaussianReal 0 1))) 0
  rw [show 1 - cdf (gaussianReal 0 1) ((0 - 0) / 1) = 1 / 2 by
    simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num] at hlim
  have hev1 : Tendsto (fun n ↦ (linearPerturbPi unitUniformMeasure (fun _ ↦ 1) n 0).real
      {x : Fin n → ℝ | (0 : ℝ) < (√(n : ℝ))⁻¹ * ∑ _i : Fin n, (1 : ℝ)}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only
      rw [show {x : Fin n → ℝ | (0 : ℝ) < (√(n : ℝ))⁻¹ * ∑ _i : Fin n, (1 : ℝ)} = Set.univ by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) (Nat.cast_pos.mpr hn),
        probReal_univ]
  have heq := tendsto_nhds_unique hlim hev1; norm_num at heq

/-- Active `[Nontrivial]` linear-density perturbation witness on `unitUniformMeasure`:
`ω(x) = 2 * x - 1` satisfies `|ω| ≤ 1` a.e., `∫ ω = 0`, `∫ ω^2 = 1 / 3`, full `HasLAN`, and
exact sharpness of the LAN power upper bound via the score test `1_{√3 * Δ_n > z_α}`; while the
uncentered score `ω_bad(x) = 1` has `∫ ω_bad = 1 ≠ 0` and fails `HasLAN`. -/
theorem exists_linearPerturb_unitUniform_lan_power_sharp_witness :
    Nontrivial ℝ ∧
      let ω : ℝ → ℝ := fun x ↦ 2 * x - 1
      let P : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Fin n → ℝ) :=
        linearPerturbPi unitUniformMeasure ω
      (∀ᵐ x ∂unitUniformMeasure, |ω x| ≤ 1) ∧
      (∫ x, ω x ∂unitUniformMeasure = 0) ∧
      (∫ x, ω x ^ 2 ∂unitUniformMeasure = 1 / 3) ∧
      HasLAN atTop P 0 (fun n ↦ √(n : ℝ))
        (fun n x ↦ WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))])
        (fun n h x ↦ ∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω (x i)))
        (Matrix.of ![![(1 / 3 : ℝ)]]) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ h : ℝ,
        let φ : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n x ↦
          {y : Fin n → ℝ | normalUpperQuantile α <
            √3 * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (y i))}.indicator (fun _ ↦ (1 : ℝ)) x
        (∀ n, Measurable (φ n)) ∧ (∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1) ∧
        Tendsto (fun n ↦ ∫ x, φ n x ∂(P n 0)) atTop (𝓝 α) ∧
        Tendsto (fun n ↦ ∫ x, φ n x ∂(P n (0 + (√(n : ℝ))⁻¹ • WithLp.toLp 2 ![h]))) atTop
          (𝓝 (1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h * √(1 / 3 : ℝ))))) ∧
      (∫ _x, (1 : ℝ) ∂unitUniformMeasure ≠ 0) ∧
      ¬ HasLAN atTop (linearPerturbPi unitUniformMeasure (fun _ ↦ 1)) 0 (fun n ↦ √(n : ℝ))
        (fun n _x ↦ WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ _i : Fin n, (1 : ℝ))])
        (fun n h _x ↦ ∑ _i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * 1))
        (Matrix.of ![![(1 : ℝ)]]) := by
  let ω : ℝ → ℝ := fun x ↦ 2 * x - 1
  have hω_bdd : ∀ᵐ x ∂unitUniformMeasure, |ω x| ≤ 1 := ae_mem_Icc_unitUniformMeasure.mono
    fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hω_mean : ∫ x, ω x ∂unitUniformMeasure = 0 := by
    rw [integral_unitUniformMeasure, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 - x)
      (fun x _ ↦ ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).congr_deriv (by dsimp [ω]; ring))
      ((by fun_prop : Continuous ω).intervalIntegrable _ _)]; norm_num
  have hω_sq : ∫ x, ω x ^ 2 ∂unitUniformMeasure = 1 / 3 := by
    rw [integral_unitUniformMeasure, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (2 * x - 1) ^ 3 / 6) (fun x _ ↦
        ((((((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)).pow 3).div_const 6).congr_deriv
          (by dsimp [ω]; ring)))
      ((by fun_prop : Continuous fun x : ℝ ↦ ω x ^ 2).intervalIntegrable _ _)]; norm_num
  have hLAN : HasLAN atTop (linearPerturbPi unitUniformMeasure ω) 0 (fun n ↦ √(n : ℝ))
      (fun n x ↦ WithLp.toLp 2 ![((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (x i))])
      (fun n h x ↦ ∑ i : Fin n, Real.log (1 + (h 0 / √(n : ℝ)) * ω (x i)))
      (Matrix.of ![![(1 / 3 : ℝ)]]) := by
    simpa only [hω_sq] using
      hasLAN_linearPerturbPi (μ := unitUniformMeasure) (ω := ω) (by fun_prop) hω_mean ⟨1, hω_bdd⟩
  refine ⟨inferInstance, hω_bdd, hω_mean, hω_sq, hLAN, ?_, by simp,
    not_hasLAN_unitUniform_const_one⟩
  intro α hα h φ
  have hset_meas (n : ℕ) : MeasurableSet {y : Fin n → ℝ | normalUpperQuantile α <
      √3 * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ω (y i))} :=
    measurableSet_lt measurable_const (by dsimp only [ω]; fun_prop)
  have hpow_gen (h' : ℝ) :
      Tendsto (fun n ↦ ∫ x, φ n x ∂(linearPerturbPi unitUniformMeasure ω n
          (0 + (√(n : ℝ))⁻¹ • WithLp.toLp 2 ![h']))) atTop
        (𝓝 (1 - cdf (gaussianReal 0 1) (normalUpperQuantile α - h' * √(1 / 3 : ℝ)))) := by
    have hscaled : HasLaw (fun z : EuclideanSpace ℝ (Fin 1) ↦ √3 * z 0)
        (gaussianReal (h' * √(1 / 3 : ℝ)) 1)
        (multivariateGaussian ((Matrix.of ![![(1 / 3 : ℝ)]]).toEuclideanLin
          (WithLp.toLp 2 ![h'])) (Matrix.of ![![(1 / 3 : ℝ)]])) := by
      rw [show (Matrix.of ![![(1 / 3 : ℝ)]]).toEuclideanLin (WithLp.toLp 2 ![h']) =
          WithLp.toLp 2 ![h' * (1 / 3 : ℝ)] by
        ext i; fin_cases i
        change ((Matrix.of ![![(1 / 3 : ℝ)]]).mulVec ![h']) 0 = h' * (1 / 3 : ℝ)
        simp [Matrix.mulVec, dotProduct]; ring]
      have hs := gaussianReal_const_mul
        (hasLaw_eval_zero_multivariateGaussian_one (h' * (1 / 3 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 3)) √3
      rwa [show √3 * (h' * (1 / 3 : ℝ)) = h' * √(1 / 3 : ℝ) by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring,
          show NNReal.mk (√3 ^ 2) (sq_nonneg √3) * NNReal.mk (1 / 3) (by norm_num) = 1 by
            ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]] at hs
    refine (tendsto_measureReal_pitman_local_power_std (by
      simpa only [Matrix.cons_val_zero] using tendstoInDistribution_of_hasLaw
        (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ √3 * z 0)
        (hLAN.tendstoInDistribution_score_shift (WithLp.toLp 2 ![h']))
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)) hscaled) α).congr
      fun n ↦ (integral_indicator_one (hset_meas n)).symm
  exact ⟨fun n ↦ measurable_const.indicator (hset_meas n), fun n x ↦ by
      dsimp only [φ]; simp only [Set.indicator]; split_ifs <;> norm_num,
    by simpa only [show (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 by
        ext i; fin_cases i; simp, smul_zero, add_zero, zero_mul, sub_zero,
        cdf_normalUpperQuantile hα, sub_sub_cancel] using hpow_gen 0,
    hpow_gen h⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
