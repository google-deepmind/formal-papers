module

public import PaperLib.InformationTheory.FisherInformation.Location

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convolution Score Projection, Blachman–Stam Inequality, and Tweedie's MMSE Formula

When independent real random variables are added, the Stein location score of their additive
convolution `μ ∗ ν` arises by `L²` projection onto the sum coordinate `(x, y) ↦ x + y`.
Optimizing affine combinations of the marginal Stein scores yields the Blachman–Stam harmonic-sum
Fisher information inequality together with its exact `L²(μ ⊗ ν)` defect identity and equality
characterization. Convolving an arbitrary probability measure `μ` with centered Gaussian noise
`gaussianReal 0 t` yields Tweedie's posterior-mean Bayes estimator and Brown's exact identity
linking minimum mean-square error to smoothed location Fisher information.

## Main declarations

- `InformationTheory.convLocationScoreLinearMap`, `InformationTheory.convLocationScoreDual`,
  `InformationTheory.convLocationScore`, `InformationTheory.convLocationScoreRight`: Riesz
  representation of the convolution score with `InformationTheory.integral_mul_convLocationScore`.
- `InformationTheory.HasLocationScore.conv`, `InformationTheory.HasLocationScore.conv_right`,
  `InformationTheory.existsUnique_hasLocationScore_conv`,
  `InformationTheory.norm_convLocationScore_sq_add_integral_sub_sq`,
  `InformationTheory.locationFisherInfo_conv_le_left`,
  `InformationTheory.locationFisherInfo_conv_le_right`: Stein score preservation, Pythagorean
  variance decomposition, and unconditional convolution monotonicity in `ℝ≥0∞`.
- `InformationTheory.HasLocationScore.toReal_locationFisherInfo_conv_add_integral_sq`,
  `InformationTheory.HasLocationScore.toReal_locationFisherInfo_conv_le`,
  `InformationTheory.HasLocationScore.inv_add_inv_le_inv_toReal_locationFisherInfo_conv`,
  `InformationTheory.HasLocationScore.toReal_locationFisherInfo_conv_eq_iff`,
  `InformationTheory.HasLocationScore.inv_toReal_locationFisherInfo_conv_eq_iff`,
  `InformationTheory.inv_add_inv_le_inv_locationFisherInfo_conv`,
  `InformationTheory.inv_add_inv_le_inv_locationFisherInfo_map_add`,
  `InformationTheory.inv_locationFisherInfo_gaussianReal_conv`,
  `InformationTheory.toReal_locationFisherInfo_gaussianReal_conv`: Blachman–Stam inequality,
  equality characterization, independent-sum bound, and Gaussian attainment.
- `InformationTheory.gaussianSmoothedScore`, `InformationTheory.tweedieEstimator`,
  `InformationTheory.gaussianMMSE`, `InformationTheory.integral_sub_tweedieEstimator_mul_eq_zero`,
  `InformationTheory.integral_sub_sq_eq_gaussianMMSE_add_norm_sq`,
  `InformationTheory.gaussianMMSE_eq_sub_sq_mul_locationFisherInfo`: Gaussian smoothing, Tweedie's
  Bayes estimator, Pythagorean Bayes risk decomposition, Brown's Fisher–MMSE identity, and
  Gaussian/Dirac/bimodal separation witnesses.

## References

* Keith M. Ball, Barnabás Gárgyán, *On the discrete Fisher information*, arXiv:2610.19076 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace InformationTheory

section Helpers

private lemma mp_add (μ ν : Measure ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) (μ ∗ ν) := ⟨measurable_add, rfl⟩

private lemma l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {m : Measure α}
    {u v : Lp ℝ 2 m} {U V : α → ℝ} (hu : (u : α → ℝ) =ᵐ[m] U) (hv : (v : α → ℝ) =ᵐ[m] V) :
    ⟪u, v⟫_ℝ = ∫ x, U x * V x ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hu.and hv).mono fun x ⟨hx, hy⟩ ↦ ?_)
  dsimp only; rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

private noncomputable def pullSumL2 (μ ν : Measure ℝ) : Lp ℝ 2 (μ ∗ ν) →ₗ[ℝ] Lp ℝ 2 (μ.prod ν) :=
  Lp.compMeasurePreservingₗ (E := ℝ) (p := 2) ℝ (fun p : ℝ × ℝ ↦ p.1 + p.2) (mp_add μ ν)

private lemma coeFn_pullSumL2 {μ ν : Measure ℝ} (f : Lp ℝ 2 (μ ∗ ν)) :
    (pullSumL2 μ ν f : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ f (p.1 + p.2) :=
  Lp.coeFn_compMeasurePreserving f (mp_add μ ν)

private lemma norm_pullSumL2 {μ ν : Measure ℝ} (f : Lp ℝ 2 (μ ∗ ν)) :
    ‖pullSumL2 μ ν f‖ = ‖f‖ := Lp.norm_compMeasurePreserving f (mp_add μ ν)

private lemma prod_fst_sub_pullSum_ae_eq {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : MemLp id 2 μ) (q : Lp ℝ 2 (μ ∗ ν)) :
    ((Lp.compMeasurePreserving Prod.fst measurePreserving_fst (h2.toLp id) -
        pullSumL2 μ ν q : Lp ℝ 2 (μ.prod ν)) : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν]
      fun p ↦ p.1 - q (p.1 + p.2) := by
  have hX : (Lp.compMeasurePreserving Prod.fst measurePreserving_fst (h2.toLp id) :
      ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ p.1 :=
    (Lp.coeFn_compMeasurePreserving _ measurePreserving_fst).trans
      (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp h2.coeFn_toLp)
  filter_upwards [Lp.coeFn_sub _ (pullSumL2 μ ν q), hX, coeFn_pullSumL2 q] with p hsub hx hq
  rw [hsub, Pi.sub_apply, hx, hq]

/-- Almost-everywhere equality on `μ ∗ ν` pulls back along `(p.1, p.2) ↦ p.1 + p.2` to
`μ.prod ν`. -/
theorem ae_eq_comp_add_prod {μ ν : Measure ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[μ ∗ ν] g) :
    (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) =ᵐ[μ.prod ν] fun p : ℝ × ℝ ↦ g (p.1 + p.2) :=
  (mp_add μ ν).quasiMeasurePreserving.ae_eq_comp hfg

/-- Integrability of `p ↦ f (p.1 + p.2) * g p.1` on `μ.prod ν` for `f ∈ L²(μ ∗ ν)` and
`g ∈ L²(μ)` when `ν` is a probability measure. -/
theorem integrable_add_mul_fst {μ : Measure ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : Lp ℝ 2 (μ ∗ ν)) (g : Lp ℝ 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2) * g p.1) (μ.prod ν) :=
  ((Lp.memLp f).comp_measurePreserving (mp_add μ ν)).integrable_mul
    ((Lp.memLp g).comp_measurePreserving measurePreserving_fst)

/-- Cauchy–Schwarz bound `|∫ p, f (p.1 + p.2) * g p.1 ∂(μ.prod ν)| ≤ ‖g‖ * ‖f‖` for
`f ∈ L²(μ ∗ ν)` and `g ∈ L²(μ)` when `ν` is a probability measure. -/
theorem abs_integral_add_mul_fst_le {μ : Measure ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : Lp ℝ 2 (μ ∗ ν)) (g : Lp ℝ 2 μ) :
    |∫ p, f (p.1 + p.2) * g p.1 ∂(μ.prod ν)| ≤ ‖g‖ * ‖f‖ := by
  let sf := pullSumL2 μ ν f
  let pg := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν)) g
  have heq : ∫ p, f (p.1 + p.2) * g p.1 ∂(μ.prod ν) = ⟪sf, pg⟫_ℝ :=
    (l2_inner_eq_integral_mul (coeFn_pullSumL2 f)
      (Lp.coeFn_compMeasurePreserving g measurePreserving_fst)).symm
  rw [heq]
  exact (abs_real_inner_le_norm sf pg).trans_eq (by
    rw [norm_pullSumL2 f, Lp.norm_compMeasurePreserving g measurePreserving_fst, mul_comm])

end Helpers

section ConvolutionProjection

/-- Linear functional `f ↦ ∫ p, f (p.1 + p.2) * g p.1 ∂(μ.prod ν)` on `Lp ℝ 2 (μ ∗ ν)`. -/
noncomputable def convLocationScoreLinearMap {μ : Measure ℝ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (g : Lp ℝ 2 μ) : Lp ℝ 2 (μ ∗ ν) →ₗ[ℝ] ℝ where
  toFun f := ∫ p : ℝ × ℝ, f (p.1 + p.2) * g p.1 ∂(μ.prod ν)
  map_add' f₁ f₂ := by
    rw [integral_congr_ae ((ae_eq_comp_add_prod (Lp.coeFn_add f₁ f₂)).mono fun p hp ↦
      show (f₁ + f₂) (p.1 + p.2) * g p.1 = f₁ (p.1 + p.2) * g p.1 + f₂ (p.1 + p.2) * g p.1 by
        dsimp only at hp; rw [hp, Pi.add_apply, add_mul])]
    exact integral_add (integrable_add_mul_fst ν f₁ g) (integrable_add_mul_fst ν f₂ g)
  map_smul' c f := by
    rw [integral_congr_ae ((ae_eq_comp_add_prod (Lp.coeFn_smul c f)).mono fun p hp ↦
      show (c • f) (p.1 + p.2) * g p.1 = c * (f (p.1 + p.2) * g p.1) by
        dsimp only at hp; rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]),
      integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- Continuous linear functional `f ↦ ∫ p, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν)` on
`Lp ℝ 2 (μ ∗ ν)` associated to a Stein location score `hμ : HasLocationScore μ ρ_μ`. -/
noncomputable def convLocationScoreDual {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    StrongDual ℝ (Lp ℝ 2 (μ ∗ ν)) :=
  (convLocationScoreLinearMap ν ρ_μ).mkContinuous √(locationFisherInfo μ).toReal fun f ↦ by
    rw [hμ.toReal_locationFisherInfo, Real.sqrt_sq (norm_nonneg ρ_μ), Real.norm_eq_abs]
    exact abs_integral_add_mul_fst_le ν f ρ_μ

/-- Definitional unfolding of `convLocationScoreDual`. -/
lemma convLocationScoreDual_def {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    convLocationScoreDual hμ ν =
      (convLocationScoreLinearMap ν ρ_μ).mkContinuous √(locationFisherInfo μ).toReal fun f ↦ by
        rw [hμ.toReal_locationFisherInfo, Real.sqrt_sq (norm_nonneg ρ_μ), Real.norm_eq_abs]
        exact abs_integral_add_mul_fst_le ν f ρ_μ := by rfl

/-- Pointwise evaluation of `convLocationScoreDual hμ ν` on `f : Lp ℝ 2 (μ ∗ ν)`. -/
@[simp]
theorem convLocationScoreDual_apply {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : Lp ℝ 2 (μ ∗ ν)) :
    convLocationScoreDual hμ ν f = ∫ p : ℝ × ℝ, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν) := by rfl

/-- The Stein location score of an additive convolution `μ ∗ ν` in `Lp ℝ 2 (μ ∗ ν)`,
constructed via Fréchet–Riesz representation of
`f ↦ ∫ p, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν)`. -/
noncomputable def convLocationScore {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Lp ℝ 2 (μ ∗ ν) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (μ ∗ ν))).symm (convLocationScoreDual hμ ν)

/-- Definitional unfolding of `convLocationScore`. -/
lemma convLocationScore_def {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    convLocationScore hμ ν =
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 (μ ∗ ν))).symm (convLocationScoreDual hμ ν) := by rfl

/-- Adjoint projection identity for `convLocationScore`: for every `f ∈ L²(μ ∗ ν)`,
`∫ z, f z * convLocationScore hμ ν z ∂(μ ∗ ν)` equals
`∫ p, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν)`. -/
@[simp]
theorem integral_mul_convLocationScore {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : Lp ℝ 2 (μ ∗ ν)) :
    ∫ z, f z * convLocationScore hμ ν z ∂(μ ∗ ν) =
      ∫ p, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν) := by
  have hin := l2_inner_eq_integral_mul
    (Filter.EventuallyEq.rfl : (convLocationScore hμ ν : ℝ → ℝ) =ᵐ[μ ∗ ν] convLocationScore hμ ν)
    (Filter.EventuallyEq.rfl : (f : ℝ → ℝ) =ᵐ[μ ∗ ν] f)
  simp_rw [mul_comm (convLocationScore hμ ν _) (f _)] at hin
  rw [← hin, convLocationScore_def, InnerProductSpace.toDual_symm_apply,
    convLocationScoreDual_apply]

/-- Convolution preserves Stein location scores on the left: if `μ` has Stein score `ρ_μ`
and `ν` is a probability measure on `ℝ`, then `μ ∗ ν` has Stein score `convLocationScore hμ ν`. -/
theorem HasLocationScore.conv {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLocationScore (μ ∗ ν) (convLocationScore hμ ν) := by
  let _ := hμ.isProbabilityMeasure
  refine hasLocationScore_iff.mpr ⟨inferInstance, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have hφ_lp : MemLp φ 2 (μ ∗ ν) := MemLp.of_bound hφ.continuous.aestronglyMeasurable A
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hA x)
  let f : Lp ℝ 2 (μ ∗ ν) := hφ_lp.toLp φ
  have hder_int : Integrable (fun p : ℝ × ℝ ↦ deriv φ (p.1 + p.2)) (μ.prod ν) :=
    Integrable.of_bound ((hφ.continuous_deriv le_rfl).comp continuous_add).aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hB (p.1 + p.2))
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ (p.1 + p.2) * ρ_μ p.1) (μ.prod ν) :=
    (integrable_add_mul_fst ν f ρ_μ).congr
      ((ae_eq_comp_add_prod hφ_lp.coeFn_toLp).mono fun p hp ↦
        show f (p.1 + p.2) * ρ_μ p.1 = φ (p.1 + p.2) * ρ_μ p.1 by dsimp only at hp; rw [hp])
  have hslice (y : ℝ) : ∫ x, deriv φ (x + y) ∂μ = ∫ x, φ (x + y) * ρ_μ x ∂μ := by
    let ψ : ℝ → ℝ := fun x ↦ φ (x + y)
    have hψ_der : deriv ψ = fun x ↦ deriv φ (x + y) := funext fun x ↦
      (((hφ.differentiable one_ne_zero (x + y)).hasDerivAt.comp x
        ((hasDerivAt_id x).add_const y)).congr_deriv (mul_one _)).deriv
    rw [← hψ_der]
    exact hμ.integral_deriv_eq (hφ.comp (contDiff_id.add contDiff_const))
      ⟨A, fun x ↦ hA (x + y)⟩ ⟨B, fun x ↦ by rw [hψ_der]; exact hB (x + y)⟩
  calc ∫ z, deriv φ z ∂(μ ∗ ν)
      = ∫ p : ℝ × ℝ, deriv φ (p.1 + p.2) ∂(μ.prod ν) :=
        integral_map measurable_add.aemeasurable (hφ.continuous_deriv le_rfl).aestronglyMeasurable
    _ = ∫ y, ∫ x, deriv φ (x + y) ∂μ ∂ν := integral_prod_symm _ hder_int
    _ = ∫ y, ∫ x, φ (x + y) * ρ_μ x ∂μ ∂ν := by simp_rw [hslice]
    _ = ∫ p : ℝ × ℝ, φ (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν) := (integral_prod_symm _ hprod_int).symm
    _ = ∫ p : ℝ × ℝ, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν) :=
        integral_congr_ae ((ae_eq_comp_add_prod hφ_lp.coeFn_toLp.symm).mono fun p hp ↦
          show φ (p.1 + p.2) * ρ_μ p.1 = f (p.1 + p.2) * ρ_μ p.1 by dsimp only at hp; rw [hp])
    _ = ∫ z, f z * convLocationScore hμ ν z ∂(μ ∗ ν) :=
        (integral_mul_convLocationScore hμ ν f).symm
    _ = ∫ z, φ z * convLocationScore hμ ν z ∂(μ ∗ ν) :=
        integral_congr_ae (hφ_lp.coeFn_toLp.mono fun z hz ↦
          show f z * convLocationScore hμ ν z = φ z * convLocationScore hμ ν z by rw [hz])

/-- Symmetric right Stein location score of `μ ∗ ν` when `μ` is a probability measure and `ν`
has Stein location score `ρ_ν`, transported from `ν ∗ μ` along `Measure.conv_comm`. -/
noncomputable def convLocationScoreRight (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} {ρ_ν : Lp ℝ 2 ν} (hν : HasLocationScore ν ρ_ν) : Lp ℝ 2 (μ ∗ ν) :=
  let _ := hν.isProbabilityMeasure
  Lp.compMeasurePreserving id ⟨measurable_id, Measure.map_id.trans (Measure.conv_comm μ ν)⟩
    (convLocationScore hν μ)

/-- Definitional unfolding of `convLocationScoreRight`. -/
lemma convLocationScoreRight_def (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} {ρ_ν : Lp ℝ 2 ν} (hν : HasLocationScore ν ρ_ν) :
    convLocationScoreRight μ hν =
      let _ := hν.isProbabilityMeasure
      Lp.compMeasurePreserving id ⟨measurable_id, Measure.map_id.trans (Measure.conv_comm μ ν)⟩
        (convLocationScore hν μ) := by rfl

/-- Almost-everywhere agreement of `convLocationScoreRight μ hν` with `convLocationScore hν μ`. -/
theorem convLocationScoreRight_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} {ρ_ν : Lp ℝ 2 ν} (hν : HasLocationScore ν ρ_ν) :
    (convLocationScoreRight μ hν : ℝ → ℝ) =ᵐ[μ ∗ ν] (convLocationScore hν μ : ℝ → ℝ) := by
  let _ := hν.isProbabilityMeasure
  exact Lp.coeFn_compMeasurePreserving (convLocationScore hν μ)
    ⟨measurable_id, Measure.map_id.trans (Measure.conv_comm μ ν)⟩

/-- Convolution preserves Stein location scores on the right: if `μ` is a probability measure on
`ℝ` and `ν` has Stein score `ρ_ν`, then `μ ∗ ν` has Stein score `convLocationScoreRight μ hν`. -/
theorem HasLocationScore.conv_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} {ρ_ν : Lp ℝ 2 ν} (hν : HasLocationScore ν ρ_ν) :
    HasLocationScore (μ ∗ ν) (convLocationScoreRight μ hν) := by
  let _ := hν.isProbabilityMeasure
  refine hasLocationScore_iff.mpr ⟨inferInstance, fun φ hφ hA hB ↦ ?_⟩
  rw [integral_congr_ae ((convLocationScoreRight_ae_eq μ hν).mono fun z hz ↦
    show φ z * convLocationScoreRight μ hν z = φ z * convLocationScore hν μ z by rw [hz])]
  rw [Measure.conv_comm μ ν]; exact (hν.conv μ).integral_deriv_eq hφ hA hB

/-- Unique existence of the Stein location score of `μ ∗ ν` when `μ` admits a Stein score and
`ν` is a probability measure. -/
theorem existsUnique_hasLocationScore_conv {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃! ρ : Lp ℝ 2 (μ ∗ ν), HasLocationScore (μ ∗ ν) ρ :=
  ⟨convLocationScore hμ ν, hμ.conv ν, fun _ hρ ↦ hρ.unique (hμ.conv ν)⟩

/-- Left adjoint projection identity for any Stein location score `ρ_conv` of `μ ∗ ν`. -/
theorem HasLocationScore.integral_mul_conv_left {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ρ_conv : Lp ℝ 2 (μ ∗ ν)} (hconv : HasLocationScore (μ ∗ ν) ρ_conv) (f : Lp ℝ 2 (μ ∗ ν)) :
    ∫ z, f z * ρ_conv z ∂(μ ∗ ν) = ∫ p, f (p.1 + p.2) * ρ_μ p.1 ∂(μ.prod ν) := by
  rw [hconv.unique (hμ.conv ν), integral_mul_convLocationScore]

/-- Right adjoint projection identity for any Stein location score `ρ_conv` of `μ ∗ ν`. -/
theorem HasLocationScore.integral_mul_conv_right {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} {ρ_ν : Lp ℝ 2 ν} (hν : HasLocationScore ν ρ_ν)
    {ρ_conv : Lp ℝ 2 (μ ∗ ν)} (hconv : HasLocationScore (μ ∗ ν) ρ_conv) (f : Lp ℝ 2 (μ ∗ ν)) :
    ∫ z, f z * ρ_conv z ∂(μ ∗ ν) = ∫ p, f (p.1 + p.2) * ρ_ν p.2 ∂(μ.prod ν) := by
  let _ := hν.isProbabilityMeasure
  have hmp : MeasurePreserving id (ν ∗ μ) (μ ∗ ν) :=
    ⟨measurable_id, Measure.map_id.trans (Measure.conv_comm ν μ)⟩
  let f' : Lp ℝ 2 (ν ∗ μ) := Lp.compMeasurePreserving id hmp f
  have hf'_ae : (f' : ℝ → ℝ) =ᵐ[ν ∗ μ] (f : ℝ → ℝ) := Lp.coeFn_compMeasurePreserving f hmp
  have hmeas_prod : Measurable (fun q : ℝ × ℝ ↦ (f : ℝ → ℝ) (q.1 + q.2) * ρ_ν q.1) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_add).mul
      ((Lp.stronglyMeasurable ρ_ν).measurable.comp measurable_fst)
  calc ∫ z, f z * ρ_conv z ∂(μ ∗ ν)
      = ∫ z, f z * convLocationScoreRight μ hν z ∂(μ ∗ ν) := by rw [hconv.unique (hν.conv_right μ)]
    _ = ∫ z, f z * convLocationScore hν μ z ∂(μ ∗ ν) :=
        integral_congr_ae ((convLocationScoreRight_ae_eq μ hν).mono fun z hz ↦
          show f z * convLocationScoreRight μ hν z = f z * convLocationScore hν μ z by rw [hz])
    _ = ∫ z, f z * convLocationScore hν μ z ∂(ν ∗ μ) :=
        congrArg (fun m ↦ ∫ z, (f : ℝ → ℝ) z * (convLocationScore hν μ : ℝ → ℝ) z ∂m)
          (Measure.conv_comm μ ν)
    _ = ∫ z, f' z * convLocationScore hν μ z ∂(ν ∗ μ) :=
        integral_congr_ae (hf'_ae.symm.mono fun z hz ↦
          show f z * convLocationScore hν μ z = f' z * convLocationScore hν μ z by rw [hz])
    _ = ∫ q : ℝ × ℝ, f' (q.1 + q.2) * ρ_ν q.1 ∂(ν.prod μ) :=
        integral_mul_convLocationScore hν μ f'
    _ = ∫ q : ℝ × ℝ, f (q.1 + q.2) * ρ_ν q.1 ∂(ν.prod μ) :=
        integral_congr_ae ((ae_eq_comp_add_prod hf'_ae).mono fun q hq ↦
          show f' (q.1 + q.2) * ρ_ν q.1 = f (q.1 + q.2) * ρ_ν q.1 by dsimp only at hq; rw [hq])
    _ = ∫ p : ℝ × ℝ, f (p.2 + p.1) * ρ_ν p.2 ∂(μ.prod ν) := by
        rw [← Measure.prod_swap,
          integral_map (f := fun q : ℝ × ℝ ↦ (f : ℝ → ℝ) (q.1 + q.2) * ρ_ν q.1)
            measurable_swap.aemeasurable hmeas_prod.aestronglyMeasurable]
        rfl
    _ = ∫ p : ℝ × ℝ, f (p.1 + p.2) * ρ_ν p.2 ∂(μ.prod ν) := by simp_rw [add_comm]

/-- Exact Pythagorean variance decomposition for any Stein score `ρ_conv` of `μ ∗ ν`. -/
theorem HasLocationScore.norm_conv_sq_add_integral_sub_sq {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ρ_conv : Lp ℝ 2 (μ ∗ ν)} (hconv : HasLocationScore (μ ∗ ν) ρ_conv) :
    ‖ρ_conv‖ ^ 2 + ∫ p, (ρ_μ p.1 - ρ_conv (p.1 + p.2)) ^ 2 ∂(μ.prod ν) = ‖ρ_μ‖ ^ 2 := by
  let _ := hμ.isProbabilityMeasure
  let u := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν)) ρ_μ
  let v := pullSumL2 μ ν ρ_conv
  have hu_ae : (u : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ ρ_μ p.1 :=
    Lp.coeFn_compMeasurePreserving ρ_μ measurePreserving_fst
  have hv_ae : (v : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ ρ_conv (p.1 + p.2) := coeFn_pullSumL2 ρ_conv
  have hsub_ae : ((u - v : Lp ℝ 2 (μ.prod ν)) : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν]
      fun p ↦ ρ_μ p.1 - ρ_conv (p.1 + p.2) := by
    filter_upwards [Lp.coeFn_sub u v, hu_ae, hv_ae] with p hp hu hv
    rw [hp, Pi.sub_apply, hu, hv]
  have hinner : ⟪u, v⟫_ℝ = ‖ρ_conv‖ ^ 2 := by
    rw [l2_inner_eq_integral_mul hu_ae hv_ae]; simp_rw [mul_comm (ρ_μ _) (ρ_conv _)]
    rw [← hμ.integral_mul_conv_left hconv ρ_conv, ← Lp.integral_norm_sq_eq_norm_sq ρ_conv]
    simp_rw [Real.norm_eq_abs, sq_abs, sq]
  have hsub_sq : ‖u - v‖ ^ 2 = ∫ p, (ρ_μ p.1 - ρ_conv (p.1 + p.2)) ^ 2 ∂(μ.prod ν) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (u - v)]
    exact integral_congr_ae (hsub_ae.mono fun p hp ↦ by
      dsimp only; rw [hp, Real.norm_eq_abs, sq_abs])
  have hexp := norm_sub_sq_real u v
  rw [hsub_sq, Lp.norm_compMeasurePreserving ρ_μ measurePreserving_fst,
    norm_pullSumL2 ρ_conv, hinner] at hexp
  linarith

/-- Exact Pythagorean variance decomposition for `convLocationScore hμ ν`. -/
theorem norm_convLocationScore_sq_add_integral_sub_sq {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ‖convLocationScore hμ ν‖ ^ 2 +
      ∫ p, (ρ_μ p.1 - convLocationScore hμ ν (p.1 + p.2)) ^ 2 ∂(μ.prod ν) = ‖ρ_μ‖ ^ 2 :=
  hμ.norm_conv_sq_add_integral_sub_sq (hμ.conv ν)

/-- Contraction of the `L²` Stein score norm under convolution with a probability measure. -/
theorem norm_convLocationScore_le {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ‖convLocationScore hμ ν‖ ≤ ‖ρ_μ‖ := by
  have hsq : ‖convLocationScore hμ ν‖ ^ 2 ≤ ‖ρ_μ‖ ^ 2 := by
    linarith [norm_convLocationScore_sq_add_integral_sub_sq hμ ν,
      integral_nonneg (μ := μ.prod ν)
        fun p : ℝ × ℝ ↦ sq_nonneg (ρ_μ p.1 - convLocationScore hμ ν (p.1 + p.2))]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Unconditional left monotonicity of nonparametric location Fisher information under additive
convolution with any probability measure `ν` on `ℝ`: `J(μ ∗ ν) ≤ J(μ)`. -/
theorem locationFisherInfo_conv_le_left (μ ν : Measure ℝ) [IsProbabilityMeasure ν] :
    locationFisherInfo (μ ∗ ν) ≤ locationFisherInfo μ := by
  by_cases h : ∃ ρ_μ : Lp ℝ 2 μ, HasLocationScore μ ρ_μ
  · obtain ⟨ρ_μ, hμ⟩ := h
    rw [hμ.locationFisherInfo_eq, (hμ.conv ν).locationFisherInfo_eq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_convLocationScore_le hμ ν) 2)
  · rw [locationFisherInfo_of_not_exists_hasLocationScore h]; exact le_top

/-- Unconditional right monotonicity of nonparametric location Fisher information under additive
convolution with any probability measure `μ` on `ℝ`: `J(μ ∗ ν) ≤ J(ν)`. -/
theorem locationFisherInfo_conv_le_right (μ ν : Measure ℝ) [IsProbabilityMeasure μ] :
    locationFisherInfo (μ ∗ ν) ≤ locationFisherInfo ν := by
  by_cases h : ∃ ρ_ν : Lp ℝ 2 ν, HasLocationScore ν ρ_ν
  · obtain ⟨_, hν⟩ := h; let _ := hν.isProbabilityMeasure
    rw [Measure.conv_comm μ ν]; exact locationFisherInfo_conv_le_left ν μ
  · rw [locationFisherInfo_of_not_exists_hasLocationScore h]; exact le_top

end ConvolutionProjection

section BlachmanStam

/-- Exact weighted `L²(μ ⊗ ν)` Blachman–Stam defect identity: for every `w : ℝ`,
`J(μ ∗ ν) + ∫ (w ρ_μ(x) + (1 - w) ρ_ν(y) - ρ_{μ ∗ ν}(x + y))² d(μ ⊗ ν) =
w² J(μ) + (1 - w)² J(ν)`. -/
theorem HasLocationScore.toReal_locationFisherInfo_conv_add_integral_sq {μ ν : Measure ℝ}
    {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν} {ρ_conv : Lp ℝ 2 (μ ∗ ν)}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν)
    (hconv : HasLocationScore (μ ∗ ν) ρ_conv) (w : ℝ) :
    (locationFisherInfo (μ ∗ ν)).toReal +
        ∫ p, (w * ρ_μ p.1 + (1 - w) * ρ_ν p.2 - ρ_conv (p.1 + p.2)) ^ 2 ∂(μ.prod ν) =
      w ^ 2 * (locationFisherInfo μ).toReal + (1 - w) ^ 2 * (locationFisherInfo ν).toReal := by
  let _ := hμ.isProbabilityMeasure; let _ := hν.isProbabilityMeasure
  let u₁ := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν)) ρ_μ
  let u₂ := Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ := μ)) ρ_ν
  let v := pullSumL2 μ ν ρ_conv
  let uw : Lp ℝ 2 (μ.prod ν) := w • u₁ + (1 - w) • u₂
  have hu₁_ae : (u₁ : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ ρ_μ p.1 :=
    Lp.coeFn_compMeasurePreserving ρ_μ measurePreserving_fst
  have hu₂_ae : (u₂ : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ ρ_ν p.2 :=
    Lp.coeFn_compMeasurePreserving ρ_ν measurePreserving_snd
  have hv_ae : (v : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ ρ_conv (p.1 + p.2) := coeFn_pullSumL2 ρ_conv
  have hdiff_ae : ((uw - v : Lp ℝ 2 (μ.prod ν)) : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν]
      fun p ↦ w * ρ_μ p.1 + (1 - w) * ρ_ν p.2 - ρ_conv (p.1 + p.2) := by
    filter_upwards [Lp.coeFn_sub uw v, Lp.coeFn_add (w • u₁) ((1 - w) • u₂),
      Lp.coeFn_smul w u₁, Lp.coeFn_smul (1 - w) u₂, hu₁_ae, hu₂_ae, hv_ae] with
      p hsub hadd hs₁ hs₂ h₁ h₂ hv'
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h₁, h₂, hv']
  have hu₁₂_orth : ⟪u₁, u₂⟫_ℝ = 0 := by
    rw [l2_inner_eq_integral_mul hu₁_ae hu₂_ae, integral_prod_mul, hμ.integral_eq_zero, zero_mul]
  have hu₁v : ⟪u₁, v⟫_ℝ = ‖ρ_conv‖ ^ 2 := by
    rw [l2_inner_eq_integral_mul hu₁_ae hv_ae]; simp_rw [mul_comm (ρ_μ _) (ρ_conv _)]
    rw [← hμ.integral_mul_conv_left hconv ρ_conv, ← Lp.integral_norm_sq_eq_norm_sq ρ_conv]
    simp_rw [Real.norm_eq_abs, sq_abs, sq]
  have hu₂v : ⟪u₂, v⟫_ℝ = ‖ρ_conv‖ ^ 2 := by
    rw [l2_inner_eq_integral_mul hu₂_ae hv_ae]; simp_rw [mul_comm (ρ_ν _) (ρ_conv _)]
    rw [← hν.integral_mul_conv_right hconv ρ_conv, ← Lp.integral_norm_sq_eq_norm_sq ρ_conv]
    simp_rw [Real.norm_eq_abs, sq_abs, sq]
  have huw_norm : ‖uw‖ ^ 2 = w ^ 2 * ‖ρ_μ‖ ^ 2 + (1 - w) ^ 2 * ‖ρ_ν‖ ^ 2 := by
    dsimp only [uw]
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, conj_trivial, hu₁₂_orth,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      Lp.norm_compMeasurePreserving ρ_μ measurePreserving_fst,
      Lp.norm_compMeasurePreserving ρ_ν measurePreserving_snd]
    ring
  have huw_v : ⟪uw, v⟫_ℝ = ‖ρ_conv‖ ^ 2 := by
    dsimp only [uw]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hu₁v, hu₂v]
    ring
  have hdiff_sq : ‖uw - v‖ ^ 2 =
      ∫ p, (w * ρ_μ p.1 + (1 - w) * ρ_ν p.2 - ρ_conv (p.1 + p.2)) ^ 2 ∂(μ.prod ν) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (uw - v)]
    exact integral_congr_ae (hdiff_ae.mono fun p hp ↦ by
      dsimp only; rw [hp, Real.norm_eq_abs, sq_abs])
  have hsub_sq := norm_sub_sq_real uw v
  rw [hdiff_sq, huw_norm, huw_v, norm_pullSumL2 ρ_conv] at hsub_sq
  rw [hconv.toReal_locationFisherInfo, hμ.toReal_locationFisherInfo,
    hν.toReal_locationFisherInfo]
  linarith

/-- Harmonic-mean form of the **Blachman–Stam Fisher information inequality**: when `μ` and `ν`
admit Stein location scores, `J(μ ∗ ν) ≤ J(μ) J(ν) / (J(μ) + J(ν))`. -/
theorem HasLocationScore.toReal_locationFisherInfo_conv_le {μ ν : Measure ℝ}
    {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν) :
    (locationFisherInfo (μ ∗ ν)).toReal ≤
      ((locationFisherInfo μ).toReal * (locationFisherInfo ν).toReal) /
        ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal) := by
  let _ := hν.isProbabilityMeasure
  set J₁ := (locationFisherInfo μ).toReal; set J₂ := (locationFisherInfo ν).toReal
  have hsum_pos : 0 < J₁ + J₂ :=
    add_pos hμ.toReal_locationFisherInfo_pos hν.toReal_locationFisherInfo_pos
  have hdef := hμ.toReal_locationFisherInfo_conv_add_integral_sq hν (hμ.conv ν) (J₂ / (J₁ + J₂))
  have hrhs : (J₂ / (J₁ + J₂)) ^ 2 * J₁ + (1 - J₂ / (J₁ + J₂)) ^ 2 * J₂ =
      (J₁ * J₂) / (J₁ + J₂) := by field_simp [hsum_pos.ne']; ring
  linarith [integral_nonneg (μ := μ.prod ν) fun p : ℝ × ℝ ↦ sq_nonneg ((J₂ / (J₁ + J₂)) * ρ_μ p.1 +
    (1 - J₂ / (J₁ + J₂)) * ρ_ν p.2 - convLocationScore hμ ν (p.1 + p.2))]

/-- Reciprocal superadditivity form of the **Blachman–Stam Fisher information inequality** in
`ℝ`: when `μ` and `ν` admit Stein location scores, `J(μ)⁻¹ + J(ν)⁻¹ ≤ J(μ ∗ ν)⁻¹`. -/
theorem HasLocationScore.inv_add_inv_le_inv_toReal_locationFisherInfo_conv {μ ν : Measure ℝ}
    {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν) :
    ((locationFisherInfo μ).toReal)⁻¹ + ((locationFisherInfo ν).toReal)⁻¹ ≤
      ((locationFisherInfo (μ ∗ ν)).toReal)⁻¹ := by
  let _ := hν.isProbabilityMeasure
  have h₁ := hμ.toReal_locationFisherInfo_pos; have h₂ := hν.toReal_locationFisherInfo_pos
  have hinv := inv_anti₀ (hμ.conv ν).toReal_locationFisherInfo_pos
    (hμ.toReal_locationFisherInfo_conv_le hν)
  rwa [inv_div, add_div, div_mul_cancel_left₀ h₁.ne', div_mul_cancel_right₀ h₂.ne',
    add_comm] at hinv

/-- Equality characterization in the harmonic-mean **Blachman–Stam inequality**: equality holds
if and only if `ρ_conv (x + y)` agrees `(μ ⊗ ν)`-almost everywhere with the
inverse-Fisher-weighted convex combination of `ρ_μ x` and `ρ_ν y`. -/
theorem HasLocationScore.toReal_locationFisherInfo_conv_eq_iff {μ ν : Measure ℝ}
    {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν} {ρ_conv : Lp ℝ 2 (μ ∗ ν)}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν)
    (hconv : HasLocationScore (μ ∗ ν) ρ_conv) :
    (locationFisherInfo (μ ∗ ν)).toReal =
        ((locationFisherInfo μ).toReal * (locationFisherInfo ν).toReal) /
          ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal) ↔
      ∀ᵐ p ∂(μ.prod ν), ρ_conv (p.1 + p.2) =
        ((locationFisherInfo ν).toReal /
            ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal)) * ρ_μ p.1 +
          ((locationFisherInfo μ).toReal /
            ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal)) * ρ_ν p.2 := by
  let _ := hμ.isProbabilityMeasure; let _ := hν.isProbabilityMeasure
  set J₁ := (locationFisherInfo μ).toReal; set J₂ := (locationFisherInfo ν).toReal
  have hsum_ne : J₁ + J₂ ≠ 0 :=
    (add_pos hμ.toReal_locationFisherInfo_pos hν.toReal_locationFisherInfo_pos).ne'
  set w := J₂ / (J₁ + J₂)
  have h1w : 1 - w = J₁ / (J₁ + J₂) := by dsimp only [w]; field_simp [hsum_ne]; ring
  have hdef := hμ.toReal_locationFisherInfo_conv_add_integral_sq hν hconv w
  have hrhs : w ^ 2 * J₁ + (1 - w) ^ 2 * J₂ = (J₁ * J₂) / (J₁ + J₂) := by
    dsimp only [w]; field_simp [hsum_ne]; ring
  have hint_lp : MemLp (fun p : ℝ × ℝ ↦ w * ρ_μ p.1 + (1 - w) * ρ_ν p.2 -
      ρ_conv (p.1 + p.2)) 2 (μ.prod ν) :=
    (((Lp.memLp ρ_μ).comp_measurePreserving measurePreserving_fst).const_mul w |>.add
      (((Lp.memLp ρ_ν).comp_measurePreserving measurePreserving_snd).const_mul (1 - w))).sub
      ((Lp.memLp ρ_conv).comp_measurePreserving (mp_add μ ν))
  have heq_int : (locationFisherInfo (μ ∗ ν)).toReal = (J₁ * J₂) / (J₁ + J₂) ↔
      ∫ p, (w * ρ_μ p.1 + (1 - w) * ρ_ν p.2 - ρ_conv (p.1 + p.2)) ^ 2 ∂(μ.prod ν) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq_int, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint_lp.integrable_sq]
  refine ⟨fun hae ↦ hae.mono fun p hp ↦ ?_, fun hae ↦ hae.mono fun p hp ↦ ?_⟩
  · have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hp); rw [← h1w]; linarith
  · change (w * ρ_μ p.1 + (1 - w) * ρ_ν p.2 - ρ_conv (p.1 + p.2)) ^ 2 = 0
    rw [h1w, hp, sub_self, sq_eq_zero_iff]

/-- Equality characterization in the reciprocal **Blachman–Stam inequality**. -/
theorem HasLocationScore.inv_toReal_locationFisherInfo_conv_eq_iff {μ ν : Measure ℝ}
    {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν} {ρ_conv : Lp ℝ 2 (μ ∗ ν)}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν)
    (hconv : HasLocationScore (μ ∗ ν) ρ_conv) :
    ((locationFisherInfo (μ ∗ ν)).toReal)⁻¹ =
        ((locationFisherInfo μ).toReal)⁻¹ + ((locationFisherInfo ν).toReal)⁻¹ ↔
      ∀ᵐ p ∂(μ.prod ν), ρ_conv (p.1 + p.2) =
        ((locationFisherInfo ν).toReal /
            ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal)) * ρ_μ p.1 +
          ((locationFisherInfo μ).toReal /
            ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal)) * ρ_ν p.2 := by
  have h₁ := hμ.toReal_locationFisherInfo_pos; have h₂ := hν.toReal_locationFisherInfo_pos
  have hsum : ((locationFisherInfo μ).toReal)⁻¹ + ((locationFisherInfo ν).toReal)⁻¹ =
      (((locationFisherInfo μ).toReal * (locationFisherInfo ν).toReal) /
        ((locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal))⁻¹ := by
    rw [inv_div, add_div, div_mul_cancel_left₀ h₁.ne', div_mul_cancel_right₀ h₂.ne', add_comm]
  rw [hsum, inv_inj, hμ.toReal_locationFisherInfo_conv_eq_iff hν hconv]

/-- Unconditional **Blachman–Stam Fisher information inequality** in `ℝ≥0∞` for arbitrary
probability measures `μ` and `ν` on `ℝ`:
`(locationFisherInfo μ)⁻¹ + (locationFisherInfo ν)⁻¹ ≤ (locationFisherInfo (μ ∗ ν))⁻¹`. -/
theorem inv_add_inv_le_inv_locationFisherInfo_conv (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (locationFisherInfo μ)⁻¹ + (locationFisherInfo ν)⁻¹ ≤ (locationFisherInfo (μ ∗ ν))⁻¹ := by
  by_cases hμ : ∃ ρ_μ : Lp ℝ 2 μ, HasLocationScore μ ρ_μ
  · by_cases hν : ∃ ρ_ν : Lp ℝ 2 ν, HasLocationScore ν ρ_ν
    · obtain ⟨ρ_μ, hρμ⟩ := hμ; obtain ⟨ρ_ν, hρν⟩ := hν; have hc := hρμ.conv ν
      have h_eq (m : Measure ℝ) {ρ : Lp ℝ 2 m} (h : HasLocationScore m ρ) :
          (locationFisherInfo m)⁻¹ = ENNReal.ofReal (((locationFisherInfo m).toReal)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos h.toReal_locationFisherInfo_pos,
          ENNReal.ofReal_toReal h.locationFisherInfo_ne_top]
      rw [h_eq μ hρμ, h_eq ν hρν, h_eq (μ ∗ ν) hc,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hρμ.toReal_locationFisherInfo_pos.le)
          (inv_nonneg.mpr hρν.toReal_locationFisherInfo_pos.le)]
      exact ENNReal.ofReal_le_ofReal (hρμ.inv_add_inv_le_inv_toReal_locationFisherInfo_conv hρν)
    · rw [locationFisherInfo_of_not_exists_hasLocationScore hν, ENNReal.inv_top, add_zero]
      exact ENNReal.inv_le_inv.mpr (locationFisherInfo_conv_le_left μ ν)
  · rw [locationFisherInfo_of_not_exists_hasLocationScore hμ, ENNReal.inv_top, zero_add]
    exact ENNReal.inv_le_inv.mpr (locationFisherInfo_conv_le_right μ ν)

/-- **Blachman–Stam inequality** for the sum of independent real random variables `X` and `Y` on
a probability space `(Ω, P)`:
`(locationFisherInfo (P.map X))⁻¹ + (locationFisherInfo (P.map Y))⁻¹ ≤
(locationFisherInfo (P.map (X + Y)))⁻¹`. -/
theorem inv_add_inv_le_inv_locationFisherInfo_map_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (locationFisherInfo (P.map X))⁻¹ + (locationFisherInfo (P.map Y))⁻¹ ≤
      (locationFisherInfo (P.map (X + Y)))⁻¹ := by
  let _ : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map Y) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [hXY.map_add_eq_map_conv_map₀ hX hY]
  exact inv_add_inv_le_inv_locationFisherInfo_conv (P.map X) (P.map Y)

/-- Gaussian equality in the `ℝ≥0∞` Blachman–Stam inequality for all `m₁, m₂ : ℝ` and
`v₁, v₂ : ℝ≥0`. -/
theorem inv_locationFisherInfo_gaussianReal_conv (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    (locationFisherInfo (gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂))⁻¹ =
      (locationFisherInfo (gaussianReal m₁ v₁))⁻¹ +
        (locationFisherInfo (gaussianReal m₂ v₂))⁻¹ := by
  rw [gaussianReal_conv_gaussianReal, locationFisherInfo_gaussianReal,
    locationFisherInfo_gaussianReal, locationFisherInfo_gaussianReal, inv_inv, inv_inv, inv_inv,
    ENNReal.coe_add]

/-- Reciprocal `.toReal` Gaussian equality in the Blachman–Stam inequality. -/
theorem inv_toReal_locationFisherInfo_gaussianReal_conv (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    ((locationFisherInfo (gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂)).toReal)⁻¹ =
      ((locationFisherInfo (gaussianReal m₁ v₁)).toReal)⁻¹ +
        ((locationFisherInfo (gaussianReal m₂ v₂)).toReal)⁻¹ := by
  rw [gaussianReal_conv_gaussianReal, locationFisherInfo_gaussianReal,
    locationFisherInfo_gaussianReal, locationFisherInfo_gaussianReal, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_inv, inv_inv, inv_inv, inv_inv,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_add]

/-- Harmonic-mean `.toReal` Gaussian equality in the Blachman–Stam inequality for nondegenerate
variances `v₁ ≠ 0` and `v₂ ≠ 0`. -/
theorem toReal_locationFisherInfo_gaussianReal_conv (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (locationFisherInfo (gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂)).toReal =
      ((locationFisherInfo (gaussianReal m₁ v₁)).toReal *
          (locationFisherInfo (gaussianReal m₂ v₂)).toReal) /
        ((locationFisherInfo (gaussianReal m₁ v₁)).toReal +
          (locationFisherInfo (gaussianReal m₂ v₂)).toReal) := by
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  rw [gaussianReal_conv_gaussianReal, locationFisherInfo_gaussianReal,
    locationFisherInfo_gaussianReal, locationFisherInfo_gaussianReal, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.coe_toReal, NNReal.coe_add]
  field_simp [hv₁'.ne', hv₂'.ne', (add_pos hv₁' hv₂').ne']; ring

end BlachmanStam

section TweedieAndBrown

/-- Gaussian smoothing Fisher information bound: for every probability measure `μ` on `ℝ` and
`t : ℝ≥0`, `locationFisherInfo (μ ∗ gaussianReal 0 t) ≤ (t : ℝ≥0∞)⁻¹`. -/
theorem locationFisherInfo_conv_gaussianReal_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ≥0) : locationFisherInfo (μ ∗ gaussianReal 0 t) ≤ (t : ℝ≥0∞)⁻¹ :=
  (locationFisherInfo_conv_le_right μ (gaussianReal 0 t)).trans_eq
    (locationFisherInfo_gaussianReal 0 t)

/-- Any probability measure `μ` on `ℝ` convolved with `gaussianReal 0 t` (`t ≠ 0`) has strictly
finite location Fisher information. -/
theorem locationFisherInfo_conv_gaussianReal_lt_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ≥0} (ht : t ≠ 0) : locationFisherInfo (μ ∗ gaussianReal 0 t) < ∞ :=
  (locationFisherInfo_conv_gaussianReal_le μ t).trans_lt
    (ENNReal.inv_lt_top.mpr (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)))

/-- The canonical Stein location score of the Gaussian-smoothed measure `μ ∗ gaussianReal 0 t` in
`Lp ℝ 2 (μ ∗ gaussianReal 0 t)` for `t ≠ 0`. -/
noncomputable def gaussianSmoothedScore (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ≥0} (ht : t ≠ 0) : Lp ℝ 2 (μ ∗ gaussianReal 0 t) :=
  convLocationScoreRight μ (hasLocationScore_gaussianReal 0 ht)

/-- Definitional unfolding of `gaussianSmoothedScore`. -/
lemma gaussianSmoothedScore_def (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianSmoothedScore μ ht = convLocationScoreRight μ (hasLocationScore_gaussianReal 0 ht) :=
  by rfl

/-- `gaussianSmoothedScore μ ht` is the Stein location score of `μ ∗ gaussianReal 0 t`. -/
theorem hasLocationScore_gaussianSmoothedScore (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ≥0} (ht : t ≠ 0) :
    HasLocationScore (μ ∗ gaussianReal 0 t) (gaussianSmoothedScore μ ht) :=
  (hasLocationScore_gaussianReal 0 ht).conv_right μ

/-- Convolving a probability measure `μ` having finite second moment (`MemLp id 2 μ`) with
`gaussianReal 0 t` preserves finite second moment. -/
theorem memLp_id_two_conv_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (t : ℝ≥0) : MemLp id 2 (μ ∗ gaussianReal 0 t) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (h2.comp_measurePreserving measurePreserving_fst).add
    ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_snd)

/-- **Tweedie's Bayes estimator** `ŷ_t(y) = y - t ρ_{μ_t}(y)` in
`Lp ℝ 2 (μ ∗ gaussianReal 0 t)` for a prior `μ` with finite second moment and `t ≠ 0`. -/
noncomputable def tweedieEstimator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) : Lp ℝ 2 (μ ∗ gaussianReal 0 t) :=
  (memLp_id_two_conv_gaussianReal h2 t).toLp id - (t : ℝ) • gaussianSmoothedScore μ ht

/-- Definitional unfolding of `tweedieEstimator`. -/
lemma tweedieEstimator_def (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) :
    tweedieEstimator μ h2 ht =
      (memLp_id_two_conv_gaussianReal h2 t).toLp id - (t : ℝ) • gaussianSmoothedScore μ ht := by rfl

/-- Almost-everywhere pointwise formula `y ↦ y - t * gaussianSmoothedScore μ ht y` for
`tweedieEstimator μ h2 ht`. -/
theorem tweedieEstimator_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) :
    (tweedieEstimator μ h2 ht : ℝ → ℝ) =ᵐ[μ ∗ gaussianReal 0 t]
      fun y ↦ y - (t : ℝ) * gaussianSmoothedScore μ ht y := by
  rw [tweedieEstimator_def]
  filter_upwards [Lp.coeFn_sub ((memLp_id_two_conv_gaussianReal h2 t).toLp id)
      ((t : ℝ) • gaussianSmoothedScore μ ht),
    (memLp_id_two_conv_gaussianReal h2 t).coeFn_toLp,
    Lp.coeFn_smul (t : ℝ) (gaussianSmoothedScore μ ht)] with y hsub hid hsmul
  rw [hsub, Pi.sub_apply, hid, id_eq, hsmul, Pi.smul_apply, smul_eq_mul]

private lemma tweedieResidual_eq_sub_noise (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) :
    Lp.compMeasurePreserving Prod.fst measurePreserving_fst (h2.toLp id) -
        pullSumL2 μ (gaussianReal 0 t) (tweedieEstimator μ h2 ht) =
      (t : ℝ) • pullSumL2 μ (gaussianReal 0 t) (gaussianSmoothedScore μ ht) -
        Lp.compMeasurePreserving Prod.snd measurePreserving_snd
          ((memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num)).toLp id) := by
  let Z := Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ := μ))
    ((memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num)).toLp id)
  let Sρ := pullSumL2 μ (gaussianReal 0 t) (gaussianSmoothedScore μ ht)
  have hZ_ae : (Z : ℝ × ℝ → ℝ) =ᵐ[μ.prod (gaussianReal 0 t)] fun p ↦ p.2 :=
    (Lp.coeFn_compMeasurePreserving _ measurePreserving_snd).trans
      (measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp
        (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num)).coeFn_toLp)
  refine Lp.ext_iff.mpr ?_
  filter_upwards [prod_fst_sub_pullSum_ae_eq h2 (tweedieEstimator μ h2 ht),
    ae_eq_comp_add_prod (tweedieEstimator_ae_eq μ h2 ht),
    Lp.coeFn_sub ((t : ℝ) • Sρ) Z, Lp.coeFn_smul (t : ℝ) Sρ,
    coeFn_pullSumL2 (gaussianSmoothedScore μ ht), hZ_ae] with p hlhs htw hsub₂ hsm hSρ hZ
  change tweedieEstimator μ h2 ht (p.1 + p.2) =
    (p.1 + p.2) - (t : ℝ) * gaussianSmoothedScore μ ht (p.1 + p.2) at htw
  rw [hlhs, hsub₂, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hSρ, hZ, htw]; ring

/-- `L²` posterior-mean orthogonality identity for `tweedieEstimator`: for every
`g ∈ L²(μ ∗ gaussianReal 0 t)`, the residual `p.1 - tweedieEstimator μ h2 ht (p.1 + p.2)` is
orthogonal to `g (p.1 + p.2)` in `L²(μ.prod (gaussianReal 0 t))`. -/
theorem integral_sub_tweedieEstimator_mul_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) (g : Lp ℝ 2 (μ ∗ gaussianReal 0 t)) :
    ∫ p, (p.1 - tweedieEstimator μ h2 ht (p.1 + p.2)) * g (p.1 + p.2)
      ∂(μ.prod (gaussianReal 0 t)) = 0 := by
  have ht_ne : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
  let Z := Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ := μ))
    ((memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num)).toLp id)
  let Sρ := pullSumL2 μ (gaussianReal 0 t) (gaussianSmoothedScore μ ht)
  let Sg := pullSumL2 μ (gaussianReal 0 t) g
  have hZ_ae : (Z : ℝ × ℝ → ℝ) =ᵐ[μ.prod (gaussianReal 0 t)] fun p ↦ p.2 :=
    (Lp.coeFn_compMeasurePreserving _ measurePreserving_snd).trans
      (measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp
        (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num)).coeFn_toLp)
  have hSρ_Sg : ⟪Sρ, Sg⟫_ℝ = (t : ℝ)⁻¹ * ⟪Z, Sg⟫_ℝ := by
    have hiso : ⟪Sρ, Sg⟫_ℝ = ⟪gaussianSmoothedScore μ ht, g⟫_ℝ :=
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) (fun p : ℝ × ℝ ↦ p.1 + p.2)
        (mp_add μ (gaussianReal 0 t))).inner_map_map (gaussianSmoothedScore μ ht) g
    have hin_conv := l2_inner_eq_integral_mul
      (Filter.EventuallyEq.rfl :
        (gaussianSmoothedScore μ ht : ℝ → ℝ) =ᵐ[μ ∗ gaussianReal 0 t] gaussianSmoothedScore μ ht)
      (Filter.EventuallyEq.rfl : (g : ℝ → ℝ) =ᵐ[μ ∗ gaussianReal 0 t] g)
    simp_rw [mul_comm (gaussianSmoothedScore μ ht _) (g _)] at hin_conv
    have hg_score : (fun p : ℝ × ℝ ↦ gaussianLocationScore 0 t p.2) =ᵐ[μ.prod (gaussianReal 0 t)]
        fun p : ℝ × ℝ ↦ p.2 / (t : ℝ) :=
      (measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp
        (gaussianLocationScore_ae_eq 0 t)).mono fun p hp ↦ by simpa using hp
    rw [hiso, hin_conv, (hasLocationScore_gaussianReal 0 ht).integral_mul_conv_right
        (hasLocationScore_gaussianSmoothedScore μ ht) g,
      l2_inner_eq_integral_mul hZ_ae (coeFn_pullSumL2 g), ← integral_const_mul]
    refine integral_congr_ae (hg_score.mono fun p hp ↦ ?_)
    change gaussianLocationScore 0 t p.2 = p.2 / (t : ℝ) at hp; dsimp only; rw [hp]; ring
  rw [← l2_inner_eq_integral_mul (prod_fst_sub_pullSum_ae_eq h2 (tweedieEstimator μ h2 ht))
      (coeFn_pullSumL2 g), tweedieResidual_eq_sub_noise μ h2 ht,
    inner_sub_left, inner_smul_left, conj_trivial, hSρ_Sg, mul_inv_cancel_left₀ ht_ne, sub_self]

/-- The **Gaussian minimum mean-square error** `MMSE(μ, t)` of estimating `X ~ μ` from
`Y = X + Z` (`Z ~ N(0, t)` independent of `X`), defined as the `L²(μ ⊗ N(0, t))` risk of
`tweedieEstimator μ h2 ht`. -/
noncomputable def gaussianMMSE (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) : ℝ :=
  ∫ p, (p.1 - tweedieEstimator μ h2 ht (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 t))

/-- Definitional unfolding of `gaussianMMSE`. -/
lemma gaussianMMSE_def (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianMMSE μ h2 ht =
      ∫ p, (p.1 - tweedieEstimator μ h2 ht (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 t)) := by rfl

/-- Nonnegativity of `gaussianMMSE`. -/
theorem gaussianMMSE_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) : 0 ≤ gaussianMMSE μ h2 ht :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact Pythagorean Bayes risk decomposition: for every `f ∈ L²(μ ∗ gaussianReal 0 t)`,
`∫ p, (p.1 - f (p.1 + p.2))² ∂(μ.prod (gaussianReal 0 t)) =
gaussianMMSE μ h2 ht + ‖tweedieEstimator μ h2 ht - f‖ ^ 2`. -/
theorem integral_sub_sq_eq_gaussianMMSE_add_norm_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp ℝ 2 (μ ∗ gaussianReal 0 t)) :
    ∫ p, (p.1 - f (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 t)) =
      gaussianMMSE μ h2 ht + ‖tweedieEstimator μ h2 ht - f‖ ^ 2 := by
  let X := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := gaussianReal 0 t))
    (h2.toLp id)
  let xhat := tweedieEstimator μ h2 ht
  have horth : ⟪X - pullSumL2 μ (gaussianReal 0 t) xhat,
      pullSumL2 μ (gaussianReal 0 t) (xhat - f)⟫_ℝ = 0 := by
    rw [l2_inner_eq_integral_mul (prod_fst_sub_pullSum_ae_eq h2 xhat) (coeFn_pullSumL2 (xhat - f))]
    exact integral_sub_tweedieEstimator_mul_eq_zero μ h2 ht (xhat - f)
  have hsplit : X - pullSumL2 μ (gaussianReal 0 t) f =
      (X - pullSumL2 μ (gaussianReal 0 t) xhat) + pullSumL2 μ (gaussianReal 0 t) (xhat - f) := by
    rw [map_sub]; abel
  have hsq (q : Lp ℝ 2 (μ ∗ gaussianReal 0 t)) :
      ‖X - pullSumL2 μ (gaussianReal 0 t) q‖ ^ 2 =
        ∫ p, (p.1 - q (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 t)) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((prod_fst_sub_pullSum_ae_eq h2 q).mono fun p hp ↦ by
      dsimp only [X] at hp ⊢; rw [hp, Real.norm_eq_abs, sq_abs])
  rw [← hsq f, gaussianMMSE_def, ← hsq xhat, hsplit, norm_add_sq_real, horth,
    norm_pullSumL2 (xhat - f)]
  ring

/-- Bayes optimality of `tweedieEstimator`: `gaussianMMSE μ h2 ht` lower-bounds the quadratic risk
of every square-integrable estimator `f ∈ L²(μ ∗ gaussianReal 0 t)`. -/
theorem gaussianMMSE_le_integral_sub_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp ℝ 2 (μ ∗ gaussianReal 0 t)) :
    gaussianMMSE μ h2 ht ≤ ∫ p, (p.1 - f (p.1 + p.2)) ^ 2 ∂(μ.prod (gaussianReal 0 t)) := by
  rw [integral_sub_sq_eq_gaussianMMSE_add_norm_sq μ h2 ht f]
  linarith [sq_nonneg ‖tweedieEstimator μ h2 ht - f‖]

/-- **Brown's Fisher–MMSE identity**: for any probability measure `μ` on `ℝ` with finite second
moment and any `t ≠ 0`,
`gaussianMMSE μ h2 ht = t - t² * (locationFisherInfo (μ ∗ gaussianReal 0 t)).toReal`. -/
theorem gaussianMMSE_eq_sub_sq_mul_locationFisherInfo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianMMSE μ h2 ht =
      (t : ℝ) - (t : ℝ) ^ 2 * (locationFisherInfo (μ ∗ gaussianReal 0 t)).toReal := by
  let X := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := gaussianReal 0 t))
    (h2.toLp id)
  let Z := Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ := μ))
    ((memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num)).toLp id)
  let xhat := tweedieEstimator μ h2 ht; let ρt := gaussianSmoothedScore μ ht
  have hZ_split : Z = -(X - pullSumL2 μ (gaussianReal 0 t) xhat) +
      pullSumL2 μ (gaussianReal 0 t) ((t : ℝ) • ρt) := by
    rw [map_smul, tweedieResidual_eq_sub_noise μ h2 ht]; abel
  have horth : ⟪-(X - pullSumL2 μ (gaussianReal 0 t) xhat),
      pullSumL2 μ (gaussianReal 0 t) ((t : ℝ) • ρt)⟫_ℝ = 0 := by
    rw [inner_neg_left, l2_inner_eq_integral_mul (prod_fst_sub_pullSum_ae_eq h2 xhat)
      (coeFn_pullSumL2 ((t : ℝ) • ρt)),
      integral_sub_tweedieEstimator_mul_eq_zero μ h2 ht ((t : ℝ) • ρt), neg_zero]
  have hZ_norm : ‖Z‖ ^ 2 = (t : ℝ) := by
    rw [Lp.norm_compMeasurePreserving _ measurePreserving_snd, MemLp.norm_toLp_sq]
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := t)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simpa [Real.norm_eq_abs, sq_abs, sub_zero] using hvar
  have hpyth : ‖Z‖ ^ 2 =
      ‖X - pullSumL2 μ (gaussianReal 0 t) xhat‖ ^ 2 + (t : ℝ) ^ 2 * ‖ρt‖ ^ 2 := by
    rw [hZ_split, norm_add_sq_real, horth, norm_neg, norm_pullSumL2 ((t : ℝ) • ρt),
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hres_sq : ‖X - pullSumL2 μ (gaussianReal 0 t) xhat‖ ^ 2 = gaussianMMSE μ h2 ht := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, gaussianMMSE_def]
    exact integral_congr_ae ((prod_fst_sub_pullSum_ae_eq h2 xhat).mono fun p hp ↦ by
      dsimp only [X, xhat] at hp ⊢; rw [hp, Real.norm_eq_abs, sq_abs])
  rw [hZ_norm, hres_sq,
    ← (hasLocationScore_gaussianSmoothedScore μ ht).toReal_locationFisherInfo] at hpyth
  linarith

end TweedieAndBrown

section Witnesses

/-- Every Dirac point mass `Measure.dirac m` has zero Gaussian MMSE under any noise variance
`t ≠ 0`. -/
theorem gaussianMMSE_dirac (m : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianMMSE (Measure.dirac m)
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_dirac (by simp)))
      ht = 0 := by
  have ht_ne : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
  rw [gaussianMMSE_eq_sub_sq_mul_locationFisherInfo, Measure.dirac_conv,
    gaussianReal_map_const_add, locationFisherInfo_gaussianReal, ENNReal.toReal_inv,
    ENNReal.coe_toReal]
  field_simp [ht_ne]; ring

/-- Explicit evaluation `gaussianMMSE (Measure.dirac 0) _ ht = 0`. -/
@[simp]
theorem gaussianMMSE_dirac_zero {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianMMSE (Measure.dirac 0)
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_dirac (by simp)))
      ht = 0 := gaussianMMSE_dirac 0 ht

/-- Closed-form Gaussian MMSE for a Gaussian prior `gaussianReal m v`:
`gaussianMMSE (gaussianReal m v) _ ht = (v * t) / (v + t)`. -/
theorem gaussianMMSE_gaussianReal (m : ℝ) (v : ℝ≥0) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianMMSE (gaussianReal m v) (memLp_id_gaussianReal' 2 (by norm_num)) ht =
      ((v : ℝ) * (t : ℝ)) / ((v : ℝ) + (t : ℝ)) := by
  have hsum_pos : (0 : ℝ) < (v : ℝ) + (t : ℝ) :=
    add_pos_of_nonneg_of_pos v.coe_nonneg (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
  rw [gaussianMMSE_eq_sub_sq_mul_locationFisherInfo, gaussianReal_conv_gaussianReal,
    locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_add]
  field_simp [hsum_pos.ne']; ring

/-- Explicit evaluation `gaussianMMSE (gaussianReal 0 1) _ one_ne_zero = 1 / 2`. -/
theorem gaussianMMSE_gaussianReal_zero_one :
    gaussianMMSE (gaussianReal 0 1) (memLp_id_gaussianReal' 2 (by norm_num))
      (one_ne_zero : (1 : ℝ≥0) ≠ 0) = 1 / 2 := by
  rw [gaussianMMSE_gaussianReal]; norm_num

/-- Strict inequality in the Gaussian smoothing bound `J(μ ∗ N(0, t)) ≤ t⁻¹` witnessed by
`bimodalGaussianMixture` at `t = 1`. -/
theorem locationFisherInfo_bimodalGaussianMixture_conv_gaussianReal_lt :
    locationFisherInfo (bimodalGaussianMixture ∗ gaussianReal 0 1) < (1 : ℝ≥0∞)⁻¹ := by
  have hstam :=
    inv_add_inv_le_inv_locationFisherInfo_conv bimodalGaussianMixture (gaussianReal 0 1)
  rw [locationFisherInfo_gaussianReal, inv_inv] at hstam
  have hpos : 0 < (locationFisherInfo bimodalGaussianMixture)⁻¹ :=
    ENNReal.inv_pos.mpr locationFisherInfo_bimodalGaussianMixture_ne_top
  have hlt : ((1 : ℝ≥0) : ℝ≥0∞) <
      (locationFisherInfo (bimodalGaussianMixture ∗ gaussianReal 0 1))⁻¹ :=
    (zero_add ((1 : ℝ≥0) : ℝ≥0∞)).symm.trans_lt
      ((ENNReal.add_lt_add_right ENNReal.coe_ne_top hpos).trans_le hstam)
  exact ENNReal.inv_lt_inv.mp (by simpa using hlt)

/-- Strict inequality in the **Blachman–Stam Fisher information inequality** witnessed on `ℝ` by
`bimodalGaussianMixture` and `gaussianReal 0 1`. -/
theorem inv_add_inv_lt_inv_toReal_locationFisherInfo_bimodalGaussianMixture_conv :
    ((locationFisherInfo bimodalGaussianMixture).toReal)⁻¹ +
        ((locationFisherInfo (gaussianReal 0 1)).toReal)⁻¹ <
      ((locationFisherInfo (bimodalGaussianMixture ∗ gaussianReal 0 1)).toReal)⁻¹ := by
  obtain ⟨ρ_μ, hμ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  have hν := hasLocationScore_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hconv := hμ.conv (gaussianReal 0 1)
  refine lt_of_le_of_ne (hμ.inv_add_inv_le_inv_toReal_locationFisherInfo_conv hν) fun heq ↦ ?_
  set J₁ := (locationFisherInfo bimodalGaussianMixture).toReal
  set J₂ := (locationFisherInfo (gaussianReal 0 1)).toReal
  have hsum_pos : 0 < J₁ + J₂ :=
    add_pos hμ.toReal_locationFisherInfo_pos hν.toReal_locationFisherInfo_pos
  set w := J₂ / (J₁ + J₂); set w' := J₁ / (J₁ + J₂)
  have hw_pos : 0 < w := div_pos hν.toReal_locationFisherInfo_pos hsum_pos
  have hae_prod := (hμ.inv_toReal_locationFisherInfo_conv_eq_iff hν hconv).mp heq.symm
  have hae_lin : ∀ᵐ p ∂(bimodalGaussianMixture.prod (gaussianReal 0 1)),
      convLocationScore hμ (gaussianReal 0 1) (p.1 + p.2) = w * ρ_μ p.1 + w' * p.2 := by
    filter_upwards [hae_prod, measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp
      (gaussianLocationScore_ae_eq 0 1)] with p hp hg
    change gaussianLocationScore 0 1 p.2 = (p.2 - 0) / (1 : ℝ≥0) at hg
    rw [hp, hg]; dsimp only [w, w', J₁, J₂]; simp
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hae_lin).exists
  set c₀ : ℝ := w * ρ_μ x₀ - w' * x₀
  have hvol_ae : ∀ᵐ z ∂volume,
      convLocationScore hμ (gaussianReal 0 1) z = w' * z + c₀ := by
    have hms : MeasurableSet
        {z : ℝ | convLocationScore hμ (gaussianReal 0 1) z = w' * z + c₀} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (by fun_prop)
    have hmap : ∀ᵐ z ∂(gaussianReal 0 1).map (x₀ + ·),
        convLocationScore hμ (gaussianReal 0 1) z = w' * z + c₀ :=
      (ae_map_iff (by fun_prop) hms).mpr
        (hx₀.mono fun y hy ↦ by dsimp only [c₀] at hy ⊢; linarith)
    rw [gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero x₀ one_ne_zero,
      ae_withDensity_iff (measurable_gaussianPDF x₀ 1)] at hmap
    exact hmap.mono fun z hz ↦ hz
      (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos x₀ 1 z one_ne_zero)).ne'
  have hconv_ac : bimodalGaussianMixture ∗ gaussianReal 0 1 ≪ volume :=
    Measure.conv_absolutelyContinuous (by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact withDensity_absolutelyContinuous volume _)
  have hae_sum : ∀ᵐ p ∂(bimodalGaussianMixture.prod (gaussianReal 0 1)),
      convLocationScore hμ (gaussianReal 0 1) (p.1 + p.2) = w' * (p.1 + p.2) + c₀ :=
    ae_eq_comp_add_prod (hconv_ac.ae_le hvol_ae)
  have hae_x_prod : ∀ᵐ p ∂(bimodalGaussianMixture.prod (gaussianReal 0 1)),
      ρ_μ p.1 = (w' / w) * p.1 + c₀ / w := by
    filter_upwards [hae_lin, hae_sum] with p h₁ h₂
    have h3 : w * ρ_μ p.1 = w' * p.1 + c₀ := by linarith
    field_simp [hw_pos.ne'] at h3 ⊢; linarith
  have hae_μ : ∀ᵐ x ∂bimodalGaussianMixture, ρ_μ x = (w' / w) * x + c₀ / w := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_x_prod] with x hx
    exact hx.exists.choose_spec
  have h2 := memLp_id_two_bimodalGaussianMixture
  set m := ∫ x, x ∂bimodalGaussianMixture
  set v := ProbabilityTheory.variance id bimodalGaussianMixture
  have hv_pos : 0 < v := hμ.variance_id_pos h2
  have hx_int : Integrable (fun x : ℝ ↦ (w' / w) * x) bimodalGaussianMixture :=
    (h2.integrable one_le_two).const_mul (w' / w)
  have hmean : 0 = (w' / w) * m + c₀ / w := by
    rw [← hμ.integral_eq_zero, integral_congr_ae hae_μ,
      integral_add hx_int (integrable_const (c₀ / w)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hae_cent : ∀ᵐ x ∂bimodalGaussianMixture, ρ_μ x = (w' / w) * (x - m) :=
    hae_μ.mono fun x hx ↦ by linarith
  have hcov : 1 = (w' / w) * v := by
    rw [← hμ.integral_sub_mean_mul_eq_one h2,
      integral_congr_ae (hae_cent.mono fun x hx ↦
        show (x - m) * ρ_μ x = (w' / w) * (x - m) ^ 2 by rw [hx]; ring),
      integral_const_mul,
      show ∫ x, (x - m) ^ 2 ∂bimodalGaussianMixture = v from
        (variance_eq_integral h2.aemeasurable).symm]
  have ha_eq : w' / w = v⁻¹ := by field_simp [hv_pos.ne'] at hcov ⊢; linarith
  have hdef0 : ∫ x, (ρ_μ x - (x - m) / v) ^ 2 ∂bimodalGaussianMixture = 0 := by
    rw [integral_congr_ae (hae_cent.mono fun x hx ↦
      show (ρ_μ x - (x - m) / v) ^ 2 = (0 : ℝ) by
        rw [hx, ha_eq, div_eq_inv_mul, sub_self, zero_pow two_ne_zero]), integral_zero]
  have hcr_eq : J₁ * v = 1 := by
    have hid := hμ.integral_sub_linear_sq_eq h2; rw [hdef0] at hid
    dsimp only [J₁, v]; rw [sub_eq_zero.mp hid.symm, inv_mul_cancel₀ hv_pos.ne']
  exact (one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture).ne' hcr_eq

/-- Nontrivial separation witness on `ℝ` achieving equality in the Blachman–Stam inequality. -/
theorem exists_hasLocationScore_inv_toReal_locationFisherInfo_conv_eq :
    ∃ (μ ν : Measure ℝ) (ρ_μ : Lp ℝ 2 μ) (ρ_ν : Lp ℝ 2 ν),
      HasLocationScore μ ρ_μ ∧ HasLocationScore ν ρ_ν ∧
        ((locationFisherInfo (μ ∗ ν)).toReal)⁻¹ =
          ((locationFisherInfo μ).toReal)⁻¹ + ((locationFisherInfo ν).toReal)⁻¹ :=
  ⟨gaussianReal 0 1, gaussianReal 0 1, gaussianLocationScore 0 1, gaussianLocationScore 0 1,
    hasLocationScore_gaussianReal 0 one_ne_zero, hasLocationScore_gaussianReal 0 one_ne_zero,
    inv_toReal_locationFisherInfo_gaussianReal_conv 0 0 1 1⟩

/-- Nontrivial separation witness on `ℝ` achieving strict inequality in the Blachman–Stam
inequality. -/
theorem exists_hasLocationScore_inv_add_inv_lt_inv_toReal_locationFisherInfo_conv :
    ∃ (μ ν : Measure ℝ) (ρ_μ : Lp ℝ 2 μ) (ρ_ν : Lp ℝ 2 ν),
      HasLocationScore μ ρ_μ ∧ HasLocationScore ν ρ_ν ∧
        ((locationFisherInfo μ).toReal)⁻¹ + ((locationFisherInfo ν).toReal)⁻¹ <
          ((locationFisherInfo (μ ∗ ν)).toReal)⁻¹ := by
  obtain ⟨ρ_μ, hμ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  exact ⟨bimodalGaussianMixture, gaussianReal 0 1, ρ_μ, gaussianLocationScore 0 1, hμ,
    hasLocationScore_gaussianReal 0 one_ne_zero,
    inv_add_inv_lt_inv_toReal_locationFisherInfo_bimodalGaussianMixture_conv⟩

end Witnesses

end InformationTheory
