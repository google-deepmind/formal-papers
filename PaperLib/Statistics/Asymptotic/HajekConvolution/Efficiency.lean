module

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Convolution
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Hájek–Le Cam Covariance Bounds, Efficiency Characterizations, and Witnesses

As consequences of the Hájek–Le Cam convolution theorem
(`ProbabilityTheory.existsUnique_hajek_convolution`), this module establishes:

1. **Second-moment inheritance and Loewner covariance lower bound**:
   `memLp_two_and_covMatrix_of_hajek_convolution` and `hajek_covMatrix_lower_bound` prove that
   finite second moment of `M` transfers to the residual law `ν`, `TauCeti.covMatrix M = S +
   TauCeti.covMatrix ν`, and `(TauCeti.covMatrix M - J * I₀_mat⁻¹ * J.transpose).PosSemidef`.
2. **Efficiency characterizations**: `hajek_efficiency_iff_dirac_zero` and
   `hajek_efficiency_iff_asymptotic_linearity` characterize achievement of the optimal Gaussian
   limit law by `ν = Measure.dirac 0` and by asymptotic linearity with the efficient influence
   function.
3. **Active non-vacuity witness**:
   `exists_gaussian_shift_lan_efficient_and_inefficient_witness` constructs a 2-dimensional
   Gaussian shift LAN experiment exhibiting both an efficient locally regular estimator and a
   strictly inefficient convolved law.

## Main declarations

* `ProbabilityTheory.memLp_two_and_covMatrix_of_hajek_convolution`,
  `ProbabilityTheory.hajek_covMatrix_lower_bound`: second-moment inheritance, additive covariance
  matrix decomposition, and Loewner covariance lower bound.
* `ProbabilityTheory.hajek_efficiency_iff_dirac_zero`,
  `ProbabilityTheory.hajek_efficiency_iff_asymptotic_linearity`: point-mass and asymptotic
  linearity characterizations of asymptotically efficient locally regular estimators.
* `ProbabilityTheory.exists_gaussian_shift_lan_efficient_and_inefficient_witness`: active
  `[Nontrivial]` 2D Gaussian shift LAN witness on `EuclideanSpace ℝ (Fin 2)`.

## References

* Frederic J. N. Jorgensen, Steven G. Johnson, *Fundamental Bounds and Efficient Estimation for
  Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*,
  arXiv:2605.23210 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open BoundedContinuousFunction Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section HajekCov

/-- **Hájek–Le Cam Convolution Theorem, Part (2)** (Second Moment and Covariance Decomposition):
if `M = (multivariateGaussian 0 S).conv ν` for a positive semidefinite matrix `S` and a probability
measure `ν`, and `M` has finite second moment (`MemLp id 2 M`), then `ν` also has finite second
moment (`MemLp id 2 ν`), `TauCeti.covMatrix M = S + TauCeti.covMatrix ν`, and
`(TauCeti.covMatrix M - S).PosSemidef`. -/
theorem memLp_two_and_covMatrix_of_hajek_convolution
    {K₀ : Type*} [Fintype K₀] [DecidableEq K₀]
    {S : Matrix K₀ K₀ ℝ} (hS : S.PosSemidef)
    {M ν : Measure (EuclideanSpace ℝ K₀)} [IsProbabilityMeasure ν]
    (hconv : M = (multivariateGaussian 0 S).conv ν)
    (hM_lp : MemLp id 2 M) :
    MemLp id 2 ν ∧ TauCeti.covMatrix M = S + TauCeti.covMatrix ν ∧
      (TauCeti.covMatrix M - S).PosSemidef := by
  let γ := multivariateGaussian 0 S
  have hγ_lp : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hnorm_M : Integrable (fun y : EuclideanSpace ℝ K₀ ↦ ‖y‖ ^ 2) M :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hM_lp
  have hnorm_γ : Integrable (fun z : EuclideanSpace ℝ K₀ ↦ ‖z‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hγ_lp
  have hprod_sum : Integrable (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ ↦
      ‖p.1 + p.2‖ ^ 2) (γ.prod ν) := by
    rw [hconv, Measure.conv] at hnorm_M
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hnorm_M
  have hprod_fst : Integrable (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ ↦
      ‖p.1‖ ^ 2) (γ.prod ν) := by
    have hmap : (γ.prod ν).map Prod.fst = γ := measurePreserving_fst.map_eq
    rw [← hmap] at hnorm_γ
    exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hnorm_γ
  have hprod_snd : Integrable (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ ↦
      ‖p.2‖ ^ 2) (γ.prod ν) := by
    refine ((hprod_sum.add hprod_fst).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have htri : ‖p.2‖ ≤ ‖p.1 + p.2‖ + ‖p.1‖ := by
      calc ‖p.2‖ = ‖(p.1 + p.2) - p.1‖ := by simp
        _ ≤ ‖p.1 + p.2‖ + ‖p.1‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖p.1 + p.2‖ - ‖p.1‖), norm_nonneg (p.1 + p.2), norm_nonneg p.1,
      norm_nonneg p.2]
  have hν_norm : Integrable (fun u : EuclideanSpace ℝ K₀ ↦ ‖u‖ ^ 2) ν := by
    have hmap : (γ.prod ν).map Prod.snd = ν := measurePreserving_snd.map_eq
    rw [← hmap]
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mpr hprod_snd
  have hν_lp : MemLp id 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hν_norm
  have hcov_eq : TauCeti.covMatrix M = S + TauCeti.covMatrix ν := by
    ext i j
    have hM_ij : TauCeti.covMatrix M i j = cov[fun z ↦ z i, fun z ↦ z j; γ.conv ν] := by
      rw [hconv, TauCeti.covMatrix_apply]
    rw [hM_ij, Matrix.add_apply,
      ← TauCeti.Probability.covMatrix_multivariateGaussian 0 hS,
      TauCeti.covMatrix_apply, TauCeti.covMatrix_apply]
    have hind : IndepFun
        (Prod.fst : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀)
        Prod.snd (γ.prod ν) := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    let pi_i : EuclideanSpace ℝ K₀ → ℝ := fun z ↦ z i
    let pi_j : EuclideanSpace ℝ K₀ → ℝ := fun z ↦ z j
    have hpi_i : Measurable pi_i := by fun_prop
    have hpi_j : Measurable pi_j := by fun_prop
    have h1_fst : MemLp (pi_i ∘ Prod.fst) 2 (γ.prod ν) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hγ_lp).comp_measurePreserving
        measurePreserving_fst
    have h1_snd : MemLp (pi_i ∘ Prod.snd) 2 (γ.prod ν) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hν_lp).comp_measurePreserving
        measurePreserving_snd
    have h2_fst : MemLp (pi_j ∘ Prod.fst) 2 (γ.prod ν) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hγ_lp).comp_measurePreserving
        measurePreserving_fst
    have h2_snd : MemLp (pi_j ∘ Prod.snd) 2 (γ.prod ν) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hν_lp).comp_measurePreserving
        measurePreserving_snd
    have hfst_eq : (γ.prod ν).map Prod.fst = γ := measurePreserving_fst.map_eq
    have hsnd_eq : (γ.prod ν).map Prod.snd = ν := measurePreserving_snd.map_eq
    rw [Measure.conv, covariance_map (by fun_prop) (by fun_prop) measurable_add.aemeasurable]
    have hlhs : cov[pi_i ∘ (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ ↦ p.1 + p.2),
        pi_j ∘ (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ ↦ p.1 + p.2); γ.prod ν] =
        cov[(pi_i ∘ Prod.fst) + (pi_i ∘ Prod.snd),
          (pi_j ∘ Prod.fst) + (pi_j ∘ Prod.snd); γ.prod ν] := rfl
    rw [hlhs, covariance_add_left h1_fst h1_snd (h2_fst.add h2_snd),
      covariance_add_right h1_fst h2_fst h2_snd,
      covariance_add_right h1_snd h2_fst h2_snd,
      (hind.comp hpi_i hpi_j).covariance_eq_zero h1_fst h2_snd,
      (hind.symm.comp hpi_i hpi_j).covariance_eq_zero h1_snd h2_fst,
      ← covariance_map hpi_i.aestronglyMeasurable hpi_j.aestronglyMeasurable
        measurable_fst.aemeasurable,
      hfst_eq,
      ← covariance_map hpi_i.aestronglyMeasurable hpi_j.aestronglyMeasurable
        measurable_snd.aemeasurable,
      hsnd_eq]
    ring
  have hpsd : (TauCeti.covMatrix M - S).PosSemidef := by
    rw [hcov_eq, add_sub_cancel_left]
    exact TauCeti.posSemidef_covMatrix ν hν_lp
  exact ⟨hν_lp, hcov_eq, hpsd⟩

/-- **Hájek–Le Cam Loewner Covariance Lower Bound**: under the hypotheses of the Hájek–Le Cam
convolution theorem, if `MemLp id 2 M`, then the limiting covariance matrix dominates the
Cramér–Rao / Hájek bound in Loewner order:
`(TauCeti.covMatrix M - J * I₀_mat⁻¹ * J.transpose).PosSemidef`. -/
theorem hajek_covMatrix_lower_bound
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P θ₀ r ψ T M)
    (hM_lp : MemLp id 2 M) :
    ∃ ν : Measure (EuclideanSpace ℝ K₀), IsProbabilityMeasure ν ∧
      M = (multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).conv ν ∧
      MemLp id 2 ν ∧
      TauCeti.covMatrix M = J * I₀_mat⁻¹ * J.transpose + TauCeti.covMatrix ν ∧
      (TauCeti.covMatrix M - J * I₀_mat⁻¹ * J.transpose).PosSemidef := by
  obtain ⟨ν, ⟨hν_prob, hconv, -⟩, -⟩ := existsUnique_hajek_convolution hLAN hI₀ hψ_dir hReg
  let _ := hν_prob
  obtain ⟨hν_lp, hcov, hpsd⟩ := memLp_two_and_covMatrix_of_hajek_convolution
    (posSemidef_mul_mul_transpose hI₀.inv.posSemidef J) hconv hM_lp
  exact ⟨ν, hν_prob, hconv, hν_lp, hcov, hpsd⟩

end HajekCov

section HajekEfficiency

private lemma tendstoInDistribution_dirac_iff_tendsto_measureReal_dist_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSingletonClass E]
    {X : (n : ℕ) → Ω n → E} (hX : ∀ n, AEMeasurable (X n) (P₀ n)) (c : E) :
    TendstoInDistribution X atTop (id : E → E) P₀ (Measure.dirac c) ↔
      ∀ ε > 0, Tendsto (fun n ↦ (P₀ n).real {ω | ε ≤ dist (X n ω) c}) atTop (𝓝 0) := by
  refine ⟨fun hdist ε hε ↦ ?_, fun hprob ↦ ?_⟩
  · let g_cap : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ min 1 (dist x c / ε))
      (continuous_const.min ((continuous_id.dist continuous_const).div_const ε))
      1 fun x ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg dist_nonneg hε.le))]
        exact min_le_left 1 _
    have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hX aemeasurable_id).mp hdist g_cap
    have hlim0 : ∫ x, g_cap (id x) ∂Measure.dirac c = 0 := by
      rw [integral_dirac]; simp [g_cap]
    rw [hlim0] at hconv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hint : Integrable (fun ω ↦ g_cap (X n ω)) (P₀ n) :=
      Integrable.of_bound
        (g_cap.continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable
        ‖g_cap‖ (ae_of_all _ fun ω ↦ g_cap.norm_coe_le_norm (X n ω))
    have hset : NullMeasurableSet {ω | ε ≤ dist (X n ω) c} (P₀ n) :=
      nullMeasurableSet_le aemeasurable_const
        ((continuous_id.dist continuous_const).measurable.comp_aemeasurable (hX n))
    calc (P₀ n).real {ω | ε ≤ dist (X n ω) c}
      _ = ∫ _ in {ω | ε ≤ dist (X n ω) c}, (1 : ℝ) ∂(P₀ n) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω in {ω | ε ≤ dist (X n ω) c}, g_cap (X n ω) ∂(P₀ n) := by
        refine setIntegral_mono_on₀ integrableOn_const hint.integrableOn hset fun ω hω ↦ ?_
        have h1 : 1 ≤ dist (X n ω) c / ε := (one_le_div hε).mpr hω
        change 1 ≤ min 1 (dist (X n ω) c / ε)
        exact le_min le_rfl h1
      _ ≤ ∫ ω, g_cap (X n ω) ∂(P₀ n) :=
        setIntegral_le_integral hint
          (ae_of_all _ fun _ ↦ le_min zero_le_one (div_nonneg dist_nonneg hε.le))
  · have hconst : TendstoInDistribution (fun (n : ℕ) (_ : Ω n) ↦ c) atTop (id : E → E)
        P₀ (Measure.dirac c) := by
      refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
      have heq (n : ℕ) :
          ((P₀ n).map (fun _ ↦ c)).toProbabilityMeasure =
            ((Measure.dirac c).map id).toProbabilityMeasure :=
        (Measure.toProbabilityMeasure_inj _ _).mpr (by simp)
      simp_rw [heq]
      exact tendsto_const_nhds
    exact tendstoInDistribution_of_tendsto_measure_dist_ge hconst hX hprob

/-- **Hájek–Le Cam Efficiency Characterization via Residual Point Mass (Part 3a)**: if
`M = (multivariateGaussian 0 S).conv ν` for finite measures `M` and `ν`, then
`M = multivariateGaussian 0 S` if and only if `ν = Measure.dirac 0`. -/
theorem hajek_efficiency_iff_dirac_zero {K₀ : Type*} [Fintype K₀] [DecidableEq K₀]
    {M : Measure (EuclideanSpace ℝ K₀)} (S : Matrix K₀ K₀ ℝ)
    {ν : Measure (EuclideanSpace ℝ K₀)} [IsFiniteMeasure ν]
    (hconv : M = (multivariateGaussian 0 S).conv ν) :
    M = multivariateGaussian 0 S ↔ ν = Measure.dirac 0 := by
  refine ⟨fun hM ↦ ?_, fun hν ↦ by rw [hconv, hν, Measure.conv_dirac_zero]⟩
  refine conv_multivariateGaussian_injective S ?_
  rw [← hconv, hM, Measure.conv_dirac_zero]

/-- **Hájek–Le Cam Asymptotic Linearity Characterization of Efficiency (Part 3b)**: in a sequential
LAN experiment with strictly positive definite Fisher information matrix `I₀_mat`, a locally
regular estimator sequence `T` achieves the optimal Gaussian limit law
`M = multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)` if and only if it is asymptotically
linear with the efficient influence function:
`r n • (T n ω - ψ θ₀) - (J * I₀_mat⁻¹).toEuclideanLin (Δ n ω) → 0` in `(P n θ₀)`-probability. -/
theorem hajek_efficiency_iff_asymptotic_linearity
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀] [DecidableEq K₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P θ₀ r ψ T M) :
    M = multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose) ↔
      ∀ ε > 0, Tendsto (fun n ↦ (P n θ₀).real
        {ω | ε ≤ ‖r n • (T n ω - ψ θ₀) - (J * I₀_mat⁻¹).toEuclideanLin (Δ n ω)‖})
        atTop (𝓝 0) := by
  obtain ⟨ν, ⟨hν_prob, hconv, hJoint⟩, -⟩ := existsUnique_hajek_convolution hLAN hI₀ hψ_dir hReg
  let _ := hν_prob
  rw [hajek_efficiency_iff_dirac_zero (J * I₀_mat⁻¹ * J.transpose) hconv]
  have hU_dist_raw := hJoint.continuous_comp (g := Prod.snd) continuous_snd
  have hmap_snd :
      ((multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).prod ν).map (Prod.snd ∘ id) =
        ν.map id := by
    rw [Function.comp_id, Measure.map_id]
    exact measurePreserving_snd.map_eq
  have hU_dist : TendstoInDistribution (hajekResidualSeq r ψ θ₀ T J I₀_mat Δ) atTop
      (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun n ↦ P n θ₀) ν := by
    have hpm : (((multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).prod ν).map
        (Prod.snd ∘ id)).toProbabilityMeasure = (ν.map id).toProbabilityMeasure :=
      (Measure.toProbabilityMeasure_inj _ _).mpr hmap_snd
    exact ⟨hU_dist_raw.forall_aemeasurable, aemeasurable_id, hpm ▸ hU_dist_raw.tendsto⟩
  have hU_meas (n : ℕ) : AEMeasurable (hajekResidualSeq r ψ θ₀ T J I₀_mat Δ n) (P n θ₀) :=
    hU_dist.forall_aemeasurable n
  have hdirac_iff : (ν = Measure.dirac 0) ↔
      TendstoInDistribution (hajekResidualSeq r ψ θ₀ T J I₀_mat Δ) atTop
        (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun n ↦ P n θ₀) (Measure.dirac 0) := by
    refine ⟨fun hν0 ↦ hν0 ▸ hU_dist, fun hU_dirac ↦ ?_⟩
    have huniq := tendstoInDistribution_unique (hajekResidualSeq r ψ θ₀ T J I₀_mat Δ)
      hU_dist hU_dirac
    simpa [Measure.map_id] using huniq
  rw [hdirac_iff, tendstoInDistribution_dirac_iff_tendsto_measureReal_dist_ge hU_meas 0]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [dist_zero_right, hajekResidualSeq_apply]

end HajekEfficiency

section NonVacuityWitnesses

/-- Active `[Nontrivial]` 2D Gaussian shift LAN witness on `EuclideanSpace ℝ (Fin 2)` verifying all
hypotheses and conclusions of `ProbabilityTheory.existsUnique_hajek_convolution`,
`ProbabilityTheory.hajek_covMatrix_lower_bound`,
`ProbabilityTheory.hajek_efficiency_iff_dirac_zero`,
and `ProbabilityTheory.hajek_efficiency_iff_asymptotic_linearity` for both an efficient locally
regular estimator (`ν = Measure.dirac 0`) and a strictly inefficient convolved law
(`ν ≠ Measure.dirac 0`). -/
theorem exists_gaussian_shift_lan_efficient_and_inefficient_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
        (hP_prob : ∀ n θ, IsProbabilityMeasure (P n θ))
        (θ₀ : EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ)
        (Δ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (Λ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (T_eff : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (ν_ineff : Measure (EuclideanSpace ℝ (Fin 2))),
        let _ := hP_prob
        let I₀_mat : Matrix (Fin 2) (Fin 2) ℝ := 1
        let M_eff : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 I₀_mat
        θ₀ ≠ 0 ∧ I₀_mat.PosDef ∧
        HasLAN atTop P θ₀ r Δ Λ I₀_mat ∧
        IsLocallyRegularEstimator atTop P θ₀ r id T_eff M_eff ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P n θ₀).real
          {ω | ε ≤ ‖r n • (T_eff n ω - id θ₀) - (1 * I₀_mat⁻¹).toEuclideanLin (Δ n ω)‖})
          atTop (𝓝 0)) ∧
        (TauCeti.covMatrix M_eff -
          1 * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose).PosSemidef ∧
        IsProbabilityMeasure ν_ineff ∧
        ν_ineff ≠ Measure.dirac 0 ∧
        (multivariateGaussian 0 (1 * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose)).conv
          ν_ineff ≠
          multivariateGaussian 0 (1 * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose) := by
  obtain ⟨hnt, P, hP_prob, θ₀, r, Δ, Λ, T_eff, hθ₀_ne, hLAN, -, hReg, -, hTeff_eq⟩ :=
    exists_gaussian_shift_lan_and_regular_estimator_witness
  let _ := hP_prob
  let I₀_mat : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI₀ : I₀_mat.PosDef := Matrix.PosDef.one
  let M_eff : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 I₀_mat
  have hJ_dir (h : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun n ↦ r n • (id (θ₀ + (r n)⁻¹ • h) - id θ₀)) atTop
        (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin h)) := by
    have hpos := hLAN.eventually_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hn
    simp [add_sub_cancel_left, smul_inv_smul₀ hn.ne']
  have hSeff_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) * I₀_mat⁻¹ *
      (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose = I₀_mat := by
    simp [I₀_mat]
  have hMeff_opt : M_eff = multivariateGaussian 0
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose) := by
    rw [hSeff_eq]
  have hlin := (hajek_efficiency_iff_asymptotic_linearity hLAN hI₀ hJ_dir hReg).mp hMeff_opt
  obtain ⟨-, -, -, -, -, hpsd⟩ :=
    hajek_covMatrix_lower_bound hLAN hI₀ hJ_dir hReg IsGaussian.memLp_two_id
  let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have he₀_ne : e₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let ν_ineff : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac e₀
  have hν_prob : IsProbabilityMeasure ν_ineff := Measure.dirac.isProbabilityMeasure
  have hν_ne : ν_ineff ≠ Measure.dirac 0 := by
    intro heq
    have h0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ ({0} : Set _)) heq
    simp [ν_ineff, he₀_ne] at h0
  have hconv_ne :
      (multivariateGaussian 0 (1 * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose)).conv
        ν_ineff ≠
      multivariateGaussian 0 (1 * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose) := by
    intro hM_eq
    exact hν_ne ((hajek_efficiency_iff_dirac_zero
      (1 * I₀_mat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose) rfl).mp hM_eq)
  exact ⟨hnt, P, hP_prob, θ₀, r, Δ, Λ, T_eff, ν_ineff, hθ₀_ne, hI₀, hLAN, hReg, hlin, hpsd,
    hν_prob, hν_ne, hconv_ne⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
