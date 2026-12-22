module

public import PaperLib.Statistics.Bayesian.GibbsPosterior

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Gibbs Posterior Misfit Bounds, Banach Expectation Stability, and Radon Regularity

Fourth-moment Cauchy–Schwarz bounds for finite-dimensional quadratic Gaussian misfit potentials,
Banach-valued Bochner posterior expectation bounds in Hellinger distance, preservation of compact
inner regularity (`Measure.InnerRegularCompactLTTop`) under arbitrary densities and Radon Borel
probability regularity of Gibbs posteriors, local-Lipschitz data-perturbation stability, and
concrete nontrivial witnesses on $(\mathbb{R}, \mathrm{Leb}|_{[0, 1]})$.

## Main declarations

* `MeasureTheory.Measure.innerRegularCompactLTTop_withDensity`: weighting any compact-inner-regular
  measure `π₀` by an arbitrary density `g : X → ℝ≥0∞` preserves `InnerRegularCompactLTTop`.
* `ProbabilityTheory.integrable_mul_sq_quadMisfitPotential_sub`,
  `ProbabilityTheory.integral_mul_sq_quadMisfitPotential_sub_le`: fourth-moment Cauchy–Schwarz
  integrability and bound for `quadMisfitPotential`.
* `ProbabilityTheory.densityHellingerSq_weightedGibbsDensity_abs_pos`,
  `ProbabilityTheory.densityHellingerSq_weightedGibbsDensity_abs_add_one_eq_zero`: concrete
  strictly positive and zero density Hellinger witnesses on $(\mathbb{R}, \mathrm{Leb}|_{[0, 1]})$.
* `ProbabilityTheory.norm_integral_sub_integral_le_mul_hellingerDist`,
  `ProbabilityTheory.norm_integral_sub_integral_le_two_mul_hellingerDist`: Banach-space posterior
  expectation bounds in $L^2(\pi; S) \cap L^2(\pi'; S)$ and under bounded observables.
* `ProbabilityTheory.innerRegularCompactLTTop_weightedGibbsPosterior`,
  `ProbabilityTheory.innerRegularCompactLTTop_gibbsPosterior`,
  `ProbabilityTheory.isProbabilityMeasure_and_regular_gibbsPosterior`: Radon Borel probability
  regularity of Gibbs posteriors on Hausdorff Borel spaces.
* `ProbabilityTheory.gibbsDataStabilityConst`,
  `ProbabilityTheory.measureReal_mul_exp_neg_le_gibbsPartition`,
  `ProbabilityTheory.hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst`,
  `ProbabilityTheory.exists_euclideanSpace_fin_two_gibbsPosterior_witness`: data-perturbation
  Lipschitz Hellinger stability and concrete nontrivial $\mathbb{R}^2$-valued observable witness.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Preservation of compact inner regularity under `Measure.withDensity` -/

namespace MeasureTheory.Measure

/-- Weighting a measure `π₀` that is inner regular on finite-measure measurable sets with respect to
compact sets (`InnerRegularCompactLTTop`) by any density `g : X → ℝ≥0∞` preserves
`InnerRegularCompactLTTop`. -/
instance innerRegularCompactLTTop_withDensity {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {π₀ : Measure X} [π₀.InnerRegularCompactLTTop] (g : X → ℝ≥0∞) :
    (π₀.withDensity g).InnerRegularCompactLTTop := by
  constructor
  rintro U ⟨hU, hU_fin⟩ r hr
  rw [withDensity_apply g hU, lintegral_eq_nnreal] at hr
  simp only [lt_iSup_iff] at hr
  obtain ⟨φ, hφg, hrφ⟩ := hr
  let ψ : SimpleFunc X ℝ≥0∞ := φ.map ((↑) : ℝ≥0 → ℝ≥0∞)
  let A : ℝ≥0∞ → Set X := fun c ↦ U ∩ ψ ⁻¹' {c}
  have hA_meas : ∀ c, MeasurableSet (A c) := fun c ↦ hU.inter (ψ.measurableSet_preimage {c})
  have hψ_fin : ψ.lintegral (π₀.restrict U) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ hU_fin.lt_top)
    rw [withDensity_apply g hU, ← SimpleFunc.lintegral_eq_lintegral]
    exact lintegral_mono fun x ↦ hφg x
  let ι := {c : ℝ≥0∞ // c ∈ ψ.range}
  let ν : Measure X := ∑ c : ι, c.val • π₀.restrict (A c.val)
  have hν_apply : ∀ S : Set X, S ⊆ U → ν S = ψ.lintegral (π₀.restrict S) := fun S hSU ↦ by
    simp only [ν, sum_apply, smul_apply, smul_eq_mul, SimpleFunc.lintegral]
    rw [← Finset.sum_coe_sort ψ.range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Measure.restrict_apply' (hA_meas c.val),
      Measure.restrict_apply (ψ.measurableSet_preimage {c.val})]
    congr 2; ext x; simp only [A, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hxS, _, hψx⟩ ↦ ⟨hψx, hxS⟩, fun ⟨hψx, hxS⟩ ↦ ⟨hxS, hSU hxS, hψx⟩⟩
  have h_ir : ∀ c : ι, (c.val • π₀.restrict (A c.val)).InnerRegular := fun c ↦ by
    rcases eq_or_ne c.val 0 with hc0 | hc0
    · rw [hc0, zero_smul]; infer_instance
    · have hfin : π₀ (A c.val) ≠ ∞ := fun htop ↦ hψ_fin <| by
        rw [← hν_apply U Subset.rfl]; simp only [ν, sum_apply]
        refine eq_top_iff.mpr <| le_trans ?_
          (Finset.single_le_sum (f := fun i : ι ↦ (i.val • π₀.restrict (A i.val)) U)
            (fun _ _ ↦ zero_le) (Finset.mem_univ c))
        have hUA : U ∩ A c.val = A c.val := inter_eq_self_of_subset_right inter_subset_left
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (hA_meas c.val), hUA, htop,
          ENNReal.mul_top hc0]
      have : IsFiniteMeasure (π₀.restrict (A c.val)) := ⟨by simp [hfin.lt_top]⟩
      infer_instance
  rw [← hν_apply U Subset.rfl] at hrφ
  obtain ⟨K, hKU, hK_comp, hrK⟩ := hU.exists_lt_isCompact hrφ
  refine ⟨K, hKU, hK_comp, hrK.trans_le ?_⟩
  rw [hν_apply K hKU, ← SimpleFunc.lintegral_eq_lintegral]
  exact (lintegral_mono (μ := π₀.restrict K) fun x ↦ hφg x).trans (withDensity_apply_le g K)

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Quadratic misfit fourth-moment bounds and Hellinger witnesses -/

section MisfitAndWitnesses

private lemma quadMisfit_bound_aux {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {ψ₀ : Measure Θ} {A β : Θ → ℝ} {y : ι → ℝ} {G Ghat : Θ → ι → ℝ}
    (hA_nn : 0 ≤ᵐ[ψ₀] A) (hA_meas : AEStronglyMeasurable A ψ₀)
    (hβ_meas : AEStronglyMeasurable β ψ₀)
    (hG_meas : ∀ j, AEStronglyMeasurable (fun θ ↦ G θ j) ψ₀)
    (hGhat_meas : ∀ j, AEStronglyMeasurable (fun θ ↦ Ghat θ j) ψ₀)
    (h_mom1 : ∀ j, Integrable (fun θ ↦ A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4) ψ₀)
    (h_mom2 : ∀ j, Integrable (fun θ ↦ A θ * (Ghat θ j - G θ j) ^ 4) ψ₀) :
    Integrable (fun θ ↦ A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2)
        ψ₀ ∧
      ∫ θ, A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2 ∂ψ₀ ≤
        (Fintype.card ι : ℝ) * ∑ j,
          √(∫ θ, A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4 ∂ψ₀) *
            √(∫ θ, A θ * (Ghat θ j - G θ j) ^ 4 ∂ψ₀) := by
  let u : ι → Θ → ℝ := fun j θ ↦ √(A θ) * β θ ^ 2 * (2 * y j - G θ j - Ghat θ j) ^ 2
  let v : ι → Θ → ℝ := fun j θ ↦ √(A θ) * (Ghat θ j - G θ j) ^ 2
  have hu_meas : ∀ j, AEStronglyMeasurable (u j) ψ₀ := fun j ↦
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hA_meas).mul (hβ_meas.pow 2)).mul
      (((aestronglyMeasurable_const.sub (hG_meas j)).sub (hGhat_meas j)).pow 2)
  have hv_meas : ∀ j, AEStronglyMeasurable (v j) ψ₀ := fun j ↦
    (Real.continuous_sqrt.comp_aestronglyMeasurable hA_meas).mul
      (((hGhat_meas j).sub (hG_meas j)).pow 2)
  have hu2_eq : ∀ j, (fun θ ↦ u j θ ^ 2) =ᵐ[ψ₀]
      fun θ ↦ A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4 :=
    fun j ↦ hA_nn.mono fun θ (hθ : 0 ≤ A θ) ↦ by
      dsimp [u]; rw [mul_pow, mul_pow, Real.sq_sqrt hθ]; ring
  have hv2_eq : ∀ j, (fun θ ↦ v j θ ^ 2) =ᵐ[ψ₀] fun θ ↦ A θ * (Ghat θ j - G θ j) ^ 4 :=
    fun j ↦ hA_nn.mono fun θ (hθ : 0 ≤ A θ) ↦ by dsimp [v]; rw [mul_pow, Real.sq_sqrt hθ]; ring
  have hu2_int : ∀ j, Integrable (fun θ ↦ u j θ ^ 2) ψ₀ := fun j ↦ (h_mom1 j).congr (hu2_eq j).symm
  have hv2_int : ∀ j, Integrable (fun θ ↦ v j θ ^ 2) ψ₀ := fun j ↦ (h_mom2 j).congr (hv2_eq j).symm
  have hu_l2 : ∀ j, MemLp (u j) 2 ψ₀ :=
    fun j ↦ (memLp_two_iff_integrable_sq (hu_meas j)).mpr (hu2_int j)
  have hv_l2 : ∀ j, MemLp (v j) 2 ψ₀ :=
    fun j ↦ (memLp_two_iff_integrable_sq (hv_meas j)).mpr (hv2_int j)
  have huv_int : ∀ j, Integrable (fun θ ↦ u j θ * v j θ) ψ₀ :=
    fun j ↦ (hu_l2 j).integrable_mul (hv_l2 j)
  have hsum_int : Integrable (fun θ ↦ (Fintype.card ι : ℝ) * ∑ j, u j θ * v j θ) ψ₀ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ huv_int j).const_mul _
  have h_pt : ∀ᵐ θ ∂ψ₀,
      A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ j, u j θ * v j θ := by
    filter_upwards [hA_nn] with θ (hAθ : 0 ≤ A θ)
    rw [quadMisfitPotential_apply, quadMisfitPotential_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
      (fun j : ι ↦ β θ * (2 * y j - G θ j - Ghat θ j) * (Ghat θ j - G θ j))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h_cs
    have h1 : ∀ j : ι, β θ * ((y j - G θ j) ^ 2 - (y j - Ghat θ j) ^ 2) =
        β θ * (2 * y j - G θ j - Ghat θ j) * (Ghat θ j - G θ j) := fun _ ↦ by ring
    simp_rw [h1]; refine (mul_le_mul_of_nonneg_left h_cs hAθ).trans_eq ?_
    rw [← mul_assoc, mul_comm (A θ), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u, v]
    calc A θ * (β θ * (2 * y j - G θ j - Ghat θ j) * (Ghat θ j - G θ j)) ^ 2
        = (√(A θ) * √(A θ)) * (β θ ^ 2 * (2 * y j - G θ j - Ghat θ j) ^ 2 *
            (Ghat θ j - G θ j) ^ 2) := by rw [Real.mul_self_sqrt hAθ]; ring
      _ = √(A θ) * β θ ^ 2 * (2 * y j - G θ j - Ghat θ j) ^ 2 *
            (√(A θ) * (Ghat θ j - G θ j) ^ 2) := by ring
  have hLHS_meas : AEStronglyMeasurable
      (fun θ ↦ A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2) ψ₀ := by
    simp_rw [quadMisfitPotential_apply]
    exact hA_meas.mul (((hβ_meas.mul (Finset.univ.aestronglyMeasurable_fun_sum fun j _ ↦
        (aestronglyMeasurable_const.sub (hG_meas j)).pow 2)).sub
      (hβ_meas.mul (Finset.univ.aestronglyMeasurable_fun_sum fun j _ ↦
        (aestronglyMeasurable_const.sub (hGhat_meas j)).pow 2))).pow 2)
  have hLHS_int : Integrable
      (fun θ ↦ A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2) ψ₀ := by
    refine hsum_int.mono' hLHS_meas ?_
    filter_upwards [hA_nn, h_pt] with θ (hAθ : 0 ≤ A θ) hθ
    rwa [Real.norm_of_nonneg (mul_nonneg hAθ (sq_nonneg _))]
  refine ⟨hLHS_int, ?_⟩
  calc ∫ θ, A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2 ∂ψ₀
      ≤ ∫ θ, (Fintype.card ι : ℝ) * ∑ j, u j θ * v j θ ∂ψ₀ :=
        integral_mono_ae hLHS_int hsum_int h_pt
    _ = (Fintype.card ι : ℝ) * ∑ j, ∫ θ, u j θ * v j θ ∂ψ₀ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ huv_int j]
    _ ≤ (Fintype.card ι : ℝ) * ∑ j, √(∫ θ, u j θ ^ 2 ∂ψ₀) * √(∫ θ, v j θ ^ 2 ∂ψ₀) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
        have h := Real.sqrt_le_sqrt
          (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hu_l2 j) (hv_l2 j))
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
        exact (le_abs_self _).trans h
    _ = (Fintype.card ι : ℝ) * ∑ j,
          √(∫ θ, A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4 ∂ψ₀) *
            √(∫ θ, A θ * (Ghat θ j - G θ j) ^ 4 ∂ψ₀) := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_congr_ae (hu2_eq j), integral_congr_ae (hv2_eq j)]

/-- Under fourth-moment weighted integrability across a finite observation index set `ι`, the
`A`-weighted squared difference of quadratic misfit potentials is integrable. -/
theorem integrable_mul_sq_quadMisfitPotential_sub {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {ψ₀ : Measure Θ} {A β : Θ → ℝ} {y : ι → ℝ} {G Ghat : Θ → ι → ℝ}
    (hA_nn : 0 ≤ᵐ[ψ₀] A) (hA_meas : AEStronglyMeasurable A ψ₀)
    (hβ_meas : AEStronglyMeasurable β ψ₀)
    (hG_meas : ∀ j, AEStronglyMeasurable (fun θ ↦ G θ j) ψ₀)
    (hGhat_meas : ∀ j, AEStronglyMeasurable (fun θ ↦ Ghat θ j) ψ₀)
    (h_mom1 : ∀ j, Integrable (fun θ ↦ A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4) ψ₀)
    (h_mom2 : ∀ j, Integrable (fun θ ↦ A θ * (Ghat θ j - G θ j) ^ 4) ψ₀) :
    Integrable (fun θ ↦ A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2)
      ψ₀ :=
  (quadMisfit_bound_aux hA_nn hA_meas hβ_meas hG_meas hGhat_meas h_mom1 h_mom2).1

/-- **Fourth-moment Cauchy–Schwarz bound for quadratic Gaussian misfit potentials**: bounds
`∫ θ, A θ * (Φ_{β, y, G} θ - Φ_{β, y, Ghat} θ) ^ 2 ∂ψ₀` by
`|ι| * ∑ j, √(∫ A β^4 (2 y_j - G_j - Ghat_j)^4) * √(∫ A (Ghat_j - G_j)^4)`. -/
theorem integral_mul_sq_quadMisfitPotential_sub_le {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {ψ₀ : Measure Θ} {A β : Θ → ℝ} {y : ι → ℝ} {G Ghat : Θ → ι → ℝ}
    (hA_nn : 0 ≤ᵐ[ψ₀] A) (hA_meas : AEStronglyMeasurable A ψ₀)
    (hβ_meas : AEStronglyMeasurable β ψ₀)
    (hG_meas : ∀ j, AEStronglyMeasurable (fun θ ↦ G θ j) ψ₀)
    (hGhat_meas : ∀ j, AEStronglyMeasurable (fun θ ↦ Ghat θ j) ψ₀)
    (h_mom1 : ∀ j, Integrable (fun θ ↦ A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4) ψ₀)
    (h_mom2 : ∀ j, Integrable (fun θ ↦ A θ * (Ghat θ j - G θ j) ^ 4) ψ₀) :
    ∫ θ, A θ * (quadMisfitPotential β y G θ - quadMisfitPotential β y Ghat θ) ^ 2 ∂ψ₀ ≤
      (Fintype.card ι : ℝ) * ∑ j,
        √(∫ θ, A θ * β θ ^ 4 * (2 * y j - G θ j - Ghat θ j) ^ 4 ∂ψ₀) *
          √(∫ θ, A θ * (Ghat θ j - G θ j) ^ 4 ∂ψ₀) :=
  (quadMisfit_bound_aux hA_nn hA_meas hβ_meas hG_meas hGhat_meas h_mom1 h_mom2).2

/-- Concrete nontrivial strictly positive witness: on `(ℝ, Leb|_{[0, 1]})` with prefactor
`A(θ) = 1 + θ ^ 2`, the weighted Gibbs posteriors for `Φ(θ) = |θ|` and `Φhat(θ) = 2 * |θ|` have
strictly positive density Hellinger discrepancy. -/
theorem densityHellingerSq_weightedGibbsDensity_abs_pos :
    let ψ₀ := (volume : Measure ℝ).restrict (Icc 0 1)
    let A : ℝ → ℝ := fun θ ↦ 1 + θ ^ 2
    0 < densityHellingerSq ψ₀
      (weightedGibbsDensity ψ₀ A (fun θ ↦ |θ|))
      (weightedGibbsDensity ψ₀ A (fun θ ↦ 2 * |θ|)) := by
  intro ψ₀ A
  have : NeZero ψ₀ := ⟨by simp [ψ₀, Real.volume_Icc]⟩
  have hL₁ : Integrable (weightedGibbsLikelihood A (fun θ ↦ |θ|)) ψ₀ :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hL₂ : Integrable (weightedGibbsLikelihood A (fun θ ↦ 2 * |θ|)) ψ₀ :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hZ₁ := weightedGibbsPartition_pos (ae_of_all _ fun θ ↦ by dsimp [A]; positivity) hL₁
  have hZ₂ := weightedGibbsPartition_pos (ae_of_all _ fun θ ↦ by dsimp [A]; positivity) hL₂
  by_contra h_not_pos
  have h_zero := le_antisymm (not_lt.mp h_not_pos) (densityHellingerSq_nonneg ψ₀
    (weightedGibbsDensity ψ₀ A (fun θ ↦ |θ|)) (weightedGibbsDensity ψ₀ A (fun θ ↦ 2 * |θ|)))
  rw [densityHellingerSq_weightedGibbsDensity_eq (ae_of_all _ fun θ ↦ by dsimp [A]; positivity)
    hZ₁ hZ₂] at h_zero
  set g : ℝ → ℝ := fun θ ↦
    (√(weightedGibbsPartition ψ₀ A (fun θ ↦ 2 * |θ|) /
      weightedGibbsPartition ψ₀ A (fun θ ↦ |θ|)) *
      Real.exp ((2 * |θ| - |θ|) / 2) - 1) ^ 2 *
      weightedGibbsDensity ψ₀ A (fun θ ↦ 2 * |θ|) θ
  have hg_cont : Continuous g := by fun_prop
  have hg_nn : ∀ θ, 0 ≤ g θ := fun θ ↦ by
    dsimp [g]; rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hZ₂.le)
      (mul_nonneg (by dsimp [A]; positivity) (Real.exp_nonneg _)))
  have hg_ae : g =ᵐ[ψ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn)
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)).mp (by linarith)
  have hg_eqOn := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hg_ae hg_cont.continuousOn
    continuousOn_const
  have hf₂_pos : ∀ θ, 0 < weightedGibbsDensity ψ₀ A (fun θ ↦ 2 * |θ|) θ := fun θ ↦ by
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
    exact mul_pos (inv_pos.mpr hZ₂) (mul_pos (by dsimp [A]; positivity) (Real.exp_pos _))
  have h0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hg_eqOn ⟨le_rfl, zero_le_one⟩)).resolve_right (hf₂_pos 0).ne')
  simp only [abs_zero, mul_zero, sub_zero, zero_div, Real.exp_zero, mul_one] at h0
  have h1 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hg_eqOn ⟨zero_le_one, le_rfl⟩)).resolve_right (hf₂_pos 1).ne')
  rw [sub_eq_zero.mp h0, one_mul, abs_one, show (2 * (1 : ℝ) - 1) / 2 = 1 / 2 by ring] at h1
  linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 1 / 2)]

/-- Concrete zero-discrepancy witness: shifting `Φ(θ) = |θ|` by `+ 1` on `(ℝ, Leb|_{[0, 1]})` with
`A(θ) = 1 + θ ^ 2` produces zero density Hellinger discrepancy. -/
theorem densityHellingerSq_weightedGibbsDensity_abs_add_one_eq_zero :
    let ψ₀ := (volume : Measure ℝ).restrict (Icc 0 1)
    let A : ℝ → ℝ := fun θ ↦ 1 + θ ^ 2
    densityHellingerSq ψ₀
      (weightedGibbsDensity ψ₀ A (fun θ ↦ |θ|))
      (weightedGibbsDensity ψ₀ A (fun θ ↦ |θ| + 1)) = 0 := by
  dsimp only; rw [weightedGibbsDensity_add_const, densityHellingerSq_self]

end MisfitAndWitnesses

/-! ### Banach expectation bounds, Radon regularity, and data-perturbation stability -/

section BanachExpectationAndDataStability

/-- Local-Lipschitz data-perturbation stability prefactor
$K_{\pi_0}(B, M_0) = \frac{e^{M_0 / 2}}{2\sqrt{\pi_0(B)}} + \frac{e^{M_0}}{\pi_0(B)}$. -/
noncomputable def gibbsDataStabilityConst {Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) (B : Set Θ) (M₀ : ℝ) : ℝ :=
  Real.exp (M₀ / 2) / (2 * √(π₀.real B)) + Real.exp M₀ / π₀.real B

/-- Unfolding equation for `ProbabilityTheory.gibbsDataStabilityConst`. -/
theorem gibbsDataStabilityConst_def {Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) (B : Set Θ) (M₀ : ℝ) :
    gibbsDataStabilityConst π₀ B M₀ =
      Real.exp (M₀ / 2) / (2 * √(π₀.real B)) + Real.exp M₀ / π₀.real B := by rfl

/-- Nonnegativity of `ProbabilityTheory.gibbsDataStabilityConst`. -/
theorem gibbsDataStabilityConst_nonneg {Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) (B : Set Θ) (M₀ : ℝ) :
    0 ≤ gibbsDataStabilityConst π₀ B M₀ := by rw [gibbsDataStabilityConst_def]; positivity

/-- Strict positivity of `ProbabilityTheory.gibbsDataStabilityConst` whenever
$\pi_0(B) > 0$. -/
theorem gibbsDataStabilityConst_pos {Θ : Type*} [MeasurableSpace Θ]
    {π₀ : Measure Θ} {B : Set Θ} (hB : 0 < π₀.real B) (M₀ : ℝ) :
    0 < gibbsDataStabilityConst π₀ B M₀ := by rw [gibbsDataStabilityConst_def]; positivity

private lemma rnDeriv_memLp_two_props {X S : Type*} [MeasurableSpace X]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {μ ν₀ : Measure X} [IsFiniteMeasure μ] [SigmaFinite ν₀]
    (hμν : μ ≪ ν₀) {f : X → S} (hf : MemLp f 2 μ) :
    Integrable (fun u ↦ (μ.rnDeriv ν₀ u).toReal • f u) ν₀ ∧
      Integrable (fun u ↦ (μ.rnDeriv ν₀ u).toReal * ‖f u‖ ^ 2) ν₀ ∧
      ∫ u, f u ∂μ = ∫ u, (μ.rnDeriv ν₀ u).toReal • f u ∂ν₀ ∧
      ∫ u, ‖f u‖ ^ 2 ∂μ = ∫ u, (μ.rnDeriv ν₀ u).toReal * ‖f u‖ ^ 2 ∂ν₀ := by
  have hμ_wd : μ = ν₀.withDensity (fun u ↦ ((μ.rnDeriv ν₀ u).toNNReal : ℝ≥0∞)) := by
    rw [withDensity_congr_ae (coe_toNNReal_ae_eq (μ.rnDeriv_lt_top ν₀)),
      Measure.withDensity_rnDeriv_eq μ ν₀ hμν]
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hf2_int : Integrable (fun u ↦ ‖f u‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hμ_wd] at hf_int
    exact (integrable_withDensity_iff_integrable_smul
      (μ.measurable_rnDeriv ν₀).ennreal_toNNReal).mp hf_int
  · rw [hμ_wd] at hf2_int
    exact (integrable_withDensity_iff_integrable_smul
      (μ.measurable_rnDeriv ν₀).ennreal_toNNReal).mp hf2_int
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν₀ hμν]
    exact integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv ν₀)
      (μ.rnDeriv_lt_top ν₀) f
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν₀ hμν]
    exact integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv ν₀)
      (μ.rnDeriv_lt_top ν₀) (fun u ↦ ‖f u‖ ^ 2)

/-- **Banach-valued posterior expectation bound**: for any real normed space `S`, finite measures
`π` and `π'` on `X`, and Bochner square-integrable observable $f \in L^2(\pi; S) \cap L^2(\pi'; S)$,
`‖∫ u, f u ∂π - ∫ u, f u ∂π'‖ ≤ √(2 * ∫ ‖f‖^2 ∂π + 2 * ∫ ‖f‖^2 ∂π') * hellingerDist π π'`. -/
theorem norm_integral_sub_integral_le_mul_hellingerDist
    {X S : Type*} [MeasurableSpace X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {π π' : Measure X} [IsFiniteMeasure π] [IsFiniteMeasure π']
    {f : X → S} (hf : MemLp f 2 π) (hf' : MemLp f 2 π') :
    ‖∫ u, f u ∂π - ∫ u, f u ∂π'‖ ≤
      √(2 * ∫ u, ‖f u‖ ^ 2 ∂π + 2 * ∫ u, ‖f u‖ ^ 2 ∂π') * hellingerDist π π' := by
  by_cases hS : CompleteSpace S; swap
  · simp only [integral_of_not_completeSpace hS, sub_zero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (hellingerDist_nonneg _ _)
  set ν₀ := π + π'
  obtain ⟨hrπ_f, hrπ_f2, hint_π, hint_f2_π⟩ :=
    rnDeriv_memLp_two_props (Measure.AbsolutelyContinuous.rfl.add_right π') hf
  obtain ⟨hrπ'_f, hrπ'_f2, hint_π', hint_f2_π'⟩ :=
    rnDeriv_memLp_two_props (Measure.AbsolutelyContinuous.rfl.add_right' π) hf'
  set g₁ : X → ℝ := fun u ↦ (√((π.rnDeriv ν₀ u).toReal) + √((π'.rnDeriv ν₀ u).toReal)) * ‖f u‖
  set g₂ : X → ℝ := fun u ↦ √((π.rnDeriv ν₀ u).toReal) - √((π'.rnDeriv ν₀ u).toReal)
  have hg₁_meas : AEStronglyMeasurable g₁ ν₀ :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul
      (hf.aestronglyMeasurable.add_measure hf'.aestronglyMeasurable).norm
  have hg₂_meas : AEStronglyMeasurable g₂ ν₀ := Measurable.aestronglyMeasurable (by fun_prop)
  have hg₁_bound : ∀ u, g₁ u ^ 2 ≤
      2 * ((π.rnDeriv ν₀ u).toReal * ‖f u‖ ^ 2) + 2 * ((π'.rnDeriv ν₀ u).toReal * ‖f u‖ ^ 2) := by
    intro u; dsimp [g₁]; rw [mul_pow]
    have hsub : 0 ≤ (√((π.rnDeriv ν₀ u).toReal) - √((π'.rnDeriv ν₀ u).toReal)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at hsub
    have hsq : (√((π.rnDeriv ν₀ u).toReal) + √((π'.rnDeriv ν₀ u).toReal)) ^ 2 ≤
        2 * (π.rnDeriv ν₀ u).toReal + 2 * (π'.rnDeriv ν₀ u).toReal := by
      rw [add_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]; linarith
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
  have hg₁_dom : Integrable (fun u ↦ 2 * ((π.rnDeriv ν₀ u).toReal * ‖f u‖ ^ 2) +
      2 * ((π'.rnDeriv ν₀ u).toReal * ‖f u‖ ^ 2)) ν₀ :=
    (hrπ_f2.const_mul 2).add (hrπ'_f2.const_mul 2)
  have hg₁_int : Integrable (fun u ↦ g₁ u ^ 2) ν₀ := by
    refine hg₁_dom.mono' (hg₁_meas.pow 2) ?_
    filter_upwards with u; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg₁_bound u
  have hrn_sum : Integrable (fun u ↦ (π.rnDeriv ν₀ u).toReal + (π'.rnDeriv ν₀ u).toReal) ν₀ :=
    (Measure.integrable_toReal_rnDeriv (μ := π)).add (Measure.integrable_toReal_rnDeriv (μ := π'))
  have hg₂_int : Integrable (fun u ↦ g₂ u ^ 2) ν₀ := by
    refine hrn_sum.mono' (hg₂_meas.pow 2) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [g₂]; rw [sub_sq,
      Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    linarith [mul_nonneg (Real.sqrt_nonneg (π.rnDeriv ν₀ u).toReal)
      (Real.sqrt_nonneg (π'.rnDeriv ν₀ u).toReal)]
  have hg₁_int_le : ∫ u, g₁ u ^ 2 ∂ν₀ ≤ 2 * ∫ u, ‖f u‖ ^ 2 ∂π + 2 * ∫ u, ‖f u‖ ^ 2 ∂π' := by
    have h1 := integral_mono hg₁_int hg₁_dom hg₁_bound
    rwa [integral_add (hrπ_f2.const_mul 2) (hrπ'_f2.const_mul 2), integral_const_mul,
      integral_const_mul, ← hint_f2_π, ← hint_f2_π'] at h1
  have hnorm_eq : ∀ u,
      ‖(π.rnDeriv ν₀ u).toReal • f u - (π'.rnDeriv ν₀ u).toReal • f u‖ = |g₁ u * g₂ u| := fun u ↦ by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, show (π.rnDeriv ν₀ u).toReal -
        (π'.rnDeriv ν₀ u).toReal = (√((π.rnDeriv ν₀ u).toReal) + √((π'.rnDeriv ν₀ u).toReal)) *
          g₂ u by
      dsimp [g₂]; nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := π.rnDeriv ν₀ u)),
        Real.sq_sqrt (ENNReal.toReal_nonneg (a := π'.rnDeriv ν₀ u))],
      abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    dsimp [g₁]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (norm_nonneg _))]; ring
  calc ‖∫ u, f u ∂π - ∫ u, f u ∂π'‖
      = ‖∫ u, (π.rnDeriv ν₀ u).toReal • f u - (π'.rnDeriv ν₀ u).toReal • f u ∂ν₀‖ := by
          rw [hint_π, hint_π', integral_sub hrπ_f hrπ'_f]
    _ ≤ ∫ u, |g₁ u * g₂ u| ∂ν₀ :=
          (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ hnorm_eq))
    _ ≤ √(∫ u, g₁ u ^ 2 ∂ν₀) * √(∫ u, g₂ u ^ 2 ∂ν₀) := by
          have h := Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
            ((memLp_two_iff_integrable_sq hg₁_meas).mpr hg₁_int).norm
            ((memLp_two_iff_integrable_sq hg₂_meas).mpr hg₂_int).norm)
          rw [Real.sqrt_sq (integral_nonneg fun _ ↦ by positivity),
            Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
          simpa only [Real.norm_eq_abs, ← abs_mul, sq_abs] using h
    _ ≤ √(2 * ∫ u, ‖f u‖ ^ 2 ∂π + 2 * ∫ u, ‖f u‖ ^ 2 ∂π') * hellingerDist π π' := by
          rw [hellingerDist_def, hellingerSq_def]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg₁_int_le) (Real.sqrt_nonneg _)

/-- **Bounded-observable Banach posterior expectation bound**: for probability measures `π` and
`π'` and an observable `f : X → S` bounded in norm by `M`,
`‖∫ u, f u ∂π - ∫ u, f u ∂π'‖ ≤ 2 * M * hellingerDist π π'`. -/
theorem norm_integral_sub_integral_le_two_mul_hellingerDist
    {X S : Type*} [MeasurableSpace X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {π π' : Measure X} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    {f : X → S} {M : ℝ} (hf : AEStronglyMeasurable f π) (hf' : AEStronglyMeasurable f π')
    (hM : ∀ u, ‖f u‖ ≤ M) :
    ‖∫ u, f u ∂π - ∫ u, f u ∂π'‖ ≤ 2 * M * hellingerDist π π' := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure π
  have hM_nn : 0 ≤ M := (norm_nonneg (f u₀)).trans (hM u₀)
  have hf_l2 : MemLp f 2 π := MemLp.of_bound hf M (ae_of_all _ hM)
  have hf'_l2 : MemLp f 2 π' := MemLp.of_bound hf' M (ae_of_all _ hM)
  have hb_π : ∫ u, ‖f u‖ ^ 2 ∂π ≤ M ^ 2 :=
    (integral_mono (hf_l2.integrable_norm_pow (by norm_num)) (integrable_const _)
      fun u ↦ pow_le_pow_left₀ (norm_nonneg _) (hM u) 2).trans_eq (by simp)
  have hb_π' : ∫ u, ‖f u‖ ^ 2 ∂π' ≤ M ^ 2 :=
    (integral_mono (hf'_l2.integrable_norm_pow (by norm_num)) (integrable_const _)
      fun u ↦ pow_le_pow_left₀ (norm_nonneg _) (hM u) 2).trans_eq (by simp)
  exact (norm_integral_sub_integral_le_mul_hellingerDist hf_l2 hf'_l2).trans
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith :
      2 * ∫ u, ‖f u‖ ^ 2 ∂π + 2 * ∫ u, ‖f u‖ ^ 2 ∂π' ≤ (2 * M) ^ 2))
      (hellingerDist_nonneg _ _)).trans_eq (by rw [Real.sqrt_sq (by positivity)]))

/-- Weighted Gibbs posteriors inherit `Measure.InnerRegularCompactLTTop` from `π₀`. -/
theorem innerRegularCompactLTTop_weightedGibbsPosterior
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (π₀ : Measure X) [π₀.InnerRegularCompactLTTop] (A Φ : X → ℝ) :
    (weightedGibbsPosterior π₀ A Φ).InnerRegularCompactLTTop := by
  rw [weightedGibbsPosterior_def]; infer_instance

/-- Unweighted Gibbs posteriors inherit `Measure.InnerRegularCompactLTTop` from `π₀`. -/
theorem innerRegularCompactLTTop_gibbsPosterior
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (π₀ : Measure X) [π₀.InnerRegularCompactLTTop] (Φ : X → ℝ) :
    (gibbsPosterior π₀ Φ).InnerRegularCompactLTTop := by
  rw [gibbsPosterior_def]; exact innerRegularCompactLTTop_weightedGibbsPosterior π₀ _ Φ

/-- **Radon Borel probability regularity of Gibbs posteriors**: on a Hausdorff Borel space `X` with
nonzero compact-inner-regular reference measure `π₀`, if `Φ` is `π₀`-almost everywhere strongly
measurable with `Φ ≥ M₁` `π₀`-almost everywhere and `exp (-M₁) ∈ L^1(π₀)`, then
`gibbsPosterior π₀ Φ` is a Radon regular Borel probability measure (`IsProbabilityMeasure`,
`InnerRegular`, and `Regular`). -/
theorem isProbabilityMeasure_and_regular_gibbsPosterior
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {π₀ : Measure X} [NeZero π₀] [π₀.InnerRegularCompactLTTop]
    {Φ : X → ℝ} {M₁ : ℝ}
    (hΦ_meas : AEStronglyMeasurable Φ π₀) (hΦ_bdd : ∀ᵐ u ∂π₀, M₁ ≤ Φ u)
    (hM₁_int : Integrable (fun _ : X ↦ Real.exp (-M₁)) π₀) :
    IsProbabilityMeasure (gibbsPosterior π₀ Φ) ∧
      (gibbsPosterior π₀ Φ).InnerRegular ∧
      (gibbsPosterior π₀ Φ).Regular := by
  have h1_int : Integrable (fun _ : X ↦ (1 : ℝ)) π₀ := by
    rw [show (fun _ : X ↦ (1 : ℝ)) = fun _ ↦ Real.exp M₁ * Real.exp (-M₁) from
      funext fun _ ↦ by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    exact hM₁_int.const_mul (Real.exp M₁)
  have hprob : IsProbabilityMeasure (gibbsPosterior π₀ Φ) := by
    rw [gibbsPosterior_def]
    exact isProbabilityMeasure_weightedGibbsPosterior (ae_of_all _ fun _ ↦ zero_lt_one)
      (integrable_weightedGibbsLikelihood h1_int hΦ_meas hΦ_bdd)
  have : (gibbsPosterior π₀ Φ).InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_gibbsPosterior π₀ Φ
  exact ⟨hprob, inferInstance, inferInstance⟩

/-- **Partition lower bound on a bounded-potential set**: if `exp (-Φ)` is integrable against `π₀`
and `Φ u ≤ M₀` on a measurable set `B`, then `π₀.real B * Real.exp (-M₀) ≤ gibbsPartition π₀ Φ`. -/
theorem measureReal_mul_exp_neg_le_gibbsPartition
    {X : Type*} [MeasurableSpace X] {π₀ : Measure X} {Φ : X → ℝ} {B : Set X} {M₀ : ℝ}
    (h_int : Integrable (fun u ↦ Real.exp (-Φ u)) π₀) (hB : MeasurableSet B)
    (hΦ_le : ∀ u ∈ B, Φ u ≤ M₀) :
    π₀.real B * Real.exp (-M₀) ≤ gibbsPartition π₀ Φ := by
  have h_const_int : IntegrableOn (fun _ ↦ Real.exp (-M₀)) B π₀ := by
    refine h_int.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hB] with u hu
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (hΦ_le u hu))
  calc π₀.real B * Real.exp (-M₀)
      = ∫ _ in B, Real.exp (-M₀) ∂π₀ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ u in B, Real.exp (-Φ u) ∂π₀ :=
        setIntegral_mono_on h_const_int h_int.integrableOn hB
          fun u hu ↦ Real.exp_le_exp.mpr (neg_le_neg (hΦ_le u hu))
    _ ≤ ∫ u, Real.exp (-Φ u) ∂π₀ :=
        setIntegral_le_integral h_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    _ = gibbsPartition π₀ Φ := (gibbsPartition_eq_integral π₀ Φ).symm

/-- **Data-perturbation Hellinger stability of Gibbs posteriors**: under a probability prior `π₀`,
nonnegative measurable potentials `Φy, Φy'`, a positive-mass set `B` on which `Φy ≤ M₀`, and
pointwise local-Lipschitz potential bound `|Φy u - Φy' u| ≤ M₂ u * dY` with
`S := ∫ u, M₂ u ^ 2 ∂π₀`, the posterior Hellinger distance satisfies
`d_H(μ_{Φy}, μ_{Φy'}) ≤ K_{π₀}(B, M₀) * √S * dY ≤ K_{π₀}(B, M₀) * max 1 S * dY` (and equals
`K_{π₀}(B, M₀) * S * dY` when `1 ≤ S`). -/
theorem hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst
    {X : Type*} [MeasurableSpace X] {π₀ : Measure X} [IsProbabilityMeasure π₀]
    {Φy Φy' M₂ : X → ℝ} {B : Set X} {M₀ dY : ℝ}
    (hB : MeasurableSet B) (hB_pos : 0 < π₀.real B)
    (hΦy_meas : AEStronglyMeasurable Φy π₀) (hΦy'_meas : AEStronglyMeasurable Φy' π₀)
    (hΦy_nn : 0 ≤ᵐ[π₀] Φy) (hΦy'_nn : 0 ≤ᵐ[π₀] Φy')
    (hΦy_bdd : ∀ u ∈ B, Φy u ≤ M₀) (hdY : 0 ≤ dY)
    (hM₂_int : Integrable (fun u ↦ M₂ u ^ 2) π₀)
    (h_lip : ∀ᵐ u ∂π₀, |Φy u - Φy' u| ≤ M₂ u * dY) :
    let S := ∫ u, M₂ u ^ 2 ∂π₀
    hellingerDist (gibbsPosterior π₀ Φy) (gibbsPosterior π₀ Φy') ≤
        gibbsDataStabilityConst π₀ B M₀ * √S * dY ∧
      gibbsDataStabilityConst π₀ B M₀ * √S * dY ≤
        gibbsDataStabilityConst π₀ B M₀ * max 1 S * dY ∧
      (1 ≤ S → gibbsDataStabilityConst π₀ B M₀ * max 1 S * dY =
        gibbsDataStabilityConst π₀ B M₀ * S * dY) := by
  intro S
  have hS_nn : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  have hK_nn : 0 ≤ gibbsDataStabilityConst π₀ B M₀ := gibbsDataStabilityConst_nonneg π₀ B M₀
  have h_sqrt_S_le : √S ≤ max 1 S := by
    rcases le_total S 1 with hS1 | h1S
    · exact (Real.sqrt_le_one.mpr hS1).trans (le_max_left 1 S)
    · exact ((Real.sqrt_le_sqrt (le_self_pow₀ h1S two_ne_zero)).trans_eq
        (Real.sqrt_sq hS_nn)).trans (le_max_right 1 S)
  refine ⟨?_, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sqrt_S_le hK_nn) hdY,
    fun h1S ↦ by rw [max_eq_right h1S]⟩
  have h1_int : Integrable (fun _ : X ↦ (1 : ℝ)) π₀ := integrable_const 1
  have hLy := integrable_weightedGibbsLikelihood h1_int hΦy_meas hΦy_nn
  have hLy' := integrable_weightedGibbsLikelihood h1_int hΦy'_meas hΦy'_nn
  have hZy_pos := weightedGibbsPartition_pos (ae_of_all _ fun _ ↦ zero_lt_one) hLy
  have hZy'_pos := weightedGibbsPartition_pos (ae_of_all _ fun _ ↦ zero_lt_one) hLy'
  have hfy_meas : AEMeasurable (weightedGibbsDensity π₀ (fun _ ↦ 1) Φy) π₀ := by
    rw [weightedGibbsDensity_def]; exact (hLy.const_mul _).aemeasurable
  have hfy'_meas : AEMeasurable (weightedGibbsDensity π₀ (fun _ ↦ 1) Φy') π₀ := by
    rw [weightedGibbsDensity_def]; exact (hLy'.const_mul _).aemeasurable
  have hfy_nn : 0 ≤ᵐ[π₀] weightedGibbsDensity π₀ (fun _ ↦ 1) Φy :=
    ae_of_all _ fun u ↦ by
      rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
      exact mul_nonneg (inv_nonneg.mpr hZy_pos.le) (mul_nonneg zero_le_one (Real.exp_nonneg _))
  have hfy'_nn : 0 ≤ᵐ[π₀] weightedGibbsDensity π₀ (fun _ ↦ 1) Φy' :=
    ae_of_all _ fun u ↦ by
      rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
      exact mul_nonneg (inv_nonneg.mpr hZy'_pos.le) (mul_nonneg zero_le_one (Real.exp_nonneg _))
  have hdiff_bound : ∀ᵐ u ∂π₀, (1 : ℝ) * (Φy u - Φy' u) ^ 2 ≤ M₂ u ^ 2 * dY ^ 2 := by
    filter_upwards [h_lip] with u hu
    rw [one_mul, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (mul_pow _ _ _)
  have hdiff_int : Integrable (fun u ↦ (1 : ℝ) * (Φy u - Φy' u) ^ 2) π₀ := by
    refine (hM₂_int.mul_const (dY ^ 2)).mono' (((hΦy_meas.sub hΦy'_meas).pow 2).const_mul 1) ?_
    filter_upwards [hdiff_bound] with u hu
    rwa [Real.norm_of_nonneg (mul_nonneg zero_le_one (sq_nonneg _))]
  have hZ_lb : π₀.real B * Real.exp (-M₀) ≤ weightedGibbsPartition π₀ (fun _ ↦ 1) Φy := by
    rw [← gibbsPartition_def]
    exact measureReal_mul_exp_neg_le_gibbsPartition
      (by simpa [weightedGibbsLikelihood_def] using hLy) hB hΦy_bdd
  have h_pre : 1 / (2 * √(weightedGibbsPartition π₀ (fun _ ↦ 1) Φy)) +
      √(∫ _, (1 : ℝ) ∂π₀) / weightedGibbsPartition π₀ (fun _ ↦ 1) Φy ≤
      gibbsDataStabilityConst π₀ B M₀ := by
    rw [show √(∫ _, (1 : ℝ) ∂π₀) = 1 by simp, gibbsDataStabilityConst_def]
    have hlb_pos : 0 < π₀.real B * Real.exp (-M₀) := mul_pos hB_pos (Real.exp_pos _)
    have h1 : 1 / (2 * √(weightedGibbsPartition π₀ (fun _ ↦ 1) Φy)) ≤
        Real.exp (M₀ / 2) / (2 * √(π₀.real B)) := by
      refine (one_div_le_one_div_of_le (mul_pos zero_lt_two (Real.sqrt_pos.mpr hlb_pos))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ_lb) zero_le_two)).trans_eq ?_
      rw [Real.sqrt_mul hB_pos.le, show Real.exp (-M₀) = Real.exp (-M₀ / 2) * Real.exp (-M₀ / 2) by
          rw [← Real.exp_add]; congr 1; ring,
        Real.sqrt_mul_self (Real.exp_nonneg _),
        show Real.exp (-M₀ / 2) = (Real.exp (M₀ / 2))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      have hB_ne : √(π₀.real B) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have hexp_ne : Real.exp (M₀ / 2) ≠ 0 := Real.exp_ne_zero _
      field_simp [hB_ne, hexp_ne]
    have h2 : 1 / weightedGibbsPartition π₀ (fun _ ↦ 1) Φy ≤ Real.exp M₀ / π₀.real B := by
      refine (one_div_le_one_div_of_le hlb_pos hZ_lb).trans_eq ?_
      rw [Real.exp_neg]; have hB_ne := hB_pos.ne'; have hexp_ne := Real.exp_ne_zero M₀
      field_simp [hB_ne, hexp_ne]
    exact add_le_add h1 h2
  have h_err : √(∫ u, (1 : ℝ) * (Φy u - Φy' u) ^ 2 ∂π₀) ≤ √S * dY := by
    have h1 := integral_mono_ae hdiff_int (hM₂_int.mul_const (dY ^ 2)) hdiff_bound
    rw [integral_mul_const] at h1
    exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul hS_nn, Real.sqrt_sq hdY])
  rw [gibbsPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
    weightedGibbsPosterior_def, hellingerDist_withDensity_ofReal hfy_meas hfy'_meas hfy_nn hfy'_nn,
    Real.sqrt_mul zero_le_two]
  have hst := sqrt_densityHellingerSq_weightedGibbsDensity_le
    (A := fun _ ↦ 1) (ae_of_all _ fun _ ↦ zero_lt_one) hΦy_nn hΦy'_nn hΦy_meas hΦy'_meas
    h1_int hdiff_int
  calc √2 * √(densityHellingerSq π₀ (weightedGibbsDensity π₀ (fun _ ↦ 1) Φy)
          (weightedGibbsDensity π₀ (fun _ ↦ 1) Φy'))
      ≤ √2 * ((1 / √2) * (1 / (2 * √(weightedGibbsPartition π₀ (fun _ ↦ 1) Φy)) +
          √(∫ _, (1 : ℝ) ∂π₀) / weightedGibbsPartition π₀ (fun _ ↦ 1) Φy) *
          √(∫ u, (1 : ℝ) * (Φy u - Φy' u) ^ 2 ∂π₀)) :=
        mul_le_mul_of_nonneg_left hst (Real.sqrt_nonneg _)
    _ = (1 / (2 * √(weightedGibbsPartition π₀ (fun _ ↦ 1) Φy)) +
          √(∫ _, (1 : ℝ) ∂π₀) / weightedGibbsPartition π₀ (fun _ ↦ 1) Φy) *
          √(∫ u, (1 : ℝ) * (Φy u - Φy' u) ^ 2 ∂π₀) := by
        have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'; field_simp [h2ne]
    _ ≤ gibbsDataStabilityConst π₀ B M₀ * √S * dY :=
        (mul_le_mul h_pre h_err (Real.sqrt_nonneg _) hK_nn).trans_eq (by ring)

/-- Concrete nontrivial $\mathbb{R}^2$-valued observable witness on `(ℝ, Leb|_{[0, 1]})`: for
potentials `Φ₀(θ) = 0` and `Φ₁(θ) = θ` and observable `f(θ) = (exp (-θ), 1 - exp (-θ)) ∈ ℝ²`, the
posterior expectations are strictly separated, bounded by `2 * hellingerDist`, and controlled by
`gibbsDataStabilityConst`. -/
theorem exists_euclideanSpace_fin_two_gibbsPosterior_witness :
    let π₀ := (volume : Measure ℝ).restrict (Icc 0 1)
    ∃ (Φ₀ Φ₁ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure (gibbsPosterior π₀ Φ₀) ∧
      IsProbabilityMeasure (gibbsPosterior π₀ Φ₁) ∧
      0 < ‖∫ θ, f θ ∂(gibbsPosterior π₀ Φ₀) - ∫ θ, f θ ∂(gibbsPosterior π₀ Φ₁)‖ ∧
      ‖∫ θ, f θ ∂(gibbsPosterior π₀ Φ₀) - ∫ θ, f θ ∂(gibbsPosterior π₀ Φ₁)‖ ≤
        2 * hellingerDist (gibbsPosterior π₀ Φ₀) (gibbsPosterior π₀ Φ₁) ∧
      hellingerDist (gibbsPosterior π₀ Φ₀) (gibbsPosterior π₀ Φ₁) ≤
        gibbsDataStabilityConst π₀ (Icc 0 1) 1 := by
  intro π₀
  have hπ₀_prob : IsProbabilityMeasure π₀ := ⟨by simp [π₀, Real.volume_Icc]⟩
  let Φ₀ : ℝ → ℝ := fun _ ↦ 0
  let Φ₁ : ℝ → ℝ := fun θ ↦ θ
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-θ)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then g θ else 1 - g θ)
  have hg_int : Integrable g π₀ :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hg2_int : Integrable (fun θ ↦ g θ ^ 2) π₀ :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hμ₀_prob : IsProbabilityMeasure (gibbsPosterior π₀ Φ₀) :=
    isProbabilityMeasure_gibbsPosterior (by simp [Φ₀])
  have hμ₁_prob : IsProbabilityMeasure (gibbsPosterior π₀ Φ₁) :=
    isProbabilityMeasure_gibbsPosterior hg_int
  have hf_cont : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
  let f_clamp : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ f (max 0 (min 1 θ))
  have hf_clamp_cont : Continuous f_clamp := hf_cont.comp (by fun_prop)
  have hf_clamp_norm : ∀ θ, ‖f_clamp θ‖ ≤ 1 := fun θ ↦ by
    set t := max (0 : ℝ) (min 1 θ)
    have ht0 : 0 ≤ g t := Real.exp_nonneg _
    have ht1 : g t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
    rw [EuclideanSpace.norm_eq]
    simp only [f_clamp, f, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs,
      sq_abs]
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have hf_ae_π₀ : f =ᵐ[π₀] f_clamp := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ ⟨h0, h1⟩
    simp [f_clamp, min_eq_right h1, max_eq_right h0]
  have hμ₀_ac : gibbsPosterior π₀ Φ₀ ≪ π₀ := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    exact withDensity_absolutelyContinuous _ _
  have hμ₁_ac : gibbsPosterior π₀ Φ₁ ≪ π₀ := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨Φ₀, Φ₁, f, hμ₀_prob, hμ₁_prob, ?_, ?_, ?_⟩
  · set Z₁ := gibbsPartition π₀ Φ₁
    have hZ₁_pos : 0 < Z₁ := gibbsPartition_pos hg_int
    have hZ₀_eq : gibbsPartition π₀ Φ₀ = 1 := by simp [gibbsPartition_eq_integral, Φ₀]
    let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hf_int_μ₀ : Integrable f (gibbsPosterior π₀ Φ₀) :=
      (MemLp.of_bound hf_clamp_cont.aestronglyMeasurable 1 (ae_of_all _ hf_clamp_norm)
        |>.integrable one_le_two).congr (hμ₀_ac.ae_eq hf_ae_π₀).symm
    have hf_int_μ₁ : Integrable f (gibbsPosterior π₀ Φ₁) :=
      (MemLp.of_bound hf_clamp_cont.aestronglyMeasurable 1 (ae_of_all _ hf_clamp_norm)
        |>.integrable one_le_two).congr (hμ₁_ac.ae_eq hf_ae_π₀).symm
    have h_eval : ∀ Φ : ℝ → ℝ, Measurable Φ → 0 < gibbsPartition π₀ Φ →
        ∫ θ, proj0 (f θ) ∂(gibbsPosterior π₀ Φ) =
          (gibbsPartition π₀ Φ)⁻¹ * ∫ θ, g θ * Real.exp (-Φ θ) ∂π₀ := by
      intro Φ hΦm hZΦ
      have hd_meas : Measurable (fun θ ↦
          ENNReal.ofReal (weightedGibbsDensity π₀ (fun _ ↦ 1) Φ θ)) := by fun_prop
      rw [gibbsPosterior_def, weightedGibbsPosterior_def,
        integral_withDensity_eq_integral_toReal_smul hd_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hcongr : (fun θ ↦ (ENNReal.ofReal
          (weightedGibbsDensity π₀ (fun _ ↦ 1) Φ θ)).toReal • proj0 (f θ)) =
          fun θ ↦ (gibbsPartition π₀ Φ)⁻¹ * (g θ * Real.exp (-Φ θ)) := by
        ext θ
        have hd_nn : 0 ≤ weightedGibbsDensity π₀ (fun _ ↦ 1) Φ θ := by
          rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
          exact mul_nonneg (inv_nonneg.mpr (gibbsPartition_def π₀ Φ ▸ hZΦ.le))
            (mul_nonneg zero_le_one (Real.exp_nonneg _))
        rw [ENNReal.toReal_ofReal hd_nn, smul_eq_mul, weightedGibbsDensity_apply,
          weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def]
        have hp0 : proj0 (f θ) = g θ := rfl
        rw [hp0]; ring
      rw [hcongr, integral_const_mul]
    have hproj_ne : proj0 (∫ θ, f θ ∂(gibbsPosterior π₀ Φ₀) -
        ∫ θ, f θ ∂(gibbsPosterior π₀ Φ₁)) ≠ 0 := by
      rw [map_sub, ← proj0.integral_comp_comm hf_int_μ₀, ← proj0.integral_comp_comm hf_int_μ₁,
        h_eval Φ₀ measurable_const (hZ₀_eq ▸ zero_lt_one), h_eval Φ₁ measurable_id hZ₁_pos,
        hZ₀_eq, inv_one, one_mul]
      simp only [Φ₀, neg_zero, Real.exp_zero, mul_one]
      have h_int_g : ∫ θ, g θ ∂π₀ = Z₁ := (gibbsPartition_eq_integral π₀ Φ₁).symm
      have h_int_g2 : ∫ θ, g θ * Real.exp (-Φ₁ θ) ∂π₀ = ∫ θ, g θ ^ 2 ∂π₀ :=
        integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp [g, Φ₁]; ring)
      rw [h_int_g, h_int_g2]
      intro h_eq
      have h_sub_int : Integrable (fun θ ↦ g θ ^ 2 - 2 * Z₁ * g θ) π₀ :=
        hg2_int.sub (hg_int.const_mul _)
      have h_var_eq : ∫ θ, (g θ - Z₁) ^ 2 ∂π₀ = ∫ θ, g θ ^ 2 ∂π₀ - Z₁ ^ 2 := by
        rw [show (fun θ ↦ (g θ - Z₁) ^ 2) = fun θ ↦ (g θ ^ 2 - 2 * Z₁ * g θ) + Z₁ ^ 2 from
            funext fun _ ↦ by ring,
          integral_add h_sub_int (integrable_const _),
          integral_sub hg2_int (hg_int.const_mul _), integral_const_mul, integral_const,
          probReal_univ, one_smul, h_int_g]
        ring
      have h_var_zero : ∫ θ, (g θ - Z₁) ^ 2 ∂π₀ = 0 := by
        have h1 : Z₁⁻¹ * ∫ θ, g θ ^ 2 ∂π₀ = Z₁ := (sub_eq_zero.mp h_eq).symm
        have h2 : ∫ θ, g θ ^ 2 ∂π₀ = Z₁ ^ 2 := by
          calc ∫ θ, g θ ^ 2 ∂π₀ = Z₁ * (Z₁⁻¹ * ∫ θ, g θ ^ 2 ∂π₀) := by
                rw [← mul_assoc, mul_inv_cancel₀ hZ₁_pos.ne', one_mul]
            _ = Z₁ ^ 2 := by rw [h1]; ring
        linarith
      have h_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)).mp h_var_zero
      have h_eqOn := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h_ae
        (Continuous.continuousOn (by fun_prop)) continuousOn_const
      have h_at_0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (h_eqOn ⟨le_rfl, zero_le_one⟩))
      have h_at_1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (h_eqOn ⟨zero_le_one, le_rfl⟩))
      dsimp [g] at h_at_0 h_at_1
      rw [neg_zero, Real.exp_zero] at h_at_0
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    exact norm_pos_iff.mpr fun h_eq ↦ hproj_ne (by rw [h_eq, map_zero])
  · rw [integral_congr_ae (hμ₀_ac.ae_eq hf_ae_π₀), integral_congr_ae (hμ₁_ac.ae_eq hf_ae_π₀)]
    simpa [one_mul] using norm_integral_sub_integral_le_two_mul_hellingerDist
      hf_clamp_cont.aestronglyMeasurable hf_clamp_cont.aestronglyMeasurable hf_clamp_norm
  · have hπ₀_Icc : π₀.real (Icc 0 1) = 1 := by simp [π₀, Measure.real, Real.volume_Icc]
    have h_stab := (hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst
      (π₀ := π₀) (Φy := Φ₀) (Φy' := Φ₁) (M₂ := fun _ ↦ 1) (B := Icc 0 1) (M₀ := 1) (dY := 1)
      measurableSet_Icc (by simp [hπ₀_Icc])
      measurable_const.aestronglyMeasurable measurable_id.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_rfl) ((ae_restrict_mem measurableSet_Icc).mono fun _ hθ ↦ hθ.1)
      (fun _ _ ↦ zero_le_one) zero_le_one (integrable_const _)
      ((ae_restrict_mem measurableSet_Icc).mono fun θ ⟨h0, h1⟩ ↦ by
        dsimp [Φ₀, Φ₁]; rw [zero_sub, abs_neg, abs_of_nonneg h0, one_mul]; exact h1)).1
    simpa using h_stab

end BanachExpectationAndDataStability

end ProbabilityTheory
