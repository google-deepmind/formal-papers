module

public import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Slepian–Bangs Fisher Information Matrix and Cramér–Rao Bounds for Gaussian Mean Models

This module develops pushforward invariance of linear score operators along measurable equivalences,
the multivariate Cramér–Rao inequality for locally unbiased or Fréchet-differentiable expectation
maps directly from quadratic-mean linear score regularity (`HasLinearScoreOpAt`), and the
Slepian–Bangs Fisher information matrix formula for Fréchet-differentiable mean models in isotropic
Gaussian observation laws:

- Pushforward invariance of directional scores (`HasDirectionalScoreAt.map_measurableEquiv`),
  continuous linear score operators (`mapMeasurableEquivScoreOp`,
  `HasLinearScoreOpAt.map_measurableEquiv`), Fisher bilinear forms
  (`fisherBilin_mapMeasurableEquivScoreOp`), and Fisher information matrices
  (`fisherMatrix_mapMeasurableEquivScoreOp`) along any measurable equivalence `e : Ω₁ ≃ᵐ Ω₂`.
- Direct multivariate Cramér–Rao Loewner bounds from `HasLinearScoreOpAt`
  (`HasLinearScoreOpAt.cramerRao_unbiased`) and coordinate variance bounds for locally unbiased
  scalar estimators (`HasLinearScoreOpAt.cramerRao_unbiased_coord`).
- Exact squared Hellinger distance for unit-covariance multivariate Gaussians
  (`sqHellingerDist_multivariateGaussian_one`), the quadratic-mean Fréchet chain rule for nonlinear
  mean maps, the isotropic Gaussian mean score operator `gaussianMeanScoreOp`, quadratic-mean score
  differentiability `hasLinearScoreOpAt_multivariateGaussian_smul_one`, and the Slepian–Bangs Fisher
  information matrix formula `fisherMatrix_gaussianMeanScoreOp` (S. M. Kay, *Fundamentals of
  Statistical Signal Processing: Estimation Theory*, Prentice-Hall, 1993, Section 3.9).
- Concrete two-dimensional witnesses verifying joint satisfiability and Cramér–Rao attainment at
  non-unit variance alongside a nonlinear curved mean model with nonzero singular Fisher matrix.

## Main declarations

- `InformationTheory.mapMeasurableEquivScoreOp`,
  `InformationTheory.HasDirectionalScoreAt.map_measurableEquiv`,
  `InformationTheory.HasLinearScoreOpAt.map_measurableEquiv`,
  `InformationTheory.fisherBilin_mapMeasurableEquivScoreOp`,
  `InformationTheory.fisherMatrix_mapMeasurableEquivScoreOp`: pushforward invariance of score
  operators and Fisher information under measurable equivalences.
- `InformationTheory.HasLinearScoreOpAt.cramerRao_unbiased`,
  `InformationTheory.HasLinearScoreOpAt.cramerRao_unbiased_coord`: multivariate and coordinate
  Cramér–Rao variance bounds from `HasLinearScoreOpAt`.
- `InformationTheory.sqHellingerDist_multivariateGaussian_one`,
  `InformationTheory.sqHellingerDist_multivariateGaussian_one_le`,
  `InformationTheory.hasLinearScoreOpAt_multivariateGaussian_one_comp`,
  `InformationTheory.gaussianSmulLocationScoreOp`,
  `InformationTheory.gaussianMeanScoreOp`,
  `InformationTheory.hasLinearScoreOpAt_multivariateGaussian_smul_one`,
  `InformationTheory.fisherMatrix_gaussianMeanScoreOp`: nonlinear Gaussian mean score operators and
  the Slepian–Bangs Fisher matrix formula.
- `InformationTheory.exists_gaussianMean_cramerRao_attainment_fin2`,
  `InformationTheory.exists_nonlinear_gaussianMean_singular_fisherMatrix_fin2`: two-dimensional
  Gaussian mean attainment and singular-Jacobian witnesses.

## References

* Wenyan Ma, Lipeng Zhu, Rui Zhang, *Movable Antenna Enhanced Wireless Sensing Via Antenna
  Position Optimization*, arXiv:2405.01215 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix

namespace InformationTheory

/-! ### Pushforward Invariance Along Measurable Equivalences -/

section MeasurableEquivInvariance

variable {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isProbabilityMeasure_map_equiv (μ : Measure Ω₁) [IsProbabilityMeasure μ]
    (e : Ω₁ ≃ᵐ Ω₂) : IsProbabilityMeasure (μ.map e) :=
  ⟨by rw [Measure.map_apply e.measurable .univ]; simp⟩

/-- Pushforward continuous linear score operator along a measurable equivalence `e : Ω₁ ≃ᵐ Ω₂`,
pulling `Lp ℝ 2 (P θ)` isometrically onto `Lp ℝ 2 ((P θ).map e)` via `e.symm`. -/
noncomputable def mapMeasurableEquivScoreOp (P : E → Measure Ω₁) (θ : E) (e : Ω₁ ≃ᵐ Ω₂)
    (S : E →L[ℝ] Lp ℝ 2 (P θ)) : E →L[ℝ] Lp ℝ 2 ((P θ).map e) :=
  (Lp.compMeasurePreservingₗᵢ ℝ e.symm
    (e.measurePreserving_symm (P θ))).toContinuousLinearMap.comp S

/-- Definitional unfolding of `mapMeasurableEquivScoreOp`. -/
lemma mapMeasurableEquivScoreOp_def (P : E → Measure Ω₁) (θ : E) (e : Ω₁ ≃ᵐ Ω₂)
    (S : E →L[ℝ] Lp ℝ 2 (P θ)) :
    mapMeasurableEquivScoreOp P θ e S =
      (Lp.compMeasurePreservingₗᵢ ℝ e.symm
        (e.measurePreserving_symm (P θ))).toContinuousLinearMap.comp S := by rfl

/-- Evaluation of `mapMeasurableEquivScoreOp` on a tangent direction `v : E`. -/
@[simp, grind =]
theorem mapMeasurableEquivScoreOp_apply (P : E → Measure Ω₁) (θ : E) (e : Ω₁ ≃ᵐ Ω₂)
    (S : E →L[ℝ] Lp ℝ 2 (P θ)) (v : E) :
    mapMeasurableEquivScoreOp P θ e S v =
      Lp.compMeasurePreserving e.symm (e.measurePreserving_symm (P θ)) (S v) := by rfl

/-- Almost-everywhere pointwise formula for `mapMeasurableEquivScoreOp P θ e S v`. -/
theorem mapMeasurableEquivScoreOp_ae_eq (P : E → Measure Ω₁) (θ : E) (e : Ω₁ ≃ᵐ Ω₂)
    (S : E →L[ℝ] Lp ℝ 2 (P θ)) (v : E) :
    (mapMeasurableEquivScoreOp P θ e S v : Ω₂ → ℝ) =ᵐ[(P θ).map e]
      fun y ↦ (S v) (e.symm y) :=
  Lp.coeFn_compMeasurePreserving (S v) (e.measurePreserving_symm (P θ))

private lemma dqmRemainderSq_map_measurableEquiv (P₀ Q₀ : Measure Ω₁) [IsFiniteMeasure P₀]
    [IsFiniteMeasure Q₀] (e : Ω₁ ≃ᵐ Ω₂) (t : ℝ) (u : Lp ℝ 2 P₀) :
    MeasureTheory.dqmRemainderSq (P₀.map e) (Q₀.map e) t
        (Lp.compMeasurePreserving e.symm (e.measurePreserving_symm P₀) u) =
      MeasureTheory.dqmRemainderSq P₀ Q₀ t u := by
  set u' : Lp ℝ 2 (P₀.map e) :=
    Lp.compMeasurePreserving e.symm (e.measurePreserving_symm P₀) u
  have hP_fin : IsFiniteMeasure (P₀.map e) := Measure.isFiniteMeasure_map P₀ e
  have hQ_fin : IsFiniteMeasure (Q₀.map e) := Measure.isFiniteMeasure_map Q₀ e
  have h_int : Integrable (fun y ↦
      (√(((Q₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        (t / 2) * u' y *
          √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal)) ^ 2)
      (P₀.map e + Q₀.map e) :=
    MeasureTheory.integrable_dqmIntegrand (P₀.map e) (Q₀.map e) t u'
  have hadd : P₀.map e + Q₀.map e = (P₀ + Q₀).map e :=
    (Measure.map_add P₀ Q₀ e.measurable).symm
  rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
  have h_aesm : AEStronglyMeasurable (fun y ↦
      (√(((Q₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        (t / 2) * u' y *
          √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal)) ^ 2)
      ((P₀ + Q₀).map e) := by
    rw [← hadd]
    exact h_int.aestronglyMeasurable
  rw [show ∫ y, (√(((Q₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        (t / 2) * u' y *
          √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal)) ^ 2 ∂(P₀.map e + Q₀.map e) =
      ∫ y, (√(((Q₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal) -
        (t / 2) * u' y *
          √(((P₀.map e).rnDeriv (P₀.map e + Q₀.map e) y).toReal)) ^ 2 ∂((P₀ + Q₀).map e) by
      rw [hadd]]
  rw [integral_map e.measurable.aemeasurable h_aesm]
  have hrnP : (fun x ↦ (P₀.map e).rnDeriv ((P₀ + Q₀).map e) (e x)) =ᵐ[P₀ + Q₀]
      P₀.rnDeriv (P₀ + Q₀) :=
    e.measurableEmbedding.rnDeriv_map P₀ (P₀ + Q₀)
  have hrnQ : (fun x ↦ (Q₀.map e).rnDeriv ((P₀ + Q₀).map e) (e x)) =ᵐ[P₀ + Q₀]
      Q₀.rnDeriv (P₀ + Q₀) :=
    e.measurableEmbedding.rnDeriv_map Q₀ (P₀ + Q₀)
  have hu_ae_map : ∀ᵐ y ∂(P₀.map e), u' y = u (e.symm y) :=
    Lp.coeFn_compMeasurePreserving u (e.measurePreserving_symm P₀)
  have hmeas_eq : MeasurableSet {y : Ω₂ | u' y = u (e.symm y)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable u').measurable
      ((Lp.stronglyMeasurable u).measurable.comp e.symm.measurable)
  have hu_ae_P₀ : ∀ᵐ x ∂P₀, u' (e x) = u x := by
    have hpull := (ae_map_iff e.measurable.aemeasurable hmeas_eq).mp hu_ae_map
    exact hpull.mono fun x hx ↦ by simpa using hx
  have hS_meas : MeasurableSet {x : Ω₁ | u' (e x) ≠ u x} :=
    (measurableSet_eq_fun ((Lp.stronglyMeasurable u').measurable.comp e.measurable)
      (Lp.stronglyMeasurable u).measurable).compl
  have hP₀_S : P₀ {x : Ω₁ | u' (e x) ≠ u x} = 0 := by
    rwa [ae_iff] at hu_ae_P₀
  have hac_P₀ : P₀ ≪ P₀ + Q₀ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hwd : (P₀ + Q₀).withDensity (P₀.rnDeriv (P₀ + Q₀)) = P₀ :=
    Measure.withDensity_rnDeriv_eq P₀ (P₀ + Q₀) hac_P₀
  have hlint_zero : ∫⁻ x in {x : Ω₁ | u' (e x) ≠ u x},
      P₀.rnDeriv (P₀ + Q₀) x ∂(P₀ + Q₀) = 0 := by
    rw [← withDensity_apply _ hS_meas, hwd, hP₀_S]
  have hrn_zero_on_S : ∀ᵐ x ∂(P₀ + Q₀),
      x ∈ {x : Ω₁ | u' (e x) ≠ u x} → P₀.rnDeriv (P₀ + Q₀) x = 0 := by
    have h0 := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv P₀ (P₀ + Q₀))).mp hlint_zero
    exact (ae_restrict_iff' hS_meas).mp h0
  refine integral_congr_ae ?_
  filter_upwards [hrnP, hrnQ, hrn_zero_on_S] with x hxP hxQ hxS
  rw [hadd, hxP, hxQ]
  by_cases hux : u' (e x) = u x
  · rw [hux]
  · have hrn0 : P₀.rnDeriv (P₀ + Q₀) x = 0 := hxS hux
    rw [hrn0]
    simp

/-- Pushforward invariance of directional quadratic-mean scores along a measurable equivalence
`e : Ω₁ ≃ᵐ Ω₂`. -/
theorem HasDirectionalScoreAt.map_measurableEquiv {P : E → Measure Ω₁} {θ v : E}
    {u : Lp ℝ 2 (P θ)} (h : HasDirectionalScoreAt P θ v u) (e : Ω₁ ≃ᵐ Ω₂) :
    HasDirectionalScoreAt (fun η ↦ (P η).map e) θ v
      (Lp.compMeasurePreserving e.symm (e.measurePreserving_symm (P θ)) u) := by
  rw [hasDirectionalScoreAt_iff] at h ⊢
  rcases h with ⟨hprob0, hprob_ev, hlim⟩
  refine ⟨isProbabilityMeasure_map_equiv (P θ) e,
    hprob_ev.mono fun t ht ↦ isProbabilityMeasure_map_equiv (P (θ + t • v)) e, ?_⟩
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hprob_ev] with t ht
  rw [dqmRemainderSq_map_measurableEquiv (P θ) (P (θ + t • v)) e t u]

/-- Pushforward invariance of continuous linear score operators along a measurable equivalence
`e : Ω₁ ≃ᵐ Ω₂`. -/
theorem HasLinearScoreOpAt.map_measurableEquiv {P : E → Measure Ω₁} {θ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (h : HasLinearScoreOpAt P θ S) (e : Ω₁ ≃ᵐ Ω₂) :
    HasLinearScoreOpAt (fun η ↦ (P η).map e) θ (mapMeasurableEquivScoreOp P θ e S) :=
  hasLinearScoreOpAt_iff.mpr fun v ↦ (hasLinearScoreOpAt_iff.mp h v).map_measurableEquiv e

/-- Pushforward invariance of the Fisher information continuous bilinear form along `e : Ω₁ ≃ᵐ Ω₂`.
-/
@[simp]
theorem fisherBilin_mapMeasurableEquivScoreOp (P : E → Measure Ω₁) (θ : E) (e : Ω₁ ≃ᵐ Ω₂)
    (S : E →L[ℝ] Lp ℝ 2 (P θ)) :
    fisherBilin (mapMeasurableEquivScoreOp P θ e S) = fisherBilin S := by
  ext v w
  rw [fisherBilin_apply, fisherBilin_apply, mapMeasurableEquivScoreOp_def]
  exact (Lp.compMeasurePreservingₗᵢ ℝ e.symm
    (e.measurePreserving_symm (P θ))).inner_map_map (S v) (S w)

/-- Pushforward invariance of the coordinate Fisher information matrix along `e : Ω₁ ≃ᵐ Ω₂`. -/
@[simp]
theorem fisherMatrix_mapMeasurableEquivScoreOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → ℝ) → Measure Ω₁) (θ : ι → ℝ) (e : Ω₁ ≃ᵐ Ω₂)
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)) :
    fisherMatrix (mapMeasurableEquivScoreOp P θ e S) = fisherMatrix S := by
  ext i j
  rw [fisherMatrix_apply, fisherMatrix_apply, mapMeasurableEquivScoreOp_def]
  exact (Lp.compMeasurePreservingₗᵢ ℝ e.symm
    (e.measurePreserving_symm (P θ))).inner_map_map
    (S (Pi.single i 1)) (S (Pi.single j 1))

end MeasurableEquivInvariance

/-! ### Multivariate Unbiased Cramér–Rao Bounds from Linear Score Operators -/

section UnbiasedCramerRao

private lemma integrable_and_integral_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ ∧
      ∫ ω, (∑ a ∈ s, f a ω) ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      rcases ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) with ⟨hs_int, hs_eq⟩
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma hasDerivAt_ray_of_hasDirectionalScoreAt_aux {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Measure Ω} {θ₀ θ v : E}
    (hθ₀ : θ + (0 : ℝ) • v = θ₀) {u : Lp ℝ 2 (P θ₀)}
    (hd : HasDirectionalScoreAt P θ₀ v u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ η in 𝓝 θ₀, MemLp T 2 (P η))
    (hT_cont : ContinuousAt (fun η ↦ ∫ ω, T ω ^ 2 ∂(P η)) θ₀)
    {g : E → ℝ} (hg : (fun η ↦ ∫ ω, T ω ∂(P η)) =ᶠ[𝓝 θ₀] g) :
    HasDerivAt (fun t : ℝ ↦ g (θ + t • v))
      (∫ ω, (T ω - ∫ y, T y ∂(P θ₀)) * u ω ∂(P θ₀)) 0 := by
  subst hθ₀
  have hscore : HasScoreAt (fun t : ℝ ↦ P (θ + t • v)) 0 u := by
    rw [hasDirectionalScoreAt_iff] at hd
    rw [hasScoreAt_iff]
    have hpath : ∀ t : ℝ, θ + (0 + t) • v = (θ + (0 : ℝ) • v) + t • v := fun t ↦ by
      rw [add_smul, add_assoc]
    simpa only [hpath] using hd
  have hray_cont : ContinuousAt (fun t : ℝ ↦ θ + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  exact hscore.hasDerivAt_of_integral_eventuallyEq hT_meas (hray_cont.eventually hT_lp)
    (ContinuousAt.comp (g := fun η ↦ ∫ ω, T ω ^ 2 ∂(P η)) hT_cont hray_cont)
    (hg.comp_tendsto hray_cont)

private lemma hasDerivAt_ray_of_hasDirectionalScoreAt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Measure Ω} {θ v : E}
    {u : Lp ℝ 2 (P θ)} (hd : HasDirectionalScoreAt P θ v u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ η in 𝓝 θ, MemLp T 2 (P η))
    (hT_cont : ContinuousAt (fun η ↦ ∫ ω, T ω ^ 2 ∂(P η)) θ)
    {g : E → ℝ} (hg : (fun η ↦ ∫ ω, T ω ∂(P η)) =ᶠ[𝓝 θ] g) :
    HasDerivAt (fun t : ℝ ↦ g (θ + t • v))
      (∫ ω, (T ω - ∫ y, T y ∂(P θ)) * u ω ∂(P θ)) 0 :=
  hasDerivAt_ray_of_hasDirectionalScoreAt_aux (by simp) hd hT_meas hT_lp hT_cont hg

/-- Multivariate Cramér–Rao Loewner inequality directly from `HasLinearScoreOpAt`: if `P` admits
continuous linear score operator `S` at `θ` with `(fisherMatrix S).PosDef` and `T : Ω → (κ → ℝ)`
has locally square-integrable coordinates with second moments continuous at `θ` and local
expectation `g : (ι → ℝ) → (κ → ℝ)` having coordinate Fréchet derivatives `G a` at `θ`, then
`w ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w) ≤ ∫ ω, (w ⬝ᵥ (T ω - g θ)) ^ 2 ∂(P θ)` for every
`w : κ → ℝ`, where `J a i = G a (Pi.single i 1)`. -/
theorem HasLinearScoreOpAt.cramerRao_unbiased {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {T : Ω → (κ → ℝ)}
    (hT_meas : ∀ a : κ, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : κ, ∀ᶠ η in 𝓝 θ, MemLp (fun ω ↦ T ω a) 2 (P η))
    (hT_cont : ∀ a : κ, ContinuousAt (fun η ↦ ∫ ω, (T ω a) ^ 2 ∂(P η)) θ)
    {g : (ι → ℝ) → (κ → ℝ)} {G : κ → ((ι → ℝ) →L[ℝ] ℝ)}
    (hg_diff : ∀ a : κ, HasFDerivAt (fun η ↦ g η a) (G a) θ)
    (hunb : ∀ a : κ, (fun η ↦ ∫ ω, T ω a ∂(P η)) =ᶠ[𝓝 θ] (fun η ↦ g η a))
    (w : κ → ℝ) :
    w ⬝ᵥ (((Matrix.of fun a i ↦ G a (Pi.single i 1)) * (fisherMatrix S)⁻¹ *
        (Matrix.of fun a i ↦ G a (Pi.single i 1))ᵀ) *ᵥ w) ≤
      ∫ ω, (w ⬝ᵥ (T ω - g θ)) ^ 2 ∂(P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  set J : Matrix κ ι ℝ := Matrix.of fun a i ↦ G a (Pi.single i 1)
  have hm_eq : (fun a : κ ↦ ∫ y, T y a ∂(P θ)) = g θ :=
    funext fun a ↦ (hunb a).self_of_nhds
  have hG_cov : ∀ (a : κ) (v : ι → ℝ),
      G a v = ∫ ω, (T ω a - ∫ y, T y a ∂(P θ)) * (S v) ω ∂(P θ) := by
    intro a v
    have hray : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add θ
    have hd1 : HasDerivAt (fun t : ℝ ↦ g (θ + t • v) a) (G a v) 0 := by
      have hfd : HasFDerivAt (fun η ↦ g η a) (G a) (θ + (0 : ℝ) • v) := by simpa using hg_diff a
      exact hfd.comp_hasDerivAt 0 hray
    have hd2 := hasDerivAt_ray_of_hasDirectionalScoreAt (hasLinearScoreOpAt_iff.mp hP v)
      (hT_meas a) (hT_lp a) (hT_cont a) (hunb a)
    exact hd1.unique hd2
  have hJ_mulVec : ∀ (a : κ) (v : ι → ℝ), (J *ᵥ v) a = G a v := by
    intro a v
    have hv_sum : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_sum, map_sum]
    simp [J, Matrix.mulVec, dotProduct, map_smul, mul_comm]
  have hcov : ∀ (v : ι → ℝ) (u : κ → ℝ),
      u ⬝ᵥ (J *ᵥ v) = ∫ ω, (u ⬝ᵥ (T ω - fun a ↦ ∫ y, T y a ∂(P θ))) * (S v) ω ∂(P θ) := by
    intro v u
    have hint_coord : ∀ a : κ, Integrable
        (fun ω ↦ u a * ((T ω a - ∫ y, T y a ∂(P θ)) * (S v) ω)) (P θ) := by
      intro a
      exact ((((hT_lp a).self_of_nhds.sub (memLp_const _)).integrable_mul
        (Lp.memLp (S v)))).const_mul (u a)
    calc u ⬝ᵥ (J *ᵥ v)
        = ∑ a : κ, u a * G a v := by
            simp [dotProduct, hJ_mulVec]
      _ = ∑ a : κ, ∫ ω, u a * ((T ω a - ∫ y, T y a ∂(P θ)) * (S v) ω) ∂(P θ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hG_cov a v, integral_const_mul]
      _ = ∫ ω, (∑ a : κ, u a * ((T ω a - ∫ y, T y a ∂(P θ)) * (S v) ω)) ∂(P θ) := by
            rw [← (integrable_and_integral_finset_sum_real Finset.univ
              fun a _ ↦ hint_coord a).2]
      _ = ∫ ω, (u ⬝ᵥ (T ω - fun a ↦ ∫ y, T y a ∂(P θ))) * (S v) ω ∂(P θ) := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            simp [dotProduct, Finset.sum_mul, mul_assoc]
  have hbound := dotProduct_mulVec_fisherMatrix_inv_le_integral hPos
    (fun a ↦ (hT_lp a).self_of_nhds) hcov w
  rwa [hm_eq] at hbound

/-- Coordinate Cramér–Rao variance bound directly from `HasLinearScoreOpAt`: for any scalar
estimator `T : Ω → ℝ` locally unbiased for coordinate `i : ι` near `θ`,
`((fisherMatrix S)⁻¹) i i ≤ ∫ ω, (T ω - θ i) ^ 2 ∂(P θ)`. -/
theorem HasLinearScoreOpAt.cramerRao_unbiased_coord {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) (i : ι) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ η in 𝓝 θ, MemLp T 2 (P η))
    (hT_cont : ContinuousAt (fun η ↦ ∫ ω, (T ω) ^ 2 ∂(P η)) θ)
    (hunb : (fun η ↦ ∫ ω, T ω ∂(P η)) =ᶠ[𝓝 θ] (fun η ↦ η i)) :
    ((fisherMatrix S)⁻¹) i i ≤ ∫ ω, (T ω - θ i) ^ 2 ∂(P θ) := by
  have hcr := hP.cramerRao_unbiased (κ := Unit) hPos
    (T := fun ω _ ↦ T ω) (fun _ ↦ hT_meas) (fun _ ↦ hT_lp) (fun _ ↦ hT_cont)
    (g := fun η _ ↦ η i) (G := fun _ ↦ ContinuousLinearMap.proj i)
    (fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt)
    (fun _ ↦ hunb) (fun _ ↦ 1)
  have hlhs : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
      (((Matrix.of fun (_ : Unit) (j : ι) ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) (Pi.single j 1)) *
        (fisherMatrix S)⁻¹ *
        (Matrix.of fun (_ : Unit) (j : ι) ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) (Pi.single j 1))ᵀ) *ᵥ
        (fun _ : Unit ↦ (1 : ℝ))) = ((fisherMatrix S)⁻¹) i i := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
  have hrhs : (∫ ω, ((fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
      ((fun _ : Unit ↦ T ω) - (fun _ : Unit ↦ θ i))) ^ 2 ∂(P θ)) =
      ∫ ω, (T ω - θ i) ^ 2 ∂(P θ) := by
    simp [dotProduct]
  rwa [hlhs, hrhs] at hcr

end UnbiasedCramerRao

/-! ### Nonlinear Gaussian Mean Models and the Slepian–Bangs Fisher Information Matrix -/

section GaussianMeanModel

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma multivariateGaussianPDFReal_one_eq (m y : EuclideanSpace ℝ α) :
    TauCeti.Probability.multivariateGaussianPDFReal m 1 y =
      (2 * Real.pi) ^ (-(Fintype.card α : ℝ) / 2) * Real.exp (-‖y - m‖ ^ 2 / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp [Matrix.toLpLin_one]

private lemma integral_multivariateGaussianPDFReal_one (m : EuclideanSpace ℝ α) :
    ∫ y, TauCeti.Probability.multivariateGaussianPDFReal m 1 y ∂volume = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m 1))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m 1).aestronglyMeasurable]
  have hlint : ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m 1 y)
      ∂volume = 1 := by
    have hfun : (fun y ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m 1 y)) =
        TauCeti.Probability.multivariateGaussianPDF m 1 := by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
    rw [hfun, ← setLIntegral_univ, ← withDensity_apply _ .univ]
    have hwd := (TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m).symm
    have hm : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m 1)) Set.univ =
        (multivariateGaussian m 1) Set.univ := congrArg (fun ν ↦ ν Set.univ) hwd
    simpa using hm
  rw [hlint]
  simp

private lemma integrable_multivariateGaussianPDFReal_one (m : EuclideanSpace ℝ α) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m 1) volume :=
  integrable_of_integral_eq_one (integral_multivariateGaussianPDFReal_one m)

private lemma sq_sqrt_sub_multivariateGaussianPDFReal_one_eq
    (m₁ m₂ y : EuclideanSpace ℝ α) :
    (√(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y) -
        √(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y)) ^ 2 =
      TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y +
        TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y -
        2 * Real.exp (-‖m₁ - m₂‖ ^ 2 / 8) *
          TauCeti.Probability.multivariateGaussianPDFReal ((2⁻¹ : ℝ) • (m₁ + m₂)) 1 y := by
  set p : EuclideanSpace ℝ α → EuclideanSpace ℝ α → ℝ :=
    fun m z ↦ TauCeti.Probability.multivariateGaussianPDFReal m 1 z
  set m_mid : EuclideanSpace ℝ α := (2⁻¹ : ℝ) • (m₁ + m₂)
  set a : EuclideanSpace ℝ α := y - m_mid
  set b : EuclideanSpace ℝ α := (2⁻¹ : ℝ) • (m₂ - m₁)
  have hp₁ : 0 ≤ p m₁ y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₁ 1 y
  have hp₂ : 0 ≤ p m₂ y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₂ 1 y
  have hc_nn : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card α : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hs₁ : y - m₁ = a + b := by dsimp [a, b, m_mid]; module
  have hs₂ : y - m₂ = a - b := by dsimp [a, b, m_mid]; module
  have hb_sq : ‖b‖ ^ 2 = (1 / 4) * ‖m₁ - m₂‖ ^ 2 := by
    dsimp [b]
    rw [norm_smul, norm_sub_rev, mul_pow]
    have h2 : ‖(2⁻¹ : ℝ)‖ = 1 / 2 := by norm_num
    rw [h2]; ring
  have hpara : ‖y - m₁‖ ^ 2 + ‖y - m₂‖ ^ 2 =
      2 * ‖y - m_mid‖ ^ 2 + (1 / 2) * ‖m₁ - m₂‖ ^ 2 := by
    rw [hs₁, hs₂, norm_add_sq_real a b, norm_sub_sq_real a b]
    dsimp [a]
    linarith [hb_sq]
  have hprod : √(p m₁ y) * √(p m₂ y) = Real.exp (-‖m₁ - m₂‖ ^ 2 / 8) * p m_mid y := by
    rw [← Real.sqrt_mul hp₁]
    dsimp [p]
    rw [multivariateGaussianPDFReal_one_eq m₁ y, multivariateGaussianPDFReal_one_eq m₂ y,
      multivariateGaussianPDFReal_one_eq m_mid y]
    have hmul : ((2 * Real.pi) ^ (-(Fintype.card α : ℝ) / 2) * Real.exp (-‖y - m₁‖ ^ 2 / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card α : ℝ) / 2) * Real.exp (-‖y - m₂‖ ^ 2 / 2)) =
        ((2 * Real.pi) ^ (-(Fintype.card α : ℝ) / 2)) ^ 2 *
          Real.exp (-‖y - m₁‖ ^ 2 / 2 + -‖y - m₂‖ ^ 2 / 2) := by
      rw [Real.exp_add]; ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nn, Real.sqrt_eq_rpow,
      ← Real.exp_mul]
    have hexp : (-‖y - m₁‖ ^ 2 / 2 + -‖y - m₂‖ ^ 2 / 2) * (1 / 2) =
        -‖m₁ - m₂‖ ^ 2 / 8 + -‖y - m_mid‖ ^ 2 / 2 := by linarith [hpara]
    rw [hexp, Real.exp_add]
    ring
  calc (√(p m₁ y) - √(p m₂ y)) ^ 2
      = (√(p m₁ y)) ^ 2 + (√(p m₂ y)) ^ 2 - 2 * (√(p m₁ y) * √(p m₂ y)) := by ring
    _ = p m₁ y + p m₂ y - 2 * Real.exp (-‖m₁ - m₂‖ ^ 2 / 8) * p m_mid y := by
          rw [Real.sq_sqrt hp₁, Real.sq_sqrt hp₂, hprod]; ring

private lemma integrable_sq_sqrt_sub_multivariateGaussianPDFReal_one
    (m₁ m₂ : EuclideanSpace ℝ α) :
    Integrable (fun y ↦
        (√(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y) -
          √(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y)) ^ 2) volume := by
  simp_rw [sq_sqrt_sub_multivariateGaussianPDFReal_one_eq m₁ m₂]
  exact ((integrable_multivariateGaussianPDFReal_one m₁).add
    (integrable_multivariateGaussianPDFReal_one m₂)).sub
    ((integrable_multivariateGaussianPDFReal_one ((2⁻¹ : ℝ) • (m₁ + m₂))).const_mul _)

private lemma integral_sq_sqrt_sub_multivariateGaussianPDFReal_one
    (m₁ m₂ : EuclideanSpace ℝ α) :
    ∫ y, (√(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y) -
        √(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y)) ^ 2 ∂volume =
      2 * (1 - Real.exp (-‖m₁ - m₂‖ ^ 2 / 8)) := by
  simp_rw [sq_sqrt_sub_multivariateGaussianPDFReal_one_eq m₁ m₂]
  set p₁ := TauCeti.Probability.multivariateGaussianPDFReal m₁ 1
  set p₂ := TauCeti.Probability.multivariateGaussianPDFReal m₂ 1
  set pm := TauCeti.Probability.multivariateGaussianPDFReal ((2⁻¹ : ℝ) • (m₁ + m₂)) 1
  set c : ℝ := 2 * Real.exp (-‖m₁ - m₂‖ ^ 2 / 8)
  have hint1 : Integrable p₁ volume := integrable_multivariateGaussianPDFReal_one m₁
  have hint2 : Integrable p₂ volume := integrable_multivariateGaussianPDFReal_one m₂
  have hint12 : Integrable (fun y ↦ p₁ y + p₂ y) volume := hint1.add hint2
  have hintm : Integrable (fun y ↦ c * pm y) volume :=
    (integrable_multivariateGaussianPDFReal_one ((2⁻¹ : ℝ) • (m₁ + m₂))).const_mul c
  have hsub : ∫ y, (p₁ y + p₂ y - c * pm y) ∂volume =
      (∫ y, (p₁ y + p₂ y) ∂volume) - ∫ y, c * pm y ∂volume :=
    integral_sub hint12 hintm
  have hadd : ∫ y, (p₁ y + p₂ y) ∂volume = (∫ y, p₁ y ∂volume) + ∫ y, p₂ y ∂volume :=
    integral_add hint1 hint2
  rw [hsub, hadd, integral_const_mul,
    integral_multivariateGaussianPDFReal_one m₁, integral_multivariateGaussianPDFReal_one m₂,
    integral_multivariateGaussianPDFReal_one ((2⁻¹ : ℝ) • (m₁ + m₂))]
  dsimp [c]
  ring

/-- Closed-form squared Hellinger distance between unit-covariance multivariate Gaussian laws:
`sqHellingerDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) =
1 - Real.exp (-‖m₁ - m₂‖ ^ 2 / 8)`. -/
theorem sqHellingerDist_multivariateGaussian_one (m₁ m₂ : EuclideanSpace ℝ α) :
    sqHellingerDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) =
      1 - Real.exp (-‖m₁ - m₂‖ ^ 2 / 8) := by
  have hac₁ : multivariateGaussian m₁ 1 ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m₁]
    exact withDensity_absolutelyContinuous _ _
  have hac₂ : multivariateGaussian m₂ 1 ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m₂]
    exact withDensity_absolutelyContinuous _ _
  rw [sqHellingerDist_eq_integral_of_ac hac₁ hac₂]
  have hae : (fun y ↦
      (√(((multivariateGaussian m₁ 1).rnDeriv volume y).toReal) -
        √(((multivariateGaussian m₂ 1).rnDeriv volume y).toReal)) ^ 2) =ᵐ[volume]
      fun y ↦ (√(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y) -
        √(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y)) ^ 2 := by
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one m₁,
      TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one m₂] with y h₁ h₂
    rw [h₁, h₂, TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.toReal_multivariateGaussianPDF]
  rw [integral_congr_ae hae, integral_sq_sqrt_sub_multivariateGaussianPDFReal_one]
  ring

/-- Quadratic upper bound on the squared Hellinger distance between unit-covariance multivariate
Gaussians:
`sqHellingerDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤
(1 / 8) * ‖m₁ - m₂‖ ^ 2`. -/
theorem sqHellingerDist_multivariateGaussian_one_le (m₁ m₂ : EuclideanSpace ℝ α) :
    sqHellingerDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤
      (1 / 8) * ‖m₁ - m₂‖ ^ 2 := by
  rw [sqHellingerDist_multivariateGaussian_one]
  linarith [Real.add_one_le_exp (-‖m₁ - m₂‖ ^ 2 / 8)]

private lemma integrable_dqm_gaussian_one (m₀ m : EuclideanSpace ℝ α) (t : ℝ)
    (u : Lp ℝ 2 (multivariateGaussian m₀ 1)) :
    Integrable (fun y ↦
        (√(TauCeti.Probability.multivariateGaussianPDFReal m 1 y) -
          √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) -
          (t / 2) * u y * √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y)) ^ 2)
      volume := by
  set p : EuclideanSpace ℝ α → EuclideanSpace ℝ α → ℝ :=
    fun η y ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 y
  let f : EuclideanSpace ℝ α → ℝ := ⇑u
  have hf_meas : Measurable f := (Lp.stronglyMeasurable u).measurable
  have h_u_int : Integrable (fun y ↦ f y ^ 2 * p m₀ y) volume := by
    have hmem : Integrable (fun y ↦ f y ^ 2) (multivariateGaussian m₀ 1) :=
      (Lp.memLp u).integrable_sq
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m₀,
      integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF m₀ 1)
        (ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m₀ 1 y)]
      at hmem
    refine hmem.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [p]
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF]
  have hdom : Integrable
      (fun y ↦ 3 * p m y + 3 * p m₀ y + 3 * (t / 2) ^ 2 * (f y ^ 2 * p m₀ y)) volume :=
    (((integrable_multivariateGaussianPDFReal_one m).const_mul 3).add
      ((integrable_multivariateGaussianPDFReal_one m₀).const_mul 3)).add
      (h_u_int.const_mul _)
  have hmeas : Measurable (fun y ↦
      (√(p m y) - √(p m₀ y) - (t / 2) * f y * √(p m₀ y)) ^ 2) := by
    have hm := TauCeti.Probability.measurable_multivariateGaussianPDFReal m 1
    have hm₀ := TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ 1
    exact (((hm.sqrt.sub hm₀.sqrt).sub ((measurable_const.mul hf_meas).mul hm₀.sqrt)).pow_const 2)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hpm : 0 ≤ p m y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m 1 y
  have hpm₀ : 0 ≤ p m₀ y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ 1 y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set A := √(p m y)
  set B := √(p m₀ y)
  set C := (t / 2) * f y * √(p m₀ y)
  have hABC : (A - B - C) ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := by
    nlinarith [sq_nonneg (A + B), sq_nonneg (A + C), sq_nonneg (B - C)]
  have hA2 : A ^ 2 = p m y := Real.sq_sqrt hpm
  have hB2 : B ^ 2 = p m₀ y := Real.sq_sqrt hpm₀
  have hC2 : C ^ 2 = (t / 2) ^ 2 * (f y ^ 2 * p m₀ y) := by
    dsimp [C]; rw [mul_pow, mul_pow, Real.sq_sqrt hpm₀]; ring
  linarith

private lemma dqmRemainderSq_multivariateGaussian_one_eq_pdf (m₀ m : EuclideanSpace ℝ α)
    (t : ℝ) (u : Lp ℝ 2 (multivariateGaussian m₀ 1)) :
    MeasureTheory.dqmRemainderSq (multivariateGaussian m₀ 1) (multivariateGaussian m 1) t u =
      ∫ y, (√(TauCeti.Probability.multivariateGaussianPDFReal m 1 y) -
          √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) -
          (t / 2) * u y * √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y)) ^ 2
        ∂volume := by
  have hac₀ : multivariateGaussian m₀ 1 ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m₀]
    exact withDensity_absolutelyContinuous _ _
  have hac : multivariateGaussian m 1 ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m]
    exact withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hac₀ hac]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one m₀,
    TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one m] with y h₀ hm
  rw [h₀, hm, TauCeti.Probability.toReal_multivariateGaussianPDF,
    TauCeti.Probability.toReal_multivariateGaussianPDF]

/-- Quadratic-mean Fréchet chain rule for unit-covariance multivariate Gaussian mean models: if
`μ : E → EuclideanSpace ℝ α` has Fréchet derivative `D` at `θ`, then
`η ↦ multivariateGaussian (μ η) 1` admits continuous linear score operator
`(gaussianLocationScoreOp (μ θ)).comp D` at `θ`. -/
theorem hasLinearScoreOpAt_multivariateGaussian_one_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : E → EuclideanSpace ℝ α}
    {D : E →L[ℝ] EuclideanSpace ℝ α} {θ : E} (hμ : HasFDerivAt μ D θ) :
    HasLinearScoreOpAt (fun η ↦ multivariateGaussian (μ η) 1) θ
      ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp (μ θ)).comp D) := by
  rw [hasLinearScoreOpAt_iff]
  intro v
  rw [hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  set m₀ : EuclideanSpace ℝ α := μ θ
  set w : EuclideanSpace ℝ α := D v
  set u : Lp ℝ 2 (multivariateGaussian m₀ 1) :=
    PaperLib.ProbabilityTheory.gaussianLocationScoreOp m₀ w
  have hd_lin := PaperLib.ProbabilityTheory.hasDirectionalScoreAt_multivariateGaussian_one m₀ w
  rw [hasDirectionalScoreAt_iff] at hd_lin
  have hlim_lin : Tendsto (fun t : ℝ ↦
      t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (multivariateGaussian m₀ 1)
        (multivariateGaussian (m₀ + t • w) 1) t u) (𝓝[≠] 0) (𝓝 0) := hd_lin.2.2
  have hderiv : HasDerivAt (fun t : ℝ ↦ μ (θ + t • v)) w 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add θ
    have hfd : HasFDerivAt μ D (θ + (0 : ℝ) • v) := by simpa using hμ
    exact hfd.comp_hasDerivAt 0 hray
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (μ (θ + t • v) - (m₀ + t • w))) (𝓝[≠] 0) (𝓝 0) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    rw [← sub_self w]
    refine (hderiv.sub_const w).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [m₀, smul_sub, inv_smul_smul₀ ht0, sub_sub]
  have hlim_err : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * ‖μ (θ + t • v) - (m₀ + t • w)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hn : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (μ (θ + t • v) - (m₀ + t • w))‖ ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hslope.norm.pow 2)
    refine hn.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hupper : ∀ t : ℝ, MeasureTheory.dqmRemainderSq (multivariateGaussian m₀ 1)
      (multivariateGaussian (μ (θ + t • v)) 1) t u ≤
      (1 / 2) * ‖μ (θ + t • v) - (m₀ + t • w)‖ ^ 2 +
        2 * MeasureTheory.dqmRemainderSq (multivariateGaussian m₀ 1)
          (multivariateGaussian (m₀ + t • w) 1) t u := by
    intro t
    set m₁ : EuclideanSpace ℝ α := m₀ + t • w
    set m₂ : EuclideanSpace ℝ α := μ (θ + t • v)
    rw [dqmRemainderSq_multivariateGaussian_one_eq_pdf m₀ m₂ t u,
      dqmRemainderSq_multivariateGaussian_one_eq_pdf m₀ m₁ t u]
    have hmono : ∫ y, (√(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y) -
          √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) -
          (t / 2) * u y * √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y)) ^ 2
        ∂volume ≤
      ∫ y, (2 * (√(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y) -
            √(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y)) ^ 2 +
          2 * (√(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y) -
            √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) -
            (t / 2) * u y * √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y)) ^ 2)
        ∂volume := by
      refine integral_mono (integrable_dqm_gaussian_one m₀ m₂ t u)
        (((integrable_sq_sqrt_sub_multivariateGaussianPDFReal_one m₂ m₁).const_mul 2).add
          ((integrable_dqm_gaussian_one m₀ m₁ t u).const_mul 2)) (fun y ↦ ?_)
      dsimp only
      set A := √(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y) -
        √(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y)
      set B := √(TauCeti.Probability.multivariateGaussianPDFReal m₁ 1 y) -
        √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) -
        (t / 2) * u y * √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y)
      have hAB : √(TauCeti.Probability.multivariateGaussianPDFReal m₂ 1 y) -
          √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) -
          (t / 2) * u y * √(TauCeti.Probability.multivariateGaussianPDFReal m₀ 1 y) =
          A + B := by dsimp [A, B]; ring
      rw [hAB]
      nlinarith [sq_nonneg (A - B)]
    rw [integral_add ((integrable_sq_sqrt_sub_multivariateGaussianPDFReal_one m₂ m₁).const_mul 2)
        ((integrable_dqm_gaussian_one m₀ m₁ t u).const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_sq_sqrt_sub_multivariateGaussianPDFReal_one m₂ m₁] at hmono
    have hexp_le : 1 - Real.exp (-‖m₂ - m₁‖ ^ 2 / 8) ≤ ‖m₂ - m₁‖ ^ 2 / 8 := by
      linarith [Real.add_one_le_exp (-‖m₂ - m₁‖ ^ 2 / 8)]
    linarith
  have hlim_sum : Tendsto (fun t : ℝ ↦
      (1 / 2) * (t⁻¹ ^ 2 * ‖μ (θ + t • v) - (m₀ + t • w)‖ ^ 2) +
        2 * (t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (multivariateGaussian m₀ 1)
          (multivariateGaussian (m₀ + t • w) 1) t u)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : 𝓝 (0 : ℝ) = 𝓝 ((1 / 2 : ℝ) * 0 + 2 * 0) := congrArg 𝓝 (by ring)
    rw [h0]
    exact (hlim_err.const_mul (1 / 2)).add (hlim_lin.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg _)
      (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _))
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [ContinuousLinearMap.comp_apply]
  have hmul := mul_le_mul_of_nonneg_left (hupper t) (sq_nonneg t⁻¹)
  linarith

/-- Square-integrability of the scaled linear Gaussian score function
`y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ` under `multivariateGaussian m ((τ ^ 2) • 1)`. -/
theorem memLp_gaussianSmulLocationScoreFun (m w : EuclideanSpace ℝ α) (τ : ℝ) :
    MemLp (fun y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ) 2 (multivariateGaussian m ((τ ^ 2) • 1)) :=
  (((IsGaussian.memLp_two_id (μ := multivariateGaussian m ((τ ^ 2) • 1))).sub
    (memLp_const m)).const_inner w).const_mul (τ ^ 2)⁻¹

private lemma integral_mul_gaussianSmulLocationScoreFun (m v w : EuclideanSpace ℝ α)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, ((τ ^ 2)⁻¹ * ⟪v, y - m⟫_ℝ) * ((τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ)
        ∂(multivariateGaussian m ((τ ^ 2) • 1)) =
      (τ ^ 2)⁻¹ * ⟪v, w⟫_ℝ := by
  have hpsd : (((τ ^ 2) • (1 : Matrix α α ℝ))).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sq_nonneg τ)
  have hcb := covarianceBilin_apply (μ := multivariateGaussian m ((τ ^ 2) • 1))
    IsGaussian.memLp_two_id v w
  simp only [id_eq, integral_id_multivariateGaussian] at hcb
  have hprod : (fun y : EuclideanSpace ℝ α ↦
      ((τ ^ 2)⁻¹ * ⟪v, y - m⟫_ℝ) * ((τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ)) =
      fun y ↦ ((τ ^ 2)⁻¹ * (τ ^ 2)⁻¹) * (⟪v, y - m⟫_ℝ * ⟪w, y - m⟫_ℝ) := by
    ext y; ring
  rw [hprod, integral_const_mul, ← hcb, covarianceBilin_multivariateGaussian hpsd,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct]
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
  simp only [star_trivial, dotProduct_comm]
  field_simp [hτ2]

private lemma norm_toLp_gaussianSmulLocationScoreFun (m w : EuclideanSpace ℝ α)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖(memLp_gaussianSmulLocationScoreFun m w τ).toLp
      (fun y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ)‖ = τ⁻¹ * ‖w‖ := by
  set g := (memLp_gaussianSmulLocationScoreFun m w τ).toLp
    (fun y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ)
  have hsq : ‖g‖ ^ 2 = (τ⁻¹ * ‖w‖) ^ 2 := by
    rw [(memLp_gaussianSmulLocationScoreFun m w τ).norm_toLp_sq]
    have hfun : (fun x : EuclideanSpace ℝ α ↦ ‖(τ ^ 2)⁻¹ * ⟪w, x - m⟫_ℝ‖ ^ 2) =
        fun x ↦ ((τ ^ 2)⁻¹ * ⟪w, x - m⟫_ℝ) * ((τ ^ 2)⁻¹ * ⟪w, x - m⟫_ℝ) := by
      ext x; rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hfun, integral_mul_gaussianSmulLocationScoreFun m w w hτ, real_inner_self_eq_norm_sq]
    ring
  have hrhs_nn : 0 ≤ τ⁻¹ * ‖w‖ := mul_nonneg (inv_nonneg.mpr hτ.le) (norm_nonneg w)
  nlinarith [norm_nonneg g]

/-- Continuous linear score operator `w ↦ (y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ)` for the isotropic
Gaussian location model `multivariateGaussian m ((τ ^ 2) • 1)` with `0 < τ`. -/
noncomputable def gaussianSmulLocationScoreOp (m : EuclideanSpace ℝ α) {τ : ℝ} (hτ : 0 < τ) :
    EuclideanSpace ℝ α →L[ℝ] Lp ℝ 2 (multivariateGaussian m ((τ ^ 2) • 1)) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_gaussianSmulLocationScoreFun m w τ).toLp
        (fun y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ)
      map_add' := fun w₁ w₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_gaussianSmulLocationScoreFun m (w₁ + w₂) τ).coeFn_toLp,
          Lp.coeFn_add ((memLp_gaussianSmulLocationScoreFun m w₁ τ).toLp _)
            ((memLp_gaussianSmulLocationScoreFun m w₂ τ).toLp _),
          (memLp_gaussianSmulLocationScoreFun m w₁ τ).coeFn_toLp,
          (memLp_gaussianSmulLocationScoreFun m w₂ τ).coeFn_toLp] with y hsum hadd h1 h2
        rw [hsum, hadd, Pi.add_apply, h1, h2, inner_add_left, mul_add]
      map_smul' := fun c w ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_gaussianSmulLocationScoreFun m (c • w) τ).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_gaussianSmulLocationScoreFun m w τ).toLp _),
          (memLp_gaussianSmulLocationScoreFun m w τ).coeFn_toLp] with y hsm hcoe h1
        simp only [RingHom.id_apply]
        rw [hsm, hcoe, Pi.smul_apply, smul_eq_mul, h1, real_inner_smul_left]
        ring }
    τ⁻¹
    fun w ↦ (norm_toLp_gaussianSmulLocationScoreFun m w hτ).le

/-- Definitional unfolding of `gaussianSmulLocationScoreOp m hτ w`. -/
lemma gaussianSmulLocationScoreOp_def (m : EuclideanSpace ℝ α) {τ : ℝ} (hτ : 0 < τ)
    (w : EuclideanSpace ℝ α) :
    gaussianSmulLocationScoreOp m hτ w =
      (memLp_gaussianSmulLocationScoreFun m w τ).toLp
        (fun y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ) := by rfl

/-- Almost-everywhere pointwise formula for `gaussianSmulLocationScoreOp m hτ w`. -/
theorem gaussianSmulLocationScoreOp_ae_eq (m : EuclideanSpace ℝ α) {τ : ℝ} (hτ : 0 < τ)
    (w : EuclideanSpace ℝ α) :
    (gaussianSmulLocationScoreOp m hτ w : EuclideanSpace ℝ α → ℝ) =ᵐ[
        multivariateGaussian m ((τ ^ 2) • 1)]
      fun y ↦ (τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ :=
  (memLp_gaussianSmulLocationScoreFun m w τ).coeFn_toLp

/-- `L²` inner product of `gaussianSmulLocationScoreOp m hτ` along two directions `v` and `w`. -/
@[simp, grind =]
theorem inner_gaussianSmulLocationScoreOp (m : EuclideanSpace ℝ α) {τ : ℝ} (hτ : 0 < τ)
    (v w : EuclideanSpace ℝ α) :
    ⟪gaussianSmulLocationScoreOp m hτ v, gaussianSmulLocationScoreOp m hτ w⟫_ℝ =
      (τ ^ 2)⁻¹ * ⟪v, w⟫_ℝ := by
  rw [L2.inner_def]
  have hae : (fun y ↦
      ⟪(gaussianSmulLocationScoreOp m hτ v) y, (gaussianSmulLocationScoreOp m hτ w) y⟫_ℝ) =ᵐ[
        multivariateGaussian m ((τ ^ 2) • 1)]
      fun y ↦ ((τ ^ 2)⁻¹ * ⟪v, y - m⟫_ℝ) * ((τ ^ 2)⁻¹ * ⟪w, y - m⟫_ℝ) := by
    filter_upwards [gaussianSmulLocationScoreOp_ae_eq m hτ v,
      gaussianSmulLocationScoreOp_ae_eq m hτ w] with y hv hw
    rw [hv, hw, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_mul_gaussianSmulLocationScoreFun m v w hτ]

/-- Continuous linear score operator for the Fréchet-differentiable Gaussian mean model
`η ↦ multivariateGaussian (μ η) ((τ ^ 2) • 1)` at parameter `θ : ι → ℝ` with Fréchet derivative
`D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α` and standard deviation `0 < τ`. -/
noncomputable def gaussianMeanScoreOp {ι : Type*}
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (ι → ℝ) →L[ℝ] Lp ℝ 2 (multivariateGaussian (μ θ) ((τ ^ 2) • 1)) :=
  (gaussianSmulLocationScoreOp (μ θ) hτ).comp D

/-- Definitional unfolding of `gaussianMeanScoreOp`. -/
lemma gaussianMeanScoreOp_def {ι : Type*}
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gaussianMeanScoreOp μ D θ hτ = (gaussianSmulLocationScoreOp (μ θ) hτ).comp D := by rfl

/-- Evaluation of `gaussianMeanScoreOp` on a tangent direction `v : ι → ℝ`. -/
@[simp, grind =]
theorem gaussianMeanScoreOp_apply {ι : Type*}
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) (v : ι → ℝ) :
    gaussianMeanScoreOp μ D θ hτ v = gaussianSmulLocationScoreOp (μ θ) hτ (D v) := by rfl

/-- Almost-everywhere pointwise formula
`(gaussianMeanScoreOp μ D θ hτ v) y = (τ ^ 2)⁻¹ * ⟪D v, y - μ θ⟫_ℝ`. -/
theorem gaussianMeanScoreOp_ae_eq {ι : Type*}
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) (v : ι → ℝ) :
    (gaussianMeanScoreOp μ D θ hτ v : EuclideanSpace ℝ α → ℝ) =ᵐ[
        multivariateGaussian (μ θ) ((τ ^ 2) • 1)]
      fun y ↦ (τ ^ 2)⁻¹ * ⟪D v, y - μ θ⟫_ℝ :=
  gaussianSmulLocationScoreOp_ae_eq (μ θ) hτ (D v)

/-- `L²` inner product of `gaussianMeanScoreOp μ D θ hτ` on two parameter directions `v, w`. -/
theorem inner_gaussianMeanScoreOp {ι : Type*}
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) (v w : ι → ℝ) :
    ⟪gaussianMeanScoreOp μ D θ hτ v, gaussianMeanScoreOp μ D θ hτ w⟫_ℝ =
      (τ ^ 2)⁻¹ * ⟪D v, D w⟫_ℝ := by
  simp

private lemma map_smul_multivariateGaussian_one (m : EuclideanSpace ℝ α) {τ : ℝ} (hτ : 0 < τ) :
    (multivariateGaussian (τ⁻¹ • m) 1).map
        (Homeomorph.smulOfNeZero τ hτ.ne').toMeasurableEquiv =
      multivariateGaussian m ((τ ^ 2) • 1) := by
  set e : EuclideanSpace ℝ α ≃ᵐ EuclideanSpace ℝ α :=
    (Homeomorph.smulOfNeZero τ hτ.ne').toMeasurableEquiv
  have : IsProbabilityMeasure ((multivariateGaussian (τ⁻¹ • m) 1).map e) :=
    isProbabilityMeasure_map_equiv (multivariateGaussian (τ⁻¹ • m) 1) e
  have hpsd : (((τ ^ 2) • (1 : Matrix α α ℝ))).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sq_nonneg τ)
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  rw [charFun_apply]
  have h_aesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ α ↦
      Complex.exp (↑⟪y, x⟫_ℝ * Complex.I))
      ((multivariateGaussian (τ⁻¹ • m) 1).map e) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [integral_map e.measurable.aemeasurable h_aesm]
  have he_apply : ∀ z : EuclideanSpace ℝ α, e z = τ • z := fun z ↦ by
    simp [e]
  have hinner_pull : (fun z : EuclideanSpace ℝ α ↦ Complex.exp (↑⟪e z, x⟫_ℝ * Complex.I)) =
      fun z ↦ Complex.exp (↑⟪z, τ • x⟫_ℝ * Complex.I) := by
    ext z
    rw [he_apply, real_inner_smul_left, real_inner_smul_right]
  rw [hinner_pull, ← charFun_apply, charFun_multivariateGaussian Matrix.PosDef.one.posSemidef,
    charFun_multivariateGaussian hpsd]
  congr 1
  have h1 : ⟪τ • x, τ⁻¹ • m⟫_ℝ = ⟪x, m⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hτ.ne',
      one_mul]
  have h2 : (τ • x).ofLp ⬝ᵥ (1 : Matrix α α ℝ) *ᵥ (τ • x).ofLp =
      x.ofLp ⬝ᵥ ((τ ^ 2) • (1 : Matrix α α ℝ)) *ᵥ x.ofLp := by
    rw [Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (τ • x.ofLp) ⬝ᵥ (τ • x.ofLp) = x.ofLp ⬝ᵥ (τ ^ 2 • x.ofLp)
    rw [smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h1, h2]

private lemma hasDirectionalScoreAt_congr_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P₁ P₂ : E → Measure Ω} (hP : P₁ = P₂)
    {θ v : E} {u₁ : Lp ℝ 2 (P₁ θ)} {u₂ : Lp ℝ 2 (P₂ θ)}
    (hd : HasDirectionalScoreAt P₁ θ v u₁) (hu : ∀ᵐ y ∂(P₂ θ), u₁ y = u₂ y) :
    HasDirectionalScoreAt P₂ θ v u₂ := by
  subst hP
  have hu_eq : u₁ = u₂ := Lp.ext hu
  rwa [← hu_eq]

/-- Quadratic-mean linear score differentiability for Fréchet-differentiable Gaussian mean models
`η ↦ multivariateGaussian (μ η) ((τ ^ 2) • 1)` with standard deviation `0 < τ` and Fréchet
derivative `HasFDerivAt μ D θ`. -/
theorem hasLinearScoreOpAt_multivariateGaussian_smul_one {ι : Type*} [Fintype ι]
    {μ : (ι → ℝ) → EuclideanSpace ℝ α} {D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α}
    {θ : ι → ℝ} {τ : ℝ} (hτ : 0 < τ) (hμ : HasFDerivAt μ D θ) :
    HasLinearScoreOpAt (fun η ↦ multivariateGaussian (μ η) ((τ ^ 2) • 1)) θ
      (gaussianMeanScoreOp μ D θ hτ) := by
  set e : EuclideanSpace ℝ α ≃ᵐ EuclideanSpace ℝ α :=
    (Homeomorph.smulOfNeZero τ hτ.ne').toMeasurableEquiv
  set P₁ : (ι → ℝ) → Measure (EuclideanSpace ℝ α) :=
    fun η ↦ multivariateGaussian (τ⁻¹ • μ η) 1
  have hμ₁ : HasFDerivAt (fun η ↦ τ⁻¹ • μ η) (τ⁻¹ • D) θ := hμ.const_smul τ⁻¹
  have hS₁ : HasLinearScoreOpAt P₁ θ
      ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp (τ⁻¹ • μ θ)).comp (τ⁻¹ • D)) :=
    hasLinearScoreOpAt_multivariateGaussian_one_comp hμ₁
  have hmap := hS₁.map_measurableEquiv e
  have hP_eq : (fun η ↦ (P₁ η).map e) =
      fun η ↦ multivariateGaussian (μ η) ((τ ^ 2) • 1) :=
    funext fun η ↦ map_smul_multivariateGaussian_one (μ η) hτ
  rw [hasLinearScoreOpAt_iff] at hmap ⊢
  intro v
  refine hasDirectionalScoreAt_congr_eq hP_eq (hmap v) ?_
  have hθ_eq : (P₁ θ).map e = multivariateGaussian (μ θ) ((τ ^ 2) • 1) :=
    congrFun hP_eq θ
  have hae₁ : ∀ᵐ y ∂((P₁ θ).map e),
      (mapMeasurableEquivScoreOp P₁ θ e
        ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp (τ⁻¹ • μ θ)).comp
          (τ⁻¹ • D)) v) y =
        (PaperLib.ProbabilityTheory.gaussianLocationScoreOp (τ⁻¹ • μ θ)
          ((τ⁻¹ • D) v)) (e.symm y) :=
    mapMeasurableEquivScoreOp_ae_eq P₁ θ e _ v
  let g_loc : EuclideanSpace ℝ α → ℝ :=
    ⇑(PaperLib.ProbabilityTheory.gaussianLocationScoreOp (τ⁻¹ • μ θ) ((τ⁻¹ • D) v))
  have hloc_ae : ∀ᵐ z ∂(multivariateGaussian (τ⁻¹ • μ θ) 1),
      g_loc z = PaperLib.ProbabilityTheory.gaussianLocationScoreFun (τ⁻¹ • μ θ) ((τ⁻¹ • D) v) z :=
    PaperLib.ProbabilityTheory.gaussianLocationScoreOp_ae_eq (τ⁻¹ • μ θ) ((τ⁻¹ • D) v)
  have hmeas_loc : MeasurableSet {z : EuclideanSpace ℝ α |
      g_loc z = PaperLib.ProbabilityTheory.gaussianLocationScoreFun (τ⁻¹ • μ θ) ((τ⁻¹ • D) v) z} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (PaperLib.ProbabilityTheory.measurable_gaussianLocationScoreFun _ _)
  have hae₂ : ∀ᵐ y ∂((P₁ θ).map e),
      g_loc (e.symm y) =
        PaperLib.ProbabilityTheory.gaussianLocationScoreFun (τ⁻¹ • μ θ)
          ((τ⁻¹ • D) v) (e.symm y) := by
    have hmp : ((P₁ θ).map e).map e.symm = multivariateGaussian (τ⁻¹ • μ θ) 1 :=
      (e.measurePreserving_symm (P₁ θ)).map_eq
    rw [← hmp] at hloc_ae
    exact (ae_map_iff e.symm.measurable.aemeasurable hmeas_loc).mp hloc_ae
  have hae₁₂ : ∀ᵐ y ∂(multivariateGaussian (μ θ) ((τ ^ 2) • 1)),
      (mapMeasurableEquivScoreOp P₁ θ e
        ((PaperLib.ProbabilityTheory.gaussianLocationScoreOp (τ⁻¹ • μ θ)).comp
          (τ⁻¹ • D)) v) y =
        (τ ^ 2)⁻¹ * ⟪D v, y - μ θ⟫_ℝ := by
    rw [← hθ_eq]
    filter_upwards [hae₁, hae₂] with y hy₁ hy₂
    have he_symm : e.symm y = τ⁻¹ • y := by
      simp [e, Homeomorph.smulOfNeZero_symm_apply]
    dsimp only [g_loc] at hy₂
    rw [hy₁, hy₂, PaperLib.ProbabilityTheory.gaussianLocationScoreFun_apply, he_symm,
      smul_apply, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
    ring
  filter_upwards [hae₁₂, gaussianMeanScoreOp_ae_eq μ D θ hτ v] with y hy₁ hy₂
  rw [hy₁, hy₂]

/-- Slepian–Bangs Fisher information matrix identity (matrix form) for Fréchet-differentiable mean
models in isotropic Gaussian noise:
`fisherMatrix (gaussianMeanScoreOp μ D θ hτ) =
Matrix.of fun i j ↦ (τ ^ 2)⁻¹ * ⟪D (Pi.single i 1), D (Pi.single j 1)⟫_ℝ`. -/
@[simp]
theorem fisherMatrix_gaussianMeanScoreOp_eq {ι : Type*} [DecidableEq ι]
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    fisherMatrix (gaussianMeanScoreOp μ D θ hτ) =
      Matrix.of fun i j ↦ (τ ^ 2)⁻¹ * ⟪D (Pi.single i 1), D (Pi.single j 1)⟫_ℝ := by
  ext i j
  simp

/-- Slepian–Bangs Fisher information matrix entry formula:
`fisherMatrix (gaussianMeanScoreOp μ D θ hτ) i j =
(τ ^ 2)⁻¹ * ⟪D (Pi.single i 1), D (Pi.single j 1)⟫_ℝ`. -/
theorem fisherMatrix_gaussianMeanScoreOp {ι : Type*} [DecidableEq ι]
    (μ : (ι → ℝ) → EuclideanSpace ℝ α) (D : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ α)
    (θ : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) (i j : ι) :
    fisherMatrix (gaussianMeanScoreOp μ D θ hτ) i j =
      (τ ^ 2)⁻¹ * ⟪D (Pi.single i 1), D (Pi.single j 1)⟫_ℝ := by
  simp

end GaussianMeanModel

/-! ### Two-Dimensional Sharpness and Singular-Jacobian Witnesses -/

section Witnesses

/-- Non-vacuity and Cramér–Rao attainment witness on `Fin 2` at non-unit standard deviation
`τ = 2`: the two-dimensional Gaussian location model `η ↦ multivariateGaussian (μ η) (4 • 1)`
satisfies all hypotheses of `HasLinearScoreOpAt.cramerRao_unbiased_coord` jointly for the first
coordinate estimator `y ↦ y 0`, has strictly positive-definite Slepian–Bangs Fisher matrix
`(1 / 4) • 1`, and attains the Cramér–Rao variance bound `((fisherMatrix S)⁻¹) 0 0 = 4` with
equality. -/
theorem exists_gaussianMean_cramerRao_attainment_fin2 :
    ∃ (μ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (D : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (θ : Fin 2 → ℝ) (τ : ℝ) (hτ : 0 < τ)
      (T : EuclideanSpace ℝ (Fin 2) → ℝ),
      τ = 2 ∧ θ ≠ 0 ∧ HasFDerivAt μ D θ ∧
      HasLinearScoreOpAt (fun η ↦ multivariateGaussian (μ η) ((τ ^ 2) • 1)) θ
        (gaussianMeanScoreOp μ D θ hτ) ∧
      (fisherMatrix (gaussianMeanScoreOp μ D θ hτ)).PosDef ∧
      Measurable T ∧
      (∀ᶠ η in 𝓝 θ, MemLp T 2 (multivariateGaussian (μ η) ((τ ^ 2) • 1))) ∧
      ContinuousAt (fun η ↦ ∫ y, (T y) ^ 2 ∂(multivariateGaussian (μ η) ((τ ^ 2) • 1))) θ ∧
      ((fun η ↦ ∫ y, T y ∂(multivariateGaussian (μ η) ((τ ^ 2) • 1))) =ᶠ[𝓝 θ]
        (fun η ↦ η 0)) ∧
      ((fisherMatrix (gaussianMeanScoreOp μ D θ hτ))⁻¹) 0 0 =
        ∫ y, (T y - θ 0) ^ 2 ∂(multivariateGaussian (μ θ) ((τ ^ 2) • 1)) := by
  let D : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let μ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := D
  let θ : Fin 2 → ℝ := ![1, -1]
  have hτ : (0 : ℝ) < 2 := by norm_num
  let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0
  have hFM : fisherMatrix (gaussianMeanScoreOp μ D θ hτ) =
      (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [fisherMatrix_gaussianMeanScoreOp]
    simp [D, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.single_apply]
    split_ifs with hij <;> norm_num [hij]
  refine ⟨μ, D, θ, 2, hτ, T, rfl, ?_, D.hasFDerivAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : θ 0 = 0 := congrFun h0 0
    norm_num [θ] at h1
  · exact hasLinearScoreOpAt_multivariateGaussian_smul_one hτ D.hasFDerivAt
  · rw [hFM]
    exact Matrix.PosDef.one.smul (by norm_num)
  · exact (EuclideanSpace.proj 0).continuous.measurable
  · exact Eventually.of_forall fun η ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian (μ η) ((2 ^ 2 : ℝ) • 1)))
  · have hsec : (fun η : Fin 2 → ℝ ↦
        ∫ y, (T y) ^ 2 ∂(multivariateGaussian (μ η) ((2 ^ 2 : ℝ) • 1))) =
        fun η ↦ 4 + (η 0) ^ 2 := by
      ext η
      have hpsd : (((2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef :=
        Matrix.PosDef.one.posSemidef.smul (by norm_num)
      have hvar := variance_eval_multivariateGaussian (μ := μ η) hpsd 0
      have hmem : MemLp T 2 (multivariateGaussian (μ η) ((2 ^ 2 : ℝ) • 1)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' IsGaussian.memLp_two_id
      rw [variance_eq_sub hmem, TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
      have hμ0 : (μ η) 0 = η 0 := rfl
      have hS00 : (((2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 0 = 4 := by norm_num
      have hpi : (∫ y, (T ^ 2) y ∂multivariateGaussian (μ η) ((2 ^ 2 : ℝ) • 1)) =
          ∫ y, (T y) ^ 2 ∂multivariateGaussian (μ η) ((2 ^ 2 : ℝ) • 1) := rfl
      rw [hpi, hμ0, hS00] at hvar
      linarith
    rw [hsec]
    exact (continuous_const.add ((continuous_apply 0).pow 2)).continuousAt
  · exact Eventually.of_forall fun η ↦
      TauCeti.Probability.integral_eval_multivariateGaussian (μ η) _ 0
  · have hinv : ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ 0 0 = 4 := by
      have hmul : ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        ext i j
        simp [Matrix.mul_apply, Matrix.one_apply]
      have hinv_eq : ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
          (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.inv_eq_right_inv hmul
      rw [hinv_eq]; norm_num
    have hpsd : (((2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef :=
      Matrix.PosDef.one.posSemidef.smul (by norm_num)
    have hvar := variance_eval_multivariateGaussian (μ := μ θ) hpsd 0
    have hT_aem : AEMeasurable T (multivariateGaussian (μ θ) ((2 ^ 2 : ℝ) • 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable
    rw [variance_eq_integral hT_aem,
      TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
    have hμ0 : (μ θ) 0 = θ 0 := rfl
    have hS00 : (((2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 0 = 4 := by norm_num
    rw [hFM, hinv, ← hS00, ← hvar, hμ0]

/-- Nonlinear curved Gaussian mean witness on `Fin 2`: the unit-circle parametrization
`μ η = (cos (η 0 + η 1), sin (η 0 + η 1))` admits a nonzero continuous linear score operator at
`θ = 0` whose Slepian–Bangs Fisher information matrix is nonzero and positive semidefinite yet not
positive definite, demonstrating non-redundancy of `(fisherMatrix S).PosDef` in
`HasLinearScoreOpAt.cramerRao_unbiased`. -/
theorem exists_nonlinear_gaussianMean_singular_fisherMatrix_fin2 :
    ∃ (μ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (D : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ η, ‖μ η‖ = 1) ∧
      HasFDerivAt μ D 0 ∧
      HasLinearScoreOpAt (fun η ↦ multivariateGaussian (μ η) (((1 : ℝ) ^ 2) • 1)) 0
        (gaussianMeanScoreOp μ D 0 zero_lt_one) ∧
      fisherMatrix (gaussianMeanScoreOp μ D 0 zero_lt_one) ≠ 0 ∧
      (fisherMatrix (gaussianMeanScoreOp μ D 0 zero_lt_one)).PosSemidef ∧
      ¬ (fisherMatrix (gaussianMeanScoreOp μ D 0 zero_lt_one)).PosDef := by
  let Lsum : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let e1 : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let μ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun η ↦ Real.cos (Lsum η) • e1 + Real.sin (Lsum η) • e2
  let D : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Lsum.smulRight e2
  have hL0 : Lsum 0 = 0 := by simp [Lsum]
  have hμ_fderiv : HasFDerivAt μ D 0 := by
    have hcos : HasFDerivAt (fun η ↦ Real.cos (Lsum η)) ((0 : ℝ) • Lsum) 0 := by
      have hc0 : -Real.sin (Lsum 0) = 0 := by rw [hL0, Real.sin_zero, neg_zero]
      have hc : HasDerivAt Real.cos 0 (Lsum 0) := hc0 ▸ Real.hasDerivAt_cos (Lsum 0)
      exact hc.comp_hasFDerivAt 0 Lsum.hasFDerivAt
    have hsin : HasFDerivAt (fun η ↦ Real.sin (Lsum η)) ((1 : ℝ) • Lsum) 0 := by
      have hs0 : Real.cos (Lsum 0) = 1 := by rw [hL0, Real.cos_zero]
      have hs : HasDerivAt Real.sin 1 (Lsum 0) := hs0 ▸ Real.hasDerivAt_sin (Lsum 0)
      exact hs.comp_hasFDerivAt 0 Lsum.hasFDerivAt
    have h1 := hcos.smul_const e1
    have h2 := hsin.smul_const e2
    have hsum := h1.add h2
    have hD_eq : ((0 : ℝ) • Lsum).smulRight e1 + ((1 : ℝ) • Lsum).smulRight e2 = D := by
      ext v i; simp [D]
    rwa [hD_eq] at hsum
  refine ⟨μ, D, ?_, hμ_fderiv,
    hasLinearScoreOpAt_multivariateGaussian_smul_one zero_lt_one hμ_fderiv,
    ?_, posSemidef_fisherMatrix _, ?_⟩
  · intro η
    have hnorm_sq : ‖μ η‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [μ, e1, e2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (μ η)]
  · intro hzero
    have h00 : fisherMatrix (gaussianMeanScoreOp μ D 0 zero_lt_one) 0 0 = 0 := by
      rw [hzero]; rfl
    rw [fisherMatrix_gaussianMeanScoreOp] at h00
    have hinner : ⟪D (Pi.single 0 1), D (Pi.single 0 1)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [D, Lsum, e2, Fin.sum_univ_two]
    rw [hinner] at h00
    norm_num at h00
  · rw [posDef_fisherMatrix_iff_injective]
    intro hinj
    let v : Fin 2 → ℝ := ![1, -1]
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : v 0 = 0 := congrFun h0 0
      norm_num [v] at h1
    have hDv : D v = 0 := by
      ext i
      simp [D, Lsum, v]
    have hSv : gaussianMeanScoreOp μ D 0 zero_lt_one v = 0 := by
      rw [gaussianMeanScoreOp_apply, hDv, map_zero]
    exact hv_ne (hinj (hSv.trans (map_zero _).symm))

end Witnesses

end InformationTheory
