module

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Proper Complex Gaussian Parametric Scores and Scalar Slepian–Bangs Fisher Information

Measurable-equivalence invariance of quadratic-mean parametric scores (`HasScoreAt`) and extended
Fisher information (`fisherInfo`), parametric score and Fisher information formulas along smooth
mean curves for one-dimensional real Gaussian laws, isotropic real multivariate Gaussian laws, and
proper circularly symmetric complex Gaussian laws (the scalar white-noise Slepian–Bangs formula of
Kay 1993, Theorem 15.1), together with scalar Cramér–Rao variance lower bounds, explicit local
linear score attainment, and non-degenerate versus zero-noise sharpness witnesses under standard
Lean axioms.

## Main declarations

* `InformationTheory.scoreMapMeasurableEquiv`,
  `InformationTheory.HasScoreAt.map_measurableEquiv`,
  `InformationTheory.HasScoreAt.fisherInfo_map_measurableEquiv`,
  `InformationTheory.fisherInfo_map_measurableEquiv`: pushforward invariance of `HasScoreAt` and
  `fisherInfo` under measurable equivalences.
* `InformationTheory.gaussianRealMeanScoreFun`, `InformationTheory.gaussianRealMeanScore`,
  `InformationTheory.hasScoreAt_gaussianReal_mean`,
  `InformationTheory.fisherInfo_gaussianReal_mean`: score and Fisher information for smooth
  one-dimensional Gaussian mean curves `t ↦ gaussianReal (μ t) v` with `v ≠ 0`.
* `InformationTheory.isotropicGaussianScoreFun`, `InformationTheory.isotropicGaussianScore`,
  `InformationTheory.hasScoreAt_multivariateGaussian_isotropic`,
  `InformationTheory.fisherInfo_multivariateGaussian_isotropic`: score and Fisher information for
  isotropic multivariate Gaussian mean curves `t ↦ multivariateGaussian (μ t) (v • 1)` (`0 < v`).
* `InformationTheory.properComplexGaussianScoreFun`,
  `InformationTheory.properComplexGaussianScore`,
  `InformationTheory.hasScoreAt_properComplexGaussianMeasure_isotropic`,
  `InformationTheory.fisherInfo_properComplexGaussianMeasure_isotropic`,
  `InformationTheory.toReal_fisherInfo_properComplexGaussianMeasure_isotropic`: parametric score
  and scalar Slepian–Bangs Fisher information `(2 / σ ^ 2) * ∑ i, ‖μ' i‖ ^ 2` for proper
  circularly symmetric complex Gaussian mean curves (`σ ≠ 0`).
* `InformationTheory.sq_deriv_le_variance_properComplexGaussianMeasure_isotropic`,
  `InformationTheory.div_le_variance_properComplexGaussianMeasure_isotropic`,
  `InformationTheory.inv_slepianBangs_le_variance_of_deriv_eq_one`,
  `InformationTheory.inv_slepianBangs_le_variance_of_unbiased`: scalar Cramér–Rao variance lower
  bounds for general-sensitivity, unit-sensitivity, and locally unbiased estimators.
* `InformationTheory.properComplexGaussianLocalEstimator`,
  `InformationTheory.hasDerivAt_integral_properComplexGaussianLocalEstimator`,
  `InformationTheory.variance_properComplexGaussianLocalEstimator`: linear score-based locally
  unbiased estimator attaining the scalar Slepian–Bangs Cramér–Rao lower bound at `θ`.
* `InformationTheory.fisherInfo_properComplexGaussianMeasure_zero_of_ne_zero`,
  `InformationTheory.exists_properComplexGaussian_fin2_cramerRao_attained`,
  `InformationTheory.fisherInfo_properComplexGaussian_fin2_zero_eq_top`: zero-noise Dirac
  singularity (`fisherInfo = ∞` when `μ' ≠ 0`) and concrete `Fin 2` attainment witnesses.

## References

* Jie Yang, Chao-Kai Wen, Shi Jin, *Hybrid Active and Passive Sensing for SLAM in Wireless
  Communication Systems*, arXiv:2203.10267 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace InformationTheory

/-! ### Measurable-Equivalence Invariance of Parametric Scores and Fisher Information -/

section MeasurableEquivInvariance

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

private lemma measurePreserving_symm_map (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) :
    MeasurePreserving e.symm (μ.map e) μ :=
  ⟨e.symm.measurable, by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩

/-- Pushforward of an $L^2(\mu)$ element along a measurable equivalence $e \colon \Omega_1
\simeq_{\mathrm{m}} \Omega_2$, obtained by precomposition with the measure-preserving inverse
$e^{-1} \colon (\Omega_2, e_\# \mu) \to (\Omega_1, \mu)$. -/
def scoreMapMeasurableEquiv (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂)
    (u : Lp ℝ 2 μ) : Lp ℝ 2 (μ.map e) :=
  Lp.compMeasurePreserving e.symm (measurePreserving_symm_map μ e) u

/-- Under $e_\# \mu$, `scoreMapMeasurableEquiv μ e u` agrees almost everywhere with
$y \mapsto u(e^{-1}(y))$. -/
theorem coeFn_scoreMapMeasurableEquiv (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) (u : Lp ℝ 2 μ) :
    (scoreMapMeasurableEquiv μ e u : Ω₂ → ℝ) =ᵐ[μ.map e] fun y ↦ u (e.symm y) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_symm_map μ e)

/-- The $L^2$ pushforward `scoreMapMeasurableEquiv μ e u` preserves the $L^2$ norm. -/
@[simp]
theorem norm_scoreMapMeasurableEquiv (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) (u : Lp ℝ 2 μ) :
    ‖scoreMapMeasurableEquiv μ e u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u (measurePreserving_symm_map μ e)

/-- Quadratic-mean differentiability (`HasScoreAt`) is preserved under pushforward along any
measurable equivalence $e \colon \Omega_1 \simeq_{\mathrm{m}} \Omega_2$, with pushforward score
`scoreMapMeasurableEquiv (P θ) e u`. -/
theorem HasScoreAt.map_measurableEquiv {P : ℝ → Measure Ω₁} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    HasScoreAt (fun t ↦ (P t).map e) θ (scoreMapMeasurableEquiv (P θ) e u) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  let w := scoreMapMeasurableEquiv (P θ) e u
  have hw_ae : (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] fun y ↦ u (e.symm y) :=
    coeFn_scoreMapMeasurableEquiv (P θ) e u
  refine hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩
  · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    exact inferInstance
  · refine hP.tendsto_dqmRemainderSq.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    let Q := P (θ + t)
    let μ := P θ + Q
    have hmap_add : (P θ).map e + Q.map e = μ.map e := (Measure.map_add (P θ) Q e.measurable).symm
    have hf_meas : AEStronglyMeasurable (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
          √((((P θ).map e).rnDeriv (μ.map e) y).toReal) -
            (t / 2) * w y * √((((P θ).map e).rnDeriv (μ.map e) y).toReal)) ^ 2) (μ.map e) :=
      (hmap_add ▸
        MeasureTheory.integrable_dqmIntegrand ((P θ).map e) (Q.map e) t w).aestronglyMeasurable
    congr 1
    rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
    change (∫ x, (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
        (t / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2 ∂μ) =
      ∫ y, (√(((Q.map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
        √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
          (t / 2) * w y * √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal)) ^ 2
            ∂((P θ).map e + Q.map e)
    rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
    have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P θ] u := by
      filter_upwards [(ae_map_iff e.measurable.aemeasurable
        (measurableSet_eq_fun w.val.measurable
          (u.val.measurable.comp e.symm.measurable))).mp hw_ae] with x hx
      simpa using hx
    refine integral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map (P θ) μ,
      e.measurableEmbedding.rnDeriv_map Q μ,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
    rw [hPx, hQx]
    by_cases h0 : (P θ).rnDeriv μ x = 0
    · simp [h0]
    · rw [hwx h0]

/-- Fisher information invariance under a measurable equivalence when `P` admits a score at `θ`. -/
theorem HasScoreAt.fisherInfo_map_measurableEquiv {P : ℝ → Measure Ω₁} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    fisherInfo (fun t ↦ (P t).map e) θ = fisherInfo P θ := by
  rw [(hP.map_measurableEquiv e).fisherInfo_eq, norm_scoreMapMeasurableEquiv, hP.fisherInfo_eq]

/-- Extended-real Fisher information is unconditionally invariant under pushforward along any
measurable equivalence $e \colon \Omega_1 \simeq_{\mathrm{m}} \Omega_2$, both when `P` is
differentiable in quadratic mean at `θ` and when `fisherInfo P θ = ∞`. -/
@[simp]
theorem fisherInfo_map_measurableEquiv (P : ℝ → Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) (θ : ℝ) :
    fisherInfo (fun t ↦ (P t).map e) θ = fisherInfo P θ := by
  by_cases h : ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u
  · obtain ⟨u, hu⟩ := h
    exact hu.fisherInfo_map_measurableEquiv e
  · rw [fisherInfo_of_not_exists_hasScoreAt h]
    refine fisherInfo_of_not_exists_hasScoreAt fun ⟨v, hv⟩ ↦ h ?_
    have hback := hv.map_measurableEquiv e.symm
    have hfam : (fun t ↦ ((P t).map e).map e.symm) =ᶠ[𝓝 θ] P :=
      Eventually.of_forall fun t ↦ by
        dsimp only
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    have hθ : ((P θ).map e).map e.symm = P θ := hfam.self_of_nhds
    exact ⟨hθ ▸ scoreMapMeasurableEquiv ((P θ).map e) e.symm v,
      (hasScoreAt_congr_nhds hfam hθ _).mp hback⟩

end MeasurableEquivInvariance

/-! ### Heterogeneous Product Helper and One-Dimensional Gaussian Mean Curves -/

section OneDimensionalGaussian

private lemma memLp_pi_sum_hetero {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {P : ι → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i)) :
    MemLp (fun ω : ι → Ω ↦ ∑ i : ι, u i (ω i)) 2 (Measure.pi fun i ↦ P i θ) := by
  classical
  have : ∀ i, IsProbabilityMeasure (P i θ) := fun i ↦ (hP i).isProbabilityMeasure
  suffices ∀ s : Finset ι,
      MemLp (fun ω : ι → Ω ↦ ∑ i ∈ s, u i (ω i)) 2 (Measure.pi fun i ↦ P i θ) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      exact (((Lp.memLp (u i)).comp_measurePreserving
        (measurePreserving_eval (fun j ↦ P j θ) i)).add ih).ae_eq
          (ae_of_all _ fun _ ↦ by simp [Finset.sum_insert hi])

private lemma hasScoreAt_pi_hetero_equiv {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [Fintype α] [Fintype β] {P : β → ℝ → Measure Ω} {θ : ℝ} {u : ∀ j, Lp ℝ 2 (P j θ)}
    (hP : ∀ j, HasScoreAt (P j) θ (u j)) (e : α ≃ β)
    (ih : HasScoreAt (fun t ↦ Measure.pi fun i : α ↦ P (e i) t) θ
      ((memLp_pi_sum_hetero fun i : α ↦ hP (e i)).toLp (fun ω ↦ ∑ i : α, u (e i) (ω i)))) :
    HasScoreAt (fun t ↦ Measure.pi fun j : β ↦ P j t) θ
      ((memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ j : β, u j (ω j))) ∧
    fisherInfo (fun t ↦ Measure.pi fun j : β ↦ P j t) θ =
      fisherInfo (fun t ↦ Measure.pi fun i : α ↦ P (e i) t) θ := by
  have : ∀ j, IsProbabilityMeasure (P j θ) := fun j ↦ (hP j).isProbabilityMeasure
  let em : (α → Ω) ≃ᵐ (β → Ω) := MeasurableEquiv.piCongrLeft (fun _ : β ↦ Ω) e
  have hw_score := ih.map_measurableEquiv em
  have h_fam : (fun t ↦ (Measure.pi fun i : α ↦ P (e i) t).map em) =ᶠ[𝓝 θ]
      fun t ↦ Measure.pi fun j : β ↦ P j t := by
    filter_upwards [eventually_all.mpr fun j : β ↦ (hP j).eventually_nhds_isProbabilityMeasure]
      with s hs
    have : ∀ j, IsProbabilityMeasure (P j s) := hs
    exact Measure.pi_map_piCongrLeft e (fun j : β ↦ P j s)
  have hθ_eq : (Measure.pi fun i : α ↦ P (e i) θ).map em = Measure.pi fun j : β ↦ P j θ :=
    h_fam.self_of_nhds
  have hfi : fisherInfo (fun t ↦ Measure.pi fun j : β ↦ P j t) θ =
      fisherInfo (fun t ↦ Measure.pi fun i : α ↦ P (e i) t) θ := by
    rw [← fisherInfo_congr_nhds h_fam, ih.fisherInfo_map_measurableEquiv em]
  refine ⟨hw_score.congr_nhds h_fam ?_, hfi⟩
  let u_sum := (memLp_pi_sum_hetero fun i : α ↦ hP (e i)).toLp
    (fun x : α → Ω ↦ ∑ i : α, u (e i) (x i))
  have hmp := measurePreserving_symm_map (Measure.pi fun i : α ↦ P (e i) θ) em
  have hpull : (fun ω : β → Ω ↦ u_sum (em.symm ω)) =ᵐ[(Measure.pi fun i : α ↦ P (e i) θ).map em]
      fun ω : β → Ω ↦ ∑ j : β, u j (ω j) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_pi_sum_hetero fun i : α ↦ hP (e i)))] with ω hω
    change u_sum (em.symm ω) = ∑ i : α, u (e i) (em.symm ω i) at hω
    have hsymm_i : ∀ i : α, em.symm ω i = ω (e i) := fun _ ↦ rfl
    rw [hω, Finset.sum_congr rfl fun i _ ↦ congrArg (u (e i)) (hsymm_i i)]
    exact e.sum_comp fun j ↦ u j (ω j)
  let g_rhs : (β → Ω) → ℝ := (memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ j : β, u j (ω j))
  have hrhs : (fun ω : β → Ω ↦ ∑ j : β, u j (ω j)) =ᵐ[(Measure.pi fun i : α ↦ P (e i) θ).map em]
      g_rhs := by
    rw [hθ_eq]; exact (MemLp.coeFn_toLp (memLp_pi_sum_hetero hP)).symm
  exact (coeFn_scoreMapMeasurableEquiv _ em u_sum).trans (hpull.trans hrhs)

private lemma hasScoreAt_pi_hetero_option {Ω : Type*} [MeasurableSpace Ω] {α : Type*} [Fintype α]
    {P : Option α → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i))
    (ih : HasScoreAt (fun t ↦ Measure.pi fun a : α ↦ P (some a) t) θ
      ((memLp_pi_sum_hetero fun a : α ↦ hP (some a)).toLp
        (fun ω ↦ ∑ a : α, u (some a) (ω a)))) :
    HasScoreAt (fun t ↦ Measure.pi fun i : Option α ↦ P i t) θ
      ((memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ i : Option α, u i (ω i))) ∧
    fisherInfo (fun t ↦ Measure.pi fun i : Option α ↦ P i t) θ =
      fisherInfo (fun t ↦ Measure.pi fun a : α ↦ P (some a) t) θ +
        fisherInfo (P none) θ := by
  have : ∀ i, IsProbabilityMeasure (P i θ) := fun i ↦ (hP i).isProbabilityMeasure
  let em : ((α → Ω) × Ω) ≃ᵐ (Option α → Ω) :=
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option α ↦ Ω)).symm
  have hprod := ih.prod (hP none)
  have hw_score := hprod.map_measurableEquiv em
  have h_fam : (fun t ↦ ((Measure.pi fun a : α ↦ P (some a) t).prod (P none t)).map em) =ᶠ[𝓝 θ]
      fun t ↦ Measure.pi fun i : Option α ↦ P i t := by
    filter_upwards [eventually_all.mpr fun i : Option α ↦
      (hP i).eventually_nhds_isProbabilityMeasure] with s hs
    have : ∀ i, IsProbabilityMeasure (P i s) := hs
    exact Measure.pi_map_piOptionEquivProd (fun i : Option α ↦ P i s)
  have hθ_eq : ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)).map em =
      Measure.pi fun i : Option α ↦ P i θ := h_fam.self_of_nhds
  have hfi : fisherInfo (fun t ↦ Measure.pi fun i : Option α ↦ P i t) θ =
      fisherInfo (fun t ↦ Measure.pi fun a : α ↦ P (some a) t) θ + fisherInfo (P none) θ := by
    rw [← fisherInfo_congr_nhds h_fam, hprod.fisherInfo_map_measurableEquiv em,
      ih.fisherInfo_prod (hP none)]
  refine ⟨hw_score.congr_nhds h_fam ?_, hfi⟩
  let u_sum := (memLp_pi_sum_hetero fun a : α ↦ hP (some a)).toLp
    (fun x : α → Ω ↦ ∑ a : α, u (some a) (x a))
  let u_prod := (ih.memLp_prod_add (hP none)).toLp
    (fun z : (α → Ω) × Ω ↦ u_sum z.1 + u none z.2)
  have hmp := measurePreserving_symm_map
    ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)) em
  have hprod_ae : (u_prod : ((α → Ω) × Ω) → ℝ) =ᵐ[
      (Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)]
      fun z ↦ (∑ a : α, u (some a) (z.1 a)) + u none z.2 := by
    filter_upwards [MemLp.coeFn_toLp (ih.memLp_prod_add (hP none)),
      measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (memLp_pi_sum_hetero fun a : α ↦ hP (some a)))] with z hz₁ hz₂
    rw [hz₁]; exact congrArg (· + u none z.2) hz₂
  have hpull : (fun ω : Option α → Ω ↦ u_prod (em.symm ω)) =ᵐ[
      ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)).map em]
      fun ω : Option α → Ω ↦ ∑ i : Option α, u i (ω i) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hprod_ae] with ω hω
    change u_prod (em.symm ω) = (∑ a : α, u (some a) ((em.symm ω).1 a)) + u none (em.symm ω).2
      at hω
    rw [hω]
    have h1 : ∀ a : α, (em.symm ω).1 a = ω (some a) := fun _ ↦ rfl
    have h2 : (em.symm ω).2 = ω none := rfl
    rw [Finset.sum_congr rfl fun a _ ↦ congrArg (u (some a)) (h1 a), h2, Fintype.sum_option,
      add_comm]
  let g_rhs_opt : (Option α → Ω) → ℝ :=
    (memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ i : Option α, u i (ω i))
  have hrhs : (fun ω : Option α → Ω ↦ ∑ i : Option α, u i (ω i)) =ᵐ[
      ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)).map em] g_rhs_opt := by
    rw [hθ_eq]; exact (MemLp.coeFn_toLp (memLp_pi_sum_hetero hP)).symm
  exact (coeFn_scoreMapMeasurableEquiv _ em u_prod).trans (hpull.trans hrhs)

private lemma hasScoreAt_pi_hetero_fin {Ω : Type*} [MeasurableSpace Ω] : ∀ (n : ℕ)
    {P : Fin n → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i)),
    HasScoreAt (fun t ↦ Measure.pi fun i : Fin n ↦ P i t) θ
      ((memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ i : Fin n, u i (ω i))) ∧
    fisherInfo (fun t ↦ Measure.pi fun i : Fin n ↦ P i t) θ =
      ∑ i : Fin n, fisherInfo (P i) θ
  | 0, P, θ, u, hP => by
      have h_fam : (fun _ : ℝ ↦ Measure.dirac (Fin.elim0 : Fin 0 → Ω)) =ᶠ[𝓝 θ]
          fun t ↦ Measure.pi fun i : Fin 0 ↦ P i t :=
        Eventually.of_forall fun t ↦ (Measure.pi_of_empty (fun i : Fin 0 ↦ P i t) Fin.elim0).symm
      have hθ_eq : Measure.dirac (Fin.elim0 : Fin 0 → Ω) = Measure.pi fun i : Fin 0 ↦ P i θ :=
        h_fam.self_of_nhds
      have hrhs : (0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.dirac (Fin.elim0 : Fin 0 → Ω)]
          (memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ i : Fin 0, u i (ω i)) := by
        rw [hθ_eq]
        filter_upwards [MemLp.coeFn_toLp (memLp_pi_sum_hetero hP)] with ω hω
        rw [hω]; simp
      refine ⟨(HasScoreAt.const (Measure.dirac (Fin.elim0 : Fin 0 → Ω)) θ).congr_nhds h_fam
        ((Lp.coeFn_zero ℝ 2 _).trans hrhs), ?_⟩
      rw [← fisherInfo_congr_nhds h_fam, fisherInfo_const]; simp
  | n + 1, P, θ, u, hP => by
      let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
      obtain ⟨ih_s, ih_f⟩ := hasScoreAt_pi_hetero_fin n (fun a : Fin n ↦ hP (e (some a)))
      obtain ⟨hopt_s, hopt_f⟩ := hasScoreAt_pi_hetero_option (fun o : Option (Fin n) ↦ hP (e o))
        ih_s
      obtain ⟨hfin_s, hfin_f⟩ := hasScoreAt_pi_hetero_equiv hP e hopt_s
      refine ⟨hfin_s, ?_⟩
      rw [hfin_f, hopt_f, ih_f, ← e.sum_comp (fun j ↦ fisherInfo (P j) θ), Fintype.sum_option,
        add_comm]

private lemma hasScoreAt_and_fisherInfo_pi_hetero {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {P : ι → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i)) :
    HasScoreAt (fun t ↦ Measure.pi fun i : ι ↦ P i t) θ
      ((memLp_pi_sum_hetero hP).toLp (fun ω ↦ ∑ i : ι, u i (ω i))) ∧
    fisherInfo (fun t ↦ Measure.pi fun i : ι ↦ P i t) θ = ∑ i : ι, fisherInfo (P i) θ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨hs, hf⟩ := hasScoreAt_pi_hetero_fin (Fintype.card ι) (fun k ↦ hP (e k))
  obtain ⟨hs', hf'⟩ := hasScoreAt_pi_hetero_equiv hP e hs
  exact ⟨hs', hf'.trans (hf.trans (e.sum_comp fun i ↦ fisherInfo (P i) θ))⟩

/-- Pointwise score function $x \mapsto m' (x - m) / v$ of a one-dimensional Gaussian curve with
instantaneous mean $m$, mean derivative $m'$, and variance $v$. -/
def gaussianRealMeanScoreFun (m m' : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  m' * (x - m) / (v : ℝ)

/-- Definitional equality for `gaussianRealMeanScoreFun`. -/
lemma gaussianRealMeanScoreFun_def (m m' : ℝ) (v : ℝ≥0) :
    gaussianRealMeanScoreFun m m' v = fun x ↦ m' * (x - m) / (v : ℝ) := by rfl

/-- Evaluation of `gaussianRealMeanScoreFun m m' v` at `x`. -/
@[simp, grind =]
theorem gaussianRealMeanScoreFun_apply (m m' : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianRealMeanScoreFun m m' v x = m' * (x - m) / (v : ℝ) := by rfl

/-- `gaussianRealMeanScoreFun m m' v` belongs to $L^2(\mathcal{N}(m, v))$ for every $m, m' \in
\mathbb{R}$ and $v \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_gaussianRealMeanScoreFun (m m' : ℝ) (v : ℝ≥0) :
    MemLp (gaussianRealMeanScoreFun m m' v) 2 (gaussianReal m v) := by
  have hid : MemLp (fun x : ℝ ↦ x - m) 2 (gaussianReal m v) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal m v)).sub (memLp_const m)
  exact (hid.const_mul (m' / (v : ℝ))).ae_eq
    (ae_of_all _ fun x ↦ by simp [gaussianRealMeanScoreFun_apply]; ring)

/-- The $L^2(\mathcal{N}(m, v))$ score element corresponding to `gaussianRealMeanScoreFun`. -/
def gaussianRealMeanScore (m m' : ℝ) (v : ℝ≥0) : Lp ℝ 2 (gaussianReal m v) :=
  (memLp_gaussianRealMeanScoreFun m m' v).toLp (gaussianRealMeanScoreFun m m' v)

/-- Definitional equality for `gaussianRealMeanScore`. -/
lemma gaussianRealMeanScore_def (m m' : ℝ) (v : ℝ≥0) :
    gaussianRealMeanScore m m' v =
      (memLp_gaussianRealMeanScoreFun m m' v).toLp (gaussianRealMeanScoreFun m m' v) := by rfl

/-- Almost-everywhere evaluation of `gaussianRealMeanScore m m' v`. -/
theorem coeFn_gaussianRealMeanScore (m m' : ℝ) (v : ℝ≥0) :
    (gaussianRealMeanScore m m' v : ℝ → ℝ) =ᵐ[gaussianReal m v]
      fun x ↦ m' * (x - m) / (v : ℝ) :=
  (memLp_gaussianRealMeanScoreFun m m' v).coeFn_toLp

private def scaleRealMeasurableEquiv (σ : ℝ) (hσ : σ ≠ 0) : ℝ ≃ᵐ ℝ where
  toFun x := σ * x
  invFun y := σ⁻¹ * y
  left_inv x := inv_mul_cancel_left₀ hσ x
  right_inv y := mul_inv_cancel_left₀ hσ y
  measurable_toFun := measurable_const.mul measurable_id
  measurable_invFun := measurable_const.mul measurable_id

/-- Quadratic-mean differentiability of a smooth one-dimensional Gaussian mean curve
$t \mapsto \mathcal{N}(\mu(t), v)$ with positive variance $v \neq 0$: if $\mu$ has derivative
$\mu'$ at $\theta$, then the parametric score at $\theta$ is `gaussianRealMeanScore (μ θ) μ' v`
(almost everywhere equal to $x \mapsto \mu' (x - \mu(\theta)) / v$). -/
theorem hasScoreAt_gaussianReal_mean {μ : ℝ → ℝ} {μ' θ : ℝ} {v : ℝ≥0}
    (hμ : HasDerivAt μ μ' θ) (hv : v ≠ 0) :
    HasScoreAt (fun t ↦ gaussianReal (μ t) v) θ (gaussianRealMeanScore (μ θ) μ' v) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let σ : ℝ := √(v : ℝ)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  let e : ℝ ≃ᵐ ℝ := scaleRealMeasurableEquiv σ hσ_ne
  have he_map : ∀ t : ℝ, (gaussianReal (σ⁻¹ * μ t) 1).map e = gaussianReal (μ t) v := fun t ↦ by
    change (gaussianReal (σ⁻¹ * μ t) 1).map (σ * ·) = gaussianReal (μ t) v
    rw [gaussianReal_map_const_mul, mul_inv_cancel_left₀ hσ_ne]
    congr 1; ext; simp [hσ_sq]
  have hbase := HasScoreAt.comp_hasDerivAt (P := fun r ↦ gaussianReal r 1)
    (φ := fun t ↦ σ⁻¹ * μ t)
    (PaperLib.ProbabilityTheory.hasScoreAt_gaussianReal_one (σ⁻¹ * μ θ)) (hμ.const_mul σ⁻¹)
  have hpush := hbase.map_measurableEquiv e
  refine hpush.congr_nhds (Eventually.of_forall he_map) ?_
  let u₁ : Lp ℝ 2 (gaussianReal (σ⁻¹ * μ θ) 1) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal (σ⁻¹ * μ θ) 1) |>.sub
      (memLp_const (σ⁻¹ * μ θ))).toLp (fun x ↦ x - σ⁻¹ * μ θ)
  let v₁ : Lp ℝ 2 (gaussianReal (σ⁻¹ * μ θ) 1) := (σ⁻¹ * μ') • u₁
  have hu₁_ae : (v₁ : ℝ → ℝ) =ᵐ[gaussianReal (σ⁻¹ * μ θ) 1]
      fun x ↦ (σ⁻¹ * μ') * (x - σ⁻¹ * μ θ) := by
    filter_upwards [Lp.coeFn_smul (σ⁻¹ * μ') u₁,
      MemLp.coeFn_toLp (IsGaussian.memLp_two_id (μ := gaussianReal (σ⁻¹ * μ θ) 1) |>.sub
        (memLp_const (σ⁻¹ * μ θ)))] with x hx₁ hx₂
    change u₁ x = x - σ⁻¹ * μ θ at hx₂
    exact hx₁.trans (by rw [Pi.smul_apply, smul_eq_mul, hx₂])
  have hmp := measurePreserving_symm_map (gaussianReal (σ⁻¹ * μ θ) 1) e
  have hpull : (scoreMapMeasurableEquiv (gaussianReal (σ⁻¹ * μ θ) 1) e v₁ :
      ℝ → ℝ) =ᵐ[(gaussianReal (σ⁻¹ * μ θ) 1).map e]
      fun y ↦ μ' * (y - μ θ) / (v : ℝ) := by
    filter_upwards [coeFn_scoreMapMeasurableEquiv _ e v₁,
      hmp.quasiMeasurePreserving.ae_eq_comp hu₁_ae] with y hy₁ hy₂
    dsimp only [Function.comp_apply] at hy₂
    have he_symm : e.symm y = σ⁻¹ * y := rfl
    rw [hy₁, hy₂, he_symm, ← hσ_sq]
    field_simp [hσ_ne]
  have hrhs : (fun y ↦ μ' * (y - μ θ) / (v : ℝ)) =ᵐ[(gaussianReal (σ⁻¹ * μ θ) 1).map e]
      gaussianRealMeanScore (μ θ) μ' v := by
    rw [he_map θ]
    exact (coeFn_gaussianRealMeanScore (μ θ) μ' v).symm
  exact hpull.trans hrhs

/-- Fisher information of a smooth one-dimensional Gaussian mean curve
$t \mapsto \mathcal{N}(\mu(t), v)$ with $v \neq 0$:
$I(\theta) = (\mu')^2 / v$. -/
theorem fisherInfo_gaussianReal_mean {μ : ℝ → ℝ} {μ' θ : ℝ} {v : ℝ≥0}
    (hμ : HasDerivAt μ μ' θ) (hv : v ≠ 0) :
    fisherInfo (fun t ↦ gaussianReal (μ t) v) θ = ENNReal.ofReal (μ' ^ 2 / (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let σ : ℝ := √(v : ℝ)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  let e : ℝ ≃ᵐ ℝ := scaleRealMeasurableEquiv σ hσ_ne
  have he_map : (fun t ↦ (gaussianReal (σ⁻¹ * μ t) 1).map e) =
      fun t ↦ gaussianReal (μ t) v := funext fun t ↦ by
    change (gaussianReal (σ⁻¹ * μ t) 1).map (σ * ·) = gaussianReal (μ t) v
    rw [gaussianReal_map_const_mul, mul_inv_cancel_left₀ hσ_ne]
    congr 1; ext; simp [hσ_sq]
  rw [← he_map, fisherInfo_map_measurableEquiv,
    HasScoreAt.fisherInfo_comp_hasDerivAt (P := fun r ↦ gaussianReal r 1)
      (φ := fun t ↦ σ⁻¹ * μ t)
      (PaperLib.ProbabilityTheory.hasScoreAt_gaussianReal_one (σ⁻¹ * μ θ)) (hμ.const_mul σ⁻¹),
    PaperLib.ProbabilityTheory.fisherInfo_gaussianReal_one, mul_one]
  congr 1
  rw [← hσ_sq]
  field_simp [hσ_ne]

end OneDimensionalGaussian

/-! ### Isotropic Real Multivariate Gaussian Mean Curves -/

section IsotropicMultivariateGaussian

/-- Pointwise score function $y \mapsto \langle m', y - m \rangle_{\mathbb{R}} / v$ of an isotropic
multivariate Gaussian family with mean $m$, mean velocity $m'$, and scalar variance $v$. -/
def isotropicGaussianScoreFun {ι : Type*} [Fintype ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪m', y - m⟫_ℝ / v

/-- Definitional equality for `isotropicGaussianScoreFun`. -/
lemma isotropicGaussianScoreFun_def {ι : Type*} [Fintype ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) :
    isotropicGaussianScoreFun m m' v = fun y ↦ ⟪m', y - m⟫_ℝ / v := by rfl

/-- Evaluation of `isotropicGaussianScoreFun m m' v` at `y`. -/
@[simp, grind =]
theorem isotropicGaussianScoreFun_apply {ι : Type*} [Fintype ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) (y : EuclideanSpace ℝ ι) :
    isotropicGaussianScoreFun m m' v y = ⟪m', y - m⟫_ℝ / v := by rfl

/-- `isotropicGaussianScoreFun m m' v` belongs to $L^2(\mathcal{N}(m, v I_\iota))$. -/
theorem memLp_isotropicGaussianScoreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) :
    MemLp (isotropicGaussianScoreFun m m' v) 2
      (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))) := by
  have hlin : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪m', y⟫_ℝ) 2
      (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))) :=
    IsGaussian.memLp_dual (multivariateGaussian m (v • (1 : Matrix ι ι ℝ)))
      (innerSL ℝ m') 2 (by norm_num)
  have hsub : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪m', y - m⟫_ℝ) 2
      (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))) :=
    (hlin.sub (memLp_const ⟪m', m⟫_ℝ)).ae_eq (ae_of_all _ fun y ↦ by simp [inner_sub_right])
  exact (hsub.const_mul v⁻¹).ae_eq (ae_of_all _ fun y ↦ by
    simp [isotropicGaussianScoreFun_apply, div_eq_inv_mul])

/-- The $L^2(\mathcal{N}(m, v I_\iota))$ score element corresponding to
`isotropicGaussianScoreFun`. -/
def isotropicGaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) :
    Lp ℝ 2 (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))) :=
  (memLp_isotropicGaussianScoreFun m m' v).toLp (isotropicGaussianScoreFun m m' v)

/-- Definitional equality for `isotropicGaussianScore`. -/
lemma isotropicGaussianScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) :
    isotropicGaussianScore m m' v =
      (memLp_isotropicGaussianScoreFun m m' v).toLp (isotropicGaussianScoreFun m m' v) := by rfl

/-- Almost-everywhere evaluation of `isotropicGaussianScore m m' v`. -/
theorem coeFn_isotropicGaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : EuclideanSpace ℝ ι) (v : ℝ) :
    (isotropicGaussianScore m m' v : EuclideanSpace ℝ ι → ℝ) =ᵐ[
      multivariateGaussian m (v • (1 : Matrix ι ι ℝ))]
      fun y ↦ ⟪m', y - m⟫_ℝ / v :=
  (memLp_isotropicGaussianScoreFun m m' v).coeFn_toLp

private lemma multivariateGaussian_smul_one_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i : ι ↦ gaussianReal (m i) ⟨v, hv.le⟩).map
        (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv := by
  let σ : ℝ := √v
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hpi : (Measure.pi fun i : ι ↦ gaussianReal (σ⁻¹ * m i) 1).map (fun x i ↦ σ * x i) =
      Measure.pi fun i : ι ↦ gaussianReal (m i) ⟨v, hv.le⟩ := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    congr 1; ext i s _hs
    rw [gaussianReal_map_const_mul, mul_inv_cancel_left₀ hσ_ne]
    have hv_eq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = ⟨v, hv.le⟩ := by
      ext; simp [hσ_sq]; rfl
    rw [hv_eq]
  have he_coe : ((EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv :
      (ι → ℝ) → EuclideanSpace ℝ ι) = WithLp.toLp 2 := rfl
  rw [he_coe, ← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  have hscale := TauCeti.Probability.map_add_smul_multivariateGaussian (σ⁻¹ • m)
    (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef 0 σ
  rw [zero_add, smul_inv_smul₀ hσ_ne, hσ_sq] at hscale
  rw [← hscale, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x i
  simp

/-- Quadratic-mean differentiability of an isotropic multivariate Gaussian curve
$t \mapsto \mathcal{N}(\mu(t), v I_\iota)$ with $v > 0$ under coordinatewise differentiability
$\frac{\mathrm{d}}{\mathrm{d}t} \mu_i(\theta) = \mu'_i$. -/
theorem hasScoreAt_multivariateGaussian_isotropic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι} {θ v : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hv : 0 < v) :
    HasScoreAt (fun t ↦ multivariateGaussian (μ t) (v • (1 : Matrix ι ι ℝ))) θ
      (isotropicGaussianScore (μ θ) μ' v) := by
  let vnn : ℝ≥0 := ⟨v, hv.le⟩
  have hvnn : vnn ≠ 0 := fun h0 ↦ hv.ne' (congrArg NNReal.toReal h0)
  have h1d : ∀ i : ι, HasScoreAt (fun t ↦ gaussianReal (μ t i) vnn) θ
      (gaussianRealMeanScore (μ θ i) (μ' i) vnn) :=
    fun i ↦ hasScoreAt_gaussianReal_mean (hμ i) hvnn
  obtain ⟨hpi_s, _⟩ := hasScoreAt_and_fisherInfo_pi_hetero h1d
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hpush := hpi_s.map_measurableEquiv e
  have hfam : (fun t ↦ (Measure.pi fun i : ι ↦ gaussianReal (μ t i) vnn).map e) =
      fun t ↦ multivariateGaussian (μ t) (v • (1 : Matrix ι ι ℝ)) :=
    funext fun t ↦ (multivariateGaussian_smul_one_eq_map_pi (μ t) hv).symm
  refine hpush.congr_nhds (Eventually.of_forall fun t ↦ congrFun hfam t) ?_
  let upi := (memLp_pi_sum_hetero h1d).toLp
    (fun x : ι → ℝ ↦ ∑ i : ι, gaussianRealMeanScore (μ θ i) (μ' i) vnn (x i))
  have hcoord : ∀ᶠ x in ae (Measure.pi fun j : ι ↦ gaussianReal (μ θ j) vnn),
      ∀ i : ι, gaussianRealMeanScore (μ θ i) (μ' i) vnn (x i) = μ' i * (x i - μ θ i) / v :=
    eventually_all.mpr fun i ↦
      (measurePreserving_eval (fun j : ι ↦ gaussianReal (μ θ j) vnn)
        i).quasiMeasurePreserving.ae_eq_comp (coeFn_gaussianRealMeanScore (μ θ i) (μ' i) vnn)
  have hupi_ae : (upi : (ι → ℝ) → ℝ) =ᵐ[Measure.pi fun i : ι ↦ gaussianReal (μ θ i) vnn]
      fun x : ι → ℝ ↦ ∑ i : ι, μ' i * (x i - μ θ i) / v := by
    filter_upwards [MemLp.coeFn_toLp (memLp_pi_sum_hetero h1d), hcoord] with x hx₁ hx₂
    rw [hx₁]
    exact Finset.sum_congr rfl fun i _ ↦ hx₂ i
  have hmp := measurePreserving_symm_map (Measure.pi fun i : ι ↦ gaussianReal (μ θ i) vnn) e
  have hpull : (scoreMapMeasurableEquiv _ e upi : EuclideanSpace ℝ ι → ℝ) =ᵐ[
      (Measure.pi fun i : ι ↦ gaussianReal (μ θ i) vnn).map e]
      fun y : EuclideanSpace ℝ ι ↦ ⟪μ', y - μ θ⟫_ℝ / v := by
    filter_upwards [coeFn_scoreMapMeasurableEquiv _ e upi,
      hmp.quasiMeasurePreserving.ae_eq_comp hupi_ae] with y hy₁ hy₂
    dsimp only [Function.comp_apply] at hy₂
    have hsymm : ∀ i : ι, e.symm y i = y i := fun _ ↦ rfl
    rw [hy₁, hy₂, PiLp.inner_apply, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm i]
    simp [mul_comm]
  have hrhs : (fun y : EuclideanSpace ℝ ι ↦ ⟪μ', y - μ θ⟫_ℝ / v) =ᵐ[
      (Measure.pi fun i : ι ↦ gaussianReal (μ θ i) vnn).map e]
      isotropicGaussianScore (μ θ) μ' v := by
    rw [congrFun hfam θ]
    exact (coeFn_isotropicGaussianScore (μ θ) μ' v).symm
  exact hpull.trans hrhs

/-- Fisher information of an isotropic multivariate Gaussian curve
$t \mapsto \mathcal{N}(\mu(t), v I_\iota)$ with $v > 0$:
$I(\theta) = \|\mu'\|^2 / v$. -/
theorem fisherInfo_multivariateGaussian_isotropic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι} {θ v : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hv : 0 < v) :
    fisherInfo (fun t ↦ multivariateGaussian (μ t) (v • (1 : Matrix ι ι ℝ))) θ =
      ENNReal.ofReal (‖μ'‖ ^ 2 / v) := by
  let vnn : ℝ≥0 := ⟨v, hv.le⟩
  have hvnn : vnn ≠ 0 := fun h0 ↦ hv.ne' (congrArg NNReal.toReal h0)
  have h1d : ∀ i : ι, HasScoreAt (fun t ↦ gaussianReal (μ t i) vnn) θ
      (gaussianRealMeanScore (μ θ i) (μ' i) vnn) :=
    fun i ↦ hasScoreAt_gaussianReal_mean (hμ i) hvnn
  obtain ⟨_, hpi_f⟩ := hasScoreAt_and_fisherInfo_pi_hetero h1d
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hfam : (fun t ↦ (Measure.pi fun i : ι ↦ gaussianReal (μ t i) vnn).map e) =
      fun t ↦ multivariateGaussian (μ t) (v • (1 : Matrix ι ι ℝ)) :=
    funext fun t ↦ (multivariateGaussian_smul_one_eq_map_pi (μ t) hv).symm
  rw [← hfam, fisherInfo_map_measurableEquiv, hpi_f]
  have hsum_enn : (∑ i : ι, fisherInfo (fun t ↦ gaussianReal (μ t i) vnn) θ) =
      ENNReal.ofReal (∑ i : ι, (μ' i) ^ 2 / v) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) hv.le]
    exact Finset.sum_congr rfl fun i _ ↦ fisherInfo_gaussianReal_mean (hμ i) hvnn
  rw [hsum_enn, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Fréchet-derivative variant of `hasScoreAt_multivariateGaussian_isotropic` taking
`HasDerivAt μ μ' θ` directly in `EuclideanSpace ℝ ι`. -/
theorem hasScoreAt_multivariateGaussian_isotropic_of_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι} {θ v : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hv : 0 < v) :
    HasScoreAt (fun t ↦ multivariateGaussian (μ t) (v • (1 : Matrix ι ι ℝ))) θ
      (isotropicGaussianScore (μ θ) μ' v) :=
  hasScoreAt_multivariateGaussian_isotropic
    (fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ hμ)
    hv

/-- Fréchet-derivative variant of `fisherInfo_multivariateGaussian_isotropic` taking
`HasDerivAt μ μ' θ` directly in `EuclideanSpace ℝ ι`. -/
theorem fisherInfo_multivariateGaussian_isotropic_of_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι} {θ v : ℝ}
    (hμ : HasDerivAt μ μ' θ) (hv : 0 < v) :
    fisherInfo (fun t ↦ multivariateGaussian (μ t) (v • (1 : Matrix ι ι ℝ))) θ =
      ENNReal.ofReal (‖μ'‖ ^ 2 / v) :=
  fisherInfo_multivariateGaussian_isotropic
    (fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ hμ)
    hv

end IsotropicMultivariateGaussian

/-! ### Proper Complex Gaussian Score and Scalar Slepian–Bangs Fisher Information -/

section ProperComplexGaussianScore

private lemma memLp_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {f : α → Ω → ℝ} {p : ℝ≥0∞} {μ : Measure Ω} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      exact ((hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).ae_eq
          (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hi])

/-- Pointwise parametric score function
$z \mapsto \frac{2}{\sigma^2} \sum_{i \in \iota} \mathrm{Re}(\overline{m'_i} (z_i - m_i))$
of a proper circularly symmetric complex Gaussian family $\mathcal{CN}(m, \sigma^2 I_\iota)$. -/
def properComplexGaussianScoreFun {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (σ : ℝ) (z : ι → ℂ) : ℝ :=
  (2 / σ ^ 2) * ∑ i : ι, (star (m' i) * (z i - m i)).re

/-- Definitional equality for `properComplexGaussianScoreFun`. -/
lemma properComplexGaussianScoreFun_def {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (σ : ℝ) :
    properComplexGaussianScoreFun m m' σ =
      fun z ↦ (2 / σ ^ 2) * ∑ i : ι, (star (m' i) * (z i - m i)).re := by rfl

/-- Evaluation of `properComplexGaussianScoreFun m m' σ` at `z`. -/
@[simp, grind =]
theorem properComplexGaussianScoreFun_apply {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (σ : ℝ) (z : ι → ℂ) :
    properComplexGaussianScoreFun m m' σ z =
      (2 / σ ^ 2) * ∑ i : ι, (star (m' i) * (z i - m i)).re := by rfl

/-- `properComplexGaussianScoreFun m m' σ` belongs to
$L^2(\mathcal{CN}(m, \sigma^2 I_\iota))$ for all $m, m' \colon \iota \to \mathbb{C}$ and
$\sigma \in \mathbb{R}$. -/
theorem memLp_properComplexGaussianScoreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (σ : ℝ) :
    MemLp (properComplexGaussianScoreFun m m' σ) 2
      (TauCeti.Probability.properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
  have hsum : MemLp (fun z : ι → ℂ ↦ ∑ i : ι, (star (m' i) * (z i - m i)).re) 2
      (TauCeti.Probability.properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) :=
    memLp_finset_sum_real Finset.univ fun i _ ↦
      Complex.reCLM.comp_memLp'
        (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m _ i 2
          (by norm_num)).sub (memLp_const (m i))).const_mul (star (m' i)))
  exact hsum.const_mul (2 / σ ^ 2)

/-- The $L^2(\mathcal{CN}(m, \sigma^2 I_\iota))$ score element corresponding to
`properComplexGaussianScoreFun`. -/
def properComplexGaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (σ : ℝ) :
    Lp ℝ 2
      (TauCeti.Probability.properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) :=
  (memLp_properComplexGaussianScoreFun m m' σ).toLp (properComplexGaussianScoreFun m m' σ)

/-- Definitional equality for `properComplexGaussianScore`. -/
lemma properComplexGaussianScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (σ : ℝ) :
    properComplexGaussianScore m m' σ =
      (memLp_properComplexGaussianScoreFun m m' σ).toLp
        (properComplexGaussianScoreFun m m' σ) := by rfl

/-- Almost-everywhere evaluation of `properComplexGaussianScore m m' σ`. -/
theorem coeFn_properComplexGaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (σ : ℝ) :
    (properComplexGaussianScore m m' σ : (ι → ℂ) → ℝ) =ᵐ[
      TauCeti.Probability.properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))]
      fun z ↦ (2 / σ ^ 2) * ∑ i : ι, (star (m' i) * (z i - m i)).re :=
  (memLp_properComplexGaussianScoreFun m m' σ).coeFn_toLp

private lemma complexGaussianRealCovariance_smul_one {ι : Type*} [DecidableEq ι]
    (c : ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance ((c : ℂ) • (1 : Matrix ι ι ℂ)) =
      (c / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  ext p q
  cases p with
  | inl i =>
      cases q with
      | inl j => by_cases h : i = j <;> simp [h]
      | inr j => by_cases h : i = j <;> simp [h]
  | inr i =>
      cases q with
      | inl j => by_cases h : i = j <;> simp [h]
      | inr j => by_cases h : i = j <;> simp [h]

private lemma complexGaussianRealCovariance_sq_smul_one {ι : Type*} [DecidableEq ι]
    (σ : ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  rw [← Complex.ofReal_pow]
  exact complexGaussianRealCovariance_smul_one (σ ^ 2)

private lemma hasDerivAt_complexToRealEuclidean_apply {ι : Type*} [Fintype ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (k : ι ⊕ ι) :
    HasDerivAt (fun t ↦ TauCeti.complexToRealEuclidean ι (μ t) k)
      (TauCeti.complexToRealEuclidean ι μ' k) θ := by
  cases k with
  | inl i =>
      simp_rw [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hμ i)
  | inr i =>
      simp_rw [TauCeti.complexToRealEuclidean_apply, Sum.elim_inr]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hμ i)

private lemma inner_complexToRealEuclidean_eq_sum {ι : Type*} [Fintype ι]
    (w₁ w₂ : ι → ℂ) :
    ⟪TauCeti.complexToRealEuclidean ι w₁, TauCeti.complexToRealEuclidean ι w₂⟫_ℝ =
      ∑ i : ι, (star (w₁ i) * w₂ i).re := by
  rw [TauCeti.inner_complexToRealEuclidean, dotProduct, Complex.re_sum]
  rfl

private lemma norm_sq_complexToRealEuclidean {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    ‖TauCeti.complexToRealEuclidean ι w‖ ^ 2 = ∑ i : ι, ‖w i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealEuclidean_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- Quadratic-mean differentiability of a proper circularly symmetric complex Gaussian mean curve
$t \mapsto \mathcal{CN}(\mu(t), \sigma^2 I_\iota)$ with $\sigma \neq 0$: if each coordinate
$t \mapsto \mu_i(t)$ has real derivative $\mu'_i$ at $\theta$, then the parametric score at
$\theta$ is `properComplexGaussianScore (μ θ) μ' σ`, almost everywhere equal to
$z \mapsto \frac{2}{\sigma^2} \sum_{i \in \iota} \mathrm{Re}(\overline{\mu'_i}(z_i -
\mu_i(\theta)))$. -/
theorem hasScoreAt_properComplexGaussianMeasure_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0) :
    HasScoreAt
      (fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)))
      θ (properComplexGaussianScore (μ θ) μ' σ) := by
  have hv : 0 < σ ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hσ) two_pos
  have hreal := hasScoreAt_multivariateGaussian_isotropic
    (μ := fun t ↦ TauCeti.complexToRealEuclidean ι (μ t))
    (μ' := TauCeti.complexToRealEuclidean ι μ')
    (hasDerivAt_complexToRealEuclidean_apply hμ) hv
  let e : EuclideanSpace ℝ (ι ⊕ ι) ≃ᵐ (ι → ℂ) :=
    (TauCeti.complexToRealEuclidean ι).symm.toHomeomorph.toMeasurableEquiv
  have hpush := hreal.map_measurableEquiv e
  have hfam : (fun t ↦ (multivariateGaussian (TauCeti.complexToRealEuclidean ι (μ t))
        ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map e) =
      fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := funext fun t ↦ by
    rw [TauCeti.Probability.properComplexGaussianMeasure_def,
      complexGaussianRealCovariance_sq_smul_one]
    rfl
  refine hpush.congr_nhds (Eventually.of_forall fun t ↦ congrFun hfam t) ?_
  let uR := isotropicGaussianScore (TauCeti.complexToRealEuclidean ι (μ θ))
    (TauCeti.complexToRealEuclidean ι μ') (σ ^ 2 / 2)
  have hmp := measurePreserving_symm_map
    (multivariateGaussian (TauCeti.complexToRealEuclidean ι (μ θ))
      ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))) e
  have hpull : (scoreMapMeasurableEquiv _ e uR : (ι → ℂ) → ℝ) =ᵐ[
      (multivariateGaussian (TauCeti.complexToRealEuclidean ι (μ θ))
        ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map e]
      fun z : ι → ℂ ↦ (2 / σ ^ 2) * ∑ i : ι, (star (μ' i) * (z i - μ θ i)).re := by
    filter_upwards [coeFn_scoreMapMeasurableEquiv _ e uR,
      hmp.quasiMeasurePreserving.ae_eq_comp
        (coeFn_isotropicGaussianScore (TauCeti.complexToRealEuclidean ι (μ θ))
          (TauCeti.complexToRealEuclidean ι μ') (σ ^ 2 / 2))] with z hz₁ hz₂
    dsimp only [Function.comp_apply] at hz₂
    have he_symm : e.symm z = TauCeti.complexToRealEuclidean ι z := rfl
    rw [hz₁, hz₂, he_symm, ← map_sub, inner_complexToRealEuclidean_eq_sum]
    have hsub : ∀ i : ι, (z - μ θ) i = z i - μ θ i := fun _ ↦ rfl
    simp_rw [hsub]
    field_simp [hσ]
  have hrhs : (fun z : ι → ℂ ↦ (2 / σ ^ 2) * ∑ i : ι, (star (μ' i) * (z i - μ θ i)).re) =ᵐ[
      (multivariateGaussian (TauCeti.complexToRealEuclidean ι (μ θ))
        ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map e]
      properComplexGaussianScore (μ θ) μ' σ := by
    rw [congrFun hfam θ]
    exact (coeFn_properComplexGaussianScore (μ θ) μ' σ).symm
  exact hpull.trans hrhs

/-- **Scalar Slepian–Bangs Fisher Information Formula** (Kay, *Fundamentals of Statistical Signal
Processing: Estimation Theory*, 1993): for a smooth mean curve
$t \mapsto \mathcal{CN}(\mu(t), \sigma^2 I_\iota)$ with $\sigma \neq 0$ and coordinatewise real
derivative $\mu'_i = \frac{\mathrm{d}}{\mathrm{d}t}\mu_i(\theta)$, the extended-real Fisher
information equals $\frac{2}{\sigma^2} \sum_{i \in \iota} \|\mu'_i\|^2$. -/
theorem fisherInfo_properComplexGaussianMeasure_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0) :
    fisherInfo
      (fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ =
      ENNReal.ofReal ((2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2) := by
  have hv : 0 < σ ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hσ) two_pos
  let e : EuclideanSpace ℝ (ι ⊕ ι) ≃ᵐ (ι → ℂ) :=
    (TauCeti.complexToRealEuclidean ι).symm.toHomeomorph.toMeasurableEquiv
  have hfam : (fun t ↦ (multivariateGaussian (TauCeti.complexToRealEuclidean ι (μ t))
        ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map e) =
      fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := funext fun t ↦ by
    rw [TauCeti.Probability.properComplexGaussianMeasure_def,
      complexGaussianRealCovariance_sq_smul_one]
    rfl
  rw [← hfam, fisherInfo_map_measurableEquiv,
    fisherInfo_multivariateGaussian_isotropic (hasDerivAt_complexToRealEuclidean_apply hμ) hv,
    norm_sq_complexToRealEuclidean]
  congr 1
  field_simp [hσ]

/-- Real-valued Fisher information `(fisherInfo _ θ).toReal` of an isotropic proper complex
Gaussian mean curve equals `(2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2`. -/
theorem toReal_fisherInfo_properComplexGaussianMeasure_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0) :
    (fisherInfo
      (fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ).toReal =
      (2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2 := by
  rw [fisherInfo_properComplexGaussianMeasure_isotropic hμ hσ,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg zero_le_two (sq_nonneg σ))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]

end ProperComplexGaussianScore

/-! ### Scalar Cramér–Rao Bounds, Local Linear Attainment, and Sharpness Witnesses -/

section CramerRaoAndAttainment

/-- General-sensitivity scalar Cramér–Rao bound for an estimator $T \colon (\iota \to \mathbb{C})
\to \mathbb{R}$ under $P_t = \mathcal{CN}(\mu(t), \sigma^2 I_\iota)$ ($\sigma \neq 0$): if
$\mathbb{E}_{P_t}[T] = g(t)$ on a neighborhood of $\theta$, then
$(g'(\theta))^2 \le \mathrm{Var}_{P_\theta}(T) \cdot \frac{2}{\sigma^2} \sum_i \|\mu'_i\|^2$. -/
theorem sq_deriv_le_variance_properComplexGaussianMeasure_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2
      (TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))))
    (hT_cont : ContinuousAt (fun t ↦ ∫ z, T z ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ)
    {g : ℝ → ℝ}
    (hg : (fun t ↦ ∫ z, T z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =ᶠ[𝓝 θ] g) :
    deriv g θ ^ 2 ≤
      variance T (TauCeti.Probability.properComplexGaussianMeasure (μ θ)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) *
        ((2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2) := by
  have hscore := hasScoreAt_properComplexGaussianMeasure_isotropic hμ hσ
  have hcr := hscore.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont hg
  rwa [toReal_fisherInfo_properComplexGaussianMeasure_isotropic hμ hσ] at hcr

/-- Ratio-form scalar Cramér–Rao variance lower bound for general-sensitivity estimators when
$\sum_{i \in \iota} \|\mu'_i\|^2 \neq 0$. -/
theorem div_le_variance_properComplexGaussianMeasure_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0)
    (hμ' : ∑ i : ι, ‖μ' i‖ ^ 2 ≠ 0)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2
      (TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))))
    (hT_cont : ContinuousAt (fun t ↦ ∫ z, T z ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ)
    {g : ℝ → ℝ}
    (hg : (fun t ↦ ∫ z, T z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =ᶠ[𝓝 θ] g) :
    deriv g θ ^ 2 / ((2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2) ≤
      variance T (TauCeti.Probability.properComplexGaussianMeasure (μ θ)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
  have hsum_pos : 0 < ∑ i : ι, ‖μ' i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hμ'.symm
  have hfi_pos : 0 < (2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2 :=
    mul_pos (div_pos two_pos (sq_pos_of_ne_zero hσ)) hsum_pos
  exact (div_le_iff₀ hfi_pos).mpr
    (sq_deriv_le_variance_properComplexGaussianMeasure_isotropic hμ hσ hT_meas hT_lp hT_cont hg)

/-- Unit-sensitivity scalar Slepian–Bangs Cramér–Rao variance lower bound: if
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=\theta} \mathbb{E}_{P_t}[T] = 1$, then
$(\frac{2}{\sigma^2} \sum_i \|\mu'_i\|^2)^{-1} \le \mathrm{Var}_{P_\theta}(T)$. -/
theorem inv_slepianBangs_le_variance_of_deriv_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2
      (TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))))
    (hT_cont : ContinuousAt (fun t ↦ ∫ z, T z ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ)
    (hderiv : deriv (fun t ↦ ∫ z, T z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ = 1) :
    ((2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2)⁻¹ ≤
      variance T (TauCeti.Probability.properComplexGaussianMeasure (μ θ)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
  have h1 := sq_deriv_le_variance_properComplexGaussianMeasure_isotropic hμ hσ hT_meas hT_lp
    hT_cont EventuallyEq.rfl
  rw [hderiv, one_pow] at h1
  have hfi_nn : 0 ≤ (2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2 :=
    mul_nonneg (div_nonneg zero_le_two (sq_nonneg σ)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hfi_pos : 0 < (2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2 := by
    rcases eq_or_lt_of_le hfi_nn with h0 | hpos
    · rw [← h0, mul_zero] at h1; linarith
    · exact hpos
  rw [← one_div]
  exact (div_le_iff₀ hfi_pos).mpr h1

/-- Locally unbiased scalar Slepian–Bangs Cramér–Rao variance lower bound: if
$\mathbb{E}_{P_t}[T] = t$ for all $t$ in a neighborhood of $\theta$, then
$(\frac{2}{\sigma^2} \sum_i \|\mu'_i\|^2)^{-1} \le \mathrm{Var}_{P_\theta}(T)$. -/
theorem inv_slepianBangs_le_variance_of_unbiased
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ σ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ) (hσ : σ ≠ 0)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2
      (TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))))
    (hT_cont : ContinuousAt (fun t ↦ ∫ z, T z ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ)
    (hunb : ∀ᶠ t in 𝓝 θ, ∫ z, T z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) = t) :
    ((2 / σ ^ 2) * ∑ i : ι, ‖μ' i‖ ^ 2)⁻¹ ≤
      variance T (TauCeti.Probability.properComplexGaussianMeasure (μ θ)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
  have hscore := hasScoreAt_properComplexGaussianMeasure_isotropic hμ hσ
  have hcr := hscore.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  rwa [toReal_fisherInfo_properComplexGaussianMeasure_isotropic hμ hσ, one_div] at hcr

/-- Linear score-based locally unbiased estimator centered at $(m_0, \theta)$ along complex tangent
vector $m'$:
$T(z) = \theta + (\sum_i \|m'_i\|^2)^{-1} \sum_i \mathrm{Re}(\overline{m'_i}(z_i - m_{0,i}))$,
which equals $\theta + I(\theta)^{-1} s_\theta(z)$ independently of $\sigma \neq 0$. -/
def properComplexGaussianLocalEstimator {ι : Type*} [Fintype ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) (z : ι → ℂ) : ℝ :=
  θ + (∑ i : ι, ‖m' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (m' i) * (z i - m₀ i)).re

/-- Definitional equality for `properComplexGaussianLocalEstimator`. -/
lemma properComplexGaussianLocalEstimator_def {ι : Type*} [Fintype ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) :
    properComplexGaussianLocalEstimator m₀ m' θ =
      fun z ↦ θ + (∑ i : ι, ‖m' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (m' i) * (z i - m₀ i)).re := by rfl

/-- Evaluation of `properComplexGaussianLocalEstimator m₀ m' θ` at `z`. -/
@[simp, grind =]
theorem properComplexGaussianLocalEstimator_apply {ι : Type*} [Fintype ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) (z : ι → ℂ) :
    properComplexGaussianLocalEstimator m₀ m' θ z =
      θ + (∑ i : ι, ‖m' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (m' i) * (z i - m₀ i)).re := by rfl

/-- For every $\sigma \neq 0$, `properComplexGaussianLocalEstimator m₀ m' θ` coincides identically
with $\theta + I(\theta)^{-1} s_\theta(z)$. -/
theorem properComplexGaussianLocalEstimator_eq_scoreFun {ι : Type*} [Fintype ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ι → ℂ) :
    properComplexGaussianLocalEstimator m₀ m' θ z =
      θ + ((2 / σ ^ 2) * ∑ i : ι, ‖m' i‖ ^ 2)⁻¹ *
        properComplexGaussianScoreFun m₀ m' σ z := by
  rw [properComplexGaussianLocalEstimator_apply, properComplexGaussianScoreFun_apply]
  field_simp [hσ]

/-- `properComplexGaussianLocalEstimator m₀ m' θ` is Borel-measurable. -/
theorem measurable_properComplexGaussianLocalEstimator {ι : Type*} [Fintype ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) :
    Measurable (properComplexGaussianLocalEstimator m₀ m' θ) := by
  unfold properComplexGaussianLocalEstimator
  refine measurable_const.add (measurable_const.mul ?_)
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Complex.continuous_re.measurable.comp
    (measurable_const.mul ((measurable_pi_apply i).sub measurable_const))

/-- `properComplexGaussianLocalEstimator m₀ m' θ` belongs to $L^2(\mathcal{CN}(m, C))$ for every
mean $m \colon \iota \to \mathbb{C}$ and covariance matrix $C$. -/
theorem memLp_properComplexGaussianLocalEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    MemLp (properComplexGaussianLocalEstimator m₀ m' θ) 2
      (TauCeti.Probability.properComplexGaussianMeasure m C) := by
  have hsum : MemLp (fun z : ι → ℂ ↦ ∑ i : ι, (star (m' i) * (z i - m₀ i)).re) 2
      (TauCeti.Probability.properComplexGaussianMeasure m C) :=
    memLp_finset_sum_real Finset.univ fun i _ ↦
      Complex.reCLM.comp_memLp'
        (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C i 2
          (by norm_num)).sub (memLp_const (m₀ i))).const_mul (star (m' i)))
  exact (memLp_const θ).add (hsum.const_mul (∑ i : ι, ‖m' i‖ ^ 2)⁻¹)

private lemma map_properComplexGaussianLocalEstimator_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) (m : ι → ℂ) (σ : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))).map
        (properComplexGaussianLocalEstimator m₀ m' θ) =
      gaussianReal
        (θ + (∑ i : ι, ‖m' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (m' i) * (m i - m₀ i)).re)
        (NNReal.mk (((∑ i : ι, ‖m' i‖ ^ 2)⁻¹) ^ 2) (sq_nonneg _) *
          ((σ ^ 2 / 2) * ∑ i : ι, ‖m' i‖ ^ 2).toNNReal) := by
  let q : EuclideanSpace ℝ (ι ⊕ ι) := TauCeti.complexToRealEuclidean ι m'
  let x₀ : EuclideanSpace ℝ (ι ⊕ ι) := TauCeti.complexToRealEuclidean ι m₀
  let xm : EuclideanSpace ℝ (ι ⊕ ι) := TauCeti.complexToRealEuclidean ι m
  let c : ℝ := (∑ i : ι, ‖m' i‖ ^ 2)⁻¹
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  have hS : S.PosSemidef :=
    (Matrix.PosDef.one (n := ι ⊕ ι) (R := ℝ)).posSemidef.smul
      (div_nonneg (sq_nonneg σ) zero_le_two)
  have hcomp : properComplexGaussianLocalEstimator m₀ m' θ ∘
        (TauCeti.complexToRealEuclidean ι).symm =
      (fun r : ℝ ↦ (θ - c * ⟪q, x₀⟫_ℝ) + c * r) ∘
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ⟪q, x⟫_ℝ) := by
    ext x
    simp only [Function.comp_apply, properComplexGaussianLocalEstimator_apply]
    have h1 : ∑ i : ι, (star (m' i) * ((TauCeti.complexToRealEuclidean ι).symm x i - m₀ i)).re =
        ⟪q, x - x₀⟫_ℝ := by
      have hx : x = TauCeti.complexToRealEuclidean ι ((TauCeti.complexToRealEuclidean ι).symm x) :=
        ((TauCeti.complexToRealEuclidean ι).apply_symm_apply x).symm
      conv_rhs => rw [hx, ← map_sub, inner_complexToRealEuclidean_eq_sum]
      rfl
    rw [h1, inner_sub_right]
    ring
  rw [TauCeti.Probability.properComplexGaussianMeasure_def,
    complexGaussianRealCovariance_sq_smul_one,
    Measure.map_map (measurable_properComplexGaussianLocalEstimator m₀ m' θ)
      (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable,
    hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_inner_multivariateGaussian xm q hS,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · have hsub : ⟪q, xm⟫_ℝ - ⟪q, x₀⟫_ℝ = ∑ i : ι, (star (m' i) * (m i - m₀ i)).re := by
      rw [← inner_sub_right, ← map_sub, inner_complexToRealEuclidean_eq_sum]
      rfl
    linarith [congrArg (c * ·) hsub]
  · congr 1
    have hquad : ⟪q, S.toEuclideanLin q⟫_ℝ = (σ ^ 2 / 2) * ∑ i : ι, ‖m' i‖ ^ 2 := by
      have hSq : S.toEuclideanLin q = (σ ^ 2 / 2) • q := by simp [S]
      rw [hSq, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_complexToRealEuclidean]
    rw [hquad]

private lemma integral_properComplexGaussianLocalEstimator_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) (m : ι → ℂ) (σ : ℝ) :
    ∫ z, properComplexGaussianLocalEstimator m₀ m' θ z
      ∂TauCeti.Probability.properComplexGaussianMeasure m
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      θ + (∑ i : ι, ‖m' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (m' i) * (m i - m₀ i)).re := by
  have hmap := map_properComplexGaussianLocalEstimator_isotropic m₀ m' θ m σ
  have hid := integral_map (f := fun r : ℝ ↦ r)
    (measurable_properComplexGaussianLocalEstimator m₀ m' θ).aemeasurable
    (continuous_id.aestronglyMeasurable)
    (μ := TauCeti.Probability.properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)))
  rw [← hid, hmap]
  exact integral_id_gaussianReal

private lemma integral_sq_properComplexGaussianLocalEstimator_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m' : ι → ℂ) (θ : ℝ) (m : ι → ℂ) (σ : ℝ) :
    ∫ z, (properComplexGaussianLocalEstimator m₀ m' θ z) ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure m
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (((∑ i : ι, ‖m' i‖ ^ 2)⁻¹) ^ 2 * ((σ ^ 2 / 2) * ∑ i : ι, ‖m' i‖ ^ 2)) +
        (θ + (∑ i : ι, ‖m' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (m' i) * (m i - m₀ i)).re) ^ 2 := by
  have hmap := map_properComplexGaussianLocalEstimator_isotropic m₀ m' θ m σ
  have hsq_meas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ 2)
      ((TauCeti.Probability.properComplexGaussianMeasure m
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))).map (properComplexGaussianLocalEstimator m₀ m' θ)) :=
    (continuous_pow 2).aestronglyMeasurable
  rw [← integral_map (measurable_properComplexGaussianLocalEstimator m₀ m' θ).aemeasurable
    hsq_meas, hmap, TauCeti.Probability.integral_sq_gaussianReal]
  have hnn : 0 ≤ (σ ^ 2 / 2) * ∑ i : ι, ‖m' i‖ ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg σ) zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp [Real.coe_toNNReal _ hnn]

/-- At the design point $m_0$, `properComplexGaussianLocalEstimator m₀ m' θ` is unbiased for
$\theta$. -/
theorem integral_properComplexGaussianLocalEstimator_self
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ m' : ι → ℂ) (θ σ : ℝ) :
    ∫ z, properComplexGaussianLocalEstimator m₀ m' θ z
      ∂TauCeti.Probability.properComplexGaussianMeasure m₀
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) = θ := by
  rw [integral_properComplexGaussianLocalEstimator_isotropic]
  simp

/-- Local unit-sensitivity (first-order local unbiasedness) of
`properComplexGaussianLocalEstimator (μ θ) μ' θ` along $t \mapsto \mathcal{CN}(\mu(t),
\sigma^2 I_\iota)$ whenever $\exists i, \mu'_i \neq 0$. -/
theorem hasDerivAt_integral_properComplexGaussianLocalEstimator
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ)
    (hμ' : ∃ i : ι, μ' i ≠ 0) (σ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z, properComplexGaussianLocalEstimator (μ θ) μ' θ z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) 1 θ := by
  obtain ⟨i₀, hi₀⟩ := hμ'
  have hsum_pos : 0 < ∑ i : ι, ‖μ' i‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
      sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hfun : (fun t ↦ ∫ z, properComplexGaussianLocalEstimator (μ θ) μ' θ z
        ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
          ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =
      fun t ↦ θ + (∑ i : ι, ‖μ' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (μ' i) * (μ t i - μ θ i)).re :=
    funext fun t ↦ integral_properComplexGaussianLocalEstimator_isotropic (μ θ) μ' θ (μ t) σ
  rw [hfun]
  have hterm : ∀ i : ι, HasDerivAt (fun t ↦ (star (μ' i) * (μ t i - μ θ i)).re) (‖μ' i‖ ^ 2) θ := by
    intro i
    have h1 := ((hμ i).sub_const (μ θ i)).const_mul (star (μ' i))
    have h2 : HasDerivAt (fun t ↦ (star (μ' i) * (μ t i - μ θ i)).re)
        (star (μ' i) * μ' i).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h1
    have hval : (star (μ' i) * μ' i).re = ‖μ' i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    rwa [hval] at h2
  have hsum_deriv := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hmul := hsum_deriv.const_mul (∑ i : ι, ‖μ' i‖ ^ 2)⁻¹
  rw [inv_mul_cancel₀ hsum_pos.ne'] at hmul
  simpa using hmul.const_add θ

/-- Continuity of the second moment $t \mapsto \int T(z)^2\,\mathrm{d}P_t(z)$ at $\theta$ for
`T = properComplexGaussianLocalEstimator (μ θ) μ' θ` whenever each $\mu_i$ is continuous at
$\theta$. -/
theorem continuousAt_integral_sq_properComplexGaussianLocalEstimator
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ : ℝ}
    (hμ : ∀ i : ι, ContinuousAt (fun t ↦ μ t i) θ) (σ : ℝ) :
    ContinuousAt (fun t ↦ ∫ z, (properComplexGaussianLocalEstimator (μ θ) μ' θ z) ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) θ := by
  classical
  have hfun : (fun t ↦ ∫ z, (properComplexGaussianLocalEstimator (μ θ) μ' θ z) ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
          ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =
      fun t ↦ (((∑ i : ι, ‖μ' i‖ ^ 2)⁻¹) ^ 2 * ((σ ^ 2 / 2) * ∑ i : ι, ‖μ' i‖ ^ 2)) +
        (θ + (∑ i : ι, ‖μ' i‖ ^ 2)⁻¹ * ∑ i : ι, (star (μ' i) * (μ t i - μ θ i)).re) ^ 2 :=
    funext fun t ↦ integral_sq_properComplexGaussianLocalEstimator_isotropic (μ θ) μ' θ (μ t) σ
  rw [hfun]
  refine continuousAt_const.add (ContinuousAt.pow ?_ 2)
  refine continuousAt_const.add (continuousAt_const.mul ?_)
  suffices ∀ s : Finset ι,
      ContinuousAt (fun t ↦ ∑ i ∈ s, (star (μ' i) * (μ t i - μ θ i)).re) θ from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i r hi ih =>
      have h_one : ContinuousAt (fun t ↦ (star (μ' i) * (μ t i - μ θ i)).re) θ :=
        Complex.continuous_re.continuousAt.comp
          (continuousAt_const.mul ((hμ i).sub continuousAt_const))
      have h_add := ContinuousAt.add h_one ih
      simpa only [Finset.sum_insert hi, Pi.add_def] using h_add

/-- **Exact Cramér–Rao Attainment**: when $\exists i, m'_i \neq 0$ and $\sigma \neq 0$, the
variance of `properComplexGaussianLocalEstimator m₀ m' θ` under
$\mathcal{CN}(m_0, \sigma^2 I_\iota)$ equals the reciprocal Slepian–Bangs Fisher information
$\bigl(\frac{2}{\sigma^2} \sum_{i \in \iota} \|m'_i\|^2\bigr)^{-1}$. -/
theorem variance_properComplexGaussianLocalEstimator
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₀ m' : ι → ℂ} {θ σ : ℝ}
    (hm' : ∃ i : ι, m' i ≠ 0) (hσ : σ ≠ 0) :
    variance (properComplexGaussianLocalEstimator m₀ m' θ)
      (TauCeti.Probability.properComplexGaussianMeasure m₀
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =
      ((2 / σ ^ 2) * ∑ i : ι, ‖m' i‖ ^ 2)⁻¹ := by
  obtain ⟨i₀, hi₀⟩ := hm'
  have hsum_ne : ∑ i : ι, ‖m' i‖ ^ 2 ≠ 0 :=
    (Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖m' i‖) ⟨i₀, Finset.mem_univ i₀,
      sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩).ne'
  have hlp := memLp_properComplexGaussianLocalEstimator m₀ m' θ m₀
    ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))
  rw [variance_eq_integral hlp.aemeasurable]
  have hsub : ∀ z : ι → ℂ,
      properComplexGaussianLocalEstimator m₀ m' θ z -
        ∫ w, properComplexGaussianLocalEstimator m₀ m' θ w
          ∂TauCeti.Probability.properComplexGaussianMeasure m₀
            ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      properComplexGaussianLocalEstimator m₀ m' 0 z := fun z ↦ by
    rw [integral_properComplexGaussianLocalEstimator_self]
    simp [properComplexGaussianLocalEstimator_apply]
  simp_rw [hsub]
  rw [integral_sq_properComplexGaussianLocalEstimator_isotropic]
  simp only [sub_self, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero, sq]
  field_simp [hσ, hsum_ne]

/-- Zero-noise constant-mean edge case: for a constant mean $m_0 \colon \iota \to \mathbb{C}$, the
zero-covariance Dirac family $t \mapsto \mathcal{CN}(m_0, 0)$ has zero Fisher information. -/
theorem fisherInfo_properComplexGaussianMeasure_zero_const
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m₀ : ι → ℂ) (θ : ℝ) :
    fisherInfo (fun _ : ℝ ↦ TauCeti.Probability.properComplexGaussianMeasure m₀ 0) θ = 0 :=
  fisherInfo_const _ θ

/-- Zero-noise singular edge case: when covariance is $0$ ($\sigma = 0$, so
$\mathcal{CN}(\mu(t), 0) = \delta_{\mu(t)}$) and $\mu$ has a nonzero coordinate derivative
$\mu'_{i_0} \neq 0$ at $\theta$, the family fails quadratic-mean differentiability and has infinite
Fisher information $I(\theta) = \infty$. -/
theorem fisherInfo_properComplexGaussianMeasure_zero_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ → ι → ℂ} {μ' : ι → ℂ} {θ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ t i) (μ' i) θ)
    (hμ' : ∃ i : ι, μ' i ≠ 0) :
    fisherInfo (fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t) 0) θ = ∞ := by
  obtain ⟨i₀, hi₀⟩ := hμ'
  refine fisherInfo_of_not_exists_hasScoreAt fun ⟨u, hu⟩ ↦ ?_
  let S : Set (ι → ℂ) := {z | z i₀ = μ θ i₀}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply i₀) measurable_const
  let f : (ι → ℂ) → ℝ := S.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hf_bdd : ∃ M : ℝ, ∀ z, |f z| ≤ M := ⟨1, fun z ↦ by
    by_cases hz : z ∈ S <;> simp [f, hz]⟩
  have hcont : ContinuousAt (fun t ↦ ∫ z, f z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t) 0) θ :=
    (hu.hasDerivAt_integral_of_bdd hf_meas hf_bdd).continuousAt
  have hlim₁ : Tendsto (fun t ↦ ∫ z, f z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t) 0) (𝓝[≠] θ) (𝓝 1) := by
    have hval : ∫ z, f z ∂TauCeti.Probability.properComplexGaussianMeasure (μ θ) 0 = 1 := by
      rw [TauCeti.Probability.properComplexGaussianMeasure_zero,
        integral_dirac' f (μ θ) hf_meas.stronglyMeasurable]
      simp [f, S]
    exact hval ▸ hcont.continuousWithinAt
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hμ i₀))
  have hne_slope : ∀ᶠ t in 𝓝[≠] θ, slope (fun s ↦ μ s i₀) θ t ≠ 0 :=
    hslope.eventually_ne hi₀
  have hlim₀ : Tendsto (fun t ↦ ∫ z, f z
      ∂TauCeti.Probability.properComplexGaussianMeasure (μ t) 0) (𝓝[≠] θ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne_slope] with t ht
    rw [TauCeti.Probability.properComplexGaussianMeasure_zero,
      integral_dirac' f (μ t) hf_meas.stronglyMeasurable]
    have hne_val : μ t i₀ ≠ μ θ i₀ := fun heq ↦ ht (by simp [slope_def_module, heq])
    simp [f, S, hne_val]
  exact one_ne_zero (tendsto_nhds_unique hlim₁ hlim₀)

/-- Concrete non-vacuity and sharpness witness on $\mathbb{C}^2$ (`Fin 2`): along the nonlinear
phase-amplitude curve $\mu(t) = (e^{\mathrm{i} t}, 2 t)$ at $\theta = 0$ with unit covariance
($\sigma = 1$), the Slepian–Bangs Fisher information equals $10$ and the local linear estimator
achieves exact Cramér–Rao equality $\mathrm{Var}_{P_0}(T) = 1 / 10$. -/
theorem exists_properComplexGaussian_fin2_cramerRao_attained :
    ∃ (μ : ℝ → Fin 2 → ℂ) (μ' : Fin 2 → ℂ) (T : (Fin 2 → ℂ) → ℝ),
      (∀ i : Fin 2, HasDerivAt (fun t ↦ μ t i) (μ' i) 0) ∧
      fisherInfo
        (fun t ↦ TauCeti.Probability.properComplexGaussianMeasure (μ t)
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 = 10 ∧
      Measurable T ∧
      (∀ t : ℝ, MemLp T 2
        (TauCeti.Probability.properComplexGaussianMeasure (μ t)
          (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      ContinuousAt (fun t ↦ ∫ z, T z ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 ∧
      ∫ z, T z ∂TauCeti.Probability.properComplexGaussianMeasure (μ 0)
          (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      HasDerivAt (fun t ↦ ∫ z, T z
        ∂TauCeti.Probability.properComplexGaussianMeasure (μ t)
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 ∧
      variance T (TauCeti.Probability.properComplexGaussianMeasure (μ 0)
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 / 10 := by
  let μ : ℝ → Fin 2 → ℂ := fun t ↦ ![Complex.exp ((t : ℂ) * Complex.I), (2 : ℂ) * (t : ℂ)]
  let μ' : Fin 2 → ℂ := ![Complex.I, 2]
  have hμ : ∀ i : Fin 2, HasDerivAt (fun t ↦ μ t i) (μ' i) 0 := by
    intro i
    fin_cases i
    · have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I
      simpa [μ, μ'] using HasDerivAt.cexp h1
    · simpa [μ, μ'] using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (2 : ℂ)
  have hsum : ∑ i : Fin 2, ‖μ' i‖ ^ 2 = 5 := by
    simp [Fin.sum_univ_two, μ']
    norm_num
  have hμ' : ∃ i : Fin 2, μ' i ≠ 0 := ⟨0, by simp [μ']⟩
  have hfi := fisherInfo_properComplexGaussianMeasure_isotropic (σ := 1) hμ one_ne_zero
  have hcont := continuousAt_integral_sq_properComplexGaussianLocalEstimator
    (μ' := μ') (fun i ↦ (hμ i).continuousAt) 1
  have hint := integral_properComplexGaussianLocalEstimator_self (μ 0) μ' 0 1
  have hder := hasDerivAt_integral_properComplexGaussianLocalEstimator hμ hμ' 1
  have hvar := variance_properComplexGaussianLocalEstimator (m₀ := μ 0) (θ := 0) (σ := 1)
    hμ' one_ne_zero
  simp only [Complex.ofReal_one, one_pow, one_smul] at hfi hcont hint hder hvar
  refine ⟨μ, μ', properComplexGaussianLocalEstimator (μ 0) μ' 0, hμ, ?_,
    measurable_properComplexGaussianLocalEstimator (μ 0) μ' 0,
    fun t ↦ memLp_properComplexGaussianLocalEstimator (μ 0) μ' 0 (μ t) _,
    hcont, hint, hder, ?_⟩
  · rw [hfi, hsum]; norm_num
  · rw [hvar, hsum]; norm_num

/-- Concrete zero-noise singular witness on $\mathbb{C}^2$ (`Fin 2`): along
$\mu(t) = (e^{\mathrm{i} t}, 2 t)$ at $\theta = 0$ with zero covariance, Fisher information is
$\infty$. -/
theorem fisherInfo_properComplexGaussian_fin2_zero_eq_top :
    fisherInfo
      (fun t : ℝ ↦ TauCeti.Probability.properComplexGaussianMeasure
        ![Complex.exp ((t : ℂ) * Complex.I), (2 : ℂ) * (t : ℂ)]
        (0 : Matrix (Fin 2) (Fin 2) ℂ)) 0 = ∞ := by
  have hμ : ∀ i : Fin 2, HasDerivAt
      (fun t : ℝ ↦ (![Complex.exp ((t : ℂ) * Complex.I), (2 : ℂ) * (t : ℂ)] : Fin 2 → ℂ) i)
      ((![Complex.I, 2] : Fin 2 → ℂ) i) 0 := by
    intro i
    fin_cases i
    · have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I
      simpa using HasDerivAt.cexp h1
    · simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (2 : ℂ)
  exact fisherInfo_properComplexGaussianMeasure_zero_of_ne_zero hμ ⟨0, by simp⟩

end CramerRaoAndAttainment

end InformationTheory

end
