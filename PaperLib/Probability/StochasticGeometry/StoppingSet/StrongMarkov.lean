module

public import PaperLib.Probability.StochasticGeometry.StoppingSet.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Zuyev's Strong Markov Property for Compact and Marked Stopping Sets

This module builds on `PaperLib.Probability.StochasticGeometry.StoppingSet.Basic` to prove
Zuyev's strong Markov property for compact stopping sets of Poisson random measures on
`EuclideanSpace ℝ (Fin d)` (S. Zuyev 1999; F. Baccelli and B. Błaszczyszyn 2009, §1.5),
marked-space cylinder extensions (including locally finite `stoppedCompactLFMeasureAlgebra`
forms), concrete stopping-set families, and a nontrivial `poissonLaw` witness under standard
Lean axioms:

- **Zuyev's strong Markov property**:
  `IsPoissonRandomMeasure.lintegral_expNeg_restrict_compl_of_compactStoppingSet`,
  its Bochner set-integral form, its `condExp` forms (`ENNReal.expNeg` and real `Integrable`
  `Real.exp` forms), and almost-sure local finiteness for locally finite intensities.
- **Marked-space cylinder strong Markov property**:
  `MeasureTheory.Measure.map_fst_restrict_prod_univ`,
  `IsPoissonRandomMeasure.lintegral_expNeg_restrict_compl_fst_of_compactStoppingSet`,
  its `condExp` form, and the locally finite `stoppedCompactLFMeasureAlgebra` variants
  (`lintegral_expNeg_lf_fst_of_compactStoppingSet`, `condExp_expNeg_lf_fst_of_compactStoppingSet`).
- **Concrete stopping sets and Poisson witness**: `ProbabilityTheory.constBallStoppingSet`,
  `ProbabilityTheory.shellHitBall`, `ProbabilityTheory.firstHitBall` (on locally finite
  measures), and `ProbabilityTheory.exists_poisson_shellHitBall_nontrivial`.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 5. Zuyev's strong Markov property for compact stopping sets -/

namespace ProbabilityTheory

section CompactDyadicHelpers

private lemma measurable_tsum_dyadicApprox_set {d : ℕ} {β : Type*} [m : MeasurableSpace β]
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ ν, IsCompact (W ν)) (n : ℕ) (proj : β → Measure (EuclideanSpace ℝ (Fin d)))
    (hlevel : ∀ M ∈ dyadicFamilyStar d n,
      MeasurableSet[m] {b | dyadicApprox d n W (proj b) = M})
    (F : Set (EuclideanSpace ℝ (Fin d)) → β → ℝ≥0∞)
    (hF : ∀ M ∈ dyadicFamilyStar d n, Measurable[m] (F M)) :
    Measurable[m] (fun b ↦ F (dyadicApprox d n W (proj b)) b) := by
  have : Countable (dyadicFamilyStar d n) := (countable_dyadicFamilyStar d n).to_subtype
  have heq : (fun b ↦ F (dyadicApprox d n W (proj b)) b) = fun b ↦
      ∑' M : dyadicFamilyStar d n,
        {b | dyadicApprox d n W (proj b) = M.val}.indicator (F M.val) b := by
    ext b; let M₀ : dyadicFamilyStar d n :=
      ⟨dyadicApprox d n W (proj b), dyadicApprox_mem_dyadicFamilyStar hcomp (proj b)⟩
    rw [tsum_eq_single M₀]
    · simp [M₀]
    · intro M hne
      simp [show dyadicApprox d n W (proj b) ≠ M.val from fun h ↦ hne (Subtype.ext h.symm)]
  rw [heq]; simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_fun_sum s fun M _ ↦
    (hF M.val M.property).indicator (hlevel M.val M.property)

private lemma measurable_expNeg_lintegral_compl_dyadicApprox {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
      (ENNReal.expNeg (∫⁻ x in (dyadicApprox d n W ν)ᶜ, f x ∂ν) : ℝ≥0∞) := by
  have hWn := isCountableStoppingSet_dyadicApprox d n hW
  refine measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp ?_)
  refine measurable_tsum_dyadicApprox_set hW.isCompact n id
    (fun M hM ↦ restrictMeasureAlgebra_le (hWn.measurableSet hM) _ (hWn.measurableSet_eq hM))
    (fun M ν ↦ ∫⁻ x in Mᶜ, f x ∂ν) (fun M hM ↦ ?_)
  simpa only [MeasureTheory.lintegral_indicator (hWn.measurableSet hM).compl] using
    Measure.measurable_lintegral (hf.indicator (hWn.measurableSet hM).compl)

private lemma measurable_expNeg_lintegral_compl_det_dyadicApprox {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W) (n : ℕ)
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    Measurable fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
      (ENNReal.expNeg (∫⁻ x in (dyadicApprox d n W ν)ᶜ,
        (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) := by
  have hWn := isCountableStoppingSet_dyadicApprox d n hW
  refine measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp ?_)
  exact measurable_tsum_dyadicApprox_set hW.isCompact n id
    (fun M hM ↦ restrictMeasureAlgebra_le (hWn.measurableSet hM) _ (hWn.measurableSet_eq hM))
    (fun M _ ↦ ∫⁻ x in Mᶜ, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) (fun _ _ ↦ measurable_const)

private lemma tendsto_setLIntegral_compl_dyadicApprox {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ ν, IsCompact (W ν)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ ∫⁻ x in (dyadicApprox d n W ν)ᶜ, g x ∂μ) atTop
      (𝓝 (∫⁻ x in (W ν)ᶜ, g x ∂μ)) := by
  have hdir : Directed (· ⊆ ·) (fun n ↦ (dyadicApprox d n W ν)ᶜ) :=
    Monotone.directed_le fun _ _ hmn ↦
      Set.compl_subset_compl.mpr (dyadicApprox_antitone d W hmn ν)
  have heq := setLIntegral_iUnion_of_directed (μ := μ) g hdir
  rw [← Set.compl_iInter, iInter_dyadicApprox_eq d hcomp ν] at heq
  rw [heq]
  exact tendsto_atTop_iSup fun _ _ hmn ↦
    lintegral_mono_set (Set.compl_subset_compl.mpr (dyadicApprox_antitone d W hmn ν))

private lemma measurable_expNeg_lintegral_compl_of_isCompactStoppingSet {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
      ((ENNReal.expNeg (∫⁻ x in (W ν)ᶜ, f x ∂ν) : ℝ≥0) : ℝ) := by
  refine measurable_of_tendsto_metrizable
    (fun n ↦ ENNReal.measurable_toReal.comp
      (measurable_expNeg_lintegral_compl_dyadicApprox hW n hf))
    (tendsto_pi_nhds.mpr fun ν ↦ ?_)
  exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
    (tendsto_setLIntegral_compl_dyadicApprox hW.isCompact ν f ν)

end CompactDyadicHelpers

end ProbabilityTheory

namespace TauCeti.Probability

section CompactStrongMarkov

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {Λ : Measure (EuclideanSpace ℝ (Fin d))}

/-- **Zuyev's Strong Markov Property for compact stopping sets** on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsPoissonRandomMeasure.lintegral_expNeg_restrict_compl_of_compactStoppingSet
    (h : IsPoissonRandomMeasure P N Λ)
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hA : MeasurableSet[stoppedCompactMeasureAlgebra W] A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in N ⁻¹' A, (ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0∞) ∂P =
      ∫⁻ ω in N ⁻¹' A,
        (ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : IsFiniteMeasure (P.restrict (N ⁻¹' A)) := inferInstance
  have hLHS_tendsto :
      Tendsto
        (fun n ↦ ∫⁻ ω in N ⁻¹' A,
          (ENNReal.expNeg (∫⁻ x in (dyadicApprox d n W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0∞) ∂P)
        atTop
        (𝓝 (∫⁻ ω in N ⁻¹' A,
          (ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0∞) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_expNeg_lintegral_compl_dyadicApprox hW n hf).comp h.measurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_setLIntegral_compl_dyadicApprox hW.isCompact (N ω) f (N ω)))
  have hRHS_tendsto :
      Tendsto
        (fun n ↦ ∫⁻ ω in N ⁻¹' A,
          (ENNReal.expNeg (∫⁻ x in (dyadicApprox d n W (N ω))ᶜ,
            (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P)
        atTop
        (𝓝 (∫⁻ ω in N ⁻¹' A,
          (ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
            (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_expNeg_lintegral_compl_det_dyadicApprox hW n Λ f).comp h.measurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_setLIntegral_compl_dyadicApprox hW.isCompact Λ
            (fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) (N ω)))
  have h_eq (n : ℕ) :
      ∫⁻ ω in N ⁻¹' A,
        (ENNReal.expNeg (∫⁻ x in (dyadicApprox d n W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0∞) ∂P =
      ∫⁻ ω in N ⁻¹' A,
        (ENNReal.expNeg (∫⁻ x in (dyadicApprox d n W (N ω))ᶜ,
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P :=
    h.lintegral_expNeg_restrict_compl_of_countableStoppingSet
      (isCountableStoppingSet_dyadicApprox d n hW)
      (stoppedCompactMeasureAlgebra_le_dyadicApprox d n hW _ hA) hf
  exact tendsto_nhds_unique hLHS_tendsto (by simpa only [h_eq] using hRHS_tendsto)

/-- Real Bochner set-integral form of Zuyev's Strong Markov Property for compact stopping sets. -/
theorem IsPoissonRandomMeasure.setIntegral_expNeg_restrict_compl_of_compactStoppingSet
    (h : IsPoissonRandomMeasure P N Λ)
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hA : MeasurableSet[stoppedCompactMeasureAlgebra W] A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω in N ⁻¹' A, ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0) : ℝ) ∂P =
      ∫ ω in N ⁻¹' A,
        ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ) ∂P := by
  let F₁ : Ω → ℝ := fun ω ↦ ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0) : ℝ)
  let F₂ : Ω → ℝ := fun ω ↦
    ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
      (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ)
  have hF₁_meas : Measurable F₁ :=
    (measurable_expNeg_lintegral_compl_of_isCompactStoppingSet hW hf).comp h.measurable
  have hF₂_meas : Measurable F₂ :=
    ((ENNReal.measurable_toReal.comp
      (hW.measurable_expNeg_lintegral_compl_stoppedCompact Λ f)).mono
      hW.stoppedCompactMeasureAlgebra_le le_rfl).comp h.measurable
  have hI₁ : ∫ ω in N ⁻¹' A, F₁ ω ∂P =
      (∫⁻ ω in N ⁻¹' A,
        (ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0∞) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hF₁_meas.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  have hI₂ : ∫ ω in N ⁻¹' A, F₂ ω ∂P =
      (∫⁻ ω in N ⁻¹' A,
        (ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hF₂_meas.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  rw [hI₁, hI₂, h.lintegral_expNeg_restrict_compl_of_compactStoppingSet hW hA hf]

/-- **Conditional-expectation (`condExp`) form of Zuyev's Strong Markov Property** on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsPoissonRandomMeasure.condExp_expNeg_restrict_compl_of_compactStoppingSet
    (h : IsPoissonRandomMeasure P N Λ)
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap N (stoppedCompactMeasureAlgebra W)] =ᵐ[P]
      fun ω ↦
        ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hmW : MeasurableSpace.comap N (stoppedCompactMeasureAlgebra W) ≤
      (inferInstance : MeasurableSpace Ω) :=
    (MeasurableSpace.comap_mono hW.stoppedCompactMeasureAlgebra_le).trans h.measurable.comap_le
  let F₁ : Ω → ℝ := fun ω ↦ ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, f x ∂(N ω)) : ℝ≥0) : ℝ)
  let F₂ : Ω → ℝ := fun ω ↦
    ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ,
      (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ)
  have hF₁_meas : Measurable F₁ :=
    (measurable_expNeg_lintegral_compl_of_isCompactStoppingSet hW hf).comp h.measurable
  have hF₁_int : Integrable F₁ P :=
    Integrable.of_bound hF₁_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast ENNReal.expNeg_le_one _)
  have hG₂_meas : Measurable[stoppedCompactMeasureAlgebra W]
      (fun ν ↦ ((ENNReal.expNeg (∫⁻ x in (W ν)ᶜ,
        (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.coe_toReal] using
      ENNReal.measurable_toReal.comp
        (hW.measurable_expNeg_lintegral_compl_stoppedCompact Λ f)
  have hF₂_meas : Measurable[MeasurableSpace.comap N (stoppedCompactMeasureAlgebra W)] F₂ :=
    hG₂_meas.comp (comap_measurable N)
  have hF₂_int (s : Set Ω) : IntegrableOn F₂ s P :=
    (Integrable.of_bound (hF₂_meas.mono hmW le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast ENNReal.expNeg_le_one _)).integrableOn
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmW hF₁_int (fun s _ _ ↦ hF₂_int s)
    (fun s hs _ ↦ ?_) hF₂_meas.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hs
  exact (h.setIntegral_expNeg_restrict_compl_of_compactStoppingSet hW hA hf).symm

/-- **Real `Real.exp` / `Integrable` conditional-expectation form of Zuyev's Strong Markov
Property**: when `f : EuclideanSpace ℝ (Fin d) → ℝ` is nonnegative measurable with
`Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ`, the right-hand side is
`Real.exp (-∫ x in (W (N ω))ᶜ, (1 - Real.exp (-f x)) ∂Λ)`. -/
theorem IsPoissonRandomMeasure.condExp_exp_neg_restrict_compl_of_compactStoppingSet
    (h : IsPoissonRandomMeasure P N Λ)
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ) :
    P[fun ω ↦ ((ENNReal.expNeg (∫⁻ x in (W (N ω))ᶜ, ENNReal.ofReal (f x) ∂(N ω)) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap N (stoppedCompactMeasureAlgebra W)] =ᵐ[P]
      fun ω ↦ Real.exp (-∫ x in (W (N ω))ᶜ, (1 - Real.exp (-f x)) ∂Λ) := by
  have hce := h.condExp_expNeg_restrict_compl_of_compactStoppingSet hW hf.ennreal_ofReal
  filter_upwards [hce] with ω hω
  rw [hω]
  have heq_f (x : EuclideanSpace ℝ (Fin d)) :
      1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-f x)) := by
    have hfx : ENNReal.ofReal (f x) = ((Real.toNNReal (f x) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hf0 x)]
    have h1 : (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-f x)) := by
      rw [hfx, ENNReal.expNeg_coe, Real.coe_toNNReal _ (hf0 x),
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  have hnonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ 1 - Real.exp (-f x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
  have hlint_eq :
      ∫⁻ x in (W (N ω))ᶜ, (1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞)) ∂Λ =
        ENNReal.ofReal (∫ x in (W (N ω))ᶜ, (1 - Real.exp (-f x)) ∂Λ) := by
    simp_rw [heq_f]
    exact (ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hnonneg)).symm
  have hint_nonneg : 0 ≤ ∫ x in (W (N ω))ᶜ, (1 - Real.exp (-f x)) ∂Λ :=
    integral_nonneg hnonneg
  have hI : ENNReal.ofReal (∫ x in (W (N ω))ᶜ, (1 - Real.exp (-f x)) ∂Λ) =
      ((Real.toNNReal (∫ x in (W (N ω))ᶜ, (1 - Real.exp (-f x)) ∂Λ) : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hint_nonneg]
  rw [hlint_eq, hI, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal _ hint_nonneg]

/-- A Poisson random measure on `EuclideanSpace ℝ (Fin d)` whose intensity `Λ` is finite on
compact sets has almost surely locally finite realizations. -/
theorem IsPoissonRandomMeasure.ae_isFiniteMeasureOnCompacts
    (h : IsPoissonRandomMeasure P N Λ) [IsFiniteMeasureOnCompacts Λ] :
    ∀ᵐ ω ∂P, IsFiniteMeasureOnCompacts (N ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Metric.closedBall 0 n) < ∞ := by
    rw [ae_all_iff]
    exact fun n ↦
      h.ae_lt_top measurableSet_closedBall (isCompact_closedBall 0 (n : ℝ)).measure_lt_top
  filter_upwards [hall] with ω hω
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hω n)

end CompactStrongMarkov

end TauCeti.Probability

/-! ### 6. Marked-space cylinder compact stopping sets -/

namespace MeasureTheory.Measure

/-- Restricting a product measure to `K ×ˢ Set.univ` and projecting to the first coordinate
equals restricting the first-coordinate pushforward to `K`. -/
theorem map_fst_restrict_prod_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) {K : Set X} (hK : MeasurableSet K) :
    (μ.restrict (K ×ˢ Set.univ)).map Prod.fst = (μ.map Prod.fst).restrict K := by
  have hpre : (Prod.fst : X × Y → X) ⁻¹' K = K ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  rw [Measure.restrict_map measurable_fst hK, hpre]

end MeasureTheory.Measure

namespace ProbabilityTheory

section MarkedDyadicHelpers

private lemma measurable_map_fst_restrictMeasureAlgebra {E : Type*} [MeasurableSpace E] {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : MeasurableSet K) :
    Measurable[restrictMeasureAlgebra (K ×ˢ (Set.univ : Set E)), restrictMeasureAlgebra K]
      (fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦ μ.map Prod.fst) := by
  rw [measurable_iff_comap_le, restrictMeasureAlgebra_def K, MeasurableSpace.comap_comp]
  have heq : (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν.restrict K) ∘
      (fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦ μ.map Prod.fst) =
      (fun ξ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦ ξ.map Prod.fst) ∘
        (fun μ ↦ μ.restrict (K ×ˢ Set.univ)) := by
    funext μ; simp [Measure.map_fst_restrict_prod_univ μ hK]
  rw [heq, ← measurable_iff_comap_le]
  exact (Measure.measurable_map Prod.fst measurable_fst).comp
    (measurable_restrict_restrictMeasureAlgebra (K ×ˢ Set.univ))

private lemma measurable_expNeg_lintegral_compl_fst_dyadicApprox {E : Type*} [MeasurableSpace E]
    {d : ℕ} {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦
      (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (μ.map Prod.fst))ᶜ ×ˢ Set.univ,
        f z ∂μ) : ℝ≥0∞) := by
  have hWn := isCountableStoppingSet_dyadicApprox d n hW
  refine measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp ?_)
  refine measurable_tsum_dyadicApprox_set hW.isCompact n
    (fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦ μ.map Prod.fst)
    (fun K hK ↦ (Measure.measurable_map Prod.fst measurable_fst)
      (restrictMeasureAlgebra_le (hWn.measurableSet hK) _ (hWn.measurableSet_eq hK)))
    (fun K μ ↦ ∫⁻ z in Kᶜ ×ˢ Set.univ, f z ∂μ) (fun K hK ↦ ?_)
  have hKc : MeasurableSet (Kᶜ ×ˢ (Set.univ : Set E)) :=
    (hWn.measurableSet hK).compl.prod MeasurableSet.univ
  simpa only [MeasureTheory.lintegral_indicator hKc] using
    Measure.measurable_lintegral (hf.indicator hKc)

private lemma measurable_expNeg_lintegral_compl_fst_det_dyadicApprox {E : Type*}
    [MeasurableSpace E] {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W) (n : ℕ)
    (Λ : Measure (EuclideanSpace ℝ (Fin d) × E))
    (f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦
      (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (μ.map Prod.fst))ᶜ ×ˢ Set.univ,
        (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) := by
  have hWn := isCountableStoppingSet_dyadicApprox d n hW
  refine measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp ?_)
  exact measurable_tsum_dyadicApprox_set hW.isCompact n
    (fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦ μ.map Prod.fst)
    (fun K hK ↦ (Measure.measurable_map Prod.fst measurable_fst)
      (restrictMeasureAlgebra_le (hWn.measurableSet hK) _ (hWn.measurableSet_eq hK)))
    (fun K _ ↦ ∫⁻ z in Kᶜ ×ˢ Set.univ, (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ)
    (fun _ _ ↦ measurable_const)

private lemma tendsto_setLIntegral_compl_fst_dyadicApprox {E : Type*} [MeasurableSpace E] {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ ν, IsCompact (W ν)) (μ : Measure (EuclideanSpace ℝ (Fin d) × E))
    (g : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ ∫⁻ z in (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂μ) atTop
      (𝓝 (∫⁻ z in (W ν)ᶜ ×ˢ Set.univ, g z ∂μ)) := by
  have hdir : Directed (· ⊆ ·) (fun n ↦ (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E)) :=
    Monotone.directed_le fun _ _ hmn ↦
      Set.prod_mono_left (Set.compl_subset_compl.mpr (dyadicApprox_antitone d W hmn ν))
  have hunion :
      (⋃ n : ℕ, (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E)) = (W ν)ᶜ ×ˢ Set.univ := by
    ext ⟨x, e⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true,
      ← iInter_dyadicApprox_eq d hcomp ν, Set.mem_iInter, not_forall]
  have heq := setLIntegral_iUnion_of_directed (μ := μ) g hdir
  rw [hunion] at heq; rw [heq]
  exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono_set
    (Set.prod_mono_left (Set.compl_subset_compl.mpr (dyadicApprox_antitone d W hmn ν)))

private lemma measurable_expNeg_compl_fst_fun {E : Type*} [MeasurableSpace E] {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W) {f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦
      ((ENNReal.expNeg (∫⁻ z in (W (μ.map Prod.fst))ᶜ ×ˢ Set.univ, f z ∂μ) : ℝ≥0) : ℝ) := by
  refine measurable_of_tendsto_metrizable
    (fun n ↦ ENNReal.measurable_toReal.comp
      (measurable_expNeg_lintegral_compl_fst_dyadicApprox hW n hf))
    (tendsto_pi_nhds.mpr fun μ ↦ ?_)
  exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
    (tendsto_setLIntegral_compl_fst_dyadicApprox hW.isCompact μ f (μ.map Prod.fst))

private lemma measurable_expNeg_compl_fst_det {E : Type*} [MeasurableSpace E] {d : ℕ}
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W) (Λ : Measure (EuclideanSpace ℝ (Fin d) × E))
    (f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞) :
    Measurable[stoppedCompactMeasureAlgebra W]
      (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
        ((ENNReal.expNeg (∫⁻ z in (W ν)ᶜ ×ˢ (Set.univ : Set E),
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ)) := by
  let g : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞ := fun z ↦ 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)
  have hI_n_meas (n : ℕ) :
      Measurable[stoppedCompactMeasureAlgebra W]
        (fun ν ↦ ∫⁻ z in (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂Λ) :=
    measurable_tsum_dyadicApprox_set (m := stoppedCompactMeasureAlgebra W) hW.isCompact n id
      (fun _ hK ↦ hW.measurableSet_dyadicApprox_eq_stoppedCompact n hK)
      (fun K _ ↦ ∫⁻ z in Kᶜ ×ˢ Set.univ, g z ∂Λ) (fun _ _ ↦ measurable_const)
  have hI_eq :
      (fun ν ↦ ∫⁻ z in (W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂Λ) =
        fun ν ↦ ⨆ n : ℕ, ∫⁻ z in (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂Λ := by
    ext ν
    have hdir : Directed (· ⊆ ·) (fun n ↦ (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E)) :=
      Monotone.directed_le fun _ _ hmn ↦
        Set.prod_mono_left (Set.compl_subset_compl.mpr (dyadicApprox_antitone d W hmn ν))
    have hunion :
        (⋃ n : ℕ, (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E)) = (W ν)ᶜ ×ˢ Set.univ := by
      ext ⟨x, e⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ,
        and_true, ← iInter_dyadicApprox_eq d hW.isCompact ν, Set.mem_iInter, not_forall]
    have hsup := setLIntegral_iUnion_of_directed (μ := Λ) g hdir
    rw [hunion] at hsup; exact hsup
  have h_enn : Measurable[stoppedCompactMeasureAlgebra W]
      (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
        (ENNReal.expNeg (∫⁻ z in (W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂Λ) : ℝ≥0∞)) := by
    rw [show (fun ν ↦ (ENNReal.expNeg (∫⁻ z in (W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂Λ) : ℝ≥0∞)) =
        fun ν ↦ (ENNReal.expNeg (⨆ n : ℕ,
          ∫⁻ z in (dyadicApprox d n W ν)ᶜ ×ˢ (Set.univ : Set E), g z ∂Λ) : ℝ≥0∞)
        from congrArg (fun φ ν ↦ (ENNReal.expNeg (φ ν) : ℝ≥0∞)) hI_eq]
    exact measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (Measurable.iSup hI_n_meas))
  simpa only [Function.comp_def, ENNReal.coe_toReal] using ENNReal.measurable_toReal.comp h_enn

end MarkedDyadicHelpers

end ProbabilityTheory

namespace TauCeti.Probability

section MarkedStoppingSet

open ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {d : ℕ}
  {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin d) × E)}
  {Λ : Measure (EuclideanSpace ℝ (Fin d) × E)}

/-- **Marked-space cylinder compact stopping set strong Markov property**. -/
theorem IsPoissonRandomMeasure.lintegral_expNeg_restrict_compl_fst_of_compactStoppingSet
    (hM : IsPoissonRandomMeasure P M Λ)
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hA : MeasurableSet[stoppedCompactMeasureAlgebra W] A)
    {f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in (fun ω ↦ (M ω).map Prod.fst) ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          f z ∂(M ω)) : ℝ≥0∞) ∂P =
      ∫⁻ ω in (fun ω ↦ (M ω).map Prod.fst) ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P := by
  by_cases hE : IsEmpty E
  · have : IsEmpty (EuclideanSpace ℝ (Fin d) × E) := inferInstance
    have h_l (ω : Ω) : (W ((M ω).map Prod.fst))ᶜ ×ˢ (Set.univ : Set E) = ∅ :=
      Set.eq_empty_of_isEmpty _
    simp [h_l]
  rw [not_isEmpty_iff] at hE
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let proj : Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun ω ↦ (M ω).map Prod.fst
  have : IsFiniteMeasure (P.restrict (proj ⁻¹' A)) := inferInstance
  have hLHS_tendsto :
      Tendsto
        (fun n ↦ ∫⁻ ω in proj ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
            f z ∂(M ω)) : ℝ≥0∞) ∂P)
        atTop
        (𝓝 (∫⁻ ω in proj ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ, f z ∂(M ω)) : ℝ≥0∞) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_expNeg_lintegral_compl_fst_dyadicApprox hW n hf).comp hM.measurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_setLIntegral_compl_fst_dyadicApprox hW.isCompact (M ω) f (proj ω)))
  have hRHS_tendsto :
      Tendsto
        (fun n ↦ ∫⁻ ω in proj ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P)
        atTop
        (𝓝 (∫⁻ ω in proj ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦
        (measurable_expNeg_lintegral_compl_fst_det_dyadicApprox hW n Λ f).comp hM.measurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_setLIntegral_compl_fst_dyadicApprox hW.isCompact Λ
            (fun z ↦ 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) (proj ω)))
  have h_prod_inj {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
      (hprod : S₁ ×ˢ (Set.univ : Set E) = S₂ ×ˢ Set.univ) : S₁ = S₂ := by
    have hfst := congrArg (Set.image
      (Prod.fst : EuclideanSpace ℝ (Fin d) × E → EuclideanSpace ℝ (Fin d))) hprod
    simpa [Set.fst_image_prod _ Set.univ_nonempty] using hfst
  have h_eq (n : ℕ) :
      ∫⁻ ω in proj ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
          f z ∂(M ω)) : ℝ≥0∞) ∂P =
      ∫⁻ ω in proj ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P := by
    let W' : Measure (EuclideanSpace ℝ (Fin d) × E) → Set (EuclideanSpace ℝ (Fin d) × E) :=
      fun μ ↦ dyadicApprox d n W (μ.map Prod.fst) ×ˢ Set.univ
    let C' : Set (Set (EuclideanSpace ℝ (Fin d) × E)) :=
      (fun K ↦ K ×ˢ Set.univ) '' dyadicFamilyStar d n
    have hWn := isCountableStoppingSet_dyadicApprox d n hW
    have hW' : IsCountableStoppingSet W' C' := by
      refine (isCountableStoppingSet_iff W' C').mpr
        ⟨(countable_dyadicFamilyStar d n).image _, ?_, ?_, ?_⟩
      · rintro _ ⟨K, hK, rfl⟩; exact (hWn.measurableSet hK).prod MeasurableSet.univ
      · intro μ; exact ⟨dyadicApprox d n W (μ.map Prod.fst),
          dyadicApprox_mem_dyadicFamilyStar hW.isCompact _, rfl⟩
      · rintro _ ⟨K, hK, rfl⟩
        have hpre : {μ : Measure (EuclideanSpace ℝ (Fin d) × E) | W' μ = K ×ˢ Set.univ} =
            (fun μ ↦ μ.map Prod.fst) ⁻¹' {ν | dyadicApprox d n W ν = K} := by
          ext μ; simp only [W', Set.mem_ofPred_eq, Set.mem_preimage]
          exact ⟨fun hprod ↦ h_prod_inj hprod, fun h ↦ by rw [h]⟩
        rw [hpre]
        exact measurable_map_fst_restrictMeasureAlgebra K (hWn.measurableSet hK)
          (hWn.measurableSet_eq hK)
    let A' : Set (Measure (EuclideanSpace ℝ (Fin d) × E)) := (fun μ ↦ μ.map Prod.fst) ⁻¹' A
    have hA' : MeasurableSet[stoppedMeasureAlgebra W' C'] A' := by
      refine hW'.measurableSet_stoppedMeasureAlgebra_iff.mpr ?_
      rintro _ ⟨K, hK, rfl⟩
      have hAK_K := hWn.measurableSet_stoppedMeasureAlgebra_iff.mp
        (stoppedCompactMeasureAlgebra_le_dyadicApprox d n hW _ hA) K hK
      have hpre : A' ∩ {μ | W' μ = K ×ˢ Set.univ} =
          (fun μ ↦ μ.map Prod.fst) ⁻¹' (A ∩ {ν | dyadicApprox d n W ν = K}) := by
        ext μ; simp only [A', W', Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h_prod_inj h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2]⟩⟩
      rw [hpre]; exact measurable_map_fst_restrictMeasureAlgebra K (hWn.measurableSet hK) hAK_K
    have hcompl (ν : Measure (EuclideanSpace ℝ (Fin d))) :
        (dyadicApprox d n W ν ×ˢ (Set.univ : Set E))ᶜ = (dyadicApprox d n W ν)ᶜ ×ˢ Set.univ := by
      ext ⟨x, e⟩; simp
    have hM_pre : M ⁻¹' A' = proj ⁻¹' A := rfl
    simpa only [hM_pre, W', hcompl] using
      hM.lintegral_expNeg_restrict_compl_of_countableStoppingSet hW' hA' hf
  exact tendsto_nhds_unique hLHS_tendsto (by simpa only [h_eq] using hRHS_tendsto)

/-- Conditional-expectation (`condExp`) form of the marked-space cylinder compact stopping set
strong Markov property. -/
theorem IsPoissonRandomMeasure.condExp_expNeg_restrict_compl_fst_of_compactStoppingSet
    (hM : IsPoissonRandomMeasure P M Λ)
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦
        ((ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          f z ∂(M ω)) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap (fun ω ↦ (M ω).map Prod.fst) (stoppedCompactMeasureAlgebra W)]
      =ᵐ[P]
      fun ω ↦
        ((ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let proj : Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun ω ↦ (M ω).map Prod.fst
  have hproj_meas : Measurable proj :=
    (Measure.measurable_map Prod.fst measurable_fst).comp hM.measurable
  have hmW : MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W) ≤
      (inferInstance : MeasurableSpace Ω) :=
    (MeasurableSpace.comap_mono hW.stoppedCompactMeasureAlgebra_le).trans hproj_meas.comap_le
  let F₁ : Ω → ℝ := fun ω ↦
    ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ, f z ∂(M ω)) : ℝ≥0) : ℝ)
  let F₂ : Ω → ℝ := fun ω ↦
    ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
      (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ)
  have hF₁_meas : Measurable F₁ :=
    (measurable_expNeg_compl_fst_fun hW hf).comp hM.measurable
  have hF₁_int : Integrable F₁ P :=
    Integrable.of_bound hF₁_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast ENNReal.expNeg_le_one _)
  have hG_det_real := measurable_expNeg_compl_fst_det hW Λ f
  have hF₂_meas : Measurable[MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)] F₂ :=
    hG_det_real.comp (comap_measurable proj)
  have hF₂_meas_top : Measurable F₂ := hF₂_meas.mono hmW le_rfl
  have hF₂_int (s : Set Ω) : IntegrableOn F₂ s P :=
    (Integrable.of_bound hF₂_meas_top.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast ENNReal.expNeg_le_one _)).integrableOn
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmW hF₁_int (fun s _ _ ↦ hF₂_int s)
    (fun s hs _ ↦ ?_) hF₂_meas.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hs
  have hI₁ : ∫ ω in proj ⁻¹' A, F₁ ω ∂P =
      (∫⁻ ω in proj ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ, f z ∂(M ω)) : ℝ≥0∞) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hF₁_meas.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  have hI₂ : ∫ ω in proj ⁻¹' A, F₂ ω ∂P =
      (∫⁻ ω in proj ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hF₂_meas_top.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  rw [hI₂, hI₁, hM.lintegral_expNeg_restrict_compl_fst_of_compactStoppingSet hW hA hf]

/-- **Locally-finite marked-space cylinder compact stopping set strong Markov property**: when
`Λ.map Prod.fst` is locally finite, the stopping σ-algebra can be weakened to
`stoppedCompactLFMeasureAlgebra W` pulled back along `toLocallyFiniteMeasure ∘ map Prod.fst`. -/
theorem IsPoissonRandomMeasure.lintegral_expNeg_lf_fst_of_compactStoppingSet
    (hM : IsPoissonRandomMeasure P M Λ) [IsFiniteMeasureOnCompacts (Λ.map Prod.fst)]
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {A : Set {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν}}
    (hA : MeasurableSet[stoppedCompactLFMeasureAlgebra W] A)
    {f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in (fun ω ↦ toLocallyFiniteMeasure ((M ω).map Prod.fst)) ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          f z ∂(M ω)) : ℝ≥0∞) ∂P =
      ∫⁻ ω in (fun ω ↦ toLocallyFiniteMeasure ((M ω).map Prod.fst)) ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P := by
  by_cases hE : IsEmpty E
  · have : IsEmpty (EuclideanSpace ℝ (Fin d) × E) := inferInstance
    have h_l (ω : Ω) : (W ((M ω).map Prod.fst))ᶜ ×ˢ (Set.univ : Set E) = ∅ :=
      Set.eq_empty_of_isEmpty _
    simp [h_l]
  rw [not_isEmpty_iff] at hE
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let proj : Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun ω ↦ (M ω).map Prod.fst
  let projLF : Ω → {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} :=
    fun ω ↦ toLocallyFiniteMeasure (proj ω)
  have hproj_meas : Measurable proj :=
    (Measure.measurable_map Prod.fst measurable_fst).comp hM.measurable
  have hprojLF_meas : Measurable projLF := measurable_toLocallyFiniteMeasure.comp hproj_meas
  have hPA_meas : MeasurableSet (projLF ⁻¹' A) :=
    hprojLF_meas (hW.stoppedCompactLFMeasureAlgebra_le _ hA)
  have : IsFiniteMeasure (P.restrict (projLF ⁻¹' A)) := inferInstance
  have hLF : ∀ᵐ ω ∂P, IsFiniteMeasureOnCompacts (proj ω) :=
    (hM.map measurable_fst).ae_isFiniteMeasureOnCompacts
  have hLHS_tendsto :
      Tendsto
        (fun n ↦ ∫⁻ ω in projLF ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
            f z ∂(M ω)) : ℝ≥0∞) ∂P)
        atTop
        (𝓝 (∫⁻ ω in projLF ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ, f z ∂(M ω)) : ℝ≥0∞) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_expNeg_lintegral_compl_fst_dyadicApprox hW n hf).comp hM.measurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_setLIntegral_compl_fst_dyadicApprox hW.isCompact (M ω) f (proj ω)))
  have hRHS_tendsto :
      Tendsto
        (fun n ↦ ∫⁻ ω in projLF ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P)
        atTop
        (𝓝 (∫⁻ ω in projLF ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦
        (measurable_expNeg_lintegral_compl_fst_det_dyadicApprox hW n Λ f).comp hM.measurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_setLIntegral_compl_fst_dyadicApprox hW.isCompact Λ
            (fun z ↦ 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) (proj ω)))
  have h_eq (n : ℕ) :
      ∫⁻ ω in projLF ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
          f z ∂(M ω)) : ℝ≥0∞) ∂P =
      ∫⁻ ω in projLF ⁻¹' A,
        (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P := by
    have : Countable (dyadicFamilyStar d n) := (countable_dyadicFamilyStar d n).to_subtype
    have hWn := isCountableStoppingSet_dyadicApprox d n hW
    let E_n (K : dyadicFamilyStar d n) : Set Ω :=
      projLF ⁻¹' A ∩ {ω | dyadicApprox d n W (proj ω) = K.val}
    have hE_meas (K : dyadicFamilyStar d n) : MeasurableSet (E_n K) :=
      hPA_meas.inter (hproj_meas (restrictMeasureAlgebra_le (hWn.measurableSet K.property) _
        (hWn.measurableSet_eq K.property)))
    have hE_disj : Pairwise (Disjoint on E_n) := fun K₁ K₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω hω₁ hω₂; exact hne (Subtype.ext (hω₁.2.symm.trans hω₂.2))
    have hE_union : ⋃ K : dyadicFamilyStar d n, E_n K = projLF ⁻¹' A := by
      ext ω; simp only [E_n, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hAω, _⟩ ↦ hAω,
        fun hAω ↦ ⟨⟨dyadicApprox d n W (proj ω), hWn.mem_range (proj ω)⟩, hAω, rfl⟩⟩
    rw [← hE_union, lintegral_iUnion hE_meas hE_disj, lintegral_iUnion hE_meas hE_disj]
    refine tsum_congr fun K ↦ ?_
    have hK_comp : IsCompact K.val := isCompact_of_mem_dyadicFamilyStar K.property
    have hK_meas : MeasurableSet K.val := hK_comp.isClosed.measurableSet
    obtain ⟨B_K, hB_K, hB_K_eq⟩ :=
      hW.measurableSet_stoppedCompactLFMeasureAlgebra_iff.mp hA K.val hK_comp
    let A_K' : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
      ((fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν.restrict K.val) ⁻¹' B_K) ∩
        {ν | dyadicApprox d n W ν = K.val}
    have hA_K' : MeasurableSet[restrictMeasureAlgebra K.val] A_K' :=
      (measurableSet_restrictMeasureAlgebra_iff.mpr ⟨B_K, hB_K, rfl⟩).inter
        (hWn.measurableSet_eq K.property)
    have hE_ae : E_n K =ᵐ[P] proj ⁻¹' A_K' := by
      filter_upwards [hLF] with ω hω_lf
      have hcoe : (projLF ω).val = proj ω :=
        toLocallyFiniteMeasure_coe_of_isFiniteMeasureOnCompacts hω_lf
      refine ⟨fun ⟨hAω, hdy⟩ ↦ ?_, fun ⟨hBω, hdy⟩ ↦ ?_⟩
      · have hsub : W (projLF ω).val ⊆ K.val :=
          hcoe.symm ▸ (hdy ▸ subset_dyadicApprox d n W (proj ω))
        have hmem : projLF ω ∈
            (fun ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} ↦
              ν.val.restrict K.val) ⁻¹' B_K := hB_K_eq.symm ▸ ⟨hAω, hsub⟩
        exact ⟨by simpa [hcoe] using hmem, hdy⟩
      · have hmem : projLF ω ∈
            (fun ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} ↦
              ν.val.restrict K.val) ⁻¹' B_K := by simpa [hcoe] using hBω
        exact ⟨(hB_K_eq.subset hmem).1, hdy⟩
    rw [setLIntegral_congr hE_ae, setLIntegral_congr hE_ae]
    have hAK'_meas : MeasurableSet (proj ⁻¹' A_K') :=
      hproj_meas (restrictMeasureAlgebra_le hK_meas _ hA_K')
    have hcompl : (K.val ×ˢ (Set.univ : Set E))ᶜ = K.valᶜ ×ˢ Set.univ := by ext ⟨x, e⟩; simp
    have hLHS_K :
        ∫⁻ ω in proj ⁻¹' A_K',
          (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
            f z ∂(M ω)) : ℝ≥0∞) ∂P =
        ∫⁻ ω in proj ⁻¹' A_K',
          (ENNReal.expNeg (∫⁻ z, f z ∂((M ω).restrict (K.val ×ˢ Set.univ)ᶜ)) : ℝ≥0∞) ∂P := by
      refine setLIntegral_congr_fun hAK'_meas fun ω hω ↦ ?_
      rw [hω.2, ← hcompl]
    have hRHS_K :
        ∫⁻ ω in proj ⁻¹' A_K',
          (ENNReal.expNeg (∫⁻ z in (dyadicApprox d n W (proj ω))ᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P =
        ∫⁻ ω in proj ⁻¹' A_K',
          (ENNReal.expNeg (∫⁻ z in K.valᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P :=
      setLIntegral_congr_fun hAK'_meas fun ω hω ↦ by rw [hω.2]
    let A'' : Set (Measure (EuclideanSpace ℝ (Fin d) × E)) :=
      (fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦ μ.map Prod.fst) ⁻¹' A_K'
    have hA'' : MeasurableSet[restrictMeasureAlgebra (K.val ×ˢ (Set.univ : Set E))] A'' :=
      measurable_map_fst_restrictMeasureAlgebra K.val hK_meas hA_K'
    have hg : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d) × E) ↦
        (ENNReal.expNeg (∫⁻ z, f z ∂μ) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (Measure.measurable_lintegral hf))
    have hprod_fact := hM.setLIntegral_preimage_restrict_compl
      (K := K.val ×ˢ (Set.univ : Set E)) (hK_meas.prod MeasurableSet.univ) hA'' hg
    have hLap := (hM.restrict (hK_meas.prod MeasurableSet.univ).compl).laplaceFunctional_eq_expNeg
      hf
    rw [Measure.laplaceFunctional_def] at hLap
    have hM_pre : M ⁻¹' A'' = proj ⁻¹' A_K' := rfl
    rw [hLHS_K, hRHS_K, ← hM_pre, hprod_fact, hLap, mul_comm, setLIntegral_const, ← hcompl]
  exact tendsto_nhds_unique hLHS_tendsto (by simpa only [h_eq] using hRHS_tendsto)

/-- **Locally-finite `condExp` form** of the marked-space cylinder strong Markov property. -/
theorem IsPoissonRandomMeasure.condExp_expNeg_lf_fst_of_compactStoppingSet
    (hM : IsPoissonRandomMeasure P M Λ) [IsFiniteMeasureOnCompacts (Λ.map Prod.fst)]
    {W : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsCompactStoppingSet W)
    {f : EuclideanSpace ℝ (Fin d) × E → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦
        ((ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          f z ∂(M ω)) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap (fun ω ↦ toLocallyFiniteMeasure ((M ω).map Prod.fst))
          (stoppedCompactLFMeasureAlgebra W)]
      =ᵐ[P]
      fun ω ↦
        ((ENNReal.expNeg (∫⁻ z in (W ((M ω).map Prod.fst))ᶜ ×ˢ Set.univ,
          (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let proj : Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun ω ↦ (M ω).map Prod.fst
  let projLF : Ω → {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} :=
    fun ω ↦ toLocallyFiniteMeasure (proj ω)
  have hproj_meas : Measurable proj :=
    (Measure.measurable_map Prod.fst measurable_fst).comp hM.measurable
  have hprojLF_meas : Measurable projLF := measurable_toLocallyFiniteMeasure.comp hproj_meas
  have hmLF :
      MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W) ≤
        (inferInstance : MeasurableSpace Ω) :=
    fun s ⟨A, hA, hs⟩ ↦ hs ▸ hprojLF_meas (hW.stoppedCompactLFMeasureAlgebra_le _ hA)
  let F₁ : Ω → ℝ := fun ω ↦
    ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ, f z ∂(M ω)) : ℝ≥0) : ℝ)
  let G₂ : Measure (EuclideanSpace ℝ (Fin d)) → ℝ := fun ν ↦
    ((ENNReal.expNeg (∫⁻ z in (W ν)ᶜ ×ˢ (Set.univ : Set E),
      (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0) : ℝ)
  let F₂ : Ω → ℝ := fun ω ↦ G₂ (proj ω)
  let F₂_LF : Ω → ℝ := fun ω ↦ G₂ (projLF ω).val
  have hF₁_meas : Measurable F₁ := (measurable_expNeg_compl_fst_fun hW hf).comp hM.measurable
  have hF₁_int : Integrable F₁ P :=
    Integrable.of_bound hF₁_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast ENNReal.expNeg_le_one _)
  have hG₂_meas : Measurable[stoppedCompactMeasureAlgebra W] G₂ :=
    measurable_expNeg_compl_fst_det hW Λ f
  have hG₂_LF_meas : Measurable[stoppedCompactLFMeasureAlgebra W] (fun ν ↦ G₂ ν.val) :=
    (hG₂_meas.comp (comap_measurable Subtype.val)).mono
      hW.comap_val_le_stoppedCompactLFMeasureAlgebra le_rfl
  have hF₂_LF_meas :
      Measurable[MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)] F₂_LF :=
    hG₂_LF_meas.comp (comap_measurable projLF)
  have hF₂_meas_top : Measurable F₂ :=
    (hG₂_meas.mono hW.stoppedCompactMeasureAlgebra_le le_rfl).comp hproj_meas
  have hF₂_LF_int (s : Set Ω) : IntegrableOn F₂_LF s P :=
    (Integrable.of_bound (hF₂_LF_meas.mono hmLF le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast ENNReal.expNeg_le_one _)).integrableOn
  have hLF : ∀ᵐ ω ∂P, IsFiniteMeasureOnCompacts (proj ω) :=
    (hM.map measurable_fst).ae_isFiniteMeasureOnCompacts
  have hF₂_ae : F₂_LF =ᵐ[P] F₂ :=
    hLF.mono fun ω hω_lf ↦ by
      dsimp only [F₂_LF, F₂]
      rw [toLocallyFiniteMeasure_coe_of_isFiniteMeasureOnCompacts hω_lf]
  have hce_LF :
      P[F₁ | MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)] =ᵐ[P] F₂_LF := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmLF hF₁_int (fun s _ _ ↦ hF₂_LF_int s)
      (fun s hs _ ↦ ?_) hF₂_LF_meas.stronglyMeasurable.aestronglyMeasurable).symm
    obtain ⟨A, hA, rfl⟩ := hs
    rw [setIntegral_congr_ae (hprojLF_meas (hW.stoppedCompactLFMeasureAlgebra_le _ hA))
      (hF₂_ae.mono fun ω hω _ ↦ hω)]
    have hI₁ : ∫ ω in projLF ⁻¹' A, F₁ ω ∂P =
        (∫⁻ ω in projLF ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ, f z ∂(M ω)) : ℝ≥0∞) ∂P).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
        hF₁_meas.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
    have hI₂ : ∫ ω in projLF ⁻¹' A, F₂ ω ∂P =
        (∫⁻ ω in projLF ⁻¹' A,
          (ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
            (1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂P).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
        hF₂_meas_top.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
    rw [hI₂, hI₁, hM.lintegral_expNeg_lf_fst_of_compactStoppingSet hW hA hf]
  exact hce_LF.trans hF₂_ae

end MarkedStoppingSet

end TauCeti.Probability

/-! ### 7. Concrete stopping-set witnesses and non-vacuity -/

namespace ProbabilityTheory

section Witnesses

/-- Constant closed ball stopping set `ν ↦ Metric.closedBall 0 R` on
`EuclideanSpace ℝ (Fin d)`. -/
def constBallStoppingSet (d : ℕ) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) :=
  fun _ ↦ Metric.closedBall 0 R

/-- Defining equation for `ProbabilityTheory.constBallStoppingSet`. -/
theorem constBallStoppingSet_def (d : ℕ) (R : ℝ) :
    constBallStoppingSet d R = fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.constBallStoppingSet`. -/
@[simp]
theorem constBallStoppingSet_apply (d : ℕ) (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    constBallStoppingSet d R ν = Metric.closedBall 0 R := by rfl

/-- Every constant closed ball `Metric.closedBall 0 R` is a compact stopping set. -/
theorem isCompactStoppingSet_constBall (d : ℕ) (R : ℝ) :
    IsCompactStoppingSet (constBallStoppingSet d R) := by
  refine isCompactStoppingSet_iff _ |>.mpr ⟨fun _ ↦ isCompact_closedBall 0 R, fun K _ ↦ ?_⟩
  by_cases hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ K
  · simp [hsub]
  · simp [hsub]

/-- First shell index `i : Fin (m + 1)` where `c ≤ ν (Metric.closedBall 0 (r i))`, defaulting
to `Fin.last m`. -/
def shellHitIndex {d m : ℕ} (r : Fin (m + 1) → ℝ) (c : ℝ≥0∞)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Fin (m + 1) := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin (m + 1) ↦
      c ≤ ν (Metric.closedBall 0 (r i))).Nonempty
    then (Finset.univ.filter fun i : Fin (m + 1) ↦ c ≤ ν (Metric.closedBall 0 (r i))).min' h
    else Fin.last m

/-- Multi-shell truncated first-hit ball stopping set on `EuclideanSpace ℝ (Fin d)`. -/
def shellHitBall {d m : ℕ} (r : Fin (m + 1) → ℝ) (c : ℝ≥0∞)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (r (shellHitIndex r c ν))

/-- Defining equation for `ProbabilityTheory.shellHitBall`. -/
@[simp]
theorem shellHitBall_def {d m : ℕ} (r : Fin (m + 1) → ℝ) (c : ℝ≥0∞)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    shellHitBall r c ν = Metric.closedBall 0 (r (shellHitIndex r c ν)) := by rfl

/-- Monotone shell-index characterization: for `j < Fin.last m`, `shellHitIndex r c ν ≤ j` iff
`c ≤ ν (Metric.closedBall 0 (r j))`. -/
theorem shellHitIndex_le_iff {d m : ℕ} {r : Fin (m + 1) → ℝ} (hrm : Monotone r)
    {c : ℝ≥0∞} {j : Fin (m + 1)} (hj : j < Fin.last m)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    shellHitIndex r c ν ≤ j ↔ c ≤ ν (Metric.closedBall 0 (r j)) := by
  classical
  dsimp only [shellHitIndex]
  constructor
  · intro hle
    split_ifs at hle with hS
    · have hmem := Finset.min'_mem _ hS
      have hc : c ≤ ν (Metric.closedBall 0 (r _)) := (Finset.mem_filter.mp hmem).2
      exact hc.trans (measure_mono (Metric.closedBall_subset_closedBall (hrm hle)))
    · exact absurd (hle.trans_lt hj) (lt_irrefl _)
  · intro hcj
    split_ifs with hS
    · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
    · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩ hS

/-- Every monotone multi-shell first-hit ball is an unconditional `IsCompactStoppingSet`. -/
theorem isCompactStoppingSet_shellHitBall {d m : ℕ} {r : Fin (m + 1) → ℝ} (hrm : Monotone r)
    (c : ℝ≥0∞) :
    IsCompactStoppingSet (shellHitBall (d := d) r c) := by
  classical
  refine isCompactStoppingSet_iff _ |>.mpr ⟨fun ν ↦ isCompact_closedBall 0 _, fun K _ ↦ ?_⟩
  let S_K := Finset.univ.filter fun i : Fin (m + 1) ↦
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r i) ⊆ K
  by_cases hS_empty : S_K = ∅
  · have h_eq : {ν | shellHitBall (d := d) r c ν ⊆ K} = ∅ := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, shellHitBall_def]
      intro hsub
      have hmem : shellHitIndex r c ν ∈ S_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
      rw [hS_empty] at hmem; exact Finset.notMem_empty _ hmem
    rw [h_eq]; exact @MeasurableSet.empty _ (restrictMeasureAlgebra K)
  · have hS_ne : S_K.Nonempty := Finset.ne_empty_iff_nonempty.mp hS_empty
    by_cases hlast : Fin.last m ∈ S_K
    · have hK_last : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r (Fin.last m)) ⊆ K :=
        (Finset.mem_filter.mp hlast).2
      have h_eq : {ν | shellHitBall (d := d) r c ν ⊆ K} = Set.univ := by
        ext ν; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, shellHitBall_def]
        exact (Metric.closedBall_subset_closedBall (hrm (Fin.le_last _))).trans hK_last
      rw [h_eq]; exact @MeasurableSet.univ _ (restrictMeasureAlgebra K)
    · let j := S_K.max' hS_ne
      have hj_lt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) fun hjeq ↦
        hlast (hjeq ▸ Finset.max'_mem S_K hS_ne)
      have hj_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r j) ⊆ K :=
        (Finset.mem_filter.mp (Finset.max'_mem S_K hS_ne)).2
      have h_eq : {ν | shellHitBall (d := d) r c ν ⊆ K} =
          {ν | c ≤ ν (Metric.closedBall 0 (r j))} := by
        ext ν; simp only [Set.mem_ofPred_eq, shellHitBall_def]
        rw [← shellHitIndex_le_iff hrm hj_lt]
        refine ⟨fun hsub ↦ Finset.le_max' S_K _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩),
          fun hle ↦ (Metric.closedBall_subset_closedBall (hrm hle)).trans hj_sub⟩
      rw [h_eq]
      have hj_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r j)) :=
        measurableSet_closedBall
      refine restrictMeasureAlgebra_mono hj_meas hj_sub _
        (measurableSet_restrictMeasureAlgebra_iff.mpr ?_)
      exact ⟨{μ : Measure (EuclideanSpace ℝ (Fin d)) | c ≤ μ (Metric.closedBall 0 (r j))},
        measurableSet_le measurable_const (Measure.measurable_coe hj_meas),
        by ext ν; simp [Measure.restrict_apply hj_meas]⟩

/-- Continuous truncated first-hit radius `sInf (insert (max 0 R) {r ≥ 0 | 1 ≤ ν(B(0,r))})`. -/
def firstHitRadius {d : ℕ} (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (insert (max 0 R) {r : ℝ | 0 ≤ r ∧ 1 ≤ ν (Metric.closedBall 0 r)})

/-- Defining equation for `ProbabilityTheory.firstHitRadius`. -/
theorem firstHitRadius_def {d : ℕ} (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    firstHitRadius R ν =
      sInf (insert (max 0 R) {r : ℝ | 0 ≤ r ∧ 1 ≤ ν (Metric.closedBall 0 r)}) := by rfl

/-- Continuous truncated first-hit ball on `EuclideanSpace ℝ (Fin d)`. -/
def firstHitBall {d : ℕ} (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (firstHitRadius R ν)

/-- Defining equation for `ProbabilityTheory.firstHitBall`. -/
@[simp]
theorem firstHitBall_def {d : ℕ} (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    firstHitBall R ν = Metric.closedBall 0 (firstHitRadius R ν) := by rfl

private lemma firstHitRadius_nonneg {d : ℕ} (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ firstHitRadius R ν := by
  refine le_csInf ⟨max 0 R, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨hr, _⟩)
  · exact le_max_left 0 R
  · exact hr

private lemma firstHitRadius_le_max {d : ℕ} (R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    firstHitRadius R ν ≤ max 0 R :=
  csInf_le ⟨0, by rintro r (rfl | ⟨hr, _⟩); exacts [le_max_left 0 R, hr]⟩ (Set.mem_insert _ _)

private lemma firstHitRadius_le_iff_of_lt {d : ℕ} (R : ℝ)
    (ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν})
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t < max 0 R) :
    firstHitRadius R ν.val ≤ t ↔ 1 ≤ ν.val (Metric.closedBall 0 t) := by
  have : IsFiniteMeasureOnCompacts ν.val := ν.property
  constructor
  · intro hle
    have h_tendsto :
        Tendsto (fun k : ℕ ↦ ν.val (Metric.closedBall 0 (t + 1 / ((k : ℝ) + 1)))) atTop
          (𝓝 (ν.val (Metric.closedBall 0 t))) := by
      have h_inter :
          (⋂ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (t + 1 / ((k : ℝ) + 1))) =
            Metric.closedBall 0 t := by
        ext x; simp only [Set.mem_iInter, Metric.mem_closedBall]
        refine ⟨fun hk ↦ ?_, fun hle k ↦ le_trans hle (le_add_of_nonneg_right (by positivity))⟩
        by_contra hlt; push Not at hlt
        obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hkx := hk k; linarith
      rw [← h_inter]
      refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
        (fun m n hmn ↦ Metric.closedBall_subset_closedBall (by gcongr))
        ⟨0, ((isCompact_closedBall 0
          (t + 1 / (((0 : ℕ) : ℝ) + 1))).measure_lt_top (μ := ν.val)).ne⟩
    have h_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ ν.val (Metric.closedBall 0 (t + 1 / ((k : ℝ) + 1))) := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr htR)
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
      have htk_lt : t + 1 / ((k : ℝ) + 1) < max 0 R := by
        have hle_k : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by gcongr
        linarith
      have h_csInf : firstHitRadius R ν.val < t + 1 / ((k : ℝ) + 1) :=
        hle.trans_lt (lt_add_of_pos_right t (by positivity))
      obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff
        ⟨0, by rintro r (rfl | ⟨hr, _⟩); exacts [le_max_left 0 R, hr]⟩
        ⟨max 0 R, Set.mem_insert _ _⟩).mp h_csInf
      rcases hr_mem with rfl | ⟨_, hr_nu⟩
      · exact absurd (hr_lt.trans htk_lt) (lt_irrefl _)
      · exact hr_nu.trans (measure_mono (Metric.closedBall_subset_closedBall hr_lt.le))
    exact isClosed_Ici.mem_of_tendsto h_tendsto h_ev
  · intro h1
    exact csInf_le ⟨0, by rintro r (rfl | ⟨hr, _⟩); exacts [le_max_left 0 R, hr]⟩
      (Set.mem_insert_of_mem _ ⟨ht0, h1⟩)

/-- The continuous truncated first-hit ball `firstHitBall R` satisfies the compact stopping-set
measurability property on all locally finite measures. -/
theorem isCompactStoppingSetLF_firstHitBall {d : ℕ} (R : ℝ) :
    (∀ ν, IsCompact (firstHitBall (d := d) R ν)) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        MeasurableSet[MeasurableSpace.comap
          (fun ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} ↦
            ν.val.restrict K) inferInstance]
          {ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} |
            firstHitBall R ν.val ⊆ K} := by
  refine ⟨fun ν ↦ isCompact_closedBall 0 _, fun K hK ↦ ?_⟩
  by_cases h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K
  swap
  · have h_eq : {ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} |
        firstHitBall R ν.val ⊆ K} = ∅ := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, firstHitBall]
      intro hsub
      exact h0K (hsub (Metric.mem_closedBall_self (firstHitRadius_nonneg R ν.val)))
    rw [h_eq]
    exact @MeasurableSet.empty _ (MeasurableSpace.comap
      (fun ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} ↦
        ν.val.restrict K) inferInstance)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h_eq : {ν : {ν : Measure (EuclideanSpace ℝ (Fin 0)) // IsFiniteMeasureOnCompacts ν} |
        firstHitBall R ν.val ⊆ K} = Set.univ := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, firstHitBall]
      intro x _; rwa [Subsingleton.elim x 0]
    rw [h_eq]
    exact @MeasurableSet.univ _ (MeasurableSpace.comap
      (fun ν : {ν : Measure (EuclideanSpace ℝ (Fin 0)) // IsFiniteMeasureOnCompacts ν} ↦
        ν.val.restrict K) inferInstance)
  have : NeZero d := ⟨hd.ne'⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  let T_K : Set ℝ := {t : ℝ | 0 ≤ t ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ⊆ K}
  have hTK_ne : T_K.Nonempty := ⟨0, le_rfl, by simpa using h0K⟩
  obtain ⟨B_K, hBK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hTK_bdd : BddAbove T_K := by
    refine ⟨max B_K 0, fun t ⟨ht0, htK⟩ ↦ ?_⟩
    let y : EuclideanSpace ℝ (Fin d) := t • u
    have hy_norm : ‖y‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0]
    have hy_mem : y ∈ Metric.closedBall 0 t := by
      simp [Metric.mem_closedBall, dist_zero_right, hy_norm]
    have hy_BK : ‖y‖ ≤ B_K := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hBK (htK hy_mem)
    rw [hy_norm] at hy_BK; exact hy_BK.trans (le_max_left _ _)
  let rK := sSup T_K
  have hrK_nonneg : 0 ≤ rK := le_csSup hTK_bdd ⟨le_rfl, by simpa using h0K⟩
  have hrK_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rK ⊆ K := by
    rcases eq_or_lt_of_le hrK_nonneg with hr0 | hr_pos
    · rw [← hr0]; simpa using h0K
    · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rK ⊆ K := by
        intro x hx
        have hlt : dist x 0 < rK := hx
        obtain ⟨t, ⟨_, htK⟩, hxt⟩ := (lt_csSup_iff hTK_bdd hTK_ne).mp hlt
        exact htK hxt.le
      rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) hr_pos.ne']
      exact hK.isClosed.closure_subset_iff.mpr hball
  have hsub_iff (t : ℝ) (ht0 : 0 ≤ t) :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ⊆ K ↔ t ≤ rK :=
    ⟨fun hsub ↦ le_csSup hTK_bdd ⟨ht0, hsub⟩,
      fun hle ↦ (Metric.closedBall_subset_closedBall hle).trans hrK_sub⟩
  by_cases hRrK : max 0 R ≤ rK
  · have h_eq : {ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} |
        firstHitBall R ν.val ⊆ K} = Set.univ := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, firstHitBall]
      exact (hsub_iff _ (firstHitRadius_nonneg R ν.val)).mpr
        ((firstHitRadius_le_max R ν.val).trans hRrK)
    rw [h_eq]
    exact @MeasurableSet.univ _ (MeasurableSpace.comap
      (fun ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} ↦
        ν.val.restrict K) inferInstance)
  · have hrK_lt : rK < max 0 R := lt_of_not_ge hRrK
    have h_eq : {ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} |
        firstHitBall R ν.val ⊆ K} =
        {ν : {ν : Measure (EuclideanSpace ℝ (Fin d)) // IsFiniteMeasureOnCompacts ν} |
          1 ≤ ν.val (Metric.closedBall 0 rK)} := by
      ext ν; simp only [Set.mem_ofPred_eq, firstHitBall]
      rw [hsub_iff _ (firstHitRadius_nonneg R ν.val),
        firstHitRadius_le_iff_of_lt R ν hrK_nonneg hrK_lt]
    rw [h_eq]
    refine ⟨{μ : Measure (EuclideanSpace ℝ (Fin d)) | 1 ≤ μ (Metric.closedBall 0 rK)},
      measurableSet_le measurable_const (Measure.measurable_coe measurableSet_closedBall), ?_⟩
    ext ν
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hrK_sub]

end Witnesses

section WitnessNontrivial

open TauCeti.Probability

/-- Non-degenerate Poisson witness on `EuclideanSpace ℝ (Fin 1)`: for
`Λ := volume.restrict (closedBall 0 3)` and the 2-shell hitting ball
`W := shellHitBall ![1, 2] 1`, `W` is an unconditional `IsCompactStoppingSet` taking distinct
values on `Measure (EuclideanSpace ℝ (Fin 1))`, `A := {ν | W ν ⊆ closedBall 0 1}` is
`stoppedCompactMeasureAlgebra W`-measurable with `0 < Λ.poissonLaw A < 1`, and Zuyev's strong
Markov identity holds on `A`. -/
theorem exists_poisson_shellHitBall_nontrivial :
    let Λ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (Metric.closedBall 0 3)
    let r : Fin 2 → ℝ := ![1, 2]
    let W := shellHitBall (d := 1) r 1
    let A := {ν : Measure (EuclideanSpace ℝ (Fin 1)) | W ν ⊆ Metric.closedBall 0 1}
    IsCompactStoppingSet W ∧
      W (Measure.dirac 0) ≠ W 0 ∧
      MeasurableSet[stoppedCompactMeasureAlgebra W] A ∧
      0 < Λ.poissonLaw A ∧ Λ.poissonLaw A < 1 ∧
      ∫⁻ ω in A, (ENNReal.expNeg (∫⁻ _ in (W ω)ᶜ, (1 : ℝ≥0∞) ∂ω) : ℝ≥0∞) ∂Λ.poissonLaw =
        ∫⁻ ω in A, (ENNReal.expNeg (∫⁻ _ in (W ω)ᶜ,
          (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) ∂Λ.poissonLaw := by
  intro Λ r W A
  have hrm : Monotone r := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
  have hW : IsCompactStoppingSet W := isCompactStoppingSet_shellHitBall hrm 1
  have hA : MeasurableSet[stoppedCompactMeasureAlgebra W] A :=
    hW.measurableSet_subset_stoppedCompactMeasureAlgebra (isCompact_closedBall 0 1)
  have hW_dirac : W (Measure.dirac 0) = Metric.closedBall 0 1 := by
    have hle : shellHitIndex (d := 1) r 1 (Measure.dirac 0) ≤ 0 :=
      (shellHitIndex_le_iff (d := 1) hrm (by decide : (0 : Fin 2) < Fin.last 1)
        (Measure.dirac 0)).mpr (by simp [r, Measure.dirac_apply' _ measurableSet_closedBall])
    have heq0 : shellHitIndex (d := 1) r 1 (Measure.dirac 0) = 0 :=
      le_antisymm hle (Fin.zero_le _)
    simp [W, shellHitBall_def, heq0, r]
  have hW_zero : W 0 = Metric.closedBall 0 2 := by
    have hnot : ¬ shellHitIndex r 1 (0 : Measure (EuclideanSpace ℝ (Fin 1))) ≤ 0 := by
      rw [shellHitIndex_le_iff hrm (by decide : (0 : Fin 2) < Fin.last 1)]
      simp
    have heq1 : shellHitIndex r 1 (0 : Measure (EuclideanSpace ℝ (Fin 1))) = 1 := by
      rcases Fin.lt_or_eq_of_le (Fin.le_last (shellHitIndex (d := 1) r 1 0)) with hlt | heq
      · exact absurd (Nat.le_of_lt_succ hlt) hnot
      · exact heq
    simp [W, shellHitBall_def, heq1, r]
  have hne : W (Measure.dirac 0) ≠ W 0 := by
    rw [hW_dirac, hW_zero]
    intro hballs
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    have hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
      simp [x, Metric.mem_closedBall, dist_zero_right]
    rw [← hballs] at hx2
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
    have hnorm : ‖x‖ = 2 := by simp [x]
    linarith
  have : IsFiniteMeasure Λ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall 0 (3 : ℝ)).measure_lt_top.ne
  have hP : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hΛ_pos : 0 < Λ (Metric.closedBall 0 1) := by
    rw [Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_left.mpr (Metric.closedBall_subset_closedBall (by norm_num))]
    exact (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hΛ_lt : Λ (Metric.closedBall 0 1) < ∞ := measure_lt_top _ _
  have hA_eq : A = {ν : Measure (EuclideanSpace ℝ (Fin 1)) | 1 ≤ ν (Metric.closedBall 0 1)} := by
    ext ν; simp only [A, Set.mem_ofPred_eq, W, shellHitBall_def]
    have hsub_iff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (r (shellHitIndex r 1 ν)) ⊆
        Metric.closedBall 0 1 ↔ shellHitIndex r 1 ν ≤ 0 := by
      refine ⟨fun hsub ↦ ?_, fun hle ↦
        Metric.closedBall_subset_closedBall (by simpa [r] using hrm hle)⟩
      by_contra hnot
      have heq1 : shellHitIndex r 1 ν = 1 := by
        rcases Fin.lt_or_eq_of_le (Fin.le_last (shellHitIndex r 1 ν)) with hlt | heq
        · exact absurd (Nat.le_of_lt_succ hlt) hnot
        · exact heq
      rw [heq1] at hsub
      let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
      have hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (r 1) := by
        simp [x, r, Metric.mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx2
      have hnorm : ‖x‖ = 2 := by simp [x]
      linarith
    rw [hsub_iff, shellHitIndex_le_iff hrm (by decide : (0 : Fin 2) < Fin.last 1)]
    simp [r]
  have hAc_ae : Aᶜ =ᵐ[Λ.poissonLaw] {ν | ν (Metric.closedBall 0 1) = 0} := by
    filter_upwards [hP.ae_exists_eq_natCast measurableSet_closedBall hΛ_lt] with ν ⟨k, hk⟩
    dsimp only [id_eq] at hk
    simp only [Set.mem_compl_iff, hA_eq, Set.mem_ofPred_eq, hk]
    cases k with
    | zero => simp
    | succ k => simp
  have hAc_val : Λ.poissonLaw Aᶜ = (ENNReal.expNeg (Λ (Metric.closedBall 0 1)) : ℝ≥0∞) := by
    rw [measure_congr hAc_ae]
    simpa [Measure.voidProb_def] using
      hP.voidProb_eq (A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        measurableSet_closedBall
  have hA_meas : MeasurableSet A := hW.stoppedCompactMeasureAlgebra_le _ hA
  have hAc_lt_one : Λ.poissonLaw Aᶜ < 1 := by
    rw [hAc_val]; exact ENNReal.expNeg_lt_one hΛ_pos.ne'
  have hAc_pos : 0 < Λ.poissonLaw Aᶜ := by
    rw [hAc_val]
    exact ENNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr hΛ_lt.ne))
  have h_sum : Λ.poissonLaw A + Λ.poissonLaw Aᶜ = 1 := by
    rw [measure_add_measure_compl hA_meas, measure_univ]
  have hA_pos : 0 < Λ.poissonLaw A := by
    by_contra h0
    have hA0 : Λ.poissonLaw A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hA0, zero_add] at h_sum
    exact hAc_lt_one.ne h_sum
  have hA_lt_one : Λ.poissonLaw A < 1 := by
    by_contra h1
    have hge := not_lt.mp h1
    have hle : Λ.poissonLaw A ≤ 1 := prob_le_one
    have hA1 : Λ.poissonLaw A = 1 := le_antisymm hle hge
    rw [hA1] at h_sum
    have h_sum' : (1 : ℝ≥0∞) + Λ.poissonLaw Aᶜ = 1 + 0 := by simpa using h_sum
    have hAc0 : Λ.poissonLaw Aᶜ = 0 := WithTop.add_left_cancel ENNReal.one_ne_top h_sum'
    exact hAc_pos.ne' hAc0
  refine ⟨hW, hne, hA, hA_pos, hA_lt_one, ?_⟩
  exact hP.lintegral_expNeg_restrict_compl_of_compactStoppingSet hW hA measurable_const

end WitnessNontrivial

end ProbabilityTheory
