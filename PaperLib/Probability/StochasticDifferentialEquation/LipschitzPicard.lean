module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Stopping

/-!
# Multidimensional Lipschitz Stochastic Differential Equations and Pathwise Uniqueness

This module develops strong solutions and pathwise uniqueness for autonomous multidimensional
Itô stochastic differential equations
$$dX_t = b(X_t)\,dt + \sum_{k \in \kappa} \sigma_k(X_t)\,dB^{(k)}_t$$
in `EuclideanSpace ℝ ι` (`[Fintype ι]`) driven by a finite family `B` (`[Fintype κ]`) of mutually
independent filtered Brownian motions (`ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`) on
general raw filtrations, under standard Lean axioms:

1. **Product Wiener coordinates and strong SDE solutions**:
   `isFilteredIndepPreBrownian_multiWienerCoord` shows that the coordinate Wiener processes on
   `MultiWienerSpace κ` form an `IsFilteredIndepPreBrownian` family; `IsStrongSDESolution` defines
   strong solutions on raw filtrations, with initial-value identification (`zero_ae_eq`),
   indistinguishability transfer (`congr_indist`), ambient null augmentation and continuous
   modifications (`ambientNullAugmentation`, `exists_continuous_ambientNullAugmentation`), and
   coordinatewise `IsMultiLocalItoProcess` membership (`isMultiLocalItoProcess_coord`).
2. **Stopped local uniqueness and global pathwise uniqueness**:
   `stoppedProcess_eq_ae_of_lipschitzOn` proves stopped pathwise uniqueness on any bounded set `S`
   where two coefficient pairs agree and are Lipschitz, and
   `IsStrongSDESolution.indist_of_lipschitz` deduces global pathwise uniqueness via ambient null
   augmentation and ball-exit stopping times.

Global $L^2$ Picard existence, Gronwall–Doob initial-data stability, general
$\mathcal{F}_0$-measurable initial data, and concrete Brownian witnesses continue in
`PaperLib.Probability.StochasticDifferentialEquation.PicardIteration`.

## Main declarations

* `ProbabilityTheory.isFilteredIndepPreBrownian_multiWienerCoord`
* `ProbabilityTheory.IsStrongSDESolution`, `ProbabilityTheory.isStrongSDESolution_iff`,
  `ProbabilityTheory.IsStrongSDESolution.zero_ae_eq`,
  `ProbabilityTheory.IsStrongSDESolution.congr_indist`,
  `ProbabilityTheory.IsStrongSDESolution.ambientNullAugmentation`,
  `ProbabilityTheory.IsStrongSDESolution.exists_continuous_ambientNullAugmentation`,
  `ProbabilityTheory.IsStrongSDESolution.isMultiLocalItoProcess_coord`
* `ProbabilityTheory.stoppedProcess_eq_ae_of_lipschitzOn`,
  `ProbabilityTheory.IsStrongSDESolution.indist_of_lipschitz`

## References

* Parul Tiwari, Malavika Smitha, Hammed Olawale Fatoyinbo, *Stochastic Modelling and Analysis of
  Within-Farm Highly Pathogenic Avian Influenza Dynamics in Dairy Cattle*, arXiv:2512.15118
  (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Product Wiener `IsFilteredIndepPreBrownian` and `IsStrongSDESolution` -/

section CoreDefs

/-- On canonical product Wiener space `MultiWienerSpace κ` (`[Fintype κ]`), the coordinate Wiener
processes `multiWienerCoord` form an `IsFilteredIndepPreBrownian` family relative to
`multiWienerFiltration κ` and `multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWienerCoord {κ : Type*} [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) multiWienerCoord
      (multiWienerMeasure κ) := by
  refine ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    adapted_multiWienerCoord, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  let m : MeasurableSpace (MultiWienerSpace κ) :=
    ⨆ j : κ, MeasurableSpace.comap (multiWienerCoord j t - multiWienerCoord j s) inferInstance
  exact (@measurable_pi_iff _ _ _ m _ _).mpr (fun k ↦
    (comap_measurable (multiWienerCoord k t - multiWienerCoord k s)).mono (le_iSup (fun j : κ ↦
      MeasurableSpace.comap (multiWienerCoord j t - multiWienerCoord j s) inferInstance) k)
      le_rfl) |>.comap_le

/-- **Strong solution** of the autonomous multidimensional Itô stochastic differential equation
$$dX_t = b(X_t)\,dt + \sum_{k \in \kappa} \sigma_k(X_t)\,dB^{(k)}_t, \qquad X_0 \text{ given,}$$
in `EuclideanSpace ℝ ι` (`[Fintype ι]`, `[Fintype κ]`) on a raw filtration `ℱ`. -/
structure IsStrongSDESolution {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X₀ : Ω → EuclideanSpace ℝ ι)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop where
  /-- Strong `ℱ`-predictability of the solution process `X`. -/
  isStronglyPredictable_X : IsStronglyPredictable ℱ X
  /-- Almost-sure sample-path continuity of `X` on `ℝ≥0`. -/
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  /-- Coordinatewise almost-sure local Lebesgue integrability of the drift `b(X)`. -/
  ae_integrableOn_drift : ∀ i : ι, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    IntegrableOn (fun s ↦ b (X s ω) i) (Ioc 0 T) nnvolume
  /-- Coordinatewise local Brownian integrability of each diffusion `σ k (X)`. -/
  locallyBrownianIntegrable_diff : ∀ i : ι, ∀ k : κ,
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ k (X s ω) i)
  /-- Coordinatewise integral SDE identity up to `P`-indistinguishability. -/
  eq_indist : ∀ i : ι, (fun t ω ↦ X t ω i) ≡ᵐ[P] fun t ω ↦
    X₀ ω i + (∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume) +
      multiLocalItoIntegral hB (fun k s ω' ↦ σ k (X s ω') i) t ω

/-- Definitional `↔` characterization of `ProbabilityTheory.IsStrongSDESolution`. -/
@[simp, grind =]
theorem isStrongSDESolution_iff {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X₀ : Ω → EuclideanSpace ℝ ι}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    IsStrongSDESolution hB b σ X₀ X ↔
      IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ i : ι, ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ b (X s ω) i) (Ioc 0 T) nnvolume) ∧
      (∀ i : ι, ∀ k : κ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ k (X s ω) i)) ∧
      (∀ i : ι, (fun t ω ↦ X t ω i) ≡ᵐ[P] fun t ω ↦
        X₀ ω i + (∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume) +
          multiLocalItoIntegral hB (fun k s ω' ↦ σ k (X s ω') i) t ω) :=
  ⟨fun h ↦ ⟨h.isStronglyPredictable_X, h.ae_continuous_X, h.ae_integrableOn_drift,
      h.locallyBrownianIntegrable_diff, h.eq_indist⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4,
          h5⟩⟩

private lemma isStronglyPredictable_comp_coord {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsStronglyPredictable ℱ X)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (i : ι) :
    IsStronglyPredictable ℱ (fun s ω ↦ g (X s ω) i) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp hg).comp
    hX.measurable).stronglyMeasurable

/-- At time `0`, a strong SDE solution agrees `P`-almost surely with its initial data `X₀`. -/
theorem IsStrongSDESolution.zero_ae_eq {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X₀ : Ω → EuclideanSpace ℝ ι}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (h : IsStrongSDESolution hB b σ X₀ X)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) : X 0 =ᵐ[P] X₀ := by
  filter_upwards [ae_all_iff.mpr fun i : ι ↦ (h.eq_indist i).ae_eq_eval 0, ae_all_iff.mpr
    fun i : ι ↦ hB.multiLocalItoIntegral_zero_time_ae_eq hc (h.locallyBrownianIntegrable_diff i)]
    with ω h1 h2
  ext i; have hi := h1 i; rw [h2 i] at hi; simpa using hi

/-- Transfer of `IsStrongSDESolution` across `P`-indistinguishable processes `X ≡ᵐ[P] X'` and
almost-surely equal initial data `X₀ =ᵐ[P] X₀'`. -/
theorem IsStrongSDESolution.congr_indist {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X₀ X₀' : Ω → EuclideanSpace ℝ ι}
    {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (h : IsStrongSDESolution hB b σ X₀ X)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hσ : ∀ k, Measurable (σ k))
    (hX'_pred : IsStronglyPredictable ℱ X') (hXX' : X ≡ᵐ[P] X') (hX₀ : X₀ =ᵐ[P] X₀') :
    IsStrongSDESolution hB b σ X₀' X' := by
  have hdiff' : ∀ i k, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ k (X' s ω) i) := fun i k ↦
    (h.locallyBrownianIntegrable_diff i k).congr
      (isStronglyPredictable_comp_coord hX'_pred (hσ k) i)
      (hXX'.mono fun _ hω _ ↦ .of_forall fun s ↦ by dsimp only; rw [hω s])
  refine ⟨hX'_pred, ?_, fun i ↦ ?_, hdiff', fun i ↦ ?_⟩
  · filter_upwards [h.ae_continuous_X, hXX'] with ω hcX hω
    rwa [show (fun t ↦ X' t ω) = fun t ↦ X t ω from funext fun t ↦ (hω t).symm]
  · filter_upwards [h.ae_integrableOn_drift i, hXX'] with ω hd hω T
    rw [show (fun s ↦ b (X' s ω) i) = fun s ↦ b (X s ω) i from funext fun s ↦ by rw [hω s]]
    exact hd T
  · have hmi : multiLocalItoIntegral hB (fun k s ω' ↦ σ k (X s ω') i) ≡ᵐ[P]
        multiLocalItoIntegral hB (fun k s ω' ↦ σ k (X' s ω') i) := by
      filter_upwards [ae_all_iff.mpr fun k : κ ↦
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hc k)
          (h.locallyBrownianIntegrable_diff i k)
          (isStronglyPredictable_comp_coord hX'_pred (hσ k) i)
          (fun _ ↦ hXX'.mono fun _ hω ↦ .of_forall fun s ↦ by rw [hω s])] with ω hω t
      simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun k _ ↦ hω k t
    filter_upwards [h.eq_indist i, hXX', hX₀, hmi] with ω heq hω h0 hm t
    rw [← hω t, heq t, h0, hm t]; congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hω s]

/-- Passing to `ℱ.ambientNullAugmentation P` preserves `IsStrongSDESolution`. -/
theorem IsStrongSDESolution.ambientNullAugmentation {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X₀ : Ω → EuclideanSpace ℝ ι}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (h : IsStrongSDESolution hB b σ X₀ X)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    IsStrongSDESolution hB.ambientNullAugmentation b σ X₀ X := by
  have hle := (Filtration.ambientNullAugmentation P).le_closure ℱ
  refine ⟨h.isStronglyPredictable_X.mono (predictable_mono hle), h.ae_continuous_X,
    h.ae_integrableOn_drift,
    fun i k ↦ locallyBrownianIntegrable_mono hle (h.locallyBrownianIntegrable_diff i k), fun i ↦ ?_⟩
  filter_upwards [h.eq_indist i, ae_all_iff.mpr fun k : κ ↦
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
      (hc k) (h.locallyBrownianIntegrable_diff i k)] with ω heq hω t
  rw [heq t]; simp only [multiLocalItoIntegral_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (hω k t).symm

/-- Every strong SDE solution `X` admits an everywhere-continuous modification `X'` adapted to
`ℱ.ambientNullAugmentation P` that remains a strong SDE solution on the augmented filtration. -/
theorem IsStrongSDESolution.exists_continuous_ambientNullAugmentation
    {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X₀ : Ω → EuclideanSpace ℝ ι}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (h : IsStrongSDESolution hB b σ X₀ X)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hσ : ∀ k, Measurable (σ k)) :
    ∃ X' : ℝ≥0 → Ω → EuclideanSpace ℝ ι, Adapted (ℱ.ambientNullAugmentation P) X' ∧
      (∀ ω, Continuous (fun t ↦ X' t ω)) ∧ X' ≡ᵐ[P] X ∧
      IsStrongSDESolution hB.ambientNullAugmentation b σ X₀ X' := by
  obtain ⟨X', hX'_ad, hX'_cont, hX'X⟩ := exists_continuous_adapted_ambientNullAugmentation
    h.isStronglyPredictable_X.stronglyAdapted.adapted h.ae_continuous_X
  have hX'_sa : StronglyAdapted (ℱ.ambientNullAugmentation P) X' := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ.ambientNullAugmentation P t
    exact (hX'_ad t).stronglyMeasurable
  exact ⟨X', hX'_ad, hX'_cont, hX'X, (h.ambientNullAugmentation hc).congr_indist hc hσ
    (hX'_sa.isStronglyPredictable_of_continuous hX'_cont)
    (hX'X.mono fun _ hω t ↦ (hω t).symm) EventuallyEq.rfl⟩

/-- On canonical product Wiener space `MultiWienerSpace κ`, each coordinate `i : ι` of a strong
SDE solution `X` with Borel-measurable drift `b` is an `IsMultiLocalItoProcess`. -/
theorem IsStrongSDESolution.isMultiLocalItoProcess_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ ι}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ ι}
    (h : IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := κ)) b σ X₀ X)
    (hb : Measurable b) (i : ι) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ b (X s ω) i) (fun k s ω ↦ σ k (X s ω) i) := by
  refine ⟨isStronglyPredictable_comp_coord h.isStronglyPredictable_X measurable_id i,
    h.ae_continuous_X.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hc,
    isStronglyPredictable_comp_coord h.isStronglyPredictable_X hb i,
    h.ae_integrableOn_drift i, h.locallyBrownianIntegrable_diff i, ?_⟩
  filter_upwards [h.eq_indist i] with ω hω t
  simpa only [multiLocalItoIntegral_apply, multiWienerLocalItoIntegral_apply] using hω t

end CoreDefs

/-! ### 2. Integral Gronwall Inequality and Stopped Local Uniqueness -/

section StoppedLocalUniqueness

private lemma comap_volume_restrict_Ioc_eq_timeMeasure (T : ℝ≥0) :
    (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = timeMeasure T := by
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def]

private lemma Continuous.integrableOn_Ioc_nnvolume {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Ioc 0 t) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma norm_le_sSup_Icc {E : Type*} [SeminormedAddCommGroup E] {u : ℝ≥0 → E}
    (hu : Continuous u) {t T : ℝ≥0} (ht : t ≤ T) : ‖u t‖ ≤ sSup ((fun s ↦ ‖u s‖) '' Icc 0 T) :=
  le_csSup (isCompact_Icc.image (continuous_norm.comp hu)).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩

private lemma setIntegral_Ioc_pow_nnvolume (m : ℕ) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, (s : ℝ) ^ m ∂nnvolume) = (t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hint : (∫ s in Ioc 0 t, (s : ℝ) ^ m ∂nnvolume) = ∫ r in Ioc 0 (t : ℝ), r ^ m ∂volume := by
    change (∫ s, (fun r : ℝ ↦ r ^ m) (s : ℝ) ∂(nnvolume.restrict (Ioc 0 t))) = _
    rw [← timeMeasure_eq_nnvolume_restrict, ← integral_map NNReal.continuous_coe.aemeasurable
      (continuous_pow m).aestronglyMeasurable, map_coe_timeMeasure t]
  rw [hint, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_pow]
  push_cast; simp [zero_pow (Nat.succ_ne_zero m)]

private lemma gronwall_Ioc_nnvolume {g : ℝ≥0 → ℝ} {T : ℝ≥0} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg_nn : ∀ t ≤ T, 0 ≤ g t) (hg_int : IntegrableOn g (Ioc 0 T) nnvolume)
    (hstep : ∀ t ≤ T, g t ≤ A + C * ∫ s in Ioc 0 t, g s ∂nnvolume) :
    ∀ t ≤ T, g t ≤ A * Real.exp (C * (t : ℝ)) := by
  let K : ℝ := A + C * ∫ s in Ioc 0 T, g s ∂nnvolume
  have hK_le : ∀ t ≤ T, g t ≤ K := fun t ht ↦
    (hstep t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ hg_nn s hs.2))
      (Ioc_subset_Ioc_right ht).eventuallySubset) hC) A)
  have hiter : ∀ (m : ℕ) ⦃t : ℝ≥0⦄, t ≤ T →
      g t ≤ A * (∑ k ∈ Finset.range m, (C * (t : ℝ)) ^ k / (k.factorial : ℝ)) +
        K * ((C * (t : ℝ)) ^ m / (m.factorial : ℝ)) := by
    intro m; induction m with
    | zero => intro t ht; simpa using hK_le t ht
    | succ m ih =>
      intro t ht
      let P_m : ℝ≥0 → ℝ := fun s ↦
        A * (∑ k ∈ Finset.range m, (C * (s : ℝ)) ^ k / (k.factorial : ℝ)) +
          K * ((C * (s : ℝ)) ^ m / (m.factorial : ℝ))
      have hmono : (∫ s in Ioc 0 t, g s ∂nnvolume) ≤ ∫ s in Ioc 0 t, P_m s ∂nnvolume :=
        setIntegral_mono_on (hg_int.mono_set (Ioc_subset_Ioc_right ht))
          ((by fun_prop : Continuous P_m).integrableOn_Ioc_nnvolume t) measurableSet_Ioc
          fun s hs ↦ ih (hs.2.trans ht)
      have hterm : ∀ k : ℕ, (∫ s in Ioc 0 t, (C * (s : ℝ)) ^ k / (k.factorial : ℝ) ∂nnvolume) =
          C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun k ↦ by
        rw [show (fun s : ℝ≥0 ↦ (C * (s : ℝ)) ^ k / (k.factorial : ℝ)) =
          fun s : ℝ≥0 ↦ (C ^ k / (k.factorial : ℝ)) * (s : ℝ) ^ k by ext s; rw [mul_pow]; ring,
          integral_const_mul, setIntegral_Ioc_pow_nnvolume]
      have hint_Pm : (∫ s in Ioc 0 t, P_m s ∂nnvolume) =
          A * (∑ k ∈ Finset.range m,
            C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) +
          K * (C ^ m / (m.factorial : ℝ) * ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) := by
        have h1 : IntegrableOn
            (fun s : ℝ≥0 ↦ ∑ k ∈ Finset.range m, (C * (s : ℝ)) ^ k / (k.factorial : ℝ))
            (Ioc 0 t) nnvolume := (by fun_prop : Continuous _).integrableOn_Ioc_nnvolume t
        have h2 : IntegrableOn (fun s : ℝ≥0 ↦ (C * (s : ℝ)) ^ m / (m.factorial : ℝ))
            (Ioc 0 t) nnvolume := (by fun_prop : Continuous _).integrableOn_Ioc_nnvolume t
        simp only [P_m]; rw [integral_add (h1.const_mul A) (h2.const_mul K), integral_const_mul,
          integral_const_mul, hterm m, integral_finsetSum (Finset.range m) fun k _ ↦
            (by fun_prop : Continuous _).integrableOn_Ioc_nnvolume t]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ hterm k
      have hfac : ∀ k : ℕ,
          C * (C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
            (C * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k ↦ by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ']; ring
      have hsum_eq : C * (∑ k ∈ Finset.range m,
          C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range m, (C * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hfac k
      refine ((hstep t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left hmono hC) A)).trans_eq
        ?_
      rw [hint_Pm, Finset.sum_range_succ', mul_add, mul_left_comm C A _, hsum_eq,
        mul_left_comm C K _, hfac m]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
  intro t ht
  have htend : Tendsto (fun m : ℕ ↦ A * Real.exp (C * (t : ℝ)) +
      K * ((C * (t : ℝ)) ^ m / (m.factorial : ℝ))) atTop (𝓝 (A * Real.exp (C * (t : ℝ)))) := by
    simpa using tendsto_const_nhds.add
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (C * (t : ℝ))).const_mul K)
  exact ge_of_tendsto' htend fun m ↦ (hiter m ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hC t.coe_nonneg) m) hA)
    le_rfl)

private lemma sq_setIntegral_Ioc_le_of_integrableOn {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 t) nnvolume)
    (hf2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc 0 t) nnvolume) :
    (∫ s in Ioc 0 t, f s ∂nnvolume) ^ 2 ≤ (t : ℝ) * ∫ s in Ioc 0 t, (f s) ^ 2 ∂nnvolume := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  let I : ℝ := ∫ s in Ioc 0 t, f s ∂nnvolume; let c : ℝ := I / (t : ℝ)
  have hnonneg : 0 ≤ ∫ s in Ioc 0 t, (f s - c) ^ 2 ∂nnvolume := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : (∫ s in Ioc 0 t, (f s - c) ^ 2 ∂nnvolume) =
      ((∫ s in Ioc 0 t, (f s) ^ 2 ∂nnvolume) - (2 * c) * I) + (t : ℝ) * c ^ 2 := by
    have hs_i : IntegrableOn (fun s ↦ (f s) ^ 2 - (2 * c) * f s) (Ioc 0 t) nnvolume :=
      hf2.sub (hf.const_mul (2 * c))
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ show (f s - c) ^ 2 =
        ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 by ring),
      integral_add hs_i (integrableOn_const (C := c ^ 2) (by simp)),
      integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
  rw [h1] at hnonneg
  have halg : (t : ℝ) * ((2 * c) * I - (t : ℝ) * c ^ 2) = I ^ 2 := by
    dsimp only [c]; field_simp [ht_pos.ne']; ring
  nlinarith [mul_nonneg ht_pos.le hnonneg]

private lemma continuous_stoppedProcess_path {Ω E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hc : Continuous (fun t ↦ X t ω)) :
    Continuous (fun t ↦ stoppedProcess X τ t ω) := by
  cases hτ : τ ω with
  | top => rwa [show (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) = fun t ↦ X t ω from
      funext fun t ↦ stoppedProcess_eq_of_le (hτ ▸ le_top)]
  | coe u =>
    rw [show (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) = fun t ↦ X (min t u) ω by
      ext t; simp only [stoppedProcess, hτ, ← WithTop.coe_min]; rfl]
    exact hc.comp (continuous_id.min continuous_const)

private lemma setIntegral_Ioc_ite_le_eq_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd ((WithTop.coe_le_coe.mpr hs.2).trans hle) hnot
  · have hlt := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτ ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s
      by_cases hs : s ∈ Ioc 0 u
      · have hst : s ∈ Ioc 0 t := ⟨hs.1, hs.2.trans hut⟩
        rw [indicator_of_mem hst, indicator_of_mem hs,
          ite_eq_left_iff.mpr fun hnot ↦ absurd (WithTop.coe_le_coe.mpr hs.2) hnot]
      · rw [indicator_of_notMem hs]; by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst,
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨hst.1, WithTop.coe_le_coe.mp h⟩ hs]
        · rw [indicator_of_notMem hst]

private lemma integrableOn_ite_le_path {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {ω : Ω} (hf : IntegrableOn (fun s ↦ f s ω) (Ioc 0 T) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0)
      (Ioc 0 T) nnvolume := by
  cases hτ : τ ω with
  | top => simpa only [le_top, ↓reduceIte] using hf
  | coe u =>
    rw [show (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then f s ω else 0) =
      (Iic u).indicator (fun s ↦ f s ω) by ext s; simp only [WithTop.coe_le_coe, indicator_apply,
        mem_Iic]]
    exact hf.indicator measurableSet_Iic

private lemma euclidean_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma ae_prod_timeMeasure_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  QuasiMeasurePreserving.ae (p := fun s : ℝ≥0 ↦ s ≤ T) Measure.quasiMeasurePreserving_fst <| by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ hs ↦ hs.2)

private lemma aestronglyMeasurable_uncurry_of_isStronglyProgressive {Ω E : Type*}
    [TopologicalSpace E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → E} (hprog : IsStronglyProgressive ℱ U)
    (T : ℝ≥0) : AEStronglyMeasurable (Function.uncurry U) ((timeMeasure T).prod P) := by
  let clip : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (⟨min p.1 T, min_le_right _ _⟩, p.2)
  have hclip : @Measurable (ℝ≥0 × Ω) (Iic T × Ω) inferInstance
      (@Prod.instMeasurableSpace (Iic T) Ω inferInstance (ℱ T)) clip :=
    @Measurable.prodMk (ℝ≥0 × Ω) inferInstance (Iic T) Ω inferInstance (ℱ T) _ _
      ((measurable_fst.min measurable_const).subtype_mk) (measurable_snd.mono le_rfl (ℱ.le T))
  have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ U (clip p).1.val (clip p).2) :=
    (hprog T).comp_measurable hclip
  refine hsm.aestronglyMeasurable.congr ((ae_prod_timeMeasure_le P T).mono fun p hp ↦ ?_)
  dsimp only [clip, Function.uncurry]; rw [min_eq_left hp]

private lemma integral_sq_indepMultiIto_eq {Ω κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k)) (t : ℝ≥0) :
    ∫ ω, (indepMultiIto hB H t ω) ^ 2 ∂P =
      ∑ k : κ, ∫ s in Ioc 0 t, (∫ ω, (H k s ω) ^ 2 ∂P) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  rw [hB.integral_sq_indepMultiIto hc hH t]
  have hH2 : ∀ k : κ, Integrable (fun p : ℝ≥0 × Ω ↦ (H k p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    fun k ↦ by
      have hmem := (hH k).memLp t; rw [comap_volume_restrict_Ioc_eq_timeMeasure t] at hmem
      exact hmem.integrable_sq
  rw [show multiItoQuadVar H t = fun ω ↦ ∑ k : κ, itoQuadVar (H k) t ω by
      ext; simp [multiItoQuadVar_apply],
    integral_finsetSum Finset.univ fun k _ ↦ by
      simpa only [itoQuadVar_def, timeMeasure_eq_nnvolume_restrict] using
        (hH2 k).integral_prod_right]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [itoQuadVar_apply, timeMeasure_eq_nnvolume_restrict] using
      (integral_prod_symm _ (hH2 k)).symm.trans (integral_prod _ (hH2 k))

private lemma sum_sq_setIntegral_Ioc_le {ι : Type*} [Fintype ι] {d : ι → ℝ≥0 → ℝ} {z : ℝ≥0 → ℝ}
    {T t : ℝ≥0} {c : ℝ} (ht : t ≤ T) (hc : 0 ≤ c) (hz_nn : ∀ s, 0 ≤ z s)
    (hz_int : IntegrableOn z (Ioc 0 t) nnvolume)
    (hd_int : ∀ i, IntegrableOn (d i) (Ioc 0 t) nnvolume)
    (hpt : ∀ s, ∑ i : ι, (d i s) ^ 2 ≤ c * z s) :
    (∑ i : ι, (∫ s in Ioc 0 t, d i s ∂nnvolume) ^ 2) ≤
      (T : ℝ) * c * ∫ s in Ioc 0 t, z s ∂nnvolume := by
  have hd2 : ∀ i, IntegrableOn (fun s ↦ (d i s) ^ 2) (Ioc 0 t) nnvolume := fun i ↦
    (hz_int.const_mul c).mono' ((hd_int i).aestronglyMeasurable.pow 2) (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j s)) (Finset.mem_univ i)).trans (hpt s))
  refine (Finset.sum_le_sum fun i _ ↦
    sq_setIntegral_Ioc_le_of_integrableOn (hd_int i) (hd2 i)).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hd2 i]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrable_finsetSum Finset.univ fun i _ ↦ hd2 i) (hz_int.const_mul c)
    measurableSet_Ioc fun s _ ↦ hpt s) t.coe_nonneg).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
    (mul_nonneg hc (integral_nonneg hz_nn))

private lemma sum_integral_sq_indepMultiIto_le {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {G : ι → κ → ℝ≥0 → Ω → ℝ} (hG_bi : ∀ i k, BrownianIntegrable ℱ P (G i k))
    {Z : ℝ≥0 → Ω → ℝ} (hZ_eval : ∀ s, Integrable (Z s) P) {T t : ℝ≥0} (ht : t ≤ T)
    (hg_int : IntegrableOn (fun s ↦ ∫ ω, Z s ω ∂P) (Ioc 0 T) nnvolume) {c : ℝ}
    (hpt : ∀ᵐ ω ∂P, ∀ s k, ∑ i : ι, (G i k s ω) ^ 2 ≤ c * Z s ω) :
    (∑ i : ι, ∫ ω, (indepMultiIto hB (G i) t ω) ^ 2 ∂P) ≤
      (Fintype.card κ : ℝ) * c * ∫ s in Ioc 0 t, (∫ ω, Z s ω ∂P) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  simp_rw [integral_sq_indepMultiIto_eq hB hc (fun k ↦ hG_bi _ k) t]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun _ : κ ↦ c * ∫ s in Ioc 0 t, (∫ ω, Z s ω ∂P) ∂nnvolume) fun k _ ↦ ?_).trans_eq
    (by simp [mul_assoc])
  have hk_int : ∀ i : ι, IntegrableOn (fun s ↦ ∫ ω, (G i k s ω) ^ 2 ∂P) (Ioc 0 t) nnvolume :=
    fun i ↦ by
      have hmem := (hG_bi i k).memLp t; rw [comap_volume_restrict_Ioc_eq_timeMeasure t] at hmem
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact hmem.integrable_sq.integral_prod_left
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hk_int i, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun i _ ↦ hk_int i)
    ((hg_int.mono_set (Ioc_subset_Ioc_right ht)).const_mul c) measurableSet_Ioc fun s _ ↦ ?_
  have hG2_ω : ∀ i : ι, Integrable (fun ω ↦ (G i k s ω) ^ 2) P := fun i ↦
    ((hZ_eval s).const_mul c).mono'
      ((((hG_bi i k).isStronglyPredictable.stronglyAdapted s).mono
        (ℱ.le s)).aestronglyMeasurable.pow 2)
      (hpt.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (G j k s ω))
          (Finset.mem_univ i)).trans (hω s k))
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hG2_ω i, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hG2_ω i)
    ((hZ_eval s).const_mul c) (hpt.mono fun ω hω ↦ hω s k)

/-- **Stopped local uniqueness on a bounded Lipschitz domain**: if two strong SDE solutions `X`
and `Y` agree at time `0` on `A ∈ ℱ 0` and remain inside a bounded set `S` up to an `ℱ`-stopping
time `τ` on `A`, where `(b₁, σ₁)` and `(b₂, σ₂)` agree and are `L`-Lipschitz on `S`, then the
stopped processes `stoppedProcess X τ` and `stoppedProcess Y τ` agree `P`-almost surely on `A` at
all times simultaneously. -/
theorem stoppedProcess_eq_ae_of_lipschitzOn {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b₁ b₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ₁ σ₂ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {X₀ Y₀ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsStrongSDESolution hB b₁ σ₁ X₀ X) (hY : IsStrongSDESolution hB b₂ σ₂ Y₀ Y)
    {S : Set (EuclideanSpace ℝ ι)} (hS : Bornology.IsBounded S)
    {L : ℝ≥0} (hb_lip : LipschitzOnWith L b₁ S) (hσ_lip : ∀ k, LipschitzOnWith L (σ₁ k) S)
    (hb_eq : Set.EqOn b₁ b₂ S) (hσ_eq : ∀ k, Set.EqOn (σ₁ k) (σ₂ k) S)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hXY₀ : ∀ᵐ ω ∂P, ω ∈ A → X₀ ω = Y₀ ω)
    (hXY_mem : ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ S ∧ Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ≥0, stoppedProcess X τ t ω = stoppedProcess Y τ t ω := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ ι)).mp hS
  let R₀ : ℝ := max r 0
  have hS_norm : ∀ x ∈ S, ‖x‖ ≤ R₀ := fun x hx ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hr hx : ‖x‖ ≤ r).trans
      (le_max_left r 0)
  let indA : Ω → ℝ := A.indicator 1
  have hindA_sm : StronglyMeasurable[ℱ 0] indA := stronglyMeasurable_const.indicator hA
  have hindA_m : StronglyMeasurable indA := hindA_sm.mono (ℱ.le 0)
  have hindA_nn : ∀ ω, 0 ≤ indA ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hindA_pred : IsStronglyPredictable ℱ (fun _ ω ↦ indA ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr hindA_sm).isStronglyPredictable
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ indA ω * ‖stoppedProcess X τ t ω - stoppedProcess Y τ t ω‖ ^ 2
  have hZ_nn : ∀ t ω, 0 ≤ Z t ω := fun t ω ↦ mul_nonneg (hindA_nn ω) (sq_nonneg _)
  have hspX_prog := hX.isStronglyPredictable_X.isStronglyProgressive.stoppedProcess hτ
  have hspY_prog := hY.isStronglyPredictable_X.isStronglyProgressive.stoppedProcess hτ
  have hZ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω ≤ 4 * R₀ ^ 2 := by
    filter_upwards [hXY_mem] with ω hmem t
    by_cases hωA : ω ∈ A
    · obtain ⟨hx, hy⟩ : stoppedProcess X τ t ω ∈ S ∧ stoppedProcess Y τ t ω ∈ S := by
        by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
        · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht]; exact hmem hωA t ht
        · have hlt := lt_of_not_ge ht
          cases hτw : τ ω with
          | top => exact absurd (hτw ▸ le_top) ht
          | coe u =>
            rw [stoppedProcess_eq_of_ge hlt.le, stoppedProcess_eq_of_ge hlt.le,
              show (τ ω).untopA = u by rw [hτw]; rfl]
            exact hmem hωA u (hτw ▸ le_rfl)
      have hdiff : ‖stoppedProcess X τ t ω - stoppedProcess Y τ t ω‖ ≤ 2 * R₀ := by
        linarith [norm_sub_le (stoppedProcess X τ t ω) (stoppedProcess Y τ t ω),
          hS_norm _ hx, hS_norm _ hy]
      dsimp only [Z, indA]; rw [indicator_of_mem hωA, Pi.one_apply, one_mul]
      nlinarith [norm_nonneg (stoppedProcess X τ t ω - stoppedProcess Y τ t ω)]
    · simp [Z, indA, indicator_of_notMem hωA, sq_nonneg]
  have hZ_int_eval : ∀ t : ℝ≥0, Integrable (Z t) P := fun t ↦
    Integrable.of_bound
      (hindA_m.mul ((((hspX_prog.stronglyAdapted t).mono (ℱ.le t)).sub
        ((hspY_prog.stronglyAdapted t).mono (ℱ.le t))).norm.pow 2)).aestronglyMeasurable
      (4 * R₀ ^ 2)
      (hZ_bdd.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn t ω)]; exact hω t)
  have hZ_prod_int : ∀ T : ℝ≥0, Integrable (Function.uncurry Z) ((timeMeasure T).prod P) :=
    fun T ↦ Integrable.of_bound
      (((hindA_m.comp_measurable measurable_snd).aestronglyMeasurable).mul
        (((aestronglyMeasurable_uncurry_of_isStronglyProgressive (P := P) hspX_prog T).sub
          (aestronglyMeasurable_uncurry_of_isStronglyProgressive
            (P := P) hspY_prog T)).norm.pow 2)) (4 * R₀ ^ 2) <| by
      filter_upwards [QuasiMeasurePreserving.ae (p := fun ω : Ω ↦ ∀ t : ℝ≥0, Z t ω ≤ 4 * R₀ ^ 2)
        Measure.quasiMeasurePreserving_snd hZ_bdd] with p hp
      change ‖Z p.1 p.2‖ ≤ 4 * R₀ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn p.1 p.2)]; exact hp p.1
  let D : ι → κ → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    if (s : WithTop ℝ≥0) ≤ τ ω then σ₁ k (X s ω) i - σ₂ k (Y s ω) i else 0
  have hD_loc : ∀ i k, LocallyBrownianIntegrable ℱ P (D i k) := fun i k ↦
    ((hX.locallyBrownianIntegrable_diff i k).sub
      (hY.locallyBrownianIntegrable_diff i k)).ite_le hτ
  let G : ι → κ → ℝ≥0 → Ω → ℝ := fun i k s ω ↦ indA ω * D i k s ω
  have hG_pred : ∀ i k, IsStronglyPredictable ℱ (G i k) := fun i k ↦
    hindA_pred.mul (hD_loc i k).isStronglyPredictable
  have hG_est : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (∀ k : κ, ∑ i : ι, (G i k s ω) ^ 2 ≤ (L : ℝ) ^ 2 * Z s ω) ∧
      (∀ i k, |G i k s ω| ≤ 2 * (L : ℝ) * R₀) := by
    filter_upwards [hXY_mem] with ω hmem s
    by_cases hcond : ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω
    · obtain ⟨hωA, hsτ⟩ := hcond
      have hind1 : indA ω = 1 := indicator_of_mem hωA _
      obtain ⟨hxS, hyS⟩ := hmem hωA s hsτ
      have hxy2R : ‖X s ω - Y s ω‖ ≤ 2 * R₀ := by
        linarith [norm_sub_le (X s ω) (Y s ω), hS_norm _ hxS, hS_norm _ hyS]
      have hGi_eq : ∀ i k, G i k s ω = (σ₁ k (X s ω) - σ₁ k (Y s ω)) i := fun i k ↦ by
        dsimp only [G, D]
        rw [hind1, one_mul, ite_eq_left_iff.mpr fun h ↦ absurd hsτ h, (hσ_eq k hyS).symm]; rfl
      have hlip : ∀ k, ‖σ₁ k (X s ω) - σ₁ k (Y s ω)‖ ≤ (L : ℝ) * ‖X s ω - Y s ω‖ := fun k ↦ by
        simpa [dist_eq_norm] using (hσ_lip k).dist_le_mul (X s ω) hxS (Y s ω) hyS
      refine ⟨fun k ↦ ?_, fun i k ↦ ?_⟩
      · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip k) 2
        rw [show (∑ i : ι, (G i k s ω) ^ 2) = ‖σ₁ k (X s ω) - σ₁ k (Y s ω)‖ ^ 2 by
          rw [euclidean_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hGi_eq i k]]
        rw [mul_pow] at hsq; dsimp only [Z]
        rwa [hind1, one_mul, stoppedProcess_eq_of_le hsτ, stoppedProcess_eq_of_le hsτ]
      · rw [hGi_eq i k, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ i).trans ((hlip k).trans (by
          have hL : (0 : ℝ) ≤ L := L.coe_nonneg; nlinarith))
    · have hG0 : ∀ i k, G i k s ω = 0 := fun i k ↦ by
        by_cases hωA : ω ∈ A
        · dsimp only [G, D]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond ⟨hωA, h⟩), mul_zero]
        · simp [G, indA, indicator_of_notMem hωA]
      have hR0 : 0 ≤ R₀ := le_max_right r 0
      refine ⟨fun _ ↦ ?_, fun i k ↦ by rw [hG0 i k, abs_zero]; positivity⟩
      simp only [hG0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (hZ_nn s ω)
  have hG_bi : ∀ i k, BrownianIntegrable ℱ P (G i k) := fun i k ↦ ⟨hG_pred i k, fun T ↦ by
    rw [comap_volume_restrict_Ioc_eq_timeMeasure T]
    refine MemLp.of_bound (((hG_pred i k).mono ℱ.predictable_le_prod).aestronglyMeasurable)
      (2 * (L : ℝ) * R₀) ?_
    filter_upwards [QuasiMeasurePreserving.ae
      (p := fun ω : Ω ↦ ∀ s : ℝ≥0, |G i k s ω| ≤ 2 * (L : ℝ) * R₀)
      Measure.quasiMeasurePreserving_snd (hG_est.mono fun _ hω s ↦ (hω s).2 i k)] with p hp
    change ‖G i k p.1 p.2‖ ≤ 2 * (L : ℝ) * R₀; rw [Real.norm_eq_abs]; exact hp p.1⟩
  let g : ℝ≥0 → ℝ := fun t ↦ ∫ ω, Z t ω ∂P
  have hg_zero : ∀ t : ℝ≥0, g t = 0 := fun T ↦ by
    have hg_nn : ∀ t ≤ T, 0 ≤ g t := fun t _ ↦ integral_nonneg (hZ_nn t)
    have hg_int : IntegrableOn g (Ioc 0 T) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact (hZ_prod_int T).integral_prod_left
    have hstep : ∀ t ≤ T, g t ≤ 0 + (2 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2) *
        ∫ s in Ioc 0 t, g s ∂nnvolume := fun t ht ↦ by
      let bDiff : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦
        if (s : WithTop ℝ≥0) ≤ τ ω then b₁ (X s ω) i - b₂ (Y s ω) i else 0
      have hmi_sub : ∀ i : ι,
          stoppedProcess (multiLocalItoIntegral hB (fun k s ω' ↦ σ₁ k (X s ω') i)) τ t -
            stoppedProcess (multiLocalItoIntegral hB (fun k s ω' ↦ σ₂ k (Y s ω') i)) τ t =ᵐ[P]
          multiLocalItoIntegral hB (D i) t := fun i ↦ by
        filter_upwards [(hB.stoppedProcess_multiLocalItoIntegral_indist hc
            (hX.locallyBrownianIntegrable_diff i) hτ).ae_eq_eval t,
          (hB.stoppedProcess_multiLocalItoIntegral_indist hc
            (hY.locallyBrownianIntegrable_diff i) hτ).ae_eq_eval t, ae_all_iff.mpr fun k : κ ↦
            ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hc k)
              ((hX.locallyBrownianIntegrable_diff i k).ite_le hτ)
              ((hY.locallyBrownianIntegrable_diff i k).ite_le hτ)).ae_eq_eval t] with ω h1 h2 h3
        simp only [Pi.sub_apply, h1, h2, multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := (h3 k).symm
        rwa [show ((fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then σ₁ k (X s ω') i else 0) -
          fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then σ₂ k (Y s ω') i else 0) = D i k by
            ext s ω'; dsimp only [Pi.sub_apply, D]; split_ifs <;> simp] at hk
      have hmi_on_A : ∀ i : ι, ∀ᵐ ω ∂P,
          ω ∈ A → multiLocalItoIntegral hB (D i) t ω = indepMultiIto hB (G i) t ω := fun i ↦ by
        filter_upwards [ae_all_iff.mpr fun k : κ ↦
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_on_event_ae
            (hc k) (hD_loc i k) (hG_bi i k) t] with ω hω hωA
        simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
        exact Finset.sum_congr rfl fun k _ ↦ hω k fun _ _ ↦ by simp [G, indA, indicator_of_mem hωA]
      have hpt_bound : ∀ᵐ ω ∂P,
          Z t ω ≤ 2 * (T : ℝ) * (L : ℝ) ^ 2 * (∫ s in Ioc 0 t, Z s ω ∂nnvolume) +
            2 * ∑ i : ι, (indepMultiIto hB (G i) t ω) ^ 2 := by
        filter_upwards [hXY₀, hXY_mem, ae_all_iff.mpr hX.eq_indist, ae_all_iff.mpr hY.eq_indist,
          ae_all_iff.mpr hX.ae_integrableOn_drift, ae_all_iff.mpr hY.ae_integrableOn_drift,
          ae_all_iff.mpr hmi_sub, ae_all_iff.mpr hmi_on_A, hX.ae_continuous_X,
          hY.ae_continuous_X] with ω h0 hmem heqX heqY hdX hdY hmsub hmA hcX hcY
        have hZ_int : IntegrableOn (fun s ↦ Z s ω) (Ioc 0 t) nnvolume :=
          (continuous_const.mul (((continuous_stoppedProcess_path hcX).sub
            (continuous_stoppedProcess_path hcY)).norm.pow 2)).integrableOn_Ioc_nnvolume t
        by_cases hωA : ω ∈ A
        · have hind1 : indA ω = 1 := indicator_of_mem hωA _
          have hcoord_sq : ∀ i : ι, (stoppedProcess X τ t ω i - stoppedProcess Y τ t ω i) ^ 2 ≤
              2 * (∫ s in Ioc 0 t, bDiff i s ω ∂nnvolume) ^ 2 +
                2 * (indepMultiIto hB (G i) t ω) ^ 2 := fun i ↦ by
            let u0 : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
            have hb1_i :=
              integrableOn_ite_le_path (f := fun s ω' ↦ b₁ (X s ω') i) (τ := τ) (hdX i t)
            have hb2_i :=
              integrableOn_ite_le_path (f := fun s ω' ↦ b₂ (Y s ω') i) (τ := τ) (hdY i t)
            have hdrift_sub : (∫ s in Ioc 0 u0, b₁ (X s ω) i ∂nnvolume) -
                (∫ s in Ioc 0 u0, b₂ (Y s ω) i ∂nnvolume) =
                ∫ s in Ioc 0 t, bDiff i s ω ∂nnvolume := by
              change stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, b₁ (X s ω') i ∂nnvolume) τ t ω -
                stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, b₂ (Y s ω') i ∂nnvolume) τ t ω = _
              rw [← setIntegral_Ioc_ite_le_eq_stoppedProcess (f := fun s ω' ↦ b₁ (X s ω') i) t ω,
                ← setIntegral_Ioc_ite_le_eq_stoppedProcess (f := fun s ω' ↦ b₂ (Y s ω') i) t ω,
                ← integral_sub hb1_i hb2_i]
              exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
                dsimp only [bDiff]; split_ifs <;> simp
            have hdiff_eq : stoppedProcess X τ t ω i - stoppedProcess Y τ t ω i =
                (∫ s in Ioc 0 t, bDiff i s ω ∂nnvolume) + indepMultiIto hB (G i) t ω := by
              have hm1 := hmsub i; dsimp only [Pi.sub_apply, stoppedProcess] at hm1 ⊢
              linarith [heqX i u0, heqY i u0,
                congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) (h0 hωA), hdrift_sub, hm1, hmA i hωA]
            rw [hdiff_eq]
            nlinarith [sq_nonneg ((∫ s in Ioc 0 t, bDiff i s ω ∂nnvolume) -
              indepMultiIto hB (G i) t ω)]
          have hcs_sum := sum_sq_setIntegral_Ioc_le (d := fun i s ↦ bDiff i s ω)
            (z := fun s ↦ Z s ω) ht (sq_nonneg (L : ℝ)) (fun s ↦ hZ_nn s ω) hZ_int
            (fun i ↦ integrableOn_ite_le_path (τ := τ)
              (f := fun s ω' ↦ b₁ (X s ω') i - b₂ (Y s ω') i) ((hdX i t).sub (hdY i t)))
            fun s ↦ by
              by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
              · obtain ⟨hxS, hyS⟩ := hmem hωA s hsτ
                have hlip : ‖b₁ (X s ω) - b₁ (Y s ω)‖ ≤ (L : ℝ) * ‖X s ω - Y s ω‖ := by
                  simpa [dist_eq_norm] using hb_lip.dist_le_mul (X s ω) hxS (Y s ω) hyS
                have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
                rw [show (∑ i : ι, (bDiff i s ω) ^ 2) = ‖b₁ (X s ω) - b₁ (Y s ω)‖ ^ 2 by
                  rw [euclidean_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                  dsimp only [bDiff]
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsτ h, (hb_eq hyS).symm]; rfl]
                rw [mul_pow] at hsq; dsimp only [Z]
                rwa [hind1, one_mul, stoppedProcess_eq_of_le hsτ, stoppedProcess_eq_of_le hsτ]
              · simp only [show ∀ i, bDiff i s ω = 0 from fun _ ↦
                    ite_eq_right_iff.mpr fun h ↦ absurd h hsτ,
                  ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
                exact mul_nonneg (sq_nonneg _) (hZ_nn s ω)
          rw [show Z t ω = ∑ i : ι, (stoppedProcess X τ t ω i - stoppedProcess Y τ t ω i) ^ 2 by
            dsimp only [Z]; rw [hind1, one_mul, euclidean_norm_sq_eq]; rfl]
          refine (Finset.sum_le_sum fun i _ ↦ hcoord_sq i).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
        · simp only [Z, indA, indicator_of_notMem hωA, zero_mul, integral_zero, mul_zero, zero_add]
          exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hint1 : Integrable (fun ω ↦ ∫ s in Ioc 0 t, Z s ω ∂nnvolume) P := by
        simpa only [Function.uncurry, timeMeasure_eq_nnvolume_restrict] using
          (hZ_prod_int t).integral_prod_right
      have hint2 : ∀ i : ι, Integrable (fun ω ↦ (indepMultiIto hB (G i) t ω) ^ 2) P := fun i ↦
        (hB.memLp_indepMultiIto hc (hG_bi i) t).integrable_sq
      have hfub_Z : (∫ ω, (∫ s in Ioc 0 t, Z s ω ∂nnvolume) ∂P) =
          ∫ s in Ioc 0 t, g s ∂nnvolume := by
        simpa only [Function.uncurry, timeMeasure_eq_nnvolume_restrict] using
          (integral_prod_symm _ (hZ_prod_int t)).symm.trans (integral_prod _ (hZ_prod_int t))
      have hito_sum := sum_integral_sq_indepMultiIto_le hB hc hG_bi hZ_int_eval ht hg_int
        (hG_est.mono fun _ hω s k ↦ (hω s).1 k)
      refine (integral_mono_ae (g := fun ω ↦
          2 * (T : ℝ) * (L : ℝ) ^ 2 * (∫ s in Ioc 0 t, Z s ω ∂nnvolume) +
            2 * ∑ i : ι, (indepMultiIto hB (G i) t ω) ^ 2) (hZ_int_eval t)
        ((hint1.const_mul _).add ((integrable_finsetSum Finset.univ fun i _ ↦ hint2 i).const_mul 2))
        hpt_bound).trans ?_
      rw [integral_add (hint1.const_mul _)
        ((integrable_finsetSum Finset.univ fun i _ ↦ hint2 i).const_mul 2),
        integral_const_mul, integral_const_mul, hfub_Z,
        integral_finsetSum Finset.univ fun i _ ↦ hint2 i]
      linarith
    have hle0 := gronwall_Ioc_nnvolume le_rfl (by positivity) hg_nn hg_int hstep T le_rfl
    rw [zero_mul] at hle0; exact le_antisymm hle0 (hg_nn T le_rfl)
  have hae_eval : ∀ t : ℝ≥0,
      A.indicator (stoppedProcess X τ t) =ᵐ[P] A.indicator (stoppedProcess Y τ t) := fun t ↦ by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall (hZ_nn t)) (hZ_int_eval t)).mp
      (hg_zero t)] with ω hω
    by_cases hωA : ω ∈ A
    · simpa only [Z, indA, indicator_of_mem hωA, Pi.one_apply, one_mul, Pi.zero_apply,
        sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using hω
    · simp [indicator_of_notMem hωA]
  have hcA : ∀ {U : ℝ≥0 → Ω → EuclideanSpace ℝ ι}, (∀ᵐ ω ∂P, Continuous fun t ↦ U t ω) →
      ∀ᵐ ω ∂P, Continuous fun t ↦ A.indicator (stoppedProcess U τ t) ω := fun hcU ↦
    hcU.mono fun ω hcω ↦ by
      by_cases hωA : ω ∈ A
      · simpa [indicator_of_mem hωA] using continuous_stoppedProcess_path hcω
      · simpa [indicator_of_notMem hωA] using continuous_const
  filter_upwards [(indist_iff_forall_ae_eq (hcA hX.ae_continuous_X) (hcA hY.ae_continuous_X)).mpr
    hae_eval] with ω hω hωA t
  simpa [indicator_of_mem hωA] using hω t

end StoppedLocalUniqueness

/-! ### 3. Global Pathwise Uniqueness for Lipschitz Coefficients -/

/-- **Global pathwise uniqueness** for autonomous multidimensional Itô SDEs with globally
`L`-Lipschitz drift `b` and diffusions `σ k`: any two strong SDE solutions `X` and `Y` whose
initial data agree `P`-almost surely are `P`-indistinguishable (with no moment or initial
measurability assumption on `X₀` or `Y₀`). -/
theorem IsStrongSDESolution.indist_of_lipschitz
    {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ Y₀ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsStrongSDESolution hB b σ X₀ X) (hY : IsStrongSDESolution hB b σ Y₀ Y)
    (hXY₀ : X₀ =ᵐ[P] Y₀) : X ≡ᵐ[P] Y := by
  obtain ⟨X', hX'_ad, hX'_cont, hX'X, hX'_sol⟩ :=
    hX.exists_continuous_ambientNullAugmentation hc fun k ↦ (hσ k).continuous.measurable
  obtain ⟨Y', hY'_ad, hY'_cont, hY'Y, hY'_sol⟩ :=
    hY.exists_continuous_ambientNullAugmentation hc fun k ↦ (hσ k).continuous.measurable
  let 𝒢 := ℱ.ambientNullAugmentation P
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ max ‖X' t ω‖ ‖Y' t ω‖
  have hN_ad : Adapted 𝒢 N := fun t ↦ by
    let _ : MeasurableSpace Ω := 𝒢 t
    exact ((continuous_norm.comp continuous_fst).max
      (continuous_norm.comp continuous_snd)).measurable.comp ((hX'_ad t).prodMk (hY'_ad t))
  have hN_cont : ∀ ω, Continuous (fun t ↦ N t ω) := fun ω ↦
    (continuous_norm.comp (hX'_cont ω)).max (continuous_norm.comp (hY'_cont ω))
  let U : ℕ → Set ℝ := fun m ↦ Iio ((m : ℝ) + 1)
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun m ω ↦ Function.hittingAfter (N · ω) (U m)ᶜ 0
  let A : ℕ → Set Ω := fun m ↦ {ω | N 0 ω ≤ (m : ℝ)}
  have hstop_eq : ∀ m : ℕ, ∀ᵐ ω ∂P,
      ω ∈ A m → ∀ t : ℝ≥0, stoppedProcess X' (τ m) t ω = stoppedProcess Y' (τ m) t ω := fun m ↦ by
    refine stoppedProcess_eq_ae_of_lipschitzOn hB.ambientNullAugmentation hc hX'_sol hY'_sol
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι)) (r := (m : ℝ) + 1))
      hb.lipschitzOnWith (fun k ↦ (hσ k).lipschitzOnWith) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (hN_ad.isStoppingTime_hittingAfter_compl_of_isOpen hN_cont isOpen_Iio 0)
      (by let _ : MeasurableSpace Ω := 𝒢 0; exact measurableSet_Iic.preimage (hN_ad 0))
      (hXY₀.mono fun _ h _ ↦ h) (.of_forall fun ω hωA t ht ↦ ?_)
    have hNt : N t ω ≤ (m : ℝ) + 1 := (hN_cont ω).le_of_le_hittingAfter_Ici zero_le
      (by linarith [show N 0 ω ≤ (m : ℝ) from hωA]) (by simpa only [τ, U, compl_Iio] using ht)
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact ⟨(le_max_left _ _).trans hNt, (le_max_right _ _).trans hNt⟩
  have hX'Y' : X' ≡ᵐ[P] Y' := by
    filter_upwards [ae_all_iff.mpr hstop_eq] with ω hω t
    have hbdd : BddAbove ((fun s ↦ N s ω) '' Icc 0 t) := (isCompact_Icc.image (hN_cont ω)).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_ge (sSup ((fun s ↦ N s ω) '' Icc 0 t))
    have hle_m : ∀ u ∈ Icc (0 : ℝ≥0) t, N u ω ≤ (m : ℝ) := fun u hu ↦
      (le_csSup hbdd ⟨u, hu, rfl⟩).trans hm
    have hlt_τ : (t : WithTop ℝ≥0) < τ m ω := by
      by_contra hge
      obtain ⟨u, hu_mem, hu_compl⟩ := (isOpen_Iio (a := (m : ℝ) + 1)).isClosed_compl
        |>.hittingAfter_le_iff_of_isRightContinuous (hN_cont ω).isRightContinuous
        |>.mp (le_of_not_gt hge)
      simp only [mem_compl_iff, mem_Iio, not_lt] at hu_compl; linarith [hle_m u hu_mem]
    have hsp := hω m (hle_m 0 ⟨le_rfl, zero_le⟩) t
    rwa [stoppedProcess_eq_of_le hlt_τ.le, stoppedProcess_eq_of_le hlt_τ.le] at hsp
  filter_upwards [hX'X, hY'Y, hX'Y'] with ω hx hy hxy t; rw [← hx t, ← hy t, hxy t]


end ProbabilityTheory

end
end
