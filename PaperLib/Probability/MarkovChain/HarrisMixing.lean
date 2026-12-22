/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Davydov Geometric $\varphi$-Mixing and Multi-Dimensional Metropolis–Hastings Ergodicity

Coordinate $\alpha$- and $\varphi$-mixing coefficients for Markov chains, Davydov's geometric
$\varphi$-mixing bound under stationary invariance, general-state-space and multi-dimensional
Euclidean Metropolis–Hastings Harris recurrence and total-variation ergodicity, and `[Nontrivial]`
positive and sharpness witnesses (Davydov 1973; Tierney 1994; Roberts–Tweedie 1996; Bradley 2005;
Meyn–Tweedie 2009).

## Main declarations

* `ProbabilityTheory.coordSigma`, `ProbabilityTheory.markovAlphaMixing`,
  `ProbabilityTheory.markovPhiMixing`,
  `ProbabilityTheory.two_mul_markovAlphaMixing_le_markovPhiMixing`,
  `ProbabilityTheory.Kernel.Invariant.markovPhiMixing_add_le`,
  `ProbabilityTheory.Kernel.Invariant.exists_geometric_markovPhiMixing_of_lt_half`.
* `ProbabilityTheory.isHarrisRecurrentOn_mhKernel_pos`,
  `ProbabilityTheory.isHarrisRecurrent_mhKernel`,
  `ProbabilityTheory.eq_normalizedDensityMeasure_of_invariant_mhKernel`.
* `ProbabilityTheory.exists_pos_bdd_on_isCompact_of_continuous_pos`,
  `ProbabilityTheory.exists_smallBall_doeblinMinorized_mhKernel`,
  `ProbabilityTheory.isIrreducible_mhKernel_of_compact_pos`,
  `ProbabilityTheory.isAperiodicGeneral_mhKernel_of_compact_pos`,
  `ProbabilityTheory.isHarrisRecurrent_mhKernel_of_compact_pos`,
  `ProbabilityTheory.tendsto_tvDist_pow_comp_mhKernel_of_compact_pos`,
  `ProbabilityTheory.tendsto_tvDist_pow_mhKernel_of_compact_pos`,
  `ProbabilityTheory.ae_tendsto_cesaro_mhKernel_of_compact_pos`,
  `ProbabilityTheory.ae_tendsto_cesaro_succ_mhKernel_of_compact_pos`.
* `ProbabilityTheory.isPeriodic_swapBoolKernel`,
  `ProbabilityTheory.not_tendsto_tvDist_pow_swapBoolKernel`,
  `ProbabilityTheory.isAperiodicGeneral_id_bool`,
  `ProbabilityTheory.not_isIrreducible_id_uniformBoolMeasure`,
  `ProbabilityTheory.prodLaplaceDensity`, `ProbabilityTheory.boxProposalDensity`,
  `ProbabilityTheory.exists_nontrivial_mhKernel_harris_tv_ergodic`.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurableSet_frequently_eval {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) : MeasurableSet {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} := by
  rw [show {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} = ⋂ m, ⋃ n ≥ m, (fun ω : ℕ → α ↦ ω n) ⁻¹' A by
    ext ω; simp [Filter.frequently_atTop]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)

private lemma preimage_shift_frequently_eval {α : Type*} (A : Set α) :
    shift α ⁻¹' {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} = {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} := by
  ext ω; simp only [mem_preimage, mem_ofPred_eq, Filter.frequently_atTop, shift_apply]
  refine ⟨fun h m ↦ let ⟨n, _, hm⟩ := h m; ⟨n + 1, by omega, hm⟩, fun h m ↦ ?_⟩
  obtain ⟨n, _, hm⟩ := h (m + 1); exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

private lemma measure_eq_inter_of_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {C S : Set α} (hC : MeasurableSet C) (hS : MeasurableSet S) (hnull : μ Sᶜ = 0) :
    μ C = μ (C ∩ S) := by
  conv_lhs => rw [← inter_union_sdiff C S]
  rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hC.diff hS),
    measure_mono_null (fun _ (h : _ ∈ C \ S) ↦ h.2) hnull, add_zero]

/-! ### 1. Davydov's Geometric $\varphi$-Mixing Theorem -/

section CoordSigma

/-- **Coordinate $\sigma$-algebra** $\mathcal{A}_n = \sigma(\omega \mapsto \omega_n)$ on `ℕ → E`. -/
@[instance_reducible]
def coordSigma (E : Type*) [mE : MeasurableSpace E] (n : ℕ) : MeasurableSpace (ℕ → E) :=
  MeasurableSpace.comap (fun ω : ℕ → E ↦ ω n) mE

/-- Definitional expansion of `ProbabilityTheory.coordSigma`. -/
theorem coordSigma_def (E : Type*) [mE : MeasurableSpace E] (n : ℕ) :
    coordSigma E n = MeasurableSpace.comap (fun ω : ℕ → E ↦ ω n) mE := rfl

/-- Characterization of sets measurable with respect to `ProbabilityTheory.coordSigma`. -/
theorem measurableSet_coordSigma_iff {E : Type*} [MeasurableSpace E] {n : ℕ} {s : Set (ℕ → E)} :
    MeasurableSet[coordSigma E n] s ↔
      ∃ B : Set E, MeasurableSet B ∧ (fun ω : ℕ → E ↦ ω n) ⁻¹' B = s :=
  Iff.rfl

end CoordSigma

section DavydovPhiMixing
variable {E : Type*} [MeasurableSpace E]

/-- `coordSigma E n` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on `ℕ → E`. -/
theorem coordSigma_le (n : ℕ) : coordSigma E n ≤ MeasurableSpace.pi :=
  fun _ ⟨_, hB, h⟩ ↦ h ▸ hB.preimage (measurable_pi_apply n)

/-- **Markov coordinate $\alpha$-mixing coefficient** under `markovChainLaw π κ`. -/
def markovAlphaMixing (π : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) : ℝ :=
  alphaMixing (coordSigma E 0) (coordSigma E n) (markovChainLaw π κ)

/-- Definitional expansion of `ProbabilityTheory.markovAlphaMixing`. -/
theorem markovAlphaMixing_def (π : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    markovAlphaMixing π κ n =
      alphaMixing (coordSigma E 0) (coordSigma E n) (markovChainLaw π κ) := rfl

/-- Nonnegativity of `ProbabilityTheory.markovAlphaMixing`. -/
theorem markovAlphaMixing_nonneg (π : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    0 ≤ markovAlphaMixing π κ n :=
  alphaMixing_nonneg _ _ _

/-- **Markov coordinate $\varphi$-mixing coefficient** under `markovChainLaw π κ`. -/
def markovPhiMixing (π : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) : ℝ :=
  phiMixing (coordSigma E 0) (coordSigma E n) (markovChainLaw π κ)

/-- Definitional expansion of `ProbabilityTheory.markovPhiMixing`. -/
theorem markovPhiMixing_def (π : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    markovPhiMixing π κ n =
      phiMixing (coordSigma E 0) (coordSigma E n) (markovChainLaw π κ) := rfl

/-- Nonnegativity of `ProbabilityTheory.markovPhiMixing`. -/
theorem markovPhiMixing_nonneg (π : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    0 ≤ markovPhiMixing π κ n := phiMixing_nonneg _ _ _

/-- Upper bound `markovPhiMixing π κ n ≤ 1` for probability initial laws. -/
theorem markovPhiMixing_le_one (π : Measure E) [IsProbabilityMeasure π]
    (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) : markovPhiMixing π κ n ≤ 1 :=
  phiMixing_le_one _ _ _

/-- Universal comparison `2 * markovAlphaMixing π κ n ≤ markovPhiMixing π κ n`. -/
theorem two_mul_markovAlphaMixing_le_markovPhiMixing (π : Measure E) [IsProbabilityMeasure π]
    (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    2 * markovAlphaMixing π κ n ≤ markovPhiMixing π κ n :=
  two_mul_alphaMixing_le_phiMixing (coordSigma_le 0)

private lemma markovChainLaw_eval_zero_inter_eval_eq (π : Measure E)
    (κ : Kernel E E) [IsMarkovKernel κ] (k : ℕ) {A₀ B₀ : Set E}
    (hA₀ : MeasurableSet A₀) (hB₀ : MeasurableSet B₀) :
    markovChainLaw π κ ((fun ω : ℕ → E ↦ ω 0) ⁻¹' A₀ ∩ (fun ω : ℕ → E ↦ ω k) ⁻¹' B₀) =
      ∫⁻ x in A₀, (κ ^ k) x B₀ ∂π := by
  have hAB_m : MeasurableSet ((fun ω : ℕ → E ↦ ω 0) ⁻¹' A₀ ∩ (fun ω : ℕ → E ↦ ω k) ⁻¹' B₀) :=
    (hA₀.preimage (measurable_pi_apply 0)).inter (hB₀.preimage (measurable_pi_apply k))
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hAB_m κ.markovChainKernel.aemeasurable,
    ← lintegral_indicator hA₀]
  refine lintegral_congr fun x ↦ ?_; rw [Kernel.markovChainKernel_apply]
  by_cases hx : x ∈ A₀
  · rw [indicator_of_mem hx, inter_comm, (measure_eq_inter_of_compl_null _
        (hB₀.preimage (measurable_pi_apply k)) (hA₀.preimage (measurable_pi_apply 0)) (by
          rw [← preimage_compl, ← Measure.map_apply (measurable_pi_apply 0) hA₀.compl,
            markovChainLaw_map_eval_zero, Measure.dirac_apply' x hA₀.compl,
            indicator_of_notMem (not_notMem.mpr hx)])).symm,
      ← Measure.map_apply (measurable_pi_apply k) hB₀, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (κ ^ k).measurable]
  · rw [indicator_of_notMem hx]; refine measure_mono_null inter_subset_left ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) hA₀, markovChainLaw_map_eval_zero,
      Measure.dirac_apply' x hA₀, indicator_of_notMem hx]

private lemma integrable_pow_measureReal {κ : Kernel E E} [IsMarkovKernel κ]
    (π : Measure E) [IsProbabilityMeasure π] (k : ℕ) {D : Set E} (hD : MeasurableSet D) :
    Integrable (fun x : E ↦ ((κ ^ k) x).real D) π :=
  Integrable.of_bound (((κ ^ k).measurable_coe hD).ennreal_toReal).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one_of_prob ((κ ^ k) x) D)

/-- **Submultiplicativity of stationary Markov $\varphi$-mixing** (Bradley 2005). -/
theorem Kernel.Invariant.markovPhiMixing_add_le {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) (n m : ℕ) :
    markovPhiMixing π κ (n + m) ≤ 2 * markovPhiMixing π κ n * markovPhiMixing π κ m := by
  set P := markovChainLaw π κ; rw [markovPhiMixing_def, phiMixing_le_iff]
  rintro _ _ ⟨A₀, hA₀, rfl⟩ hPA ⟨B₀, hB₀, rfl⟩
  let g_D (D : Set E) (x : E) : ℝ := ((κ ^ m) x).real D - π.real D
  have hP_eval (k : ℕ) {D : Set E} (hD : MeasurableSet D) :
      P.real ((fun ω : ℕ → E ↦ ω k) ⁻¹' D) = π.real D := by
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply k) hD,
      Measure.markovChainLaw_map_eval, hinv.pow_comp k, ← measureReal_def]
  have hae_le_D {D : Set E} (hD : MeasurableSet D) : ∀ᵐ x ∂π, g_D D x ≤ markovPhiMixing π κ m := by
    have hgD_m : Measurable (g_D D) :=
      (((κ ^ m).measurable_coe hD).ennreal_toReal).sub measurable_const
    have hgD_int : Integrable (g_D D) π := (integrable_pow_measureReal π m hD).sub
      (integrable_const _)
    let S_pos := {x : E | markovPhiMixing π κ m < g_D D x}
    have hS_pos : MeasurableSet S_pos := measurableSet_lt measurable_const hgD_m
    have hset : ∫ x in S_pos, g_D D x ∂π ≤ markovPhiMixing π κ m * π.real S_pos := by
      have h1 : ∫ x in S_pos, ((κ ^ m) x).real D ∂π =
          P.real ((fun ω : ℕ → E ↦ ω 0) ⁻¹' S_pos ∩ (fun ω : ℕ → E ↦ ω m) ⁻¹' D) := by
        rw [measureReal_def, markovChainLaw_eval_zero_inter_eval_eq π κ m hS_pos hD,
          ← integral_toReal (((κ ^ m).measurable_coe hD).aemeasurable)
            (ae_of_all _ fun _ ↦ measure_lt_top _ _)]; rfl
      rw [integral_sub (integrable_pow_measureReal π m hD).integrableOn (integrable_const _),
        setIntegral_const, smul_eq_mul, h1, ← hP_eval 0 hS_pos, ← hP_eval m hD]
      exact (le_abs_self _).trans (mul_le_phiMixing_mul (mA := coordSigma E 0)
        (mB := coordSigma E m) (μ := P) ⟨S_pos, hS_pos, rfl⟩ ⟨D, hD, rfl⟩)
    have hnn_s : 0 ≤ᵐ[π.restrict S_pos] fun x ↦ g_D D x - markovPhiMixing π κ m :=
      (ae_restrict_mem hS_pos).mono fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_s
      (hgD_int.integrableOn.sub (integrable_const _))).mp
      (le_antisymm (by rw [integral_sub hgD_int.integrableOn (integrable_const _),
        setIntegral_const, smul_eq_mul]; linarith) (integral_nonneg_of_ae hnn_s))
    filter_upwards [ae_imp_of_ae_restrict hae0] with x hx
    by_contra! hgt
    have hz : g_D D x - markovPhiMixing π κ m = 0 := hx hgt
    linarith
  let g := g_D B₀
  have hg_m : Measurable g := (((κ ^ m).measurable_coe hB₀).ennreal_toReal).sub measurable_const
  have hg_int : Integrable g π := (integrable_pow_measureReal π m hB₀).sub (integrable_const _)
  have hg_ae : ∀ᵐ x ∂π, |g x| ≤ markovPhiMixing π κ m := by
    filter_upwards [hae_le_D hB₀, hae_le_D hB₀.compl] with x h1 h2
    have hcompl : g_D B₀ᶜ x = -g x := by
      dsimp only [g, g_D]; rw [probReal_compl_eq_one_sub hB₀, probReal_compl_eq_one_sub hB₀]; ring
    rw [hcompl] at h2; exact abs_le.mpr ⟨by linarith, h1⟩
  let A := (fun ω : ℕ → E ↦ ω 0) ⁻¹' A₀
  let U : (ℕ → E) → ℝ := A.indicator fun _ ↦ 1; let V : (ℕ → E) → ℝ := fun ω ↦ g (ω n)
  have hA_amb : MeasurableSet A := hA₀.preimage (measurable_pi_apply 0)
  have hmap_n : P.map (fun ω : ℕ → E ↦ ω n) = π := by
    rw [Measure.markovChainLaw_map_eval, hinv.pow_comp n]
  have hbV : ∀ᵐ ω ∂P, |V ω| ≤ markovPhiMixing π κ m := by
    rw [ae_iff, show {ω : ℕ → E | ¬ |V ω| ≤ markovPhiMixing π κ m} =
        (fun ω ↦ ω n) ⁻¹' {x : E | |g x| ≤ markovPhiMixing π κ m}ᶜ by rfl,
      ← Measure.map_apply (measurable_pi_apply n)
        (measurableSet_le (continuous_abs.measurable.comp hg_m) measurable_const).compl, hmap_n]
    exact ae_iff.mp hg_ae
  have hV_int : Integrable V P := (hmap_n ▸ hg_int).comp_measurable (measurable_pi_apply n)
  have hEV : P[V] = 0 := by
    have him := integral_map (μ := P) (measurable_pi_apply n).aemeasurable
      (hmap_n.symm ▸ hg_int.aestronglyMeasurable)
    rw [hmap_n] at him; change ∫ x, g (x n) ∂P = 0; rw [← him]; dsimp only [g, g_D]
    have hpow_int : ∫ x, ((κ ^ m) x).real B₀ ∂π = π.real B₀ := by
      have hb : ((κ ^ m) ∘ₘ π) B₀ = π B₀ := by rw [hinv.pow_comp m]
      rw [Measure.bind_apply hB₀ (κ ^ m).aemeasurable] at hb
      simp_rw [measureReal_def]; rw [← hb]
      exact integral_toReal (((κ ^ m).measurable_coe hB₀).aemeasurable)
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)
    rw [integral_sub (integrable_pow_measureReal π m hB₀) (integrable_const _), hpow_int,
      integral_const, probReal_univ, one_smul, sub_self]
  have hcov : cov[U, V; P] = P.real (A ∩ (fun ω : ℕ → E ↦ ω (n + m)) ⁻¹' B₀) -
      P.real A * P.real ((fun ω : ℕ → E ↦ ω (n + m)) ⁻¹' B₀) := by
    have hpt : ∀ ω : ℕ → E,
        (U ω - P[U]) * (V ω - P[V]) = A.indicator V ω - P[U] * V ω := fun ω ↦ by
      rw [hEV, sub_zero]; by_cases hω : ω ∈ A <;> simp [U, hω, sub_mul]
    have hcov1 : cov[U, V; P] = ∫ ω in A, V ω ∂P := by
      rw [covariance, integral_congr_ae (ae_of_all P hpt),
        integral_sub (hV_int.indicator hA_amb) (hV_int.const_mul _),
        integral_indicator hA_amb, integral_const_mul, hEV, mul_zero, sub_zero]
    let B' : Set (ℕ → E) := (fun w ↦ w m) ⁻¹' B₀
    have hB'_m : MeasurableSet B' := hB₀.preimage (measurable_pi_apply m)
    have hPAB : P.real (A ∩ (fun ω : ℕ → E ↦ ω (n + m)) ⁻¹' B₀) =
        ∫ ω in A, ((κ ^ m) (ω n)).real B₀ ∂P := by
      rw [show (fun ω : ℕ → E ↦ ω (n + m)) ⁻¹' B₀ = (shift E)^[n] ⁻¹' B' by
        ext ω; simp [B', shift_iterate_apply, Nat.add_comm]]
      have h1 : P.real (A ∩ (shift E)^[n] ⁻¹' B') =
          ∫ ω in A, ((shift E)^[n] ⁻¹' B').indicator (1 : (ℕ → E) → ℝ) ω ∂P := by
        rw [← integral_indicator hA_amb,
          show A.indicator (((shift E)^[n] ⁻¹' B').indicator (1 : (ℕ → E) → ℝ)) =
            (A ∩ (shift E)^[n] ⁻¹' B').indicator (fun _ ↦ (1 : ℝ)) by
            ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ (shift E)^[n] ⁻¹' B' <;> simp [h1, h2],
          integral_indicator (hA_amb.inter (hB'_m.preimage (measurable_shift_iterate n))),
          setIntegral_const, smul_eq_mul, mul_one]
      have hce := setIntegral_condExp (m := Filtration.piLE n) (Filtration.le _ n) (μ := P)
        (f := ((shift E)^[n] ⁻¹' B').indicator (1 : (ℕ → E) → ℝ))
        ((integrable_const (1 : ℝ)).indicator (hB'_m.preimage (measurable_shift_iterate n)))
        (Filtration.mono _ (Nat.zero_le n) _ (hA₀.preimage (Filtration.adapted_piLE 0)))
      rw [h1, ← hce]
      refine setIntegral_congr_ae hA_amb ((Measure.condExp_indicator_shift_iterate_markovChainLaw
        π κ n hB'_m).mono fun ω hω _ ↦ ?_)
      dsimp only [P, B'] at hω ⊢
      rw [hω, measureReal_def, ← Measure.map_apply (measurable_pi_apply m) hB₀,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ m).measurable, ← measureReal_def]
    rw [hcov1]; dsimp only [V, g, g_D]
    rw [integral_sub ((hmap_n ▸ integrable_pow_measureReal π m hB₀).comp_measurable
        (measurable_pi_apply n)).integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul, hPAB, hP_eval (n + m) hB₀, mul_comm (P.real A)]
  have hU_meas : StronglyMeasurable[coordSigma E 0] U :=
    (@stronglyMeasurable_const _ _ (coordSigma E 0) _ (1 : ℝ)).indicator ⟨A₀, hA₀, rfl⟩
  have hV_meas : StronglyMeasurable[coordSigma E n] V :=
    hg_m.stronglyMeasurable.comp_measurable fun _ hs ↦ ⟨_, hs, rfl⟩
  have hcov_le := abs_covariance_le_two_mul_phiMixing (coordSigma_le 0) (coordSigma_le n)
    hU_meas hV_meas ((integrable_const (1 : ℝ)).indicator hA_amb) hbV
  have hU_l1 : ∫ ω, |U ω| ∂P = P.real A := by
    rw [show (fun ω ↦ |U ω|) = U by ext ω; by_cases h : ω ∈ A <;> simp [U, h]]
    dsimp only [U]; rw [integral_indicator hA_amb, setIntegral_const, smul_eq_mul, mul_one]
  rw [hcov, hU_l1, ← markovPhiMixing_def] at hcov_le
  rw [div_sub' hPA.ne', abs_div, abs_of_pos hPA, div_le_iff₀ hPA]; linarith

/-- **Davydov's Geometric $\varphi$-Mixing Theorem** (Davydov 1973; Bradley 2005). -/
theorem Kernel.Invariant.exists_geometric_markovPhiMixing_of_lt_half
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hlt : markovPhiMixing π κ n₀ < 1 / 2) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      markovPhiMixing π κ n ≤ C * ρ ^ n ∧ 2 * markovAlphaMixing π κ n ≤ C * ρ ^ n := by
  let θ : ℝ := max (2 * markovPhiMixing π κ n₀) (1 / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ_lt : θ < 1 := max_lt (by linarith) (by norm_num)
  have hpow : ∀ q : ℕ, 1 ≤ q → 2 * markovPhiMixing π κ (q * n₀) ≤ θ ^ q := fun q hq ↦ by
    induction q, hq using Nat.le_induction with
    | base => rw [one_mul, pow_one]; exact le_max_left _ _
    | succ q _ ih =>
      have hadd := hinv.markovPhiMixing_add_le (q * n₀) n₀
      rw [show (q + 1) * n₀ = q * n₀ + n₀ by ring, pow_succ]
      exact (by linarith : 2 * markovPhiMixing π κ (q * n₀ + n₀) ≤
        (2 * markovPhiMixing π κ (q * n₀)) * (2 * markovPhiMixing π κ n₀)).trans
        (mul_le_mul ih (le_max_left _ _) (mul_nonneg zero_le_two (markovPhiMixing_nonneg π κ n₀))
          (pow_nonneg hθ_pos.le q))
  let ρ : ℝ := θ ^ (n₀ : ℝ)⁻¹; have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hθ_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt (inv_pos.mpr hn₀_pos)
  have hρ_n₀ : ρ ^ n₀ = θ := by
    dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le,
      inv_mul_cancel₀ hn₀_pos.ne', Real.rpow_one]
  refine ⟨θ⁻¹, inv_pos.mpr hθ_pos, ρ, ⟨hρ_pos, hρ_lt⟩, fun n ↦ ?_⟩
  have hφ_le : markovPhiMixing π κ n ≤ θ⁻¹ * ρ ^ n := by
    let q := n / n₀; let r := n % n₀
    have hdiv : q * n₀ + r = n := by rw [mul_comm]; exact Nat.div_add_mod n n₀
    have hn_le : n ≤ (q + 1) * n₀ := by
      have hr_lt : r < n₀ := Nat.mod_lt n (by omega)
      calc n = q * n₀ + r := hdiv.symm
        _ ≤ q * n₀ + n₀ := Nat.add_le_add_left hr_lt.le (q * n₀)
        _ = (q + 1) * n₀ := by ring
    have hρ_ge : θ * θ ^ q ≤ ρ ^ n := by
      have h1 : ρ ^ ((q + 1) * n₀) ≤ ρ ^ n := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hn_le
      rwa [mul_comm (q + 1) n₀, pow_mul, hρ_n₀, pow_succ, mul_comm] at h1
    by_cases hq0 : q = 0
    · rw [hq0, pow_zero, mul_one] at hρ_ge
      exact (markovPhiMixing_le_one π κ n).trans <|
        (inv_mul_cancel₀ hθ_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hρ_ge (inv_nonneg.mpr hθ_pos.le))
    · have hle_θq : markovPhiMixing π κ n ≤ θ ^ q := by
        have hsub := hinv.markovPhiMixing_add_le (q * n₀) r; rw [hdiv] at hsub
        exact hsub.trans ((mul_le_of_le_one_right
          (mul_nonneg zero_le_two (markovPhiMixing_nonneg π κ (q * n₀)))
          (markovPhiMixing_le_one π κ r)).trans (hpow q (Nat.pos_of_ne_zero hq0)))
      exact hle_θq.trans <| (by field_simp : θ ^ q = θ⁻¹ * (θ * θ ^ q)).trans_le
        (mul_le_mul_of_nonneg_left hρ_ge (inv_nonneg.mpr hθ_pos.le))
  exact ⟨hφ_le, (two_mul_markovAlphaMixing_le_markovPhiMixing π κ n).trans hφ_le⟩

end DavydovPhiMixing

/-! ### 2. Multi-Dimensional Metropolis–Hastings Ergodicity -/

section MetropolisHastingsErgodicity
section GeneralMH
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]

/-- **Metropolis–Hastings Harris recurrence on `{p > 0}`**: if `mhKernel μ p q` is
`π`-irreducible for `π = normalizedDensityMeasure μ p`, then it is `π`-Harris recurrent on
`{x : E | 0 < p x}`. -/
theorem isHarrisRecurrentOn_mhKernel_pos {p : E → ℝ≥0∞} {q : E → E → ℝ≥0∞}
    (hp : Measurable p) (hp_top : ∀ x, p x ≠ ⊤)
    (hp_pos : 0 < ∫⁻ x, p x ∂μ) (hp_int_top : ∫⁻ x, p x ∂μ ≠ ⊤)
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ x y, q x y ≠ ⊤)
    (hprob : ∀ x, ∫⁻ y, q x y ∂μ = 1)
    [Kernel.IsIrreducible (normalizedDensityMeasure μ p) (mhKernel μ p q)] :
    have := isMarkovKernel_mhKernel μ hp hq hprob
    (mhKernel μ p q).IsHarrisRecurrentOn (normalizedDensityMeasure μ p) {x : E | 0 < p x} := by
  set π := normalizedDensityMeasure μ p; set κ := mhKernel μ p q
  have := isProbabilityMeasure_normalizedDensityMeasure hp_pos hp_int_top
  have := isMarkovKernel_proposalDensityKernel μ hq hprob
  have := isMarkovKernel_mhKernel μ hp hq hprob
  have hinv : κ.Invariant π :=
    invariant_mhKernel_normalizedDensityMeasure μ hp hq hp_top hq_top hprob
  have hα_m := measurable_uncurry_mhAcceptProb hp hq; dsimp only; intro x₀ hx₀ A hA hπA
  let E_io : Set (ℕ → E) := {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A}
  have hE_m : MeasurableSet E_io := measurableSet_frequently_eval hA
  let h : E → ℝ≥0∞ := fun y ↦ κ.markovChainKernel y E_ioᶜ
  have hh_m : Measurable h := κ.markovChainKernel.measurable_coe hE_m.compl
  have hp_h_ae : ∀ᵐ y ∂μ, p y * h y = 0 := (lintegral_eq_zero_iff (hp.mul hh_m)).mp <| by
    have h0 : ∫⁻ y, h y ∂π = 0 := by
      rw [← Measure.bind_apply hE_m.compl κ.markovChainKernel.aemeasurable,
        ← Measure.markovChainLaw_eq_comp]
      exact (prob_compl_eq_zero_iff hE_m).mpr
        (hinv.markovChainLaw_frequently_eq_one_of_isIrreducible hA hπA)
    rw [lintegral_normalizedDensityMeasure μ hp hh_m, mul_eq_zero] at h0
    exact h0.resolve_left (ENNReal.inv_ne_zero.mpr hp_int_top)
  have hh_step : h x₀ = ∫⁻ y, h y ∂(κ x₀) := by
    have hsh := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x₀) κ 1
    rw [pow_one, Measure.dirac_bind κ.measurable] at hsh; dsimp only [h]
    conv_lhs =>
      rw [Kernel.markovChainKernel_apply, show E_ioᶜ = (shift E)^[1] ⁻¹' E_ioᶜ by
          rw [Function.iterate_one, preimage_compl, preimage_shift_frequently_eval A],
        ← Measure.map_apply (measurable_shift_iterate 1) hE_m.compl, hsh,
        Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hE_m.compl κ.markovChainKernel.aemeasurable]
  have hacc0 : ∫⁻ y, mhAcceptProb p q x₀ y * h y ∂(proposalDensityKernel μ q x₀) = 0 := by
    rw [proposalDensityKernel_apply μ hq x₀, lintegral_withDensity_eq_lintegral_mul μ
      hq.of_uncurry_left (g := fun y ↦ mhAcceptProb p q x₀ y * h y) (hα_m.of_uncurry_left.mul hh_m)]
    refine (lintegral_eq_zero_iff (hq.of_uncurry_left.mul (hα_m.of_uncurry_left.mul hh_m))).mpr ?_
    filter_upwards [hp_h_ae] with y hy
    rcases mul_eq_zero.mp hy with hpy | hhy
    · by_cases hq0 : q x₀ y = 0
      · simp [hq0]
      · simp only [Pi.mul_apply, Pi.zero_apply]
        rw [mhAcceptProb_of_mul_ne_zero (mul_ne_zero (pos_iff_ne_zero.mp hx₀) hq0),
          hpy, zero_mul, ENNReal.zero_div, min_eq_right zero_le_one, zero_mul, mul_zero]
    · simp [hhy]
  let P_prop := proposalDensityKernel μ q
  let r := acceptRejectRejectionProb P_prop (mhAcceptProb p q) x₀
  have hr_eq : h x₀ = r * h x₀ := by
    conv_lhs => rw [hh_step]
    dsimp only [κ, r]
    rw [mhKernel_def, lintegral_acceptRejectKernel P_prop hα_m hh_m x₀, hacc0, zero_add]
  have hr_sub : r = 1 - ∫⁻ y, mhAcceptProb p q x₀ y ∂(P_prop x₀) :=
    acceptRejectRejectionProb_eq_one_sub P_prop hα_m x₀ (mhAcceptProb_le_one p q x₀)
  suffices hh0 : h x₀ = 0 from
    (prob_compl_eq_zero_iff hE_m).mp (by rwa [← Kernel.markovChainKernel_apply])
  by_cases hr1 : r = 1
  · have hα_int0 : ∫⁻ y, mhAcceptProb p q x₀ y ∂(P_prop x₀) = 0 := by
      by_contra hne0
      exact (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne0).ne (hr_sub ▸ hr1)
    have hκ_d : κ x₀ = Measure.dirac x₀ := Measure.ext fun B hB ↦ by
      dsimp only [κ]
      rw [mhKernel_def, acceptRejectKernel_apply' P_prop hα_m x₀ hB,
        nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq hα_int0),
        zero_add, ← acceptRejectRejectionProb_apply]
      change B.indicator 1 x₀ * r = _; rw [hr1, mul_one, Measure.dirac_apply' x₀ hB]
    have hpow_d (m : ℕ) : (κ ^ m) x₀ = Measure.dirac x₀ := by
      induction m with
      | zero => simp [Kernel.one_def, Kernel.id_apply]
      | succ m ih => rw [Kernel.pow_add κ m 1, pow_one, Kernel.comp_apply, hκ_d,
          Measure.dirac_bind (κ ^ m).measurable, ih]
    obtain ⟨m, hm⟩ := Kernel.IsIrreducible.irreducible (φ := π) (κ := κ) hA hπA x₀
    rw [hpow_d m, Measure.dirac_apply' x₀ hA] at hm
    have hx₀A : x₀ ∈ A := by by_contra hnot; simp [hnot] at hm
    have hU0 : markovChainLaw (Measure.dirac x₀) κ (⋃ n : ℕ, (fun ω ↦ ω n) ⁻¹' Aᶜ) = 0 :=
      measure_iUnion_null_iff.mpr fun n ↦ by
        rw [← Measure.map_apply (measurable_pi_apply n) hA.compl, Measure.markovChainLaw_map_eval,
          Measure.dirac_bind (κ ^ n).measurable, hpow_d n, Measure.dirac_apply' x₀ hA.compl,
          indicator_of_notMem (not_notMem.mpr hx₀A)]
    rw [show h x₀ = markovChainLaw (Measure.dirac x₀) κ E_ioᶜ by
      dsimp only [h]; rw [Kernel.markovChainKernel_apply]]
    refine measure_mono_null (fun ω hω ↦ ?_) hU0
    by_contra hnotU; rw [mem_iUnion, not_exists] at hnotU
    exact hω (Filter.frequently_atTop.mpr fun N ↦ ⟨N, le_rfl, not_notMem.mp (hnotU N)⟩)
  · have hr_lt : r < 1 := lt_of_le_of_ne (hr_sub ▸ tsub_le_self) hr1
    by_contra hh_ne
    have hh_top : h x₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    exact (ENNReal.mul_lt_of_lt_div (by rwa [ENNReal.div_self hh_ne hh_top])).ne hr_eq.symm

/-- **Global Harris recurrence of irreducible Metropolis–Hastings kernels** (`0 < p x`). -/
theorem isHarrisRecurrent_mhKernel {p : E → ℝ≥0∞} {q : E → E → ℝ≥0∞}
    (hp : Measurable p) (hp_pos_all : ∀ x, 0 < p x) (hp_top : ∀ x, p x ≠ ⊤)
    (hp_pos : 0 < ∫⁻ x, p x ∂μ) (hp_int_top : ∫⁻ x, p x ∂μ ≠ ⊤)
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ x y, q x y ≠ ⊤)
    (hprob : ∀ x, ∫⁻ y, q x y ∂μ = 1)
    [Kernel.IsIrreducible (normalizedDensityMeasure μ p) (mhKernel μ p q)] :
    have := isMarkovKernel_mhKernel μ hp hq hprob
    (mhKernel μ p q).IsHarrisRecurrent (normalizedDensityMeasure μ p) := by
  have := isMarkovKernel_mhKernel μ hp hq hprob; dsimp only
  have huniv : {x : E | 0 < p x} = univ := eq_univ_iff_forall.mpr hp_pos_all
  rw [Kernel.isHarrisRecurrent_def, ← huniv]
  exact isHarrisRecurrentOn_mhKernel_pos hp hp_top hp_pos hp_int_top hq hq_top hprob

/-- **Uniqueness of the invariant probability measure** for an irreducible MH kernel. -/
theorem eq_normalizedDensityMeasure_of_invariant_mhKernel {p : E → ℝ≥0∞} {q : E → E → ℝ≥0∞}
    (hp : Measurable p) (hp_pos_all : ∀ x, 0 < p x) (hp_top : ∀ x, p x ≠ ⊤)
    (hp_pos : 0 < ∫⁻ x, p x ∂μ) (hp_int_top : ∫⁻ x, p x ∂μ ≠ ⊤)
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ x y, q x y ≠ ⊤)
    (hprob : ∀ x, ∫⁻ y, q x y ∂μ = 1)
    [Kernel.IsIrreducible (normalizedDensityMeasure μ p) (mhKernel μ p q)]
    {ν_inv : Measure E} [IsProbabilityMeasure ν_inv] (hν : (mhKernel μ p q).Invariant ν_inv) :
    ν_inv = normalizedDensityMeasure μ p := by
  have := isProbabilityMeasure_normalizedDensityMeasure hp_pos hp_int_top
  have := isMarkovKernel_mhKernel μ hp hq hprob
  exact (isHarrisRecurrent_mhKernel hp hp_pos_all hp_top hp_pos hp_int_top hq hq_top
    hprob).eq_of_invariant
    (invariant_mhKernel_normalizedDensityMeasure μ hp hq hp_top hq_top hprob) hν

end GeneralMH

/-- Continuous strictly positive functions are bounded away from `0` and `∞` on compacts. -/
theorem exists_pos_bdd_on_isCompact_of_continuous_pos {X : Type*} [TopologicalSpace X]
    {p : X → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    ⦃K : Set X⦄ (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M :=
  let ⟨xmin, _, hmin⟩ := hK.exists_isMinOn hne hp_cont.continuousOn
  let ⟨xmax, _, hmax⟩ := hK.exists_isMaxOn hne hp_cont.continuousOn
  ⟨p xmin, hp_pos xmin, p xmax, hp_pos xmax, fun _ hx ↦ ⟨hmin hx, hmax hx⟩⟩

private lemma mh_step_lower_bound {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {p : E → ℝ} {q : E → E → ℝ} {δ ε m M : ℝ}
    (hp : Measurable p) (hq : Measurable (Function.uncurry q))
    (hsymm : ∀ x y, q x y = q y x) (hε : 0 < ε) (hm : 0 < m)
    (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y)
    {K : Set E} (hbd : ∀ z ∈ K, m ≤ p z ∧ p z ≤ M) {x : E} (hxK : x ∈ K)
    {S : Set E} (hS : MeasurableSet S) (hSK : S ⊆ K) (hdist : ∀ y ∈ S, dist x y < δ) :
    ENNReal.ofReal (ε * (m / M)) * μ S ≤
      mhKernel μ (fun a ↦ ENNReal.ofReal (p a)) (fun a b ↦ ENNReal.ofReal (q a b)) x S := by
  let p_e : E → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (p a)
  let q_e : E → E → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (q a b)
  have hq_em : Measurable (Function.uncurry q_e) := hq.ennreal_ofReal
  have := isSFiniteKernel_proposalDensityKernel (q := q_e) μ fun _ _ ↦ ENNReal.ofReal_ne_top
  have hα_m := measurable_uncurry_mhAcceptProb hp.ennreal_ofReal hq_em
  have hmM : m ≤ M := (hbd x hxK).1.trans (hbd x hxK).2
  have hpx : 0 < p x := hm.trans_le (hbd x hxK).1
  calc ENNReal.ofReal (ε * (m / M)) * μ S = ∫⁻ _ in S, ENNReal.ofReal (ε * (m / M)) ∂μ :=
        (setLIntegral_const S _).symm
    _ ≤ ∫⁻ y in S, q_e x y * mhAcceptProb p_e q_e x y ∂μ := setLIntegral_mono' hS fun y hyS ↦ by
        have hqy := hq_ball x y (hdist y hyS)
        rw [ENNReal.ofReal_mul hε.le, mhAcceptProb_eq_targetRatioAcceptProb_of_symm
          (congrArg ENNReal.ofReal (hsymm x y)) (ENNReal.ofReal_pos.mpr (hε.trans_le hqy))
          ENNReal.ofReal_ne_top]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal hqy) ?_
        rw [targetRatioAcceptProb_of_ne_zero (π := p_e) (θ' := y) (ENNReal.ofReal_pos.mpr hpx).ne',
          le_min_iff, ← ENNReal.ofReal_div_of_pos hpx]
        exact ⟨ENNReal.ofReal_le_one.mpr ((div_le_one (hm.trans_le hmM)).mpr hmM),
          ENNReal.ofReal_le_ofReal
            (div_le_div₀ (hm.le.trans (hbd y (hSK hyS)).1) (hbd y (hSK hyS)).1 hpx (hbd x hxK).2)⟩
    _ = ∫⁻ y in S, mhAcceptProb p_e q_e x y ∂(proposalDensityKernel μ q_e x) := by
        rw [proposalDensityKernel_apply μ hq_em x, setLIntegral_withDensity_eq_setLIntegral_mul μ
          hq_em.of_uncurry_left hα_m.of_uncurry_left hS]; rfl
    _ ≤ mhKernel μ p_e q_e x S := by
        rw [mhKernel_def, acceptRejectKernel_apply' _ hα_m x hS]; exact le_self_add

section FiniteDimensionalMH
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : E → ℝ} {q : E → E → ℝ} {δ ε : ℝ}

private lemma mh_target_lintegral_pos_lt_top (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M) :
    (∀ x, 0 < p x) ∧ (0 < ∫⁻ x, ENNReal.ofReal (p x) ∂μ) ∧
      (∫⁻ x, ENNReal.ofReal (p x) ∂μ ≠ ⊤) := by
  have hp_pos_all (x : E) : 0 < p x :=
    let ⟨m, hm, _, _, hbd⟩ := hp_cpt isCompact_singleton (singleton_nonempty x)
    hm.trans_le (hbd x (mem_singleton x)).1
  obtain ⟨m, hm, _, _, hbd⟩ := hp_cpt (isCompact_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hμB : 0 < μ (Metric.closedBall (0 : E) 1) := (Metric.isOpen_ball.measure_pos μ
    (Metric.nonempty_ball.mpr zero_lt_one)).trans_le (measure_mono Metric.ball_subset_closedBall)
  refine ⟨hp_pos_all, ?_, ne_of_lt ((lintegral_ofReal_le_lintegral_eNorm p).trans_lt hp_int.2)⟩
  calc (0 : ℝ≥0∞) < ENNReal.ofReal m * μ (Metric.closedBall 0 1) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hμB.ne'
    _ = ∫⁻ _ in Metric.closedBall 0 1, ENNReal.ofReal m ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Metric.closedBall 0 1, ENNReal.ofReal (p x) ∂μ := setLIntegral_mono'
        Metric.isClosed_closedBall.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal (hbd x hx).1
    _ ≤ ∫⁻ x, ENNReal.ofReal (p x) ∂μ := setLIntegral_le_lintegral _ _

/-- **Small-ball Doeblin minorization** on `C = Metric.closedBall 0 (δ / 3)` with `ν C = 1 > 0`. -/
theorem exists_smallBall_doeblinMinorized_mhKernel (hp : Measurable p) (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y) :
    ∃ (δ_min : ℝ) (ν_C : Measure E),
      let C := Metric.closedBall (0 : E) (δ / 3)
      MeasurableSet C ∧ 0 < δ_min ∧ δ_min ≤ 1 ∧
        0 < normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)) C ∧ 0 < ν_C C ∧
        IsSmallSetDoeblinMinorized
          (mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y)))
          C δ_min ν_C := by
  let C := Metric.closedBall (0 : E) (δ / 3)
  have hC_m : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hμC_pos : 0 < μ C :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (by positivity))).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hμC_lt : μ C < ⊤ := (isCompact_closedBall 0 (δ / 3)).measure_lt_top
  obtain ⟨m, hm, M, hM, hbd⟩ := hp_cpt (isCompact_closedBall 0 (δ / 3)) hC_ne
  obtain ⟨_, _, hp_top⟩ := mh_target_lintegral_pos_lt_top hp_int hp_cpt
  let ν_C : Measure E := (μ C)⁻¹ • μ.restrict C
  have hν_prob : IsProbabilityMeasure ν_C := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hμC_pos.ne' hμC_lt.ne]⟩
  have hνC_one : ν_C C = 1 := by
    rw [smul_apply, Measure.restrict_apply hC_m, inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hμC_pos.ne' hμC_lt.ne]
  let δ_min : ℝ := ε * (m / M) * μ.real C
  have hδ_min_pos : 0 < δ_min :=
    mul_pos (mul_pos hε (div_pos hm hM)) (ENNReal.toReal_pos hμC_pos.ne' hμC_lt.ne)
  have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
    hp.ennreal_ofReal hq.ennreal_ofReal hprob
  have hmin : IsSmallSetDoeblinMinorized
      (mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))) C δ_min ν_C :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_min_pos.le, hν_prob, fun x hx B hB ↦ by
      have hstep := mh_step_lower_bound μ hp hq hsymm hε hm hq_ball hbd hx (hB.inter hC_m)
        inter_subset_right fun y hy ↦ by
          have := Metric.mem_closedBall.mp hx; have := Metric.mem_closedBall.mp hy.2
          have := dist_triangle x 0 y; rw [dist_comm 0 y] at this; linarith
      calc ENNReal.ofReal δ_min * ν_C B
        _ = ENNReal.ofReal (ε * (m / M)) * μ C * ((μ C)⁻¹ * μ (B ∩ C)) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hε.le (div_nonneg hm.le hM.le)), measureReal_def,
              ENNReal.ofReal_toReal hμC_lt.ne, smul_apply, Measure.restrict_apply hB, smul_eq_mul]
        _ = ENNReal.ofReal (ε * (m / M)) * μ (B ∩ C) := by
            rw [mul_assoc, ← mul_assoc (μ C), ENNReal.mul_inv_cancel hμC_pos.ne' hμC_lt.ne, one_mul]
        _ ≤ _ := hstep.trans (measure_mono inter_subset_left)⟩
  have hπC_pos : 0 < normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)) C := by
    rw [normalizedDensityMeasure_apply _ _ hC_m]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hp_top) (ne_of_gt <|
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hμC_pos.ne').trans_le ?_)
    rw [← setLIntegral_const C]
    exact setLIntegral_mono' hC_m fun x hx ↦ ENNReal.ofReal_le_ofReal (hbd x hx).1
  exact ⟨δ_min, ν_C, hC_m, hδ_min_pos, hmin.eps_le_one hC_ne, hπC_pos, hνC_one ▸ zero_lt_one, hmin⟩

private lemma mh_pow_ball_step_pos (hp : Measurable p) (hq : Measurable (Function.uncurry q))
    (hsymm : ∀ x y, q x y = q y x) (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    {m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y)
    {K : Set E} (hbd : ∀ z ∈ K, m ≤ p z ∧ p z ≤ M) {x₀ c₁ c₂ : E} {j : ℕ}
    {T : Set E} (hT : MeasurableSet T) (hTK : T ⊆ K) (hT_ball : T ⊆ Metric.ball c₂ (δ / 4))
    (hB1_K : Metric.ball c₁ (δ / 4) ⊆ K) (hdc : dist c₁ c₂ < δ / 2)
    (hμT : 0 < μ T)
    (hj_pos : 0 < ((mhKernel μ (fun a ↦ ENNReal.ofReal (p a))
      (fun a b ↦ ENNReal.ofReal (q a b))) ^ j) x₀ (Metric.ball c₁ (δ / 4))) :
    0 < ((mhKernel μ (fun a ↦ ENNReal.ofReal (p a))
      (fun a b ↦ ENNReal.ofReal (q a b))) ^ (j + 1)) x₀ T := by
  set κ := mhKernel μ (fun a ↦ ENNReal.ofReal (p a)) (fun a b ↦ ENNReal.ofReal (q a b))
  have := isMarkovKernel_mhKernel (q := fun a b ↦ ENNReal.ofReal (q a b)) μ
    hp.ennreal_ofReal hq.ennreal_ofReal hprob
  have hc : 0 < ENNReal.ofReal (ε * (m / M)) := ENNReal.ofReal_pos.mpr (mul_pos hε (div_pos hm hM))
  calc (0 : ℝ≥0∞) < (ENNReal.ofReal (ε * (m / M)) * μ T) * (κ ^ j) x₀ (Metric.ball c₁ (δ / 4)) :=
        ENNReal.mul_pos (ENNReal.mul_pos hc.ne' hμT.ne').ne' hj_pos.ne'
    _ = ∫⁻ _ in Metric.ball c₁ (δ / 4), ENNReal.ofReal (ε * (m / M)) * μ T ∂((κ ^ j) x₀) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u in Metric.ball c₁ (δ / 4), κ u T ∂((κ ^ j) x₀) :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu ↦
          mh_step_lower_bound μ hp hq hsymm hε hm hq_ball hbd (hB1_K hu) hT hTK fun v hv ↦ by
            have := Metric.mem_ball.mp hu; have := Metric.mem_ball.mp (hT_ball hv)
            have h1 := dist_triangle u c₁ v; have h2 := dist_triangle c₁ c₂ v
            rw [dist_comm c₂ v] at h2; linarith
    _ ≤ (κ ^ (j + 1)) x₀ T := by
        conv_rhs => rw [show j + 1 = 1 + j by omega, Kernel.pow_add κ 1 j, pow_one,
          Kernel.comp_apply' _ _ _ hT]
        exact setLIntegral_le_lintegral _ _

/-- **Multi-dimensional Metropolis–Hastings `π`-irreducibility** (Roberts–Tweedie 1996). -/
theorem isIrreducible_mhKernel_of_compact_pos (hp : Measurable p)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y) :
    Kernel.IsIrreducible (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)))
      (mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))) := by
  set κ := mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))
  have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
    hp.ennreal_ofReal hq.ennreal_ofReal hprob
  rw [Kernel.isIrreducible_iff]; intro A hA hπA x₀
  have hμA : 0 < μ A := by
    rw [normalizedDensityMeasure_apply _ _ hA] at hπA
    by_contra h0; simp [Measure.restrict_eq_zero.mpr (le_antisymm (le_of_not_gt h0) bot_le)] at hπA
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 0 < μ (A ∩ Metric.closedBall x₀ R) := by
    by_contra! hall0
    have hcov : A = ⋃ R : ℕ, A ∩ Metric.closedBall x₀ R := Set.ext fun z ↦
      ⟨fun hz ↦ let ⟨R, hR⟩ := exists_nat_gt (dist z x₀); mem_iUnion.mpr ⟨R, hz, hR.le⟩,
        fun hz ↦ let ⟨_, h, _⟩ := mem_iUnion.mp hz; h⟩
    exact hμA.ne' (hcov ▸ measure_iUnion_null fun R ↦ le_antisymm (hall0 R) bot_le)
  obtain ⟨F, hF⟩ := (isCompact_closedBall x₀ R).elim_finite_subcover
    (fun y : E ↦ Metric.ball y (δ / 4)) (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by positivity)⟩)
  obtain ⟨y, hy_pos⟩ : ∃ y : E, 0 < μ (A ∩ Metric.ball y (δ / 4)) := by
    by_contra! hall0
    have hcov_sub : A ∩ Metric.closedBall x₀ R ⊆ ⋃ y ∈ F, A ∩ Metric.ball y (δ / 4) :=
      fun z ⟨hzA, hzR⟩ ↦
        let ⟨y, hyF, hyz⟩ := mem_iUnion₂.mp (hF hzR)
        mem_iUnion₂.mpr ⟨y, hyF, hzA, hyz⟩
    exact hR.ne' (measure_mono_null hcov_sub
      ((measure_biUnion_null_iff F.countable_toSet).mpr fun y _ ↦ le_antisymm (hall0 y) bot_le))
  let D := dist y x₀; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (D / (δ / 2)); let N := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hDN : D / (N : ℝ) < δ / 2 := (div_lt_iff₀ hN_pos).mpr <|
    ((div_lt_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp hN₀).trans_le
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N₀) (by positivity)).trans_eq
        (mul_comm _ _))
  let z (j : ℕ) : E := x₀ + ((j : ℝ) / (N : ℝ)) • (y - x₀)
  have hz0 : z 0 = x₀ := by simp [z]
  have hzN : z N = y := by dsimp only [z]; rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
  have hz_step (j : ℕ) : dist (z j) (z (j + 1)) < δ / 2 := by
    have hdiff : z (j + 1) - z j = ((1 : ℝ) / (N : ℝ)) • (y - x₀) := by
      dsimp only [z]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, one_div, inv_mul_eq_div]; exact hDN
  have hball_sub (j : ℕ) (hj : j ≤ N) : Metric.ball (z j) (δ / 4) ⊆ Metric.closedBall x₀ (D + δ) :=
    fun w hw ↦ by
      have hzj : dist (z j) x₀ ≤ D := by
        dsimp only [z]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        exact mul_le_of_le_one_left dist_nonneg ((div_le_one hN_pos).mpr (by exact_mod_cast hj))
      have := dist_triangle w (z j) x₀; have := (Metric.mem_ball.mp hw).le
      rw [Metric.mem_closedBall]; linarith
  obtain ⟨m, hm, M, hM, hbd⟩ := hp_cpt (isCompact_closedBall x₀ (D + δ))
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩
  have hchain (j : ℕ) (hj : j ≤ N - 1) : 0 < (κ ^ j) x₀ (Metric.ball (z j) (δ / 4)) := by
    induction j with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, hz0,
        Measure.dirac_apply' x₀ Metric.isOpen_ball.measurableSet,
        indicator_of_mem (Metric.mem_ball_self (by positivity)), Pi.one_apply]
      exact zero_lt_one
    | succ j ih =>
      exact mh_pow_ball_step_pos hp hq hsymm hprob hε hm hM hq_ball hbd
        Metric.isOpen_ball.measurableSet (hball_sub (j + 1) (by omega)) Subset.rfl
        (hball_sub j (by omega)) (hz_step j)
        (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (by positivity)))
        (ih (by omega))
  refine ⟨N, ?_⟩
  have hN1 : N - 1 + 1 = N := by omega
  have hT_K : A ∩ Metric.ball y (δ / 4) ⊆ Metric.closedBall x₀ (D + δ) :=
    inter_subset_right.trans (hzN ▸ hball_sub N le_rfl)
  have hlast := mh_pow_ball_step_pos (c₂ := y) hp hq hsymm hprob hε hm hM hq_ball hbd
    (hA.inter Metric.isOpen_ball.measurableSet) hT_K
    inter_subset_right (hball_sub (N - 1) (by omega))
    (by simpa [hN1, hzN] using hz_step (N - 1)) hy_pos (hchain (N - 1) le_rfl)
  rw [hN1] at hlast; exact hlast.trans_le (measure_mono inter_subset_left)

/-- **Aperiodicity** of the multi-dimensional Metropolis–Hastings kernel. -/
theorem isAperiodicGeneral_mhKernel_of_compact_pos (hp : Measurable p) (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y) :
    (mhKernel μ (fun x ↦ ENNReal.ofReal (p x))
      (fun x y ↦ ENNReal.ofReal (q x y))).IsAperiodicGeneral := by
  have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
    hp.ennreal_ofReal hq.ennreal_ofReal hprob
  have := isIrreducible_mhKernel_of_compact_pos hp hp_cpt hq hsymm hprob hδ hε hq_ball
  obtain ⟨_, _, hC, hδ_min, _, hπC, hνC, hmin⟩ :=
    exists_smallBall_doeblinMinorized_mhKernel hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball
  exact Kernel.isAperiodicGeneral_of_smallSet_pos_of_isIrreducible hC hδ_min hmin hπC hνC

/-- **Global Harris recurrence** of the multi-dimensional Metropolis–Hastings kernel. -/
theorem isHarrisRecurrent_mhKernel_of_compact_pos (hp : Measurable p) (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y) :
    have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
      hp.ennreal_ofReal hq.ennreal_ofReal hprob
    (mhKernel μ (fun x ↦ ENNReal.ofReal (p x))
      (fun x y ↦ ENNReal.ofReal (q x y))).IsHarrisRecurrent
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x))) := by
  obtain ⟨hp_all, hp_pos, hp_top⟩ := mh_target_lintegral_pos_lt_top hp_int hp_cpt
  have := isIrreducible_mhKernel_of_compact_pos hp hp_cpt hq hsymm hprob hδ hε hq_ball
  exact isHarrisRecurrent_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) hp.ennreal_ofReal
    (fun x ↦ ENNReal.ofReal_pos.mpr (hp_all x)) (fun _ ↦ ENNReal.ofReal_ne_top)
    hp_pos hp_top hq.ennreal_ofReal (fun _ _ ↦ ENNReal.ofReal_ne_top) hprob

private lemma mh_compact_pos_bundle (hp : Measurable p) (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y) :
    let π := normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x))
    let κ := mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))
    IsProbabilityMeasure π ∧ ∃ _ : IsMarkovKernel κ, κ.Invariant π ∧ κ.IsHarrisRecurrent π := by
  obtain ⟨_, hp_pos, hp_top⟩ := mh_target_lintegral_pos_lt_top hp_int hp_cpt
  exact ⟨isProbabilityMeasure_normalizedDensityMeasure hp_pos hp_top,
    isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
      hp.ennreal_ofReal hq.ennreal_ofReal hprob,
    invariant_mhKernel_normalizedDensityMeasure (q := fun x y ↦ ENNReal.ofReal (q x y))
      μ hp.ennreal_ofReal hq.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun _ _ ↦ ENNReal.ofReal_ne_top) hprob,
    isHarrisRecurrent_mhKernel_of_compact_pos hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball⟩

/-- **Multi-dimensional Metropolis–Hastings `μ₀`-averaged total-variation convergence**. -/
theorem tendsto_tvDist_pow_comp_mhKernel_of_compact_pos (hp : Measurable p)
    (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ tvDist
      (((mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))) ^ n) ∘ₘ μ₀)
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)))) atTop (𝓝 0) := by
  obtain ⟨_, _, hinv, hharris⟩ :=
    mh_compact_pos_bundle hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball
  obtain ⟨_, _, hC, hδ_min, hδ1, hπC, hνC, hmin⟩ :=
    exists_smallBall_doeblinMinorized_mhKernel hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball
  exact hharris.tendsto_tvDist_pow_comp_of_smallSet_pos hinv hC hδ_min hδ1 hmin hπC hνC μ₀

/-- **Multi-dimensional Metropolis–Hastings pointwise total-variation convergence**. -/
theorem tendsto_tvDist_pow_mhKernel_of_compact_pos (hp : Measurable p) (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y) (x : E) :
    Tendsto (fun n : ℕ ↦ tvDist
      (((mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))) ^ n) x)
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)))) atTop (𝓝 0) := by
  have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
    hp.ennreal_ofReal hq.ennreal_ofReal hprob
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using
    tendsto_tvDist_pow_comp_mhKernel_of_compact_pos hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball
      (Measure.dirac x)

/-- **Multi-dimensional Metropolis–Hastings Ergodic Theorem (`0`-indexed)**. -/
theorem ae_tendsto_cesaro_mhKernel_of_compact_pos (hp : Measurable p) (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y)
    {f : E → ℝ} (hf : Integrable f (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x))))
    (x₀ : E) :
    have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
      hp.ennreal_ofReal hq.ennreal_ofReal hprob
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀)
        (mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n)) atTop
        (𝓝 (∫ x, f x ∂normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)))) :=
  let ⟨_, _, hinv, hharris⟩ := mh_compact_pos_bundle hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball
  hharris.ae_tendsto_cesaro_dirac hinv hf x₀

/-- **Multi-dimensional Metropolis–Hastings Ergodic Theorem (`1`-indexed)**. -/
theorem ae_tendsto_cesaro_succ_mhKernel_of_compact_pos (hp : Measurable p)
    (hp_int : Integrable p μ)
    (hp_cpt : ∀ ⦃K : Set E⦄, IsCompact K → K.Nonempty →
      ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ x y, q x y = q y x)
    (hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hq_ball : ∀ x y, dist x y < δ → ε ≤ q x y)
    {f : E → ℝ} (hf : Integrable f (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x))))
    (x₀ : E) :
    have := isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (q x y)) μ
      hp.ennreal_ofReal hq.ennreal_ofReal hprob
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀)
        (mhKernel μ (fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ ENNReal.ofReal (q x y))),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω (n + 1))) atTop
        (𝓝 (∫ x, f x ∂normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (p x)))) :=
  let ⟨_, _, hinv, hharris⟩ := mh_compact_pos_bundle hp hp_int hp_cpt hq hsymm hprob hδ hε hq_ball
  hharris.ae_tendsto_cesaro_succ_dirac hinv hf x₀

end FiniteDimensionalMH
end MetropolisHastingsErgodicity

/-! ### 3. `[Nontrivial]` Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- **Periodicity witness**: `swapBoolKernel` on `Bool` has deterministic period `2`. -/
theorem isPeriodic_swapBoolKernel : swapBoolKernel.IsPeriodic := by
  refine ⟨2, le_rfl, fun i ↦ if i.val = 0 then {false} else {true},
    fun _ ↦ (to_countable _).measurableSet, fun i ↦ by fin_cases i <;> simp,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢, fun i x hx ↦ ?_⟩
  fin_cases i <;> simp_all [swapBoolKernel_apply]

/-- **Sharpness of aperiodicity**: `swapBoolKernel` fails total-variation convergence from
`false`. -/
theorem not_tendsto_tvDist_pow_swapBoolKernel :
    ¬ Tendsto (fun n : ℕ ↦ tvDist ((swapBoolKernel ^ n) false) uniformBoolMeasure) atTop (𝓝 0) := by
  intro htend
  have heven (k : ℕ) : (swapBoolKernel ^ (2 * k)) false = Measure.dirac false := by
    induction k with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ k ih =>
      rw [Nat.mul_succ, Kernel.pow_add swapBoolKernel (2 * k) 2, Kernel.pow_add swapBoolKernel 1 1,
        pow_one, Kernel.comp_apply, Kernel.comp_apply, swapBoolKernel_apply,
        Measure.dirac_bind swapBoolKernel.measurable, swapBoolKernel_apply, Bool.not_not,
        Measure.dirac_bind (swapBoolKernel ^ (2 * k)).measurable, ih]
  have hge (k : ℕ) : (2 : ℝ)⁻¹ ≤ tvDist ((swapBoolKernel ^ (2 * k)) false) uniformBoolMeasure := by
    rw [heven k]
    have hdiff := (le_abs_self _).trans (MeasureTheory.abs_measureReal_sub_le_tvDist
      (μ := Measure.dirac false) (ν := uniformBoolMeasure) (measurableSet_singleton false))
    have hd : (Measure.dirac false : Measure Bool).real {false} = 1 := by simp [Measure.real]
    have hu : uniformBoolMeasure.real {false} = (2 : ℝ)⁻¹ := by
      simp [Measure.real, uniformBoolMeasure_singleton]
    linarith
  linarith [ge_of_tendsto' (htend.comp (tendsto_atTop_mono (fun k ↦ by omega : ∀ k, k ≤ 2 * k)
    tendsto_id)) hge]

/-- **Aperiodicity of `Kernel.id` on `Bool`**. -/
theorem isAperiodicGeneral_id_bool : (Kernel.id : Kernel Bool Bool).IsAperiodicGeneral :=
  Kernel.isAperiodicGeneral_of_forall_singleton_pos fun x ↦ by
    rw [Kernel.id_apply, Measure.dirac_apply' x (measurableSet_singleton x)]; simp

/-- **Sharpness of `π`-irreducibility**: `Kernel.id` on `(Bool, uniformBoolMeasure)` is invariant
and aperiodic, yet not `uniformBoolMeasure`-irreducible. -/
theorem not_isIrreducible_id_uniformBoolMeasure :
    ¬ Kernel.IsIrreducible uniformBoolMeasure (Kernel.id : Kernel Bool Bool) := by
  intro hirr
  obtain ⟨n, hn⟩ := Kernel.IsIrreducible.irreducible (φ := uniformBoolMeasure)
    (κ := (Kernel.id : Kernel Bool Bool)) (measurableSet_singleton true)
    (by simp [uniformBoolMeasure_singleton]) false
  have hpow (m : ℕ) : ((Kernel.id : Kernel Bool Bool) ^ m) = Kernel.id := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Kernel.pow_add _ m 1, pow_one, ih, Kernel.comp_id]
  rw [hpow n, Kernel.id_apply, Measure.dirac_apply' false (measurableSet_singleton true)] at hn
  simp at hn

/-- **Product Laplace target density** on `Fin d → ℝ`. -/
def prodLaplaceDensity {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (2 : ℝ)⁻¹ * Real.exp (-|x i|)

/-- Definitional expansion of `ProbabilityTheory.prodLaplaceDensity`. -/
theorem prodLaplaceDensity_def {d : ℕ} (x : Fin d → ℝ) :
    prodLaplaceDensity x = ∏ i : Fin d, (2 : ℝ)⁻¹ * Real.exp (-|x i|) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.prodLaplaceDensity`. -/
@[simp, grind =]
theorem prodLaplaceDensity_apply {d : ℕ} (x : Fin d → ℝ) :
    prodLaplaceDensity x = ∏ i : Fin d, (2 : ℝ)⁻¹ * Real.exp (-|x i|) := rfl

/-- **Symmetric uniform cube proposal density** on `Fin d → ℝ` supported on `‖y - x‖_∞ < 1`. -/
def boxProposalDensity {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  (Set.pi univ fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) 1).indicator (fun _ ↦ ((2 : ℝ) ^ d)⁻¹) (y - x)

/-- Definitional expansion of `ProbabilityTheory.boxProposalDensity`. -/
theorem boxProposalDensity_def {d : ℕ} (x y : Fin d → ℝ) :
    boxProposalDensity x y = (Set.pi univ fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) 1).indicator
      (fun _ ↦ ((2 : ℝ) ^ d)⁻¹) (y - x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.boxProposalDensity`. -/
@[simp, grind =]
theorem boxProposalDensity_apply {d : ℕ} (x y : Fin d → ℝ) :
    boxProposalDensity x y = (Set.pi univ fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) 1).indicator
      (fun _ ↦ ((2 : ℝ) ^ d)⁻¹) (y - x) := rfl

/-- **Multi-dimensional `[Nontrivial]` Metropolis–Hastings witness on `Fin d → ℝ`**
(`[NeZero d]`). -/
theorem exists_nontrivial_mhKernel_harris_tv_ergodic (d : ℕ) [NeZero d] :
    ∃ (π : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)),
      Nontrivial (Fin d → ℝ) ∧ IsProbabilityMeasure π ∧ ∃ _ : IsMarkovKernel κ,
        κ.Invariant π ∧ Kernel.IsIrreducible π κ ∧ κ.IsAperiodicGeneral ∧
        κ.IsHarrisRecurrent π ∧ (∀ x, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) ∧
        (∀ (μ₀ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ₀],
          Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ μ₀) π) atTop (𝓝 0)) ∧
        (∀ {f : (Fin d → ℝ) → ℝ}, Integrable f π → ∀ x₀,
          ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) κ,
            Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω (n + 1)))
              atTop (𝓝 (∫ x, f x ∂π))) := by
  let g1 : ℝ → ℝ := fun t ↦ (2 : ℝ)⁻¹ * Real.exp (-|t|)
  have hg1_int : Integrable g1 (volume : Measure ℝ) :=
    ⟨(by fun_prop : Continuous g1).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ by positivity),
        show (fun t : ℝ ↦ ENNReal.ofReal (g1 t)) = TauCeti.Probability.laplacePDF 0 1 by
          ext t; rw [TauCeti.Probability.laplacePDF_of_pos zero_lt_one]; simp [g1],
        TauCeti.Probability.lintegral_laplacePDF_eq_one zero_lt_one 0]; exact ENNReal.one_lt_top⟩
  have hp_cont : Continuous (prodLaplaceDensity (d := d)) := by unfold prodLaplaceDensity; fun_prop
  have hp_int : Integrable (prodLaplaceDensity (d := d)) (volume : Measure (Fin d → ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (f := fun _ : Fin d ↦ g1) fun _ ↦ hg1_int
  have hp_cpt := exists_pos_bdd_on_isCompact_of_continuous_pos hp_cont
    (fun x ↦ Finset.prod_pos fun _ _ ↦ by positivity)
  let S_box : Set (Fin d → ℝ) := Set.pi univ fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) 1
  have hS_m : MeasurableSet S_box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hq_m : Measurable (Function.uncurry (boxProposalDensity (d := d))) :=
    (measurable_const.indicator hS_m).comp (measurable_snd.sub measurable_fst)
  have hsymm (x y : Fin d → ℝ) : boxProposalDensity x y = boxProposalDensity y x := by
    have hmem : y - x ∈ S_box ↔ x - y ∈ S_box := by
      simp only [S_box, Set.mem_pi, Pi.sub_apply, Set.mem_Ioo]
      exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases h : y - x ∈ S_box
    · rw [boxProposalDensity_def, indicator_of_mem h, boxProposalDensity_def,
        indicator_of_mem (hmem.mp h)]
    · rw [boxProposalDensity_def, indicator_of_notMem h, boxProposalDensity_def,
        indicator_of_notMem (h ∘ hmem.mpr)]
  have hprob (x : Fin d → ℝ) :
      ∫⁻ y, ENNReal.ofReal (boxProposalDensity x y) ∂(volume : Measure (Fin d → ℝ)) = 1 := by
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    dsimp only [boxProposalDensity]
    rw [lintegral_sub_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
        (fun z ↦ ENNReal.ofReal (S_box.indicator (fun _ ↦ ((2 : ℝ) ^ d)⁻¹) z)) x,
      show (fun z : Fin d → ℝ ↦ ENNReal.ofReal (S_box.indicator (fun _ ↦ ((2 : ℝ) ^ d)⁻¹) z)) =
        S_box.indicator fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) by
        ext z; by_cases hz : z ∈ S_box <;> simp [hz],
      lintegral_indicator_const hS_m, Real.volume_pi_Ioo]
    simp only [sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by norm_num, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h2d.le), inv_mul_cancel₀ h2d.ne', ENNReal.ofReal_one]
  have hq_ball (x y : Fin d → ℝ) (hxy : dist x y < 1) :
      ((2 : ℝ) ^ d)⁻¹ ≤ boxProposalDensity x y := by
    rw [boxProposalDensity_def, indicator_of_mem fun i _ ↦ abs_lt.mp <|
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (y - x) i).trans_lt
        (by rwa [dist_comm, dist_eq_norm] at hxy)]
  obtain ⟨_, hp_lpos, hp_ltop⟩ := mh_target_lintegral_pos_lt_top hp_int hp_cpt
  refine ⟨normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (prodLaplaceDensity x)),
    mhKernel volume (fun x ↦ ENNReal.ofReal (prodLaplaceDensity x))
      (fun x y ↦ ENNReal.ofReal (boxProposalDensity x y)),
    ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h ⟨0, NeZero.pos d⟩)⟩,
    isProbabilityMeasure_normalizedDensityMeasure hp_lpos hp_ltop,
    isMarkovKernel_mhKernel (q := fun x y ↦ ENNReal.ofReal (boxProposalDensity x y)) volume
      hp_cont.measurable.ennreal_ofReal hq_m.ennreal_ofReal hprob,
    invariant_mhKernel_normalizedDensityMeasure
      (q := fun x y ↦ ENNReal.ofReal (boxProposalDensity x y)) volume
      hp_cont.measurable.ennreal_ofReal hq_m.ennreal_ofReal
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top) hprob,
    isIrreducible_mhKernel_of_compact_pos hp_cont.measurable hp_cpt hq_m hsymm hprob
      zero_lt_one (by positivity) hq_ball,
    isAperiodicGeneral_mhKernel_of_compact_pos hp_cont.measurable hp_int hp_cpt hq_m hsymm hprob
      zero_lt_one (by positivity) hq_ball,
    isHarrisRecurrent_mhKernel_of_compact_pos hp_cont.measurable hp_int hp_cpt hq_m hsymm hprob
      zero_lt_one (by positivity) hq_ball,
    tendsto_tvDist_pow_mhKernel_of_compact_pos hp_cont.measurable hp_int hp_cpt hq_m hsymm hprob
      zero_lt_one (by positivity) hq_ball,
    fun μ₀ _ ↦ tendsto_tvDist_pow_comp_mhKernel_of_compact_pos hp_cont.measurable hp_int hp_cpt
      hq_m hsymm hprob zero_lt_one (by positivity) hq_ball μ₀,
    fun hf x₀ ↦ ae_tendsto_cesaro_succ_mhKernel_of_compact_pos hp_cont.measurable hp_int hp_cpt
      hq_m hsymm hprob zero_lt_one (by positivity) hq_ball hf x₀⟩

end Witnesses
end ProbabilityTheory
