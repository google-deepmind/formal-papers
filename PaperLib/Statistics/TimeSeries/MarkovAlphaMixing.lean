/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Statistics.TimeSeries.MixingMoments

import Mathlib.MeasureTheory.Measure.Trim
import PaperLib.Statistics.TimeSeries.MixingCovariance

/-!
# Quantitative Markov Alpha-Mixing and Independent Product Stability

This module establishes two quantitative tools for discrete-time strong ($\alpha$-) mixing:

1. **Quantitative exponential $\alpha$-mixing for reversible lazy Markov chains**: for any Markov
   kernel $\kappa$ on a finite measurable space $S$ reversible with respect to a probability
   measure $\pi$, the stationary canonical path law of $\kappa_{\mathrm{lazy}}$ (and any
   realization `X : ℕ → Ω → S` with that law) satisfies
   $$\alpha_X(k) \le \frac{1}{4}\,(1 - \gamma(\kappa_{\mathrm{lazy}}, \pi))^k
     \le \frac{1}{4}\,\Bigl(1 - \frac{\Phi_*(\kappa, \pi)^2}{4}\Bigr)^k
     \le \frac{1}{4}\,\exp\!\Bigl(-\frac{\Phi_*(\kappa, \pi)^2}{4}\,k\Bigr)$$
   for all lags $k \in \mathbb{N}$.
2. **Stability under independent product augmentation**: coupling a measurable process
   $X : \mathbb{N} \to \Omega_1 \to E_1$ with a mutually independent coordinate process
   $Y : \mathbb{N} \to \Omega_2 \to E_2$ on the product space $(\Omega_1 \times \Omega_2,
   \mu_1 \otimes \mu_2)$ never increases positive-lag $\alpha$-mixing, and preserves exponential
   $\frac{1}{4}\,c^k$ and $\frac{1}{4}\,e^{-r k}$ mixing bounds across all $k \in \mathbb{N}$
   (including $k = 0$).

All results are proved unconditionally under standard Lean axioms.

## Main results

- `ProbabilityTheory.Kernel.IsReversible.natProcessAlphaMixing_stdLazyKernel_le_spectralGap`,
  `ProbabilityTheory.Kernel.IsReversible.natProcessAlphaMixing_stdLazyKernel_le`,
  `ProbabilityTheory.Kernel.IsReversible.natProcessAlphaMixing_stdLazyKernel_le_exp`: quantitative
  spectral-gap, conductance, and exponential $\alpha$-mixing bounds for stationary lazy reversible
  chains, with `ProbabilityTheory.HasLaw` transfer theorems
  (`..._le_spectralGap_of_hasLaw_stdLazyKernel`, `..._le_of_hasLaw_stdLazyKernel`,
  `..._le_exp_of_hasLaw_stdLazyKernel`).
- `ProbabilityTheory.alphaMixing_prod_le_left`: sub-$\sigma$-algebra product stability when the
  second factor $\sigma$-algebras are independent.
- `ProbabilityTheory.natProcessAlphaMixing_prod_iid_le`,
  `ProbabilityTheory.natProcessAlphaMixing_prod_iid_le_of_bound`,
  `ProbabilityTheory.natProcessAlphaMixing_prod_iid_le_exp_of_bound`: stability of process
  $\alpha$-mixing and geometric/exponential mixing envelopes under independent augmentation.
- `ProbabilityTheory.Kernel.natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_le`,
  `ProbabilityTheory.Kernel.natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_eq_zero`,
  `ProbabilityTheory.Kernel.natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_zero`:
  non-vacuity and sharpness witnesses on `Fin 2`.

## References

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
  Society, Providence, RI, 2017, `doi:10.1090/mbk/107`.
- R. C. Bradley, *Basic Properties of Strong Mixing Conditions. A Survey and Some Open Questions*,
  Probability Surveys **2** (2005), 107–144, `doi:10.1214/154957805100000104`,
  `arXiv:math/0511078`.
- E. Rio, *Asymptotic Theory of Weakly Dependent Random Processes*, Springer, Berlin, 2017,
  `doi:10.1007/978-3-662-54323-8`.
* Luis Alvarez, Cristine Pinto, *A maximal inequality for local empirical processes under weak
  dependence*, arXiv:2307.01328 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.Kernel

section ReversibleLazyMixing

private lemma markovStepOp_iterate_sub_const {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (L : Kernel S S) [IsMarkovKernel L] (g : S → ℝ) (c : ℝ)
    (k : ℕ) :
    (markovStepOp L)^[k] (fun x ↦ g x - c) = fun x ↦ (markovStepOp L)^[k] g x - c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change markovStepOp L ((markovStepOp L)^[k] g - fun _ ↦ c) x = _
    rw [markovStepOp_sub L Integrable.of_finite Integrable.of_finite, markovStepOp_const]

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma stationaryMean_indicator (π : Measure S) [IsFiniteMeasure π] (E : Set S) :
    stationaryMean π (E.indicator 1) = π.real E := by
  classical
  have hsum : ∑ x : S, π.real {x} * E.indicator (1 : S → ℝ) x =
      ∑ x : S, if x ∈ E.toFinset then π.real {x} else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E <;> simp [hx]
  rw [stationaryMean_def, hsum, Finset.sum_ite_mem, Finset.univ_inter,
    MeasureTheory.sum_measureReal_singleton, Set.coe_toFinset]

omit [MeasurableSingletonClass S] in
private lemma stationaryInner_const_left (π : Measure S) (c : ℝ) (h : S → ℝ) :
    stationaryInner π (fun _ ↦ c) h = c * stationaryMean π h := by
  rw [stationaryInner_def, stationaryMean_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [MeasurableSingletonClass S] in
private lemma stationaryInner_const_right (π : Measure S) (f : S → ℝ) (c : ℝ) :
    stationaryInner π f (fun _ ↦ c) = c * stationaryMean π f := by
  rw [stationaryInner_comm, stationaryInner_const_left]

omit [MeasurableSingletonClass S] in
private lemma stationaryInner_univ_indicator_left (π : Measure S) (h : S → ℝ) :
    stationaryInner π ((Set.univ : Set S).indicator 1) h = stationaryMean π h := by
  rw [show ((Set.univ : Set S).indicator (1 : S → ℝ)) = fun _ ↦ 1 by ext; simp,
    stationaryInner_const_left, one_mul]

private lemma Invariant.stationaryMean_markovStepOp_iterate {L : Kernel S S} [IsFiniteKernel L]
    {π : Measure S} [IsFiniteMeasure π] (hπ : L.Invariant π) (g : S → ℝ) (k : ℕ) :
    stationaryMean π ((markovStepOp L)^[k] g) = stationaryMean π g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hπ.stationaryMean_markovStepOp, ih]

private lemma markovChainLaw_measureReal_eval_zero_inter_eval
    (L : Kernel S S) [IsMarkovKernel L] (π : Measure S) [IsProbabilityMeasure π]
    (E₀ E₁ : Set S) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw π L).real
        (((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) ∩ ((fun x : ℕ → S ↦ x k) ⁻¹' E₁)) =
      stationaryInner π (E₀.indicator 1) ((markovStepOp L)^[k] (E₁.indicator 1)) := by
  let P := TauCeti.Probability.markovChainLaw π L
  let S₀₁ : Set (ℕ → S) := ((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) ∩ ((fun x : ℕ → S ↦ x k) ⁻¹' E₁)
  have hE₀ : MeasurableSet E₀ := MeasurableSet.of_discrete
  have hE₁ : MeasurableSet E₁ := MeasurableSet.of_discrete
  have hS₀₁ : MeasurableSet S₀₁ :=
    (hE₀.preimage (measurable_pi_apply 0)).inter (hE₁.preimage (measurable_pi_apply k))
  have hkern : ∀ x : S, L.markovChainKernel x S₀₁ =
      E₀.indicator (fun z ↦ (L ^ k) z E₁) x := fun x ↦ by
    rw [Kernel.markovChainKernel_apply]
    have hae := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero L x
    by_cases hx : x ∈ E₀
    · rw [Set.indicator_of_mem hx]
      have hset : S₀₁ =ᵐ[TauCeti.Probability.markovChainLaw (Measure.dirac x) L]
          ((fun ω : ℕ → S ↦ ω k) ⁻¹' E₁) := by
        filter_upwards [hae] with ω hω
        dsimp only [S₀₁]
        simp only [Set.mem_inter_iff, Set.mem_preimage, hω, hx, true_and]
      rw [measure_congr hset, ← Measure.map_apply (measurable_pi_apply k) hE₁,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    · rw [Set.indicator_of_notMem hx]
      have hset : S₀₁ =ᵐ[TauCeti.Probability.markovChainLaw (Measure.dirac x) L]
          (∅ : Set (ℕ → S)) := by
        filter_upwards [hae] with ω hω
        dsimp only [S₀₁]
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, hω, hx, false_and]
      rw [measure_congr hset, measure_empty]
  have hP_enn : P S₀₁ = ∑ x : S, E₀.indicator (fun z ↦ (L ^ k) z E₁) x * π {x} := by
    change (TauCeti.Probability.markovChainLaw π L) S₀₁ = _
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS₀₁ (Kernel.aemeasurable _)]
    simp_rw [hkern]
    exact lintegral_fintype _
  rw [Measure.real_def, show (TauCeti.Probability.markovChainLaw π L) S₀₁ = P S₀₁ from rfl,
    hP_enn, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top
      (by by_cases hx : x ∈ E₀ <;> simp [hx, measure_ne_top]) (measure_ne_top π {x}))]
  rw [stationaryInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hL_bm : MeasureTheory.IsBoundedMeasurable (E₁.indicator (1 : S → ℝ)) :=
    MeasureTheory.isBoundedMeasurable_of_discrete _
  have hiter : (markovStepOp L)^[k] (E₁.indicator (1 : S → ℝ)) x = ((L ^ k) x).real E₁ := by
    rw [markovStepOp_iterate_eq_integral_pow L k hL_bm x, integral_indicator_one hE₁]
  by_cases hx : x ∈ E₀
  · simp only [hx, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_mul, hiter, Measure.real_def]
    ring
  · simp [hx]

private lemma Invariant.alphaMixing_eval_zero_k_le {L : Kernel S S} [IsMarkovKernel L]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : L.Invariant π) (k : ℕ) {ρ : ℝ}
    (hρ_nn : 0 ≤ ρ)
    (hvar : ∀ g : S → ℝ, stationaryVar π ((markovStepOp L)^[k] g) ≤
      ρ ^ (2 * k) * stationaryVar π g) :
    ProbabilityTheory.alphaMixing
        (MeasurableSpace.comap (fun x : ℕ → S ↦ x 0) inferInstance)
        (MeasurableSpace.comap (fun x : ℕ → S ↦ x k) inferInstance)
        (TauCeti.Probability.markovChainLaw π L) ≤
      (1 / 4 : ℝ) * ρ ^ k := by
  let P := TauCeti.Probability.markovChainLaw π L
  rw [alphaMixing_le_iff]
  rintro _ _ ⟨E₀, -, rfl⟩ ⟨E₁, -, rfl⟩
  let f : S → ℝ := E₀.indicator 1
  let g : S → ℝ := E₁.indicator 1
  let f' : S → ℝ := fun x ↦ f x - stationaryMean π f
  let g' : S → ℝ := fun x ↦ g x - stationaryMean π g
  -- Step 1: Express the event covariance via centered `markovStepOp` inner products.
  have hA : P.real ((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) = stationaryMean π f := by
    have hE₀ : MeasurableSet E₀ := MeasurableSet.of_discrete
    rw [Measure.real_def, ← Measure.map_apply (measurable_pi_apply 0) hE₀,
      TauCeti.Probability.markovChainLaw_map_eval_zero, ← Measure.real_def,
      stationaryMean_indicator]
  have hB : P.real ((fun x : ℕ → S ↦ x k) ⁻¹' E₁) = stationaryMean π g := by
    have huniv : ((fun x : ℕ → S ↦ x 0) ⁻¹' (Set.univ : Set S)) ∩ ((fun x : ℕ → S ↦ x k) ⁻¹' E₁) =
        (fun x : ℕ → S ↦ x k) ⁻¹' E₁ := by ext x; simp
    rw [← huniv, markovChainLaw_measureReal_eval_zero_inter_eval L π Set.univ E₁ k,
      stationaryInner_univ_indicator_left, hπ.stationaryMean_markovStepOp_iterate g k]
  have hAB : P.real (((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) ∩ ((fun x : ℕ → S ↦ x k) ⁻¹' E₁)) =
      stationaryInner π f ((markovStepOp L)^[k] g) :=
    markovChainLaw_measureReal_eval_zero_inter_eval L π E₀ E₁ k
  have hLg'_eq : (markovStepOp L)^[k] g' = fun x ↦ (markovStepOp L)^[k] g x - stationaryMean π g :=
    markovStepOp_iterate_sub_const L g (stationaryMean π g) k
  have hg'_mean : stationaryMean π ((markovStepOp L)^[k] g') = 0 := by
    rw [hπ.stationaryMean_markovStepOp_iterate g' k]
    change stationaryMean π (g - fun _ ↦ stationaryMean π g) = 0
    rw [stationaryMean_sub, stationaryMean_const, sub_self]
  have hcov_eq : P.real (((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) ∩ ((fun x : ℕ → S ↦ x k) ⁻¹' E₁)) -
      P.real ((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) * P.real ((fun x : ℕ → S ↦ x k) ⁻¹' E₁) =
      stationaryInner π f' ((markovStepOp L)^[k] g') := by
    rw [hAB, hA, hB]
    change _ = stationaryInner π (f - fun _ ↦ stationaryMean π f) ((markovStepOp L)^[k] g')
    rw [stationaryInner_sub_left, stationaryInner_const_left, hg'_mean, mul_zero, sub_zero,
      hLg'_eq]
    change _ = stationaryInner π f ((markovStepOp L)^[k] g - fun _ ↦ stationaryMean π g)
    rw [stationaryInner_sub_right, stationaryInner_const_right, mul_comm]
  -- Step 2: Apply finite-sum Cauchy–Schwarz in `ℓ²(π)`.
  have hcs : stationaryInner π f' ((markovStepOp L)^[k] g') ^ 2 ≤
      stationaryInner π f' f' *
        stationaryInner π ((markovStepOp L)^[k] g') ((markovStepOp L)^[k] g') := by
    rw [stationaryInner_def, stationaryInner_self_eq_sum_sq, stationaryInner_self_eq_sum_sq]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun x _ ↦ le_of_eq (by ring))
  have hf'_var : stationaryInner π f' f' = stationaryVar π f := by
    rw [stationaryInner_self_eq_sum_sq, stationaryVar_def]
  have hLg'_var : stationaryInner π ((markovStepOp L)^[k] g') ((markovStepOp L)^[k] g') =
      stationaryVar π ((markovStepOp L)^[k] g) := by
    rw [← stationaryVar_sub_const π ((markovStepOp L)^[k] g) (stationaryMean π g), ← hLg'_eq,
      stationaryVar_eq_sub_sq_mean, hg'_mean, sq, mul_zero, sub_zero]
  -- Step 3: Combine variance contraction with the `1 / 4` indicator variance bound.
  have hvar_ind_le : ∀ E : Set S, stationaryVar π (E.indicator 1) ≤ 1 / 4 := fun E ↦ by
    rw [stationaryVar_indicator]
    linarith [sq_nonneg (π.real E - 1 / 2)]
  have hsq_le : (P.real (((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) ∩ ((fun x : ℕ → S ↦ x k) ⁻¹' E₁)) -
      P.real ((fun x : ℕ → S ↦ x 0) ⁻¹' E₀) * P.real ((fun x : ℕ → S ↦ x k) ⁻¹' E₁)) ^ 2 ≤
      ((1 / 4 : ℝ) * ρ ^ k) ^ 2 := by
    rw [hcov_eq]
    refine hcs.trans ?_
    rw [hf'_var, hLg'_var]
    have hv1 : stationaryVar π f ≤ 1 / 4 := hvar_ind_le E₀
    have hv2 : stationaryVar π ((markovStepOp L)^[k] g) ≤ ρ ^ (2 * k) * (1 / 4) :=
      (hvar g).trans (mul_le_mul_of_nonneg_left (hvar_ind_le E₁) (pow_nonneg hρ_nn _))
    calc stationaryVar π f * stationaryVar π ((markovStepOp L)^[k] g)
        ≤ (1 / 4) * (ρ ^ (2 * k) * (1 / 4)) :=
          mul_le_mul hv1 hv2 (stationaryVar_nonneg _ _) (by norm_num)
      _ = ((1 / 4 : ℝ) * ρ ^ k) ^ 2 := by
          rw [mul_pow, ← _root_.pow_mul, mul_comm k 2]; ring
  rw [← sq_abs] at hsq_le
  exact le_of_sq_le_sq hsq_le (mul_nonneg (by norm_num) (pow_nonneg hρ_nn k))

private lemma alphaMixing_comap_eq {Ω E : Type*} [MeasurableSpace Ω]
    {mA mB : MeasurableSpace E} [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : AEMeasurable f μ)
    (hmA : mA ≤ ‹MeasurableSpace E›) (hmB : mB ≤ ‹MeasurableSpace E›) :
    ProbabilityTheory.alphaMixing (MeasurableSpace.comap f mA) (MeasurableSpace.comap f mB) μ =
      ProbabilityTheory.alphaMixing mA mB (μ.map f) := by
  have hreal : ∀ {s : Set E}, MeasurableSet s → (μ.map f).real s = μ.real (f ⁻¹' s) :=
    fun hs ↦ by simp only [Measure.real, Measure.map_apply_of_aemeasurable hf hs]
  refine le_antisymm (alphaMixing_le_iff.mpr ?_) (alphaMixing_le_iff.mpr ?_)
  · rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    rw [← Set.preimage_inter, ← hreal ((hmA A hA).inter (hmB B hB)),
      ← hreal (hmA A hA), ← hreal (hmB B hB)]
    exact le_alphaMixing hA hB
  · intro A B hA hB
    rw [hreal ((hmA A hA).inter (hmB B hB)), hreal (hmA A hA), hreal (hmB B hB), Set.preimage_inter]
    exact le_alphaMixing ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩

/-- Quantitative spectral-gap strong ($\alpha$-) mixing bound for the stationary canonical path
law of a finite-state reversible lazy Markov chain:
$\alpha_X(k) \le \frac{1}{4}\,(1 - \gamma(\kappa_{\mathrm{lazy}}, \pi))^k$. -/
theorem IsReversible.natProcessAlphaMixing_stdLazyKernel_le_spectralGap
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → S) ↦ x n)
        (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) k ≤
      (1 / 4 : ℝ) * (1 - κ.stdLazyKernel.spectralGap π) ^ k := by
  rw [PaperLib.ProbabilityTheory.natProcessAlphaMixing_markovChainLaw_eq
    hrev.invariant.stdLazyKernel k]
  exact hrev.invariant.stdLazyKernel.alphaMixing_eval_zero_k_le k
    (by linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2])
    (fun g ↦ hrev.stationaryVar_iterate_stdLazyKernel_le g k)

/-- Quantitative bottleneck-conductance strong ($\alpha$-) mixing bound for the stationary
canonical path law of a finite-state reversible lazy Markov chain:
$\alpha_X(k) \le \frac{1}{4}\,(1 - \Phi_*(\kappa, \pi)^2 / 4)^k$. -/
theorem IsReversible.natProcessAlphaMixing_stdLazyKernel_le
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → S) ↦ x n)
        (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) k ≤
      (1 / 4 : ℝ) * (1 - κ.bottleneckRatio π ^ 2 / 4) ^ k := by
  rw [PaperLib.ProbabilityTheory.natProcessAlphaMixing_markovChainLaw_eq
    hrev.invariant.stdLazyKernel k]
  have hphi := hrev.invariant.bottleneckRatio_mem_Icc
  exact hrev.invariant.stdLazyKernel.alphaMixing_eval_zero_k_le k
    (by nlinarith [hphi.1, hphi.2])
    (fun g ↦ hrev.stationaryVar_iterate_stdLazyKernel_le_of_bottleneckRatio g k)

/-- Quantitative exponential strong ($\alpha$-) mixing decay for the stationary canonical path law
of a finite-state reversible lazy Markov chain:
$\alpha_X(k) \le \frac{1}{4}\,\exp(-(\Phi_*(\kappa, \pi)^2 / 4)\,k)$. -/
theorem IsReversible.natProcessAlphaMixing_stdLazyKernel_le_exp
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → S) ↦ x n)
        (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) k ≤
      (1 / 4 : ℝ) * Real.exp (-(κ.bottleneckRatio π ^ 2 / 4) * (k : ℝ)) := by
  have hphi := hrev.invariant.bottleneckRatio_mem_Icc
  have hbase : 0 ≤ 1 - κ.bottleneckRatio π ^ 2 / 4 := by nlinarith [hphi.1, hphi.2]
  have hexp : (1 - κ.bottleneckRatio π ^ 2 / 4) ^ k ≤
      Real.exp (-(κ.bottleneckRatio π ^ 2 / 4) * (k : ℝ)) := by
    calc (1 - κ.bottleneckRatio π ^ 2 / 4) ^ k
        ≤ (Real.exp (-(κ.bottleneckRatio π ^ 2 / 4))) ^ k :=
          pow_le_pow_left₀ hbase (Real.one_sub_le_exp_neg _) k
      _ = Real.exp ((k : ℝ) * (-(κ.bottleneckRatio π ^ 2 / 4))) :=
          (Real.exp_natCast_mul k _).symm
      _ = Real.exp (-(κ.bottleneckRatio π ^ 2 / 4) * (k : ℝ)) := by rw [mul_comm]
  exact (hrev.natProcessAlphaMixing_stdLazyKernel_le k).trans
    (mul_le_mul_of_nonneg_left hexp (by norm_num))

omit [Fintype S] [MeasurableSingletonClass S] in
private lemma IsReversible.natProcessAlphaMixing_eq_of_hasLaw_stdLazyKernel
    {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) μ)
    (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing X μ k =
      PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → S) ↦ x n)
        (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) k := by
  rw [PaperLib.ProbabilityTheory.natProcessAlphaMixing_eq_of_hasLaw_markovChainLaw hX
        hrev.invariant.stdLazyKernel k,
    PaperLib.ProbabilityTheory.natProcessAlphaMixing_markovChainLaw_eq
        hrev.invariant.stdLazyKernel k,
    show X 0 = (fun x : ℕ → S ↦ x 0) ∘ fun ω n ↦ X n ω from rfl,
    show X k = (fun x : ℕ → S ↦ x k) ∘ fun ω n ↦ X n ω from rfl,
    ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp,
    alphaMixing_comap_eq hX.aemeasurable (measurable_pi_apply 0).comap_le
      (measurable_pi_apply k).comap_le,
    hX.map_eq]

/-- Realization-level spectral-gap $\alpha$-mixing bound transferred along
`ProbabilityTheory.HasLaw` for any process distributed as the stationary canonical lazy reversible
Markov chain. -/
theorem IsReversible.natProcessAlphaMixing_le_spectralGap_of_hasLaw_stdLazyKernel
    {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) μ)
    (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing X μ k ≤
      (1 / 4 : ℝ) * (1 - κ.stdLazyKernel.spectralGap π) ^ k :=
  (hrev.natProcessAlphaMixing_eq_of_hasLaw_stdLazyKernel hX k).le.trans
    (hrev.natProcessAlphaMixing_stdLazyKernel_le_spectralGap k)

/-- Realization-level bottleneck-conductance $\alpha$-mixing bound transferred along
`ProbabilityTheory.HasLaw` for any process distributed as the stationary canonical lazy reversible
Markov chain. -/
theorem IsReversible.natProcessAlphaMixing_le_of_hasLaw_stdLazyKernel
    {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) μ)
    (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing X μ k ≤
      (1 / 4 : ℝ) * (1 - κ.bottleneckRatio π ^ 2 / 4) ^ k :=
  (hrev.natProcessAlphaMixing_eq_of_hasLaw_stdLazyKernel hX k).le.trans
    (hrev.natProcessAlphaMixing_stdLazyKernel_le k)

/-- Realization-level exponential $\alpha$-mixing bound transferred along `ProbabilityTheory.HasLaw`
for any process distributed as the stationary canonical lazy reversible Markov chain. -/
theorem IsReversible.natProcessAlphaMixing_le_exp_of_hasLaw_stdLazyKernel
    {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw π κ.stdLazyKernel) μ)
    (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing X μ k ≤
      (1 / 4 : ℝ) * Real.exp (-(κ.bottleneckRatio π ^ 2 / 4) * (k : ℝ)) :=
  (hrev.natProcessAlphaMixing_eq_of_hasLaw_stdLazyKernel hX k).le.trans
    (hrev.natProcessAlphaMixing_stdLazyKernel_le_exp k)

end ReversibleLazyMixing

section Witnesses

/-- Non-vacuity witness on `Fin 2`: the lazy $2$-cycle chain under `uniformOn Set.univ`
($\Phi_* = 1$) satisfies $\alpha_X(k) \le \frac{1}{4}\,(3/4)^k$ for every $k \in \mathbb{N}$. -/
theorem natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_le (k : ℕ) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → Fin 2) ↦ x n)
        (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
          (TauCeti.Probability.cycleKernel 2).stdLazyKernel) k ≤
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := by
  have h := isReversible_cycleKernel_two.natProcessAlphaMixing_stdLazyKernel_le k
  rw [bottleneckRatio_cycleKernel_two] at h
  norm_num at h ⊢
  exact h

/-- On `Fin 2`, `(cycleKernel 2).stdLazyKernel` has $\gamma(\kappa_{\mathrm{lazy}}, \pi) = 1$, so
its canonical path law has $\alpha_X(k) = 0$ for every positive lag $k \ge 1$. -/
theorem natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → Fin 2) ↦ x n)
        (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
          (TauCeti.Probability.cycleKernel 2).stdLazyKernel) k = 0 := by
  refine le_antisymm ?_ (PaperLib.ProbabilityTheory.natProcessAlphaMixing_nonneg _ _ k)
  have h := isReversible_cycleKernel_two.natProcessAlphaMixing_stdLazyKernel_le_spectralGap k
  rw [spectralGap_stdLazyKernel_cycleKernel_two, sub_self, zero_pow (by omega), mul_zero] at h
  exact h

/-- Sharpness witness on `Fin 2`: at lag $k = 0$, the lazy $2$-cycle chain attains the universal
constant $\alpha_X(0) = 1/4$. -/
theorem natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_zero :
    PaperLib.ProbabilityTheory.natProcessAlphaMixing (fun n (x : ℕ → Fin 2) ↦ x n)
        (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
          (TauCeti.Probability.cycleKernel 2).stdLazyKernel) 0 = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · simpa using natProcessAlphaMixing_stdLazyKernel_cycleKernel_two_le 0
  · rw [PaperLib.ProbabilityTheory.natProcessAlphaMixing_markovChainLaw_eq
      isReversible_cycleKernel_two.invariant.stdLazyKernel 0]
    let A : Set (ℕ → Fin 2) := (fun x : ℕ → Fin 2 ↦ x 0) ⁻¹' {(0 : Fin 2)}
    have hA : MeasurableSet[MeasurableSpace.comap (fun x : ℕ → Fin 2 ↦ x 0) inferInstance] A :=
      ⟨{0}, measurableSet_singleton 0, rfl⟩
    have hP : (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
        (TauCeti.Probability.cycleKernel 2).stdLazyKernel).real A = 1 / 2 := by
      rw [Measure.real_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
        TauCeti.Probability.markovChainLaw_map_eval_zero, ← Measure.real_def,
        uniformOn_fin_two_real_singleton]
    have hle := ProbabilityTheory.le_alphaMixing
      (μ := TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
        (TauCeti.Probability.cycleKernel 2).stdLazyKernel) hA hA
    rw [Set.inter_self, hP] at hle
    norm_num at hle
    exact hle

end Witnesses

end ProbabilityTheory.Kernel

namespace ProbabilityTheory

section IndependentProductStability

private lemma measureReal_prod_apply_eq_integral {Ω₁ Ω₂ : Type*}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {S : Set (Ω₁ × Ω₂)} (hS : MeasurableSet S) :
    (μ₁.prod μ₂).real S = ∫ ω₁, μ₂.real (Prod.mk ω₁ ⁻¹' S) ∂μ₁ := by
  rw [Measure.real_def, Measure.prod_apply hS,
    ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top μ₂ _)]
  rfl

private lemma measurable_measureReal_prodMk_left_sub {Ω₁ Ω₂ : Type*}
    {mA₁ : MeasurableSpace Ω₁} {mA₂ : MeasurableSpace Ω₂} [m₂ : MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] (hmA₂ : mA₂ ≤ m₂)
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet[mA₁.prod mA₂] A) :
    Measurable[mA₁] (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) := by
  let ν₂ : @Measure Ω₂ mA₂ := μ₂.trim hmA₂
  have hν₂_prob : @IsProbabilityMeasure Ω₂ mA₂ ν₂ :=
    ⟨by rw [trim_measurableSet_eq hmA₂ (@MeasurableSet.univ Ω₂ mA₂)]; exact measure_univ⟩
  have hν₂_sfin : @SFinite Ω₂ mA₂ ν₂ := by
    have : @IsProbabilityMeasure Ω₂ mA₂ ν₂ := hν₂_prob
    infer_instance
  have hmeas_enn : @Measurable Ω₁ ℝ≥0∞ mA₁ _ (fun ω₁ : Ω₁ ↦ ν₂ (Prod.mk ω₁ ⁻¹' A)) :=
    @measurable_measure_prodMk_left Ω₁ Ω₂ mA₁ mA₂ ν₂ hν₂_sfin A hA
  have heq : (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) =
      fun ω₁ ↦ (ν₂ (Prod.mk ω₁ ⁻¹' A)).toReal := by
    ext ω₁
    have hsec : @MeasurableSet Ω₂ mA₂ (Prod.mk ω₁ ⁻¹' A) :=
      @measurable_prodMk_left Ω₁ Ω₂ mA₁ mA₂ ω₁ A hA
    rw [Measure.real_def, trim_measurableSet_eq hmA₂ hsec]
  rw [heq]
  exact ENNReal.measurable_toReal.comp hmeas_enn

/-- Product stability of `alphaMixing`: if the second-coordinate sub-$\sigma$-algebras
`mA₂ ≤ m₂` and `mB₂ ≤ m₂` are independent under `μ₂`, then
`alphaMixing (mA₁.prod mA₂) (mB₁.prod mB₂) (μ₁.prod μ₂) ≤ alphaMixing mA₁ mB₁ μ₁`. -/
theorem alphaMixing_prod_le_left {Ω₁ Ω₂ : Type*}
    {mA₁ mB₁ : MeasurableSpace Ω₁} [m₁ : MeasurableSpace Ω₁]
    {mA₂ mB₂ : MeasurableSpace Ω₂} [m₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmA₁ : mA₁ ≤ m₁) (hmB₁ : mB₁ ≤ m₁) (hmA₂ : mA₂ ≤ m₂) (hmB₂ : mB₂ ≤ m₂)
    (hind : Indep mA₂ mB₂ μ₂) :
    alphaMixing (mA₁.prod mA₂) (mB₁.prod mB₂) (μ₁.prod μ₂) ≤ alphaMixing mA₁ mB₁ μ₁ := by
  rw [alphaMixing_le_iff]
  intro A B hA hB
  -- Step 1: Build `[0, 1]`-valued `L²` section-measure functions `a`, `b` on `Ω₁`.
  have hAm : MeasurableSet A := MeasurableSpace.prod_mono hmA₁ hmA₂ A hA
  have hBm : MeasurableSet B := MeasurableSpace.prod_mono hmB₁ hmB₂ B hB
  let a : Ω₁ → ℝ := fun ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)
  let b : Ω₁ → ℝ := fun ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' B)
  have ha_sm : StronglyMeasurable[mA₁] a :=
    (measurable_measureReal_prodMk_left_sub μ₂ hmA₂ hA).stronglyMeasurable
  have hb_sm : StronglyMeasurable[mB₁] b :=
    (measurable_measureReal_prodMk_left_sub μ₂ hmB₂ hB).stronglyMeasurable
  have ha0 : ∀ ω₁, 0 ≤ a ω₁ := fun _ ↦ measureReal_nonneg
  have hb0 : ∀ ω₁, 0 ≤ b ω₁ := fun _ ↦ measureReal_nonneg
  have ha1 : ∀ ω₁, a ω₁ ≤ 1 := fun ω₁ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hb1 : ∀ ω₁, b ω₁ ≤ 1 := fun ω₁ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have ha_lp : MemLp a 2 μ₁ := MemLp.of_bound (ha_sm.mono hmA₁).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω₁)]; exact ha1 ω₁)
  have hb_lp : MemLp b 2 μ₁ := MemLp.of_bound (hb_sm.mono hmB₁).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb0 ω₁)]; exact hb1 ω₁)
  -- Step 2: Factor fiberwise intersections by independence and rewrite as `cov[a, b]`.
  have hinter : ∀ ω₁ : Ω₁, μ₂.real (Prod.mk ω₁ ⁻¹' (A ∩ B)) = a ω₁ * b ω₁ := fun ω₁ ↦ by
    have hsecA : MeasurableSet[mA₂] (Prod.mk ω₁ ⁻¹' A) :=
      @measurable_prodMk_left Ω₁ Ω₂ mA₁ mA₂ ω₁ A hA
    have hsecB : MeasurableSet[mB₂] (Prod.mk ω₁ ⁻¹' B) :=
      @measurable_prodMk_left Ω₁ Ω₂ mB₁ mB₂ ω₁ B hB
    rw [Set.preimage_inter, Measure.real_def,
      (hind.indepSet_of_measurableSet hsecA hsecB).measure_inter_eq_mul, ENNReal.toReal_mul]
    rfl
  have hdiff : (μ₁.prod μ₂).real (A ∩ B) - (μ₁.prod μ₂).real A * (μ₁.prod μ₂).real B =
      cov[a, b; μ₁] := by
    rw [measureReal_prod_apply_eq_integral μ₁ μ₂ (hAm.inter hBm),
      measureReal_prod_apply_eq_integral μ₁ μ₂ hAm,
      measureReal_prod_apply_eq_integral μ₁ μ₂ hBm]
    simp_rw [hinter]
    exact (covariance_eq_sub ha_lp hb_lp).symm
  -- Step 3: Shift by `1 / 2` to halve the `L^∞` bound and apply the bounded covariance inequality.
  let a' : Ω₁ → ℝ := fun ω₁ ↦ a ω₁ - 1 / 2
  let b' : Ω₁ → ℝ := fun ω₁ ↦ b ω₁ - 1 / 2
  have ha'_ae : ∀ᵐ ω₁ ∂μ₁, |a' ω₁| ≤ 1 / 2 := Filter.Eventually.of_forall fun ω₁ ↦
    abs_le.mpr ⟨by dsimp [a']; linarith [ha0 ω₁], by dsimp [a']; linarith [ha1 ω₁]⟩
  have hb'_ae : ∀ᵐ ω₁ ∂μ₁, |b' ω₁| ≤ 1 / 2 := Filter.Eventually.of_forall fun ω₁ ↦
    abs_le.mpr ⟨by dsimp [b']; linarith [hb0 ω₁], by dsimp [b']; linarith [hb1 ω₁]⟩
  have hcov_shift : cov[a', b'; μ₁] = cov[a, b; μ₁] := by
    dsimp only [a', b']
    rw [covariance_sub_const_right (hb_lp.integrable one_le_two),
      covariance_sub_const_left (ha_lp.integrable one_le_two)]
  rw [hdiff, ← hcov_shift]
  exact (abs_covariance_le_four_mul_alphaMixing hmA₁ hmB₁
    (ha_sm.sub stronglyMeasurable_const) (hb_sm.sub stronglyMeasurable_const)
    ha'_ae hb'_ae).trans_eq (by ring)

private lemma natPastSigma_prod_le {Ω₁ Ω₂ E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (X : ℕ → Ω₁ → E₁) (Y : ℕ → Ω₂ → E₂) (t : ℕ) :
    natPastSigma (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) t ≤
      (natPastSigma X t).prod (natPastSigma Y t) := by
  rw [natPastSigma_def]
  refine sSup_le ?_
  rintro _ ⟨s, hst, rfl⟩
  refine @Measurable.comap_le (Ω₁ × Ω₂) (E₁ × E₂) ((natPastSigma X t).prod (natPastSigma Y t)) _
    (fun ω ↦ (X s ω.1, Y s ω.2)) ?_
  exact ((measurable_natPastSigma_of_le X hst).comp
      (@measurable_fst Ω₁ Ω₂ (natPastSigma X t) (natPastSigma Y t))).prodMk
    ((measurable_natPastSigma_of_le Y hst).comp
      (@measurable_snd Ω₁ Ω₂ (natPastSigma X t) (natPastSigma Y t)))

private lemma natFutureSigma_prod_le {Ω₁ Ω₂ E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (X : ℕ → Ω₁ → E₁) (Y : ℕ → Ω₂ → E₂) (t : ℕ) :
    natFutureSigma (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) t ≤
      (natFutureSigma X t).prod (natFutureSigma Y t) := by
  rw [natFutureSigma_def]
  refine sSup_le ?_
  rintro _ ⟨s, hts, rfl⟩
  refine @Measurable.comap_le (Ω₁ × Ω₂) (E₁ × E₂) ((natFutureSigma X t).prod (natFutureSigma Y t)) _
    (fun ω ↦ (X s ω.1, Y s ω.2)) ?_
  exact ((measurable_natFutureSigma_of_le X hts).comp
      (@measurable_fst Ω₁ Ω₂ (natFutureSigma X t) (natFutureSigma Y t))).prodMk
    ((measurable_natFutureSigma_of_le Y hts).comp
      (@measurable_snd Ω₁ Ω₂ (natFutureSigma X t) (natFutureSigma Y t)))

private lemma natPastSigma_eq_biSup' {Ω E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (t : ℕ) :
    natPastSigma X t = ⨆ s ∈ Set.Iic t, MeasurableSpace.comap (X s) inferInstance := by
  rw [natPastSigma_def]
  exact le_antisymm
    (sSup_le fun _ ⟨_, hs, hm⟩ ↦
      hm ▸ le_biSup (f := fun s ↦ MeasurableSpace.comap (X s) inferInstance) hs)
    (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)

private lemma natFutureSigma_eq_biSup' {Ω E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (t : ℕ) :
    natFutureSigma X t = ⨆ s ∈ Set.Ici t, MeasurableSpace.comap (X s) inferInstance := by
  rw [natFutureSigma_def]
  exact le_antisymm
    (sSup_le fun _ ⟨_, hs, hm⟩ ↦
      hm ▸ le_biSup (f := fun s ↦ MeasurableSpace.comap (X s) inferInstance) hs)
    (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)

/-- Stability of `natProcessAlphaMixing` under coupling with an independent coordinate process:
if `Y` is mutually independent under `μ₂` and `1 ≤ k`, then the paired process
`fun n ω ↦ (X n ω.1, Y n ω.2)` on `(Ω₁ × Ω₂, μ₁.prod μ₂)` has $\alpha$-mixing coefficient at lag
`k` bounded above by `natProcessAlphaMixing X μ₁ k`. -/
theorem natProcessAlphaMixing_prod_iid_le {Ω₁ Ω₂ E₁ E₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ℕ → Ω₁ → E₁} {Y : ℕ → Ω₂ → E₂} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hindep : iIndepFun Y μ₂) {k : ℕ} (hk : 1 ≤ k) :
    natProcessAlphaMixing (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) (μ₁.prod μ₂) k ≤
      natProcessAlphaMixing X μ₁ k := by
  refine natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_
  have hdisj : Disjoint (Set.Iic t) (Set.Ici (t + k)) :=
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici] at hs₁ hs₂; omega
  have hind : Indep (natPastSigma Y t) (natFutureSigma Y (t + k)) μ₂ := by
    rw [natPastSigma_eq_biSup', natFutureSigma_eq_biSup']
    exact indep_iSup_of_disjoint (fun s ↦ (hY s).comap_le) hindep hdisj
  have hmono : alphaMixing
      (natPastSigma (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) t)
      (natFutureSigma (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) (t + k))
      (μ₁.prod μ₂) ≤
      alphaMixing ((natPastSigma X t).prod (natPastSigma Y t))
        ((natFutureSigma X (t + k)).prod (natFutureSigma Y (t + k))) (μ₁.prod μ₂) :=
    alphaMixing_mono (natPastSigma_prod_le X Y t) (natFutureSigma_prod_le X Y (t + k))
  exact hmono.trans ((alphaMixing_prod_le_left (natPastSigma_le hX t)
    (natFutureSigma_le hX (t + k)) (natPastSigma_le hY t) (natFutureSigma_le hY (t + k))
    hind).trans (alphaMixing_natPastSigma_natFutureSigma_le X μ₁ t k))

/-- Preservation of a geometric $\frac{1}{4}\,c^k$ mixing envelope across all lags
$k \in \mathbb{N}$ (including $k = 0$) when coupling `X` with an independent coordinate process
`Y`. -/
theorem natProcessAlphaMixing_prod_iid_le_of_bound {Ω₁ Ω₂ E₁ E₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ℕ → Ω₁ → E₁} {Y : ℕ → Ω₂ → E₂} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hindep : iIndepFun Y μ₂) {c : ℝ}
    (hbound : ∀ k : ℕ, natProcessAlphaMixing X μ₁ k ≤ (1 / 4 : ℝ) * c ^ k) (k : ℕ) :
    natProcessAlphaMixing (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) (μ₁.prod μ₂) k ≤
      (1 / 4 : ℝ) * c ^ k := by
  cases k with
  | zero =>
    have hXY : ∀ n : ℕ, Measurable (fun ω : Ω₁ × Ω₂ ↦ (X n ω.1, Y n ω.2)) := fun n ↦
      ((hX n).comp measurable_fst).prodMk ((hY n).comp measurable_snd)
    simpa only [pow_zero, mul_one] using natProcessAlphaMixing_le_quarter hXY 0
  | succ k =>
    exact (natProcessAlphaMixing_prod_iid_le hX hY hindep (Nat.succ_le_succ (Nat.zero_le k))).trans
      (hbound (k + 1))

/-- Preservation of an exponential $\frac{1}{4}\,e^{-rk}$ mixing envelope across all lags
$k \in \mathbb{N}$ (including $k = 0$) when coupling `X` with an independent coordinate process
`Y`. -/
theorem natProcessAlphaMixing_prod_iid_le_exp_of_bound {Ω₁ Ω₂ E₁ E₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ℕ → Ω₁ → E₁} {Y : ℕ → Ω₂ → E₂} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hindep : iIndepFun Y μ₂) {r : ℝ}
    (hbound : ∀ k : ℕ, natProcessAlphaMixing X μ₁ k ≤ (1 / 4 : ℝ) * Real.exp (-r * (k : ℝ)))
    (k : ℕ) :
    natProcessAlphaMixing (fun n (ω : Ω₁ × Ω₂) ↦ (X n ω.1, Y n ω.2)) (μ₁.prod μ₂) k ≤
      (1 / 4 : ℝ) * Real.exp (-r * (k : ℝ)) := by
  have hgeom : ∀ j : ℕ, natProcessAlphaMixing X μ₁ j ≤ (1 / 4 : ℝ) * (Real.exp (-r)) ^ j := by
    intro j
    simpa only [← Real.exp_natCast_mul, mul_comm (j : ℝ) (-r)] using hbound j
  simpa only [← Real.exp_natCast_mul, mul_comm (k : ℝ) (-r)] using
    natProcessAlphaMixing_prod_iid_le_of_bound hX hY hindep hgeom k

end IndependentProductStability

end ProbabilityTheory
