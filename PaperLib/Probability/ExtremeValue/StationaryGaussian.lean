module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Topology.Compactness.Compact

/-!
# Stationary Gaussian Processes, Ornstein--Uhlenbeck Process, and Independent-Block Processes

Reusable foundation for continuous-time real-valued centered stationary Gaussian processes under
standard Lean axioms:

- `ProbabilityTheory.IsCenteredStationaryGaussianProcess`: predicate for a centered Gaussian process
  `Y : ℝ → Ω → ℝ` with stationary covariance `cov[Y s, Y t; P] = ρ (s - t)` and almost-surely
  continuous sample paths, with moment/marginal/covariance APIs, continuity of `ρ` from continuity
  at `0`, uniform covariance separation from `ρ 0` under `limsup ρ atTop < ρ 0`, shift/negation/
  rescaling closure, and joint law invariance of compact-interval suprema under time shifts.
- `ProbabilityTheory.ornsteinUhlenbeckProcess`: stationary Ornstein--Uhlenbeck process
  `t ↦ exp (-t) * W (exp (2 * t))` built from standard Brownian motion (`H = 1 / 2` fractional
  Brownian motion), giving an unconditional everywhere-continuous witness with covariance
  `t ↦ exp (-|t|)`, its local linear expansion at `0`, and logarithmic decay at `+∞`.
- `ProbabilityTheory.indepBlockProcess`, `ProbabilityTheory.indepBlockMix`, and
  `ProbabilityTheory.indepBlockNoise`: independent-block Gaussian constructions on finite
  pairwise-disjoint families of sets, with Gaussianity, mean/covariance identities, almost-sure
  blockwise continuity, and product-measure factorization of supremum probabilities.
- `ProbabilityTheory.tendsto_cfc_sqrt_of_posSemidef`: continuity of the positive semidefinite
  matrix square root `CFC.sqrt` on real positive semidefinite matrices.

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

open Function MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory
public section

/-! ### Finite-dimensional law uniqueness for Gaussian processes -/
section FiniteDimGaussianLaw

private lemma hasGaussianLaw_eval_finite {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω]
    {P : Measure Ω} {U : κ → Ω → ℝ} (hU : IsGaussianProcess U P) :
    HasGaussianLaw (fun ω (k : κ) ↦ U k ω) P := by
  have := Fintype.ofFinite κ
  let e : (↥(Finset.univ : Finset κ) → ℝ) ≃L[ℝ] (κ → ℝ) :=
    { toFun := fun f k ↦ f ⟨k, Finset.mem_univ k⟩
      invFun := fun f k ↦ f k.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun k ↦
        continuous_apply (⟨k, Finset.mem_univ k⟩ : ↥(Finset.univ : Finset κ))
      continuous_invFun := continuous_pi fun k ↦ continuous_apply k.val }
  exact (hU.hasGaussianLaw Finset.univ).map_equiv_fun e

private lemma covarianceBilinDual_map_eval {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {R : Measure Ω} {W : κ → Ω → ℝ}
    (hW : IsGaussianProcess W R) (L₁ L₂ : StrongDual ℝ (κ → ℝ)) :
    covarianceBilinDual (R.map (fun ω k ↦ W k ω)) L₁ L₂ =
      ∑ i : κ, ∑ j : κ, L₁ (by classical exact Pi.single i 1) *
        L₂ (by classical exact Pi.single j 1) * cov[W i, W j; R] := by
  classical
  have : IsProbabilityMeasure R := hW.isProbabilityMeasure
  have hWg := hasGaussianLaw_eval_finite hW
  have : IsGaussian (R.map (fun ω k ↦ W k ω)) := hWg.isGaussian_map
  have hdecomp (L : StrongDual ℝ (κ → ℝ)) (x : κ → ℝ) :
      L x = ∑ k : κ, L (Pi.single k 1) * x k := by
    have hx : x = ∑ k : κ, x k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, mul_comm]
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
      hWg.aemeasurable]
  have hL1 : (L₁ ∘ fun ω k ↦ W k ω) = fun ω ↦ ∑ i : κ, L₁ (Pi.single i 1) * W i ω :=
    funext fun ω ↦ hdecomp L₁ (fun k ↦ W k ω)
  have hL2 : (L₂ ∘ fun ω k ↦ W k ω) = fun ω ↦ ∑ j : κ, L₂ (Pi.single j 1) * W j ω :=
    funext fun ω ↦ hdecomp L₂ (fun k ↦ W k ω)
  rw [hL1, hL2,
    covariance_fun_sum_fun_sum
      (fun i ↦ ((hW.hasGaussianLaw_eval i).memLp_two).const_mul _)
      (fun j ↦ ((hW.hasGaussianLaw_eval j).memLp_two).const_mul _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

private lemma map_eq_of_isGaussianProcess_finite {κ Ω₁ Ω₂ : Type*} [Finite κ]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω₁} {Q : Measure Ω₂}
    {U : κ → Ω₁ → ℝ} {V : κ → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hmean : ∀ k : κ, ∫ ω, U k ω ∂P = ∫ ω, V k ω ∂Q)
    (hcov : ∀ i j : κ, cov[U i, U j; P] = cov[V i, V j; Q]) :
    P.map (fun ω k ↦ U k ω) = Q.map (fun ω k ↦ V k ω) := by
  have := Fintype.ofFinite κ
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  have hUg := hasGaussianLaw_eval_finite hU
  have hVg := hasGaussianLaw_eval_finite hV
  have : IsGaussian (P.map (fun ω k ↦ U k ω)) := hUg.isGaussian_map
  have : IsGaussian (Q.map (fun ω k ↦ V k ω)) := hVg.isGaussian_map
  refine IsGaussian.ext_covarianceBilinDual ?_ ?_
  · ext k
    have h1 : (∫ x, x ∂(P.map (fun ω k ↦ U k ω))) k = ∫ ω, U k ω ∂P := by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).integral_comp_comm
        (IsGaussian.integrable_id (μ := P.map (fun ω k ↦ U k ω)))
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k)
        (∫ x, id x ∂(P.map (fun ω k ↦ U k ω))) = _
      rw [← hproj]
      simpa using integral_map hUg.aemeasurable ((continuous_apply k).aestronglyMeasurable)
    have h2 : (∫ x, x ∂(Q.map (fun ω k ↦ V k ω))) k = ∫ ω, V k ω ∂Q := by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).integral_comp_comm
        (IsGaussian.integrable_id (μ := Q.map (fun ω k ↦ V k ω)))
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k)
        (∫ x, id x ∂(Q.map (fun ω k ↦ V k ω))) = _
      rw [← hproj]
      simpa using integral_map hVg.aemeasurable ((continuous_apply k).aestronglyMeasurable)
    simp only [id_eq]
    rw [h1, h2, hmean k]
  · ext L₁ L₂
    rw [covarianceBilinDual_map_eval hU L₁ L₂, covarianceBilinDual_map_eval hV L₁ L₂]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcov i j]

end FiniteDimGaussianLaw

/-! ### Centered stationary Gaussian processes -/

section StationaryGaussianDef

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `Y : ℝ → Ω → ℝ` on `(Ω, P)` is a **centered stationary
Gaussian process** with covariance function `ρ : ℝ → ℝ` if it is a Gaussian process with zero
mean, stationary covariance `cov[Y s, Y t; P] = ρ (s - t)`, and `P`-almost surely continuous
sample paths. -/
structure IsCenteredStationaryGaussianProcess (Y : ℝ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) (ρ : ℝ → ℝ) : Prop where
  /-- `Y` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess Y P
  /-- `Y t` has zero expectation under `P` for every `t : ℝ`. -/
  integral_eval : ∀ t : ℝ, ∫ ω, Y t ω ∂P = 0
  /-- The covariance of `Y s` and `Y t` equals `ρ (s - t)`. -/
  covariance_eval : ∀ s t : ℝ, cov[Y s, Y t; P] = ρ (s - t)
  /-- Sample paths `t ↦ Y t ω` are `P`-almost surely continuous on `ℝ`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (Y · ω)

/-- Characterization of `IsCenteredStationaryGaussianProcess` by its four defining conditions. -/
theorem isCenteredStationaryGaussianProcess_iff {Y : ℝ → Ω → ℝ} {P : Measure Ω} {ρ : ℝ → ℝ} :
    IsCenteredStationaryGaussianProcess Y P ρ ↔
      IsGaussianProcess Y P ∧
      (∀ t : ℝ, ∫ ω, Y t ω ∂P = 0) ∧
      (∀ s t : ℝ, cov[Y s, Y t; P] = ρ (s - t)) ∧
      (∀ᵐ ω ∂P, Continuous (Y · ω)) where
  mp h := ⟨h.isGaussianProcess, h.integral_eval, h.covariance_eval, h.ae_continuous⟩
  mpr h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

namespace IsCenteredStationaryGaussianProcess

variable {Y : ℝ → Ω → ℝ} {P : Measure Ω} {ρ : ℝ → ℝ}

/-- The underlying measure `P` of a stationary Gaussian process is a probability measure. -/
theorem isProbabilityMeasure (hY : IsCenteredStationaryGaussianProcess Y P ρ) :
    IsProbabilityMeasure P :=
  hY.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `Y t` of a stationary Gaussian process is `P`-a.e. measurable. -/
theorem aemeasurable (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    AEMeasurable (Y t) P :=
  hY.isGaussianProcess.aemeasurable t

/-- Each coordinate `Y t` of a stationary Gaussian process is integrable under `P`. -/
theorem integrable_eval (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    Integrable (Y t) P := (hY.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- Each coordinate `Y t` lies in `Lᵖ(P)` for every finite exponent `p ≠ ∞`. -/
theorem memLp_eval (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (Y t) p P :=
  (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp hp

/-- The stationary covariance function `ρ` is even: `ρ (-t) = ρ t`. -/
theorem cov_even (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) : ρ (-t) = ρ t := by
  have h1 := hY.covariance_eval 0 t
  have h2 := hY.covariance_eval t 0
  rw [zero_sub] at h1
  rw [sub_zero, covariance_comm] at h2
  rw [← h1, h2]

/-- Every marginal `Y t` has constant variance `ρ 0`. -/
theorem variance_eval (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    Var[Y t; P] = ρ 0 := by
  rw [← covariance_self (hY.aemeasurable t), hY.covariance_eval t t, sub_self]

/-- The variance parameter `ρ 0` is nonnegative. -/
theorem cov_zero_nonneg (hY : IsCenteredStationaryGaussianProcess Y P ρ) : 0 ≤ ρ 0 := by
  rw [← hY.variance_eval 0]
  exact variance_nonneg _ _

/-- The second moment of `Y t` equals `ρ 0`. -/
theorem integral_sq_eval (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    ∫ ω, Y t ω ^ 2 ∂P = ρ 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hvar := variance_eq_sub (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  simp only [Pi.pow_apply] at hvar
  rw [hY.variance_eval t, hY.integral_eval t] at hvar
  linarith

/-- The uncentered cross-moment `∫ ω, Y s ω * Y t ω ∂P` equals `ρ (s - t)`. -/
theorem integral_mul_eval (hY : IsCenteredStationaryGaussianProcess Y P ρ) (s t : ℝ) :
    ∫ ω, Y s ω * Y t ω ∂P = ρ (s - t) := by
  rw [← hY.covariance_eval s t]
  simp only [covariance, hY.integral_eval, sub_zero]

/-- The mean-square increment satisfies `∫ ω, (Y t ω - Y s ω) ^ 2 ∂P = 2 * (ρ 0 - ρ (t - s))`. -/
theorem integral_sub_sq (hY : IsCenteredStationaryGaussianProcess Y P ρ) (s t : ℝ) :
    ∫ ω, (Y t ω - Y s ω) ^ 2 ∂P = 2 * (ρ 0 - ρ (t - s)) := by
  have ht_lp := (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hs_lp := (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht2 : Integrable (fun ω ↦ Y t ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hY.aemeasurable t).aestronglyMeasurable).mp ht_lp
  have hs2 : Integrable (fun ω ↦ Y s ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hY.aemeasurable s).aestronglyMeasurable).mp hs_lp
  have hts : Integrable (fun ω ↦ Y t ω * Y s ω) P := ht_lp.integrable_mul hs_lp
  have hexp : (∫ ω, (Y t ω - Y s ω) ^ 2 ∂P) =
      (∫ ω, (Y t ω ^ 2 - 2 * (Y t ω * Y s ω)) ∂P) + ∫ ω, Y s ω ^ 2 ∂P := by
    rw [← integral_add (f := fun ω ↦ Y t ω ^ 2 - 2 * (Y t ω * Y s ω)) (g := fun ω ↦ Y s ω ^ 2)
      (ht2.sub (hts.const_mul 2)) hs2]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [hexp, integral_sub (f := fun ω ↦ Y t ω ^ 2) (g := fun ω ↦ 2 * (Y t ω * Y s ω))
    ht2 (hts.const_mul 2), integral_const_mul,
    hY.integral_sq_eval t, hY.integral_sq_eval s, hY.integral_mul_eval t s]
  ring

/-- The covariance function satisfies `|ρ t| ≤ ρ 0` for all `t : ℝ`. -/
theorem abs_cov_le_cov_zero (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    |ρ t| ≤ ρ 0 := by
  have hle : ρ t ≤ ρ 0 := by
    have hnn : 0 ≤ ∫ ω, (Y t ω - Y 0 ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [hY.integral_sub_sq 0 t, sub_zero] at hnn
    linarith
  have hge : -ρ 0 ≤ ρ t := by
    have ht_lp := (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have h0_lp := (hY.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
    have ht2 : Integrable (fun ω ↦ Y t ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hY.aemeasurable t).aestronglyMeasurable).mp ht_lp
    have h02 : Integrable (fun ω ↦ Y 0 ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hY.aemeasurable 0).aestronglyMeasurable).mp h0_lp
    have ht0 : Integrable (fun ω ↦ Y t ω * Y 0 ω) P := ht_lp.integrable_mul h0_lp
    have hnn : 0 ≤ ∫ ω, (Y t ω + Y 0 ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : (∫ ω, (Y t ω + Y 0 ω) ^ 2 ∂P) =
        (∫ ω, (Y t ω ^ 2 + 2 * (Y t ω * Y 0 ω)) ∂P) + ∫ ω, Y 0 ω ^ 2 ∂P := by
      rw [← integral_add (f := fun ω ↦ Y t ω ^ 2 + 2 * (Y t ω * Y 0 ω)) (g := fun ω ↦ Y 0 ω ^ 2)
        (ht2.add (ht0.const_mul 2)) h02]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    rw [hexp, integral_add (f := fun ω ↦ Y t ω ^ 2) (g := fun ω ↦ 2 * (Y t ω * Y 0 ω))
      ht2 (ht0.const_mul 2), integral_const_mul,
      hY.integral_sq_eval t, hY.integral_sq_eval 0, hY.integral_mul_eval t 0, sub_zero] at hnn
    linarith
  exact abs_le.mpr ⟨hge, hle⟩

/-- Every marginal `Y t` has the centered Gaussian law `N(0, ρ 0)`. -/
theorem hasLaw_eval (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    HasLaw (Y t) (gaussianReal 0 (ρ 0).toNNReal) P where
  aemeasurable := hY.aemeasurable t
  map_eq := by
    rw [(hY.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal,
      hY.integral_eval t, hY.variance_eval t]

/-- Continuity of `ρ` at `0` implies global continuity of `ρ` on `ℝ`. -/
theorem continuous_cov_of_continuousAt_zero (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (h0 : ContinuousAt ρ 0) : Continuous ρ := by
  by_cases hρ0 : ρ 0 = 0
  · have hzero : ρ = fun _ ↦ 0 := funext fun t ↦ by
      have h := hY.abs_cov_le_cov_zero t
      rw [hρ0, abs_nonpos_iff] at h
      exact h
    rw [hzero]
    exact continuous_const
  · have hρ0_pos : 0 < ρ 0 := lt_of_le_of_ne hY.cov_zero_nonneg (Ne.symm hρ0)
    have hbound (t s : ℝ) : |ρ t - ρ s| ≤ √(2 * ρ 0 * (ρ 0 - ρ (t - s))) := by
      have ht_lp := (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      have hs_lp := (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      have h0_lp := (hY.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
      have hdiff_lp : MemLp (fun ω ↦ Y t ω - Y s ω) 2 P := ht_lp.sub hs_lp
      have hA_int : Integrable (fun ω ↦ (Y t ω - Y s ω) ^ 2) P :=
        (memLp_two_iff_integrable_sq hdiff_lp.aestronglyMeasurable).mp hdiff_lp
      have hC_int : Integrable (fun ω ↦ Y 0 ω ^ 2) P :=
        (memLp_two_iff_integrable_sq h0_lp.aestronglyMeasurable).mp h0_lp
      have hB_int : Integrable (fun ω ↦ (Y t ω - Y s ω) * Y 0 ω) P :=
        hdiff_lp.integrable_mul h0_lp
      have hB : ∫ ω, (Y t ω - Y s ω) * Y 0 ω ∂P = ρ t - ρ s := by
        have hsub : (∫ ω, (Y t ω - Y s ω) * Y 0 ω ∂P) =
            (∫ ω, Y t ω * Y 0 ω ∂P) - ∫ ω, Y s ω * Y 0 ω ∂P := by
          rw [← integral_sub (f := fun ω ↦ Y t ω * Y 0 ω) (g := fun ω ↦ Y s ω * Y 0 ω)
            (ht_lp.integrable_mul h0_lp) (hs_lp.integrable_mul h0_lp)]
          exact integral_congr_ae (.of_forall fun ω ↦ by ring)
        rw [hsub, hY.integral_mul_eval t 0, hY.integral_mul_eval s 0, sub_zero, sub_zero]
      set c : ℝ := -(ρ t - ρ s) / ρ 0
      have hnn : 0 ≤ ∫ ω, (Y t ω - Y s ω + c * Y 0 ω) ^ 2 ∂P :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have hexp : (∫ ω, (Y t ω - Y s ω + c * Y 0 ω) ^ 2 ∂P) =
          (∫ ω, ((Y t ω - Y s ω) ^ 2 + (2 * c) * ((Y t ω - Y s ω) * Y 0 ω)) ∂P) +
            ∫ ω, c ^ 2 * Y 0 ω ^ 2 ∂P := by
        rw [← integral_add
          (f := fun ω ↦ (Y t ω - Y s ω) ^ 2 + (2 * c) * ((Y t ω - Y s ω) * Y 0 ω))
          (g := fun ω ↦ c ^ 2 * Y 0 ω ^ 2) (hA_int.add (hB_int.const_mul (2 * c)))
          (hC_int.const_mul (c ^ 2))]
        exact integral_congr_ae (.of_forall fun ω ↦ by ring)
      rw [hexp, integral_add (f := fun ω ↦ (Y t ω - Y s ω) ^ 2)
        (g := fun ω ↦ (2 * c) * ((Y t ω - Y s ω) * Y 0 ω)) hA_int (hB_int.const_mul (2 * c)),
        integral_const_mul, integral_const_mul, hY.integral_sub_sq s t, hB,
        hY.integral_sq_eval 0] at hnn
      have hsq : (ρ t - ρ s) ^ 2 ≤ 2 * ρ 0 * (ρ 0 - ρ (t - s)) := by
        have hmul : 0 ≤ ρ 0 * (2 * (ρ 0 - ρ (t - s)) + 2 * c * (ρ t - ρ s) + c ^ 2 * ρ 0) :=
          mul_nonneg hρ0_pos.le hnn
        have hsimp : ρ 0 * (2 * (ρ 0 - ρ (t - s)) + 2 * c * (ρ t - ρ s) + c ^ 2 * ρ 0) =
            2 * ρ 0 * (ρ 0 - ρ (t - s)) - (ρ t - ρ s) ^ 2 := by
          dsimp only [c]
          field_simp [hρ0_pos.ne']
          ring
        linarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun t ↦ √(2 * ρ 0 * (ρ 0 - ρ (t - s)))) (𝓝 s) (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ t - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_sub_right s).tendsto s
      have hρ : Tendsto (fun t ↦ ρ (t - s)) (𝓝 s) (𝓝 (ρ 0)) := h0.tendsto.comp hsub
      have hinner : Tendsto (fun t ↦ 2 * ρ 0 * (ρ 0 - ρ (t - s))) (𝓝 s) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := ρ 0)).sub hρ).const_mul (2 * ρ 0)
      have h0sqrt : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
      exact h0sqrt.comp hinner
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨δ, hδ, fun {t} ht ↦ lt_of_le_of_lt ?_ (hball ht)⟩
    simpa [Real.dist_eq] using hbound t s

/-- If `limsup ρ atTop < ρ 0`, then `ρ 0 > 0`. -/
theorem cov_zero_pos_of_limsup_lt (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hlim : limsup ρ atTop < ρ 0) : 0 < ρ 0 := by
  refine lt_of_le_of_ne hY.cov_zero_nonneg ?_
  intro h0
  have hzero : ρ = fun _ ↦ 0 := funext fun t ↦ by
    have h := hY.abs_cov_le_cov_zero t
    rw [← h0, abs_nonpos_iff] at h
    exact h
  have hlim' := hlim
  rw [hzero, limsup_const] at hlim'
  exact lt_irrefl (0 : ℝ) hlim'

/-- If `limsup ρ atTop < ρ 0`, then `ρ t < ρ 0` for every strictly positive lag `t > 0`. -/
theorem cov_lt_cov_zero_of_pos (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hlim : limsup ρ atTop < ρ 0) {t₀ : ℝ} (ht₀ : 0 < t₀) : ρ t₀ < ρ 0 := by
  have hbd : BddBelow {a : ℝ | ∀ᶠ t in atTop, ρ t ≤ a} := ⟨-ρ 0, by
    rintro a ha
    obtain ⟨t, ht⟩ := ha.exists
    linarith [(abs_le.mp (hY.abs_cov_le_cov_zero t)).1]⟩
  have hne : {a : ℝ | ∀ᶠ t in atTop, ρ t ≤ a}.Nonempty :=
    ⟨ρ 0, Eventually.of_forall fun t ↦ (abs_le.mp (hY.abs_cov_le_cov_zero t)).2⟩
  set r₁ : ℝ := (limsup ρ atTop + ρ 0) / 2
  have hr₁_gt : limsup ρ atTop < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < ρ 0 := by dsimp only [r₁]; linarith
  rw [limsup_eq] at hr₁_gt
  obtain ⟨a, ha_ev, ha_lt⟩ := (csInf_lt_iff hbd hne).mp hr₁_gt
  obtain ⟨M, hM⟩ := eventually_atTop.mp ha_ev
  by_contra hge
  push Not at hge
  have heq : ρ t₀ = ρ 0 := le_antisymm (abs_le.mp (hY.abs_cov_le_cov_zero t₀)).2 hge
  have hstep (k : ℕ) : Y (((k + 1 : ℕ) : ℝ) * t₀) =ᵐ[P] Y ((k : ℝ) * t₀) := by
    let D : Ω → ℝ := fun ω ↦ Y (((k + 1 : ℕ) : ℝ) * t₀) ω - Y ((k : ℝ) * t₀) ω
    have hdiff_lp : MemLp D 2 P :=
      (hY.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.sub
        (hY.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have hsq_int : Integrable (fun ω ↦ D ω ^ 2) P :=
      (memLp_two_iff_integrable_sq hdiff_lp.aestronglyMeasurable).mp hdiff_lp
    have hzero : ∫ ω, D ω ^ 2 ∂P = 0 := by
      dsimp only [D]
      rw [hY.integral_sub_sq, show ((k + 1 : ℕ) : ℝ) * t₀ - (k : ℝ) * t₀ = t₀ by push_cast; ring,
        heq, sub_self, mul_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ sq_nonneg _) hsq_int).mp hzero
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hmul_ae : ∀ k : ℕ, Y ((k : ℝ) * t₀) =ᵐ[P] Y 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact (hstep k).trans ih
  obtain ⟨k, hk⟩ := exists_nat_gt (M / t₀)
  have hkM : M ≤ (k : ℝ) * t₀ := by
    have := (div_lt_iff₀ ht₀).mp hk
    linarith
  have hρk : ρ ((k : ℝ) * t₀) = ρ 0 := by
    rw [show (k : ℝ) * t₀ = (k : ℝ) * t₀ - 0 by ring, ← hY.integral_mul_eval,
      integral_congr_ae ((hmul_ae k).mono fun ω hω ↦ by rw [hω]),
      show (fun ω ↦ Y 0 ω * Y 0 ω) = fun ω ↦ Y 0 ω ^ 2 by ext ω; ring, hY.integral_sq_eval 0]
  have hle_a := hM ((k : ℝ) * t₀) hkM
  linarith

/-- Uniform covariance separation from `ρ 0` on `[δ, ∞)` whenever `ρ` is continuous at `0` and
`limsup ρ atTop < ρ 0`. -/
theorem exists_cov_le_of_limsup_lt (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (h0 : ContinuousAt ρ 0) (hlim : limsup ρ atTop < ρ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r < ρ 0, ∀ t ≥ δ, ρ t ≤ r := by
  have hcont : Continuous ρ := hY.continuous_cov_of_continuousAt_zero h0
  have hbd : BddBelow {a : ℝ | ∀ᶠ t in atTop, ρ t ≤ a} := ⟨-ρ 0, by
    rintro a ha
    obtain ⟨t, ht⟩ := ha.exists
    linarith [(abs_le.mp (hY.abs_cov_le_cov_zero t)).1]⟩
  have hne : {a : ℝ | ∀ᶠ t in atTop, ρ t ≤ a}.Nonempty :=
    ⟨ρ 0, Eventually.of_forall fun t ↦ (abs_le.mp (hY.abs_cov_le_cov_zero t)).2⟩
  set r₁ : ℝ := (limsup ρ atTop + ρ 0) / 2
  have hr₁_gt : limsup ρ atTop < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < ρ 0 := by dsimp only [r₁]; linarith
  rw [limsup_eq] at hr₁_gt
  obtain ⟨a, ha_ev, ha_lt⟩ := (csInf_lt_iff hbd hne).mp hr₁_gt
  obtain ⟨M, hM⟩ := eventually_atTop.mp ha_ev
  set M' : ℝ := max M δ
  have hne_Icc : (Icc δ M').Nonempty := ⟨δ, left_mem_Icc.mpr (le_max_right M δ)⟩
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont.continuousOn
  have ht₁_lt : ρ t₁ < ρ 0 := hY.cov_lt_cov_zero_of_pos hlim (lt_of_lt_of_le hδ ht₁_mem.1)
  refine ⟨max (ρ t₁) r₁, max_lt ht₁_lt hr₁_lt, fun t ht ↦ ?_⟩
  by_cases htM : t ≤ M'
  · exact le_trans (ht₁_max ⟨ht, htM⟩) (le_max_left _ _)
  · push Not at htM
    exact le_trans (le_trans (hM t (le_trans (le_max_left M δ) htM.le)) ha_lt.le)
      (le_max_right _ _)

/-- Time-shift invariance: `t ↦ Y (t + h)` is again stationary Gaussian with covariance `ρ`. -/
theorem shift (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) :
    IsCenteredStationaryGaussianProcess (fun t ω ↦ Y (t + h) ω) P ρ where
  isGaussianProcess := hY.isGaussianProcess.comp_right (fun t ↦ t + h)
  integral_eval t := hY.integral_eval (t + h)
  covariance_eval s t := by
    rw [hY.covariance_eval (s + h) (t + h)]
    ring_nf
  ae_continuous := hY.ae_continuous.mono fun ω hω ↦ hω.comp (continuous_id.add continuous_const)

/-- Time-and-sign reflection invariance: `t ↦ -Y (-t)` is stationary Gaussian with
covariance `ρ`. -/
theorem neg_time_neg (hY : IsCenteredStationaryGaussianProcess Y P ρ) :
    IsCenteredStationaryGaussianProcess (fun t ω ↦ -Y (-t) ω) P ρ where
  isGaussianProcess := by
    have h := (hY.isGaussianProcess.comp_right (fun t : ℝ ↦ -t)).smul (fun _ ↦ (-1 : ℝ))
    simpa [Function.comp_def] using h
  integral_eval t := by
    rw [integral_neg, hY.integral_eval (-t), neg_zero]
  covariance_eval s t := by
    change cov[-Y (-s), -Y (-t); P] = ρ (s - t)
    rw [covariance_neg_left, covariance_neg_right, neg_neg, hY.covariance_eval (-s) (-t),
      show -s - -t = -(s - t) by ring, hY.cov_even]
  ae_continuous := hY.ae_continuous.mono fun ω hω ↦ (hω.comp continuous_neg).neg

/-- Scaling transformation: `t ↦ c * Y (lam * t)` is stationary Gaussian with covariance
`t ↦ c ^ 2 * ρ (lam * t)`. -/
theorem rescale (hY : IsCenteredStationaryGaussianProcess Y P ρ) (c lam : ℝ) :
    IsCenteredStationaryGaussianProcess (fun t ω ↦ c * Y (lam * t) ω) P
      (fun t ↦ c ^ 2 * ρ (lam * t)) where
  isGaussianProcess := by
    have h := (hY.isGaussianProcess.comp_right (fun t : ℝ ↦ lam * t)).smul (fun _ ↦ c)
    simpa [Function.comp_def] using h
  integral_eval t := by
    rw [integral_const_mul, hY.integral_eval (lam * t), mul_zero]
  covariance_eval s t := by
    rw [covariance_const_mul_left, covariance_const_mul_right, hY.covariance_eval,
      show lam * s - lam * t = lam * (s - t) by ring]
    ring
  ae_continuous := hY.ae_continuous.mono fun ω hω ↦
    continuous_const.mul (hω.comp (continuous_const.mul continuous_id))

/-! #### Joint law invariance of compact-interval suprema under time shifts -/

private lemma sSup_image_le_iff_dense {K : Set ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {d : ℕ → K} (hd : DenseRange d) {f : ℝ → ℝ} (hf : ContinuousOn f K) (c : ℝ) :
    sSup (f '' K) ≤ c ↔ ∀ m : ℕ, f (d m).val ≤ c := by
  have hbdd : BddAbove (f '' K) := (hK.image_of_continuousOn hf).bddAbove
  rw [csSup_le_iff hbdd (hK_ne.image f)]
  refine ⟨fun h m ↦ h (f (d m).val) ⟨(d m).val, (d m).property, rfl⟩, ?_⟩
  rintro h _ ⟨x, hx, rfl⟩
  have hclosed : IsClosed {y : K | f y.val ≤ c} := isClosed_le hf.domRestrict continuous_const
  have hsub : range d ⊆ {y : K | f y.val ≤ c} := by rintro _ ⟨m, rfl⟩; exact h m
  have hall : (univ : Set K) ⊆ {y : K | f y.val ≤ c} := by
    rw [← hd.closure_eq]; exact closure_minimal hsub hclosed
  exact hall (mem_univ ⟨x, hx⟩)

private lemma aemeasurable_sSup_Icc (hY : IsCenteredStationaryGaussianProcess Y P ρ) {a b : ℝ}
    (hab : a ≤ b) :
    AEMeasurable (fun ω ↦ sSup ((Y · ω) '' Icc a b)) P := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have : Nonempty (Icc a b) := hne.to_subtype
  have : TopologicalSpace.SeparableSpace (Icc a b) := isCompact_Icc.isSeparable.separableSpace
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Icc a b)
  let g : ℕ → Ω → ℝ := fun M ω ↦
    (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
      fun m ↦ Y (d m).val ω
  have hg_meas (M : ℕ) : AEMeasurable (g M) P := by
    induction M with
    | zero =>
      have : g 0 = fun ω ↦ Y (d 0).val ω := funext fun ω ↦ by simp [g]
      rw [this]; exact hY.aemeasurable (d 0).val
    | succ M ih =>
      have hrec : g (M + 1) = fun ω ↦ max (g M ω) (Y (d (M + 1)).val ω) := funext fun ω ↦ by
        simp [g, Finset.range_add_one, Finset.sup'_insert, max_comm]
      rw [hrec]; exact ih.sup (hY.aemeasurable (d (M + 1)).val)
  refine aemeasurable_of_tendsto_metrizable_ae' hg_meas ?_
  filter_upwards [hY.ae_continuous] with ω hω
  have hmono : Monotone fun M ↦ g M ω := fun M₁ M₂ hM ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hM)) _
  have hbdd : BddAbove ((Y · ω) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
  have hle (M : ℕ) : g M ω ≤ sSup ((Y · ω) '' Icc a b) :=
    Finset.sup'_le _ _ fun m _ ↦ le_csSup hbdd ⟨(d m).val, (d m).property, rfl⟩
  have hlim := tendsto_atTop_ciSup hmono ⟨sSup ((Y · ω) '' Icc a b), by
    rintro _ ⟨M, rfl⟩; exact hle M⟩
  have hsup_eq : ⨆ M : ℕ, g M ω = sSup ((Y · ω) '' Icc a b) := by
    refine le_antisymm (ciSup_le hle) ?_
    rw [sSup_image_le_iff_dense isCompact_Icc hne hd hω.continuousOn]
    intro m
    exact le_trans (Finset.le_sup' (fun k ↦ Y (d k).val ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      (le_ciSup ⟨sSup ((Y · ω) '' Icc a b), by rintro _ ⟨M, rfl⟩; exact hle M⟩ m)
  rwa [hsup_eq] at hlim

private lemma measure_forall_sSup_Icc_shift_le_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j)
    (r : ι → ℝ) :
    P {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) ≤ r j} =
      P {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j) (b j)) ≤ r j} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hdense (j : ι) : ∃ d : ℕ → Icc (a j) (b j), DenseRange d := by
    have : Nonempty (Icc (a j) (b j)) := ⟨⟨a j, left_mem_Icc.mpr (hab j)⟩⟩
    have : TopologicalSpace.SeparableSpace (Icc (a j) (b j)) :=
      isCompact_Icc.isSeparable.separableSpace
    exact TopologicalSpace.exists_dense_seq (Icc (a j) (b j))
  choose d hd using hdense
  let dh (j : ι) (m : ℕ) : Icc (a j + h) (b j + h) :=
    ⟨(d j m).val + h, by constructor <;> linarith [(d j m).property.1, (d j m).property.2]⟩
  have hdh (j : ι) : DenseRange (dh j) := by
    let e : Icc (a j) (b j) ≃ₜ Icc (a j + h) (b j + h) :=
      { toFun := fun x ↦ ⟨x.val + h, by constructor <;> linarith [x.property.1, x.property.2]⟩
        invFun := fun y ↦ ⟨y.val + -h, by constructor <;> linarith [y.property.1, y.property.2]⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp
        continuous_toFun := ((continuous_add_const h).comp continuous_subtypeVal).subtype_mk
          fun x ↦ by
            dsimp only [Function.comp_apply]
            exact mem_Icc.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
        continuous_invFun := ((continuous_add_const (-h)).comp continuous_subtypeVal).subtype_mk
          fun y ↦ by
            dsimp only [Function.comp_apply]
            exact mem_Icc.mpr ⟨by linarith [y.property.1], by linarith [y.property.2]⟩ }
    exact e.surjective.denseRange.comp (hd j) e.continuous
  let A : ℕ → Set Ω := fun M ↦ {ω | ∀ p : ι × Fin (M + 1), Y ((d p.1 p.2).val + h) ω ≤ r p.1}
  let B : ℕ → Set Ω := fun M ↦ {ω | ∀ p : ι × Fin (M + 1), Y (d p.1 p.2).val ω ≤ r p.1}
  have hA_anti : Antitone A := fun _ _ hMN _ hω p ↦ hω (p.1, Fin.castLE (by omega) p.2)
  have hB_anti : Antitone B := fun _ _ hMN _ hω p ↦ hω (p.1, Fin.castLE (by omega) p.2)
  have hA_meas (M : ℕ) : NullMeasurableSet (A M) P := by
    have : A M = ⋂ p : ι × Fin (M + 1), {ω | Y ((d p.1 p.2).val + h) ω ≤ r p.1} := by ext; simp [A]
    rw [this]; exact NullMeasurableSet.iInter fun p ↦
      (hY.aemeasurable _).nullMeasurableSet_preimage measurableSet_Iic
  have hB_meas (M : ℕ) : NullMeasurableSet (B M) P := by
    have : B M = ⋂ p : ι × Fin (M + 1), {ω | Y (d p.1 p.2).val ω ≤ r p.1} := by ext; simp [B]
    rw [this]; exact NullMeasurableSet.iInter fun p ↦
      (hY.aemeasurable _).nullMeasurableSet_preimage measurableSet_Iic
  have hA_ae : {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) ≤ r j} =ᵐ[P]
      ⋂ M : ℕ, A M := by
    filter_upwards [hY.ae_continuous] with ω hω
    simp only [mem_ofPred_eq, mem_iInter, A, Prod.forall]
    refine ⟨fun hle M j m ↦
      (sSup_image_le_iff_dense isCompact_Icc ⟨a j + h, left_mem_Icc.mpr (by linarith [hab j])⟩
        (hdh j) hω.continuousOn (r j)).mp (hle j) m,
      fun hle j ↦ (sSup_image_le_iff_dense isCompact_Icc
        ⟨a j + h, left_mem_Icc.mpr (by linarith [hab j])⟩ (hdh j) hω.continuousOn (r j)).mpr
        fun m ↦ hle m j ⟨m, Nat.lt_succ_self m⟩⟩
  have hB_ae : {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j) (b j)) ≤ r j} =ᵐ[P] ⋂ M : ℕ, B M := by
    filter_upwards [hY.ae_continuous] with ω hω
    simp only [mem_ofPred_eq, mem_iInter, B, Prod.forall]
    refine ⟨fun hle M j m ↦
      (sSup_image_le_iff_dense isCompact_Icc ⟨a j, left_mem_Icc.mpr (hab j)⟩
        (hd j) hω.continuousOn (r j)).mp (hle j) m,
      fun hle j ↦ (sSup_image_le_iff_dense isCompact_Icc ⟨a j, left_mem_Icc.mpr (hab j)⟩
        (hd j) hω.continuousOn (r j)).mpr fun m ↦ hle m j ⟨m, Nat.lt_succ_self m⟩⟩
  have hlimA : Tendsto (fun M : ℕ ↦ P (A M)) atTop
      (𝓝 (P {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) ≤ r j})) := by
    rw [measure_congr hA_ae]
    exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
  have hlimB : Tendsto (fun M : ℕ ↦ P (B M)) atTop
      (𝓝 (P {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j) (b j)) ≤ r j})) := by
    rw [measure_congr hB_ae]
    exact tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top P _⟩
  have hAB (M : ℕ) : P (A M) = P (B M) := by
    let f : ι × Fin (M + 1) → ℝ := fun p ↦ (d p.1 p.2).val
    let U : ι × Fin (M + 1) → Ω → ℝ := fun p ω ↦ Y (f p + h) ω
    let V : ι × Fin (M + 1) → Ω → ℝ := fun p ω ↦ Y (f p) ω
    have hU : IsGaussianProcess U P := (hY.shift h).isGaussianProcess.comp_right f
    have hV : IsGaussianProcess V P := hY.isGaussianProcess.comp_right f
    have hmap : P.map (fun ω p ↦ U p ω) = P.map (fun ω p ↦ V p ω) :=
      map_eq_of_isGaussianProcess_finite hU hV
        (fun p ↦ by rw [hY.integral_eval, hY.integral_eval])
        (fun p q ↦ by
          change cov[Y (f p + h), Y (f q + h); P] = cov[Y (f p), Y (f q); P]
          rw [hY.covariance_eval, hY.covariance_eval]; ring_nf)
    let S : Set (ι × Fin (M + 1) → ℝ) := univ.pi fun p ↦ Iic (r p.1)
    have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    have h1 := congrArg (fun μ : Measure (ι × Fin (M + 1) → ℝ) ↦ μ S) hmap
    rw [Measure.map_apply_of_aemeasurable (hasGaussianLaw_eval_finite hU).aemeasurable hS,
      Measure.map_apply_of_aemeasurable (hasGaussianLaw_eval_finite hV).aemeasurable hS] at h1
    have hA_pre : (fun ω p ↦ U p ω) ⁻¹' S = A M := by
      ext ω
      simp only [mem_preimage, S, Set.mem_univ_pi, mem_Iic, A, mem_ofPred_eq, Prod.forall, U, f]
    have hB_pre : (fun ω p ↦ V p ω) ⁻¹' S = B M := by
      ext ω
      simp only [mem_preimage, S, Set.mem_univ_pi, mem_Iic, B, mem_ofPred_eq, Prod.forall, V, f]
    rwa [hA_pre, hB_pre] at h1
  exact tendsto_nhds_unique hlimA (by simpa only [hAB] using hlimB)

private lemma measure_pi_ext_of_Iic {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (h_eq : ∀ r : ι → ℝ, μ (univ.pi fun j ↦ Iic (r j)) = ν (univ.pi fun j ↦ Iic (r j))) :
    μ = ν := by
  classical
  have := Fintype.ofFinite ι
  let C : Set (Set (ι → ℝ)) := {S | ∃ r : ι → ℝ, S = univ.pi fun j ↦ Iic (r j)}
  have hpi : IsPiSystem C := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _
    refine ⟨fun j ↦ min (r₁ j) (r₂ j), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_univ_pi, mem_Iic, le_min_iff]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hgen : MeasurableSpace.pi = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨i, A, hA, rfl⟩
      have : Nonempty ι := ⟨i⟩
      have hpre : Measurable[MeasurableSpace.generateFrom C] (Function.eval i : (ι → ℝ) → ℝ) := by
        rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic,
          MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
        have heq : (Function.eval i : (ι → ℝ) → ℝ) ⁻¹' Iic c =
            ⋃ n : ℕ, univ.pi fun j ↦ Iic (if j = i then c else (n : ℝ)) := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_iUnion, mem_univ_pi]
          constructor
          · intro hxi
            obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty x + 1)
            refine ⟨N, fun j ↦ ?_⟩
            split_ifs with hji
            · simpa [hji] using hxi
            · have hle := Finset.le_sup' x (Finset.mem_univ j)
              linarith
          · rintro ⟨n, hn⟩; simpa using hn i
        rw [heq]
        exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
      exact hpre hA
    · rintro _ ⟨r, rfl⟩
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ ↦ univ.pi fun _ ↦ Iic (n : ℝ))
    hgen hpi ?_ (fun n ↦ ⟨fun _ ↦ (n : ℝ), rfl⟩) (fun _ ↦ measure_ne_top μ _) ?_
  · ext x
    simp only [mem_iUnion, mem_univ_pi, mem_Iic, mem_univ, iff_true]
    by_cases hne : Nonempty ι
    · obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty x + 1)
      refine ⟨N, fun j ↦ ?_⟩
      have hle := Finset.le_sup' x (Finset.mem_univ j)
      linarith
    · exact ⟨0, fun j ↦ False.elim (hne ⟨j⟩)⟩
  · rintro _ ⟨r, rfl⟩; exact h_eq r

/-- **Joint law invariance of compact-interval suprema under time shifts**: for any finite family
of closed intervals `[a j, b j]` and any shift `h : ℝ`, the joint law of
`j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h))` equals that of
`j ↦ sSup ((Y · ω) '' Icc (a j) (b j))`. -/
theorem map_sSup_Icc_shift_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j) :
    P.map (fun ω j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h))) =
      P.map (fun ω j ↦ sSup ((Y · ω) '' Icc (a j) (b j))) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hm1 : AEMeasurable (fun ω j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h))) P :=
    AEMeasurable.of_eval fun j ↦ hY.aemeasurable_sSup_Icc (by linarith [hab j])
  have hm2 : AEMeasurable (fun ω j ↦ sSup ((Y · ω) '' Icc (a j) (b j))) P :=
    AEMeasurable.of_eval fun j ↦ hY.aemeasurable_sSup_Icc (hab j)
  have : IsProbabilityMeasure (P.map (fun ω j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h)))) :=
    (Measure.isProbabilityMeasure_map_iff hm1).mpr ‹_›
  have : IsProbabilityMeasure (P.map (fun ω j ↦ sSup ((Y · ω) '' Icc (a j) (b j)))) :=
    (Measure.isProbabilityMeasure_map_iff hm2).mpr ‹_›
  refine measure_pi_ext_of_Iic fun r ↦ ?_
  have hS : MeasurableSet (univ.pi fun j ↦ Iic (r j)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [Measure.map_apply_of_aemeasurable hm1 hS, Measure.map_apply_of_aemeasurable hm2 hS]
  have hp1 : (fun ω j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h))) ⁻¹'
      (univ.pi fun j ↦ Iic (r j)) =
      {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) ≤ r j} := by
    ext ω; simp only [mem_preimage, Set.mem_univ_pi, mem_Iic, mem_ofPred_eq]
  have hp2 : (fun ω j ↦ sSup ((Y · ω) '' Icc (a j) (b j))) ⁻¹'
      (univ.pi fun j ↦ Iic (r j)) =
      {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j) (b j)) ≤ r j} := by
    ext ω; simp only [mem_preimage, Set.mem_univ_pi, mem_Iic, mem_ofPred_eq]
  rw [hp1, hp2]
  exact hY.measure_forall_sSup_Icc_shift_le_eq h hab r

private lemma measureReal_sSup_Icc_shift_preimage_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P.real ((fun ω j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h))) ⁻¹' S) =
      P.real ((fun ω j ↦ sSup ((Y · ω) '' Icc (a j) (b j))) ⁻¹' S) := by
  have hm1 : AEMeasurable (fun ω j ↦ sSup ((Y · ω) '' Icc (a j + h) (b j + h))) P :=
    AEMeasurable.of_eval fun j ↦ hY.aemeasurable_sSup_Icc (by linarith [hab j])
  have hm2 : AEMeasurable (fun ω j ↦ sSup ((Y · ω) '' Icc (a j) (b j))) P :=
    AEMeasurable.of_eval fun j ↦ hY.aemeasurable_sSup_Icc (hab j)
  have hmeas := congrArg (fun μ : Measure (ι → ℝ) ↦ μ.real S) (hY.map_sSup_Icc_shift_eq h hab)
  simpa only [Measure.real, Measure.map_apply_of_aemeasurable hm1 hS,
    Measure.map_apply_of_aemeasurable hm2 hS] using hmeas

/-- Shift invariance of `P.real {ω | ∀ j, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) ≤ r j}`. -/
theorem measureReal_forall_sSup_Icc_shift_le_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j)
    (r : ι → ℝ) :
    P.real {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) ≤ r j} =
      P.real {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j) (b j)) ≤ r j} := by
  simp only [Measure.real, hY.measure_forall_sSup_Icc_shift_le_eq h hab r]

/-- Shift invariance of `P.real {ω | ∀ j, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) < r j}`. -/
theorem measureReal_forall_sSup_Icc_shift_lt_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j)
    (r : ι → ℝ) :
    P.real {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j + h) (b j + h)) < r j} =
      P.real {ω | ∀ j : ι, sSup ((Y · ω) '' Icc (a j) (b j)) < r j} := by
  have hS : MeasurableSet (univ.pi fun j ↦ Iio (r j)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  have h := hY.measureReal_sSup_Icc_shift_preimage_eq h hab hS
  convert h using 2 <;> ext ω <;>
    simp only [mem_preimage, Set.mem_univ_pi, mem_Iio, mem_ofPred_eq]

/-- Shift invariance of `P.real {ω | ∃ j, r j ≤ sSup ((Y · ω) '' Icc (a j + h) (b j + h))}`. -/
theorem measureReal_exists_sSup_Icc_shift_ge_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j)
    (r : ι → ℝ) :
    P.real {ω | ∃ j : ι, r j ≤ sSup ((Y · ω) '' Icc (a j + h) (b j + h))} =
      P.real {ω | ∃ j : ι, r j ≤ sSup ((Y · ω) '' Icc (a j) (b j))} := by
  have hS : MeasurableSet (univ.pi fun j ↦ Iio (r j))ᶜ :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio).compl
  have h := hY.measureReal_sSup_Icc_shift_preimage_eq h hab hS
  convert h using 2 <;> ext ω <;>
    simp only [mem_preimage, mem_compl_iff, Set.mem_univ_pi, mem_Iio, not_forall, not_lt,
      mem_ofPred_eq]

/-- Shift invariance of `P.real {ω | ∃ j, r j < sSup ((Y · ω) '' Icc (a j + h) (b j + h))}`. -/
theorem measureReal_exists_sSup_Icc_shift_gt_eq {ι : Type*} [Finite ι]
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) {a b : ι → ℝ} (hab : ∀ j, a j ≤ b j)
    (r : ι → ℝ) :
    P.real {ω | ∃ j : ι, r j < sSup ((Y · ω) '' Icc (a j + h) (b j + h))} =
      P.real {ω | ∃ j : ι, r j < sSup ((Y · ω) '' Icc (a j) (b j))} := by
  have hS : MeasurableSet (univ.pi fun j ↦ Iic (r j))ᶜ :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic).compl
  have h := hY.measureReal_sSup_Icc_shift_preimage_eq h hab hS
  convert h using 2 <;> ext ω <;>
    simp only [mem_preimage, mem_compl_iff, Set.mem_univ_pi, mem_Iic, not_forall, not_le,
      mem_ofPred_eq]

/-- Single-interval shift invariance of the supremum exceedance probability on `[a, b]`. -/
theorem measureReal_sSup_Icc_shift_eq (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (h : ℝ) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    P.real {ω | x ≤ sSup ((Y · ω) '' Icc (a + h) (b + h))} =
      P.real {ω | x ≤ sSup ((Y · ω) '' Icc a b)} := by
  simpa using hY.measureReal_exists_sSup_Icc_shift_ge_eq (ι := Unit) h
    (a := fun _ ↦ a) (b := fun _ ↦ b) (fun _ ↦ hab) (fun _ ↦ x)

end IsCenteredStationaryGaussianProcess

/-- The identically zero process is never a centered stationary Gaussian process with
nonzero variance parameter `ρ 0 ≠ 0`. -/
theorem not_isCenteredStationaryGaussianProcess_zero {P : Measure Ω} {ρ : ℝ → ℝ} (hρ : ρ 0 ≠ 0) :
    ¬ IsCenteredStationaryGaussianProcess (fun _ _ ↦ (0 : ℝ)) P ρ := fun hY ↦ by
  have hvar := hY.variance_eval 0
  change Var[(0 : Ω → ℝ); P] = ρ 0 at hvar
  rw [variance_zero] at hvar
  exact hρ hvar.symm
end StationaryGaussianDef

/-! ### Stationary Ornstein--Uhlenbeck process -/
section OrnsteinUhlenbeck

/-- The stationary Ornstein--Uhlenbeck process associated with a process `W : ℝ≥0 → Ω → ℝ`,
defined by `t ↦ exp (-t) * W (exp (2 * t))`. -/
@[expose] noncomputable def ornsteinUhlenbeckProcess {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-t) * W (Real.exp (2 * t)).toNNReal ω

/-- Unapplied definition of `ornsteinUhlenbeckProcess`. -/
theorem ornsteinUhlenbeckProcess_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) :
    ornsteinUhlenbeckProcess W = fun t ω ↦ Real.exp (-t) * W (Real.exp (2 * t)).toNNReal ω := rfl

/-- Evaluation formula for `ornsteinUhlenbeckProcess`. -/
@[simp, grind =]
theorem ornsteinUhlenbeckProcess_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ornsteinUhlenbeckProcess W t ω = Real.exp (-t) * W (Real.exp (2 * t)).toNNReal ω := rfl

/-- Given a standard Brownian motion `W` (realized as a fractional Brownian motion with Hurst
parameter `1 / 2`), `ornsteinUhlenbeckProcess W` is a centered stationary Gaussian process with
covariance function `t ↦ exp (-|t|)`. -/
theorem isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFractionalBrownianMotion (1 / 2) W P) :
    IsCenteredStationaryGaussianProcess (ornsteinUhlenbeckProcess W) P
      (fun t ↦ Real.exp (-|t|)) where
  isGaussianProcess := by
    have h := (hW.isGaussianProcess.comp_right (fun t : ℝ ↦ (Real.exp (2 * t)).toNNReal)).smul
      (fun t : ℝ ↦ Real.exp (-t))
    simpa [Function.comp_def, ornsteinUhlenbeckProcess_def] using h
  integral_eval t := by
    rw [ornsteinUhlenbeckProcess_def, integral_const_mul, hW.integral_eval, mul_zero]
  covariance_eval s t := by
    rw [ornsteinUhlenbeckProcess_def, covariance_const_mul_left, covariance_const_mul_right,
      hW.covariance_eval, fbmCov_half, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    rcases le_total s t with hst | hts
    · rw [min_eq_left (Real.exp_le_exp.mpr (by linarith)), abs_of_nonpos (sub_nonpos.mpr hst),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    · rw [min_eq_right (Real.exp_le_exp.mpr (by linarith)), abs_of_nonneg (sub_nonneg.mpr hts),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  ae_continuous := hW.ae_continuous.mono fun ω hω ↦ by
    simp only [ornsteinUhlenbeckProcess_apply]
    exact (Real.continuous_exp.comp continuous_neg).mul
      (hω.comp (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

/-- **Existence of an everywhere-continuous stationary Ornstein--Uhlenbeck process**: there exists
a probability space supporting a centered stationary Gaussian process with covariance
`t ↦ exp (-|t|)` whose sample paths are everywhere continuous on `ℝ`. -/
theorem exists_stationaryOrnsteinUhlenbeck :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : ℝ → Ω → ℝ),
      IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)) ∧
      (∀ ω, Continuous (U · ω)) := by
  obtain ⟨P, hP, W, hW, hW_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, ornsteinUhlenbeckProcess W,
    isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess hW, fun ω ↦ ?_⟩
  simp only [ornsteinUhlenbeckProcess_apply]
  exact (Real.continuous_exp.comp continuous_neg).mul
    ((hW_cont ω).comp (continuous_real_toNNReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

/-- Local linear expansion of the Ornstein--Uhlenbeck covariance at `0`:
`exp (-|t|) - (1 - |t|) = o(|t|)` as `t → 0`. -/
theorem ornsteinUhlenbeck_local_cov :
    (fun t : ℝ ↦ Real.exp (-|t|) - (1 - |t|)) =o[𝓝 0] (fun t : ℝ ↦ |t|) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < min 1 c := by
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    exact hlim.eventually (gt_mem_nhds (lt_min zero_lt_one hc))
  filter_upwards [h1] with t ht
  have ht1 : |-(|t|)| ≤ 1 := by
    rw [abs_neg, abs_abs]
    exact le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
  have htc : |t| ≤ c := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
  have hexp := Real.abs_exp_sub_one_sub_id_le ht1
  have hrew : Real.exp (-|t|) - (1 - |t|) = Real.exp (-|t|) - 1 - (-|t|) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hrew]
  calc |Real.exp (-|t|) - 1 - (-|t|)|
      ≤ (-|t|) ^ 2 := hexp
    _ = |t| * |t| := by ring
    _ ≤ c * |t| := mul_le_mul_of_nonneg_right htc (abs_nonneg t)

/-- Logarithmic decay of the Ornstein--Uhlenbeck covariance at `+∞`:
`exp (-|t|) * log t → 0` as `t → +∞`. -/
theorem ornsteinUhlenbeck_log_decay :
    Tendsto (fun t : ℝ ↦ Real.exp (-|t|) * Real.log t) atTop (𝓝 0) := by
  have htop : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg ht)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [abs_of_pos ht0, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (Real.log_le_sub_one_of_pos ht0) (by linarith))
      (Real.exp_pos _).le

end OrnsteinUhlenbeck

/-! ### Independent-block Gaussian processes -/
section IndepBlockProcesses

/-- Independent-block process built from `Y : ℝ → Ω → ℝ` and `L : ι → Set ℝ`: on each block `L i`
it evaluates `Y t` on `ω i`, and vanishes outside `⋃ i, L i`. -/
@[expose] noncomputable def indepBlockProcess {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ)
    (t : ℝ) (ω : ι → Ω) : ℝ := by
  classical
  exact if h : ∃ i, t ∈ L i then Y t (ω h.choose) else 0

/-- Unapplied definition of `indepBlockProcess`. -/
theorem indepBlockProcess_def {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ) :
    indepBlockProcess L Y = fun t ω ↦ by
      classical
      exact if h : ∃ i, t ∈ L i then Y t (ω h.choose) else 0 := by
  unfold indepBlockProcess; rfl

/-- Evaluation of `indepBlockProcess` on a block `L i` when `L` is pairwise disjoint. -/
theorem indepBlockProcess_apply_of_mem {ι Ω : Type*} {L : ι → Set ℝ}
    (hL : Pairwise (Disjoint on L)) (Y : ℝ → Ω → ℝ) {i : ι} {t : ℝ} (ht : t ∈ L i)
    (ω : ι → Ω) :
    indepBlockProcess L Y t ω = Y t (ω i) := by
  classical
  rw [indepBlockProcess_def]; dsimp only
  split_ifs with h
  · have hchoose : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hL hne) h.choose_spec ht
    rw [hchoose]
  · exact False.elim (h ⟨i, ht⟩)

/-- Evaluation of `indepBlockProcess` outside `⋃ i, L i`. -/
theorem indepBlockProcess_apply_of_not_mem {ι Ω : Type*} {L : ι → Set ℝ}
    (Y : ℝ → Ω → ℝ) {t : ℝ} (ht : ∀ i, t ∉ L i) (ω : ι → Ω) :
    indepBlockProcess L Y t ω = 0 := by
  classical
  rw [indepBlockProcess_def]; dsimp only
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact False.elim (ht i hi)
  · rfl

/-- Mixed independent-block process adding a common scalar variable `b * ω.2` to
`a * indepBlockProcess L Y t ω.1`. -/
@[expose] noncomputable def indepBlockMix {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ)
    (a b : ℝ) (t : ℝ) (ω : (ι → Ω) × ℝ) : ℝ :=
  a * indepBlockProcess L Y t ω.1 + b * ω.2

/-- Unapplied definition of `indepBlockMix`. -/
theorem indepBlockMix_def {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ) (a b : ℝ) :
    indepBlockMix L Y a b = fun t ω ↦ a * indepBlockProcess L Y t ω.1 + b * ω.2 := rfl

/-- Evaluation formula for `indepBlockMix`. -/
@[simp, grind =]
theorem indepBlockMix_apply {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ)
    (a b t : ℝ) (ω : (ι → Ω) × ℝ) :
    indepBlockMix L Y a b t ω = a * indepBlockProcess L Y t ω.1 + b * ω.2 :=
  rfl

/-- Evaluation of `indepBlockMix` on a block `L i` when `L` is pairwise disjoint. -/
theorem indepBlockMix_apply_of_mem {ι Ω : Type*} {L : ι → Set ℝ}
    (hL : Pairwise (Disjoint on L)) (Y : ℝ → Ω → ℝ) (a b : ℝ) {i : ι} {t : ℝ} (ht : t ∈ L i)
    (ω : (ι → Ω) × ℝ) :
    indepBlockMix L Y a b t ω = a * Y t (ω.1 i) + b * ω.2 := by
  rw [indepBlockMix_apply, indepBlockProcess_apply_of_mem hL Y ht]

/-- Per-block independent-noise process: on each block `L i` it adds an independent scalar
perturbation `b * (ω i).2` to `Y t (ω i).1`, and vanishes outside `⋃ i, L i`. -/
@[expose] noncomputable def indepBlockNoise {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ)
    (b : ℝ) (t : ℝ) (ω : ι → Ω × ℝ) : ℝ := by
  classical
  exact if h : ∃ i, t ∈ L i then Y t (ω h.choose).1 + b * (ω h.choose).2 else 0

/-- Unapplied definition of `indepBlockNoise`. -/
theorem indepBlockNoise_def {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ) (b : ℝ) :
    indepBlockNoise L Y b = fun t ω ↦ by
      classical
      exact if h : ∃ i, t ∈ L i then Y t (ω h.choose).1 + b * (ω h.choose).2 else 0 := by
  unfold indepBlockNoise
  rfl

/-- `indepBlockNoise` equals `indepBlockProcess` applied to `t (ω, ξ) ↦ Y t ω + b * ξ`. -/
theorem indepBlockNoise_eq_indepBlockProcess {ι Ω : Type*} (L : ι → Set ℝ) (Y : ℝ → Ω → ℝ)
    (b : ℝ) :
    indepBlockNoise L Y b = indepBlockProcess L (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2) := by
  unfold indepBlockNoise indepBlockProcess
  rfl

/-- Evaluation of `indepBlockNoise` on a block `L i` when `L` is pairwise disjoint. -/
theorem indepBlockNoise_apply_of_mem {ι Ω : Type*} {L : ι → Set ℝ}
    (hL : Pairwise (Disjoint on L)) (Y : ℝ → Ω → ℝ) (b : ℝ) {i : ι} {t : ℝ} (ht : t ∈ L i)
    (ω : ι → Ω × ℝ) :
    indepBlockNoise L Y b t ω = Y t (ω i).1 + b * (ω i).2 := by
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact indepBlockProcess_apply_of_mem hL (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2) ht ω

/-- Evaluation of `indepBlockNoise` outside `⋃ i, L i`. -/
theorem indepBlockNoise_apply_of_not_mem {ι Ω : Type*} {L : ι → Set ℝ}
    (Y : ℝ → Ω → ℝ) (b : ℝ) {t : ℝ} (ht : ∀ i, t ∉ L i) (ω : ι → Ω × ℝ) :
    indepBlockNoise L Y b t ω = 0 := by
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact indepBlockProcess_apply_of_not_mem (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2) ht ω

private lemma hasGaussianLaw_comp_measurePreserving {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₂ → E} {f : Ω₁ → Ω₂}
    (hX : HasGaussianLaw X μ₂) (hf : MeasurePreserving f μ₁ μ₂) :
    HasGaussianLaw (X ∘ f) μ₁ := by
  have hm : AEMeasurable (X ∘ f) μ₁ :=
    hX.aemeasurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  have hmap : μ₁.map (X ∘ f) = μ₂.map X := by
    have h1 : (μ₁.map f).map X = μ₁.map (X ∘ f) := by
      refine AEMeasurable.map_map_of_aemeasurable ?_ hf.aemeasurable
      rw [hf.map_eq]; exact hX.aemeasurable
    rw [← h1, hf.map_eq]
  have : IsGaussian (μ₁.map (X ∘ f)) := by rw [hmap]; exact hX.isGaussian_map
  exact IsGaussian.hasGaussianLaw hm

private lemma integral_comp_measurePreserving_real {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g : Ω₂ → ℝ} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) (hg : AEMeasurable g μ₂) :
    ∫ x, g (f x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  have h := integral_map hf.aemeasurable (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)
  rw [hf.map_eq] at h
  exact h.symm

private lemma covariance_comp_measurePreserving_real {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g₁ g₂ : Ω₂ → ℝ} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) (hg₁ : AEMeasurable g₁ μ₂) (hg₂ : AEMeasurable g₂ μ₂) :
    cov[g₁ ∘ f, g₂ ∘ f; μ₁] = cov[g₁, g₂; μ₂] := by
  have h := covariance_map (μ := μ₁) (Z := f) (X := g₁) (Y := g₂)
    (by rw [hf.map_eq]; exact hg₁.aestronglyMeasurable)
    (by rw [hf.map_eq]; exact hg₂.aestronglyMeasurable)
    hf.aemeasurable
  rw [hf.map_eq] at h
  exact h.symm

private lemma measurePreserving_fst_prod_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    (Q : Measure Ω') :
    MeasurePreserving (Prod.fst : Ω' × ℝ → Ω') (Q.prod (gaussianReal 0 1)) Q :=
  measurePreserving_fst

private lemma measurePreserving_snd_prod_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    (Q : Measure Ω') [IsProbabilityMeasure Q] :
    MeasurePreserving (Prod.snd : Ω' × ℝ → ℝ) (Q.prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
  measurePreserving_snd

private lemma isGaussianProcess_prod_add_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Z : ℝ → Ω' → ℝ} (hZ : IsGaussianProcess Z Q) (a b : ℝ) :
    IsGaussianProcess (fun t (p : Ω' × ℝ) ↦ a * Z t p.1 + b * p.2)
      (Q.prod (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure Q := hZ.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  have h1 : HasGaussianLaw (fun p : Ω' × ℝ ↦ I.restrict (Z · p.1))
      (Q.prod (gaussianReal 0 1)) :=
    hasGaussianLaw_comp_measurePreserving (hZ.hasGaussianLaw I)
      (measurePreserving_fst_prod_gaussianReal Q)
  have : IsGaussian ((Q.prod (gaussianReal 0 1)).map (Prod.snd : Ω' × ℝ → ℝ)) := by
    rw [(measurePreserving_snd_prod_gaussianReal Q).map_eq]; infer_instance
  have h2 : HasGaussianLaw (Prod.snd : Ω' × ℝ → ℝ) (Q.prod (gaussianReal 0 1)) :=
    IsGaussian.hasGaussianLaw (measurePreserving_snd_prod_gaussianReal Q).aemeasurable
  have hindep : IndepFun (fun p : Ω' × ℝ ↦ I.restrict (Z · p.1)) (Prod.snd : Ω' × ℝ → ℝ)
      (Q.prod (gaussianReal 0 1)) :=
    indepFun_prod₀ (hZ.hasGaussianLaw I).aemeasurable aemeasurable_id
  let T : (I → ℝ) × ℝ →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun t ↦
      a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) t).comp
        (ContinuousLinearMap.fst ℝ (I → ℝ) ℝ)) +
      b • ContinuousLinearMap.snd ℝ (I → ℝ) ℝ
  have hres := (hindep.hasGaussianLaw h1 h2).map_fun T
  have heq : (fun p : Ω' × ℝ ↦ T (I.restrict (Z · p.1), p.2)) =
      fun p : Ω' × ℝ ↦ I.restrict (fun t ↦ a * Z t p.1 + b * p.2) := by
    ext p t; simp [T]
  rwa [heq] at hres

private lemma integral_prod_add_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Z : ℝ → Ω' → ℝ} (hZ : IsGaussianProcess Z Q)
    (hZ0 : ∀ t, ∫ ω, Z t ω ∂Q = 0) (a b t : ℝ) :
    ∫ p, (a * Z t p.1 + b * p.2) ∂(Q.prod (gaussianReal 0 1)) = 0 := by
  have : IsProbabilityMeasure Q := hZ.isProbabilityMeasure
  have h1 : Integrable (fun p : Ω' × ℝ ↦ a * Z t p.1) (Q.prod (gaussianReal 0 1)) :=
    ((measurePreserving_fst_prod_gaussianReal Q).integrable_comp_of_integrable
      (hZ.hasGaussianLaw_eval t).integrable).const_mul a
  have h2 : Integrable (fun p : Ω' × ℝ ↦ b * p.2) (Q.prod (gaussianReal 0 1)) :=
    ((measurePreserving_snd_prod_gaussianReal Q).integrable_comp_of_integrable
      (IsGaussian.integrable_id (μ := gaussianReal 0 1))).const_mul b
  have hsnd_int : ∫ p : Ω' × ℝ, p.2 ∂(Q.prod (gaussianReal 0 1)) = 0 := by
    have h := integral_comp_measurePreserving_real
      (measurePreserving_snd_prod_gaussianReal Q) (g := id) aemeasurable_id
    simpa [integral_id_gaussianReal] using h
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_comp_measurePreserving_real (measurePreserving_fst_prod_gaussianReal Q)
      (hZ.aemeasurable t), hZ0 t, hsnd_int]
  ring

private lemma covariance_prod_add_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Z : ℝ → Ω' → ℝ} (hZ : IsGaussianProcess Z Q) (a b t₁ t₂ : ℝ) :
    cov[fun p : Ω' × ℝ ↦ a * Z t₁ p.1 + b * p.2,
        fun p : Ω' × ℝ ↦ a * Z t₂ p.1 + b * p.2; Q.prod (gaussianReal 0 1)] =
      a ^ 2 * cov[Z t₁, Z t₂; Q] + b ^ 2 := by
  have : IsProbabilityMeasure Q := hZ.isProbabilityMeasure
  have hZ1 : MemLp (fun p : Ω' × ℝ ↦ Z t₁ p.1) 2 (Q.prod (gaussianReal 0 1)) :=
    (hZ.hasGaussianLaw_eval t₁).memLp_two.comp_measurePreserving
      (measurePreserving_fst_prod_gaussianReal Q)
  have hZ2 : MemLp (fun p : Ω' × ℝ ↦ Z t₂ p.1) 2 (Q.prod (gaussianReal 0 1)) :=
    (hZ.hasGaussianLaw_eval t₂).memLp_two.comp_measurePreserving
      (measurePreserving_fst_prod_gaussianReal Q)
  have hξ : MemLp (Prod.snd : Ω' × ℝ → ℝ) 2 (Q.prod (gaussianReal 0 1)) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving
      (measurePreserving_snd_prod_gaussianReal Q)
  have hf1 : (fun p : Ω' × ℝ ↦ a * Z t₁ p.1 + b * p.2) =
      (fun p : Ω' × ℝ ↦ a * Z t₁ p.1) + (fun p : Ω' × ℝ ↦ b * p.2) := rfl
  have hf2 : (fun p : Ω' × ℝ ↦ a * Z t₂ p.1 + b * p.2) =
      (fun p : Ω' × ℝ ↦ a * Z t₂ p.1) + (fun p : Ω' × ℝ ↦ b * p.2) := rfl
  rw [hf1, hf2, covariance_add_left (hZ1.const_mul a) (hξ.const_mul b)
      ((hZ2.const_mul a).add (hξ.const_mul b)),
    covariance_add_right (hZ1.const_mul a) (hZ2.const_mul a) (hξ.const_mul b),
    covariance_add_right (hξ.const_mul b) (hZ2.const_mul a) (hξ.const_mul b),
    covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right]
  have hc12 : cov[fun p : Ω' × ℝ ↦ Z t₁ p.1, fun p : Ω' × ℝ ↦ Z t₂ p.1;
      Q.prod (gaussianReal 0 1)] = cov[Z t₁, Z t₂; Q] :=
    covariance_comp_measurePreserving_real (measurePreserving_fst_prod_gaussianReal Q)
      (hZ.aemeasurable t₁) (hZ.aemeasurable t₂)
  have hc1ξ : cov[fun p : Ω' × ℝ ↦ Z t₁ p.1, Prod.snd; Q.prod (gaussianReal 0 1)] = 0 :=
    (indepFun_prod₀ (hZ.aemeasurable t₁) aemeasurable_id).covariance_eq_zero hZ1 hξ
  have hcξ2 : cov[Prod.snd, fun p : Ω' × ℝ ↦ Z t₂ p.1; Q.prod (gaussianReal 0 1)] = 0 := by
    rw [covariance_comm]
    exact (indepFun_prod₀ (hZ.aemeasurable t₂) aemeasurable_id).covariance_eq_zero hZ2 hξ
  have hcξξ : cov[Prod.snd, Prod.snd; Q.prod (gaussianReal 0 1)] = 1 := by
    have h := covariance_comp_measurePreserving_real (measurePreserving_snd_prod_gaussianReal Q)
      (g₁ := id) (g₂ := id) aemeasurable_id aemeasurable_id
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal] at h
    simpa using h
  rw [hc12, hc1ξ, hcξ2, hcξξ]
  ring

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {P : Measure Ω} {Y : ℝ → Ω → ℝ} {L : ι → Set ℝ}

/-- `indepBlockProcess L Y` is a Gaussian process under `Measure.pi fun _ : ι ↦ P`. -/
theorem isGaussianProcess_indepBlockProcess (hY : IsGaussianProcess Y P) :
    IsGaussianProcess (indepBlockProcess L Y) (Measure.pi fun _ : ι ↦ P) := by
  classical
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  let Q : Measure (ι → Ω) := Measure.pi fun _ : ι ↦ P
  let X : ι → (ι → Ω) → (I → ℝ) := fun i ω ↦ I.restrict (Y · (ω i))
  have hX_law (i : ι) : HasGaussianLaw (X i) Q :=
    hasGaussianLaw_comp_measurePreserving (hY.hasGaussianLaw I)
      (measurePreserving_eval (fun _ : ι ↦ P) i)
  have hindep : iIndepFun X Q :=
    iIndepFun_pi (μ := fun _ : ι ↦ P) (fun _ ↦ (hY.hasGaussianLaw I).aemeasurable)
  let T : (ι → I → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun t : I ↦
      if h : ∃ i, (t : ℝ) ∈ L i then
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) t).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ I → ℝ) h.choose)
      else 0
  have hres := (hindep.hasGaussianLaw hX_law).map_fun T
  have hT_eq : (fun ω : ι → Ω ↦ T (fun i ↦ X i ω)) =
      fun ω ↦ I.restrict (indepBlockProcess L Y · ω) := by
    ext ω t
    simp only [T, ContinuousLinearMap.pi_apply, indepBlockProcess_def]
    dsimp only [X]
    split_ifs with h
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Finset.restrict_def]
      split_ifs; rfl
    · simp only [zero_apply, Finset.restrict_def]
      split_ifs; rfl
  rwa [hT_eq] at hres

/-- `indepBlockProcess L Y` is centered whenever `Y` is centered. -/
theorem integral_indepBlockProcess (hY : IsGaussianProcess Y P)
    (hY0 : ∀ t, ∫ ω, Y t ω ∂P = 0) (t : ℝ) :
    ∫ ω, indepBlockProcess L Y t ω ∂(Measure.pi fun _ : ι ↦ P) = 0 := by
  classical
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  by_cases hex : ∃ i, t ∈ L i
  · have hfn : indepBlockProcess L Y t = fun ω ↦ Y t (ω hex.choose) := by
      ext ω; rw [indepBlockProcess_def]; dsimp only; split_ifs; rfl
    rw [hfn, integral_comp_measurePreserving_real
      (measurePreserving_eval (fun _ : ι ↦ P) hex.choose) (hY.aemeasurable t), hY0 t]
  · have hfn : indepBlockProcess L Y t = 0 :=
      funext fun ω ↦ indepBlockProcess_apply_of_not_mem Y (fun i hi ↦ hex ⟨i, hi⟩) ω
    simp [hfn]

/-- Within a single block `L i`, `indepBlockProcess L Y` has the same covariance as `Y`. -/
theorem covariance_indepBlockProcess_same (hY : IsGaussianProcess Y P)
    (hL : Pairwise (Disjoint on L)) {i : ι} {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ L i) (ht₂ : t₂ ∈ L i) :
    cov[indepBlockProcess L Y t₁, indepBlockProcess L Y t₂; Measure.pi fun _ : ι ↦ P] =
      cov[Y t₁, Y t₂; P] := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have h1 : indepBlockProcess L Y t₁ = fun ω ↦ Y t₁ (ω i) :=
    funext fun ω ↦ indepBlockProcess_apply_of_mem hL Y ht₁ ω
  have h2 : indepBlockProcess L Y t₂ = fun ω ↦ Y t₂ (ω i) :=
    funext fun ω ↦ indepBlockProcess_apply_of_mem hL Y ht₂ ω
  rw [h1, h2]
  exact covariance_comp_measurePreserving_real (measurePreserving_eval (fun _ : ι ↦ P) i)
    (hY.aemeasurable t₁) (hY.aemeasurable t₂)

/-- Across distinct blocks `L i` and `L j` (`i ≠ j`), `indepBlockProcess L Y` has zero
covariance. -/
theorem covariance_indepBlockProcess_ne (hY : IsGaussianProcess Y P)
    (hL : Pairwise (Disjoint on L)) {i j : ι} (hij : i ≠ j) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ L i) (ht₂ : t₂ ∈ L j) :
    cov[indepBlockProcess L Y t₁, indepBlockProcess L Y t₂; Measure.pi fun _ : ι ↦ P] = 0 := by
  classical
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have h1 : indepBlockProcess L Y t₁ = fun ω ↦ Y t₁ (ω i) :=
    funext fun ω ↦ indepBlockProcess_apply_of_mem hL Y ht₁ ω
  have h2 : indepBlockProcess L Y t₂ = fun ω ↦ Y t₂ (ω j) :=
    funext fun ω ↦ indepBlockProcess_apply_of_mem hL Y ht₂ ω
  rw [h1, h2]
  let f : ι → Ω → ℝ := fun k ↦ if k = i then Y t₁ else Y t₂
  have hf_meas (k : ι) : AEMeasurable (f k) P := by
    dsimp only [f]; split_ifs
    · exact hY.aemeasurable t₁
    · exact hY.aemeasurable t₂
  have hind := (iIndepFun_pi (μ := fun _ : ι ↦ P) hf_meas).indepFun hij
  have hfi : (fun ω : ι → Ω ↦ f i (ω i)) = fun ω ↦ Y t₁ (ω i) := funext fun ω ↦ by simp [f]
  have hfj : (fun ω : ι → Ω ↦ f j (ω j)) = fun ω ↦ Y t₂ (ω j) :=
    funext fun ω ↦ by simp [f, hij.symm]
  rw [hfi, hfj] at hind
  exact hind.covariance_eq_zero
    ((hY.hasGaussianLaw_eval t₁).memLp_two.comp_measurePreserving (measurePreserving_eval _ i))
    ((hY.hasGaussianLaw_eval t₂).memLp_two.comp_measurePreserving (measurePreserving_eval _ j))

/-- `indepBlockMix L Y a b` is a Gaussian process under
`(Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)`. -/
theorem isGaussianProcess_indepBlockMix (hY : IsGaussianProcess Y P) (a b : ℝ) :
    IsGaussianProcess (indepBlockMix L Y a b)
      ((Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)) :=
  isGaussianProcess_prod_add_gaussianReal (isGaussianProcess_indepBlockProcess (L := L) hY) a b

/-- `indepBlockMix L Y a b` is centered whenever `Y` is centered. -/
theorem integral_indepBlockMix (hY : IsGaussianProcess Y P)
    (hY0 : ∀ t, ∫ ω, Y t ω ∂P = 0) (a b t : ℝ) :
    ∫ ω, indepBlockMix L Y a b t ω ∂((Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)) = 0 :=
  integral_prod_add_gaussianReal (isGaussianProcess_indepBlockProcess (L := L) hY)
    (integral_indepBlockProcess (L := L) hY hY0) a b t

/-- Within a single block `L i`, `indepBlockMix L Y a b` has covariance
`a ^ 2 * cov[Y t₁, Y t₂; P] + b ^ 2`. -/
theorem covariance_indepBlockMix_same (hY : IsGaussianProcess Y P)
    (hL : Pairwise (Disjoint on L)) (a b : ℝ) {i : ι} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ L i) (ht₂ : t₂ ∈ L i) :
    cov[indepBlockMix L Y a b t₁, indepBlockMix L Y a b t₂;
        (Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)] =
      a ^ 2 * cov[Y t₁, Y t₂; P] + b ^ 2 := by
  rw [indepBlockMix_def,
    covariance_prod_add_gaussianReal (isGaussianProcess_indepBlockProcess (L := L) hY) a b t₁ t₂,
    covariance_indepBlockProcess_same hY hL ht₁ ht₂]

/-- Across distinct blocks `L i` and `L j` (`i ≠ j`), `indepBlockMix L Y a b` has covariance
`b ^ 2`. -/
theorem covariance_indepBlockMix_ne (hY : IsGaussianProcess Y P)
    (hL : Pairwise (Disjoint on L)) (a b : ℝ) {i j : ι} (hij : i ≠ j) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ L i) (ht₂ : t₂ ∈ L j) :
    cov[indepBlockMix L Y a b t₁, indepBlockMix L Y a b t₂;
        (Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)] = b ^ 2 := by
  rw [indepBlockMix_def,
    covariance_prod_add_gaussianReal (isGaussianProcess_indepBlockProcess (L := L) hY) a b t₁ t₂,
    covariance_indepBlockProcess_ne hY hL hij ht₁ ht₂, mul_zero, zero_add]

/-- `indepBlockNoise L Y b` is a Gaussian process under
`Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)`. -/
theorem isGaussianProcess_indepBlockNoise (hY : IsGaussianProcess Y P) (b : ℝ) :
    IsGaussianProcess (indepBlockNoise L Y b)
      (Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)) := by
  have hsingle : IsGaussianProcess (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2)
      (P.prod (gaussianReal 0 1)) := by
    simpa [one_mul] using isGaussianProcess_prod_add_gaussianReal hY 1 b
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact isGaussianProcess_indepBlockProcess (L := L) hsingle

/-- `indepBlockNoise L Y b` is centered whenever `Y` is centered. -/
theorem integral_indepBlockNoise (hY : IsGaussianProcess Y P)
    (hY0 : ∀ t, ∫ ω, Y t ω ∂P = 0) (b t : ℝ) :
    ∫ ω, indepBlockNoise L Y b t ω ∂(Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)) = 0 := by
  have hsingle : IsGaussianProcess (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2)
      (P.prod (gaussianReal 0 1)) := by
    simpa [one_mul] using isGaussianProcess_prod_add_gaussianReal hY 1 b
  have hsingle0 (s : ℝ) : ∫ p : Ω × ℝ, (Y s p.1 + b * p.2) ∂(P.prod (gaussianReal 0 1)) = 0 := by
    simpa [one_mul] using integral_prod_add_gaussianReal hY hY0 1 b s
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact integral_indepBlockProcess (L := L) hsingle hsingle0 t

/-- Within a single block `L i`, `indepBlockNoise L Y b` has covariance
`cov[Y t₁, Y t₂; P] + b ^ 2`. -/
theorem covariance_indepBlockNoise_same (hY : IsGaussianProcess Y P)
    (hL : Pairwise (Disjoint on L)) (b : ℝ) {i : ι} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ L i) (ht₂ : t₂ ∈ L i) :
    cov[indepBlockNoise L Y b t₁, indepBlockNoise L Y b t₂;
        Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)] =
      cov[Y t₁, Y t₂; P] + b ^ 2 := by
  have hsingle : IsGaussianProcess (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2)
      (P.prod (gaussianReal 0 1)) := by
    simpa [one_mul] using isGaussianProcess_prod_add_gaussianReal hY 1 b
  rw [indepBlockNoise_eq_indepBlockProcess,
    covariance_indepBlockProcess_same hsingle hL ht₁ ht₂]
  simpa [one_mul] using covariance_prod_add_gaussianReal hY 1 b t₁ t₂

/-- Across distinct blocks `L i` and `L j` (`i ≠ j`), `indepBlockNoise L Y b` has zero
covariance. -/
theorem covariance_indepBlockNoise_ne (hY : IsGaussianProcess Y P)
    (hL : Pairwise (Disjoint on L)) (b : ℝ) {i j : ι} (hij : i ≠ j) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ L i) (ht₂ : t₂ ∈ L j) :
    cov[indepBlockNoise L Y b t₁, indepBlockNoise L Y b t₂;
        Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)] = 0 := by
  have hsingle : IsGaussianProcess (fun t (p : Ω × ℝ) ↦ Y t p.1 + b * p.2)
      (P.prod (gaussianReal 0 1)) := by
    simpa [one_mul] using isGaussianProcess_prod_add_gaussianReal hY 1 b
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact covariance_indepBlockProcess_ne hsingle hL hij ht₁ ht₂

/-- Almost-sure continuity of `indepBlockProcess L Y` on each block `L i`. -/
theorem ae_continuousOn_indepBlockProcess [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) (i : ι) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι ↦ P), ContinuousOn (indepBlockProcess L Y · ω) (L i) := by
  have hcont : ∀ᵐ ω ∂(Measure.pi fun _ : ι ↦ P), Continuous (Y · (ω i)) :=
    (measurePreserving_eval (fun _ : ι ↦ P) i).quasiMeasurePreserving.ae hY_cont
  filter_upwards [hcont] with ω hω
  exact hω.continuousOn.congr fun t ht ↦ indepBlockProcess_apply_of_mem hL Y ht ω

/-- Almost-sure continuity of `indepBlockMix L Y a b` on each block `L i`. -/
theorem ae_continuousOn_indepBlockMix [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) (a b : ℝ) (i : ι) :
    ∀ᵐ ω ∂((Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)),
      ContinuousOn (indepBlockMix L Y a b · ω) (L i) := by
  have hfst : MeasurePreserving (Prod.fst : (ι → Ω) × ℝ → (ι → Ω))
      ((Measure.pi fun _ : ι ↦ P).prod (gaussianReal 0 1)) (Measure.pi fun _ : ι ↦ P) :=
    measurePreserving_fst
  have hcont := hfst.quasiMeasurePreserving.ae
    (ae_continuousOn_indepBlockProcess (L := L) (P := P) hL hY_cont i)
  filter_upwards [hcont] with ω hω
  exact (continuousOn_const.mul hω).add continuousOn_const

/-- Almost-sure continuity of `indepBlockNoise L Y b` on each block `L i`. -/
theorem ae_continuousOn_indepBlockNoise [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) (b : ℝ) (i : ι) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)),
      ContinuousOn (indepBlockNoise L Y b · ω) (L i) := by
  have hfst : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod (gaussianReal 0 1)) P :=
    measurePreserving_fst
  have hsingle : ∀ᵐ p : Ω × ℝ ∂(P.prod (gaussianReal 0 1)),
      Continuous (fun t ↦ Y t p.1 + b * p.2) := by
    have hcont := hfst.quasiMeasurePreserving.ae hY_cont
    filter_upwards [hcont] with p hp
    exact hp.add continuous_const
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact ae_continuousOn_indepBlockProcess (L := L) hL hsingle i

/-- Factorization of joint supremum probabilities (`≤`) for `indepBlockProcess` across blocks. -/
theorem measure_forall_sSup_indepBlockProcess_le [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) {T : ι → Set ℝ} (hTL : ∀ i, T i ⊆ L i) (r : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ P) {ω | ∀ i : ι, sSup ((indepBlockProcess L Y · ω) '' T i) ≤ r i} =
      ∏ i : ι, P {x | sSup ((Y · x) '' T i) ≤ r i} := by
  have hset : {ω : ι → Ω | ∀ i : ι, sSup ((indepBlockProcess L Y · ω) '' T i) ≤ r i} =
      univ.pi fun i ↦ {x : Ω | sSup ((Y · x) '' T i) ≤ r i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    rw [Set.image_congr fun t ht ↦ indepBlockProcess_apply_of_mem hL Y (hTL i ht) ω]
  rw [hset, Measure.pi_pi]

/-- Real-valued factorization of joint supremum probabilities (`≤`) for `indepBlockProcess`. -/
theorem measureReal_forall_sSup_indepBlockProcess_le [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) {T : ι → Set ℝ} (hTL : ∀ i, T i ⊆ L i) (r : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ P).real
        {ω | ∀ i : ι, sSup ((indepBlockProcess L Y · ω) '' T i) ≤ r i} =
      ∏ i : ι, P.real {x | sSup ((Y · x) '' T i) ≤ r i} := by
  simp only [Measure.real, measure_forall_sSup_indepBlockProcess_le hL hTL r, ENNReal.toReal_prod]

/-- Real-valued factorization of joint supremum probabilities (`<`) for `indepBlockProcess`. -/
theorem measureReal_forall_sSup_indepBlockProcess_lt [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) {T : ι → Set ℝ} (hTL : ∀ i, T i ⊆ L i) (r : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ P).real
        {ω | ∀ i : ι, sSup ((indepBlockProcess L Y · ω) '' T i) < r i} =
      ∏ i : ι, P.real {x | sSup ((Y · x) '' T i) < r i} := by
  have hset : {ω : ι → Ω | ∀ i : ι, sSup ((indepBlockProcess L Y · ω) '' T i) < r i} =
      univ.pi fun i ↦ {x : Ω | sSup ((Y · x) '' T i) < r i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    rw [Set.image_congr fun t ht ↦ indepBlockProcess_apply_of_mem hL Y (hTL i ht) ω]
  simp only [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]

/-- Real-valued factorization of joint supremum probabilities (`≤`) for `indepBlockNoise`. -/
theorem measureReal_forall_sSup_indepBlockNoise_le [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) (b : ℝ) {T : ι → Set ℝ} (hTL : ∀ i, T i ⊆ L i) (r : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)).real
        {ω | ∀ i : ι, sSup ((indepBlockNoise L Y b · ω) '' T i) ≤ r i} =
      ∏ i : ι, (P.prod (gaussianReal 0 1)).real
        {p | sSup ((fun t ↦ Y t p.1 + b * p.2) '' T i) ≤ r i} := by
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact measureReal_forall_sSup_indepBlockProcess_le (L := L) hL hTL r

/-- Real-valued factorization of joint supremum probabilities (`<`) for `indepBlockNoise`. -/
theorem measureReal_forall_sSup_indepBlockNoise_lt [IsProbabilityMeasure P]
    (hL : Pairwise (Disjoint on L)) (b : ℝ) {T : ι → Set ℝ} (hTL : ∀ i, T i ⊆ L i) (r : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ P.prod (gaussianReal 0 1)).real
        {ω | ∀ i : ι, sSup ((indepBlockNoise L Y b · ω) '' T i) < r i} =
      ∏ i : ι, (P.prod (gaussianReal 0 1)).real
        {p | sSup ((fun t ↦ Y t p.1 + b * p.2) '' T i) < r i} := by
  rw [indepBlockNoise_eq_indepBlockProcess]
  exact measureReal_forall_sSup_indepBlockProcess_lt (L := L) hL hTL r

end IndepBlockProcesses

/-! ### Continuity of positive semidefinite matrix square root -/

section MatrixSqrtContinuity

/-- **Continuity of the positive semidefinite matrix square root**: if a family of real positive
semidefinite matrices `S a` converges along a filter `l` to `S₀`, then `CFC.sqrt (S a)` converges
along `l` to `CFC.sqrt S₀`. -/
theorem tendsto_cfc_sqrt_of_posSemidef {ι α : Type*} [Fintype ι]
    {l : Filter α} {S : α → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    (hS : ∀ᶠ a in l, (S a).PosSemidef) (hlim : Tendsto S l (𝓝 S₀)) :
    let _ := Classical.decEq ι
    Tendsto (fun a ↦ CFC.sqrt (S a)) l (𝓝 (CFC.sqrt S₀)) := by
  classical
  let R : ℝ := √(max ((∑ k : ι, S₀ k k) + 1) 0)
  let K : Set (Matrix ι ι ℝ) := {M | ∀ i j : ι, M i j ∈ Icc (-R) R}
  have hK_eq : K = univ.pi fun _ : ι ↦ univ.pi fun _ : ι ↦ Icc (-R) R := by
    ext M
    simp only [K, mem_ofPred_eq]
    exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i (mem_univ i) j (mem_univ j)⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdiag_tendsto : Tendsto (fun a ↦ ∑ k : ι, S a k k) l (𝓝 (∑ k : ι, S₀ k k)) := by
    have hcont_s (s : Finset ι) : Continuous (fun A : Matrix ι ι ℝ ↦ ∑ k ∈ s, A k k) := by
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : Matrix ι ι ℝ ↦ (0 : ℝ)))
      | @insert a s ha ih =>
        have h1 : Continuous (fun A : Matrix ι ι ℝ ↦ A a a) :=
          (continuous_apply a).comp (continuous_apply a)
        convert h1.add ih using 1
        ext A; simp [Finset.sum_insert ha]
    exact ((hcont_s Finset.univ).tendsto S₀).comp hlim
  have hmem : ∀ᶠ a in l, CFC.sqrt (S a) ∈ K := by
    filter_upwards [hS, hdiag_tendsto.eventually (gt_mem_nhds (lt_add_one _))] with a ha htr i j
    have hdiag_nn (l' : ι) : 0 ≤ S a l' l' := ha.diag_nonneg
    have hsq_le : (CFC.sqrt (S a) i j) ^ 2 ≤ ∑ l' : ι, S a l' l' := by
      calc (CFC.sqrt (S a) i j) ^ 2 = CFC.sqrt (S a) i j * CFC.sqrt (S a) i j := sq _
        _ ≤ ∑ k : ι, CFC.sqrt (S a) i k * CFC.sqrt (S a) i k :=
            Finset.single_le_sum (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        _ = (CFC.sqrt (S a) * (CFC.sqrt (S a))ᵀ) i i := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = S a i i := by rw [ha.sqrt_mul_transpose_sqrt]
        _ ≤ ∑ l' : ι, S a l' l' :=
            Finset.single_le_sum (fun l' _ ↦ hdiag_nn l') (Finset.mem_univ i)
    have habs : |CFC.sqrt (S a) i j| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hsq_le.trans (htr.le.trans (le_max_left _ _)))
    exact abs_le.mp habs
  refine hK_comp.tendsto_nhds_of_unique_mapClusterPt hmem fun M _ hM ↦ ?_
  have hM_psd : M.PosSemidef := isClosed_setOfPred_posSemidef.mem_of_mapClusterPt hM
    (Eventually.of_forall fun a ↦ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (S a)))
  have hsq_cluster : MapClusterPt (M * M) l (fun a ↦ CFC.sqrt (S a) * CFC.sqrt (S a)) := by
    have hcont : Continuous (fun X : Matrix ι ι ℝ ↦ X * X) :=
      continuous_mul.comp (continuous_id.prodMk continuous_id)
    have hc := ClusterPt.map (f := fun X : Matrix ι ι ℝ ↦ X * X) hM
      (hcont.continuousAt (x := M)) tendsto_map
    rwa [Filter.map_map] at hc
  have hsq_tendsto : Tendsto (fun a ↦ CFC.sqrt (S a) * CFC.sqrt (S a)) l (𝓝 S₀) :=
    hlim.congr' (hS.mono fun a ha ↦
      (CFC.sqrt_mul_sqrt_self (S a) (Matrix.nonneg_iff_posSemidef.mpr ha)).symm)
  have hM_sq : M * M = S₀ :=
    eq_of_nhds_neBot (hsq_cluster.neBot.mono (inf_le_inf_left _ hsq_tendsto))
  exact (CFC.sqrt_unique hM_sq (Matrix.nonneg_iff_posSemidef.mpr hM_psd)).symm
end MatrixSqrtContinuity
end
end ProbabilityTheory
