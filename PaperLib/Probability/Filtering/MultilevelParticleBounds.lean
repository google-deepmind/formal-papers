/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Filtering.MultilevelParticle

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Non-Asymptotic Mean-Square Error Bounds for Multilevel Particle Systems

Cérou–Del Moral–Guyader and Del Moral–Jasra–Law–Zhou non-asymptotic $L^2$ error bounds for the
variable-sample-size Feynman–Kac interacting particle systems defined in
`PaperLib.Probability.Filtering.MultilevelParticle`, covering orthogonal martingale variance
decomposition, discrete Grönwall normalizing-constant second-moment bounds, uniform mixing
root-mean-square error bounds, and exponential sharpness witnesses on `Bool` at unit sample size
under standard Lean axioms.

## Main declarations

* Orthogonal martingale $L^2$ variance bounds:
  `ProbabilityTheory.integral_sq_feynmanKacParticleUnnorm_sub_le_sum`,
  `ProbabilityTheory.integral_sq_feynmanKacParticleUnnorm_one_sub_le_sum`.
* Discrete Grönwall normalizing-constant and RMSE bounds:
  `ProbabilityTheory.integral_sq_feynmanKacParticleUnnorm_one_le`,
  `ProbabilityTheory.rmse_feynmanKacParticleUnnorm_le`.
* Uniform mixing specialization and unit-sample sharpness:
  `ProbabilityTheory.rmse_feynmanKacParticleUnnorm_le_of_uniformMixing`,
  `ProbabilityTheory.integral_sq_feynmanKacParticleUnnorm_bernoulli_eq`,
  `ProbabilityTheory.exists_regular_uniform_particle_rmse_bool`.

## References

* Rubén Aylwin, José Pinto, *A Multilevel Interacting Particle System Method for the estimation
  of Failure Probabilities*, arXiv:2608.27275 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

universe u

namespace ProbabilityTheory

/-! ### 1. Orthogonal martingale $L^2$ error decompositions -/

section OrthogonalMartingaleL2
variable {E : ℕ → Type u} [∀ t, MeasurableSpace (E t)]
  {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ} {N : ℕ → ℕ}

private lemma isProbabilityMeasure_fallback [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (t : ℕ) :
    IsProbabilityMeasure (feynmanKacCompKernel M 0 t ∘ₘ η₀) := by
  have := isMarkovKernel_feynmanKacCompKernel hM (Nat.zero_le t); infer_instance

private lemma isMarkovKernel_trajStep [IsProbabilityMeasure η₀] (hM : ∀ t, IsMarkovKernel (M t))
    (hG_meas : ∀ t, Measurable (G t)) (hG_nonneg : ∀ t x, 0 ≤ G t x) (L : ℕ) :
    IsMarkovKernel ((feynmanKacParticleStepKernel (M L) (G L)
      (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))).comap
      (fun ω : FeynmanKacParticleTraj E N L ↦ ω (Fin.last L))
      (measurable_pi_apply (Fin.last L))) := by
  have := hM L; have := isProbabilityMeasure_fallback (η₀ := η₀) hM (L + 1)
  have := isMarkovKernel_feynmanKacParticleStepKernel (M L) (hG_meas L) (hG_nonneg L)
    (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))
  infer_instance

private lemma integral_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : IsBoundedMeasurable Z) (c : ℝ) :
    ∫ ω, (Z ω - c) ^ 2 ∂μ = (∫ ω, (Z ω) ^ 2 ∂μ) - 2 * c * (∫ ω, Z ω ∂μ) + c ^ 2 := by
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ := (hZ.pow 2).integrable_finite
  have hZc : Integrable (fun ω ↦ 2 * c * Z ω) μ := (hZ.const_mul (2 * c)).integrable_finite
  have hZsub : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * c * Z ω) μ :=
    (hZ2.sub hZc).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hexp : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ ((Z ω) ^ 2 - 2 * c * Z ω) + c ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hZsub (integrable_const _), integral_sub hZ2 hZc,
    integral_const_mul, integral_const]
  simp [probReal_univ]

/-- Orthogonal martingale $L^2$ error bound for the unnormalized empirical Feynman–Kac flow. -/
theorem integral_sq_feynmanKacParticleUnnorm_sub_le_sum [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {ℓ : ℕ} (hN : ∀ p ≤ ℓ, 0 < N p)
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last ℓ) f -
        measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f) ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N ℓ ≤
      ∑ p ∈ Finset.range (ℓ + 1),
        (supNorm (feynmanKacBackwardPotentialOp M G p ℓ f)) ^ 2 / (N p : ℝ) *
          ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
            ∂feynmanKacParticleMeasure η₀ M G N p := by
  have hG_meas : ∀ t, Measurable (G t) := fun t ↦ (hG_bm t).measurable
  induction ℓ with
  | zero =>
    have hprob0 := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg 0
    rw [Finset.sum_range_one]
    simp_rw [feynmanKacParticleUnnorm_zero_one_eq (G := G) (hN 0 le_rfl)]
    rw [show (∫ _ : FeynmanKacParticleTraj E N 0, (1 : ℝ) ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N 0) = 1 by simp,
      mul_one, feynmanKacBackwardPotentialOp_self, feynmanKacUnnormFlow_zero,
      feynmanKacParticleMeasure_zero, integral_map_equiv]
    have hc : (fun x : Fin (N 0) → E 0 ↦
        (feynmanKacParticleUnnorm G (feynmanKacParticleZeroEquiv E N x) (Fin.last 0) f -
          measureEval η₀ f) ^ 2) = fun x ↦
        (measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure (E 0)) f -
          measureEval η₀ f) ^ 2 := by ext x; simp [Fin.last]
    rw [hc]; exact integral_sq_empiricalFiniteMeasure_sub_pi_le η₀ (hN 0 le_rfl) hf
  | succ L ih =>
    have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg L
    have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg (L + 1)
    have := hM L; have := isProbabilityMeasure_fallback (η₀ := η₀) hM (L + 1)
    have := isMarkovKernel_feynmanKacParticleStepOne (M L) (hG_meas L) (hG_nonneg L)
      (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L)
    let gL : E L → ℝ := feynmanKacBackwardPotentialOp M G L (L + 1) f
    have hgL := isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm L (L + 1) hf
    have hmean_eq : measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f =
        measureEval (feynmanKacUnnormFlow η₀ M G L) gL := by
      rw [← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg (L + 1) hf,
        ← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg L hgL,
        feynmanKacBackwardPotentialOp_comp (Nat.zero_le L) (Nat.le_succ L)]
    have hint_sq : Integrable (fun ω ↦ (feynmanKacParticleUnnorm G ω (Fin.last (L + 1)) f -
        measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f) ^ 2)
        (feynmanKacParticleMeasure η₀ M G N (L + 1)) :=
      (((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
        (Fin.last (L + 1)) hf).sub
        (isBoundedMeasurable_const (measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f))).pow
        2).integrable_finite
    rw [integral_feynmanKacParticleMeasure_succ hM hG_meas hG_nonneg L hint_sq]
    have hinner : ∀ ω : FeynmanKacParticleTraj E N L,
        (∫ xNext, (feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext))
            (Fin.last (L + 1)) f - measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f) ^ 2
          ∂feynmanKacParticleStepKernel (M L) (G L)
            (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1)) (ω (Fin.last L))) ≤
        (feynmanKacParticleUnnorm G ω (Fin.last L) gL -
            measureEval (feynmanKacUnnormFlow η₀ M G L) gL) ^ 2 +
          (supNorm f) ^ 2 / (N (L + 1) : ℝ) *
            (feynmanKacParticleUnnorm G ω (Fin.last L) (G L)) ^ 2 := fun ω ↦ by
      let ν1 := feynmanKacParticleStepOne (M L) (G L)
        (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (ω (Fin.last L))
      have : IsProbabilityMeasure ν1 := inferInstance
      let W := feynmanKacParticleUnnorm G ω (Fin.last L) (G L)
      let B := feynmanKacParticleUnnorm G ω (Fin.last L) gL -
        measureEval (feynmanKacUnnormFlow η₀ M G L) gL
      have hstepW : W * measureEval ν1 f = feynmanKacParticleUnnorm G ω (Fin.last L) gL :=
        feynmanKacParticleUnnorm_stepOne_mul_eval_eq hM hG_bm hG_nonneg
          (hN L (Nat.le_succ L)) _ ω hf
      rw [feynmanKacParticleStepKernel_apply (M L) (hG_meas L) (hG_nonneg L)]
      let D : (Fin (N (L + 1)) → E (L + 1)) → ℝ := fun xNext ↦
        measureEval (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) f -
          measureEval ν1 f
      have hD_bm : IsBoundedMeasurable D := by
        rcases hf.exists_abs_le with ⟨C, hC⟩
        have heq : D = fun xNext ↦ ((N (L + 1) : ℝ)⁻¹ * ∑ i : Fin (N (L + 1)), f (xNext i)) -
            measureEval ν1 f := funext fun xNext ↦ by
          dsimp only [D]; rw [measureEval_empiricalFiniteMeasure hf.measurable]
        rw [heq]; exact ((IsBoundedMeasurable.finset_sum _ fun i _ ↦
          ⟨hf.measurable.comp (measurable_pi_apply i), C, fun xNext ↦ hC (xNext i)⟩).const_mul
          _).sub (isBoundedMeasurable_const _)
      have hD_zero : ∫ xNext, D xNext ∂Measure.pi (fun _ : Fin (N (L + 1)) ↦ ν1) = 0 := by
        have hEmp_int : Integrable (fun xNext : Fin (N (L + 1)) → E (L + 1) ↦
            measureEval (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) f)
            (Measure.pi fun _ : Fin (N (L + 1)) ↦ ν1) :=
          ((hD_bm.add (isBoundedMeasurable_const (measureEval ν1 f))).integrable_finite).congr
            (Filter.Eventually.of_forall fun xNext ↦ by simp [D])
        dsimp only [D]
        rw [integral_sub hEmp_int (integrable_const _),
          integral_empiricalFiniteMeasure_pi ν1 (hN (L + 1) le_rfl) hf, integral_const]
        simp
      have hexp : (fun xNext : Fin (N (L + 1)) → E (L + 1) ↦
          (feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext))
            (Fin.last (L + 1)) f - measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f) ^ 2) =
          fun xNext ↦ (B ^ 2 + (2 * W * B) * D xNext) + W ^ 2 * (D xNext) ^ 2 :=
        funext fun xNext ↦ by
          rw [feynmanKacParticleUnnorm_snoc, hmean_eq]
          dsimp only [W, B, D, ν1] at hstepW ⊢
          rw [← hstepW]; ring
      have h1 : Integrable (fun xNext ↦ B ^ 2 + (2 * W * B) * D xNext)
          (Measure.pi (fun _ : Fin (N (L + 1)) ↦ ν1)) :=
        (isBoundedMeasurable_const (B ^ 2)).add (hD_bm.const_mul (2 * W * B)) |>.integrable_finite
      have h2 : Integrable (fun xNext ↦ W ^ 2 * (D xNext) ^ 2)
          (Measure.pi (fun _ : Fin (N (L + 1)) ↦ ν1)) :=
        ((hD_bm.pow 2).const_mul (W ^ 2)).integrable_finite
      rw [hexp, integral_add h1 h2,
        integral_add (integrable_const _) (hD_bm.const_mul (2 * W * B)).integrable_finite,
        integral_const, integral_const_mul, hD_zero, mul_zero, add_zero, integral_const_mul]
      simp only [probReal_univ, one_smul]
      have hbound : W ^ 2 * ∫ xNext, (D xNext) ^ 2 ∂Measure.pi (fun _ : Fin (N (L + 1)) ↦ ν1) ≤
          (supNorm f) ^ 2 / (N (L + 1) : ℝ) * W ^ 2 := by
        dsimp only [D]
        rw [mul_comm ((supNorm f) ^ 2 / (N (L + 1) : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (integral_sq_empiricalFiniteMeasure_sub_pi_le ν1 (hN (L + 1) le_rfl) hf) (sq_nonneg W)
      exact add_le_add le_rfl hbound
    have hint1 : Integrable (fun ω ↦ (feynmanKacParticleUnnorm G ω (Fin.last L) gL -
        measureEval (feynmanKacUnnormFlow η₀ M G L) gL) ^ 2)
        (feynmanKacParticleMeasure η₀ M G N L) :=
      (((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm (Fin.last L)
        hgL).sub (isBoundedMeasurable_const
        (measureEval (feynmanKacUnnormFlow η₀ M G L) gL))).pow 2).integrable_finite
    have hint2 : Integrable (fun ω ↦ (supNorm f) ^ 2 / (N (L + 1) : ℝ) *
        (feynmanKacParticleUnnorm G ω (Fin.last L) (G L)) ^ 2)
        (feynmanKacParticleMeasure η₀ M G N L) :=
      (((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm (Fin.last L)
        (hG_bm L)).pow 2).const_mul ((supNorm f) ^ 2 / (N (L + 1) : ℝ))).integrable_finite
    have hint12 : Integrable (fun ω ↦ (feynmanKacParticleUnnorm G ω (Fin.last L) gL -
        measureEval (feynmanKacUnnormFlow η₀ M G L) gL) ^ 2 +
        (supNorm f) ^ 2 / (N (L + 1) : ℝ) *
          (feynmanKacParticleUnnorm G ω (Fin.last L) (G L)) ^ 2)
        (feynmanKacParticleMeasure η₀ M G N L) := hint1.add hint2
    have hintL : Integrable (fun ω ↦ ∫ xNext,
        (feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext))
          (Fin.last (L + 1)) f - measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f) ^ 2
        ∂feynmanKacParticleStepKernel (M L) (G L)
          (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1)) (ω (Fin.last L)))
        (feynmanKacParticleMeasure η₀ M G N L) := by
      let κStep := (feynmanKacParticleStepKernel (M L) (G L)
        (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))).comap
        (fun ω : FeynmanKacParticleTraj E N L ↦ ω (Fin.last L)) (measurable_pi_apply (Fin.last L))
      have := isMarkovKernel_trajStep (η₀ := η₀) (N := N) hM hG_meas hG_nonneg L
      have hF' : Integrable (fun q ↦
          (feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L q) (Fin.last (L + 1)) f -
            measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) f) ^ 2)
          (feynmanKacParticleMeasure η₀ M G N L ⊗ₘ κStep) := by
        rw [Measure.compProd_eq_comp_prod]
        rw [feynmanKacParticleMeasure_succ] at hint_sq
        exact (integrable_map_equiv (feynmanKacParticleSnocEquiv E N L) _).mp hint_sq
      simpa [κStep, Kernel.comap_apply] using hF'.integral_compProd
    refine (integral_mono hintL hint12 hinner).trans ?_
    rw [integral_add hint1 hint2, integral_const_mul, Finset.sum_range_succ]
    refine add_le_add ((ih (fun p hp ↦ hN p (Nat.le_succ_of_le hp)) hgL).trans
      (Finset.sum_le_sum fun p hp ↦ ?_)) ?_
    · rw [← feynmanKacBackwardPotentialOp_comp (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
        (Nat.le_succ L)]
    · rw [feynmanKacBackwardPotentialOp_self]
      have hintZ1 : Integrable (fun ω' ↦
          (feynmanKacParticleUnnorm G ω' (Fin.last (L + 1)) (fun _ ↦ 1)) ^ 2)
          (feynmanKacParticleMeasure η₀ M G N (L + 1)) :=
        ((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
          (Fin.last (L + 1)) (isBoundedMeasurable_const 1)).pow 2).integrable_finite
      have hZ1 : ∫ ω', (feynmanKacParticleUnnorm G ω' (Fin.last (L + 1)) (fun _ ↦ 1)) ^ 2
          ∂feynmanKacParticleMeasure η₀ M G N (L + 1) =
          ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last L) (G L)) ^ 2
            ∂feynmanKacParticleMeasure η₀ M G N L := by
        rw [integral_feynmanKacParticleMeasure_succ hM hG_meas hG_nonneg L hintZ1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp_rw [feynmanKacParticleUnnorm_snoc_one (G := G) (hN (L + 1) le_rfl)]
        have := isMarkovKernel_feynmanKacParticleStepKernel (M L) (hG_meas L) (hG_nonneg L)
          (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))
        simp
      rw [hZ1]

/-- Truncated orthogonal martingale $L^2$ bound for the normalizing constant $f = \mathbf{1}$,
summing over $p \in \{0, \dots, \ell - 1\}$. -/
theorem integral_sq_feynmanKacParticleUnnorm_one_sub_le_sum [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {ℓ : ℕ} (hN : ∀ p ≤ ℓ, 0 < N p) :
    ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last ℓ) (fun _ ↦ 1) -
        measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1)) ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N ℓ ≤
      ∑ p ∈ Finset.range ℓ,
        (supNorm (feynmanKacBackwardPotentialOp M G p ℓ (fun _ ↦ 1))) ^ 2 / (N p : ℝ) *
          ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
            ∂feynmanKacParticleMeasure η₀ M G N p := by
  have hG_meas : ∀ t, Measurable (G t) := fun t ↦ (hG_bm t).measurable
  cases ℓ with
  | zero =>
    simp_rw [feynmanKacParticleUnnorm_zero_one_eq (G := G) (hN 0 le_rfl)]
    simp only [feynmanKacUnnormFlow_zero, measureEval_const, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, Finset.range_zero,
      Finset.sum_empty, le_rfl]
  | succ L =>
    have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg (L + 1)
    let gL : E L → ℝ := feynmanKacBackwardPotentialOp M G L (L + 1) (fun _ ↦ 1)
    have hgL := isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm L (L + 1)
      (isBoundedMeasurable_const 1)
    have hG_eq_gL : G L = gL := funext fun x ↦ by
      have := hM L
      rw [show gL x = feynmanKacBackwardPotentialOp M G L (L + 1) (fun _ ↦ 1) x from rfl,
        feynmanKacBackwardPotentialOp_of_lt M G (Nat.lt_succ_self L)]
      dsimp only; rw [feynmanKacBackwardPotentialOp_self, kernelMarkovOp_apply]; simp
    have hmean_eq : measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) (fun _ ↦ 1) =
        measureEval (feynmanKacUnnormFlow η₀ M G L) (G L) := by
      rw [hG_eq_gL, ← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg (L + 1)
          (isBoundedMeasurable_const 1),
        ← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg L hgL,
        feynmanKacBackwardPotentialOp_comp (Nat.zero_le L) (Nat.le_succ L)]
    have hint_sq : Integrable (fun ω ↦ (feynmanKacParticleUnnorm G ω (Fin.last (L + 1))
        (fun _ ↦ 1) - measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) (fun _ ↦ 1)) ^ 2)
        (feynmanKacParticleMeasure η₀ M G N (L + 1)) :=
      (((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
        (Fin.last (L + 1)) (isBoundedMeasurable_const 1)).sub
        (isBoundedMeasurable_const
          (measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) (fun _ ↦ 1)))).pow
        2).integrable_finite
    rw [integral_feynmanKacParticleMeasure_succ hM hG_meas hG_nonneg L hint_sq]
    have hcollapse : ∀ ω : FeynmanKacParticleTraj E N L,
        (∫ xNext, (feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext))
            (Fin.last (L + 1)) (fun _ ↦ 1) -
            measureEval (feynmanKacUnnormFlow η₀ M G (L + 1)) (fun _ ↦ 1)) ^ 2
          ∂feynmanKacParticleStepKernel (M L) (G L)
            (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1)) (ω (Fin.last L))) =
        (feynmanKacParticleUnnorm G ω (Fin.last L) (G L) -
          measureEval (feynmanKacUnnormFlow η₀ M G L) (G L)) ^ 2 := fun ω ↦ by
      simp_rw [feynmanKacParticleUnnorm_snoc_one (G := G) (hN (L + 1) le_rfl), hmean_eq]
      have := hM L; have := isProbabilityMeasure_fallback (η₀ := η₀) hM (L + 1)
      have := isMarkovKernel_feynmanKacParticleStepKernel (M L) (hG_meas L) (hG_nonneg L)
        (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))
      simp
    simp_rw [hcollapse, hG_eq_gL]
    refine (integral_sq_feynmanKacParticleUnnorm_sub_le_sum hM hG_bm hG_nonneg
      (fun p hp ↦ hN p (Nat.le_succ_of_le hp)) hgL).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    rw [← feynmanKacBackwardPotentialOp_comp (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
      (Nat.le_succ L)]

end OrthogonalMartingaleL2

/-! ### 2. Discrete Grönwall $L^2$ / RMSE bounds, uniform mixing corollary, and `Bool` witnesses -/

section GronwallAndSharpness

private lemma one_add_sum_mul_exp_le_exp (a : ℕ → ℝ) (m : ℕ) :
    1 + ∑ p ∈ Finset.range m, a p * Real.exp (∑ j ∈ Finset.range p, a j) ≤
      Real.exp (∑ p ∈ Finset.range m, a p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ m, ← add_assoc]
    calc (1 + ∑ p ∈ Finset.range m, a p * Real.exp (∑ j ∈ Finset.range p, a j)) +
          a m * Real.exp (∑ j ∈ Finset.range m, a j)
      _ ≤ (a m + 1) * Real.exp (∑ p ∈ Finset.range m, a p) := by
        linarith [ih]
      _ ≤ Real.exp (a m) * Real.exp (∑ p ∈ Finset.range m, a p) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a m)) (Real.exp_nonneg _)
      _ = Real.exp ((∑ p ∈ Finset.range m, a p) + a m) := by rw [← Real.exp_add, add_comm]

section GeneralGronwall
variable {E : ℕ → Type u} [∀ t, MeasurableSpace (E t)]
  {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ} {N : ℕ → ℕ}

/-- Discrete Grönwall second-moment bound on the empirical normalizing constant
$\gamma_\ell^N(\mathbf{1})$. -/
theorem integral_sq_feynmanKacParticleUnnorm_one_le [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {ℓ : ℕ} (hN : ∀ p ≤ ℓ, 0 < N p) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hpot_bound : ∀ p m : ℕ, p < m → m ≤ ℓ →
      measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1) *
        supNorm (feynmanKacBackwardPotentialOp M G p m (fun _ ↦ 1)) ≤
      κ * measureEval (feynmanKacUnnormFlow η₀ M G m) (fun _ ↦ 1)) :
    ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last ℓ) (fun _ ↦ 1)) ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N ℓ ≤
      (measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1)) ^ 2 *
        Real.exp (κ ^ 2 * ∑ p ∈ Finset.range ℓ, (N p : ℝ)⁻¹) := by
  have _ := hκ0
  suffices hmain : ∀ m ≤ ℓ,
      ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last m) (fun _ ↦ 1)) ^ 2
        ∂feynmanKacParticleMeasure η₀ M G N m ≤
      (measureEval (feynmanKacUnnormFlow η₀ M G m) (fun _ ↦ 1)) ^ 2 *
        Real.exp (κ ^ 2 * ∑ p ∈ Finset.range m, (N p : ℝ)⁻¹) from hmain ℓ le_rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmℓ
    have hG_meas : ∀ t, Measurable (G t) := fun t ↦ (hG_bm t).measurable
    have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg m
    let Zm := measureEval (feynmanKacUnnormFlow η₀ M G m) (fun _ ↦ 1)
    have hunb : ∫ ω, feynmanKacParticleUnnorm G ω (Fin.last m) (fun _ ↦ 1)
        ∂feynmanKacParticleMeasure η₀ M G N m = Zm :=
      integral_feynmanKacParticleUnnorm_eq (η₀ := η₀) (N := N) hM hG_bm hG_nonneg
        (fun p hp ↦ hN p (hp.trans hmℓ)) (isBoundedMeasurable_const (1 : ℝ))
    have hZ_bm := isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
      (Fin.last m) (isBoundedMeasurable_const (1 : ℝ))
    have hvar_id : ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last m) (fun _ ↦ 1)) ^ 2
        ∂feynmanKacParticleMeasure η₀ M G N m =
        Zm ^ 2 + ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last m) (fun _ ↦ 1) - Zm) ^ 2
          ∂feynmanKacParticleMeasure η₀ M G N m := by
      have hid := integral_sub_const_sq (feynmanKacParticleMeasure η₀ M G N m) hZ_bm Zm
      rw [hunb] at hid; change _ = Zm ^ 2 + _; linarith
    rw [hvar_id]
    refine (add_le_add le_rfl (integral_sq_feynmanKacParticleUnnorm_one_sub_le_sum (η₀ := η₀)
      (N := N) hM hG_bm hG_nonneg fun p hp ↦ hN p (hp.trans hmℓ))).trans ?_
    have hterm : ∀ p ∈ Finset.range m,
        (supNorm (feynmanKacBackwardPotentialOp M G p m (fun _ ↦ 1))) ^ 2 / (N p : ℝ) *
          (∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
            ∂feynmanKacParticleMeasure η₀ M G N p) ≤
        Zm ^ 2 * ((κ ^ 2 * (N p : ℝ)⁻¹) *
          Real.exp (∑ j ∈ Finset.range p, κ ^ 2 * (N j : ℝ)⁻¹)) := fun p hp ↦ by
      have hpm : p < m := Finset.mem_range.mp hp
      have hNp : (0 : ℝ) < N p := Nat.cast_pos.mpr (hN p (hpm.le.trans hmℓ))
      let Zp := measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1)
      let Qpm := supNorm (feynmanKacBackwardPotentialOp M G p m (fun _ ↦ 1))
      let Ep := Real.exp (∑ j ∈ Finset.range p, κ ^ 2 * (N j : ℝ)⁻¹)
      have hih : ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
          ∂feynmanKacParticleMeasure η₀ M G N p ≤ Zp ^ 2 * Ep := by
        simpa [Zp, Ep, Finset.mul_sum] using ih p hpm (hpm.le.trans hmℓ)
      have hpot_sq : (Zp * Qpm) ^ 2 ≤ (κ * Zm) ^ 2 := pow_le_pow_left₀
        (mul_nonneg (measureEval_feynmanKacUnnormFlow_one_nonneg hM hG_bm hG_nonneg p)
          (supNorm_nonneg _))
        (hpot_bound p m hpm hmℓ) 2
      calc Qpm ^ 2 / (N p : ℝ) * ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
            ∂feynmanKacParticleMeasure η₀ M G N p
        _ ≤ Qpm ^ 2 / (N p : ℝ) * (Zp ^ 2 * Ep) :=
          mul_le_mul_of_nonneg_left hih (div_nonneg (sq_nonneg _) hNp.le)
        _ = (Zp * Qpm) ^ 2 * ((N p : ℝ)⁻¹ * Ep) := by ring
        _ ≤ (κ * Zm) ^ 2 * ((N p : ℝ)⁻¹ * Ep) :=
          mul_le_mul_of_nonneg_right hpot_sq
            (mul_nonneg (inv_nonneg.mpr hNp.le) (Real.exp_nonneg _))
        _ = Zm ^ 2 * ((κ ^ 2 * (N p : ℝ)⁻¹) * Ep) := by ring
    refine (add_le_add le_rfl (Finset.sum_le_sum hterm)).trans ?_
    rw [← Finset.mul_sum, show Zm ^ 2 + Zm ^ 2 * ∑ p ∈ Finset.range m,
      (κ ^ 2 * (N p : ℝ)⁻¹) * Real.exp (∑ j ∈ Finset.range p, κ ^ 2 * (N j : ℝ)⁻¹) =
      Zm ^ 2 * (1 + ∑ p ∈ Finset.range m,
        (κ ^ 2 * (N p : ℝ)⁻¹) * Real.exp (∑ j ∈ Finset.range p, κ ^ 2 * (N j : ℝ)⁻¹)) by ring,
      Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (one_add_sum_mul_exp_le_exp _ m) (sq_nonneg Zm)

/-- Non-asymptotic $L^2$ / RMSE bound for variable-sample-size unnormalized Feynman–Kac particle
estimators under nonincreasing sample sizes and $\ell \le C_N N_\ell$. -/
theorem rmse_feynmanKacParticleUnnorm_le [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {ℓ : ℕ} (hN : ∀ p ≤ ℓ, 0 < N p)
    (hN_mono : ∀ p q : ℕ, p ≤ q → q ≤ ℓ → N q ≤ N p)
    {κ CN : ℝ} (hκ0 : 0 ≤ κ) (hCN0 : 0 ≤ CN) (hℓN : (ℓ : ℝ) ≤ CN * (N ℓ : ℝ))
    (hpot_bound : ∀ p m : ℕ, p < m → m ≤ ℓ →
      measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1) *
        supNorm (feynmanKacBackwardPotentialOp M G p m (fun _ ↦ 1)) ≤
      κ * measureEval (feynmanKacUnnormFlow η₀ M G m) (fun _ ↦ 1))
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    (∫ ω, |feynmanKacParticleUnnorm G ω (Fin.last ℓ) f -
        measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f| ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N ℓ) ^ ((1 : ℝ) / 2) ≤
      max κ 1 * Real.exp (κ ^ 2 * CN / 2) * (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
        ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1) * supNorm f := by
  have _ := hCN0
  let Zℓ := measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1)
  have hZℓ0 : 0 ≤ Zℓ := measureEval_feynmanKacUnnormFlow_one_nonneg hM hG_bm hG_nonneg ℓ
  have hNℓ : (0 : ℝ) < N ℓ := Nat.cast_pos.mpr (hN ℓ le_rfl)
  let R := max κ 1 * Real.exp (κ ^ 2 * CN / 2) * (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
    ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * Zℓ * supNorm f
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (zero_le_one.trans (le_max_right κ 1)) (Real.exp_nonneg _)) (Real.rpow_nonneg hNℓ.le _))
    (Real.rpow_nonneg (by positivity) _)) hZℓ0) (supNorm_nonneg f)
  simp_rw [sq_abs]
  suffices hsq : ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last ℓ) f -
      measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f) ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N ℓ ≤ R ^ 2 by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsq (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0, show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by
      norm_num, Real.rpow_one]
  have hterm : ∀ p ∈ Finset.range (ℓ + 1),
      (supNorm (feynmanKacBackwardPotentialOp M G p ℓ f)) ^ 2 / (N p : ℝ) *
        (∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
          ∂feynmanKacParticleMeasure η₀ M G N p) ≤
      (max κ 1) ^ 2 * Real.exp (κ ^ 2 * CN) * (N ℓ : ℝ)⁻¹ * Zℓ ^ 2 * (supNorm f) ^ 2 := by
    intro p hp
    have hpℓ : p ≤ ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    have hNp : (0 : ℝ) < N p := Nat.cast_pos.mpr (hN p hpℓ)
    let Zp := measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1)
    let Qp1 := supNorm (feynmanKacBackwardPotentialOp M G p ℓ (fun _ ↦ 1))
    have hQ_sq : (supNorm (feynmanKacBackwardPotentialOp M G p ℓ f)) ^ 2 ≤
        (supNorm f) ^ 2 * Qp1 ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (supNorm_nonneg _)
        (supNorm_feynmanKacBackwardPotentialOp_le hM hG_bm hG_nonneg p ℓ hf) 2
    have hsum_inv : ∑ j ∈ Finset.range p, (N j : ℝ)⁻¹ ≤ CN := by
      calc ∑ j ∈ Finset.range p, (N j : ℝ)⁻¹
        _ ≤ ∑ _ ∈ Finset.range p, (N ℓ : ℝ)⁻¹ := Finset.sum_le_sum fun j hj ↦
          inv_anti₀ hNℓ (Nat.cast_le.mpr
            (hN_mono j ℓ ((Finset.mem_range.mp hj).le.trans hpℓ) le_rfl))
        _ = (p : ℝ) * (N ℓ : ℝ)⁻¹ := by simp
        _ ≤ (CN * (N ℓ : ℝ)) * (N ℓ : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hpℓ).trans hℓN) (inv_nonneg.mpr hNℓ.le)
        _ = CN := by field_simp [hNℓ.ne']
    have hMp : ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
        ∂feynmanKacParticleMeasure η₀ M G N p ≤ Zp ^ 2 * Real.exp (κ ^ 2 * CN) :=
      (integral_sq_feynmanKacParticleUnnorm_one_le (η₀ := η₀) (N := N) hM hG_bm hG_nonneg
        (fun j hj ↦ hN j (hj.trans hpℓ)) hκ0 fun j m hjm hmp ↦
          hpot_bound j m hjm (hmp.trans hpℓ)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg κ))) (sq_nonneg Zp))
    have hZQ : Zp * Qp1 ≤ max κ 1 * Zℓ := by
      rcases hpℓ.eq_or_lt with rfl | hlt
      · have hs1 : Qp1 ≤ 1 := by
          dsimp only [Qp1]; rw [feynmanKacBackwardPotentialOp_self]
          exact supNorm_le_of_nonneg zero_le_one fun _ ↦ by simp
        exact (mul_le_mul_of_nonneg_left hs1 hZℓ0).trans
          ((mul_one Zℓ).trans_le ((one_mul Zℓ).symm.trans_le
            (mul_le_mul_of_nonneg_right (le_max_right κ 1) hZℓ0)))
      · exact (hpot_bound p ℓ hlt le_rfl).trans (mul_le_mul_of_nonneg_right (le_max_left κ 1) hZℓ0)
    have hZQ_sq : (Zp * Qp1) ^ 2 ≤ (max κ 1 * Zℓ) ^ 2 := pow_le_pow_left₀
      (mul_nonneg (measureEval_feynmanKacUnnormFlow_one_nonneg hM hG_bm hG_nonneg p)
        (supNorm_nonneg _)) hZQ 2
    have h1 : (supNorm (feynmanKacBackwardPotentialOp M G p ℓ f)) ^ 2 * (N p : ℝ)⁻¹ ≤
        (supNorm f) ^ 2 * Qp1 ^ 2 * (N ℓ : ℝ)⁻¹ :=
      mul_le_mul hQ_sq (inv_anti₀ hNℓ (Nat.cast_le.mpr (hN_mono p ℓ hpℓ le_rfl)))
        (inv_nonneg.mpr hNp.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    calc (supNorm (feynmanKacBackwardPotentialOp M G p ℓ f)) ^ 2 / (N p : ℝ) *
          ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last p) (fun _ ↦ 1)) ^ 2
            ∂feynmanKacParticleMeasure η₀ M G N p
      _ ≤ ((supNorm f) ^ 2 * Qp1 ^ 2 * (N ℓ : ℝ)⁻¹) * (Zp ^ 2 * Real.exp (κ ^ 2 * CN)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul h1 hMp (integral_nonneg fun _ ↦ sq_nonneg _)
          (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr hNℓ.le))
      _ = (Zp * Qp1) ^ 2 * (Real.exp (κ ^ 2 * CN) * (N ℓ : ℝ)⁻¹ * (supNorm f) ^ 2) := by ring
      _ ≤ (max κ 1 * Zℓ) ^ 2 * (Real.exp (κ ^ 2 * CN) * (N ℓ : ℝ)⁻¹ * (supNorm f) ^ 2) :=
        mul_le_mul_of_nonneg_right hZQ_sq
          (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hNℓ.le)) (sq_nonneg _))
      _ = (max κ 1) ^ 2 * Real.exp (κ ^ 2 * CN) * (N ℓ : ℝ)⁻¹ * Zℓ ^ 2 * (supNorm f) ^ 2 := by ring
  have hsum := (integral_sq_feynmanKacParticleUnnorm_sub_le_sum hM hG_bm hG_nonneg hN hf).trans
    (Finset.sum_le_sum hterm)
  have hR_sq : R ^ 2 = ((ℓ : ℝ) + 1) *
      ((max κ 1) ^ 2 * Real.exp (κ ^ 2 * CN) * (N ℓ : ℝ)⁻¹ * Zℓ ^ 2 * (supNorm f) ^ 2) := by
    dsimp only [R]
    have hexp2 : (Real.exp (κ ^ 2 * CN / 2)) ^ 2 = Real.exp (κ ^ 2 * CN) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hN2 : ((N ℓ : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (N ℓ : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNℓ.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hℓ2 : (((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 2 = (ℓ : ℝ) + 1 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    calc (max κ 1 * Real.exp (κ ^ 2 * CN / 2) * (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
          ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * Zℓ * supNorm f) ^ 2
      _ = (max κ 1) ^ 2 * (Real.exp (κ ^ 2 * CN / 2)) ^ 2 *
          ((N ℓ : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 2 *
          Zℓ ^ 2 * (supNorm f) ^ 2 := by ring
      _ = ((ℓ : ℝ) + 1) *
          ((max κ 1) ^ 2 * Real.exp (κ ^ 2 * CN) * (N ℓ : ℝ)⁻¹ * Zℓ ^ 2 * (supNorm f) ^ 2) := by
        rw [hexp2, hN2, hℓ2]; ring
  rw [hR_sq]; simpa [Nat.cast_add, Nat.cast_one] using hsum

/-- Uniform-mixing specialization of the non-asymptotic $L^2$ / RMSE particle bound with
$\kappa = \varepsilon^{-1} \delta^{-m}$. -/
theorem rmse_feynmanKacParticleUnnorm_le_of_uniformMixing (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {ℓ : ℕ} (hN : ∀ p ≤ ℓ, 0 < N p) (hN_mono : ∀ p q : ℕ, p ≤ q → q ≤ ℓ → N q ≤ N p)
    {CN : ℝ} (hCN0 : 0 ≤ CN) (hℓN : (ℓ : ℝ) ≤ CN * (N ℓ : ℝ))
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    (∫ ω, |feynmanKacParticleUnnorm G ω (Fin.last ℓ) f -
        measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f| ^ 2
      ∂feynmanKacParticleMeasure η₀ M G N ℓ) ^ ((1 : ℝ) / 2) ≤
      (ε⁻¹ * δ⁻¹ ^ m) * Real.exp ((ε⁻¹ * δ⁻¹ ^ m) ^ 2 * CN / 2) *
        (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1) * supNorm f := by
  have := hreg.1
  have hG_nonneg : ∀ t x, 0 ≤ G t x := fun t x ↦ (hreg.2.2.2 t x).le
  have hκ1 : 1 ≤ ε⁻¹ * δ⁻¹ ^ m := by
    rw [show ε⁻¹ * δ⁻¹ ^ m = (ε * δ ^ m)⁻¹ by rw [mul_inv, inv_pow]]
    exact (one_le_inv₀ (mul_pos hmix.2.1 (pow_pos hpot.1 m))).mpr
      ((mul_le_mul hmix.2.2.1 (pow_le_one₀ hpot.1.le hpot.2.1) (pow_nonneg hpot.1.le m)
        zero_le_one).trans_eq (one_mul 1))
  have hpot_bound : ∀ p k : ℕ, p < k → k ≤ ℓ →
      measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1) *
        supNorm (feynmanKacBackwardPotentialOp M G p k (fun _ ↦ 1)) ≤
      (ε⁻¹ * δ⁻¹ ^ m) * measureEval (feynmanKacUnnormFlow η₀ M G k) (fun _ ↦ 1) := by
    intro p k hpk _
    rw [feynmanKacBackwardPotentialOp_one_eq_compPotential hreg hpk.le]
    have : IsProbabilityMeasure (feynmanKacFlow η₀ M G p) := by
      rw [feynmanKacFlow_eq_semigroup η₀ M G (Nat.zero_le p)]
      exact isProbabilityMeasure_feynmanKacSemigroup hreg (Nat.zero_le p) η₀
    have hsup := (div_le_iff₀ (measureEval_feynmanKacCompPotential_pos hreg hpk.le
      (feynmanKacFlow η₀ M G p))).mp
      (supNorm_feynmanKacCompPotential_div_measureEval_le hreg hmix hpot hpk.le
        (feynmanKacFlow η₀ M G p))
    have hpos_p := feynmanKacUnnormFlow_univ_pos hreg p
    have hreal : (feynmanKacUnnormFlow η₀ M G p).real Set.univ =
        measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1) := by simp [measureEval_apply]
    have hZk : measureEval (feynmanKacUnnormFlow η₀ M G k) (fun _ ↦ 1) =
        measureEval (feynmanKacUnnormFlow η₀ M G p) (fun _ ↦ 1) *
          measureEval (feynmanKacFlow η₀ M G p) (feynmanKacCompPotential M G p k) := by
      rw [measureEval_feynmanKacFlow_eq_unnorm_div hreg p, hreal,
        mul_div_cancel₀ _ (hreal ▸ hpos_p).ne',
        ← feynmanKacBackwardPotentialOp_one_eq_compPotential hreg hpk.le,
        ← measureEval_feynmanKacBackwardPotentialOp_zero hreg.2.1 hreg.2.2.1 hG_nonneg p
          (isBoundedMeasurable_feynmanKacBackwardPotentialOp hreg.2.1 hreg.2.2.1 p k
            (isBoundedMeasurable_const 1)),
        ← feynmanKacBackwardPotentialOp_comp (Nat.zero_le p) hpk.le,
        measureEval_feynmanKacBackwardPotentialOp_zero hreg.2.1 hreg.2.2.1 hG_nonneg k
          (isBoundedMeasurable_const 1)]
    rw [hZk, ← mul_assoc, mul_comm (ε⁻¹ * δ⁻¹ ^ m)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsup
      (measureEval_feynmanKacUnnormFlow_one_nonneg hreg.2.1 hreg.2.2.1 hG_nonneg p)
  have hrmse := rmse_feynmanKacParticleUnnorm_le (η₀ := η₀) (N := N) hreg.2.1 hreg.2.2.1
    hG_nonneg hN hN_mono (zero_le_one.trans hκ1) hCN0 hℓN hpot_bound hf
  rwa [max_eq_left hκ1] at hrmse

end GeneralGronwall

private lemma isBoundedMeasurable_bool_fn (f : Bool → ℝ) : IsBoundedMeasurable f :=
  ⟨measurable_of_finite f, max |f true| |f false|, fun b ↦ by
    cases b <;> [exact le_max_right _ _; exact le_max_left _ _]⟩

/-- Exact exponential variance growth $2^\ell - 1$ of $\gamma_\ell^N(\mathbf{1})$ on `Bool` at unit
sample size $N \equiv 1$ with potential $G(\mathrm{true}) = 2$, $G(\mathrm{false}) = 0$, proving
sharpness of the sample-size condition $\ell \le C_N N_\ell$. -/
theorem integral_sq_feynmanKacParticleUnnorm_bernoulli_eq (ℓ : ℕ) :
    let η₀ : Measure Bool :=
      ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
    let M : ∀ _ : ℕ, Kernel Bool Bool := fun _ ↦ Kernel.const Bool η₀
    let G : ∀ _ : ℕ, Bool → ℝ := fun _ b ↦ if b then 2 else 0
    let N : ℕ → ℕ := fun _ ↦ 1
    measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1) = 1 ∧
      ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last ℓ) (fun _ ↦ 1) -
          measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1)) ^ 2
        ∂feynmanKacParticleMeasure η₀ M G N ℓ = (2 : ℝ) ^ ℓ - 1 := by
  intro η₀ M G N
  have hprob : IsProbabilityMeasure η₀ := ⟨by
    simp only [η₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hM : ∀ t, IsMarkovKernel (M t) := fun _ ↦ inferInstance
  have hG_bm : ∀ t, IsBoundedMeasurable (G t) := fun t ↦ isBoundedMeasurable_bool_fn (G t)
  have hG_nonneg : ∀ t b, 0 ≤ G t b := fun _ b ↦ by cases b <;> norm_num [G]
  have hG_meas : ∀ t, Measurable (G t) := fun t ↦ (hG_bm t).measurable
  have hη0_int : ∀ c : Bool → ℝ, ∫ b, c b ∂η₀ = (1 / 2 : ℝ) * c true + (1 / 2 : ℝ) * c false := by
    intro c
    rw [integral_fintype (isBoundedMeasurable_bool_fn c).integrable_finite]
    simp only [Fintype.sum_bool, smul_eq_mul, Measure.real, η₀, add_apply, smul_apply,
      Measure.dirac_apply]
    norm_num [ENNReal.toReal_ofReal]
  have hQstep : ∀ (j : ℕ) (c : Bool → ℝ), ∫ b, c b ∂η₀ = 1 →
      feynmanKacBackwardPotentialOp M G j (j + 1) c = G j := fun j c hc ↦ funext fun b ↦ by
    rw [feynmanKacBackwardPotentialOp_of_lt M G (Nat.lt_succ_self j)]
    dsimp only; rw [feynmanKacBackwardPotentialOp_self, kernelMarkovOp_apply, Kernel.const_apply,
      hc, mul_one]
  have hZ : measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1) = 1 := by
    rw [← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg ℓ
      (isBoundedMeasurable_const 1)]
    suffices hQ : ∀ k (c : Bool → ℝ), ∫ b, c b ∂η₀ = 1 →
        measureEval η₀ (feynmanKacBackwardPotentialOp M G 0 k c) = 1 from
      hQ ℓ _ (by rw [hη0_int]; norm_num)
    intro k; induction k with
    | zero => intro c hc; simpa [measureEval_apply] using hc
    | succ k ih =>
      intro c hc
      rw [feynmanKacBackwardPotentialOp_comp (Nat.zero_le k) (Nat.le_succ k), hQstep k c hc]
      exact ih (G k) (by rw [hη0_int]; norm_num [G])
  have hstep1 : ∀ (t : ℕ) (x : Fin 1 → Bool),
      feynmanKacParticleStepOne (M t) (G t) (feynmanKacCompKernel M 0 (t + 1) ∘ₘ η₀) 1 x = η₀ := by
    intro t x
    by_cases hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure Bool)
        (G t)
    · have hS : 0 < G t (x 0) := by
        rw [measureEval_empiricalFiniteMeasure (hG_meas t) x, Fin.sum_univ_one] at hpos
        simpa using hpos
      rw [feynmanKacParticleStepOne_eq_sum_of_pos (M t) (hG_meas t) _ hpos, Fin.sum_univ_one]
      rw [Fin.sum_univ_one, div_self hS.ne', ENNReal.ofReal_one, one_smul]; rfl
    · rw [feynmanKacParticleStepOne_of_nonpos (M t) (G t) _ (not_lt.mp hpos),
        feynmanKacCompKernel_succ_of_le M (Nat.zero_le t), ← Measure.comp_assoc]
      have := isMarkovKernel_feynmanKacCompKernel hM (Nat.zero_le t)
      ext s hs; dsimp only [M]
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      simp_rw [Kernel.const_apply]
      simp only [lintegral_const, measure_univ, mul_one]
  have hpi1 : ∀ g : Bool → ℝ, ∫ x : Fin 1 → Bool, g (x 0) ∂Measure.pi (fun _ : Fin 1 ↦ η₀) =
      ∫ b, g b ∂η₀ := fun g ↦ by
    have hm := (measurePreserving_piUnique (fun _ : Fin 1 ↦ η₀)).map_eq
    have heq := integral_map_equiv (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Bool)) g
      (μ := Measure.pi fun _ : Fin 1 ↦ η₀)
    rw [hm] at heq; exact heq.symm
  have hmom2 : ∀ (k : ℕ) (c : Bool → ℝ),
      ∫ ω, (feynmanKacParticleUnnorm G ω (Fin.last k) c) ^ 2
        ∂feynmanKacParticleMeasure η₀ M G N k = (2 : ℝ) ^ k * ∫ b, (c b) ^ 2 ∂η₀ := by
    intro k; induction k with
    | zero =>
      intro c; rw [feynmanKacParticleMeasure_zero, integral_map_equiv]
      have hc : (fun x : Fin 1 → Bool ↦
          (feynmanKacParticleUnnorm G (feynmanKacParticleZeroEquiv (fun _ ↦ Bool) N x)
            (Fin.last 0) c) ^ 2) = fun x ↦ (c (x 0)) ^ 2 := funext fun x ↦ by
        rw [feynmanKacParticleUnnorm_apply, feynmanKacParticleEmpMeasure_apply,
          measureEval_empiricalFiniteMeasure (isBoundedMeasurable_bool_fn c).measurable]
        simp [N, Fin.last]
      rw [hc, hpi1 fun b ↦ (c b) ^ 2, pow_zero, one_mul]
    | succ k ih =>
      intro c
      have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
        hM hG_meas hG_nonneg (k + 1)
      have hint : Integrable (fun ω ↦ (feynmanKacParticleUnnorm G ω (Fin.last (k + 1)) c) ^ 2)
          (feynmanKacParticleMeasure η₀ M G N (k + 1)) :=
        ((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
          (Fin.last (k + 1)) (isBoundedMeasurable_bool_fn c)).pow 2).integrable_finite
      rw [integral_feynmanKacParticleMeasure_succ hM hG_meas hG_nonneg k hint]
      have hinner : ∀ ω : FeynmanKacParticleTraj (fun _ ↦ Bool) N k,
          (∫ xNext, (feynmanKacParticleUnnorm G
              (feynmanKacParticleSnocEquiv (fun _ ↦ Bool) N k (ω, xNext))
              (Fin.last (k + 1)) c) ^ 2
            ∂feynmanKacParticleStepKernel (M k) (G k)
              (feynmanKacCompKernel M 0 (k + 1) ∘ₘ η₀) (N k) (N (k + 1)) (ω (Fin.last k))) =
          (feynmanKacParticleUnnorm G ω (Fin.last k) (G k)) ^ 2 * ∫ b, (c b) ^ 2 ∂η₀ := fun ω ↦ by
        have := isProbabilityMeasure_fallback (η₀ := η₀) hM (k + 1)
        rw [feynmanKacParticleStepKernel_apply (M k) (hG_meas k) (hG_nonneg k)]
        dsimp only [N]
        rw [hstep1 k]
        have hc : (fun xNext : Fin 1 → Bool ↦
            (feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv (fun _ ↦ Bool) N k (ω, xNext))
              (Fin.last (k + 1)) c) ^ 2) = fun xNext ↦
            (feynmanKacParticleUnnorm G ω (Fin.last k) (G k)) ^ 2 * (c (xNext 0)) ^ 2 :=
          funext fun xNext ↦ by
            rw [feynmanKacParticleUnnorm_snoc, mul_pow,
              measureEval_empiricalFiniteMeasure (isBoundedMeasurable_bool_fn c).measurable,
              Fin.sum_univ_one]
            dsimp only [N]; norm_num
        rw [hc, integral_const_mul, hpi1 fun b ↦ (c b) ^ 2]
      simp_rw [hinner]; rw [integral_mul_const, ih (G k), hη0_int (fun b ↦ (G k b) ^ 2)]
      have h2 : (1 / 2 : ℝ) * (G k true) ^ 2 + 1 / 2 * (G k false) ^ 2 = 2 := by norm_num [G]
      rw [h2]; ring
  refine ⟨hZ, ?_⟩
  have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N) hM hG_meas hG_nonneg ℓ
  have hunb : ∫ ω, feynmanKacParticleUnnorm G ω (Fin.last ℓ) (fun _ ↦ 1)
      ∂feynmanKacParticleMeasure η₀ M G N ℓ = 1 :=
    (integral_feynmanKacParticleUnnorm_eq (η₀ := η₀) (N := N) hM hG_bm hG_nonneg
      (fun _ _ ↦ Nat.zero_lt_one) (isBoundedMeasurable_const (1 : ℝ))).trans hZ
  have hbm1 := isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
    (Fin.last ℓ) (isBoundedMeasurable_const (1 : ℝ))
  rw [hZ, integral_sub_const_sq (feynmanKacParticleMeasure η₀ M G N ℓ) hbm1 1,
    hmom2 ℓ (fun _ ↦ 1), hunb, hη0_int]
  norm_num; ring

/-- Joint non-vacuity of regular, uniformly mixing multilevel Feynman–Kac particle systems on
`Bool` satisfying exact unbiasedness and the uniform-mixing RMSE bound. -/
theorem exists_regular_uniform_particle_rmse_bool (ℓ : ℕ) {N : ℕ → ℕ}
    (hN : ∀ p ≤ ℓ, 0 < N p) (hN_mono : ∀ p q : ℕ, p ≤ q → q ≤ ℓ → N q ≤ N p)
    {CN : ℝ} (hCN0 : 0 ≤ CN) (hℓN : (ℓ : ℝ) ≤ CN * (N ℓ : ℝ)) :
    ∃ (η₀ : Measure Bool) (M : ∀ _ : ℕ, Kernel Bool Bool) (G : ∀ _ : ℕ, Bool → ℝ),
      IsRegularFeynmanKac (E := fun _ ↦ Bool) η₀ M G ∧
      (M 0 false ≠ M 0 true) ∧ (G 0 false ≠ G 0 true) ∧
      IsUniformMixing (E := fun _ ↦ Bool) M 1 (1 / 3) ∧
      HasUniformPotentialRatio (E := fun _ ↦ Bool) G (1 / 2) ∧
      0 < measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1) ∧
      (∀ f : Bool → ℝ,
        (∫ ω, |feynmanKacParticleUnnorm G ω (Fin.last ℓ) f -
            measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f| ^ 2
          ∂feynmanKacParticleMeasure η₀ M G N ℓ) ^ ((1 : ℝ) / 2) ≤
          6 * Real.exp (18 * CN) * (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
            ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            measureEval (feynmanKacUnnormFlow η₀ M G ℓ) (fun _ ↦ 1) * supNorm f) := by
  obtain ⟨η₀, M, G, hreg, hMne, hGne, hmix, hpot⟩ := exists_regular_uniform_feynmanKac_bool
  refine ⟨η₀, M, G, hreg, hMne, hGne, hmix, hpot, ?_, fun f ↦ ?_⟩
  · simpa [measureEval_apply] using feynmanKacUnnormFlow_univ_pos hreg ℓ
  · have h := rmse_feynmanKacParticleUnnorm_le_of_uniformMixing hreg hmix hpot hN hN_mono hCN0
      hℓN (isBoundedMeasurable_bool_fn f)
    have hc1 : ((1 / 3 : ℝ)⁻¹ * (1 / 2 : ℝ)⁻¹ ^ 1) = 6 := by norm_num
    have hc2 : ((6 : ℝ) ^ 2 * CN / 2) = 18 * CN := by ring
    rwa [hc1, hc2] at h

end GronwallAndSharpness

end ProbabilityTheory
