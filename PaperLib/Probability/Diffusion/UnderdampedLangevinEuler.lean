/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Kernel.Randomization

/-!
# Regularized Underdamped Langevin Euler–Maruyama Kernels and Dyadic Step Increments

Reusable Markov-kernel infrastructure for standard ($\sigma_{\mathrm{pos}} = 0$) and
position-regularized ($\sigma_{\mathrm{pos}} > 0$) Euler–Maruyama discretizations of underdamped
Langevin dynamics on Euclidean phase space `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`.

See `PaperLib.Probability.Diffusion.UnderdampedLangevin` for the kinetic Boltzmann–Gibbs
factorization, position marginalization, and infinitesimal generator Gibbs stationarity.

## Main definitions

* `ProbabilityTheory.dyadicStep`: dyadic step size $\Delta_l = 2^{-l}$ at level $l \in \mathbb{N}$.
* `ProbabilityTheory.phaseEquivSum`, `ProbabilityTheory.phaseWithLpEquivSum`: canonical
  identifications of phase space $\ell^2(\iota) \times \ell^2(\iota)$ with
  $\ell^2(\iota \sqcup \iota)$.
* `ProbabilityTheory.uldEulerDrift`, `ProbabilityTheory.uldEulerStep`,
  `ProbabilityTheory.uldEulerTraj`: deterministic Euler drift, one-step pathwise Euler–Maruyama
  update, and multi-step pathwise trajectory recursion.
* `ProbabilityTheory.uldNoiseScaleCLE`: diagonal continuous linear equivalence scaling the
  position and velocity noise components on $\ell^2(\iota \sqcup \iota)$.
* `ProbabilityTheory.uldStepKernel`, `ProbabilityTheory.uldUnitKernel`: one-step and unit-horizon
  ($2^l$-step) Euler–Maruyama Markov transition kernels.

## Main results

* `ProbabilityTheory.dyadicStep_zero`, `ProbabilityTheory.dyadicStep_succ`,
  `ProbabilityTheory.dyadicStep_pos`, `ProbabilityTheory.dyadicStep_le_one`,
  `ProbabilityTheory.two_pow_mul_dyadicStep`, `ProbabilityTheory.two_mul_dyadicStep_succ`:
  basic dyadic step-size identities.
* `ProbabilityTheory.inner_phaseEquivSum`, `ProbabilityTheory.norm_sq_phaseEquivSum`,
  `ProbabilityTheory.map_phaseEquivSum_stdGaussian_prod`: Euclidean inner-product, norm-squared,
  and standard Gaussian pushforward identities on phase space.
* `ProbabilityTheory.uldEulerTraj_eq_of_lt`, `ProbabilityTheory.uldEulerTraj_add`: prefix
  locality and flow cocycle identities for Euler–Maruyama trajectories.
* `ProbabilityTheory.isMarkovKernel_uldStepKernel`,
  `ProbabilityTheory.isMarkovKernel_uldUnitKernel`,
  `ProbabilityTheory.uldStepKernel_eq_map_uldEulerStep`,
  `ProbabilityTheory.map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel`,
  `ProbabilityTheory.map_uldEulerTraj_infinitePi_two_pow_eq_uldUnitKernel`: Markov property and
  one-step, multi-step, and unit-horizon pathwise Gaussian pushforward representations.
* `ProbabilityTheory.map_add_prod_multivariateGaussian`,
  `ProbabilityTheory.hasLaw_add_of_hasLaw_prod_dyadicStep_succ`: concatenation of independent
  isotropic Gaussian increments across adjacent dyadic levels.
* `ProbabilityTheory.map_phaseEquivSum_uldStepKernel_eq_map_stdGaussian`: affine
  standard-Gaussian representation of position-regularized Euler transitions on
  $\ell^2(\iota \sqcup \iota)$.
* `ProbabilityTheory.inf_uldStepKernel_univ_pos`,
  `ProbabilityTheory.mutuallySingular_uldStepKernel_zero_posNoise`,
  `ProbabilityTheory.inf_uldStepKernel_zero_posNoise_univ`,
  `ProbabilityTheory.exists_mutuallySingular_uldStepKernel_zero_posNoise`: strictly positive
  one-step lattice overlap under position regularization ($\sigma_{\mathrm{pos}} > 0$) versus
  mutual singularity and zero overlap without position regularization ($\sigma_{\mathrm{pos}} = 0$).

## References

* P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, `doi:10.1007/978-3-662-12616-5`.
* G. A. Pavliotis, *Stochastic Processes and Applications*, Springer, 2014,
  `doi:10.1007/978-1-4939-1323-7`.
* A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin
  algorithm*, Ann. Appl. Probab. 27 (2017), no. 3, 1551–1587, `doi:10.1214/16-aap1238`.
* A. Eberle, A. Guillin, and R. Zimmer, *Couplings and quantitative contraction rates for Langevin
  dynamics*, Ann. Probab. 47 (2019), no. 4, 1982–2010, `doi:10.1214/18-aop1299`.
* Hamza Ruzayqat, Neil K. Chada, Ajay Jasra, *Unbiased Estimation Using Underdamped Langevin
  Dynamics*, arXiv:2206.07202 (2022) (source licensed under CC BY 4.0).

## Tags

underdamped Langevin, Euler-Maruyama, Markov kernel, Gaussian, dyadic discretization, coupling
-/

public section

open MeasureTheory Set
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Dyadic Time Grid, Phase-Space Equivalence, and Euler–Maruyama Trajectories -/

section DyadicAndPhaseEquiv

/-- Dyadic step size $\Delta_l = 2^{-l}$ at level $l \in \mathbb{N}$. -/
@[expose] noncomputable def dyadicStep (l : ℕ) : ℝ := ((2 : ℝ) ^ l)⁻¹

theorem dyadicStep_def (l : ℕ) : dyadicStep l = ((2 : ℝ) ^ l)⁻¹ := rfl

@[simp, grind =]
theorem dyadicStep_zero : dyadicStep 0 = 1 := by simp [dyadicStep_def]

@[simp, grind =]
theorem dyadicStep_succ (l : ℕ) : dyadicStep (l + 1) = dyadicStep l / 2 := by
  rw [dyadicStep_def, dyadicStep_def, pow_succ, mul_inv, div_eq_mul_inv]

theorem dyadicStep_pos (l : ℕ) : 0 < dyadicStep l := by rw [dyadicStep_def]; positivity

theorem dyadicStep_le_one (l : ℕ) : dyadicStep l ≤ 1 := by
  rw [dyadicStep_def]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

@[simp, grind =]
theorem two_pow_mul_dyadicStep (l : ℕ) : (2 : ℝ) ^ l * dyadicStep l = 1 := by
  rw [dyadicStep_def, mul_inv_cancel₀ (by positivity)]

@[grind =]
theorem two_mul_dyadicStep_succ (l : ℕ) : 2 * dyadicStep (l + 1) = dyadicStep l := by
  rw [dyadicStep_succ]; ring

variable (ι : Type*) [Fintype ι]

/-- Canonical continuous linear equivalence identifying phase space
$\ell^2(\iota) \times \ell^2(\iota)$ with $\ell^2(\iota \sqcup \iota)$. -/
@[expose] noncomputable def phaseEquivSum :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  EuclideanSpace.sumEquivProd.symm

/-- Canonical linear isometry equivalence identifying the $\ell^2$-product
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)` with $\ell^2(\iota \sqcup \iota)$. -/
@[expose] noncomputable def phaseWithLpEquivSum :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι ⊕ ι ↦ ℝ)).symm

variable {ι}

@[simp, grind =]
theorem phaseEquivSum_apply_inl (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    phaseEquivSum ι p (Sum.inl i) = p.1 i := rfl

@[simp, grind =]
theorem phaseEquivSum_apply_inr (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    phaseEquivSum ι p (Sum.inr i) = p.2 i := rfl

@[simp, grind =]
theorem phaseEquivSum_symm_apply_fst (z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ((phaseEquivSum ι).symm z).1 i = z (Sum.inl i) := rfl

@[simp, grind =]
theorem phaseEquivSum_symm_apply_snd (z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ((phaseEquivSum ι).symm z).2 i = z (Sum.inr i) := rfl

theorem inner_phaseEquivSum (p q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ⟪phaseEquivSum ι p, phaseEquivSum ι q⟫ = ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, phaseEquivSum_apply_inl,
    phaseEquivSum_apply_inr]

theorem norm_sq_phaseEquivSum (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖phaseEquivSum ι p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_phaseEquivSum, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Pushing `(stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))` forward
along `phaseEquivSum ι` recovers `stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))`. -/
theorem map_phaseEquivSum_stdGaussian_prod :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (phaseEquivSum ι) =
      stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)) := by
  classical
  let γ : Measure ℝ := gaussianReal 0 1
  have hmap_sum : (Measure.pi fun _ : ι ⊕ ι ↦ γ).map
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι ↦ ℝ) =
      (Measure.pi fun _ : ι ↦ γ).prod (Measure.pi fun _ : ι ↦ γ) :=
    (measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ ι ↦ γ).map_eq
  have hprod : ((Measure.pi fun _ : ι ↦ γ).map (WithLp.toLp 2)).prod
      ((Measure.pi fun _ : ι ↦ γ).map (WithLp.toLp 2)) =
      ((Measure.pi fun _ : ι ↦ γ).prod (Measure.pi fun _ : ι ↦ γ)).map
        (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) :=
    Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)
  rw [← map_pi_eq_stdGaussian]
  change (((Measure.pi fun _ : ι ↦ γ).map (WithLp.toLp 2)).prod
      ((Measure.pi fun _ : ι ↦ γ).map (WithLp.toLp 2))).map (phaseEquivSum ι) = _
  rw [hprod, ← hmap_sum, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  convert map_pi_eq_stdGaussian (ι := ι ⊕ ι) using 2
  funext x; ext k; cases k <;> rfl

end DyadicAndPhaseEquiv

section EulerTrajectories

variable {ι : Type*}

/-- Deterministic one-step Euler–Maruyama drift map
$(x, v) \mapsto (x + \Delta v, v + \Delta (b(x) - \kappa v))$. -/
@[expose] noncomputable def uldEulerDrift (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ : ℝ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (u.1 + Δ • u.2, u.2 + Δ • (b u.1 - κ • u.2))

theorem uldEulerDrift_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ : ℝ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldEulerDrift b κ Δ u = (u.1 + Δ • u.2, u.2 + Δ • (b u.1 - κ • u.2)) := rfl

@[simp, grind =]
theorem uldEulerDrift_fst (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ : ℝ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (uldEulerDrift b κ Δ u).1 = u.1 + Δ • u.2 := rfl

@[simp, grind =]
theorem uldEulerDrift_snd (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ : ℝ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (uldEulerDrift b κ Δ u).2 = u.2 + Δ • (b u.1 - κ • u.2) := rfl

/-- Pathwise one-step standard or position-regularized Euler–Maruyama update. -/
@[expose] noncomputable def uldEulerStep (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u noise : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (u.1 + Δ • u.2 + σPos • noise.1, u.2 + Δ • (b u.1 - κ • u.2) + σ • noise.2)

theorem uldEulerStep_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u noise : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldEulerStep b κ Δ σPos σ u noise =
      (u.1 + Δ • u.2 + σPos • noise.1, u.2 + Δ • (b u.1 - κ • u.2) + σ • noise.2) := rfl

@[simp, grind =]
theorem uldEulerStep_fst (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u noise : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (uldEulerStep b κ Δ σPos σ u noise).1 = u.1 + Δ • u.2 + σPos • noise.1 := rfl

@[simp, grind =]
theorem uldEulerStep_snd (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u noise : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (uldEulerStep b κ Δ σPos σ u noise).2 = u.2 + Δ • (b u.1 - κ • u.2) + σ • noise.2 := rfl

theorem uldEulerStep_eq_add_smul (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u noise : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldEulerStep b κ Δ σPos σ u noise =
      ((uldEulerDrift b κ Δ u).1 + σPos • noise.1,
        (uldEulerDrift b κ Δ u).2 + σ • noise.2) := rfl

/-- Multi-step pathwise Euler–Maruyama recursion driven by an infinite noise sequence. -/
@[expose] noncomputable def uldEulerTraj (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (noiseSeq : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => u₀
  | k + 1 => uldEulerStep b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ u₀ noiseSeq k) (noiseSeq k)

@[simp, grind =]
theorem uldEulerTraj_zero (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (noiseSeq : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldEulerTraj b κ Δ σPos σ u₀ noiseSeq 0 = u₀ := rfl

@[simp, grind =]
theorem uldEulerTraj_succ (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (noiseSeq : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ℕ) :
    uldEulerTraj b κ Δ σPos σ u₀ noiseSeq (k + 1) =
      uldEulerStep b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ u₀ noiseSeq k) (noiseSeq k) := rfl

/-- Prefix locality: `uldEulerTraj ... n` depends only on `noiseSeq 0, ..., noiseSeq (n - 1)`. -/
theorem uldEulerTraj_eq_of_lt (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    {noiseSeq₁ noiseSeq₂ : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {n : ℕ}
    (h : ∀ j < n, noiseSeq₁ j = noiseSeq₂ j) :
    uldEulerTraj b κ Δ σPos σ u₀ noiseSeq₁ n = uldEulerTraj b κ Δ σPos σ u₀ noiseSeq₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [uldEulerTraj_succ, uldEulerTraj_succ,
      ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Flow cocycle / semigroup property of `uldEulerTraj` under time shifting of `noiseSeq`. -/
theorem uldEulerTraj_add (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (noiseSeq : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (m n : ℕ) :
    uldEulerTraj b κ Δ σPos σ u₀ noiseSeq (m + n) =
      uldEulerTraj b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ u₀ noiseSeq m)
        (fun k ↦ noiseSeq (m + k)) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, uldEulerTraj_succ, uldEulerTraj_succ, ih]

private lemma measurable_affine_add_eucl (c : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + c • p.2) := by
  have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + c • p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : ι ↦ (WithLp.ofLp p.1) i + c * (WithLp.ofLp p.2) i) := rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_fst)).add
      (measurable_const.mul
        ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))))

theorem measurable_uldEulerDrift {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ Δ : ℝ) : Measurable (uldEulerDrift b κ Δ) := by
  have h1 : Measurable (fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u.1 + Δ • u.2) :=
    measurable_affine_add_eucl Δ
  have h2 : Measurable (fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u.2 + Δ • (b u.1 - κ • u.2)) := by
    have heq : (fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u.2 + Δ • (b u.1 - κ • u.2)) =
        fun u ↦ u.2 + Δ • (b u.1 + (-κ) • u.2) :=
      funext fun u ↦ by rw [sub_eq_add_neg, neg_smul]
    rw [heq]
    exact (measurable_affine_add_eucl Δ).comp
      (measurable_snd.prodMk
        ((measurable_affine_add_eucl (-κ)).comp ((hb.comp measurable_fst).prodMk measurable_snd)))
  exact h1.prodMk h2

theorem measurable_uldEulerStep_uncurry {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ Δ σPos σ : ℝ) :
    Measurable (Function.uncurry (uldEulerStep b κ Δ σPos σ)) := by
  have hd : Measurable (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ uldEulerDrift b κ Δ p.1) :=
    (measurable_uldEulerDrift hb κ Δ).comp measurable_fst
  have h1 : Measurable (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ (uldEulerDrift b κ Δ p.1).1 + σPos • p.2.1) :=
    (measurable_affine_add_eucl σPos).comp
      ((measurable_fst.comp hd).prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ (uldEulerDrift b κ Δ p.1).2 + σ • p.2.2) :=
    (measurable_affine_add_eucl σ).comp
      ((measurable_snd.comp hd).prodMk (measurable_snd.comp measurable_snd))
  exact h1.prodMk h2

theorem measurable_uldEulerStep {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ Δ σPos σ : ℝ) (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Measurable (uldEulerStep b κ Δ σPos σ u) :=
  (measurable_uldEulerStep_uncurry hb κ Δ σPos σ).of_uncurry_left

theorem measurable_uldEulerTraj {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : Measurable b) (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (n : ℕ) :
    Measurable (fun noiseSeq ↦ uldEulerTraj b κ Δ σPos σ u₀ noiseSeq n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_uldEulerStep_uncurry hb κ Δ σPos σ).comp (ih.prodMk (measurable_pi_apply k))

end EulerTrajectories

section NoiseScaleCLE

/-- Invertible diagonal noise-scaling continuous linear equivalence on
$\ell^2(\iota \sqcup \iota)$ scaling `Sum.inl i` by $\sigma_{\mathrm{pos}} \sqrt{\Delta}$ and
`Sum.inr i` by $\sigma \sqrt{\Delta}$ when $\Delta, \sigma_{\mathrm{pos}}, \sigma > 0$ (and
defaulting to the identity otherwise). -/
@[expose] noncomputable def uldNoiseScaleCLE (ι : Type*) (Δ σPos σ : ℝ) :
    EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  if h : 0 < Δ ∧ 0 < σPos ∧ 0 < σ then
    let c : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ σPos * Real.sqrt Δ) (fun _ ↦ σ * Real.sqrt Δ)
    have hc : ∀ k, c k ≠ 0 := by
      rintro (_ | _)
      · exact mul_ne_zero h.2.1.ne' (Real.sqrt_pos.mpr h.1).ne'
      · exact mul_ne_zero h.2.2.ne' (Real.sqrt_pos.mpr h.1).ne'
    { toFun := fun ξ ↦ WithLp.toLp 2 fun k ↦ c k * ξ k
      invFun := fun ξ ↦ WithLp.toLp 2 fun k ↦ (c k)⁻¹ * ξ k
      map_add' := fun ξ η ↦ by ext k; simp [mul_add]
      map_smul' := fun r ξ ↦ by ext k; simp; ring
      left_inv := fun ξ ↦ by ext k; simp [inv_mul_cancel_left₀ (hc k)]
      right_inv := fun ξ ↦ by ext k; simp [mul_inv_cancel_left₀ (hc k)]
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ continuous_const.mul (PiLp.continuous_apply 2 _ k))
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ continuous_const.mul (PiLp.continuous_apply 2 _ k)) }
  else ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (ι ⊕ ι))

variable {ι : Type*}

@[simp, grind =]
theorem uldNoiseScaleCLE_apply_inl {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos)
    (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    uldNoiseScaleCLE ι Δ σPos σ ξ (Sum.inl i) = (σPos * Real.sqrt Δ) * ξ (Sum.inl i) := by
  rw [uldNoiseScaleCLE, dite_eq_left ⟨hΔ, hσPos, hσ⟩]; rfl

@[simp, grind =]
theorem uldNoiseScaleCLE_apply_inr {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos)
    (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    uldNoiseScaleCLE ι Δ σPos σ ξ (Sum.inr i) = (σ * Real.sqrt Δ) * ξ (Sum.inr i) := by
  rw [uldNoiseScaleCLE, dite_eq_left ⟨hΔ, hσPos, hσ⟩]; rfl

@[simp, grind =]
theorem uldNoiseScaleCLE_symm_apply_inl {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos)
    (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    (uldNoiseScaleCLE ι Δ σPos σ).symm ξ (Sum.inl i) =
      (σPos * Real.sqrt Δ)⁻¹ * ξ (Sum.inl i) := by
  rw [uldNoiseScaleCLE, dite_eq_left ⟨hΔ, hσPos, hσ⟩]; rfl

@[simp, grind =]
theorem uldNoiseScaleCLE_symm_apply_inr {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos)
    (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    (uldNoiseScaleCLE ι Δ σPos σ).symm ξ (Sum.inr i) =
      (σ * Real.sqrt Δ)⁻¹ * ξ (Sum.inr i) := by
  rw [uldNoiseScaleCLE, dite_eq_left ⟨hΔ, hσPos, hσ⟩]; rfl

end NoiseScaleCLE

section EulerKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step Euler–Maruyama Markov transition kernel on $\ell^2(\iota) \times \ell^2(\iota)$,
unifying the unregularized Euler scheme ($\sigma_{\mathrm{pos}} = 0$) and the position-regularized
scheme ($\sigma_{\mathrm{pos}} > 0$). -/
@[expose] noncomputable def uldStepKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ Δ σPos σ : ℝ) :
    Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  let kPos : Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ⟨fun u ↦ multivariateGaussian (u.1 + Δ • u.2) ((σPos ^ 2 * Δ) • (1 : Matrix ι ι ℝ)),
      measurable_multivariateGaussian.comp
        ((measurable_fst.comp (measurable_uldEulerDrift hb κ Δ)).prodMk measurable_const)⟩
  let kVel : Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ⟨fun u ↦ multivariateGaussian (u.2 + Δ • (b u.1 - κ • u.2)) ((σ ^ 2 * Δ) • (1 : Matrix ι ι ℝ)),
      measurable_multivariateGaussian.comp
        ((measurable_snd.comp (measurable_uldEulerDrift hb κ Δ)).prodMk measurable_const)⟩
  kPos ×ₖ kVel

@[simp, grind =]
theorem uldStepKernel_apply (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ Δ σPos σ : ℝ) (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldStepKernel b hb κ Δ σPos σ u =
      (multivariateGaussian (u.1 + Δ • u.2) ((σPos ^ 2 * Δ) • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian (u.2 + Δ • (b u.1 - κ • u.2))
          ((σ ^ 2 * Δ) • (1 : Matrix ι ι ℝ))) := by
  dsimp only [uldStepKernel]
  have : IsMarkovKernel (⟨fun u ↦
      multivariateGaussian (u.1 + Δ • u.2) ((σPos ^ 2 * Δ) • (1 : Matrix ι ι ℝ)),
      measurable_multivariateGaussian.comp
        ((measurable_fst.comp (measurable_uldEulerDrift hb κ Δ)).prodMk measurable_const)⟩ :
      Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) :=
    ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  have : IsMarkovKernel (⟨fun u ↦
      multivariateGaussian (u.2 + Δ • (b u.1 - κ • u.2)) ((σ ^ 2 * Δ) • (1 : Matrix ι ι ℝ)),
      measurable_multivariateGaussian.comp
        ((measurable_snd.comp (measurable_uldEulerDrift hb κ Δ)).prodMk measurable_const)⟩ :
      Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) :=
    ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  exact Kernel.prod_apply _ _ u

/-- Unit-horizon ($2^l$-step) Euler–Maruyama Markov transition kernel at dyadic level
$l \in \mathbb{N}$, defined as $(P_{b, \kappa, \Delta_l, \sigma_{\mathrm{pos}}, \sigma})^{2^l}$.
-/
@[expose] noncomputable def uldUnitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (l : ℕ) (σPos : ℝ) :
    Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (uldStepKernel b hb κ (dyadicStep l) σPos σ) ^ (2 ^ l)

theorem uldUnitKernel_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ σ : ℝ) (l : ℕ) (σPos : ℝ) :
    uldUnitKernel b hb κ σ l σPos = (uldStepKernel b hb κ (dyadicStep l) σPos σ) ^ (2 ^ l) :=
  rfl

/-- `ProbabilityTheory.uldStepKernel` is a Markov kernel for all real parameters. -/
instance isMarkovKernel_uldStepKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ Δ σPos σ : ℝ) :
    IsMarkovKernel (uldStepKernel b hb κ Δ σPos σ) := by
  refine ⟨fun u ↦ ?_⟩
  rw [uldStepKernel_apply]; infer_instance

/-- `ProbabilityTheory.uldUnitKernel` is a Markov kernel at every dyadic level $l \in \mathbb{N}$.
-/
instance isMarkovKernel_uldUnitKernel (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ σ : ℝ) (l : ℕ) (σPos : ℝ) :
    IsMarkovKernel (uldUnitKernel b hb κ σ l σPos) := by
  rw [uldUnitKernel_def]; infer_instance

private lemma map_add_smul_isotropicGaussian {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (m : EuclideanSpace ℝ ι) (c : ℝ) :
    (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).map (fun z ↦ m + c • z) =
      multivariateGaussian m ((c ^ 2 * Δ) • (1 : Matrix ι ι ℝ)) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) (Matrix.PosSemidef.one.smul hΔ) m c
  simpa [smul_zero, add_zero, smul_smul] using h

private lemma map_add_smul_stdGaussian {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (m : EuclideanSpace ℝ ι) (c : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ m + (c * Real.sqrt Δ) • z) =
      multivariateGaussian m ((c ^ 2 * Δ) • (1 : Matrix ι ι ℝ)) := by
  have h := map_add_smul_isotropicGaussian (ι := ι) zero_le_one m (c * Real.sqrt Δ)
  simpa [one_smul, multivariateGaussian_zero_one, mul_pow, Real.sq_sqrt hΔ] using h

/-- One-step pushforward representation: for $\Delta \ge 0$, `uldStepKernel b hb κ Δ σPos σ u`
equals the pushforward of $\mathcal{N}(0, \Delta I) \otimes \mathcal{N}(0, \Delta I)$ along
`uldEulerStep b κ Δ σPos σ u`. -/
theorem uldStepKernel_eq_map_uldEulerStep (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable b) (κ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (σPos σ : ℝ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldStepKernel b hb κ Δ σPos σ u =
      ((multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))).map
        (uldEulerStep b κ Δ σPos σ u) := by
  have hprod_map :
      ((multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))).map
        (Prod.map (fun z ↦ (u.1 + Δ • u.2) + σPos • z)
          (fun w ↦ (u.2 + Δ • (b u.1 - κ • u.2)) + σ • w)) =
      ((multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).map
          (fun z ↦ (u.1 + Δ • u.2) + σPos • z)).prod
        ((multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).map
          (fun w ↦ (u.2 + Δ • (b u.1 - κ • u.2)) + σ • w)) :=
    (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm
  have hfun : Prod.map (fun z ↦ (u.1 + Δ • u.2) + σPos • z)
      (fun w ↦ (u.2 + Δ • (b u.1 - κ • u.2)) + σ • w) =
      uldEulerStep b κ Δ σPos σ u := by ext noise i <;> rfl
  rw [uldStepKernel_apply,
    ← map_add_smul_isotropicGaussian hΔ (u.1 + Δ • u.2) σPos,
    ← map_add_smul_isotropicGaussian hΔ (u.2 + Δ • (b u.1 - κ • u.2)) σ,
    ← hprod_map, hfun]

omit [Fintype ι] [DecidableEq ι] in
private noncomputable def uldEulerTrajPrefix
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ℕ)
    (pref : Finset.range k → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let ext : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun j ↦ if hj : j ∈ Finset.range k then pref ⟨j, hj⟩ else (0, 0)
  uldEulerTraj b κ Δ σPos σ u₀ ext k

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_uldEulerTrajPrefix
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Measurable b)
    (κ Δ σPos σ : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (uldEulerTrajPrefix b κ Δ σPos σ u₀ k) := by
  have hext : Measurable (fun (pref : Finset.range k → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (j : ℕ) ↦ if hj : j ∈ Finset.range k then pref ⟨j, hj⟩ else (0, 0)) := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j ∈ Finset.range k
    · have hp : Measurable (fun pref : Finset.range k → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          pref ⟨j, hj⟩) := measurable_pi_apply (⟨j, hj⟩ : Finset.range k)
      simpa [hj] using hp
    · simp [hj]
  exact (measurable_uldEulerTraj hb κ Δ σPos σ u₀ k).comp hext

omit [Fintype ι] [DecidableEq ι] in
private lemma uldEulerTrajPrefix_eq
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ℕ)
    (ξ : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldEulerTrajPrefix b κ Δ σPos σ u₀ k (fun j : Finset.range k ↦ ξ j.val) =
      uldEulerTraj b κ Δ σPos σ u₀ ξ k := by
  refine uldEulerTraj_eq_of_lt b κ Δ σPos σ u₀ fun j hj ↦ ?_
  have hj' : j ∈ Finset.range k := Finset.mem_range.mpr hj
  change (if _ : j ∈ Finset.range k then ξ j else (0, 0)) = ξ j
  simp [hj']

private lemma map_prodMk_uldEulerTraj_infinitePi_eq_compProd
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (σPos σ : ℝ)
    (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ℕ) :
    let ν := (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
      (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    P.map (fun ξ ↦ (uldEulerTraj b κ Δ σPos σ u₀ ξ k,
        uldEulerStep b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ u₀ ξ k) (ξ k))) =
      (P.map (fun ξ ↦ uldEulerTraj b κ Δ σPos σ u₀ ξ k)) ⊗ₘ
        uldStepKernel b hb κ Δ σPos σ := by
  intro ν P
  -- Step 1: Identify the time-`k` iterate `W` and fresh noise `U = ξ k` with their measurability
  -- and marginal law.
  let W : (ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun ξ ↦ uldEulerTraj b κ Δ σPos σ u₀ ξ k
  let U : (ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun ξ ↦ ξ k
  have hW_meas : Measurable W := measurable_uldEulerTraj hb κ Δ σPos σ u₀ k
  have hU_law : HasLaw U ν P :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  -- Step 2: Establish independence of `W` (depending on `{0, ..., k - 1}`) and `U` (`{k}`).
  have hind_all : iIndepFun (fun i (ξ : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ ξ i) P :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; exact lt_irrefl k
  have hind_fin := hind_all.indepFun_finset (Finset.range k) {k} hdisj
    (fun i ↦ measurable_pi_apply i)
  have heval_k : Measurable (fun f : ({k} : Finset ℕ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      f ⟨k, Finset.mem_singleton_self k⟩) := measurable_pi_apply _
  have hind_WU : IndepFun W U P := by
    have hcomp := hind_fin.comp (measurable_uldEulerTrajPrefix hb κ Δ σPos σ u₀ k) heval_k
    refine hcomp.congr (ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    exact uldEulerTrajPrefix_eq b κ Δ σPos σ u₀ k ξ
  -- Step 3: Apply the kernel randomization lemma using the one-step pushforward representation.
  exact hind_WU.map_prodMk_eq_compProd_of_map hW_meas.aemeasurable hU_law
    (uldStepKernel b hb κ Δ σPos σ) (uldEulerStep b κ Δ σPos σ)
    (measurable_uldEulerStep_uncurry hb κ Δ σPos σ)
    (fun u ↦ (uldStepKernel_eq_map_uldEulerStep b hb κ hΔ σPos σ u).symm)

/-- **Multi-Step Euler Trajectory Pushforward Theorem**: under an i.i.d. infinite product of
$\mathcal{N}(0, \Delta I) \otimes \mathcal{N}(0, \Delta I)$ noise increments ($\Delta \ge 0$), the
time-$n$ Euler iterate `uldEulerTraj b κ Δ σPos σ u₀ · n` has exact law
`((uldStepKernel b hb κ Δ σPos σ) ^ n) u₀`. -/
theorem map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (σPos σ : ℝ)
    (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦
        (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
          (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))).map
        (fun noiseSeq ↦ uldEulerTraj b κ Δ σPos σ u₀ noiseSeq n) =
      ((uldStepKernel b hb κ Δ σPos σ) ^ n) u₀ := by
  let ν := (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ))).prod
    (multivariateGaussian 0 (Δ • (1 : Matrix ι ι ℝ)))
  let P := Measure.infinitePi fun _ : ℕ ↦ ν
  let K := uldStepKernel b hb κ Δ σPos σ
  induction n with
  | zero =>
    -- Base case `n = 0`: constant map `u₀` has law `dirac u₀ = (K ^ 0) u₀`.
    have hpow : (K ^ 0) u₀ = Measure.dirac u₀ := by
      change (Kernel.id : Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) u₀ = Measure.dirac u₀
      rw [Kernel.id_apply]
    have hconst : (fun noiseSeq : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        uldEulerTraj b κ Δ σPos σ u₀ noiseSeq 0) = fun _ ↦ u₀ := rfl
    rw [hpow, hconst, Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    -- Inductive step: project the `(k, k + 1)` joint composition-product onto its second marginal.
    have hjoint := map_prodMk_uldEulerTraj_infinitePi_eq_compProd b hb κ hΔ σPos σ u₀ k
    have hsnd := congrArg Measure.snd hjoint
    have hm_pair : Measurable (fun ξ : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (uldEulerTraj b κ Δ σPos σ u₀ ξ k,
          uldEulerStep b κ Δ σPos σ (uldEulerTraj b κ Δ σPos σ u₀ ξ k) (ξ k))) :=
      (measurable_uldEulerTraj hb κ Δ σPos σ u₀ k).prodMk
        (measurable_uldEulerTraj hb κ Δ σPos σ u₀ (k + 1))
    rw [Measure.snd, Measure.map_map measurable_snd hm_pair] at hsnd
    change P.map (fun noiseSeq ↦ uldEulerTraj b κ Δ σPos σ u₀ noiseSeq (k + 1)) = _ at hsnd
    rw [hsnd, Measure.snd_compProd, ih]
    have hpow_succ : (K ^ (k + 1)) u₀ = (K ∘ₖ (K ^ k)) u₀ := by
      change (K ^ (k + 1)) u₀ = (K * K ^ k) u₀
      rw [pow_succ']
    rw [hpow_succ, Kernel.comp_apply]

/-- Unit-horizon specialization of
`ProbabilityTheory.map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel` at $\Delta_l = 2^{-l}$ and
$n = 2^l$, matching `ProbabilityTheory.uldUnitKernel`. -/
theorem map_uldEulerTraj_infinitePi_two_pow_eq_uldUnitKernel
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)
    (κ σ : ℝ) (l : ℕ) (σPos : ℝ) (u₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (Measure.infinitePi fun _ : ℕ ↦
        (multivariateGaussian 0 (dyadicStep l • (1 : Matrix ι ι ℝ))).prod
          (multivariateGaussian 0 (dyadicStep l • (1 : Matrix ι ι ℝ)))).map
        (fun noiseSeq ↦ uldEulerTraj b κ (dyadicStep l) σPos σ u₀ noiseSeq (2 ^ l)) =
      uldUnitKernel b hb κ σ l σPos u₀ := by
  rw [uldUnitKernel_def]
  exact map_uldEulerTraj_infinitePi_eq_pow_uldStepKernel b hb κ (dyadicStep_pos l).le σPos σ u₀
    (2 ^ l)

/-- Addition of two independent centered isotropic Gaussians adds their scalar variance factors. -/
theorem map_add_prod_multivariateGaussian {Δ₁ Δ₂ : ℝ} (h₁ : 0 ≤ Δ₁) (h₂ : 0 ≤ Δ₂) :
    ((multivariateGaussian 0 (Δ₁ • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (Δ₂ • (1 : Matrix ι ι ℝ)))).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) =
      multivariateGaussian 0 ((Δ₁ + Δ₂) • (1 : Matrix ι ι ℝ)) := by
  have hS₁ : (Δ₁ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul h₁
  have hS₂ : (Δ₂ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul h₂
  change (multivariateGaussian 0 (Δ₁ • (1 : Matrix ι ι ℝ))) ∗
      (multivariateGaussian 0 (Δ₂ • (1 : Matrix ι ι ℝ))) = _
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂,
    add_zero, add_smul]

/-- **Dyadic Brownian Increment Concatenation Identity**: if $(\Gamma_1, \Gamma_2)$ on any
probability space has joint law $\mathcal{N}(0, \Delta_{l+1} I) \otimes \mathcal{N}(0, \Delta_{l+1}
I)$, then $\Gamma_1 + \Gamma_2$ has law $\mathcal{N}(0, \Delta_l I)$. -/
theorem hasLaw_add_of_hasLaw_prod_dyadicStep_succ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ₁ Γ₂ : Ω → EuclideanSpace ℝ ι} {l : ℕ}
    (hlaw : HasLaw (fun ω ↦ (Γ₁ ω, Γ₂ ω))
      ((multivariateGaussian 0 (dyadicStep (l + 1) • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (dyadicStep (l + 1) • (1 : Matrix ι ι ℝ)))) P) :
    HasLaw (fun ω ↦ Γ₁ ω + Γ₂ ω)
      (multivariateGaussian 0 (dyadicStep l • (1 : Matrix ι ι ℝ))) P := by
  have hadd : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) := by
    simpa [one_smul] using measurable_affine_add_eucl (ι := ι) 1
  have hlaw_sum : HasLaw (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2)
      (multivariateGaussian 0 (dyadicStep l • (1 : Matrix ι ι ℝ)))
      ((multivariateGaussian 0 (dyadicStep (l + 1) • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 (dyadicStep (l + 1) • (1 : Matrix ι ι ℝ)))) := by
    refine ⟨hadd.aemeasurable, ?_⟩
    have hΔ := (dyadicStep_pos (l + 1)).le
    rw [map_add_prod_multivariateGaussian hΔ hΔ, ← two_mul, two_mul_dyadicStep_succ]
  exact hlaw_sum.comp hlaw

/-- **Equivalence of Position-Regularized Euler Step to $2d$ Standard-Gaussian Affine Pushforward**:
for $\Delta > 0$, $\sigma_{\mathrm{pos}} > 0$, and $\sigma > 0$, pushing `uldStepKernel b hb κ Δ
σPos σ u` forward along `phaseEquivSum ι` equals the affine pushforward of
`stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))` under $\xi \mapsto \Phi_\iota(F_{b,\kappa,\Delta}(u)) +
\Sigma_{\iota,\Delta,\sigma_{\mathrm{pos}},\sigma}(\xi)$. -/
theorem map_phaseEquivSum_uldStepKernel_eq_map_stdGaussian
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ : ℝ)
    {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos) (hσ : 0 < σ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (uldStepKernel b hb κ Δ σPos σ u).map (phaseEquivSum ι) =
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
        (fun ξ ↦ phaseEquivSum ι (uldEulerDrift b κ Δ u) + uldNoiseScaleCLE ι Δ σPos σ ξ) := by
  have hstep : uldStepKernel b hb κ Δ σPos σ u =
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun p ↦ ((uldEulerDrift b κ Δ u).1 + (σPos * Real.sqrt Δ) • p.1,
          (uldEulerDrift b κ Δ u).2 + (σ * Real.sqrt Δ) • p.2)) := by
    rw [uldStepKernel_apply,
      ← map_add_smul_stdGaussian hΔ.le (u.1 + Δ • u.2) σPos,
      ← map_add_smul_stdGaussian hΔ.le (u.2 + Δ • (b u.1 - κ • u.2)) σ,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [hstep, Measure.map_map (by fun_prop) (by fun_prop), ← map_phaseEquivSum_stdGaussian_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ext k
  cases k with
  | inl i => simp [hΔ, hσPos, hσ]
  | inr i => simp [hΔ, hσPos, hσ]

private noncomputable def uldStepPDF
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  TauCeti.Probability.multivariateGaussianPDF (u.1 + Δ • u.2)
      ((σPos ^ 2 * Δ) • (1 : Matrix ι ι ℝ)) z.1 *
    TauCeti.Probability.multivariateGaussianPDF (u.2 + Δ • (b u.1 - κ • u.2))
      ((σ ^ 2 * Δ) • (1 : Matrix ι ι ℝ)) z.2

private lemma measurable_uldStepPDF
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Δ σPos σ : ℝ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Measurable (uldStepPDF b κ Δ σPos σ u) :=
  ((TauCeti.Probability.measurable_multivariateGaussianPDF _ _).comp measurable_fst).mul
    ((TauCeti.Probability.measurable_multivariateGaussianPDF _ _).comp measurable_snd)

private lemma uldStepPDF_pos
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ : ℝ)
    {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos) (hσ : 0 < σ)
    (u z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 < uldStepPDF b κ Δ σPos σ u z := by
  have hS₁ : ((σPos ^ 2 * Δ) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hS₂ : ((σ ^ 2 * Δ) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  exact ENNReal.mul_pos
    (TauCeti.Probability.multivariateGaussianPDF_pos hS₁.det_pos _ z.1).ne'
    (TauCeti.Probability.multivariateGaussianPDF_pos hS₂.det_pos _ z.2).ne'

private lemma uldStepKernel_eq_withDensity_prod_pdf
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ : ℝ)
    {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos) (hσ : 0 < σ)
    (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    uldStepKernel b hb κ Δ σPos σ u = volume.withDensity (uldStepPDF b κ Δ σPos σ u) := by
  have hS₁ : ((σPos ^ 2 * Δ) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hS₂ : ((σ ^ 2 * Δ) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  rw [uldStepKernel_apply,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁ (u.1 + Δ • u.2),
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ (u.2 + Δ • (b u.1 - κ • u.2)),
    prod_withDensity₀
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).aemeasurable
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).aemeasurable,
    ← Measure.volume_eq_prod]
  rfl

end EulerKernels

section OverlapAndSingularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Positive Overlap of Position-Regularized Euler Transitions**: when $\Delta > 0$,
$\sigma_{\mathrm{pos}} > 0$, and $\sigma > 0$, for all pairs of starting states
$u, u' \in \ell^2(\iota) \times \ell^2(\iota)$, the lattice meet
`uldStepKernel b hb κ Δ σPos σ u ⊓ uldStepKernel b hb κ Δ σPos σ u'` has strictly positive total
mass. -/
theorem inf_uldStepKernel_univ_pos
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ : ℝ)
    {Δ σPos σ : ℝ} (hΔ : 0 < Δ) (hσPos : 0 < σPos) (hσ : 0 < σ)
    (u u' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 < (uldStepKernel b hb κ Δ σPos σ u ⊓ uldStepKernel b hb κ Δ σPos σ u') univ := by
  -- Step 1: Minorize the lattice meet by the pointwise minimum of the two product Gaussian PDFs.
  let h : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z ↦ min (uldStepPDF b κ Δ σPos σ u z) (uldStepPDF b κ Δ σPos σ u' z)
  have h_le₁ : volume.withDensity h ≤ uldStepKernel b hb κ Δ σPos σ u := by
    rw [uldStepKernel_eq_withDensity_prod_pdf b hb κ hΔ hσPos hσ u]
    exact withDensity_mono (ae_of_all _ fun z ↦ min_le_left _ _)
  have h_le₂ : volume.withDensity h ≤ uldStepKernel b hb κ Δ σPos σ u' := by
    rw [uldStepKernel_eq_withDensity_prod_pdf b hb κ hΔ hσPos hσ u']
    exact withDensity_mono (ae_of_all _ fun z ↦ min_le_right _ _)
  have h_le_inf : volume.withDensity h ≤
      uldStepKernel b hb κ Δ σPos σ u ⊓ uldStepKernel b hb κ Δ σPos σ u' := le_inf h_le₁ h_le₂
  -- Step 2: Because `h > 0` everywhere on `univ`, its Lebesgue integral is strictly positive.
  have hpos : ∀ z, 0 < h z := fun z ↦ lt_min
    (uldStepPDF_pos b κ hΔ hσPos hσ u z)
    (uldStepPDF_pos b κ hΔ hσPos hσ u' z)
  refine lt_of_lt_of_le ?_ (h_le_inf univ)
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_pos_iff_support
      ((measurable_uldStepPDF b κ Δ σPos σ u).min (measurable_uldStepPDF b κ Δ σPos σ u'))]
  have hsupp : Function.support h = univ := by ext z; simp [(hpos z).ne']
  rw [hsupp]; exact isOpen_univ.measure_pos volume univ_nonempty

/-- **Mutual Singularity of Unregularized Euler Transitions**: when $\sigma_{\mathrm{pos}} = 0$,
any pair of states $u, \tilde{u}$ with $u_1 + \Delta u_2 \neq \tilde{u}_1 + \Delta \tilde{u}_2$
produces mutually singular one-step transition laws. -/
theorem mutuallySingular_uldStepKernel_zero_posNoise
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ Δ σ : ℝ)
    {u u' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hne : u.1 + Δ • u.2 ≠ u'.1 + Δ • u'.2) :
    (uldStepKernel b hb κ Δ 0 σ u) ⟂ₘ (uldStepKernel b hb κ Δ 0 σ u') := by
  have h0 : ((0 : ℝ) ^ 2 * Δ) • (1 : Matrix ι ι ℝ) = 0 := by simp
  rw [uldStepKernel_apply, uldStepKernel_apply, h0,
    TauCeti.Probability.multivariateGaussian_zero_right,
    TauCeti.Probability.multivariateGaussian_zero_right]
  let S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := {u.1 + Δ • u.2}ᶜ ×ˢ univ
  have hS : MeasurableSet S := (measurableSet_singleton _).compl.prod MeasurableSet.univ
  refine ⟨S, hS, ?_, ?_⟩
  · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  · rw [show Sᶜ = {u.1 + Δ • u.2} ×ˢ univ by ext z; simp [S], Measure.prod_prod,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hne.symm]

/-- Zero lattice overlap of unregularized Euler transitions whenever
$u_1 + \Delta u_2 \neq \tilde{u}_1 + \Delta \tilde{u}_2$. -/
theorem inf_uldStepKernel_zero_posNoise_univ
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ Δ σ : ℝ)
    {u u' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hne : u.1 + Δ • u.2 ≠ u'.1 + Δ • u'.2) :
    (uldStepKernel b hb κ Δ 0 σ u ⊓ uldStepKernel b hb κ Δ 0 σ u') univ = 0 := by
  obtain ⟨S, hS, hμ, hν⟩ := mutuallySingular_uldStepKernel_zero_posNoise b hb κ Δ σ hne
  let μ := uldStepKernel b hb κ Δ 0 σ u
  let ν := uldStepKernel b hb κ Δ 0 σ u'
  have h1 : (μ ⊓ ν) S = 0 :=
    le_antisymm (((inf_le_left : μ ⊓ ν ≤ μ) S).trans_eq hμ) (bot_le : 0 ≤ (μ ⊓ ν) S)
  have h2 : (μ ⊓ ν) Sᶜ = 0 :=
    le_antisymm (((inf_le_right : μ ⊓ ν ≤ ν) Sᶜ).trans_eq hν) (bot_le : 0 ≤ (μ ⊓ ν) Sᶜ)
  rw [← union_compl_self S, measure_union disjoint_compl_right hS.compl, h1, h2, add_zero]

/-- Existence of starting states with mutually singular transitions and zero one-step overlap for
unregularized Euler dynamics on any nonempty Euclidean space (`[Nonempty ι]`). -/
theorem exists_mutuallySingular_uldStepKernel_zero_posNoise [Nonempty ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b) (κ Δ σ : ℝ) :
    ∃ u u' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (uldStepKernel b hb κ Δ 0 σ u) ⟂ₘ (uldStepKernel b hb κ Δ 0 σ u') ∧
        (uldStepKernel b hb κ Δ 0 σ u ⊓ uldStepKernel b hb κ Δ 0 σ u') univ = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (0, 0)
  let u' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (EuclideanSpace.single i₀ 1, 0)
  have hne : u.1 + Δ • u.2 ≠ u'.1 + Δ • u'.2 := by
    intro h; have hcoord := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i₀) h; simp [u, u'] at hcoord
  exact ⟨u, u', mutuallySingular_uldStepKernel_zero_posNoise b hb κ Δ σ hne,
    inf_uldStepKernel_zero_posNoise_univ b hb κ Δ σ hne⟩

end OverlapAndSingularity

end ProbabilityTheory
