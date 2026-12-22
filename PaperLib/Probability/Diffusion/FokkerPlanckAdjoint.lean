module

public import PaperLib.Probability.ReversibleDiffusion.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Euclidean Integration by Parts, Fokker–Planck $L^2(\mathbb{R}^d)$ Adjointness, and Gibbs–Boltzmann

Standard Lean axioms for whole-space Euclidean integration by parts, formal $L^2(\mathbb{R}^d)$
adjointness between the isotropic backward Kolmogorov generator and the Fokker–Planck (forward
Kolmogorov) operator, and stationary Gibbs–Boltzmann equilibrium for gradient-driven Langevin /
Smoluchowski diffusions on `EuclideanSpace ℝ (Fin d)`:

1. **Whole-space Euclidean integration by parts**: Fubini slicing along standard basis coordinates
   combined with one-dimensional improper fundamental theorem of calculus gives
   $\int_{\mathbb{R}^d} \partial_i f\,\mathrm{d}x = 0$ (`integral_eucPartial_eq_zero`), product
   integration by parts (`integral_mul_eucPartial_eq_neg`), divergence theorem on $\mathbb{R}^d$
   (`integral_eucDiv_eq_zero`, `integral_mul_eucDiv_eq_neg_inner_eucGrad`), and Green's first and
   second identities (`integral_mul_eucLaplacian_eq_neg_inner_eucGrad`,
   `integral_mul_eucLaplacian_symm`).
2. **Isotropic backward Kolmogorov and Fokker–Planck operators and $L^2(\mathbb{R}^d)$ duality**:
   definitions and algebraic properties of `backwardKolmogorovOp`
   $\mathcal{L}_{F, \sigma} u = \langle F, \nabla u \rangle + \frac{\sigma^2}{2} \Delta u$ and
   `isotropicFokkerPlanckOp`
   $\mathcal{L}^*_{F, \sigma} p = -\mathrm{div}(p F) + \frac{\sigma^2}{2} \Delta p$, total mass
   conservation `integral_isotropicFokkerPlanckOp_eq_zero`, and formal $L^2(\mathbb{R}^d)$ duality
   `integral_mul_isotropicFokkerPlanckOp_eq_backwardKolmogorovOp`.
3. **Gradient-driven Smoluchowski / Langevin diffusion and Gibbs–Boltzmann equilibrium**:
   unnormalized Gibbs–Boltzmann weight `gibbsBoltzmannUnnorm`
   $\pi_{V, \sigma}(x) = \exp(-\frac{2}{\sigma^2} V(x))$, partition function
   `gibbsBoltzmannPartition`, normalized equilibrium density `gibbsBoltzmannDensity`, measure
   identification with `lebesgueDensityMeasure`, vanishing probability current
   `gibbsBoltzmannUnnorm_probabilityCurrent_eq_zero`, pointwise Fokker–Planck stationarity
   `isotropicFokkerPlanckOp_gibbsBoltzmannUnnorm_eq_zero` and
   `isotropicFokkerPlanckOp_gibbsBoltzmannDensity_eq_zero`, and generator coincidence
   `backwardKolmogorovOp_eq_divFormGenerator_gibbsBoltzmann` with `divFormGenerator`.
4. **Concrete benchmarks and non-vacuity**: one-dimensional harmonic potential
   `gaussianPotential1D` with exact partition function $\sqrt{\pi}$, pointwise stationarity,
   and a non-trivial adjoint pairing witness (`gaussian1D_adjoint_pairing_witness`), together with
   the counterexample `arctanPotential1D` showing that `integral_eucPartial_eq_zero` fails when
   $f \notin L^1(\mathbb{R}^d)$ (`not_integrable_arctanPotential1D`).

## Main declarations

* `ProbabilityTheory.integral_eucPartial_eq_zero`,
  `ProbabilityTheory.integral_mul_eucPartial_eq_neg`,
  `ProbabilityTheory.integral_eucDiv_eq_zero`,
  `ProbabilityTheory.integral_eucDiv_eq_zero_of_integrable`,
  `ProbabilityTheory.integral_mul_eucDiv_eq_neg_inner_eucGrad`,
  `ProbabilityTheory.integral_mul_eucDiv_eq_neg_inner_eucGrad_of_norm_integrable`,
  `ProbabilityTheory.integral_eucLaplacian_eq_zero`,
  `ProbabilityTheory.integral_mul_eucLaplacian_eq_neg_inner_eucGrad`,
  `ProbabilityTheory.integral_mul_eucLaplacian_symm`: whole-space Euclidean integration by parts,
  divergence identities, and Green's first and second identities.
* `ProbabilityTheory.backwardKolmogorovOp`, `ProbabilityTheory.isotropicFokkerPlanckOp`,
  `ProbabilityTheory.integral_isotropicFokkerPlanckOp_eq_zero`,
  `ProbabilityTheory.integral_mul_isotropicFokkerPlanckOp_eq_backwardKolmogorovOp`: isotropic
  backward Kolmogorov and Fokker–Planck operators, mass conservation, and $L^2(\mathbb{R}^d)$
  adjointness.
* `ProbabilityTheory.gibbsBoltzmannUnnorm`, `ProbabilityTheory.gibbsBoltzmannPartition`,
  `ProbabilityTheory.gibbsBoltzmannDensity`,
  `ProbabilityTheory.lebesgueDensityMeasure_gibbsBoltzmannUnnorm_eq`,
  `ProbabilityTheory.isProbabilityMeasure_lebesgueDensityMeasure_gibbsBoltzmannUnnorm`,
  `ProbabilityTheory.eucGrad_gibbsBoltzmannUnnorm`,
  `ProbabilityTheory.gibbsBoltzmannUnnorm_probabilityCurrent_eq_zero`,
  `ProbabilityTheory.gibbsBoltzmannDensity_probabilityCurrent_eq_zero`,
  `ProbabilityTheory.isotropicFokkerPlanckOp_gibbsBoltzmannUnnorm_eq_zero`,
  `ProbabilityTheory.isotropicFokkerPlanckOp_gibbsBoltzmannDensity_eq_zero`,
  `ProbabilityTheory.backwardKolmogorovOp_eq_divFormGenerator_gibbsBoltzmann`: Gibbs–Boltzmann
  equilibrium weights, vanishing probability current, pointwise Fokker–Planck stationarity, and
  symmetric divergence-form generator bridge.
* `ProbabilityTheory.gaussianPotential1D`,
  `ProbabilityTheory.gibbsBoltzmannPartition_gaussianPotential1D`,
  `ProbabilityTheory.isotropicFokkerPlanckOp_gaussianPotential1D_eq_zero`,
  `ProbabilityTheory.gaussian1D_adjoint_pairing_witness`,
  `ProbabilityTheory.arctanPotential1D`,
  `ProbabilityTheory.integral_eucPartial_arctanPotential1D_ne_zero`,
  `ProbabilityTheory.not_integrable_arctanPotential1D`: harmonic Gaussian positive benchmark and
  arctangent integrability counterexample.

## References

* Jorge M. Ramirez, Juan M. Restrepo, Valerio Lucarini, David Weston, *Probabilistic Measures
  for Biological Adaptation and Resilience*, arXiv:2307.06974 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Whole-Space Euclidean Integration by Parts -/

section EuclideanIntegrationByParts

variable {d : ℕ}

private lemma integrable_finset_sum_euc {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_euc {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_euc s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_euc {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def coordSplitEquiv {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)

private lemma measurePreserving_coordSplitEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (coordSplitEquiv i) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))

private lemma coordSplitEquiv_symm_apply {n : ℕ} (i : Fin (n + 1))
    (t : ℝ) (y : Fin n → ℝ) :
    (coordSplitEquiv i).symm (t, y) =
      WithLp.toLp 2 (i.insertNth 0 y) + t • EuclideanSpace.single i 1 := by
  ext j
  simp only [coordSplitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj
    simp
  · obtain ⟨k, hk⟩ := j.exists_succAbove_eq hj
    rw [← hk]
    simp

private lemma hasDerivAt_coordSplitFiber {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f ((coordSplitEquiv i).symm (s, y)))
      (eucPartial i f ((coordSplitEquiv i).symm (t, y))) t := by
  let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (i.insertNth 0 y)
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i 1
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
    simpa [v] using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hdiff : HasFDerivAt f (fderiv ℝ f ((coordSplitEquiv i).symm (t, y)))
      ((coordSplitEquiv i).symm (t, y)) :=
    ((hf.contDiffAt (x := (coordSplitEquiv i).symm (t, y))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hline' : HasDerivAt (fun s : ℝ ↦ (coordSplitEquiv i).symm (s, y)) v t :=
    hline.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ coordSplitEquiv_symm_apply i s y)
  exact (hdiff.comp_hasDerivAt t hline').congr_deriv (by simp [eucPartial_apply, v])

/-- Vanishing of the whole-space Lebesgue integral of a coordinate partial derivative
$\int_{\mathbb{R}^d} \partial_i f(x)\,\mathrm{d}x = 0$ when $f \in C^1(\mathbb{R}^d) \cap
L^1(\mathbb{R}^d)$ and $\partial_i f \in L^1(\mathbb{R}^d)$. -/
theorem integral_eucPartial_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ} (i : Fin d)
    (hf : ContDiff ℝ 1 f) (hf_int : Integrable f volume)
    (hpartial_int : Integrable (eucPartial i f) volume) :
    ∫ x, eucPartial i f x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, (Nat.succ_pred_eq_of_pos (Fin.pos i)).symm⟩
  have he_symm : MeasurePreserving (coordSplitEquiv i).symm volume volume :=
    (measurePreserving_coordSplitEquiv i).symm
  have hf_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f ((coordSplitEquiv i).symm p)) volume :=
    (he_symm.integrable_comp_emb (coordSplitEquiv i).symm.measurableEmbedding).mpr hf_int
  have hp_prod :
      Integrable (fun p : ℝ × (Fin n → ℝ) ↦ eucPartial i f ((coordSplitEquiv i).symm p)) volume :=
    (he_symm.integrable_comp_emb (coordSplitEquiv i).symm.measurableEmbedding).mpr hpartial_int
  rw [← he_symm.integral_comp', Measure.volume_eq_prod, integral_prod_symm _ hp_prod]
  have hfiber_zero :
      ∀ᵐ y : Fin n → ℝ ∂volume, ∫ t : ℝ, eucPartial i f ((coordSplitEquiv i).symm (t, y)) = 0 := by
    filter_upwards [hf_prod.prod_left_ae, hp_prod.prod_left_ae] with y hfy hpy
    exact integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_coordSplitFiber hf i y) hpy hfy
  rw [integral_congr_ae hfiber_zero, integral_zero]

/-- Coordinatewise integration by parts on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} u(x)\,\partial_i v(x)\,\mathrm{d}x =
-\int_{\mathbb{R}^d} \partial_i u(x)\,v(x)\,\mathrm{d}x$. -/
theorem integral_mul_eucPartial_eq_neg {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (i : Fin d) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (huv : Integrable (fun x ↦ u x * v x) volume)
    (hu'v : Integrable (fun x ↦ eucPartial i u x * v x) volume)
    (huv' : Integrable (fun x ↦ u x * eucPartial i v x) volume) :
    ∫ x, u x * eucPartial i v x = - ∫ x, eucPartial i u x * v x := by
  have hprod_eq : eucPartial i (fun y ↦ u y * v y) =
      fun x ↦ eucPartial i u x * v x + u x * eucPartial i v x := by
    ext x
    exact eucPartial_mul i
      ((hu.contDiffAt (x := x)).differentiableAt one_ne_zero)
      ((hv.contDiffAt (x := x)).differentiableAt one_ne_zero)
  have h0 : ∫ x, eucPartial i (fun y ↦ u y * v y) x = 0 := by
    refine integral_eucPartial_eq_zero i (hu.mul hv) huv ?_
    rw [hprod_eq]
    exact hu'v.add huv'
  rw [hprod_eq, integral_add hu'v huv'] at h0
  linarith

/-- Divergence theorem on $\mathbb{R}^d$: $\int_{\mathbb{R}^d} \mathrm{div}\,F(x)\,\mathrm{d}x = 0$
when each component $F_i$ and partial $\partial_i F_i$ is integrable. -/
theorem integral_eucDiv_eq_zero {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (hF_int : ∀ i : Fin d, Integrable (fun x ↦ F x i) volume)
    (hF_div_int : ∀ i : Fin d, Integrable (eucPartial i (fun x ↦ F x i)) volume) :
    ∫ x, eucDiv F x = 0 := by
  simp_rw [eucDiv_apply]
  rw [integral_finset_sum_euc Finset.univ fun i _ ↦ hF_div_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact integral_eucPartial_eq_zero i (hF i) (hF_int i) (hF_div_int i)

/-- Divergence theorem on $\mathbb{R}^d$ when $F : \mathbb{R}^d \to \mathbb{R}^d$ is Bochner
integrable. -/
theorem integral_eucDiv_eq_zero_of_integrable
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (hF_int : Integrable F volume)
    (hF_div_int : ∀ i : Fin d, Integrable (eucPartial i (fun x ↦ F x i)) volume) :
    ∫ x, eucDiv F x = 0 := by
  refine integral_eucDiv_eq_zero hF (fun i ↦ ?_) hF_div_int
  refine hF_int.norm.mono' ((hF i).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact PiLp.norm_apply_le (F x) i

/-- Divergence integration by parts on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} u(x)\,\mathrm{div}\,F(x)\,\mathrm{d}x =
-\int_{\mathbb{R}^d} \langle \nabla u(x), F(x) \rangle\,\mathrm{d}x$. -/
theorem integral_mul_eucDiv_eq_neg_inner_eucGrad {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 1 u) (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (huF : ∀ i : Fin d, Integrable (fun x ↦ u x * F x i) volume)
    (hgraduF : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i u x * F x i) volume)
    (hudivF : ∀ i : Fin d, Integrable (fun x ↦ u x * eucPartial i (fun y ↦ F y i) x) volume) :
    ∫ x, u x * eucDiv F x = - ∫ x, ⟪eucGrad u x, F x⟫ := by
  have hlhs : (fun x ↦ u x * eucDiv F x) =
      fun x ↦ ∑ i : Fin d, u x * eucPartial i (fun y ↦ F y i) x := by
    ext x; rw [eucDiv_apply, Finset.mul_sum]
  have hrhs : (fun x ↦ ⟪eucGrad u x, F x⟫) =
      fun x ↦ ∑ i : Fin d, eucPartial i u x * F x i := by
    ext x; exact inner_eucGrad_eq_sum u x (F x)
  rw [hlhs, hrhs, integral_finset_sum_euc Finset.univ fun i _ ↦ hudivF i,
    integral_finset_sum_euc Finset.univ fun i _ ↦ hgraduF i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_mul_eucPartial_eq_neg i hu (hF i) (huF i) (hgraduF i) (hudivF i)

/-- Divergence integration by parts under norm-product integrability bounds
$\|u\|\,\|F\|, \|\nabla u\|\,\|F\| \in L^1(\mathbb{R}^d)$. -/
theorem integral_mul_eucDiv_eq_neg_inner_eucGrad_of_norm_integrable
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 1 u) (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (huF_norm : Integrable (fun x ↦ ‖u x‖ * ‖F x‖) volume)
    (hgraduF_norm : Integrable (fun x ↦ ‖eucGrad u x‖ * ‖F x‖) volume)
    (hudivF : ∀ i : Fin d, Integrable (fun x ↦ u x * eucPartial i (fun y ↦ F y i) x) volume) :
    ∫ x, u x * eucDiv F x = - ∫ x, ⟪eucGrad u x, F x⟫ := by
  refine integral_mul_eucDiv_eq_neg_inner_eucGrad hu hF (fun i ↦ ?_) (fun i ↦ ?_) hudivF
  · refine huF_norm.mono' ((hu.continuous.mul (hF i).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (F x) i) (norm_nonneg _)
  · refine hgraduF_norm.mono'
      (((continuous_eucPartial hu i).mul (hF i).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← eucGrad_coord u x i, ← Real.norm_eq_abs]
    exact mul_le_mul (PiLp.norm_apply_le (eucGrad u x) i)
      (PiLp.norm_apply_le (F x) i) (abs_nonneg _) (norm_nonneg _)

/-- Vanishing of the whole-space integral of the Euclidean Laplacian:
$\int_{\mathbb{R}^d} \Delta v(x)\,\mathrm{d}x = 0$. -/
theorem integral_eucLaplacian_eq_zero {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 2 v)
    (hgrad : ∀ i : Fin d, Integrable (eucPartial i v) volume)
    (hhess : ∀ i : Fin d, Integrable (eucHessian i i v) volume) :
    ∫ x, eucLaplacian v x = 0 := by
  have heq : eucLaplacian v = eucDiv (eucGrad v) := funext (eucLaplacian_eq_eucDiv_eucGrad v)
  rw [heq]
  refine integral_eucDiv_eq_zero (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · have hcoord : (fun x ↦ eucGrad v x i) = eucPartial i v := funext fun x ↦ eucGrad_coord v x i
    rw [hcoord]
    exact contDiff_one_eucPartial hv i
  · simpa only [eucGrad_coord] using hgrad i
  · have hcoord : (fun x ↦ eucGrad v x i) = eucPartial i v := funext fun x ↦ eucGrad_coord v x i
    rw [hcoord]
    exact hhess i

/-- Green's first identity on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} u(x)\,\Delta v(x)\,\mathrm{d}x =
-\int_{\mathbb{R}^d} \langle \nabla u(x), \nabla v(x) \rangle\,\mathrm{d}x$. -/
theorem integral_mul_eucLaplacian_eq_neg_inner_eucGrad {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (huv' : ∀ i : Fin d, Integrable (fun x ↦ u x * eucPartial i v x) volume)
    (hu'v' : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i u x * eucPartial i v x) volume)
    (huLv : ∀ i : Fin d, Integrable (fun x ↦ u x * eucHessian i i v x) volume) :
    ∫ x, u x * eucLaplacian v x = - ∫ x, ⟪eucGrad u x, eucGrad v x⟫ := by
  have hlap : (fun x ↦ u x * eucLaplacian v x) = fun x ↦ u x * eucDiv (eucGrad v) x := by
    ext x; rw [eucLaplacian_eq_eucDiv_eucGrad]
  rw [hlap]
  refine integral_mul_eucDiv_eq_neg_inner_eucGrad hu (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_)
  · have hcoord : (fun x ↦ eucGrad v x i) = eucPartial i v := funext fun x ↦ eucGrad_coord v x i
    rw [hcoord]
    exact contDiff_one_eucPartial hv i
  · simpa only [eucGrad_coord] using huv' i
  · simpa only [eucGrad_coord] using hu'v' i
  · have hcoord : (fun y ↦ eucGrad v y i) = eucPartial i v := funext fun y ↦ eucGrad_coord v y i
    rw [hcoord]
    exact huLv i

/-- Green's second identity (self-adjointness of $\Delta$ on $L^2(\mathbb{R}^d)$):
$\int_{\mathbb{R}^d} u(x)\,\Delta v(x)\,\mathrm{d}x =
\int_{\mathbb{R}^d} \Delta u(x)\,v(x)\,\mathrm{d}x$. -/
theorem integral_mul_eucLaplacian_symm {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huv' : ∀ i : Fin d, Integrable (fun x ↦ u x * eucPartial i v x) volume)
    (hvu' : ∀ i : Fin d, Integrable (fun x ↦ v x * eucPartial i u x) volume)
    (hu'v' : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i u x * eucPartial i v x) volume)
    (huLv : ∀ i : Fin d, Integrable (fun x ↦ u x * eucHessian i i v x) volume)
    (hvLu : ∀ i : Fin d, Integrable (fun x ↦ eucHessian i i u x * v x) volume) :
    ∫ x, u x * eucLaplacian v x = ∫ x, eucLaplacian u x * v x := by
  have hv'u' : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i v x * eucPartial i u x) volume :=
    fun i ↦ by simpa only [mul_comm] using hu'v' i
  have hvLu' : ∀ i : Fin d, Integrable (fun x ↦ v x * eucHessian i i u x) volume :=
    fun i ↦ by simpa only [mul_comm] using hvLu i
  rw [integral_mul_eucLaplacian_eq_neg_inner_eucGrad (hu.of_le (by norm_num)) hv huv' hu'v' huLv]
  have h2 := integral_mul_eucLaplacian_eq_neg_inner_eucGrad (hv.of_le (by norm_num)) hu
    hvu' hv'u' hvLu'
  have hcomm : (fun x ↦ v x * eucLaplacian u x) = fun x ↦ eucLaplacian u x * v x :=
    funext fun x ↦ mul_comm _ _
  have hinner : (fun x ↦ ⟪eucGrad v x, eucGrad u x⟫) = fun x ↦ ⟪eucGrad u x, eucGrad v x⟫ :=
    funext fun x ↦ real_inner_comm _ _
  rw [hcomm, hinner] at h2
  linarith

end EuclideanIntegrationByParts

/-! ### 2. Isotropic Backward Kolmogorov & Fokker–Planck Operators and $L^2$ Duality -/

section KolmogorovAndFokkerPlanck

variable {d : ℕ}

/-- Backward Kolmogorov generator
$\mathcal{L}_{F, \sigma} u(x) = \langle F(x), \nabla u(x) \rangle + \frac{\sigma^2}{2} \Delta u(x)$
associated with the isotropic Itô diffusion
$\mathrm{d}X_t = F(X_t)\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$. -/
def backwardKolmogorovOp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪F x, eucGrad u x⟫ + (σ ^ 2 / 2) * eucLaplacian u x

/-- Definitional unfolding of `ProbabilityTheory.backwardKolmogorovOp`. -/
theorem backwardKolmogorovOp_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    backwardKolmogorovOp F σ u =
      fun x ↦ ⟪F x, eucGrad u x⟫ + (σ ^ 2 / 2) * eucLaplacian u x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.backwardKolmogorovOp`. -/
@[simp, grind =]
theorem backwardKolmogorovOp_apply (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    backwardKolmogorovOp F σ u x =
      ⟪F x, eucGrad u x⟫ + (σ ^ 2 / 2) * eucLaplacian u x := rfl

/-- Constant functions belong to the kernel of `backwardKolmogorovOp`. -/
theorem backwardKolmogorovOp_const (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    backwardKolmogorovOp F σ (fun _ ↦ c) x = 0 := by
  simp [backwardKolmogorovOp]

private lemma eucGrad_add {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucGrad (fun y ↦ u y + v y) x = eucGrad u x + eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_add_left, inner_eucGrad, inner_eucGrad, inner_eucGrad]
  change fderiv ℝ (u + v) x w = fderiv ℝ u x w + fderiv ℝ v x w
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, add_apply]

private lemma eucGrad_const_smul {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    eucGrad (fun y ↦ c * u y) x = c • eucGrad u x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_smul_left, inner_eucGrad, inner_eucGrad, RCLike.conj_to_real]
  change fderiv ℝ (c • u) x w = c * fderiv ℝ u x w
  rw [(hu.hasFDerivAt.const_smul c).fderiv, smul_apply, smul_eq_mul]

private lemma eucLaplacian_add {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    eucLaplacian (fun y ↦ u y + v y) x = eucLaplacian u x + eucLaplacian v x := by
  simp only [eucLaplacian_apply, eucHessian_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : eucPartial i (fun y ↦ u y + v y) = fun y ↦ eucPartial i u y + eucPartial i v y := by
    ext y
    exact eucPartial_add i
      ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))
      ((hv.contDiffAt (x := y)).differentiableAt (by norm_num))
  rw [hp]
  exact eucPartial_add i
    (((contDiff_one_eucPartial hu i).contDiffAt (x := x)).differentiableAt one_ne_zero)
    (((contDiff_one_eucPartial hv i).contDiffAt (x := x)).differentiableAt one_ne_zero)

private lemma eucLaplacian_const_smul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : ContDiff ℝ 2 u) :
    eucLaplacian (fun y ↦ c * u y) x = c * eucLaplacian u x := by
  simp only [eucLaplacian_apply, eucHessian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : eucPartial i (fun y ↦ c * u y) = fun y ↦ c * eucPartial i u y := by
    ext y
    have h1 := eucPartial_mul i (differentiableAt_const c)
      ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))
    simpa [eucPartial_apply] using h1
  rw [hp]
  have h2 := eucPartial_mul i (differentiableAt_const c)
    (((contDiff_one_eucPartial hu i).contDiffAt (x := x)).differentiableAt one_ne_zero)
  simpa [eucPartial_apply] using h2

/-- Additivity of `backwardKolmogorovOp` on $C^2(\mathbb{R}^d)$. -/
theorem backwardKolmogorovOp_add (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    backwardKolmogorovOp F σ (fun y ↦ u y + v y) x =
      backwardKolmogorovOp F σ u x + backwardKolmogorovOp F σ v x := by
  have hdu : DifferentiableAt ℝ u x := (hu.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ v x := (hv.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [backwardKolmogorovOp_apply, eucGrad_add hdu hdv, eucLaplacian_add hu hv, inner_add_right]
  simp only [backwardKolmogorovOp_apply]
  ring

/-- Scalar homogeneity of `backwardKolmogorovOp` on $C^2(\mathbb{R}^d)$. -/
theorem backwardKolmogorovOp_smul (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    backwardKolmogorovOp F σ (fun y ↦ c * u y) x = c * backwardKolmogorovOp F σ u x := by
  have hdu : DifferentiableAt ℝ u x := (hu.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [backwardKolmogorovOp_apply, eucGrad_const_smul c hdu, eucLaplacian_const_smul c hu,
    inner_smul_right]
  simp only [backwardKolmogorovOp_apply]
  ring

/-- Continuity of `backwardKolmogorovOp F σ u` when `F` is continuous and
$u \in C^2(\mathbb{R}^d)$. -/
theorem continuous_backwardKolmogorovOp {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Continuous F) (σ : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (backwardKolmogorovOp F σ u) :=
  (hF.inner (continuous_eucGrad (hu.of_le (by norm_num)))).add
    (continuous_const.mul (continuous_eucLaplacian hu))

/-- Isotropic Fokker–Planck (forward Kolmogorov) operator
$\mathcal{L}^*_{F, \sigma} p(x) = -\mathrm{div}(p F)(x) + \frac{\sigma^2}{2} \Delta p(x)$
associated with the isotropic Itô diffusion
$\mathrm{d}X_t = F(X_t)\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$. -/
def isotropicFokkerPlanckOp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  - eucDiv (fun y ↦ p y • F y) x + (σ ^ 2 / 2) * eucLaplacian p x

/-- Definitional unfolding of `ProbabilityTheory.isotropicFokkerPlanckOp`. -/
theorem isotropicFokkerPlanckOp_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    isotropicFokkerPlanckOp F σ p =
      fun x ↦ - eucDiv (fun y ↦ p y • F y) x + (σ ^ 2 / 2) * eucLaplacian p x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.isotropicFokkerPlanckOp`. -/
@[simp, grind =]
theorem isotropicFokkerPlanckOp_apply (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicFokkerPlanckOp F σ p x =
      - eucDiv (fun y ↦ p y • F y) x + (σ ^ 2 / 2) * eucLaplacian p x := rfl

private lemma eucDiv_add_smul {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    eucDiv (fun y ↦ (p y + q y) • F y) x =
      eucDiv (fun y ↦ p y • F y) x + eucDiv (fun y ↦ q y • F y) x := by
  simp only [eucDiv_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun y ↦ (p y + q y) * F y i) = fun y ↦ p y * F y i + q y * F y i :=
    funext fun y ↦ add_mul _ _ _
  rw [hcomp]
  exact eucPartial_add i (hp.fun_mul (hF i)) (hq.fun_mul (hF i))

private lemma eucDiv_const_smul {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ)
    (hp : DifferentiableAt ℝ p x)
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    eucDiv (fun y ↦ (c * p y) • F y) x = c * eucDiv (fun y ↦ p y • F y) x := by
  simp only [eucDiv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun y ↦ c * p y * F y i) = fun y ↦ c * (p y * F y i) :=
    funext fun y ↦ mul_assoc _ _ _
  rw [hcomp]
  have h1 := eucPartial_mul i (differentiableAt_const c) (hp.fun_mul (hF i))
  simpa [eucPartial_apply] using h1

/-- Additivity of `isotropicFokkerPlanckOp` on $C^2(\mathbb{R}^d)$ when $F$ is componentwise
$C^1$. -/
theorem isotropicFokkerPlanckOp_add {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (σ : ℝ) {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicFokkerPlanckOp F σ (fun y ↦ p y + q y) x =
      isotropicFokkerPlanckOp F σ p x + isotropicFokkerPlanckOp F σ q x := by
  have hdp : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hdq : DifferentiableAt ℝ q x := (hq.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hdF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x :=
    fun i ↦ ((hF i).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [isotropicFokkerPlanckOp_apply, eucDiv_add_smul hdp hdq hdF, eucLaplacian_add hp hq]
  simp only [isotropicFokkerPlanckOp_apply]
  ring

/-- Scalar homogeneity of `isotropicFokkerPlanckOp` on $C^2(\mathbb{R}^d)$ when $F$ is
componentwise $C^1$. -/
theorem isotropicFokkerPlanckOp_smul {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (σ c : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicFokkerPlanckOp F σ (fun y ↦ c * p y) x = c * isotropicFokkerPlanckOp F σ p x := by
  have hdp : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hdF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x :=
    fun i ↦ ((hF i).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [isotropicFokkerPlanckOp_apply, eucDiv_const_smul c hdp hdF, eucLaplacian_const_smul c hp]
  simp only [isotropicFokkerPlanckOp_apply]
  ring

/-- Continuity of `isotropicFokkerPlanckOp F σ p` when $F$ is componentwise $C^1$ and
$p \in C^2(\mathbb{R}^d)$. -/
theorem continuous_isotropicFokkerPlanckOp
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (σ : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 2 p) :
    Continuous (isotropicFokkerPlanckOp F σ p) := by
  have hdiv : Continuous (eucDiv (fun y ↦ p y • F y)) := by
    rw [eucDiv_def]
    refine continuous_finset_sum_euc Finset.univ fun i _ ↦ ?_
    have hcomp : (fun y ↦ (p y • F y) i) = fun y ↦ p y * F y i := rfl
    rw [hcomp]
    exact continuous_eucPartial ((hp.of_le (by norm_num)).mul (hF i)) i
  exact hdiv.neg.add (continuous_const.mul (continuous_eucLaplacian hp))

/-- Total mass conservation for the isotropic Fokker–Planck operator:
$\int_{\mathbb{R}^d} \mathcal{L}^*_{F, \sigma} p(x)\,\mathrm{d}x = 0$. -/
theorem integral_isotropicFokkerPlanckOp_eq_zero
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (σ : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (hpF : ∀ i : Fin d, Integrable (fun x ↦ p x * F x i) volume)
    (hdiv_pF : ∀ i : Fin d, Integrable (eucPartial i (fun x ↦ p x * F x i)) volume)
    (hgrad_p : ∀ i : Fin d, Integrable (eucPartial i p) volume)
    (hhess_p : ∀ i : Fin d, Integrable (eucHessian i i p) volume) :
    ∫ x, isotropicFokkerPlanckOp F σ p x = 0 := by
  have hdiv_int : Integrable (eucDiv (fun y ↦ p y • F y)) volume := by
    rw [eucDiv_def]
    exact integrable_finset_sum_euc Finset.univ fun i _ ↦ hdiv_pF i
  have hlap_int : Integrable (eucLaplacian p) volume := by
    rw [eucLaplacian_def]
    exact integrable_finset_sum_euc Finset.univ fun i _ ↦ hhess_p i
  have hdiv_zero : ∫ x, eucDiv (fun y ↦ p y • F y) x = 0 :=
    integral_eucDiv_eq_zero
      (fun i ↦ (hp.of_le (by norm_num)).mul (hF i)) hpF hdiv_pF
  have hlap_zero : ∫ x, eucLaplacian p x = 0 :=
    integral_eucLaplacian_eq_zero hp hgrad_p hhess_p
  simp_rw [isotropicFokkerPlanckOp_apply]
  rw [integral_add (f := fun x ↦ -eucDiv (fun y ↦ p y • F y) x)
      hdiv_int.neg (hlap_int.const_mul _),
    integral_neg, integral_const_mul, hdiv_zero, hlap_zero]
  ring

/-- Formal $L^2(\mathbb{R}^d)$ adjointness of the backward Kolmogorov and isotropic Fokker–Planck
operators:
$\int_{\mathbb{R}^d} u(x)\,\mathcal{L}^*_{F, \sigma} p(x)\,\mathrm{d}x =
\int_{\mathbb{R}^d} \mathcal{L}_{F, \sigma} u(x)\,p(x)\,\mathrm{d}x$. -/
theorem integral_mul_isotropicFokkerPlanckOp_eq_backwardKolmogorovOp
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (σ : ℝ) {u p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 p)
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (hupF : ∀ i : Fin d, Integrable (fun x ↦ u x * (p x * F x i)) volume)
    (hu'pF : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i u x * (p x * F x i)) volume)
    (hupF' : ∀ i : Fin d, Integrable (fun x ↦ u x * eucPartial i (fun y ↦ p y * F y i) x) volume)
    (hup' : ∀ i : Fin d, Integrable (fun x ↦ u x * eucPartial i p x) volume)
    (hpu' : ∀ i : Fin d, Integrable (fun x ↦ p x * eucPartial i u x) volume)
    (hu'p' : ∀ i : Fin d, Integrable (fun x ↦ eucPartial i u x * eucPartial i p x) volume)
    (huLp : ∀ i : Fin d, Integrable (fun x ↦ u x * eucHessian i i p x) volume)
    (hLup : ∀ i : Fin d, Integrable (fun x ↦ eucHessian i i u x * p x) volume) :
    ∫ x, u x * isotropicFokkerPlanckOp F σ p x = ∫ x, backwardKolmogorovOp F σ u x * p x := by
  have hint_udiv : Integrable (fun x ↦ u x * eucDiv (fun y ↦ p y • F y) x) volume := by
    have heq : (fun x ↦ u x * eucDiv (fun y ↦ p y • F y) x) =
        fun x ↦ ∑ i : Fin d, u x * eucPartial i (fun y ↦ p y * F y i) x := by
      ext x; rw [eucDiv_apply, Finset.mul_sum]; rfl
    rw [heq]
    exact integrable_finset_sum_euc Finset.univ fun i _ ↦ hupF' i
  have hint_uLp : Integrable (fun x ↦ u x * eucLaplacian p x) volume := by
    have heq : (fun x ↦ u x * eucLaplacian p x) =
        fun x ↦ ∑ i : Fin d, u x * eucHessian i i p x := by
      ext x; rw [eucLaplacian_apply, Finset.mul_sum]
    rw [heq]
    exact integrable_finset_sum_euc Finset.univ fun i _ ↦ huLp i
  have hint_drift : Integrable (fun x ↦ ⟪F x, eucGrad u x⟫ * p x) volume := by
    have heq : (fun x ↦ ⟪F x, eucGrad u x⟫ * p x) =
        fun x ↦ ∑ i : Fin d, eucPartial i u x * (p x * F x i) := by
      ext x
      rw [real_inner_comm, inner_eucGrad_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact integrable_finset_sum_euc Finset.univ fun i _ ↦ hu'pF i
  have hint_Lup : Integrable (fun x ↦ eucLaplacian u x * p x) volume := by
    have heq : (fun x ↦ eucLaplacian u x * p x) =
        fun x ↦ ∑ i : Fin d, eucHessian i i u x * p x := by
      ext x; rw [eucLaplacian_apply, Finset.sum_mul]
    rw [heq]
    exact integrable_finset_sum_euc Finset.univ fun i _ ↦ hLup i
  have hadv : - ∫ x, u x * eucDiv (fun y ↦ p y • F y) x = ∫ x, ⟪F x, eucGrad u x⟫ * p x := by
    have hdiv := integral_mul_eucDiv_eq_neg_inner_eucGrad (F := fun y ↦ p y • F y)
      (hu.of_le (by norm_num)) (fun i ↦ (hp.of_le (by norm_num)).mul (hF i)) hupF hu'pF hupF'
    rw [hdiv, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right, real_inner_comm]
    ring
  have hdiff : ∫ x, u x * eucLaplacian p x = ∫ x, eucLaplacian u x * p x :=
    integral_mul_eucLaplacian_symm hu hp hup' hpu' hu'p' huLp hLup
  have hlhs_congr : ∫ x, u x * isotropicFokkerPlanckOp F σ p x =
      ∫ x, (- (u x * eucDiv (fun y ↦ p y • F y) x) +
        (σ ^ 2 / 2) * (u x * eucLaplacian p x)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [isotropicFokkerPlanckOp_apply]
    ring
  have hrhs_congr : ∫ x, backwardKolmogorovOp F σ u x * p x =
      ∫ x, (⟪F x, eucGrad u x⟫ * p x + (σ ^ 2 / 2) * (eucLaplacian u x * p x)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [backwardKolmogorovOp_apply]
    ring
  rw [hlhs_congr, hrhs_congr,
    integral_add (f := fun x ↦ - (u x * eucDiv (fun y ↦ p y • F y) x))
      hint_udiv.neg (hint_uLp.const_mul _),
    integral_neg, integral_const_mul, hadv, hdiff,
    integral_add hint_drift (hint_Lup.const_mul _), integral_const_mul]

end KolmogorovAndFokkerPlanck

/-! ### 3. Gradient-Driven Smoluchowski / Langevin Diffusion & Gibbs–Boltzmann Equilibrium -/

section GibbsBoltzmannEquilibrium

variable {d : ℕ}

/-- Unnormalized Gibbs–Boltzmann weight
$\pi_{V, \sigma}(x) = \exp\!\bigl(-\frac{2}{\sigma^2} V(x)\bigr)$
for potential $V \colon \mathbb{R}^d \to \mathbb{R}$ and noise amplitude $\sigma \in \mathbb{R}$. -/
def gibbsBoltzmannUnnorm (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (- (2 / σ ^ 2) * V x)

/-- Definitional unfolding of `ProbabilityTheory.gibbsBoltzmannUnnorm`. -/
theorem gibbsBoltzmannUnnorm_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    gibbsBoltzmannUnnorm V σ = fun x ↦ Real.exp (- (2 / σ ^ 2) * V x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gibbsBoltzmannUnnorm`. -/
@[simp, grind =]
theorem gibbsBoltzmannUnnorm_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsBoltzmannUnnorm V σ x = Real.exp (- (2 / σ ^ 2) * V x) := rfl

/-- Strict positivity of `gibbsBoltzmannUnnorm V σ x`. -/
theorem gibbsBoltzmannUnnorm_pos (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < gibbsBoltzmannUnnorm V σ x :=
  Real.exp_pos _

/-- Continuity of `gibbsBoltzmannUnnorm V σ` when $V$ is continuous. -/
theorem continuous_gibbsBoltzmannUnnorm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Continuous V) (σ : ℝ) :
    Continuous (gibbsBoltzmannUnnorm V σ) :=
  Real.continuous_exp.comp (continuous_const.mul hV)

/-- Smoothness of `gibbsBoltzmannUnnorm V σ` when $V \in C^n(\mathbb{R}^d)$. -/
theorem contDiff_gibbsBoltzmannUnnorm {n : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ n V) (σ : ℝ) :
    ContDiff ℝ n (gibbsBoltzmannUnnorm V σ) :=
  Real.contDiff_exp.comp (contDiff_const.mul hV)

/-- Gibbs–Boltzmann partition function
$Z_{V, \sigma} = \int_{\mathbb{R}^d} \exp\!\bigl(-\frac{2}{\sigma^2} V(x)\bigr)\,\mathrm{d}x$. -/
def gibbsBoltzmannPartition (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) : ℝ :=
  ∫ x, gibbsBoltzmannUnnorm V σ x

/-- Definitional unfolding of `ProbabilityTheory.gibbsBoltzmannPartition`. -/
theorem gibbsBoltzmannPartition_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    gibbsBoltzmannPartition V σ = ∫ x, gibbsBoltzmannUnnorm V σ x := rfl

/-- Strict positivity of `gibbsBoltzmannPartition V σ` when $V$ is continuous and
$\exp(-\frac{2}{\sigma^2} V)$ is Lebesgue-integrable. -/
theorem gibbsBoltzmannPartition_pos {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : Continuous V) (σ : ℝ) (hZ : Integrable (gibbsBoltzmannUnnorm V σ) volume) :
    0 < gibbsBoltzmannPartition V σ :=
  integral_pos_of_continuous_pos (continuous_gibbsBoltzmannUnnorm hV_cont σ)
    (gibbsBoltzmannUnnorm_pos V σ) hZ

/-- Normalized Gibbs–Boltzmann equilibrium density
$\rho_{V, \sigma}(x) = Z_{V, \sigma}^{-1} \exp\!\bigl(-\frac{2}{\sigma^2} V(x)\bigr)$. -/
def gibbsBoltzmannDensity (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gibbsBoltzmannPartition V σ)⁻¹ * gibbsBoltzmannUnnorm V σ x

/-- Definitional unfolding of `ProbabilityTheory.gibbsBoltzmannDensity`. -/
theorem gibbsBoltzmannDensity_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    gibbsBoltzmannDensity V σ =
      fun x ↦ (gibbsBoltzmannPartition V σ)⁻¹ * gibbsBoltzmannUnnorm V σ x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gibbsBoltzmannDensity`. -/
@[simp, grind =]
theorem gibbsBoltzmannDensity_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsBoltzmannDensity V σ x =
      (gibbsBoltzmannPartition V σ)⁻¹ * gibbsBoltzmannUnnorm V σ x := rfl

/-- Strict positivity of `gibbsBoltzmannDensity V σ x` when $V$ is continuous and
`gibbsBoltzmannUnnorm V σ` is integrable. -/
theorem gibbsBoltzmannDensity_pos {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : Continuous V) (σ : ℝ) (hZ : Integrable (gibbsBoltzmannUnnorm V σ) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < gibbsBoltzmannDensity V σ x :=
  mul_pos (inv_pos.mpr (gibbsBoltzmannPartition_pos hV_cont σ hZ))
    (gibbsBoltzmannUnnorm_pos V σ x)

/-- Total mass normalization $\int_{\mathbb{R}^d} \rho_{V, \sigma}(x)\,\mathrm{d}x = 1$. -/
theorem integral_gibbsBoltzmannDensity_eq_one {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : Continuous V) (σ : ℝ) (hZ : Integrable (gibbsBoltzmannUnnorm V σ) volume) :
    ∫ x, gibbsBoltzmannDensity V σ x = 1 := by
  have hpos := gibbsBoltzmannPartition_pos hV_cont σ hZ
  simp_rw [gibbsBoltzmannDensity_apply]
  rw [integral_const_mul, ← gibbsBoltzmannPartition_def, inv_mul_cancel₀ hpos.ne']

/-- Identification of `lebesgueDensityMeasure (gibbsBoltzmannUnnorm V σ)` with the density measure
induced by `gibbsBoltzmannDensity V σ`. -/
theorem lebesgueDensityMeasure_gibbsBoltzmannUnnorm_eq
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    lebesgueDensityMeasure (gibbsBoltzmannUnnorm V σ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsBoltzmannDensity V σ x)) :=
  rfl

/-- `lebesgueDensityMeasure (gibbsBoltzmannUnnorm V σ)` is a Borel probability measure whenever $V$
is continuous and `gibbsBoltzmannUnnorm V σ` is integrable. -/
theorem isProbabilityMeasure_lebesgueDensityMeasure_gibbsBoltzmannUnnorm
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : Continuous V) (σ : ℝ) (hZ : Integrable (gibbsBoltzmannUnnorm V σ) volume) :
    IsProbabilityMeasure (lebesgueDensityMeasure (gibbsBoltzmannUnnorm V σ)) :=
  isProbabilityMeasure_lebesgueDensityMeasure
    (continuous_gibbsBoltzmannUnnorm hV_cont σ) (gibbsBoltzmannUnnorm_pos V σ) hZ

/-- Gradient identity
$\nabla \pi_{V, \sigma}(x) = -\frac{2}{\sigma^2} \pi_{V, \sigma}(x) \nabla V(x)$
for the unnormalized Gibbs–Boltzmann weight. -/
theorem eucGrad_gibbsBoltzmannUnnorm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (σ : ℝ) (hV : DifferentiableAt ℝ V x) :
    eucGrad (gibbsBoltzmannUnnorm V σ) x =
      (- (2 / σ ^ 2) * gibbsBoltzmannUnnorm V σ x) • eucGrad V x := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (- (2 / σ ^ 2) * t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (- (2 / σ ^ 2) * Real.exp (- (2 / σ ^ 2) * t)) t :=
    fun t ↦ by
      simpa [φ, mul_comm] using ((hasDerivAt_id t).const_mul (- (2 / σ ^ 2))).exp
  have hcomp : gibbsBoltzmannUnnorm V σ = fun y ↦ φ (V y) := rfl
  rw [hcomp, eucGrad_comp_scalar (hφ_deriv (V x)).differentiableAt hV, (hφ_deriv (V x)).deriv]

/-- Vanishing probability current for the unnormalized Gibbs–Boltzmann weight under gradient drift
$F(x) = -\nabla V(x)$:
$\pi_{V, \sigma}(x)\,(-\nabla V(x)) - \frac{\sigma^2}{2}\,\nabla \pi_{V, \sigma}(x) = 0$. -/
theorem gibbsBoltzmannUnnorm_probabilityCurrent_eq_zero {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : σ ≠ 0) (hV : DifferentiableAt ℝ V x) :
    gibbsBoltzmannUnnorm V σ x • (- eucGrad V x) -
      (σ ^ 2 / 2) • eucGrad (gibbsBoltzmannUnnorm V σ) x = 0 := by
  rw [eucGrad_gibbsBoltzmannUnnorm σ hV, smul_neg, smul_smul, ← neg_smul, sub_eq_add_neg,
    ← neg_smul, ← add_smul]
  have hcoeff : - gibbsBoltzmannUnnorm V σ x +
      - ((σ ^ 2 / 2) * (- (2 / σ ^ 2) * gibbsBoltzmannUnnorm V σ x)) = 0 := by
    field_simp [hσ]
    ring
  rw [hcoeff, zero_smul]

/-- Vanishing probability current for the normalized Gibbs–Boltzmann equilibrium density under
gradient drift $F(x) = -\nabla V(x)$:
$\rho_{V, \sigma}(x)\,(-\nabla V(x)) - \frac{\sigma^2}{2}\,\nabla \rho_{V, \sigma}(x) = 0$. -/
theorem gibbsBoltzmannDensity_probabilityCurrent_eq_zero {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : σ ≠ 0) (hV : DifferentiableAt ℝ V x) :
    gibbsBoltzmannDensity V σ x • (- eucGrad V x) -
      (σ ^ 2 / 2) • eucGrad (gibbsBoltzmannDensity V σ) x = 0 := by
  have hdiff_unnorm : DifferentiableAt ℝ (gibbsBoltzmannUnnorm V σ) x := by
    have hφ : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (- (2 / σ ^ 2) * t)) (V x) :=
      (Real.differentiable_exp.differentiableAt).comp (V x)
        ((differentiableAt_id).const_mul (- (2 / σ ^ 2)))
    exact hφ.comp x hV
  have hgrad_dens : eucGrad (gibbsBoltzmannDensity V σ) x =
      (gibbsBoltzmannPartition V σ)⁻¹ • eucGrad (gibbsBoltzmannUnnorm V σ) x :=
    eucGrad_const_smul (gibbsBoltzmannPartition V σ)⁻¹ hdiff_unnorm
  rw [gibbsBoltzmannDensity_apply, hgrad_dens, mul_smul,
    smul_comm (σ ^ 2 / 2) (gibbsBoltzmannPartition V σ)⁻¹, ← smul_sub,
    gibbsBoltzmannUnnorm_probabilityCurrent_eq_zero hσ hV, smul_zero]

/-- Pointwise Fokker–Planck stationarity of the unnormalized Gibbs–Boltzmann weight
$\pi_{V, \sigma}(x) = \exp(-\frac{2}{\sigma^2} V(x))$ for gradient drift $F = -\nabla V$:
$\mathcal{L}^*_{-\nabla V, \sigma} \pi_{V, \sigma}(x) = 0$. -/
theorem isotropicFokkerPlanckOp_gibbsBoltzmannUnnorm_eq_zero {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : σ ≠ 0) (hV : ContDiff ℝ 2 V) :
    isotropicFokkerPlanckOp (fun y ↦ - eucGrad V y) σ (gibbsBoltzmannUnnorm V σ) x = 0 := by
  have hflux : (fun y ↦ gibbsBoltzmannUnnorm V σ y • (- eucGrad V y)) =
      fun y ↦ (σ ^ 2 / 2) • eucGrad (gibbsBoltzmannUnnorm V σ) y :=
    funext fun y ↦ sub_eq_zero.mp
      (gibbsBoltzmannUnnorm_probabilityCurrent_eq_zero hσ
        ((hV.contDiffAt (x := y)).differentiableAt (by norm_num)))
  have hdiv : eucDiv (fun y ↦ gibbsBoltzmannUnnorm V σ y • (- eucGrad V y)) x =
      (σ ^ 2 / 2) * eucLaplacian (gibbsBoltzmannUnnorm V σ) x := by
    rw [hflux, eucLaplacian_eq_eucDiv_eucGrad, eucDiv_apply, eucDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : (fun y ↦ ((σ ^ 2 / 2) • eucGrad (gibbsBoltzmannUnnorm V σ) y) i) =
        fun y ↦ (σ ^ 2 / 2) * eucGrad (gibbsBoltzmannUnnorm V σ) y i := rfl
    have hgrad_diff : DifferentiableAt ℝ
        (fun y ↦ eucGrad (gibbsBoltzmannUnnorm V σ) y i) x := by
      have hc : (fun y ↦ eucGrad (gibbsBoltzmannUnnorm V σ) y i) =
          eucPartial i (gibbsBoltzmannUnnorm V σ) :=
        funext fun y ↦ eucGrad_coord _ y i
      rw [hc]
      exact ((contDiff_one_eucPartial (contDiff_gibbsBoltzmannUnnorm hV σ) i).contDiffAt
        (x := x)).differentiableAt one_ne_zero
    rw [hcomp]
    have h1 := eucPartial_mul i (differentiableAt_const (σ ^ 2 / 2)) hgrad_diff
    simpa [eucPartial_apply] using h1
  rw [isotropicFokkerPlanckOp_apply, hdiv, neg_add_cancel]

/-- Pointwise Fokker–Planck stationarity of the normalized Gibbs–Boltzmann equilibrium density
$\rho_{V, \sigma}(x) = Z_{V, \sigma}^{-1} \exp(-\frac{2}{\sigma^2} V(x))$:
$\mathcal{L}^*_{-\nabla V, \sigma} \rho_{V, \sigma}(x) = 0$. -/
theorem isotropicFokkerPlanckOp_gibbsBoltzmannDensity_eq_zero {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : σ ≠ 0) (hV : ContDiff ℝ 2 V) :
    isotropicFokkerPlanckOp (fun y ↦ - eucGrad V y) σ (gibbsBoltzmannDensity V σ) x = 0 := by
  have hF : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ (- eucGrad V y) i) := fun i ↦ by
    have hcoord : (fun y ↦ (- eucGrad V y) i) = fun y ↦ - eucPartial i V y :=
      funext fun y ↦ by simp [eucGrad_coord]
    rw [hcoord]
    exact (contDiff_one_eucPartial hV i).neg
  rw [gibbsBoltzmannDensity_def,
    isotropicFokkerPlanckOp_smul hF σ (gibbsBoltzmannPartition V σ)⁻¹
      (contDiff_gibbsBoltzmannUnnorm hV σ) x,
    isotropicFokkerPlanckOp_gibbsBoltzmannUnnorm_eq_zero hσ hV, mul_zero]

/-- Bridge between the isotropic backward Kolmogorov generator with gradient drift $F = -\nabla V$
and the symmetric divergence-form generator `divFormGenerator` with Gibbs–Boltzmann weight
$\pi_{V, \sigma}$ and constant diffusivity $a \equiv \frac{\sigma^2}{2}$:
$\mathcal{L}_{-\nabla V, \sigma} u(x) =
\mathcal{L}_{\pi_{V, \sigma}, \sigma^2 / 2} u(x)$. -/
theorem backwardKolmogorovOp_eq_divFormGenerator_gibbsBoltzmann
    {V u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hσ : σ ≠ 0) (hV : DifferentiableAt ℝ V x) :
    backwardKolmogorovOp (fun y ↦ - eucGrad V y) σ u x =
      divFormGenerator (gibbsBoltzmannUnnorm V σ) (fun _ ↦ σ ^ 2 / 2) u x := by
  have hπ_ne : gibbsBoltzmannUnnorm V σ x ≠ 0 := (gibbsBoltzmannUnnorm_pos V σ x).ne'
  have hdrift : divFormDrift (gibbsBoltzmannUnnorm V σ) (fun _ ↦ σ ^ 2 / 2) x = - eucGrad V x := by
    rw [divFormDrift_apply, eucGrad_const, add_zero, eucGrad_gibbsBoltzmannUnnorm σ hV, smul_smul]
    have hcoeff : ((σ ^ 2 / 2) / gibbsBoltzmannUnnorm V σ x) *
        (- (2 / σ ^ 2) * gibbsBoltzmannUnnorm V σ x) = -1 := by
      field_simp [hσ, hπ_ne]
    rw [hcoeff, neg_one_smul]
  rw [divFormGenerator_apply, hdrift, backwardKolmogorovOp_apply]

end GibbsBoltzmannEquilibrium

/-! ### 4. Concrete Benchmarks and Non-Vacuity -/

section ConcreteBenchmarks

/-- One-dimensional harmonic quadratic potential $V(x) = \frac{1}{2} \|x\|^2$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def gaussianPotential1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.gaussianPotential1D`. -/
theorem gaussianPotential1D_def :
    gaussianPotential1D = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianPotential1D`. -/
@[simp, grind =]
theorem gaussianPotential1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianPotential1D x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private def fin1MeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_fin1MeasEquiv :
    MeasurePreserving fin1MeasEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma fin1MeasEquiv_symm_coord (t : ℝ) : (fin1MeasEquiv.symm t) 0 = t := by
  simp [fin1MeasEquiv]

/-- Smoothness $V \in C^2(\mathbb{R})$ of the one-dimensional harmonic potential. -/
theorem contDiff_gaussianPotential1D : ContDiff ℝ 2 gaussianPotential1D := by
  have heq : gaussianPotential1D = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 := by
    ext x; rw [gaussianPotential1D_apply, norm_sq_fin1]
  rw [heq]
  have h0 : ContDiff ℝ 2 (fun f : Fin 1 → ℝ ↦ f 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff
  exact contDiff_const.mul
    ((h0.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).contDiff).pow 2)

/-- Integrability of the unnormalized Gibbs–Boltzmann weight $\exp(-x_0^2)$ for
`gaussianPotential1D` at unit noise amplitude $\sigma = 1$. -/
theorem integrable_gibbsBoltzmannUnnorm_gaussianPotential1D :
    Integrable (gibbsBoltzmannUnnorm gaussianPotential1D 1) volume := by
  have heq : (fun t : ℝ ↦ gibbsBoltzmannUnnorm gaussianPotential1D 1 (fin1MeasEquiv.symm t)) =
      fun t : ℝ ↦ Real.exp (- (1 : ℝ) * t ^ 2) := by
    ext t
    rw [gibbsBoltzmannUnnorm_apply, gaussianPotential1D_apply, norm_sq_fin1,
      fin1MeasEquiv_symm_coord]
    congr 1; ring
  rw [← (measurePreserving_fin1MeasEquiv.symm.integrable_comp_emb
    fin1MeasEquiv.symm.measurableEmbedding), Function.comp_def, heq]
  exact integrable_exp_neg_mul_sq zero_lt_one

/-- Exact partition function $Z_{V, 1} = \sqrt{\pi}$ for the one-dimensional harmonic potential
$V(x) = \frac{1}{2} \|x\|^2$ at $\sigma = 1$. -/
theorem gibbsBoltzmannPartition_gaussianPotential1D :
    gibbsBoltzmannPartition gaussianPotential1D 1 = Real.sqrt Real.pi := by
  have heq : (fun t : ℝ ↦ gibbsBoltzmannUnnorm gaussianPotential1D 1 (fin1MeasEquiv.symm t)) =
      fun t : ℝ ↦ Real.exp (- (1 : ℝ) * t ^ 2) := by
    ext t
    rw [gibbsBoltzmannUnnorm_apply, gaussianPotential1D_apply, norm_sq_fin1,
      fin1MeasEquiv_symm_coord]
    congr 1; ring
  rw [gibbsBoltzmannPartition_def, ← measurePreserving_fin1MeasEquiv.symm.integral_comp', heq,
    integral_gaussian (1 : ℝ), div_one]

/-- Pointwise Fokker–Planck stationarity of the standard Gaussian equilibrium density
$\rho_{V, 1}(x) = \pi^{-1/2} \exp(-x_0^2)$ for $V(x) = \frac{1}{2}\|x\|^2$. -/
theorem isotropicFokkerPlanckOp_gaussianPotential1D_eq_zero (x : EuclideanSpace ℝ (Fin 1)) :
    isotropicFokkerPlanckOp (fun y ↦ - eucGrad gaussianPotential1D y) 1
      (gibbsBoltzmannDensity gaussianPotential1D 1) x = 0 :=
  isotropicFokkerPlanckOp_gibbsBoltzmannDensity_eq_zero one_ne_zero contDiff_gaussianPotential1D

/-- Non-trivial $L^2(\mathbb{R})$ adjoint pairing witness on `EuclideanSpace ℝ (Fin 1)`: for
$u(x) = x_0$, Gaussian density $p(x) = \exp(-x_0^2)$, drift $F = 0$, and $\sigma = 1$, the
Fokker–Planck output $\mathcal{L}^*_{0, 1} p(0) = -1$ is strictly nonzero while
$\int_{\mathbb{R}} u(x)\,\mathcal{L}^*_{0, 1} p(x)\,\mathrm{d}x =
\int_{\mathbb{R}} \mathcal{L}_{0, 1} u(x)\,p(x)\,\mathrm{d}x$. -/
theorem gaussian1D_adjoint_pairing_witness :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := gibbsBoltzmannUnnorm gaussianPotential1D 1
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    isotropicFokkerPlanckOp F 1 p 0 ≠ 0 ∧
      ∫ x, u x * isotropicFokkerPlanckOp F 1 p x = ∫ x, backwardKolmogorovOp F 1 u x * p x := by
  intro u p F
  have hp_eq : p = fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (- (x 0) ^ 2) := by
    ext x
    rw [show p x = gibbsBoltzmannUnnorm gaussianPotential1D 1 x from rfl,
      gibbsBoltzmannUnnorm_apply, gaussianPotential1D_apply, norm_sq_fin1]
    congr 1; ring
  have hu_cd : ContDiff ℝ 2 u := by
    have h0 : ContDiff ℝ 2 (fun f : Fin 1 → ℝ ↦ f 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff
    exact h0.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).contDiff
  have hp_cd : ContDiff ℝ 2 p := contDiff_gibbsBoltzmannUnnorm contDiff_gaussianPotential1D 1
  have hu_p1 : eucPartial 0 u = fun _ ↦ 1 := by
    ext x
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa [v] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf : HasFDerivAt u (fderiv ℝ u (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) :=
      ((hu_cd.contDiffAt (x := x + (0 : ℝ) • v)).differentiableAt (by norm_num)).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ x 0 + s) ((fderiv ℝ u (x + (0 : ℝ) • v)) v) 0 :=
      (hf.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [u, v])
    have hd1 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hval : (fderiv ℝ u x) v = 1 := by
      simpa using hc.unique hd1
    rw [eucPartial_apply]
    exact hval
  have hu_lap : eucLaplacian u = fun _ ↦ 0 := by
    ext x
    rw [eucLaplacian_apply, Fin.sum_univ_one, eucHessian_apply, hu_p1]
    simp [eucPartial_apply]
  have hp_p1 : eucPartial 0 p = fun x ↦ -2 * x 0 * p x := by
    ext x
    have hφ : HasDerivAt (fun t : ℝ ↦ Real.exp (- t ^ 2))
        (-2 * x 0 * Real.exp (- (x 0) ^ 2)) (x 0) := by
      have hd : HasDerivAt (fun t : ℝ ↦ - t ^ 2) (- (2 * x 0)) (x 0) :=
        ((hasDerivAt_pow 2 (x 0)).neg).congr_deriv (by ring)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hd.exp
    have hp_comp : p = fun y ↦ Real.exp (- (u y) ^ 2) := hp_eq
    rw [hp_comp, eucPartial_comp_scalar 0 hφ.differentiableAt
      ((hu_cd.contDiffAt (x := x)).differentiableAt (by norm_num))]
    dsimp only
    rw [hφ.deriv, hu_p1]
    simp [u]
  have hp_h00 : eucHessian 0 0 p = fun x ↦ (4 * (x 0) ^ 2 - 2) * p x := by
    ext x
    rw [eucHessian_apply, hp_p1]
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * y 0) x :=
      ((hu_cd.contDiffAt (x := x)).differentiableAt (by norm_num)).const_mul (-2)
    have h2 : DifferentiableAt ℝ p x :=
      (hp_cd.contDiffAt (x := x)).differentiableAt (by norm_num)
    rw [eucPartial_mul 0 h1 h2]
    have hp_lin : eucPartial 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * y 0) x = -2 := by
      have hlin' : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * y 0) = fun y ↦ -2 * u y := rfl
      have hup1x : (fderiv ℝ u x) (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by
        simpa [eucPartial_apply] using congr_fun hu_p1 x
      rw [hlin']
      have hmul := eucPartial_mul 0 (differentiableAt_const (-2 : ℝ))
        ((hu_cd.contDiffAt (x := x)).differentiableAt (by norm_num))
      simpa [eucPartial_apply, hup1x] using hmul
    rw [hp_lin, hp_p1]
    ring
  have hp_lap : eucLaplacian p = fun x ↦ (4 * (x 0) ^ 2 - 2) * p x := by
    ext x; rw [eucLaplacian_apply, Fin.sum_univ_one, hp_h00]
  have hfp_at_zero : isotropicFokkerPlanckOp F 1 p 0 = -1 := by
    rw [isotropicFokkerPlanckOp_apply, hp_lap]
    have hdiv0 : eucDiv (fun y ↦ p y • F y) 0 = 0 := by
      have hzero : (fun y ↦ p y • F y) = fun _ ↦ 0 := by ext y; simp [F]
      rw [hzero, eucDiv_apply]
      simp [eucPartial_apply]
    rw [hdiv0, hp_eq]
    simp
  refine ⟨by rw [hfp_at_zero]; norm_num, ?_⟩
  have hpoly_int : ∀ (k : ℕ) (c : ℝ),
      Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * (x 0) ^ k * p x) volume := by
    intro k c
    have heq : (fun t : ℝ ↦ c * ((fin1MeasEquiv.symm t) 0) ^ k * p (fin1MeasEquiv.symm t)) =
        fun t : ℝ ↦ c * (t ^ (k : ℝ) * Real.exp (- (1 : ℝ) * t ^ 2)) := by
      ext t
      rw [hp_eq]
      dsimp only
      simp only [fin1MeasEquiv_symm_coord, Real.rpow_natCast, neg_mul, one_mul]
      ring
    rw [← (measurePreserving_fin1MeasEquiv.symm.integrable_comp_emb
      fin1MeasEquiv.symm.measurableEmbedding), Function.comp_def, heq]
    refine (integrable_rpow_mul_exp_neg_mul_sq zero_lt_one ?_).const_mul c
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hzero_int : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) volume :=
    integrable_zero _ _ _
  refine integral_mul_isotropicFokkerPlanckOp_eq_backwardKolmogorovOp 1 hu_cd hp_cd
    (fun _ ↦ contDiff_const) (fun _ ↦ by simp [F])
    (fun _ ↦ by simp [F])
    (fun i ↦ by
      have h0 : eucPartial i (fun y ↦ p y * F y i) = fun _ ↦ 0 := by
        ext y; simp [F, eucPartial_apply]
      rw [h0]; simp)
    (fun i ↦ by
      fin_cases i; simp only [Fin.zero_eta]
      rw [hp_p1]
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ u x * (-2 * x 0 * p x)) =
          fun x ↦ (-2 : ℝ) * (x 0) ^ 2 * p x := by ext x; simp [u]; ring
      rw [heq]; exact hpoly_int 2 (-2))
    (fun i ↦ by
      fin_cases i; simp only [Fin.zero_eta]
      rw [hu_p1]
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ p x * 1) =
          fun x ↦ (1 : ℝ) * (x 0) ^ 0 * p x := by ext x; simp
      rw [heq]; exact hpoly_int 0 1)
    (fun i ↦ by
      fin_cases i; simp only [Fin.zero_eta]
      rw [hu_p1, hp_p1]
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 * (-2 * x 0 * p x)) =
          fun x ↦ (-2 : ℝ) * (x 0) ^ 1 * p x := by ext x; ring
      rw [heq]; exact hpoly_int 1 (-2))
    (fun i ↦ by
      fin_cases i; simp only [Fin.zero_eta]
      rw [hp_h00]
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ u x * ((4 * (x 0) ^ 2 - 2) * p x)) =
          fun x ↦ (4 : ℝ) * (x 0) ^ 3 * p x + (-2 : ℝ) * (x 0) ^ 1 * p x := by
        ext x; simp [u]; ring
      rw [heq]; exact (hpoly_int 3 4).add (hpoly_int 1 (-2)))
    (fun i ↦ by
      fin_cases i; simp only [Fin.zero_eta]
      have h0 : eucHessian 0 0 u = fun _ ↦ 0 := by
        ext x; rw [eucHessian_apply, hu_p1]; simp [eucPartial_apply]
      rw [h0]; simp)

/-- Counterexample potential $f(x) = \arctan(x_0)$ on `EuclideanSpace ℝ (Fin 1)` whose partial
derivative $\partial_0 f(x) = (1 + x_0^2)^{-1}$ is integrable with positive integral, showing
that `integral_eucPartial_eq_zero` fails when $f \notin L^1(\mathbb{R})$. -/
def arctanPotential1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.arctan (x 0)

/-- Definitional unfolding of `ProbabilityTheory.arctanPotential1D`. -/
theorem arctanPotential1D_def :
    arctanPotential1D = fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.arctan (x 0) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.arctanPotential1D`. -/
@[simp, grind =]
theorem arctanPotential1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    arctanPotential1D x = Real.arctan (x 0) := rfl

/-- Smoothness $f \in C^1(\mathbb{R})$ of `arctanPotential1D`. -/
theorem contDiff_arctanPotential1D : ContDiff ℝ 1 arctanPotential1D := by
  have h0 : ContDiff ℝ 1 (fun f : Fin 1 → ℝ ↦ f 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff
  exact Real.contDiff_arctan.comp
    (h0.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).contDiff)

private lemma eucPartial_arctanPotential1D (x : EuclideanSpace ℝ (Fin 1)) :
    eucPartial 0 arctanPotential1D x = 1 / (1 + (x 0) ^ 2) := by
  have h0 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).contDiff
  have hp0 : eucPartial 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x = 1 := by
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa [v] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (x + (0 : ℝ) • v))
        (x + (0 : ℝ) • v) :=
      ((h0.contDiffAt (x := x + (0 : ℝ) • v)).differentiableAt one_ne_zero).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ x 0 + s)
        ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (x + (0 : ℝ) • v)) v) 0 :=
      (hf.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [v])
    have hd1 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hval : (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x) v = 1 := by
      simpa using hc.unique hd1
    rw [eucPartial_apply]
    exact hval
  have hcomp : arctanPotential1D = fun y ↦ Real.arctan (y 0) := rfl
  rw [hcomp, eucPartial_comp_scalar 0 (Real.differentiableAt_arctan (x 0))
    ((h0.contDiffAt (x := x)).differentiableAt one_ne_zero), Real.deriv_arctan, hp0, mul_one]

private lemma integrableOn_Ioi_inv_one_add_sq :
    IntegrableOn (fun t : ℝ ↦ 1 / (1 + t ^ 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ Real.hasDerivAt_arctan t)
    (fun t _ ↦ by positivity)
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

private lemma integrableOn_Iic_inv_one_add_sq :
    IntegrableOn (fun t : ℝ ↦ 1 / (1 + t ^ 2)) (Iic 0) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [neg_preimage, neg_Iio, neg_zero]
  refine integrableOn_Ioi_inv_one_add_sq.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_def]
  ring

/-- Integrability of $\partial_0(\arctan(x_0)) = (1 + x_0^2)^{-1}$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem integrable_eucPartial_arctanPotential1D :
    Integrable (eucPartial 0 arctanPotential1D) volume := by
  have heq : (fun t : ℝ ↦ eucPartial 0 arctanPotential1D (fin1MeasEquiv.symm t)) =
      fun t : ℝ ↦ 1 / (1 + t ^ 2) := by
    ext t; rw [eucPartial_arctanPotential1D, fin1MeasEquiv_symm_coord]
  rw [← (measurePreserving_fin1MeasEquiv.symm.integrable_comp_emb
    fin1MeasEquiv.symm.measurableEmbedding), Function.comp_def, heq, ← integrableOn_univ,
    ← Iic_union_Ioi (a := (0 : ℝ))]
  exact integrableOn_Iic_inv_one_add_sq.union integrableOn_Ioi_inv_one_add_sq

/-- Non-vanishing of $\int_{\mathbb{R}} \partial_0(\arctan(x_0))\,\mathrm{d}x = \pi \ne 0$. -/
theorem integral_eucPartial_arctanPotential1D_ne_zero :
    ∫ x, eucPartial 0 arctanPotential1D x ≠ 0 := by
  have heq : (fun t : ℝ ↦ eucPartial 0 arctanPotential1D (fin1MeasEquiv.symm t)) =
      fun t : ℝ ↦ 1 / (1 + t ^ 2) := by
    ext t; rw [eucPartial_arctanPotential1D, fin1MeasEquiv_symm_coord]
  have hIic : ∫ t in Iic (0 : ℝ), 1 / (1 + t ^ 2) = Real.arctan 0 - (-(Real.pi / 2)) :=
    integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ Real.hasDerivAt_arctan t) integrableOn_Iic_inv_one_add_sq
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
  have hIoi : ∫ t in Ioi (0 : ℝ), 1 / (1 + t ^ 2) = Real.pi / 2 - Real.arctan 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ Real.hasDerivAt_arctan t) integrableOn_Ioi_inv_one_add_sq
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hval : ∫ x, eucPartial 0 arctanPotential1D x = Real.pi := by
    rw [← measurePreserving_fin1MeasEquiv.symm.integral_comp', heq, ← setIntegral_univ,
      ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrableOn_Iic_inv_one_add_sq integrableOn_Ioi_inv_one_add_sq,
      hIic, hIoi]
    ring
  rw [hval]
  exact Real.pi_ne_zero

/-- Non-integrability of $f(x) = \arctan(x_0)$ on `EuclideanSpace ℝ (Fin 1)`, deduced directly
from `integral_eucPartial_eq_zero` and `integral_eucPartial_arctanPotential1D_ne_zero`. -/
theorem not_integrable_arctanPotential1D :
    ¬ Integrable arctanPotential1D volume := by
  intro hint
  exact integral_eucPartial_arctanPotential1D_ne_zero
    (integral_eucPartial_eq_zero 0 contDiff_arctanPotential1D hint
      integrable_eucPartial_arctanPotential1D)

end ConcreteBenchmarks

end ProbabilityTheory
