module

public import PaperLib.Probability.Diffusion.Generator
public import TauCeti.Probability.Distributions.Gaussian.Mehler

import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Ornstein–Uhlenbeck Transition Kernel, Mehler Specialization, and Reversible Invariance

This module constructs the one-dimensional Ornstein–Uhlenbeck Gaussian Markov transition kernel,
semigroup, stationary Gaussian probability measure, and variance-form differential generator, and
establishes the Chapman–Kolmogorov composition law, Mehler specialization, and reversible
stationary invariance:

1. **Gaussian transition kernel, semigroup, stationary law, and generator**
   (`ProbabilityTheory.ornsteinUhlenbeckMean`, `ProbabilityTheory.ornsteinUhlenbeckVar`,
   `ProbabilityTheory.ornsteinUhlenbeckKernel`, `ProbabilityTheory.ornsteinUhlenbeckSemigroup`,
   `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure`,
   `ProbabilityTheory.ornsteinUhlenbeckGenerator`): conditional mean
   $m_t(x) = \mu + e^{-\gamma t}(x - \mu)$, conditional variance
   $v_t = \frac{\sigma^2}{2\gamma}(1 - e^{-2\gamma t})$, Markov kernel
   $\kappa_t(x, \cdot) = \mathcal{N}(m_t(x), v_t)$, standard-Gaussian expectation representation
   of $P_t f$, stationary Gaussian law $\pi_{\gamma,\mu,\sigma}$, and generator
   $\mathcal{L}_{\mathrm{OU}}$.
2. **Chapman–Kolmogorov semigroup law and Mehler specialization**
   (`ProbabilityTheory.ornsteinUhlenbeckKernel_zero`,
   `ProbabilityTheory.ornsteinUhlenbeckKernel_add`,
   `ProbabilityTheory.ornsteinUhlenbeckSemigroup_add`,
   `ProbabilityTheory.ornsteinUhlenbeckSemigroup_eq_mehler`,
   `ProbabilityTheory.mehler_add`): kernel composition $\kappa_{s+t} = \kappa_t \circ \kappa_s$,
   semigroup property on `MeasureTheory.IsBoundedMeasurable` observables, and coincidence at
   $(1, 0, \sqrt{2})$ with `TauCeti.Probability.mehler`.
3. **Reversibility, stationary invariance, $L^2$ symmetry, and non-invariance witness**
   (`ProbabilityTheory.isReversible_ornsteinUhlenbeckKernel`,
   `ProbabilityTheory.invariant_ornsteinUhlenbeckKernel`,
   `ProbabilityTheory.integral_mul_ornsteinUhlenbeckSemigroup_comm`,
   `ProbabilityTheory.not_invariant_ornsteinUhlenbeckKernel_of_ne`): planar Gaussian reflection
   proof of detailed balance and $L^2(\pi_{\gamma,\mu,\sigma})$ self-adjointness, together with
   non-invariance of shifted Gaussian measures $\mathcal{N}(\nu, \frac{\sigma^2}{2\gamma})$ for
   $\nu \ne \mu$ and $t > 0$.

## Main declarations

* `ProbabilityTheory.ornsteinUhlenbeckMean`, `ProbabilityTheory.ornsteinUhlenbeckVar`,
  `ProbabilityTheory.ornsteinUhlenbeckKernel`, `ProbabilityTheory.ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure`,
  `ProbabilityTheory.ornsteinUhlenbeckGenerator`: conditional Gaussian moments, Markov kernel,
  semigroup, stationary law, and differential generator of the Ornstein–Uhlenbeck process.
* `ProbabilityTheory.ornsteinUhlenbeckKernel_add`,
  `ProbabilityTheory.ornsteinUhlenbeckSemigroup_add`,
  `ProbabilityTheory.ornsteinUhlenbeckSemigroup_eq_mehler`,
  `ProbabilityTheory.mehler_add`: Chapman–Kolmogorov kernel composition, semigroup law, and
  coincidence with `TauCeti.Probability.mehler` at $(1, 0, \sqrt{2})$.
* `ProbabilityTheory.isReversible_ornsteinUhlenbeckKernel`,
  `ProbabilityTheory.invariant_ornsteinUhlenbeckKernel`,
  `ProbabilityTheory.integral_mul_ornsteinUhlenbeckSemigroup_comm`,
  `ProbabilityTheory.not_invariant_ornsteinUhlenbeckKernel_of_ne`: detailed-balance reversibility,
  stationarity, $L^2(\pi_{\gamma,\mu,\sigma})$ symmetry, and negative witness for shifted Gaussian
  laws.

## References

* Assyr Abdulle, Lia Gander, Giacomo Rosilho de Souza, *Optimal explicit stabilized
  postprocessed $\tau$-leap method for the simulation of chemical kinetics*, arXiv:2106.09339
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section KernelSemigroupAndGenerator

/-- Conditional mean $m_t(x) = \mu + e^{-\gamma t}(x - \mu)$ of the one-dimensional
Ornstein–Uhlenbeck process with mean-reversion rate $\gamma$, long-run mean $\mu$, horizon $t$,
and initial state $x$. -/
noncomputable def ornsteinUhlenbeckMean (γ μ t x : ℝ) : ℝ :=
  μ + Real.exp (-γ * t) * (x - μ)

/-- Definitional function equality for `ProbabilityTheory.ornsteinUhlenbeckMean`. -/
lemma ornsteinUhlenbeckMean_def (γ μ t : ℝ) :
    ornsteinUhlenbeckMean γ μ t = fun x ↦ μ + Real.exp (-γ * t) * (x - μ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckMean`. -/
@[simp, grind =]
lemma ornsteinUhlenbeckMean_apply (γ μ t x : ℝ) :
    ornsteinUhlenbeckMean γ μ t x = μ + Real.exp (-γ * t) * (x - μ) := rfl

/-- At time horizon $t = 0$, the Ornstein–Uhlenbeck conditional mean equals the initial state. -/
lemma ornsteinUhlenbeckMean_zero (γ μ x : ℝ) :
    ornsteinUhlenbeckMean γ μ 0 x = x := by simp [ornsteinUhlenbeckMean_apply]

/-- Starting at the long-run mean $\mu$, the Ornstein–Uhlenbeck conditional mean stays at $\mu$. -/
lemma ornsteinUhlenbeckMean_self (γ μ t : ℝ) :
    ornsteinUhlenbeckMean γ μ t μ = μ := by simp [ornsteinUhlenbeckMean_apply]

/-- Semigroup composition law for `ProbabilityTheory.ornsteinUhlenbeckMean` across additive time
horizons $s + t$. -/
lemma ornsteinUhlenbeckMean_add (γ μ s t x : ℝ) :
    ornsteinUhlenbeckMean γ μ (s + t) x =
      ornsteinUhlenbeckMean γ μ t (ornsteinUhlenbeckMean γ μ s x) := by
  simp only [ornsteinUhlenbeckMean_apply]
  have hexp : Real.exp (-γ * (s + t)) = Real.exp (-γ * t) * Real.exp (-γ * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Continuity of `ProbabilityTheory.ornsteinUhlenbeckMean` in the initial state $x$. -/
@[fun_prop]
lemma continuous_ornsteinUhlenbeckMean_right (γ μ t : ℝ) :
    Continuous (ornsteinUhlenbeckMean γ μ t) := by
  rw [ornsteinUhlenbeckMean_def]; fun_prop

/-- Measurability of `ProbabilityTheory.ornsteinUhlenbeckMean` in the initial state $x$. -/
@[fun_prop]
lemma measurable_ornsteinUhlenbeckMean_right (γ μ t : ℝ) :
    Measurable (ornsteinUhlenbeckMean γ μ t) :=
  (continuous_ornsteinUhlenbeckMean_right γ μ t).measurable

/-- Conditional variance $v_t = \mathrm{toNNReal}\bigl(\frac{\sigma^2}{2\gamma}
(1 - e^{-2\gamma t})\bigr) \in \mathbb{R}_{\ge 0}$ of the one-dimensional Ornstein–Uhlenbeck
process with rate $\gamma$, volatility $\sigma$, and horizon $t$. -/
noncomputable def ornsteinUhlenbeckVar (γ σ t : ℝ) : ℝ≥0 :=
  Real.toNNReal ((σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t)))

/-- Definitional function equality for `ProbabilityTheory.ornsteinUhlenbeckVar`. -/
lemma ornsteinUhlenbeckVar_def (γ σ : ℝ) :
    ornsteinUhlenbeckVar γ σ =
      fun t ↦ Real.toNNReal ((σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t))) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckVar`. -/
@[grind =]
lemma ornsteinUhlenbeckVar_apply (γ σ t : ℝ) :
    ornsteinUhlenbeckVar γ σ t =
      Real.toNNReal ((σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t))) := rfl

/-- At horizon $t = 0$, the Ornstein–Uhlenbeck conditional variance vanishes. -/
@[simp]
lemma ornsteinUhlenbeckVar_zero (γ σ : ℝ) :
    ornsteinUhlenbeckVar γ σ 0 = 0 := by simp [ornsteinUhlenbeckVar_apply]

/-- Under zero volatility $\sigma = 0$, the Ornstein–Uhlenbeck conditional variance vanishes. -/
@[simp]
lemma ornsteinUhlenbeckVar_zero_vol (γ t : ℝ) :
    ornsteinUhlenbeckVar γ 0 t = 0 := by simp [ornsteinUhlenbeckVar_apply]

/-- For $\gamma > 0$ and $t \ge 0$, the real coercion of `ProbabilityTheory.ornsteinUhlenbeckVar`
equals $\frac{\sigma^2}{2\gamma}(1 - e^{-2\gamma t})$. -/
@[simp]
lemma coe_ornsteinUhlenbeckVar {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (σ : ℝ) :
    (ornsteinUhlenbeckVar γ σ t : ℝ) = (σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t)) := by
  rw [ornsteinUhlenbeckVar_apply]
  apply Real.coe_toNNReal
  apply mul_nonneg (div_nonneg (sq_nonneg σ) (by positivity))
  have hle : -2 * γ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
  have hexp : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr hle
  linarith

/-- Transition kernel $\kappa_t(x, \cdot) = \mathcal{N}(m_t(x), v_t)$ of the one-dimensional
Ornstein–Uhlenbeck process, realized as the pushforward of $\mathrm{id} \times \mathcal{N}(0, 1)$
along $(x, z) \mapsto m_t(x) + \sqrt{v_t}\,z$. -/
noncomputable def ornsteinUhlenbeckKernel (γ μ σ t : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦
      ornsteinUhlenbeckMean γ μ t p.1 + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * p.2)

/-- Definitional kernel equality for `ProbabilityTheory.ornsteinUhlenbeckKernel`. -/
lemma ornsteinUhlenbeckKernel_def (γ μ σ t : ℝ) :
    ornsteinUhlenbeckKernel γ μ σ t =
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          ornsteinUhlenbeckMean γ μ t p.1 + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * p.2) := rfl

/-- Every Ornstein–Uhlenbeck transition kernel is a Markov kernel on
$(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. -/
instance instIsMarkovKernelOrnsteinUhlenbeckKernel (γ μ σ t : ℝ) :
    IsMarkovKernel (ornsteinUhlenbeckKernel γ μ σ t) := by
  rw [ornsteinUhlenbeckKernel_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckKernel` at state $x$ as the
Gaussian law $\mathcal{N}(m_t(x), v_t)$. -/
@[simp, grind =]
lemma ornsteinUhlenbeckKernel_apply (γ μ σ t x : ℝ) :
    ornsteinUhlenbeckKernel γ μ σ t x =
      gaussianReal (ornsteinUhlenbeckMean γ μ t x) (ornsteinUhlenbeckVar γ σ t) := by
  rw [ornsteinUhlenbeckKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac x).prod (gaussianReal 0 1) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (x, z)) := by
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  change (gaussianReal 0 1).map
      (fun z : ℝ ↦ ornsteinUhlenbeckMean γ μ t x + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * z) = _
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]
  congr 1; apply NNReal.coe_injective
  simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- Ornstein–Uhlenbeck transition semigroup
$(P_t f)(x) = \int_{\mathbb{R}} f(y)\,\kappa_t(x, \mathrm{d}y)$ acting on observables
$f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def ornsteinUhlenbeckSemigroup (γ μ σ t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y ∂(ornsteinUhlenbeckKernel γ μ σ t x)

/-- Definitional function equality for `ProbabilityTheory.ornsteinUhlenbeckSemigroup`. -/
lemma ornsteinUhlenbeckSemigroup_def (γ μ σ t : ℝ) (f : ℝ → ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ t f =
      fun x ↦ ∫ y, f y ∂(ornsteinUhlenbeckKernel γ μ σ t x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckSemigroup`. -/
@[simp, grind =]
lemma ornsteinUhlenbeckSemigroup_apply (γ μ σ t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ t f x =
      ∫ y, f y ∂(ornsteinUhlenbeckKernel γ μ σ t x) := rfl

/-- Standard-Gaussian expectation representation of `ProbabilityTheory.ornsteinUhlenbeckSemigroup`:
$(P_t f)(x) = \int_{\mathbb{R}} f(m_t(x) + \sqrt{v_t}\,z)\,\mathrm{d}\mathcal{N}(0, 1)(z)$.
Holds unconditionally for all $f : \mathbb{R} \to \mathbb{R}$. -/
theorem ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal (γ μ σ t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ t f x =
      ∫ z, f (ornsteinUhlenbeckMean γ μ t x + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * z)
        ∂(gaussianReal 0 1) := by
  set a := ornsteinUhlenbeckMean γ μ t x
  set s := Real.sqrt (ornsteinUhlenbeckVar γ σ t)
  have hmap : ornsteinUhlenbeckKernel γ μ σ t x =
      (gaussianReal 0 1).map (fun z : ℝ ↦ a + s * z) := by
    rw [ornsteinUhlenbeckKernel_apply, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [a, s, mul_zero, add_zero, mul_one]
    congr 1; apply NNReal.coe_injective
    simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [ornsteinUhlenbeckSemigroup_apply, hmap]
  by_cases hs : s = 0
  · simp only [hs, zero_mul, add_zero]
    rw [Measure.map_const, measure_univ, one_smul, integral_dirac, integral_const,
      probReal_univ, one_smul]
  · exact (((Homeomorph.mulLeft₀ s hs).trans
      (Homeomorph.addLeft a)).isClosedEmbedding.measurableEmbedding).integral_map f

/-- `ProbabilityTheory.ornsteinUhlenbeckSemigroup` preserves constant observables. -/
lemma ornsteinUhlenbeckSemigroup_const (γ μ σ t c x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ t (fun _ ↦ c) x = c := by
  rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal, integral_const, probReal_univ, one_smul]

/-- At horizon $t = 0$, `ProbabilityTheory.ornsteinUhlenbeckSemigroup` acts as the identity. -/
lemma ornsteinUhlenbeckSemigroup_zero (γ μ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ 0 f x = f x := by
  rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]; simp

/-- Scalar homogeneity of `ProbabilityTheory.ornsteinUhlenbeckSemigroup` in the observable. -/
lemma ornsteinUhlenbeckSemigroup_const_mul (γ μ σ t c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ t (fun y ↦ c * f y) x =
      c * ornsteinUhlenbeckSemigroup γ μ σ t f x := by
  simp_rw [ornsteinUhlenbeckSemigroup_apply, integral_const_mul]

/-- Uniform supremum contraction of `ProbabilityTheory.ornsteinUhlenbeckSemigroup`: if
$|f(y)| \le M$ everywhere, then $|(P_t f)(x)| \le M$. -/
lemma abs_ornsteinUhlenbeckSemigroup_le (γ μ σ t : ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (x : ℝ) :
    |ornsteinUhlenbeckSemigroup γ μ σ t f x| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := ornsteinUhlenbeckKernel γ μ σ t x)
    (f := f) (C := M) (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
  simpa [ornsteinUhlenbeckSemigroup_apply, Real.norm_eq_abs] using h

/-- `ProbabilityTheory.ornsteinUhlenbeckSemigroup` preserves bounded measurable observables. -/
lemma isBoundedMeasurable_ornsteinUhlenbeckSemigroup (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (ornsteinUhlenbeckSemigroup γ μ σ t f) :=
  isBoundedMeasurable_markovStepOp (ornsteinUhlenbeckKernel γ μ σ t) hf

/-- Stationary Gaussian probability measure
$\pi_{\gamma,\mu,\sigma} = \mathcal{N}\bigl(\mu, \mathrm{toNNReal}(\frac{\sigma^2}{2\gamma})\bigr)$
of the one-dimensional Ornstein–Uhlenbeck process. -/
noncomputable def ornsteinUhlenbeckStationaryMeasure (γ μ σ : ℝ) : Measure ℝ :=
  gaussianReal μ (Real.toNNReal (σ ^ 2 / (2 * γ)))

/-- Definitional measure equality for `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure`. -/
lemma ornsteinUhlenbeckStationaryMeasure_def (γ μ σ : ℝ) :
    ornsteinUhlenbeckStationaryMeasure γ μ σ =
      gaussianReal μ (Real.toNNReal (σ ^ 2 / (2 * γ))) := rfl

/-- `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure` is a probability measure on
$(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. -/
instance instIsProbabilityMeasureOrnsteinUhlenbeckStationaryMeasure (γ μ σ : ℝ) :
    IsProbabilityMeasure (ornsteinUhlenbeckStationaryMeasure γ μ σ) := by
  rw [ornsteinUhlenbeckStationaryMeasure_def]; infer_instance

/-- Differential generator $(\mathcal{L}_{\mathrm{OU}} f)(x) = -\gamma(x - \mu) f'(x) +
\frac{1}{2}\sigma^2 f''(x)$ of the one-dimensional Ornstein–Uhlenbeck process. -/
noncomputable def ornsteinUhlenbeckGenerator (γ μ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffusionGenerator (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f x

/-- Definitional function equality for `ProbabilityTheory.ornsteinUhlenbeckGenerator`. -/
lemma ornsteinUhlenbeckGenerator_def (γ μ σ : ℝ) (f : ℝ → ℝ) :
    ornsteinUhlenbeckGenerator γ μ σ f =
      diffusionGenerator (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f := rfl

/-- Operator-level identification of `ProbabilityTheory.ornsteinUhlenbeckGenerator` as a
specialization of `ProbabilityTheory.diffusionGenerator`. -/
lemma ornsteinUhlenbeckGenerator_eq_diffusionGenerator (γ μ σ : ℝ) :
    ornsteinUhlenbeckGenerator γ μ σ =
      diffusionGenerator (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckGenerator`. -/
@[simp, grind =]
lemma ornsteinUhlenbeckGenerator_apply (γ μ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckGenerator γ μ σ f x =
      -γ * (x - μ) * deriv f x + (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv f) x := rfl

/-- `ProbabilityTheory.ornsteinUhlenbeckGenerator` annihilates constant observables. -/
lemma ornsteinUhlenbeckGenerator_const (γ μ σ c x : ℝ) :
    ornsteinUhlenbeckGenerator γ μ σ (fun _ ↦ c) x = 0 := by
  simp [ornsteinUhlenbeckGenerator_apply]

end KernelSemigroupAndGenerator

section ChapmanKolmogorovMehlerAndInvariance

private lemma bind_gaussianReal_ornsteinUhlenbeckKernel (m₀ : ℝ) (v₀ : ℝ≥0) (γ μ σ t : ℝ) :
    (gaussianReal m₀ v₀).bind (ornsteinUhlenbeckKernel γ μ σ t) =
      gaussianReal (ornsteinUhlenbeckMean γ μ t m₀)
        (NNReal.mk (Real.exp (-2 * γ * t)) (Real.exp_nonneg _) * v₀ +
          ornsteinUhlenbeckVar γ σ t) := by
  let a : ℝ := μ * (1 - Real.exp (-γ * t))
  let b : ℝ := Real.exp (-γ * t)
  let s_t : ℝ := Real.sqrt (ornsteinUhlenbeckVar γ σ t)
  let T : ℝ × ℝ → ℝ := fun p ↦ (a + b * p.1) + s_t * p.2
  have hker : ornsteinUhlenbeckKernel γ μ σ t =
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 1)).map T := by
    rw [ornsteinUhlenbeckKernel_def]
    congr 1; funext p; dsimp [T, a, b, s_t, ornsteinUhlenbeckMean]; ring
  change ornsteinUhlenbeckKernel γ μ σ t ∘ₘ gaussianReal m₀ v₀ = _
  rw [hker, ← Measure.map_comp _ _ (by dsimp [T]; fun_prop),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  have hconv : ((gaussianReal m₀ v₀).prod (gaussianReal 0 1)).map T =
      ((gaussianReal m₀ v₀).map (fun y ↦ a + b * y)) ∗
        ((gaussianReal 0 1).map (fun z ↦ 0 + s_t * z)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp [T]
  rw [hconv, TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one, gaussianReal_conv_gaussianReal]
  congr 1
  · dsimp [a, b, ornsteinUhlenbeckMean]; ring
  · congr 1
    · apply NNReal.coe_injective
      simp only [b, NNReal.coe_mul, NNReal.coe_mk]
      have hexp : Real.exp (-γ * t) ^ 2 = Real.exp (-2 * γ * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp]
    · apply NNReal.coe_injective
      simp only [s_t, NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- At horizon $t = 0$, the Ornstein–Uhlenbeck transition kernel is `Kernel.id`. -/
@[simp]
theorem ornsteinUhlenbeckKernel_zero (γ μ σ : ℝ) :
    ornsteinUhlenbeckKernel γ μ σ 0 = Kernel.id := by
  ext x : 1; rw [ornsteinUhlenbeckKernel_apply, Kernel.id_apply]; simp

/-- Chapman–Kolmogorov kernel composition law $\kappa_{s+t} = \kappa_t \circ \kappa_s$ for
$\gamma > 0$ and $s, t \ge 0$. -/
theorem ornsteinUhlenbeckKernel_add {γ s t : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (μ σ : ℝ) :
    ornsteinUhlenbeckKernel γ μ σ (s + t) =
      ornsteinUhlenbeckKernel γ μ σ t ∘ₖ ornsteinUhlenbeckKernel γ μ σ s := by
  ext x : 1
  rw [ornsteinUhlenbeckKernel_apply, Kernel.comp_apply, ornsteinUhlenbeckKernel_apply,
    bind_gaussianReal_ornsteinUhlenbeckKernel, ornsteinUhlenbeckMean_add]
  congr 1; apply NNReal.coe_injective
  rw [coe_ornsteinUhlenbeckVar hγ (add_nonneg hs ht) σ, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mk, coe_ornsteinUhlenbeckVar hγ hs σ, coe_ornsteinUhlenbeckVar hγ ht σ]
  have hexp : Real.exp (-2 * γ * (s + t)) = Real.exp (-2 * γ * t) * Real.exp (-2 * γ * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Chapman–Kolmogorov semigroup identity $(P_{s+t} f)(x) = P_s(P_t f)(x)$ for bounded measurable
observables $f$, $\gamma > 0$, and $s, t \ge 0$. -/
theorem ornsteinUhlenbeckSemigroup_add {γ s t : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (μ σ : ℝ) {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ (s + t) f x =
      ornsteinUhlenbeckSemigroup γ μ σ s (ornsteinUhlenbeckSemigroup γ μ σ t f) x := by
  rw [ornsteinUhlenbeckSemigroup_apply, ornsteinUhlenbeckKernel_add hγ hs ht μ σ,
    Kernel.integral_comp hf.integrable_finite]
  rfl

/-- Coincidence with `TauCeti.Probability.mehler` at $(\gamma, \mu, \sigma) = (1, 0, \sqrt{2})$
for $t \ge 0$. -/
theorem ornsteinUhlenbeckSemigroup_eq_mehler {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2) t f x = TauCeti.Probability.mehler t f x := by
  rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal, TauCeti.Probability.mehler_def]
  have hm : ornsteinUhlenbeckMean 1 0 t x = Real.exp (-t) * x := by
    simp [ornsteinUhlenbeckMean_apply]
  have hv : (ornsteinUhlenbeckVar 1 (Real.sqrt 2) t : ℝ) = 1 - Real.exp (-2 * t) := by
    rw [coe_ornsteinUhlenbeckVar one_pos ht (Real.sqrt 2), Real.sq_sqrt (by positivity)]
    norm_num
  rw [hm, hv]

/-- Semigroup law $M_{s+t} f(x) = M_s(M_t f)(x)$ for `TauCeti.Probability.mehler` on bounded
measurable observables when $s, t \ge 0$. -/
theorem mehler_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurable f) (x : ℝ) :
    TauCeti.Probability.mehler (s + t) f x =
      TauCeti.Probability.mehler s (TauCeti.Probability.mehler t f) x := by
  have heq_t : TauCeti.Probability.mehler t f =
      ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2) t f :=
    funext fun y ↦ (ornsteinUhlenbeckSemigroup_eq_mehler ht f y).symm
  rw [← ornsteinUhlenbeckSemigroup_eq_mehler (add_nonneg hs ht), heq_t,
    ← ornsteinUhlenbeckSemigroup_eq_mehler hs,
    ornsteinUhlenbeckSemigroup_add one_pos hs ht 0 (Real.sqrt 2) hf x]

private lemma map_planar_reflection_gaussianReal {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (c * p.1 + s * p.2, s * p.1 - c * p.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  by_cases hs : 0 ≤ s
  · let θ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos hc1 hc2
    have hsin : Real.sin θ = s := by
      rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
    simpa only [hcos, hsin] using
      (TauCeti.Probability.measurePreserving_reflection_gaussianReal θ).map_eq
  · push Not at hs
    let θ := -Real.arccos c
    have hcos : Real.cos θ = c := by rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    have hsin : Real.sin θ = s := by
      rw [Real.sin_neg, Real.sin_arccos, show 1 - c ^ 2 = (-s) ^ 2 by linarith,
        Real.sqrt_sq (by linarith), neg_neg]
    simpa only [hcos, hsin] using
      (TauCeti.Probability.measurePreserving_reflection_gaussianReal θ).map_eq

private lemma compProd_ornsteinUhlenbeck_eq_map {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (μ σ : ℝ) :
    let v_inf : ℝ := σ ^ 2 / (2 * γ)
    let c : ℝ := Real.exp (-γ * t)
    let s : ℝ := Real.sqrt (1 - Real.exp (-2 * γ * t))
    (ornsteinUhlenbeckStationaryMeasure γ μ σ) ⊗ₘ (ornsteinUhlenbeckKernel γ μ σ t) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (μ + Real.sqrt v_inf * p.1, μ + Real.sqrt v_inf * (c * p.1 + s * p.2))) := by
  intro v_inf c s
  have hv_nonneg : 0 ≤ v_inf := div_nonneg (sq_nonneg σ) (by positivity)
  have hv_t : Real.sqrt (ornsteinUhlenbeckVar γ σ t) = Real.sqrt v_inf * s := by
    rw [coe_ornsteinUhlenbeckVar hγ ht σ, Real.sqrt_mul hv_nonneg]
  have hπ : ornsteinUhlenbeckStationaryMeasure γ μ σ =
      (gaussianReal 0 1).map (fun u : ℝ ↦ μ + Real.sqrt v_inf * u) := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul,
      ornsteinUhlenbeckStationaryMeasure_def]
    simp only [mul_zero, add_zero, mul_one]
    congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_mk, Real.sq_sqrt hv_nonneg, Real.coe_toNNReal _ hv_nonneg]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (μ + Real.sqrt v_inf * p.1, μ + Real.sqrt v_inf * (c * p.1 + s * p.2))
  have hΦ : Measurable Φ := by dsimp [Φ]; fun_prop
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply hΦ hE]
  have hslice : ∀ x : ℝ, ornsteinUhlenbeckKernel γ μ σ t x (Prod.mk x ⁻¹' E) =
      ∫⁻ z, E.indicator 1
          (x, ornsteinUhlenbeckMean γ μ t x + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * z)
        ∂(gaussianReal 0 1) := by
    intro x
    have hkx : ornsteinUhlenbeckKernel γ μ σ t x =
        (gaussianReal 0 1).map
          (fun z : ℝ ↦
            ornsteinUhlenbeckMean γ μ t x + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * z) := by
      rw [ornsteinUhlenbeckKernel_apply, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]
      congr 1; apply NNReal.coe_injective
      simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]
    rw [hkx, Measure.map_apply (by fun_prop) (hE.preimage measurable_prodMk_left),
      ← lintegral_indicator_one ((hE.preimage measurable_prodMk_left).preimage (by fun_prop))]
    rfl
  simp_rw [hslice]
  have hmeas_inner : Measurable (fun x : ℝ ↦ ∫⁻ z, E.indicator 1
      (x, ornsteinUhlenbeckMean γ μ t x + Real.sqrt (ornsteinUhlenbeckVar γ σ t) * z)
      ∂(gaussianReal 0 1)) :=
    (measurable_const.indicator (hE.preimage (by fun_prop)) :
      Measurable fun q : ℝ × ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞)
        (q.1, ornsteinUhlenbeckMean γ μ t q.1 +
          Real.sqrt (ornsteinUhlenbeckVar γ σ t) * q.2)).lintegral_prod_right'
  rw [hπ, lintegral_map hmeas_inner (by fun_prop), ← lintegral_indicator_one (hE.preimage hΦ),
    MeasureTheory.lintegral_prod ((Φ ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator (hE.preimage hΦ)).aemeasurable]
  refine lintegral_congr fun u ↦ lintegral_congr fun z ↦ ?_
  simp only [ornsteinUhlenbeckMean_apply, hv_t, Φ]
  have hpair : (μ + Real.sqrt v_inf * u,
      μ + c * (μ + Real.sqrt v_inf * u - μ) + Real.sqrt v_inf * s * z) =
      (μ + Real.sqrt v_inf * u, μ + Real.sqrt v_inf * (c * u + s * z)) := by ext <;> ring
  rw [hpair]
  by_cases hmem : (μ + Real.sqrt v_inf * u, μ + Real.sqrt v_inf * (c * u + s * z)) ∈ E
  · have hp : (u, z) ∈ (fun p : ℝ × ℝ ↦
        (μ + Real.sqrt v_inf * p.1, μ + Real.sqrt v_inf * (c * p.1 + s * p.2))) ⁻¹' E := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]; rfl
  · have hp : (u, z) ∉ (fun p : ℝ × ℝ ↦
        (μ + Real.sqrt v_inf * p.1, μ + Real.sqrt v_inf * (c * p.1 + s * p.2))) ⁻¹' E := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hp]

private lemma map_swap_compProd_ornsteinUhlenbeck {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (μ σ : ℝ) :
    ((ornsteinUhlenbeckStationaryMeasure γ μ σ) ⊗ₘ
      (ornsteinUhlenbeckKernel γ μ σ t)).map Prod.swap =
      (ornsteinUhlenbeckStationaryMeasure γ μ σ) ⊗ₘ (ornsteinUhlenbeckKernel γ μ σ t) := by
  let v_inf : ℝ := σ ^ 2 / (2 * γ)
  let c : ℝ := Real.exp (-γ * t)
  let s : ℝ := Real.sqrt (1 - Real.exp (-2 * γ * t))
  have hs_nonneg : 0 ≤ 1 - Real.exp (-2 * γ * t) := by
    have hle : -2 * γ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
    have hexp : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr hle
    linarith
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [Real.sq_sqrt hs_nonneg, sq, ← Real.exp_add]
    rw [show -γ * t + -γ * t = -2 * γ * t by ring]; ring
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (μ + Real.sqrt v_inf * p.1, μ + Real.sqrt v_inf * (c * p.1 + s * p.2))
  let R : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c * p.1 + s * p.2, s * p.1 - c * p.2)
  have hΦ : Measurable Φ := by dsimp [Φ]; fun_prop
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hjoint : (ornsteinUhlenbeckStationaryMeasure γ μ σ) ⊗ₘ
      (ornsteinUhlenbeckKernel γ μ σ t) = γ₂.map Φ :=
    compProd_ornsteinUhlenbeck_eq_map hγ ht μ σ
  have hcomp : (Prod.swap ∘ Φ) ∘ R = Φ := by
    funext p; dsimp [Φ, R]; ext
    · rw [show c * (c * p.1 + s * p.2) + s * (s * p.1 - c * p.2) = (c ^ 2 + s ^ 2) * p.1 by ring,
        hcs, one_mul]
    · ring
  calc
    ((ornsteinUhlenbeckStationaryMeasure γ μ σ) ⊗ₘ
        (ornsteinUhlenbeckKernel γ μ σ t)).map Prod.swap
      = (γ₂.map Φ).map Prod.swap := by rw [hjoint]
    _ = γ₂.map (Prod.swap ∘ Φ) := Measure.map_map measurable_swap hΦ
    _ = (γ₂.map R).map (Prod.swap ∘ Φ) := by rw [map_planar_reflection_gaussianReal hcs]
    _ = γ₂.map ((Prod.swap ∘ Φ) ∘ R) := Measure.map_map (measurable_swap.comp hΦ) hR
    _ = γ₂.map Φ := by rw [hcomp]
    _ = (ornsteinUhlenbeckStationaryMeasure γ μ σ) ⊗ₘ (ornsteinUhlenbeckKernel γ μ σ t) :=
        hjoint.symm

/-- Detailed-balance reversibility of `ProbabilityTheory.ornsteinUhlenbeckKernel` with respect to
`ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure` for $\gamma > 0$ and $t \ge 0$. -/
theorem isReversible_ornsteinUhlenbeckKernel {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (μ σ : ℝ) :
    (ornsteinUhlenbeckKernel γ μ σ t).IsReversible
      (ornsteinUhlenbeckStationaryMeasure γ μ σ) := by
  intro A B hA hB
  let π := ornsteinUhlenbeckStationaryMeasure γ μ σ
  let κ := ornsteinUhlenbeckKernel γ μ σ t
  have hrect : ∀ {S T : Set ℝ}, MeasurableSet S → MeasurableSet T →
      ∫⁻ x in S, κ x T ∂π = (π ⊗ₘ κ) (S ×ˢ T) := by
    intro S T hS hT
    rw [Measure.compProd_apply (hS.prod hT), ← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx, Set.mk_preimage_prod_right hx]
    · simp [hx, Set.mk_preimage_prod_right_eq_empty hx]
  have hpre : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by ext p; exact and_comm
  rw [hrect hA hB, hrect hB hA]
  calc (π ⊗ₘ κ) (A ×ˢ B)
      = (π ⊗ₘ κ) (Prod.swap ⁻¹' (B ×ˢ A)) := by rw [hpre]
    _ = ((π ⊗ₘ κ).map Prod.swap) (B ×ˢ A) :=
        (Measure.map_apply measurable_swap (hB.prod hA)).symm
    _ = (π ⊗ₘ κ) (B ×ˢ A) := by
        dsimp [π, κ]; rw [map_swap_compProd_ornsteinUhlenbeck hγ ht μ σ]

/-- Stationarity of `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure` for $\gamma > 0$ and
$t \ge 0$. -/
theorem invariant_ornsteinUhlenbeckKernel {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (μ σ : ℝ) :
    (ornsteinUhlenbeckKernel γ μ σ t).Invariant
      (ornsteinUhlenbeckStationaryMeasure γ μ σ) :=
  (isReversible_ornsteinUhlenbeckKernel hγ ht μ σ).invariant

/-- Symmetry of `ProbabilityTheory.ornsteinUhlenbeckSemigroup` in $L^2(\pi_{\gamma,\mu,\sigma})$
for bounded measurable $f, g$, $\gamma > 0$, and $t \ge 0$. -/
theorem integral_mul_ornsteinUhlenbeckSemigroup_comm {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (μ σ : ℝ) {f g : ℝ → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    ∫ x, g x * ornsteinUhlenbeckSemigroup γ μ σ t f x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ σ) =
      ∫ x, f x * ornsteinUhlenbeckSemigroup γ μ σ t g x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ σ) := by
  let π := ornsteinUhlenbeckStationaryMeasure γ μ σ
  let κ := ornsteinUhlenbeckKernel γ μ σ t
  let G : ℝ × ℝ → ℝ := fun p ↦ g p.1 * f p.2
  have hG_bm : IsBoundedMeasurable G := by
    rcases hf with ⟨hfm, Mf, hMf⟩
    rcases hg with ⟨hgm, Mg, hMg⟩
    refine ⟨(hgm.comp measurable_fst).mul (hfm.comp measurable_snd),
      max Mg 0 * max Mf 0, fun p ↦ ?_⟩
    dsimp [G]; rw [abs_mul]
    exact mul_le_mul ((hMg p.1).trans (le_max_left Mg 0))
      ((hMf p.2).trans (le_max_left Mf 0)) (abs_nonneg _) (le_max_right Mg 0)
  have hG_int : Integrable G (π ⊗ₘ κ) := hG_bm.integrable_finite
  have hG_swap_bm : IsBoundedMeasurable (fun p : ℝ × ℝ ↦ G p.swap) :=
    ⟨hG_bm.measurable.comp measurable_swap,
      let ⟨M, hM⟩ := hG_bm.exists_abs_le; ⟨M, fun p ↦ hM p.swap⟩⟩
  have hswap := map_swap_compProd_ornsteinUhlenbeck hγ ht μ σ
  have hlhs : ∫ x, g x * ornsteinUhlenbeckSemigroup γ μ σ t f x ∂π = ∫ p, G p ∂(π ⊗ₘ κ) := by
    rw [Measure.integral_compProd hG_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [G, κ]; rw [integral_const_mul, ornsteinUhlenbeckSemigroup_apply]
  have hrhs : ∫ x, f x * ornsteinUhlenbeckSemigroup γ μ σ t g x ∂π =
      ∫ p, G p.swap ∂(π ⊗ₘ κ) := by
    rw [Measure.integral_compProd hG_swap_bm.integrable_finite]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [G, κ, Prod.swap]; simp_rw [mul_comm (g _) (f x)]
    rw [integral_const_mul, ornsteinUhlenbeckSemigroup_apply]
  rw [hlhs, hrhs]
  calc
    ∫ p, G p ∂(π ⊗ₘ κ) = ∫ p, G p ∂((π ⊗ₘ κ).map Prod.swap) := by dsimp [π, κ]; rw [hswap]
    _ = ∫ p, G p.swap ∂(π ⊗ₘ κ) :=
        integral_map measurable_swap.aemeasurable
          (by dsimp [π, κ]; rw [hswap]; exact hG_int.aestronglyMeasurable)

/-- Negative witness: for $\gamma > 0$, $t > 0$, and $\nu \ne \mu$, the shifted Gaussian measure
$\mathcal{N}\bigl(\nu, \mathrm{toNNReal}(\frac{\sigma^2}{2\gamma})\bigr)$ is not invariant for
`ProbabilityTheory.ornsteinUhlenbeckKernel` $\gamma$ $\mu$ $\sigma$ $t$. -/
theorem not_invariant_ornsteinUhlenbeckKernel_of_ne {γ t μ ν : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hν : ν ≠ μ) (σ : ℝ) :
    ¬ (ornsteinUhlenbeckKernel γ μ σ t).Invariant
        (gaussianReal ν (Real.toNNReal (σ ^ 2 / (2 * γ)))) := by
  intro hinv
  have hbind := hinv.def
  rw [bind_gaussianReal_ornsteinUhlenbeckKernel] at hbind
  have hmean : (∫ x, x ∂(gaussianReal (ornsteinUhlenbeckMean γ μ t ν)
      (NNReal.mk (Real.exp (-2 * γ * t)) (Real.exp_nonneg _) * Real.toNNReal (σ ^ 2 / (2 * γ)) +
        ornsteinUhlenbeckVar γ σ t))) =
      ∫ x, x ∂(gaussianReal ν (Real.toNNReal (σ ^ 2 / (2 * γ)))) :=
    congrArg (fun m : Measure ℝ ↦ ∫ x, x ∂m) hbind
  rw [integral_id_gaussianReal, integral_id_gaussianReal, ornsteinUhlenbeckMean_apply] at hmean
  have hexp_lt : Real.exp (-γ * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) ht)
  rcases mul_eq_zero.mp (show (1 - Real.exp (-γ * t)) * (ν - μ) = 0 by linarith) with h1 | h2
  · linarith
  · exact sub_ne_zero.mpr hν h2

end ChapmanKolmogorovMehlerAndInvariance

end ProbabilityTheory
