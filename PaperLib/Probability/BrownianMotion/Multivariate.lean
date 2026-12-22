module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Filtered
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.Adapted
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Multivariate Brownian motion, linear images, stopped second moments, and tail bounds

This module defines filtered multivariate Brownian motion with positive semidefinite covariance
matrix `K` on `EuclideanSpace ℝ ι`, proves its stability under linear transformations, establishes
the compensated cross-coordinate and squared-norm martingales together with the stopped second
moment identity `E[‖B_τ‖²] = tr(K) · E[τ]`, and derives one-sided and two-sided exponential tail
bounds and cosine-exponential martingales for a one-dimensional standard Brownian motion.

## Main definitions

* `PaperLib.Probability.IsFilteredBrownian`: a filtered `ι`-dimensional Brownian motion with mean
  zero and positive semidefinite covariance matrix `K`.

## Main results

* `PaperLib.Probability.IsFilteredBrownian.linearMap`: applying a linear map `A` to a filtered
  Brownian motion with covariance `K` yields a filtered Brownian motion with covariance `A K Aᵀ`.
* `PaperLib.Probability.IsFilteredBrownian.coord_isFilteredPreBrownianReal`: any unit-variance
  coordinate of a filtered multivariate Brownian motion is a standard 1D filtered pre-Brownian
  motion.
* `PaperLib.Probability.IsFilteredBrownian.martingale_norm_sq_sub_trace`: `‖B_t‖² - tr(K) · t` is
  a martingale.
* `PaperLib.Probability.IsFilteredBrownian.integral_norm_sq_stoppedValue`: for
  everywhere-continuous trajectories and a bounded stopping time `τ`, `E[‖B_τ‖²] = tr(K) · E[τ]`
  (in particular `|ι| · E[τ]` when `K = 1`).
* `PaperLib.Probability.measure_exists_le_ge_le_exp`,
  `PaperLib.Probability.measureReal_exists_le_ge_le_exp`,
  `PaperLib.Probability.measureReal_exists_le_abs_ge_le_two_mul_exp`, and the barrier forms
  `PaperLib.Probability.measureReal_exists_le_ge_le_exp_div`,
  `PaperLib.Probability.measureReal_exists_le_abs_ge_le_two_mul_exp_div`: one-sided and two-sided
  exponential tail bounds for the running maximum of 1D standard Brownian motion.
* `PaperLib.Probability.martingale_cos_mul_exp`: `t ↦ cos(θ * W_t) * exp(θ² * t / 2)` is a
  martingale for standard 1D filtered Brownian motion and any frequency `θ : ℝ`.

## References

* B. Øksendal, *Stochastic Differential Equations*, 6th edition, Springer, 2003,
  doi:10.1007/978-3-642-14394-6.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd edition, Springer, 1999,
  Chapter II, Propositions II.1.2, II.1.4, and II.1.8, doi:10.1007/978-3-662-06400-9.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd edition, Springer,
  1991, Chapter 1 and Chapter 2.
* Xinyu Wu, *A Stochastic Calculus Approach to the Oracle Separation of BQP and PH*,
  doi:10.4086/toc.2022.v018a017 (2022) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Matrix RealInnerProductSpace Topology

namespace PaperLib.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Filtered multivariate Brownian motion -/

/-- A filtered `ι`-dimensional **Brownian motion** with mean `0` and covariance matrix `K` relative
to a filtration `ℱ` under `P`: `K` is positive semidefinite, `B 0 = 0` almost surely, `B` is
adapted to `ℱ`, every increment `B t - B s` (`s ≤ t`) is independent of `ℱ s` and has centered
multivariate Gaussian law `N(0, (t - s) • K)`, and almost all trajectories are continuous. -/
structure IsFilteredBrownian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (K : Matrix ι ι ℝ) (P : Measure Ω := by volume_tac) : Prop where
  /-- The covariance matrix is positive semidefinite. -/
  posSemidef : K.PosSemidef
  /-- The process starts at `0` almost surely. -/
  ae_zero : ∀ᵐ ω ∂P, B 0 ω = 0
  /-- The process is adapted to the filtration `ℱ`. -/
  adapted : Adapted ℱ B
  /-- Increments after time `s` are independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → Indep (.comap (B t - B s) inferInstance) (ℱ s) P
  /-- Increments `B t - B s` have centered Gaussian law with covariance `(t - s) • K`. -/
  hasLaw_sub ⦃s t : ℝ≥0⦄ : s ≤ t →
    HasLaw (B t - B s) (multivariateGaussian 0 (((t : ℝ) - s) • K)) P
  /-- Almost all trajectories are continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (B · ω)

namespace IsFilteredBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
  {K : Matrix ι ι ℝ} {P : Measure Ω}

/-- The underlying measure of a filtered Brownian motion is a probability measure. -/
theorem isProbabilityMeasure (hB : IsFilteredBrownian ℱ B K P) : IsProbabilityMeasure P :=
  (hB.hasLaw_sub (le_refl 0)).isProbabilityMeasure

/-- At time `t`, `B t` has centered multivariate Gaussian law `N(0, t • K)`. -/
theorem hasLaw_eval (hB : IsFilteredBrownian ℱ B K P) (t : ℝ≥0) :
    HasLaw (B t) (multivariateGaussian 0 ((t : ℝ) • K)) P := by
  have h0 : (0 : ℝ≥0) ≤ t := bot_le
  have hsub := hB.hasLaw_sub h0
  simp only [NNReal.coe_zero, sub_zero] at hsub
  refine hsub.congr ?_
  filter_upwards [hB.ae_zero] with ω hω
  simp [Pi.sub_apply, hω]

/-- Each coordinate `B t ω i` has finite `Lᵖ` norm for every finite `p`. -/
theorem memLp_coord (hB : IsFilteredBrownian ℱ B K P) (t : ℝ≥0) (i : ι) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ (B t ω).ofLp i) p P := by
  have hproj : HasLaw (fun ω ↦ (B t ω).ofLp i)
      (gaussianReal 0 (((t : ℝ) * K i i).toNNReal)) P := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (hB.posSemidef.smul t.coe_nonneg) (i := i)
    simpa only [Function.comp_def, PiLp.zero_apply, Matrix.smul_apply, smul_eq_mul] using
      hmp.hasLaw.comp (hB.hasLaw_eval t)
  exact hproj.memLp (memLp_id_gaussianReal' p hp)

/-- Each coordinate increment `B t ω i - B s ω i` (`s ≤ t`) has law `N(0, (t - s) K_{ii})`. -/
theorem hasLaw_coord_sub (hB : IsFilteredBrownian ℱ B K P) {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    HasLaw (fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i)
      (gaussianReal 0 ((((t : ℝ) - s) * K i i).toNNReal)) P := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
    (hB.posSemidef.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))) (i := i)
  simpa only [Function.comp_def, Pi.sub_apply, PiLp.sub_apply, PiLp.zero_apply,
    Matrix.smul_apply, smul_eq_mul] using hmp.hasLaw.comp (hB.hasLaw_sub hst)

/-- Each coordinate increment `B t ω i - B s ω i` (`s ≤ t`) has expectation zero. -/
theorem integral_coord_sub (hB : IsFilteredBrownian ℱ B K P) {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    ∫ ω, ((B t ω).ofLp i - (B s ω).ofLp i) ∂P = 0 := by
  rw [(hB.hasLaw_coord_sub hst i).integral_eq, integral_id_gaussianReal]

/-- The expected product of two coordinate increments equals the elapsed time times `K i j`. -/
theorem integral_coord_sub_mul_coord_sub (hB : IsFilteredBrownian ℱ B K P) {s t : ℝ≥0}
    (hst : s ≤ t) (i j : ι) :
    ∫ ω, ((B t ω).ofLp i - (B s ω).ofLp i) * ((B t ω).ofLp j - (B s ω).ofLp j) ∂P =
      ((t : ℝ) - s) * K i j := by
  have hP := hB.isProbabilityMeasure
  have hcov : cov[fun x : EuclideanSpace ℝ ι ↦ x.ofLp i, fun x : EuclideanSpace ℝ ι ↦ x.ofLp j;
      multivariateGaussian 0 (((t : ℝ) - s) • K)] = ((t : ℝ) - s) * K i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
        (hB.posSemidef.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))) i j
  have hcov' := (hB.hasLaw_sub hst).covariance_comp
    (f := fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) (g := fun x : EuclideanSpace ℝ ι ↦ x.ofLp j)
    (by fun_prop) (by fun_prop)
  have hcov'' : cov[fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i,
      fun ω ↦ (B t ω).ofLp j - (B s ω).ofLp j; P] = ((t : ℝ) - s) * K i j := by
    simpa only [Function.comp_def, Pi.sub_apply, PiLp.sub_apply] using hcov'.trans hcov
  have hi2 : MemLp (fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i) 2 P :=
    (hB.memLp_coord t i (by simp)).sub (hB.memLp_coord s i (by simp))
  have hj2 : MemLp (fun ω ↦ (B t ω).ofLp j - (B s ω).ofLp j) 2 P :=
    (hB.memLp_coord t j (by simp)).sub (hB.memLp_coord s j (by simp))
  rw [covariance_eq_sub hi2 hj2, hB.integral_coord_sub hst i, hB.integral_coord_sub hst j,
    mul_zero, sub_zero] at hcov''
  exact hcov''

/-- A linear image `A B_t` of a filtered Brownian motion with covariance `K` is a filtered
Brownian motion with covariance `A K Aᵀ`. -/
theorem linearMap {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hB : IsFilteredBrownian ℱ B K P) (A : Matrix κ ι ℝ) :
    IsFilteredBrownian ℱ (fun t ω ↦ Matrix.toEuclideanLin A (B t ω))
      (A * K * Aᵀ) P where
  posSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.posSemidef.mul_mul_conjTranspose_same A
  ae_zero := by
    filter_upwards [hB.ae_zero] with ω hω
    simp [hω]
  adapted t := (Matrix.toEuclideanLin A).toContinuousLinearMap.measurable.comp (hB.adapted t)
  indep_sub s t hst := by
    have hsub : (fun ω ↦ Matrix.toEuclideanLin A (B t ω)) -
        (fun ω ↦ Matrix.toEuclideanLin A (B s ω)) =
        (Matrix.toEuclideanLin A) ∘ (B t - B s) := by
      ext ω
      simp [Pi.sub_apply]
    rw [hsub, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.indep_sub hst)
      (MeasurableSpace.comap_mono
        (Matrix.toEuclideanLin A).toContinuousLinearMap.measurable.comap_le)
  hasLaw_sub s t hst := by
    have hsub : (fun ω ↦ Matrix.toEuclideanLin A (B t ω)) -
        (fun ω ↦ Matrix.toEuclideanLin A (B s ω)) =
        fun ω ↦ Matrix.toEuclideanLin A ((B t - B s) ω) := by
      ext ω
      simp [Pi.sub_apply]
    rw [hsub]
    have hlaw := (hB.hasLaw_sub hst).affine_multivariateGaussian
      (hB.posSemidef.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))) A 0
    simpa [Matrix.mul_smul, Matrix.smul_mul] using hlaw
  ae_continuous := by
    filter_upwards [hB.ae_continuous] with ω hω
    exact (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp hω

/-- Any coordinate with unit diagonal variance `K i i = 1` is a standard one-dimensional filtered
pre-Brownian motion. -/
theorem coord_isFilteredPreBrownianReal (hB : IsFilteredBrownian ℱ B K P) {i : ι}
    (hK : K i i = 1) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ (fun t ω ↦ (B t ω).ofLp i) P := by
  have hadapt : Adapted ℱ (fun t ω ↦ (B t ω).ofLp i) :=
    fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hB.adapted t)
  refine hadapt.isFilteredPreBrownianReal ?_ ?_
  · intro t
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (hB.posSemidef.smul t.coe_nonneg) (i := i)
    simpa only [Function.comp_def, PiLp.zero_apply, Matrix.smul_apply, smul_eq_mul,
      hK, mul_one, Real.toNNReal_coe] using hmp.hasLaw.comp (hB.hasLaw_eval t)
  · intro s t hst
    have hsub : (fun ω ↦ (B t ω).ofLp i) - (fun ω ↦ (B s ω).ofLp i) =
        (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (B t - B s) := by
      ext ω
      simp [Pi.sub_apply]
    rw [hsub, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.indep_sub hst)
      (MeasurableSpace.comap_mono (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comap_le)

/-- Any coordinate with unit diagonal variance `K i i = 1` is a standard one-dimensional
Brownian motion (`ProbabilityTheory.IsBrownianReal`). -/
theorem coord_isBrownianReal (hB : IsFilteredBrownian ℱ B K P) {i : ι} (hK : K i i = 1) :
    IsBrownianReal (fun t ω ↦ (B t ω).ofLp i) P where
  toIsPreBrownianReal := (hB.coord_isFilteredPreBrownianReal hK).toIsPreBrownianReal
  cont := by
    filter_upwards [hB.ae_continuous] with ω hω
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω

/-! ### Martingales and stopped second moments -/

/-- A function of a future multivariate increment has conditional expectation given `ℱ s` equal to
its unconditional expectation. -/
theorem condExp_comp_sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hB : IsFilteredBrownian ℱ B K P) {s t : ℝ≥0} (hst : s ≤ t)
    {g : EuclideanSpace ℝ ι → E} (hg : StronglyMeasurable g) :
    P[fun ω ↦ g (B t ω - B s ω) | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, g (B t ω - B s ω) ∂P := by
  have hP := hB.isProbabilityMeasure
  exact condExp_indep_eq (hB.adapted.measurable.sub hB.adapted.measurable).comap_le (ℱ.le s)
    (hg.comp_measurable (comap_measurable (B t - B s))) (hB.indep_sub hst)

/-- Each coordinate process `t ↦ B t ω i` is a martingale relative to `ℱ`. -/
theorem martingale_coord (hB : IsFilteredBrownian ℱ B K P) (i : ι) :
    Martingale (fun t ω ↦ (B t ω).ofLp i) ℱ P := by
  have hP := hB.isProbabilityMeasure
  refine ⟨fun t ↦ ((EuclideanSpace.proj (𝕜 :=
    ℝ) i).measurable.comp (hB.adapted t)).stronglyMeasurable,
    fun {s t} hst ↦ ?_⟩
  have hsub := hB.condExp_comp_sub_eq_integral hst
    (g := fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) (by fun_prop)
  have hint_t : Integrable (fun ω ↦ (B t ω).ofLp i) P :=
    (hB.memLp_coord t i (by simp)).integrable one_le_two
  have hint_s : Integrable (fun ω ↦ (B s ω).ofLp i) P :=
    (hB.memLp_coord s i (by simp)).integrable one_le_two
  have hs_m : StronglyMeasurable[ℱ s] (fun ω ↦ (B s ω).ofLp i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hB.adapted s)).stronglyMeasurable
  have hlin : P[fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i | ℱ s] =ᵐ[P]
      P[fun ω ↦ (B t ω).ofLp i | ℱ s] - P[fun ω ↦ (B s ω).ofLp i | ℱ s] :=
    MeasureTheory.condExp_sub (m := ℱ s) hint_t hint_s
  filter_upwards [hsub, hlin] with ω hzero hdiff
  rw [condExp_of_stronglyMeasurable (ℱ.le s) hs_m hint_s] at hdiff
  simp only [Pi.sub_apply, PiLp.sub_apply, hB.integral_coord_sub hst i] at hzero hdiff
  linarith

/-- The compensated coordinate product `B_t^{(i)} B_t^{(j)} - K_{ij} t` is a martingale. -/
theorem martingale_coord_mul_sub (hB : IsFilteredBrownian ℱ B K P) (i j : ι) :
    Martingale (fun t ω ↦ (B t ω).ofLp i * (B t ω).ofLp j - K i j * (t : ℝ)) ℱ P := by
  have hP := hB.isProbabilityMeasure
  have hadapt : StronglyAdapted ℱ (fun t ω ↦ (B t ω).ofLp i * (B t ω).ofLp j - K i j * (t : ℝ)) :=
    fun t ↦ ((((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hB.adapted t)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp (hB.adapted t))).sub
      measurable_const).stronglyMeasurable
  refine ⟨hadapt, fun {s t} hst ↦ ?_⟩
  set Xi := fun ω ↦ (B s ω).ofLp i
  set Xj := fun ω ↦ (B s ω).ofLp j
  set Di := fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i
  set Dj := fun ω ↦ (B t ω).ofLp j - (B s ω).ofLp j
  have hXi_m : StronglyMeasurable[ℱ s] Xi :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hB.adapted s)).stronglyMeasurable
  have hXj_m : StronglyMeasurable[ℱ s] Xj :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp (hB.adapted s)).stronglyMeasurable
  have hXi2 : MemLp Xi 2 P := hB.memLp_coord s i (by simp)
  have hXj2 : MemLp Xj 2 P := hB.memLp_coord s j (by simp)
  have hDi2 : MemLp Di 2 P := (hB.memLp_coord t i (by simp)).sub hXi2
  have hDj2 : MemLp Dj 2 P := (hB.memLp_coord t j (by simp)).sub hXj2
  have hDi1 : Integrable Di P := hDi2.integrable one_le_two
  have hDj1 : Integrable Dj P := hDj2.integrable one_le_two
  have hXiXj : Integrable (fun ω ↦ Xi ω * Xj ω) P := hXi2.integrable_mul hXj2
  have hXiDj : Integrable (fun ω ↦ Xi ω * Dj ω) P := hXi2.integrable_mul hDj2
  have hXjDi : Integrable (fun ω ↦ Xj ω * Di ω) P := hXj2.integrable_mul hDi2
  have hDiDj : Integrable (fun ω ↦ Di ω * Dj ω) P := hDi2.integrable_mul hDj2
  have hdecomp : (fun ω ↦ (B t ω).ofLp i * (B t ω).ofLp j - K i j * (t : ℝ)) =
      (((fun ω ↦ Xi ω * Xj ω) + (fun ω ↦ Xi ω * Dj ω)) +
        ((fun ω ↦ Xj ω * Di ω) + (fun ω ↦ Di ω * Dj ω))) - (fun _ ↦ K i j * (t : ℝ)) := by
    ext ω
    simp only [Pi.sub_apply, Pi.add_apply, Xi, Xj, Di, Dj]
    ring
  dsimp only
  rw [hdecomp]
  have hlin1 := MeasureTheory.condExp_sub (m := ℱ s)
    ((hXiXj.add hXiDj).add (hXjDi.add hDiDj)) (integrable_const (K i j * (t : ℝ)))
  have hlin2 := MeasureTheory.condExp_add (m := ℱ s) (hXiXj.add hXiDj) (hXjDi.add hDiDj)
  have hlin3 := MeasureTheory.condExp_add (m := ℱ s) hXiXj hXiDj
  have hlin4 := MeasureTheory.condExp_add (m := ℱ s) hXjDi hDiDj
  have h1 : P[fun ω ↦ Xi ω * Xj ω | ℱ s] =ᵐ[P] fun ω ↦ Xi ω * Xj ω :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) (hXi_m.mul hXj_m) hXiXj)
  have h2 : P[fun ω ↦ Xi ω * Dj ω | ℱ s] =ᵐ[P] fun _ ↦ 0 := by
    have hpull : P[fun ω ↦ Xi ω * Dj ω | ℱ s] =ᵐ[P] Xi * P[Dj | ℱ s] :=
      condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hXi_m hXiDj hDj1
    have hDj0 := hB.condExp_comp_sub_eq_integral hst
      (g := fun x : EuclideanSpace ℝ ι ↦ x.ofLp j) (by fun_prop)
    filter_upwards [hpull, hDj0] with ω hp h0
    simp only [Pi.mul_apply, PiLp.sub_apply, hB.integral_coord_sub hst j] at hp h0
    rw [hp, h0, mul_zero]
  have h3 : P[fun ω ↦ Xj ω * Di ω | ℱ s] =ᵐ[P] fun _ ↦ 0 := by
    have hpull : P[fun ω ↦ Xj ω * Di ω | ℱ s] =ᵐ[P] Xj * P[Di | ℱ s] :=
      condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hXj_m hXjDi hDi1
    have hDi0 := hB.condExp_comp_sub_eq_integral hst
      (g := fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) (by fun_prop)
    filter_upwards [hpull, hDi0] with ω hp h0
    simp only [Pi.mul_apply, PiLp.sub_apply, hB.integral_coord_sub hst i] at hp h0
    rw [hp, h0, mul_zero]
  have h4 : P[fun ω ↦ Di ω * Dj ω | ℱ s] =ᵐ[P] fun _ ↦ ((t : ℝ) - s) * K i j := by
    have hprod := hB.condExp_comp_sub_eq_integral hst
      (g := fun x : EuclideanSpace ℝ ι ↦ x.ofLp i * x.ofLp j) (by fun_prop)
    filter_upwards [hprod] with ω hω
    simpa only [PiLp.sub_apply, hB.integral_coord_sub_mul_coord_sub hst i j] using hω
  filter_upwards [hlin1, hlin2, hlin3, hlin4, h1, h2, h3, h4] with ω hl1 hl2 hl3 hl4 e1 e2 e3 e4
  simp only [Pi.sub_apply, Pi.add_apply] at hl1 hl2 hl3 hl4
  rw [hl1, condExp_const (ℱ.le s), hl2, hl3, hl4, e1, e2, e3, e4]
  simp only [Xi, Xj]
  ring

/-- The compensated squared Euclidean norm `‖B_t‖² - tr(K) · t` is a martingale. -/
theorem martingale_norm_sq_sub_trace (hB : IsFilteredBrownian ℱ B K P) :
    Martingale (fun t ω ↦ ‖B t ω‖ ^ 2 - K.trace * (t : ℝ)) ℱ P := by
  have hP := hB.isProbabilityMeasure
  have hfin (s : Finset ι) : Martingale
      (fun t ω ↦ ∑ i ∈ s, ((B t ω).ofLp i * (B t ω).ofLp i - K i i * (t : ℝ))) ℱ P := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using martingale_const ℱ P (0 : ℝ)
    | insert a s ha ih =>
      have hadd := (hB.martingale_coord_mul_sub a a).add ih
      convert hadd using 1
      ext t ω
      simp [Finset.sum_insert ha]
  have hsum := hfin Finset.univ
  convert hsum using 1
  ext t ω
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_sub_distrib, ← Finset.sum_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Real.norm_eq_abs, sq_abs]
  simp only [sq]

/-- **Stopped second moment of multivariate Brownian motion**: for a filtered Brownian motion `B`
with covariance matrix `K` and everywhere-continuous paths, and any bounded stopping time `τ ≤ T`,
`E[‖B_τ‖²] = tr(K) · E[τ]`. -/
theorem integral_norm_sq_stoppedValue (hB : IsFilteredBrownian ℱ B K P)
    (hcont : ∀ ω, Continuous (B · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, ‖stoppedValue B τ ω‖ ^ 2 ∂P = K.trace * ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
  have hP := hB.isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖B t ω‖ ^ 2 - K.trace * (t : ℝ)
  have hM : Martingale M ℱ P := hB.martingale_norm_sq_sub_trace
  have hMcont : ∀ ω, Continuous (M · ω) := fun ω ↦
    ((hcont ω).norm.pow 2).sub (continuous_const.mul NNReal.continuous_coe)
  have hMprog : IsStronglyProgressive ℱ M :=
    hM.stronglyAdapted.isStronglyProgressive_of_continuous hMcont
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ M t ω) :=
    Filter.Eventually.of_forall fun ω t ↦ (hMcont ω).continuousAt.continuousWithinAt
  have hstop := hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    hMprog hMrc hτ hb
  have hint_M : Integrable (stoppedValue M τ) P := by
    rw [integrable_congr hstop]
    exact integrable_condExp
  have hint_tau : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P := by
    have hτ_meas : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
    have hmeas : Measurable (fun ω ↦ ((τ ω).untopA : ℝ)) := by
      have h1 : Measurable (fun x : WithTop ℝ≥0 ↦ x.untopA) := by
        refine measurable_of_Iic fun r ↦ ?_
        by_cases h0 : (Classical.arbitrary ℝ≥0) ≤ r
        · have heq : (fun x : WithTop ℝ≥0 ↦ x.untopA) ⁻¹' Iic r =
              Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
            ext x
            cases x with
            | top => simp [h0]
            | coe a =>
              change a ≤ r ↔ (a : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) ∨ (a : WithTop ℝ≥0) = ⊤
              exact ⟨fun h ↦ Or.inl (WithTop.coe_le_coe.2 h), fun h ↦
                h.elim WithTop.coe_le_coe.1 (fun h' ↦ absurd h' WithTop.coe_ne_top)⟩
          rw [heq]
          exact measurableSet_Iic.union (measurableSet_singleton ⊤)
        · have heq : (fun x : WithTop ℝ≥0 ↦ x.untopA) ⁻¹' Iic r = Iic (r : WithTop ℝ≥0) := by
            ext x
            cases x with
            | top =>
              change (Classical.arbitrary ℝ≥0) ≤ r ↔ (⊤ : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)
              exact iff_of_false h0 (not_le.2 (WithTop.coe_lt_top r))
            | coe a =>
              change a ≤ r ↔ (a : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)
              exact WithTop.coe_le_coe.symm
          rw [heq]
          exact measurableSet_Iic
      exact (NNReal.continuous_coe.measurable.comp h1).comp hτ_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable (T : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hle : (τ ω).untopA ≤ T := by
      cases h : τ ω with
      | top => exact absurd (h ▸ hb ω) (not_le.2 (WithTop.coe_lt_top T))
      | coe r =>
        have h' : (r : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := h ▸ hb ω
        exact WithTop.coe_le_coe.1 h'
    exact NNReal.coe_le_coe.2 hle
  have hM_eq : stoppedValue M τ =
      fun ω ↦ ‖stoppedValue B τ ω‖ ^ 2 - K.trace * ((τ ω).untopA : ℝ) := by
    ext ω
    simp only [M, stoppedValue]
  have hint_norm : Integrable (fun ω ↦ ‖stoppedValue B τ ω‖ ^ 2) P := by
    have hadd := hint_M.add (hint_tau.const_mul K.trace)
    refine hadd.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, hM_eq]
    ring
  have hzero : ∫ ω, stoppedValue M τ ω ∂P = 0 := by
    have hMT0 : ∫ ω, M T ω ∂P = ∫ ω, M 0 ω ∂P := by
      have h := hM.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
      simpa only [setIntegral_univ, bot_eq_zero] using h.symm
    rw [integral_congr_ae hstop, integral_condExp hτ.measurableSpace_le, hMT0]
    have hM0 : M 0 =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hB.ae_zero] with ω hω
      simp [M, hω]
    rw [integral_congr_ae hM0, integral_zero]
  rw [hM_eq, integral_sub hint_norm (hint_tau.const_mul K.trace), integral_const_mul] at hzero
  linarith

/-- For a standard `ι`-dimensional filtered Brownian motion (`K = 1`) with everywhere-continuous
paths and a bounded stopping time `τ ≤ T`, `E[‖B_τ‖²] = |ι| · E[τ]`. -/
theorem integral_norm_sq_stoppedValue_standard (hB : IsFilteredBrownian ℱ B 1 P)
    (hcont : ∀ ω, Continuous (B · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, ‖stoppedValue B τ ω‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
  simpa [Matrix.trace_one] using hB.integral_norm_sq_stoppedValue hcont hτ hb

end IsFilteredBrownian

/-! ### Running maximum exponential tail bounds and cosine-exponential martingale -/

section TailBounds

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **One-sided Brownian running-maximum exponential tail bound** (Revuz–Yor, Prop. II.1.8):
for a standard 1D filtered Brownian motion `W` with almost surely continuous paths, `a ≥ 0`,
and `t > 0`, `P(∃ s ≤ t, a · t ≤ W_s) ≤ exp(-a² t / 2)`. -/
theorem measure_exists_le_ge_le_exp
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {a : ℝ} (ha : 0 ≤ a) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | ∃ s ≤ t, a * t ≤ W s ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 * t / 2))) := by
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hone : ENNReal.ofReal (Real.exp (-((0 : ℝ) ^ 2 * t / 2))) = 1 := by simp
    exact prob_le_one.trans_eq hone.symm
  have htR : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  -- First prove the strict crossing bound for any `0 < b`.
  have hstrict (b : ℝ) (hb : 0 < b) :
      P {ω | ∃ s ≤ t, b * t < W s ω} ≤ ENNReal.ofReal (Real.exp (-(b ^ 2 * t / 2))) := by
    let Z := TauCeti.Probability.exponentialMartingale b W
    have hZmart : Martingale Z ℱ P := hW.martingale_exponentialMartingale b
    have hZsub : Submartingale Z ℱ P := hZmart.submartingale
    have hZnn : 0 ≤ Z := fun s ω ↦ (TauCeti.Probability.exponentialMartingale_pos b W s ω).le
    have hZcont : ∀ᵐ ω ∂P, ∀ s < t, ContinuousWithinAt (fun u ↦ Z u ω) (Ioi s) s := by
      filter_upwards [hcont] with ω hω s _
      have hZc : Continuous (fun u : ℝ≥0 ↦ Z u ω) := by
        simp only [Z, TauCeti.Probability.exponentialMartingale_def]
        exact (((continuous_const.mul hω).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2))).rexp
      exact hZc.continuousAt.continuousWithinAt
    set c : ℝ≥0 := ⟨Real.exp (b ^ 2 * t / 2), (Real.exp_pos _).le⟩
    have hc_pos : (0 : ℝ≥0∞) < c :=
      ENNReal.coe_pos.2 (NNReal.coe_pos.1 (Real.exp_pos (b ^ 2 * t / 2)))
    have hsub : {ω | ∃ s ≤ t, b * t < W s ω} ⊆ {ω | ∃ s ≤ t, (c : ℝ) < Z s ω} := by
      rintro ω ⟨s, hst, hs⟩
      refine ⟨s, hst, ?_⟩
      simp only [c, Z, TauCeti.Probability.exponentialMartingale_def]
      apply Real.exp_lt_exp.2
      have hstR : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
      nlinarith [sq_nonneg b]
    have hdoob := hZsub.mul_measure_exists_le_lt_le hZnn hZcont c
    rw [hW.integral_exponentialMartingale b t] at hdoob
    have hmul : (c : ℝ≥0∞) * P {ω | ∃ s ≤ t, b * t < W s ω} ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
        (by simpa only [ENNReal.ofReal_one] using hdoob)
    have hinv : P {ω | ∃ s ≤ t, b * t < W s ω} ≤ (c : ℝ≥0∞)⁻¹ := by
      rw [mul_comm,
        ← ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl ENNReal.coe_ne_top)] at hmul
      simpa [div_eq_mul_inv] using hmul
    refine hinv.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal (Real.exp (b ^ 2 * t / 2)))⁻¹ = _
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  -- Approximate the non-strict threshold `a * t` from below by `(a * (1 - 1 / (n + 2))) * t`.
  let b : ℕ → ℝ := fun n ↦ a * (1 - 1 / ((n : ℝ) + 2))
  have hb_pos (n : ℕ) : 0 < b n := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact mul_pos ha_pos (sub_pos.2 h1)
  have hb_lt (n : ℕ) : b n < a := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hmono (n : ℕ) :
      {ω | ∃ s ≤ t, a * t ≤ W s ω} ⊆ {ω | ∃ s ≤ t, b n * t < W s ω} := by
    rintro ω ⟨s, hst, hs⟩
    exact ⟨s, hst, lt_of_lt_of_le (mul_lt_mul_of_pos_right (hb_lt n) htR) hs⟩
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-(b n ^ 2 * t / 2)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(a ^ 2 * t / 2))))) := by
    have hb_tend : Tendsto b atTop (𝓝 a) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      simpa only [b, sub_zero, mul_one] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul a
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((((hb_tend.pow 2).mul_const (t : ℝ)).div_const 2).neg))
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    (measure_mono (hmono n)).trans (hstrict (b n) (hb_pos n)))

/-- Real-valued version of the one-sided Brownian running-maximum exponential tail bound. -/
theorem measureReal_exists_le_ge_le_exp
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {a : ℝ} (ha : 0 ≤ a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | ∃ s ≤ t, a * t ≤ W s ω} ≤ Real.exp (-(a ^ 2 * t / 2)) := by
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  rw [Measure.real, ← ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (measure_exists_le_ge_le_exp hW hcont ha ht)

/-- **Two-sided Brownian running-maximum exponential tail bound**: for a standard 1D filtered
Brownian motion `W` with almost surely continuous paths, `a ≥ 0`, and `t > 0`,
`P(∃ s ≤ t, a · t ≤ |W_s|) ≤ 2 · exp(-a² t / 2)`. -/
theorem measureReal_exists_le_abs_ge_le_two_mul_exp
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {a : ℝ} (ha : 0 ≤ a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | ∃ s ≤ t, a * t ≤ |W s ω|} ≤ 2 * Real.exp (-(a ^ 2 * t / 2)) := by
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  have hnegW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ (-W) P := by
    refine ⟨hW.toIsPreBrownianReal.neg, fun s ↦ (hW.adapted s).neg, fun s u hsu ↦ ?_⟩
    have hsub : (-W) u - (-W) s = (fun x : ℝ ↦ -x) ∘ (W u - W s) := by
      ext ω
      simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply]
      ring
    rw [hsub, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hW.indep_sub hsu)
      (MeasurableSpace.comap_mono measurable_neg.comap_le)
  have hnegcont : ∀ᵐ ω ∂P, Continuous ((-W) · ω) := by
    filter_upwards [hcont] with ω hω
    simpa [Pi.neg_def] using hω.neg
  have hsub : {ω | ∃ s ≤ t, a * t ≤ |W s ω|} ⊆
      {ω | ∃ s ≤ t, a * t ≤ W s ω} ∪ {ω | ∃ s ≤ t, a * t ≤ (-W) s ω} := by
    rintro ω ⟨s, hst, hs⟩
    rcases le_total 0 (W s ω) with h0 | h0
    · exact Or.inl ⟨s, hst, by rwa [abs_of_nonneg h0] at hs⟩
    · exact Or.inr ⟨s, hst, by simpa [Pi.neg_apply, abs_of_nonpos h0] using hs⟩
  have h1 := measure_exists_le_ge_le_exp hW hcont ha ht
  have h2 := measure_exists_le_ge_le_exp hnegW hnegcont ha ht
  have hunion : P {ω | ∃ s ≤ t, a * t ≤ |W s ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 * t / 2))) := by
    calc P {ω | ∃ s ≤ t, a * t ≤ |W s ω|}
        ≤ P ({ω | ∃ s ≤ t, a * t ≤ W s ω} ∪ {ω | ∃ s ≤ t, a * t ≤ (-W) s ω}) :=
          measure_mono hsub
      _ ≤ P {ω | ∃ s ≤ t, a * t ≤ W s ω} + P {ω | ∃ s ≤ t, a * t ≤ (-W) s ω} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 * t / 2))) +
          ENNReal.ofReal (Real.exp (-(a ^ 2 * t / 2))) := add_le_add h1 h2
      _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2 * t / 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  rw [Measure.real,
    ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-(a ^ 2 * t / 2)))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion

/-- Real-valued barrier form of the one-sided Brownian running-maximum exponential tail bound. -/
theorem measureReal_exists_le_ge_le_exp_div
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b : ℝ} (hb : 0 ≤ b) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | ∃ s ≤ t, b ≤ W s ω} ≤ Real.exp (-(b ^ 2 / (2 * (t : ℝ)))) := by
  have htR : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have h := measureReal_exists_le_ge_le_exp hW hcont (div_nonneg hb htR.le) ht
  have hset : {ω | ∃ s ≤ t, b ≤ W s ω} = {ω | ∃ s ≤ t, (b / (t : ℝ)) * t ≤ W s ω} := by
    ext ω
    simp [div_mul_cancel₀ b htR.ne']
  have hexp : (b / (t : ℝ)) ^ 2 * (t : ℝ) / 2 = b ^ 2 / (2 * (t : ℝ)) := by
    field_simp
  rwa [← hset, hexp] at h

/-- **Two-sided Brownian running-maximum exponential tail bound (barrier form)**:
for a standard 1D filtered Brownian motion `W` with almost surely continuous paths, `b ≥ 0`,
and `t > 0`, `P(∃ s ≤ t, b ≤ |W_s|) ≤ 2 · exp(-b² / (2 t))`. -/
theorem measureReal_exists_le_abs_ge_le_two_mul_exp_div
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b : ℝ} (hb : 0 ≤ b) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | ∃ s ≤ t, b ≤ |W s ω|} ≤ 2 * Real.exp (-(b ^ 2 / (2 * (t : ℝ)))) := by
  have htR : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have h := measureReal_exists_le_abs_ge_le_two_mul_exp hW hcont (div_nonneg hb htR.le) ht
  have hset : {ω | ∃ s ≤ t, b ≤ |W s ω|} = {ω | ∃ s ≤ t, (b / (t : ℝ)) * t ≤ |W s ω|} := by
    ext ω
    simp [div_mul_cancel₀ b htR.ne']
  have hexp : (b / (t : ℝ)) ^ 2 * (t : ℝ) / 2 = b ^ 2 / (2 * (t : ℝ)) := by
    field_simp
  rwa [← hset, hexp] at h

/-- For a standard 1D filtered Brownian motion `W` and any frequency `θ : ℝ`, the process
`t ↦ cos(θ * W_t) * exp(θ² * t / 2)` is a martingale relative to `ℱ`. -/
theorem martingale_cos_mul_exp
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (θ : ℝ) :
    Martingale (fun t ω ↦ Real.cos (θ * W t ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) ℱ P := by
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  have hadapt : StronglyAdapted ℱ
      (fun t ω ↦ Real.cos (θ * W t ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) :=
    fun t ↦ ((Real.continuous_cos.measurable.comp (measurable_const.mul (hW.adapted t))).mul
      measurable_const).stronglyMeasurable
  refine ⟨hadapt, fun {s t} hst ↦ ?_⟩
  set Δ := fun ω ↦ W t ω - W s ω
  have hchar : ∫ ω, Complex.exp ((θ : ℂ) * (Δ ω : ℂ) * Complex.I) ∂P =
      Complex.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2 : ℂ)) := by
    have hlaw := hW.hasLaw_sub_of_le hst
    have hc := charFun_gaussianReal (μ := (0 : ℝ)) (v := t - s) θ
    rw [charFun_apply_real] at hc
    have hgauss :
        ∫ x : ℝ, Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 (t - s) =
          Complex.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2 : ℂ)) := by
      simpa [NNReal.coe_sub hst, mul_comm] using hc
    have hmap := hlaw.integral_comp
      (f := fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)) (by fun_prop)
    simpa only [Function.comp_def, Pi.sub_apply, Δ] using hmap.trans hgauss
  have hint : Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (Δ ω : ℂ) * Complex.I)) P := by
    refine Integrable.of_bound (by
      have hm : Measurable Δ := ((hW.adapted t).mono (ℱ.le t) le_rfl).sub
        ((hW.adapted s).mono (ℱ.le s) le_rfl)
      exact (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm)).mul
          measurable_const)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω ↦ by
        have hmul : (θ : ℂ) * (Δ ω : ℂ) * Complex.I = (((θ * Δ ω : ℝ) : ℂ) * Complex.I) := by
          push_cast; rfl
        rw [hmul, Complex.norm_exp_ofReal_mul_I])
  have hcos_int : ∫ ω, Real.cos (θ * Δ ω) ∂P = Real.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2)) := by
    have hre := congrArg Complex.re hchar
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm] at hre
    have hexp_re : (Complex.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2 : ℂ))).re =
        Real.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2)) := by
      rw [show (-(θ ^ 2 * ((t : ℝ) - s) / 2 : ℂ)) =
          ((-(θ ^ 2 * ((t : ℝ) - s) / 2) : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
    have hpt : (fun ω ↦ (Complex.exp ((θ : ℂ) * (Δ ω : ℂ) * Complex.I)).re) =
        fun ω ↦ Real.cos (θ * Δ ω) := by
      ext ω
      rw [show (θ : ℂ) * (Δ ω : ℂ) * Complex.I = (((θ * Δ ω : ℝ) : ℂ) * Complex.I) by
          push_cast; rfl,
        Complex.exp_ofReal_mul_I_re]
    simpa [hpt, hexp_re] using hre
  have hsin_int : ∫ ω, Real.sin (θ * Δ ω) ∂P = 0 := by
    have him := congrArg Complex.im hchar
    have hcomm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm] at him
    have hexp_im : (Complex.exp (-(θ ^ 2 * ((t : ℝ) - s) / 2 : ℂ))).im = 0 := by
      rw [show (-(θ ^ 2 * ((t : ℝ) - s) / 2 : ℂ)) =
          ((-(θ ^ 2 * ((t : ℝ) - s) / 2) : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_im]
    have hpt : (fun ω ↦ (Complex.exp ((θ : ℂ) * (Δ ω : ℂ) * Complex.I)).im) =
        fun ω ↦ Real.sin (θ * Δ ω) := by
      ext ω
      rw [show (θ : ℂ) * (Δ ω : ℂ) * Complex.I = (((θ * Δ ω : ℝ) : ℂ) * Complex.I) by
          push_cast; rfl,
        Complex.exp_ofReal_mul_I_im]
    simpa [hpt, hexp_im] using him
  have hdecomp : (fun ω ↦ Real.cos (θ * W t ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) =
      (fun ω ↦ (Real.cos (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
        Real.cos (θ * Δ ω)) -
      (fun ω ↦ (Real.sin (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
        Real.sin (θ * Δ ω)) := by
    ext ω
    have hWt : θ * W t ω = θ * W s ω + θ * Δ ω := by simp only [Δ]; ring
    simp only [Pi.sub_apply]
    rw [hWt, Real.cos_add]
    ring
  rw [hdecomp]
  have hcs_m : StronglyMeasurable[ℱ s]
      (fun ω ↦ Real.cos (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) :=
    ((Real.continuous_cos.measurable.comp (measurable_const.mul (hW.adapted s))).mul
      measurable_const).stronglyMeasurable
  have hss_m : StronglyMeasurable[ℱ s]
      (fun ω ↦ Real.sin (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) :=
    ((Real.continuous_sin.measurable.comp (measurable_const.mul (hW.adapted s))).mul
      measurable_const).stronglyMeasurable
  have hΔm : Measurable Δ :=
    ((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
  have hcosΔ_int : Integrable (fun ω ↦ Real.cos (θ * Δ ω)) P :=
    Integrable.of_bound
      (Real.continuous_cos.measurable.comp (measurable_const.mul hΔm)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hsinΔ_int : Integrable (fun ω ↦ Real.sin (θ * Δ ω)) P :=
    Integrable.of_bound
      (Real.continuous_sin.measurable.comp (measurable_const.mul hΔm)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  have hterm1 : Integrable
      (fun ω ↦ (Real.cos (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
        Real.cos (θ * Δ ω)) P :=
    Integrable.of_bound
      (((hcs_m.mono (ℱ.le s)).mul
        (Real.continuous_cos.measurable.comp (measurable_const.mul hΔm)).stronglyMeasurable)
        |>.aestronglyMeasurable)
      (Real.exp (θ ^ 2 * (t : ℝ) / 2))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |Real.cos (θ * W s ω)| * Real.exp (θ ^ 2 * (t : ℝ) / 2) * |Real.cos (θ * Δ ω)|
            ≤ 1 * Real.exp (θ ^ 2 * (t : ℝ) / 2) * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_cos_le_one _
          _ = Real.exp (θ ^ 2 * (t : ℝ) / 2) := by ring)
  have hterm2 : Integrable
      (fun ω ↦ (Real.sin (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
        Real.sin (θ * Δ ω)) P :=
    Integrable.of_bound
      (((hss_m.mono (ℱ.le s)).mul
        (Real.continuous_sin.measurable.comp (measurable_const.mul hΔm)).stronglyMeasurable)
        |>.aestronglyMeasurable)
      (Real.exp (θ ^ 2 * (t : ℝ) / 2))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |Real.sin (θ * W s ω)| * Real.exp (θ ^ 2 * (t : ℝ) / 2) * |Real.sin (θ * Δ ω)|
            ≤ 1 * Real.exp (θ ^ 2 * (t : ℝ) / 2) * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_sin_le_one _
          _ = Real.exp (θ ^ 2 * (t : ℝ) / 2) := by ring)
  have hsub := MeasureTheory.condExp_sub (m := ℱ s) hterm1 hterm2
  have hp1 : P[fun ω ↦ (Real.cos (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
      Real.cos (θ * Δ ω) | ℱ s] =ᵐ[P]
      (fun ω ↦ Real.cos (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
        P[fun ω ↦ Real.cos (θ * Δ ω) | ℱ s] :=
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hcs_m hterm1 hcosΔ_int
  have hp2 : P[fun ω ↦ (Real.sin (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
      Real.sin (θ * Δ ω) | ℱ s] =ᵐ[P]
      (fun ω ↦ Real.sin (θ * W s ω) * Real.exp (θ ^ 2 * (t : ℝ) / 2)) *
        P[fun ω ↦ Real.sin (θ * Δ ω) | ℱ s] :=
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hss_m hterm2 hsinΔ_int
  have hc1 := hW.condExp_comp_sub_eq_integral hst (f := fun x ↦ Real.cos (θ * x)) (by fun_prop)
  have hc2 := hW.condExp_comp_sub_eq_integral hst (f := fun x ↦ Real.sin (θ * x)) (by fun_prop)
  filter_upwards [hsub, hp1, hp2, hc1, hc2] with ω hs1 h1 h2 e1 e2
  simp only [Pi.sub_apply, Pi.mul_apply, Δ] at hs1 h1 h2 e1 e2 ⊢
  rw [hs1, h1, h2, e1, e2, hcos_int, hsin_int, mul_zero, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

end TailBounds

end PaperLib.Probability
