module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Overdamped Langevin SDEs, Synchronous Coupling, and Moment Bounds

This module develops the pathwise theory of multi-dimensional overdamped Langevin stochastic
differential equations on $\mathbb{R}^d$, quantitative Grönwall and synchronous-coupling
contraction bounds, uniform second-moment estimates, and Markov transition kernels under standard
Lean axioms:

1. **Multi-dimensional Wiener path and Wiener measure on $[0, 1]$**
   (`ProbabilityTheory.euclideanWienerMeasure`, `ProbabilityTheory.euclideanWienerPath`,
   `ProbabilityTheory.integral_norm_sq_euclideanWienerPath_sub_zero`,
   `ProbabilityTheory.integral_norm_pow_four_euclideanWienerPath_sub_zero_le`): product Wiener law
   on `Fin d → C(unitInterval, ℝ)`, continuous Euclidean Brownian trajectories, and second- and
   fourth-moment bounds for increments.
2. **Pathwise overdamped Langevin integral equation and Picard well-posedness**
   (`ProbabilityTheory.SolvesOverdampedLangevin`, `ProbabilityTheory.overdampedLangevinPath`,
   `ProbabilityTheory.solvesOverdampedLangevin_overdampedLangevinPath`,
   `ProbabilityTheory.eq_overdampedLangevinPath_of_solvesOverdampedLangevin`,
   `ProbabilityTheory.existsUnique_solvesOverdampedLangevin`,
   `ProbabilityTheory.continuous_overdampedLangevinPath`): global existence, pathwise uniqueness,
   and continuous dependence on initial state and driving trajectory under globally Lipschitz drift.
3. **Synchronous-coupling contraction, drift perturbation, and $L^2$ moment bounds**
   (`ProbabilityTheory.norm_overdampedLangevinPath_sub_le_of_strongMonotone`,
   `ProbabilityTheory.norm_overdampedLangevinPath_le`,
   `ProbabilityTheory.norm_overdampedLangevinPath_drift_sub_le`,
   `ProbabilityTheory.integral_norm_sq_overdampedLangevinPath_le`): exponential pathwise
   contraction under strong monotonicity of $\nabla U$, drift comparison bounds, and uniform
   second-moment bounds under Wiener measure.
4. **Overdamped Langevin Markov transition kernel**
   (`ProbabilityTheory.overdampedLangevinStep`, `ProbabilityTheory.overdampedLangevinKernel`,
   `ProbabilityTheory.overdampedLangevinKernel_apply`,
   `ProbabilityTheory.overdampedLangevinKernel_zero_vol`,
   `ProbabilityTheory.exists_nontrivial_overdampedLangevin_contraction_witness`): unit-time
   transition kernel, zero-volatility Dirac collapse, and non-trivial contraction witness.

## Main declarations

* `ProbabilityTheory.euclideanWienerMeasure`, `ProbabilityTheory.euclideanWienerPath`,
  `ProbabilityTheory.integral_norm_sq_euclideanWienerPath_sub_zero`,
  `ProbabilityTheory.integral_norm_pow_four_euclideanWienerPath_sub_zero_le`.
* `ProbabilityTheory.SolvesOverdampedLangevin`, `ProbabilityTheory.overdampedLangevinPath`,
  `ProbabilityTheory.existsUnique_solvesOverdampedLangevin`,
  `ProbabilityTheory.continuous_overdampedLangevinPath`.
* `ProbabilityTheory.norm_overdampedLangevinPath_sub_le_of_strongMonotone`,
  `ProbabilityTheory.norm_overdampedLangevinPath_drift_sub_le`,
  `ProbabilityTheory.integral_norm_sq_overdampedLangevinPath_le`.
* `ProbabilityTheory.overdampedLangevinStep`, `ProbabilityTheory.overdampedLangevinKernel`,
  `ProbabilityTheory.overdampedLangevinKernel_apply`,
  `ProbabilityTheory.overdampedLangevinKernel_zero_vol`,
  `ProbabilityTheory.exists_nontrivial_overdampedLangevin_contraction_witness`.

## References

* Austin Brown, Jeffrey S. Rosenthal, *Weak convergence of adaptive Markov chain Monte Carlo*,
  arXiv:2406.00820 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Multi-dimensional Wiener path and Wiener measure on `[0, 1]` -/

section EuclideanWiener

/-- Standard $d$-dimensional Wiener measure on `Fin d → C(unitInterval, ℝ)`, defined as the
independent product of $d$ copies of `ProbabilityTheory.stdWienerMeasure`. -/
@[expose] noncomputable def euclideanWienerMeasure (d : ℕ) :
    Measure (Fin d → C(unitInterval, ℝ)) :=
  Measure.pi (fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))

/-- Definitional expansion of `ProbabilityTheory.euclideanWienerMeasure`. -/
lemma euclideanWienerMeasure_def (d : ℕ) :
    euclideanWienerMeasure d =
      Measure.pi (fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) := rfl

/-- `ProbabilityTheory.euclideanWienerMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureEuclideanWienerMeasure (d : ℕ) :
    IsProbabilityMeasure (euclideanWienerMeasure d) := by
  rw [euclideanWienerMeasure_def]; infer_instance

/-- Euclidean Brownian trajectory $W_t(w) \in \mathbb{R}^d$ formed from $d$ coordinate paths
$w : \mathrm{Fin}\,d \to C([0, 1], \mathbb{R})$. -/
@[expose] def euclideanWienerPath (d : ℕ) (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ w i t)

/-- Definitional expansion of `ProbabilityTheory.euclideanWienerPath`. -/
lemma euclideanWienerPath_def (d : ℕ) (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval) :
    euclideanWienerPath d w t = WithLp.toLp 2 (fun i ↦ w i t) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.euclideanWienerPath`. -/
@[simp, grind =]
lemma euclideanWienerPath_apply (d : ℕ) (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval)
    (i : Fin d) :
    euclideanWienerPath d w t i = w i t := rfl

/-- Sample-path continuity of `ProbabilityTheory.euclideanWienerPath d w`. -/
@[fun_prop]
lemma continuous_euclideanWienerPath (d : ℕ) (w : Fin d → C(unitInterval, ℝ)) :
    Continuous (euclideanWienerPath d w) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (w i).continuous)

/-- Joint continuity of `ProbabilityTheory.euclideanWienerPath d` in `(w, t)`. -/
@[fun_prop]
lemma continuous_euclideanWienerPath_uncurry (d : ℕ) :
    Continuous (fun p : (Fin d → C(unitInterval, ℝ)) × unitInterval ↦
      euclideanWienerPath d p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd))

/-- Borel measurability of `w ↦ euclideanWienerPath d w t`. -/
@[fun_prop]
lemma measurable_euclideanWienerPath (d : ℕ) (t : unitInterval) :
    Measurable (fun w : Fin d → C(unitInterval, ℝ) ↦ euclideanWienerPath d w t) :=
  (continuous_euclideanWienerPath_uncurry d).measurable.comp
    (measurable_id.prodMk measurable_const)

private lemma measurePreserving_coord_euclideanWienerMeasure (d : ℕ) (i : Fin d) :
    MeasurePreserving (fun w : Fin d → C(unitInterval, ℝ) ↦ w i)
      (euclideanWienerMeasure d) (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
  measurePreserving_eval (fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) i

private lemma integral_comp_measurePreserving {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} {ν : Measure β} {φ : Ω → β}
    (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ ω, g (φ ω) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.measurable.aemeasurable hg).symm

private lemma hasLaw_sub_zero_stdWienerMeasure (t : unitInterval) :
    HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ t - γ 0) (gaussianReal 0 (Real.toNNReal (t : ℝ)))
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  have h0t : (0 : unitInterval) ≤ t := unitInterval.nonneg'
  convert hasLaw_sub_eval_wienerMeasure 1 h0t using 3
  erw [one_mul]; ext
  exact (Real.coe_toNNReal (t : ℝ) (unitInterval.nonneg t)).trans (by simp; rfl)

private lemma memLp_coord_sub_zero (d : ℕ) (t : unitInterval) (p : ℝ≥0) (i : Fin d) :
    MemLp (fun w : Fin d → C(unitInterval, ℝ) ↦ w i t - w i 0) p
      (euclideanWienerMeasure d) :=
  ((memLp_id_gaussianReal p).comp_measurePreserving
    ((hasLaw_sub_zero_stdWienerMeasure t).measurePreserving
      ((continuous_eval_const t).sub (continuous_eval_const 0)).measurable)).comp_measurePreserving
    (measurePreserving_coord_euclideanWienerMeasure d i)

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Square-integrability of the Wiener increment norm under
`ProbabilityTheory.euclideanWienerMeasure d`. -/
lemma integrable_norm_sq_euclideanWienerPath_sub_zero (d : ℕ) (t : unitInterval) :
    Integrable (fun w ↦ ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 2)
      (euclideanWienerMeasure d) := by
  have hnorm_sq : (fun w ↦ ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 2) =
      fun w ↦ ∑ i : Fin d, (w i t - w i 0) ^ 2 := funext fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  exact integrable_finset_sum_real _ fun i _ ↦ (memLp_coord_sub_zero d t 2 i).integrable_sq

/-- Exact second moment of the $d$-dimensional Wiener increment under
`ProbabilityTheory.euclideanWienerMeasure d`:
$\mathbb{E}[\|W_t - W_0\|^2] = d \cdot t$. -/
theorem integral_norm_sq_euclideanWienerPath_sub_zero (d : ℕ) (t : unitInterval) :
    (∫ w, ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 2
      ∂euclideanWienerMeasure d) = (d : ℝ) * (t : ℝ) := by
  have hnorm_sq : ∀ w : Fin d → C(unitInterval, ℝ),
      ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 2 =
        ∑ i : Fin d, (w i t - w i 0) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_sq]
  rw [integral_finset_sum_real _ fun i _ ↦ (memLp_coord_sub_zero d t 2 i).integrable_sq]
  have hcoord_val : ∀ i : Fin d,
      (∫ w : Fin d → C(unitInterval, ℝ), (w i t - w i 0) ^ 2 ∂euclideanWienerMeasure d) =
        (t : ℝ) := fun i ↦ by
    have hmp := measurePreserving_coord_euclideanWienerMeasure d i
    have hmp2 := (hasLaw_sub_zero_stdWienerMeasure t).measurePreserving
      ((continuous_eval_const t).sub (continuous_eval_const 0)).measurable
    have hg1 : Continuous (fun γ : C(unitInterval, ℝ) ↦ (γ t - γ 0) ^ 2) :=
      ((continuous_eval_const t).sub (continuous_eval_const 0)).pow 2
    rw [integral_comp_measurePreserving hmp hg1.aestronglyMeasurable,
      integral_comp_measurePreserving hmp2 (g := fun z : ℝ ↦ z ^ 2)
        (continuous_pow 2).aestronglyMeasurable]
    simpa [Real.coe_toNNReal (t : ℝ) (unitInterval.nonneg t)] using
      TauCeti.Probability.integral_sq_gaussianReal 0 (Real.toNNReal (t : ℝ))
  simp [hcoord_val]

private lemma norm_pow_four_euclideanWienerPath_sub_zero_le_sum (d : ℕ) (t : unitInterval)
    (w : Fin d → C(unitInterval, ℝ)) :
    ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 4 ≤
      ∑ i : Fin d, (d : ℝ) * (w i t - w i 0) ^ 4 := by
  have hnorm_sq : ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 2 =
      ∑ i : Fin d, (w i t - w i 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ (w i t - w i 0) ^ 2)
  calc ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 4
      = (∑ i : Fin d, 1 * (w i t - w i 0) ^ 2) ^ 2 := by simp [← hnorm_sq]; ring
    _ ≤ (∑ _ : Fin d, (1 : ℝ) ^ 2) * ∑ i : Fin d, ((w i t - w i 0) ^ 2) ^ 2 := hcs
    _ = ∑ i : Fin d, (d : ℝ) * (w i t - w i 0) ^ 4 := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrable_coord_pow_four_sub_zero (d : ℕ) (t : unitInterval) (i : Fin d) :
    Integrable (fun w : Fin d → C(unitInterval, ℝ) ↦ (w i t - w i 0) ^ 4)
      (euclideanWienerMeasure d) := by
  have h := (memLp_coord_sub_zero d t 4 i).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have heq : (fun w : Fin d → C(unitInterval, ℝ) ↦ ‖w i t - w i 0‖ ^ 4) =
      fun w ↦ (w i t - w i 0) ^ 4 := funext fun w ↦ by
    rw [Real.norm_eq_abs, Even.pow_abs (by decide)]
  rwa [heq] at h

/-- Fourth-moment integrability of the Wiener increment norm under
`ProbabilityTheory.euclideanWienerMeasure d`. -/
lemma integrable_norm_pow_four_euclideanWienerPath_sub_zero (d : ℕ) (t : unitInterval) :
    Integrable (fun w ↦ ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 4)
      (euclideanWienerMeasure d) := by
  have hmeas : Measurable (fun w ↦ ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 4) :=
    ((measurable_euclideanWienerPath d t).sub (measurable_euclideanWienerPath d 0)).norm.pow_const 4
  refine (integrable_finset_sum_real Finset.univ fun i _ ↦
      (integrable_coord_pow_four_sub_zero d t i).const_mul (d : ℝ)).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_pow_four_euclideanWienerPath_sub_zero_le_sum d t w

/-- Fourth-moment upper bound for the $d$-dimensional Wiener increment under
`ProbabilityTheory.euclideanWienerMeasure d`:
$\mathbb{E}[\|W_t - W_0\|^4] \le 3 d^2 t^2$. -/
theorem integral_norm_pow_four_euclideanWienerPath_sub_zero_le (d : ℕ) (t : unitInterval) :
    (∫ w, ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 4
      ∂euclideanWienerMeasure d) ≤ 3 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
  have hcoord_val : ∀ i : Fin d,
      (∫ w : Fin d → C(unitInterval, ℝ), (w i t - w i 0) ^ 4 ∂euclideanWienerMeasure d) =
        3 * (t : ℝ) ^ 2 := fun i ↦ by
    have hmp := measurePreserving_coord_euclideanWienerMeasure d i
    have hmp2 := (hasLaw_sub_zero_stdWienerMeasure t).measurePreserving
      ((continuous_eval_const t).sub (continuous_eval_const 0)).measurable
    have hg1 : Continuous (fun γ : C(unitInterval, ℝ) ↦ (γ t - γ 0) ^ 4) :=
      ((continuous_eval_const t).sub (continuous_eval_const 0)).pow 4
    rw [integral_comp_measurePreserving hmp hg1.aestronglyMeasurable,
      integral_comp_measurePreserving hmp2 (g := fun z : ℝ ↦ z ^ 4)
        (continuous_pow 4).aestronglyMeasurable]
    simpa [Real.coe_toNNReal (t : ℝ) (unitInterval.nonneg t)] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (Real.toNNReal (t : ℝ))
  calc (∫ w, ‖euclideanWienerPath d w t - euclideanWienerPath d w 0‖ ^ 4
        ∂euclideanWienerMeasure d)
      ≤ ∫ w, (∑ i : Fin d, (d : ℝ) * (w i t - w i 0) ^ 4) ∂euclideanWienerMeasure d :=
        integral_mono (integrable_norm_pow_four_euclideanWienerPath_sub_zero d t)
          (integrable_finset_sum_real Finset.univ fun i _ ↦
            (integrable_coord_pow_four_sub_zero d t i).const_mul (d : ℝ))
          (norm_pow_four_euclideanWienerPath_sub_zero_le_sum d t)
    _ = ∑ i : Fin d, (d : ℝ) *
          ∫ w : Fin d → C(unitInterval, ℝ), (w i t - w i 0) ^ 4 ∂euclideanWienerMeasure d := by
        rw [integral_finset_sum_real Finset.univ fun i _ ↦
          (integrable_coord_pow_four_sub_zero d t i).const_mul (d : ℝ)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (d : ℝ) _
    _ = 3 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2 := by simp [hcoord_val]; ring
end EuclideanWiener

/-! ### 2. Pathwise overdamped Langevin integral equation -/

section PathwiseEquation

/-- Metric projection clamping a real time parameter `s : ℝ` onto `unitInterval = [0, 1]`. -/
@[expose] noncomputable def clampUnitInterval (s : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one s

/-- Definitional expansion of `ProbabilityTheory.clampUnitInterval`. -/
lemma clampUnitInterval_def (s : ℝ) :
    clampUnitInterval s = Set.projIcc 0 1 zero_le_one s := rfl

/-- On `[0, 1]`, `ProbabilityTheory.clampUnitInterval s` coerces to `s`. -/
lemma coe_clampUnitInterval_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitInterval s : ℝ) = s := by
  simp [clampUnitInterval_def, Set.coe_projIcc, hs.1, hs.2]

/-- On `unitInterval`, `ProbabilityTheory.clampUnitInterval (t : ℝ)` equals `t`. -/
@[simp]
lemma clampUnitInterval_coe (t : unitInterval) :
    clampUnitInterval (t : ℝ) = t := by
  ext; exact coe_clampUnitInterval_of_mem t.property

/-- Continuity of `ProbabilityTheory.clampUnitInterval`. -/
@[fun_prop]
lemma continuous_clampUnitInterval : Continuous clampUnitInterval :=
  continuous_projIcc (h := zero_le_one)

/-- A continuous path $X \in C([0, 1], \mathbb{R}^d)$ solves the pathwise overdamped Langevin
integral equation with drift $b : \mathbb{R}^d \to \mathbb{R}^d$, volatility
$\sigma \in \mathbb{R}$, initial condition $x_0 \in \mathbb{R}^d$, and driving Wiener trajectory
$w$ if $X_t = x_0 + \int_0^t b(X_s)\,\mathrm{d}s + \sigma (W_t(w) - W_0(w))$ for all
$t \in [0, 1]$. -/
@[expose] def SolvesOverdampedLangevin {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ))
    (X : C(unitInterval, EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : unitInterval,
    X t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (X (clampUnitInterval s))) +
      σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0)

/-- Definitional expansion of `ProbabilityTheory.SolvesOverdampedLangevin`. -/
lemma solvesOverdampedLangevin_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ))
    (X : C(unitInterval, EuclideanSpace ℝ (Fin d))) :
    SolvesOverdampedLangevin b σ x₀ w X =
      ∀ t : unitInterval,
        X t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (X (clampUnitInterval s))) +
          σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0) := rfl

/-- Logical characterization of `ProbabilityTheory.SolvesOverdampedLangevin`. -/
@[simp, grind =]
lemma solvesOverdampedLangevin_iff {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {w : Fin d → C(unitInterval, ℝ)}
    {X : C(unitInterval, EuclideanSpace ℝ (Fin d))} :
    SolvesOverdampedLangevin b σ x₀ w X ↔
      ∀ t : unitInterval,
        X t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (X (clampUnitInterval s))) +
          σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0) := Iff.rfl

namespace SolvesOverdampedLangevin

variable {d : ℕ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)} {w : Fin d → C(unitInterval, ℝ)}
  {X : C(unitInterval, EuclideanSpace ℝ (Fin d))}

/-- Pointwise integral identity of a pathwise overdamped Langevin solution. -/
protected lemma eq_at (hX : SolvesOverdampedLangevin b σ x₀ w X) (t : unitInterval) :
    X t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (X (clampUnitInterval s))) +
      σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0) := hX t

/-- Every pathwise overdamped Langevin solution starts at $X_0 = x_0$. -/
protected lemma apply_zero (hX : SolvesOverdampedLangevin b σ x₀ w X) : X 0 = x₀ := by
  simpa using hX.eq_at 0

/-- Congruence of `ProbabilityTheory.SolvesOverdampedLangevin` under pointwise equality of drift
and driving trajectories. -/
lemma congr {b' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w' : Fin d → C(unitInterval, ℝ)} (hX : SolvesOverdampedLangevin b σ x₀ w X)
    (hb : ∀ z, b z = b' z) (hw : ∀ i t, w i t = w' i t) :
    SolvesOverdampedLangevin b' σ x₀ w' X := by
  intro t
  have hw_eq : euclideanWienerPath d w = euclideanWienerPath d w' := by
    ext u i; exact hw i u
  simpa [hb, hw_eq] using hX.eq_at t

end SolvesOverdampedLangevin

/-- Characterization of pathwise overdamped Langevin solutions under zero drift $b = 0$. -/
theorem solvesOverdampedLangevin_zero_drift {d : ℕ} (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) (X : C(unitInterval, EuclideanSpace ℝ (Fin d))) :
    SolvesOverdampedLangevin 0 σ x₀ w X ↔
      ∀ t : unitInterval,
        X t = x₀ + σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0) := by
  simp [SolvesOverdampedLangevin]

end PathwiseEquation

/-! ### 3. Picard iteration, Grönwall stability, and well-posedness -/

section WellPosedness

private lemma le_exp_mul_of_exp_neg_mul_le {a x b : ℝ} (h : Real.exp (-a) * x ≤ b) :
    x ≤ Real.exp a * b := by
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_nonneg a)
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1

private lemma gronwall_integrating_factor_unit {u : ℝ → ℝ} {K C : ℝ}
    (hu_cont : Continuous u) (hK : 0 ≤ K)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ C + K * ∫ s in (0 : ℝ)..t, u s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u t ≤ Real.exp (K * t) * C := by
  rcases hK.eq_or_lt with rfl | hK_pos
  · simpa using hu_le t ht
  · let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
    let F : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * I r
    have hF_deriv : ∀ r : ℝ, HasDerivAt F (Real.exp (-K * r) * (u r - K * I r)) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-K * x)) (Real.exp (-K * r) * (-K)) r := by
        simpa using ((hasDerivAt_id r).const_mul (-K)).exp
      convert h1.mul (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt using 1; ring
    have hF'_cont : Continuous (fun r ↦ Real.exp (-K * r) * (u r - K * I r)) := by fun_prop
    have hftc : ∫ r in (0 : ℝ)..t, Real.exp (-K * r) * (u r - K * I r) = F t - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hF_deriv r) (hF'_cont.intervalIntegrable 0 t)
    have hF0 : F 0 = 0 := by simp [F, I]
    have hmono : ∫ r in (0 : ℝ)..t, Real.exp (-K * r) * (u r - K * I r) ≤
        ∫ r in (0 : ℝ)..t, C * Real.exp (-K * r) := by
      refine intervalIntegral.integral_mono_on ht.1 (hF'_cont.intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun r ↦ C * Real.exp (-K * r)).intervalIntegrable 0 t)
        fun r hr ↦ ?_
      nlinarith [hu_le r ⟨hr.1, hr.2.trans ht.2⟩, Real.exp_pos (-K * r)]
    have hexp_int : ∫ r in (0 : ℝ)..t, C * Real.exp (-K * r) =
        C / K * (1 - Real.exp (-K * t)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (neg_ne_zero.mpr hK_pos.ne'),
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]; field_simp [hK_pos.ne']; ring
    have hIt_le : I t ≤ Real.exp (K * t) * (C / K * (1 - Real.exp (-K * t))) := by
      refine le_exp_mul_of_exp_neg_mul_le ?_
      have hFt : F t - F 0 = Real.exp (-(K * t)) * I t := by rw [hF0, sub_zero, ← neg_mul]
      linarith
    have hprod : Real.exp (K * t) * Real.exp (-K * t) = 1 := by rw [← Real.exp_add]; simp
    have hKIt_le : K * I t ≤ C * (Real.exp (K * t) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hIt_le hK
      have hrhs : K * (Real.exp (K * t) * (C / K * (1 - Real.exp (-K * t)))) =
          C * (Real.exp (K * t) - 1) := by
        calc K * (Real.exp (K * t) * (C / K * (1 - Real.exp (-K * t))))
            = (K * (C / K)) * (Real.exp (K * t) - Real.exp (K * t) * Real.exp (-K * t)) := by ring
          _ = C * (Real.exp (K * t) - 1) := by rw [hprod, mul_div_cancel₀ C hK_pos.ne']
      linarith
    linarith [hu_le t ht]

private lemma intervalIntegrable_comp_clamp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    (X : C(unitInterval, EuclideanSpace ℝ (Fin d))) (a c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (X (clampUnitInterval s))) volume a c :=
  (hf.comp (X.continuous.comp continuous_clampUnitInterval)).intervalIntegrable a c

/-- Quantitative Grönwall stability for two pathwise overdamped Langevin solutions under a
$K$-Lipschitz drift $b$. -/
theorem norm_sub_le_of_solvesOverdampedLangevin {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) {σ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {w₁ w₂ : Fin d → C(unitInterval, ℝ)} {X₁ X₂ : C(unitInterval, EuclideanSpace ℝ (Fin d))}
    (hX₁ : SolvesOverdampedLangevin b σ x₁ w₁ X₁)
    (hX₂ : SolvesOverdampedLangevin b σ x₂ w₂ X₂)
    {Δ : ℝ} (hΔ : ∀ s : unitInterval,
      |σ| * ‖(euclideanWienerPath d w₁ s - euclideanWienerPath d w₁ 0) -
        (euclideanWienerPath d w₂ s - euclideanWienerPath d w₂ 0)‖ ≤ Δ)
    (t : unitInterval) :
    ‖X₁ t - X₂ t‖ ≤ Real.exp ((K : ℝ) * (t : ℝ)) * (‖x₁ - x₂‖ + Δ) := by
  let u : ℝ → ℝ := fun r ↦ ‖X₁ (clampUnitInterval r) - X₂ (clampUnitInterval r)‖
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hu_le : ∀ r ∈ Icc (0 : ℝ) 1,
      u r ≤ (‖x₁ - x₂‖ + Δ) + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    let tr : unitInterval := ⟨r, hr⟩
    have htr_eq : clampUnitInterval r = tr := by ext; exact coe_clampUnitInterval_of_mem hr
    have hdiff : X₁ tr - X₂ tr =
        (x₁ - x₂) +
          (∫ s in (0 : ℝ)..r, (b (X₁ (clampUnitInterval s)) - b (X₂ (clampUnitInterval s)))) +
          σ • ((euclideanWienerPath d w₁ tr - euclideanWienerPath d w₁ 0) -
            (euclideanWienerPath d w₂ tr - euclideanWienerPath d w₂ 0)) := by
      have h1 := hX₁.eq_at tr; have h2 := hX₂.eq_at tr; dsimp [tr] at h1 h2
      have hint_sub := (intervalIntegral.integral_sub
        (intervalIntegrable_comp_clamp hb.continuous X₁ 0 r)
        (intervalIntegrable_comp_clamp hb.continuous X₂ 0 r)).symm
      change X₁ tr - X₂ tr = _; rw [h1, h2, ← hint_sub]; simp only [smul_sub]; abel
    have hint_le :
        ‖∫ s in (0 : ℝ)..r, (b (X₁ (clampUnitInterval s)) - b (X₂ (clampUnitInterval s)))‖ ≤
          (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        ((intervalIntegral.integral_mono_on hr.1
          ((continuous_norm.comp ((hb.continuous.comp (X₁.continuous.comp
            continuous_clampUnitInterval)).sub (hb.continuous.comp (X₂.continuous.comp
            continuous_clampUnitInterval)))).intervalIntegrable 0 r)
          ((hu_cont.const_mul _).intervalIntegrable 0 r) fun s _ ↦ ?_).trans_eq
          (intervalIntegral.integral_const_mul _ _))
      simpa [dist_eq_norm, u] using hb.dist_le_mul (X₁ (clampUnitInterval s))
        (X₂ (clampUnitInterval s))
    have hnoise :
        ‖σ • ((euclideanWienerPath d w₁ tr - euclideanWienerPath d w₁ 0) -
          (euclideanWienerPath d w₂ tr - euclideanWienerPath d w₂ 0))‖ ≤ Δ := by
      rw [norm_smul, Real.norm_eq_abs]; exact hΔ tr
    have htri1 := norm_add_le (x₁ - x₂ + ∫ s in (0 : ℝ)..r,
      (b (X₁ (clampUnitInterval s)) - b (X₂ (clampUnitInterval s))))
      (σ • ((euclideanWienerPath d w₁ tr - euclideanWienerPath d w₁ 0) -
        (euclideanWienerPath d w₂ tr - euclideanWienerPath d w₂ 0)))
    have htri2 := norm_add_le (x₁ - x₂)
      (∫ s in (0 : ℝ)..r, (b (X₁ (clampUnitInterval s)) - b (X₂ (clampUnitInterval s))))
    dsimp [u]; rw [htr_eq, hdiff]; linarith
  simpa [u] using gronwall_integrating_factor_unit hu_cont K.coe_nonneg hu_le t.property

/-- Pathwise uniqueness for `ProbabilityTheory.SolvesOverdampedLangevin` under globally Lipschitz
drift. -/
theorem SolvesOverdampedLangevin.unique {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) {σ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {w : Fin d → C(unitInterval, ℝ)} {X₁ X₂ : C(unitInterval, EuclideanSpace ℝ (Fin d))}
    (hX₁ : SolvesOverdampedLangevin b σ x₀ w X₁)
    (hX₂ : SolvesOverdampedLangevin b σ x₀ w X₂) : X₁ = X₂ := by
  ext t i
  have hle := norm_sub_le_of_solvesOverdampedLangevin hb hX₁ hX₂ (Δ := 0) (fun _ ↦ by simp) t
  simp only [sub_self, norm_zero, add_zero, mul_zero] at hle
  exact sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp (norm_le_zero_iff.mp hle)) i)

private noncomputable def picardStep {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ))
    (X : C(unitInterval, EuclideanSpace ℝ (Fin d))) :
    C(unitInterval, EuclideanSpace ℝ (Fin d)) where
  toFun t := x₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (X (clampUnitInterval s))) +
    σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0)
  continuous_toFun := by
    have hprim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))) :=
      intervalIntegral.continuous_primitive (intervalIntegrable_comp_clamp hb X) 0
    have hw_cont : Continuous (fun t : unitInterval ↦
        σ • (euclideanWienerPath d w t - euclideanWienerPath d w 0)) := by fun_prop
    exact (continuous_const.add (hprim.comp continuous_subtypeVal)).add hw_cont

private noncomputable def picardSeq {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    ℕ → C(unitInterval, EuclideanSpace ℝ (Fin d))
  | 0 => ContinuousMap.const unitInterval x₀
  | n + 1 => picardStep b hb σ x₀ w (picardSeq b hb σ x₀ w n)

private lemma bielecki_picard_bound {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t : unitInterval,
      Real.exp (-((K : ℝ) + 1) * (t : ℝ)) *
          ‖picardSeq b hb.continuous σ x₀ w (n + 1) t - picardSeq b hb.continuous σ x₀ w n t‖ ≤
        M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n := by
  let X := picardSeq b hb.continuous σ x₀ w
  let g₀ : unitInterval → ℝ := fun t ↦ Real.exp (-((K : ℝ) + 1) * (t : ℝ)) * ‖X 1 t - X 0 t‖
  have hg₀_cont : Continuous g₀ := by dsimp [g₀]; fun_prop
  rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty hg₀_cont.continuousOn with ⟨t₀, -, hmax⟩
  refine ⟨g₀ t₀, mul_nonneg (Real.exp_nonneg _) (norm_nonneg _), fun n ↦ ?_⟩
  induction n with
  | zero => intro t; simpa [g₀] using hmax (Set.mem_univ t)
  | succ n ih =>
    intro t
    have hlam : 0 < (K : ℝ) + 1 := by positivity
    have hsub : X (n + 2) t - X (n + 1) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (b (X (n + 1) (clampUnitInterval s)) - b (X n (clampUnitInterval s))) := by
      have hint_sub := (intervalIntegral.integral_sub
        (intervalIntegrable_comp_clamp hb.continuous (X (n + 1)) 0 (t : ℝ))
        (intervalIntegrable_comp_clamp hb.continuous (X n) 0 (t : ℝ))).symm
      change picardStep b hb.continuous σ x₀ w (X (n + 1)) t -
        picardStep b hb.continuous σ x₀ w (X n) t = _
      dsimp [picardStep]; rw [← hint_sub]; abel
    have hnorm_le : ‖X (n + 2) t - X (n + 1) t‖ ≤
        (K : ℝ) * (g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (((K : ℝ) + 1) * s) := by
      rw [hsub]
      refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
        ((intervalIntegral.integral_mono_on t.property.1
          ((continuous_norm.comp ((hb.continuous.comp ((X (n + 1)).continuous.comp
            continuous_clampUnitInterval)).sub (hb.continuous.comp ((X n).continuous.comp
            continuous_clampUnitInterval)))).intervalIntegrable 0 (t : ℝ))
          ((by fun_prop : Continuous fun s : ℝ ↦
            (K : ℝ) * (g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
              Real.exp (((K : ℝ) + 1) * s)).intervalIntegrable 0 (t : ℝ))
          fun s hs ↦ ?_).trans_eq (intervalIntegral.integral_const_mul _ _))
      let us : unitInterval := ⟨s, ⟨hs.1, hs.2.trans t.property.2⟩⟩
      have hus : clampUnitInterval s = us := by
        ext; exact coe_clampUnitInterval_of_mem ⟨hs.1, hs.2.trans t.property.2⟩
      have hdiff_le : ‖X (n + 1) us - X n us‖ ≤
          Real.exp (((K : ℝ) + 1) * s) * (g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) :=
        le_exp_mul_of_exp_neg_mul_le (by rw [← neg_mul]; exact ih us)
      change ‖b (X (n + 1) (clampUnitInterval s)) - b (X n (clampUnitInterval s))‖ ≤ _; rw [hus]
      have hlip_s : ‖b (X (n + 1) us) - b (X n us)‖ ≤ (K : ℝ) * ‖X (n + 1) us - X n us‖ := by
        simpa [dist_eq_norm] using hb.dist_le_mul (X (n + 1) us) (X n us)
      exact (hlip_s.trans (mul_le_mul_of_nonneg_left hdiff_le K.coe_nonneg)).trans_eq (by ring)
    have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (((K : ℝ) + 1) * s) =
        (Real.exp (((K : ℝ) + 1) * (t : ℝ)) - 1) / ((K : ℝ) + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam.ne', integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]; ring
    rw [hexp_int] at hnorm_le
    have hM_nonneg : 0 ≤ g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ n :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (by positivity)
    have hstep1 : ‖X (n + 2) t - X (n + 1) t‖ ≤
        (K : ℝ) * (g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
          (Real.exp (((K : ℝ) + 1) * (t : ℝ)) / ((K : ℝ) + 1)) :=
      hnorm_le.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hlam.le) (mul_nonneg K.coe_nonneg hM_nonneg))
    have hexp_cancel_t :
        Real.exp (-((K : ℝ) + 1) * (t : ℝ)) * Real.exp (((K : ℝ) + 1) * (t : ℝ)) = 1 := by
      rw [← Real.exp_add, show -((K : ℝ) + 1) * (t : ℝ) + ((K : ℝ) + 1) * (t : ℝ) = 0 by ring,
        Real.exp_zero]
    calc Real.exp (-((K : ℝ) + 1) * (t : ℝ)) * ‖X (n + 2) t - X (n + 1) t‖
        ≤ Real.exp (-((K : ℝ) + 1) * (t : ℝ)) * ((K : ℝ) * (g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
            (Real.exp (((K : ℝ) + 1) * (t : ℝ)) / ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hstep1 (Real.exp_nonneg _)
      _ = (Real.exp (-((K : ℝ) + 1) * (t : ℝ)) * Real.exp (((K : ℝ) + 1) * (t : ℝ))) *
            (g₀ t₀ * (((K : ℝ) / ((K : ℝ) + 1)) ^ n * ((K : ℝ) / ((K : ℝ) + 1)))) := by ring
      _ = g₀ t₀ * ((K : ℝ) / ((K : ℝ) + 1)) ^ (n + 1) := by rw [hexp_cancel_t, one_mul, pow_succ]

private lemma exists_solvesOverdampedLangevin {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) :
    ∃ X : C(unitInterval, EuclideanSpace ℝ (Fin d)), SolvesOverdampedLangevin b σ x₀ w X := by
  obtain ⟨M, hM, hbound⟩ := bielecki_picard_bound hb σ x₀ w
  let Xn := picardSeq b hb.continuous σ x₀ w
  let r : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  have hdist_le : ∀ n : ℕ, dist (Xn n) (Xn (n + 1)) ≤ (Real.exp ((K : ℝ) + 1) * M) * r ^ n := by
    intro n; rw [dist_comm, ContinuousMap.dist_le (by positivity)]; intro t; rw [dist_eq_norm]
    have h1 : ‖Xn (n + 1) t - Xn n t‖ ≤ Real.exp (((K : ℝ) + 1) * (t : ℝ)) * (M * r ^ n) :=
      le_exp_mul_of_exp_neg_mul_le (by rw [← neg_mul]; exact hbound n t)
    have hexp_le : Real.exp (((K : ℝ) + 1) * (t : ℝ)) ≤ Real.exp ((K : ℝ) + 1) :=
      Real.exp_le_exp.mpr (by nlinarith [t.property.2, K.coe_nonneg])
    exact (h1.trans (mul_le_mul_of_nonneg_right hexp_le
      (mul_nonneg hM (pow_nonneg hr_nonneg n)))).trans_eq (by ring)
  obtain ⟨X, hlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r (Real.exp ((K : ℝ) + 1) * M) hr_lt hdist_le)
  refine ⟨X, fun t ↦ ?_⟩
  have hlim_t : Tendsto (fun n ↦ Xn (n + 1) t) atTop (𝓝 (X t)) :=
    ((continuous_eval_const t).tendsto X).comp (hlim.comp (tendsto_add_atTop_nat 1))
  have hrhs_t : Tendsto (fun n ↦ picardStep b hb.continuous σ x₀ w (Xn n) t) atTop
      (𝓝 (picardStep b hb.continuous σ x₀ w X t)) := by
    have hcont_step : Continuous (fun Y : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦
        picardStep b hb.continuous σ x₀ w Y t) := by
      dsimp [picardStep]
      have hint_cont : Continuous (fun Y : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦
          ∫ s in (0 : ℝ)..(t : ℝ), b (Y (clampUnitInterval s))) := by
        rw [continuous_iff_seqContinuous]; intro Yk Y hYk
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ ‖b (Y 0)‖ + (K : ℝ) * (2 * dist Y 0 + 1))
          (Filter.Eventually.of_forall fun k ↦ (hb.continuous.comp ((Yk k).continuous.comp
            continuous_clampUnitInterval)).aestronglyMeasurable)
          ?_ intervalIntegrable_const ?_
        · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hYk 1 zero_lt_one
          filter_upwards [Filter.eventually_ge_atTop N] with k hk
          refine Filter.Eventually.of_forall fun s _ ↦ ?_
          have hdist_k : dist (Yk k) 0 ≤ dist Y 0 + 1 := by
            have := dist_triangle (Yk k) Y 0; linarith [hN k hk]
          have hval : ‖Yk k (clampUnitInterval s)‖ ≤ dist Y 0 + 1 := by
            have hle := ContinuousMap.dist_apply_le_dist (f := Yk k)
              (g := (0 : C(unitInterval, EuclideanSpace ℝ (Fin d)))) (clampUnitInterval s)
            simpa [dist_eq_norm] using hle.trans hdist_k
          have hlip_k : ‖b (Yk k (clampUnitInterval s)) - b (Y 0)‖ ≤
              (K : ℝ) * (‖Yk k (clampUnitInterval s)‖ + ‖Y 0‖) := by
            have h1 : ‖b (Yk k (clampUnitInterval s)) - b (Y 0)‖ ≤
                (K : ℝ) * ‖Yk k (clampUnitInterval s) - Y 0‖ := by
              simpa [dist_eq_norm] using hb.dist_le_mul (Yk k (clampUnitInterval s)) (Y 0)
            exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) K.coe_nonneg)
          have hY0 : ‖Y 0‖ ≤ dist Y 0 := by
            simpa [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := Y) (g := 0) 0
          have hnorm_b : ‖b (Yk k (clampUnitInterval s))‖ ≤
              ‖b (Y 0)‖ + ‖b (Yk k (clampUnitInterval s)) - b (Y 0)‖ := by
            simpa using norm_add_le (b (Y 0)) (b (Yk k (clampUnitInterval s)) - b (Y 0))
          nlinarith [K.coe_nonneg]
        · exact Filter.Eventually.of_forall fun s _ ↦
            ((hb.continuous.comp
              (continuous_eval_const (clampUnitInterval s))).tendsto Y).comp hYk
      exact (continuous_const.add hint_cont).add continuous_const
    exact (hcont_step.tendsto X).comp hlim
  exact tendsto_nhds_unique hlim_t hrhs_t

/-- Canonical pathwise solution $X \in C([0, 1], \mathbb{R}^d)$ of the overdamped Langevin SDE
with drift $b$, volatility $\sigma$, initial condition $x_0$, and driving trajectory $w$. -/
@[expose] noncomputable def overdampedLangevinPath {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    C(unitInterval, EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : ∃ X : C(unitInterval, EuclideanSpace ℝ (Fin d)),
      SolvesOverdampedLangevin b σ x₀ w X then h.choose else ContinuousMap.const unitInterval x₀

/-- Definitional expansion of `ProbabilityTheory.overdampedLangevinPath`. -/
lemma overdampedLangevinPath_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    overdampedLangevinPath b σ x₀ w = by
      classical
      exact if h : ∃ X : C(unitInterval, EuclideanSpace ℝ (Fin d)),
          SolvesOverdampedLangevin b σ x₀ w X then h.choose
        else ContinuousMap.const unitInterval x₀ := rfl

/-- Under globally Lipschitz drift $b$, `ProbabilityTheory.overdampedLangevinPath b σ x₀ w` solves
the pathwise overdamped Langevin integral equation. -/
theorem solvesOverdampedLangevin_overdampedLangevinPath {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) :
    SolvesOverdampedLangevin b σ x₀ w (overdampedLangevinPath b σ x₀ w) := by
  classical
  have hex := exists_solvesOverdampedLangevin hb σ x₀ w
  rw [overdampedLangevinPath_def]; split
  · next h => exact h.choose_spec
  · next h => exact False.elim (h hex)

/-- Under globally Lipschitz drift $b$, `ProbabilityTheory.overdampedLangevinPath b σ x₀ w` starts
at $x_0$. -/
theorem overdampedLangevinPath_apply_zero {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) :
    overdampedLangevinPath b σ x₀ w 0 = x₀ :=
  (solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w).apply_zero

/-- Any pathwise solution of the overdamped Langevin SDE with globally Lipschitz drift equals
`ProbabilityTheory.overdampedLangevinPath b σ x₀ w`. -/
theorem eq_overdampedLangevinPath_of_solvesOverdampedLangevin {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) {σ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {w : Fin d → C(unitInterval, ℝ)} {X : C(unitInterval, EuclideanSpace ℝ (Fin d))}
    (hX : SolvesOverdampedLangevin b σ x₀ w X) :
    X = overdampedLangevinPath b σ x₀ w :=
  hX.unique hb (solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w)

/-- Existence and uniqueness of a continuous solution on $[0, 1]$ to the pathwise overdamped
Langevin SDE under globally Lipschitz drift. -/
theorem existsUnique_solvesOverdampedLangevin {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) :
    ∃! X : C(unitInterval, EuclideanSpace ℝ (Fin d)), SolvesOverdampedLangevin b σ x₀ w X :=
  ⟨overdampedLangevinPath b σ x₀ w, solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w,
    fun _ hX ↦ eq_overdampedLangevinPath_of_solvesOverdampedLangevin hb hX⟩

/-- Joint continuity of `(x₀, w) ↦ overdampedLangevinPath b σ x₀ w` under globally Lipschitz
drift $b$. -/
theorem continuous_overdampedLangevinPath {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
      overdampedLangevinPath b σ p.1 p.2) := by
  rw [Metric.continuous_iff]; intro p ε hε
  let C := Real.exp (K : ℝ)
  have hC : 0 < C := Real.exp_pos _
  let δ := ε / (3 * C * (1 + 2 * |σ| * Real.sqrt d + 1))
  refine ⟨δ, by positivity, fun q hq ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]; intro t; rw [dist_eq_norm]
  have hΔ : ∀ s : unitInterval,
      |σ| * ‖(euclideanWienerPath d q.2 s - euclideanWienerPath d q.2 0) -
        (euclideanWienerPath d p.2 s - euclideanWienerPath d p.2 0)‖ ≤
          2 * |σ| * Real.sqrt d * dist q p := fun s ↦ by
    have hcoord : ∀ u : unitInterval,
        ‖euclideanWienerPath d q.2 u - euclideanWienerPath d p.2 u‖ ≤
          Real.sqrt d * dist q p := fun u ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin d,
          ‖(euclideanWienerPath d q.2 u - euclideanWienerPath d p.2 u) i‖ ^ 2 ≤
            (d : ℝ) * (dist q p) ^ 2 := by
        calc ∑ i : Fin d, ‖(euclideanWienerPath d q.2 u - euclideanWienerPath d p.2 u) i‖ ^ 2
            ≤ ∑ _ : Fin d, (dist q p) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 : |q.2 i u - p.2 i u| ≤ dist (q.2 i) (p.2 i) := by
                simpa [Real.dist_eq] using
                  ContinuousMap.dist_apply_le_dist (f := q.2 i) (g := p.2 i) u
              have h2 : dist (q.2 i) (p.2 i) ≤ dist q.2 p.2 := dist_le_pi_dist q.2 p.2 i
              have h3 : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
              simpa [Real.norm_eq_abs, sq_abs] using
                sq_le_sq.mpr (by rw [abs_of_nonneg dist_nonneg]; linarith)
          _ = (d : ℝ) * (dist q p) ^ 2 := by simp
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg])
    have hrearr :
        (euclideanWienerPath d q.2 s - euclideanWienerPath d q.2 0) -
          (euclideanWienerPath d p.2 s - euclideanWienerPath d p.2 0) =
        (euclideanWienerPath d q.2 s - euclideanWienerPath d p.2 s) -
          (euclideanWienerPath d q.2 0 - euclideanWienerPath d p.2 0) := by abel
    rw [hrearr]
    have htri : ‖(euclideanWienerPath d q.2 s - euclideanWienerPath d p.2 s) -
        (euclideanWienerPath d q.2 0 - euclideanWienerPath d p.2 0)‖ ≤
          2 * (Real.sqrt d * dist q p) := by
      linarith [norm_sub_le (euclideanWienerPath d q.2 s - euclideanWienerPath d p.2 s)
        (euclideanWienerPath d q.2 0 - euclideanWienerPath d p.2 0), hcoord s, hcoord 0]
    exact (mul_le_mul_of_nonneg_left htri (abs_nonneg σ)).trans_eq (by ring)
  have hgr := norm_sub_le_of_solvesOverdampedLangevin hb
    (solvesOverdampedLangevin_overdampedLangevinPath hb σ q.1 q.2)
    (solvesOverdampedLangevin_overdampedLangevinPath hb σ p.1 p.2) hΔ t
  have hexp_le : Real.exp ((K : ℝ) * (t : ℝ)) ≤ C :=
    Real.exp_le_exp.mpr (by nlinarith [t.property.2, K.coe_nonneg])
  have hx_le : ‖q.1 - p.1‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hbound1 : ‖overdampedLangevinPath b σ q.1 q.2 t - overdampedLangevinPath b σ p.1 p.2 t‖ ≤
      C * (1 + 2 * |σ| * Real.sqrt d) * dist q p :=
    (hgr.trans (mul_le_mul hexp_le (add_le_add hx_le le_rfl) (by positivity) hC.le)).trans_eq
      (by ring)
  have h1 : C * (1 + 2 * |σ| * Real.sqrt d) * dist q p < C * (1 + 2 * |σ| * Real.sqrt d) * δ :=
    mul_lt_mul_of_pos_left hq (by positivity)
  have h2 : C * (1 + 2 * |σ| * Real.sqrt d) * δ ≤ ε / 3 := by
    dsimp [δ]
    have hden : 0 < 3 * C * (1 + 2 * |σ| * Real.sqrt d + 1) := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
    nlinarith [abs_nonneg σ, Real.sqrt_nonneg d]
  exact hbound1.trans_lt (by linarith)
end WellPosedness

/-! ### 4. Synchronous-coupling contraction, drift perturbation, and moment bounds -/
section CouplingAndMomentBounds

/-- **Synchronous-coupling contraction**: if $\nabla U$ is globally Lipschitz and
$\alpha$-strongly monotone
($\alpha \|x - y\|^2 \le \langle \nabla U(x) - \nabla U(y), x - y \rangle$), then coupling two
overdamped Langevin solutions with the same Brownian trajectory $w$ contracts their Euclidean
distance exponentially at rate $\alpha$: $\|X_t - Y_t\| \le e^{-\alpha t} \|x_0 - y_0\|$. -/
theorem norm_overdampedLangevinPath_sub_le_of_strongMonotone {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) {α : ℝ}
    (hmono : ∀ x y, α * ‖x - y‖ ^ 2 ≤ ⟪gradU x - gradU y, x - y⟫_ℝ)
    (σ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval) :
    ‖overdampedLangevinPath (-gradU) σ x₀ w t - overdampedLangevinPath (-gradU) σ y₀ w t‖ ≤
      Real.exp (-α * (t : ℝ)) * ‖x₀ - y₀‖ := by
  have hlip_neg : LipschitzWith K (-gradU) := by simpa [LipschitzWith, dist_eq_norm] using hlip
  have hgrad_cont : Continuous gradU := hlip.continuous
  let X := overdampedLangevinPath (-gradU) σ x₀ w
  let Y := overdampedLangevinPath (-gradU) σ y₀ w
  let D : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    X (clampUnitInterval r) - Y (clampUnitInterval r)
  let G : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    -(gradU (X (clampUnitInterval r)) - gradU (Y (clampUnitInterval r)))
  have hG_cont : Continuous G := by dsimp [G]; fun_prop
  have hD_eq_int : ∀ r : ℝ,
      D r = (x₀ - y₀) + ∫ s in (0 : ℝ)..(clampUnitInterval r : ℝ), G s := fun r ↦ by
    have hX := (solvesOverdampedLangevin_overdampedLangevinPath hlip_neg σ x₀ w).eq_at
      (clampUnitInterval r)
    have hY := (solvesOverdampedLangevin_overdampedLangevinPath hlip_neg σ y₀ w).eq_at
      (clampUnitInterval r)
    have hint_sub := (intervalIntegral.integral_sub
      (intervalIntegrable_comp_clamp hlip_neg.continuous X 0 (clampUnitInterval r : ℝ))
      (intervalIntegrable_comp_clamp hlip_neg.continuous Y 0 (clampUnitInterval r : ℝ))).symm
    dsimp [D, G]; rw [hX, hY]
    have hcongr : (∫ s in (0 : ℝ)..(clampUnitInterval r : ℝ),
        ((-gradU) (X (clampUnitInterval s)) - (-gradU) (Y (clampUnitInterval s)))) =
        ∫ s in (0 : ℝ)..(clampUnitInterval r : ℝ),
          -(gradU (X (clampUnitInterval s)) - gradU (Y (clampUnitInterval s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp; abel
    rw [← hcongr, ← hint_sub]; abel
  have hD_derivOn : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt D (G r) r := fun r hr ↦ by
    have hI : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, G s) (G r) r :=
      (intervalIntegral.integral_hasStrictDerivAt_right
        (hG_cont.intervalIntegrable 0 r) (hG_cont.stronglyMeasurableAtFilter volume _)
        hG_cont.continuousAt).hasDerivAt
    have hI' : HasDerivAt (fun u : ℝ ↦ (x₀ - y₀) + ∫ s in (0 : ℝ)..u, G s) (G r) r := by
      simpa using hI.const_add (x₀ - y₀)
    refine hI'.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
    rw [hD_eq_int u, coe_clampUnitInterval_of_mem ⟨hu.1.le, hu.2.le⟩]
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (2 * α * r) * ‖D r‖ ^ 2
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ_deriv : ∀ r ∈ interior (Icc (0 : ℝ) 1),
      HasDerivAt ψ (Real.exp (2 * α * r) * (2 * α * ‖D r‖ ^ 2 + 2 * ⟪G r, D r⟫_ℝ)) r := by
    rw [interior_Icc]; intro r hr
    have hDr := hD_derivOn r hr
    have hnorm_sq : HasDerivAt (fun u ↦ ‖D u‖ ^ 2) (2 * ⟪G r, D r⟫_ℝ) r := by
      have hrew : (fun u ↦ ‖D u‖ ^ 2) = fun u ↦ ⟪D u, D u⟫_ℝ :=
        funext fun u ↦ (real_inner_self_eq_norm_sq (D u)).symm
      rw [hrew]; convert hDr.inner ℝ hDr using 1; rw [real_inner_comm (D r) (G r)]; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * α * u))
        (Real.exp (2 * α * r) * (2 * α)) r := by
      simpa using ((hasDerivAt_id r).const_mul (2 * α)).exp
    convert hexp.mul hnorm_sq using 1; ring
  have hψ_nonpos : ∀ r ∈ interior (Icc (0 : ℝ) 1), deriv ψ r ≤ 0 := fun r hr ↦ by
    rw [(hψ_deriv r hr).deriv]
    have hm := hmono (X (clampUnitInterval r)) (Y (clampUnitInterval r))
    have hinner : ⟪G r, D r⟫_ℝ =
        -⟪gradU (X (clampUnitInterval r)) - gradU (Y (clampUnitInterval r)), D r⟫_ℝ := by
      dsimp [G, D]; exact inner_neg_left _ _
    rw [hinner]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hψ_le : ψ (t : ℝ) ≤ ψ 0 := by
    simpa using (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
      hψ_cont.continuousOn (fun r hr ↦ (hψ_deriv r hr).differentiableAt.differentiableWithinAt)
      hψ_nonpos 0 ⟨le_rfl, zero_le_one⟩ (t : ℝ) t.property t.property.1
  have hψ0 : ψ 0 = ‖x₀ - y₀‖ ^ 2 := by
    simp [ψ, D, X, Y, show clampUnitInterval 0 = 0 from clampUnitInterval_coe 0,
      overdampedLangevinPath_apply_zero hlip_neg]
  have hψt : ψ (t : ℝ) = Real.exp (2 * α * (t : ℝ)) * ‖X t - Y t‖ ^ 2 := by simp [ψ, D, X, Y]
  rw [hψt, hψ0] at hψ_le
  have hsq_le : ‖X t - Y t‖ ^ 2 ≤ (Real.exp (-α * (t : ℝ)) * ‖x₀ - y₀‖) ^ 2 := by
    have h1 := le_exp_mul_of_exp_neg_mul_le (a := -(2 * α * (t : ℝ))) (by simpa using hψ_le)
    have hrhs : Real.exp (-(2 * α * (t : ℝ))) * ‖x₀ - y₀‖ ^ 2 =
        (Real.exp (-α * (t : ℝ)) * ‖x₀ - y₀‖) ^ 2 := by
      rw [mul_pow, sq (Real.exp (-α * (t : ℝ))), ← Real.exp_add]; congr 2; ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- Pathwise Grönwall bound for `ProbabilityTheory.overdampedLangevinPath` under a $K$-Lipschitz
drift $b$. -/
theorem norm_overdampedLangevinPath_le {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval) :
    ‖overdampedLangevinPath b σ x₀ w t‖ ≤
      Real.exp ((K : ℝ) * (t : ℝ)) * (‖x₀‖ + ‖b 0‖ +
        |σ| * (⨆ u : unitInterval, ‖euclideanWienerPath d w u - euclideanWienerPath d w 0‖)) := by
  let X := overdampedLangevinPath b σ x₀ w
  let Wsup := ⨆ u : unitInterval, ‖euclideanWienerPath d w u - euclideanWienerPath d w 0‖
  let u : ℝ → ℝ := fun r ↦ ‖X (clampUnitInterval r)‖
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hu_le : ∀ r ∈ Icc (0 : ℝ) 1,
      u r ≤ (‖x₀‖ + ‖b 0‖ + |σ| * Wsup) + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    let tr : unitInterval := ⟨r, hr⟩
    have htr : clampUnitInterval r = tr := by ext; exact coe_clampUnitInterval_of_mem hr
    have hX := (solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w).eq_at tr
    have hW_le : ‖euclideanWienerPath d w tr - euclideanWienerPath d w 0‖ ≤ Wsup :=
      le_ciSup (f := fun v : unitInterval ↦ ‖euclideanWienerPath d w v - euclideanWienerPath d w 0‖)
        (isCompact_range (by fun_prop)).bddAbove tr
    have hint_le : ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ ≤
        ‖b 0‖ + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
      calc ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖
          ≤ ∫ s in (0 : ℝ)..r, ‖b (X (clampUnitInterval s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hr.1
        _ ≤ ∫ s in (0 : ℝ)..r, (‖b 0‖ + (K : ℝ) * u s) := by
            refine intervalIntegral.integral_mono_on hr.1
              ((continuous_norm.comp (hb.continuous.comp (X.continuous.comp
                continuous_clampUnitInterval))).intervalIntegrable 0 r)
              ((continuous_const.add (hu_cont.const_mul _)).intervalIntegrable 0 r) fun s _ ↦ ?_
            have hlip : ‖b (X (clampUnitInterval s)) - b 0‖ ≤ (K : ℝ) * u s := by
              simpa [dist_eq_norm, u] using hb.dist_le_mul (X (clampUnitInterval s)) 0
            linarith [show ‖b (X (clampUnitInterval s))‖ ≤
              ‖b 0‖ + ‖b (X (clampUnitInterval s)) - b 0‖ by
                simpa using norm_add_le (b 0) (b (X (clampUnitInterval s)) - b 0)]
        _ = (∫ _ in (0 : ℝ)..r, ‖b 0‖) + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
            rw [intervalIntegral.integral_add intervalIntegrable_const
              ((hu_cont.const_mul _).intervalIntegrable 0 r), intervalIntegral.integral_const_mul]
        _ ≤ ‖b 0‖ + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            nlinarith [hr.2, norm_nonneg (b 0)]
    have htri1 := norm_add_le (x₀ + ∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s)))
      (σ • (euclideanWienerPath d w tr - euclideanWienerPath d w 0))
    have htri2 := norm_add_le x₀ (∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s)))
    rw [norm_smul, Real.norm_eq_abs] at htri1
    dsimp [u]; rw [htr]; dsimp [tr] at hX; rw [hX]
    linarith [mul_le_mul_of_nonneg_left hW_le (abs_nonneg σ)]
  simpa [u, X, Wsup] using gronwall_integrating_factor_unit hu_cont K.coe_nonneg hu_le t.property

/-- Drift perturbation comparison bound: if $b_1$ is $K_1$-Lipschitz, $b_2$ is $K_2$-Lipschitz,
and $\|b_1(z) - b_2(z)\| \le C_0 + C_1 \|z\|$ for all $z \in \mathbb{R}^d$, then the solutions
starting from $x_0$ with common noise $w$ satisfy an explicit Grönwall stability bound. -/
theorem norm_overdampedLangevinPath_drift_sub_le {d : ℕ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K₁ K₂ : ℝ≥0}
    (hb₁ : LipschitzWith K₁ b₁) (hb₂ : LipschitzWith K₂ b₂)
    {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hdiff : ∀ z, ‖b₁ z - b₂ z‖ ≤ C₀ + C₁ * ‖z‖)
    (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ))
    (t : unitInterval) :
    ‖overdampedLangevinPath b₁ σ x₀ w t - overdampedLangevinPath b₂ σ x₀ w t‖ ≤
      Real.exp ((K₁ : ℝ) * (t : ℝ)) * (C₀ + C₁ * Real.exp (K₂ : ℝ) * (‖x₀‖ + ‖b₂ 0‖ +
        |σ| * (⨆ u : unitInterval, ‖euclideanWienerPath d w u - euclideanWienerPath d w 0‖))) := by
  set X₁ := overdampedLangevinPath b₁ σ x₀ w
  set X₂ := overdampedLangevinPath b₂ σ x₀ w
  let Wsup := ⨆ u : unitInterval, ‖euclideanWienerPath d w u - euclideanWienerPath d w 0‖
  have hW_nonneg : 0 ≤ Wsup := (norm_nonneg _).trans (le_ciSup (f := fun v : unitInterval ↦
    ‖euclideanWienerPath d w v - euclideanWienerPath d w 0‖)
    (isCompact_range (by fun_prop)).bddAbove 0)
  let B₂ := Real.exp (K₂ : ℝ) * (‖x₀‖ + ‖b₂ 0‖ + |σ| * Wsup)
  have hX₂_le : ∀ s : unitInterval, ‖X₂ s‖ ≤ B₂ := fun s ↦
    (norm_overdampedLangevinPath_le hb₂ σ x₀ w s).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [s.property.2, K₂.coe_nonneg])) (by positivity))
  let u : ℝ → ℝ := fun r ↦ ‖X₁ (clampUnitInterval r) - X₂ (clampUnitInterval r)‖
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hu_le : ∀ r ∈ Icc (0 : ℝ) 1,
      u r ≤ (C₀ + C₁ * B₂) + (K₁ : ℝ) * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    let tr : unitInterval := ⟨r, hr⟩
    have htr : clampUnitInterval r = tr := by ext; exact coe_clampUnitInterval_of_mem hr
    have h1 := (solvesOverdampedLangevin_overdampedLangevinPath hb₁ σ x₀ w).eq_at tr
    have h2 := (solvesOverdampedLangevin_overdampedLangevinPath hb₂ σ x₀ w).eq_at tr
    have hint_sub := (intervalIntegral.integral_sub
      (intervalIntegrable_comp_clamp hb₁.continuous X₁ 0 r)
      (intervalIntegrable_comp_clamp hb₂.continuous X₂ 0 r)).symm
    have hsub_eq : X₁ tr - X₂ tr =
        ∫ s in (0 : ℝ)..r, (b₁ (X₁ (clampUnitInterval s)) - b₂ (X₂ (clampUnitInterval s))) := by
      change X₁ tr = (x₀ + ∫ s in (0 : ℝ)..r, b₁ (X₁ (clampUnitInterval s))) + _ at h1
      change X₂ tr = (x₀ + ∫ s in (0 : ℝ)..r, b₂ (X₂ (clampUnitInterval s))) + _ at h2
      rw [h1, h2, ← hint_sub]; abel
    calc u r = ‖X₁ tr - X₂ tr‖ := by simp [u, htr]
      _ ≤ ∫ s in (0 : ℝ)..r,
            ‖b₁ (X₁ (clampUnitInterval s)) - b₂ (X₂ (clampUnitInterval s))‖ := by
          rw [hsub_eq]; exact intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, ((C₀ + C₁ * B₂) + (K₁ : ℝ) * u s) := by
          refine intervalIntegral.integral_mono_on hr.1
            ((continuous_norm.comp ((hb₁.continuous.comp (X₁.continuous.comp
              continuous_clampUnitInterval)).sub (hb₂.continuous.comp (X₂.continuous.comp
              continuous_clampUnitInterval)))).intervalIntegrable 0 r)
            ((continuous_const.add (hu_cont.const_mul _)).intervalIntegrable 0 r) fun s _ ↦ ?_
          have htri : ‖b₁ (X₁ (clampUnitInterval s)) - b₂ (X₂ (clampUnitInterval s))‖ ≤
              ‖b₁ (X₁ (clampUnitInterval s)) - b₁ (X₂ (clampUnitInterval s))‖ +
                ‖b₁ (X₂ (clampUnitInterval s)) - b₂ (X₂ (clampUnitInterval s))‖ := by
            simpa using norm_add_le (b₁ (X₁ (clampUnitInterval s)) - b₁ (X₂ (clampUnitInterval s)))
              (b₁ (X₂ (clampUnitInterval s)) - b₂ (X₂ (clampUnitInterval s)))
          have hl1 : ‖b₁ (X₁ (clampUnitInterval s)) - b₁ (X₂ (clampUnitInterval s))‖ ≤
              (K₁ : ℝ) * u s := by
            simpa [dist_eq_norm, u] using
              hb₁.dist_le_mul (X₁ (clampUnitInterval s)) (X₂ (clampUnitInterval s))
          linarith [mul_le_mul_of_nonneg_left (hX₂_le (clampUnitInterval s)) hC₁,
            hdiff (X₂ (clampUnitInterval s))]
      _ = (∫ _ in (0 : ℝ)..r, (C₀ + C₁ * B₂)) + (K₁ : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hu_cont.const_mul _).intervalIntegrable 0 r), intervalIntegral.integral_const_mul]
      _ ≤ (C₀ + C₁ * B₂) + (K₁ : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          have h0 := hdiff 0; simp only [norm_zero, mul_zero, add_zero] at h0
          have hB₂_nonneg : 0 ≤ B₂ := by dsimp [B₂]; positivity
          have hCB : 0 ≤ C₀ + C₁ * B₂ := by
            linarith [norm_nonneg (b₁ 0 - b₂ 0), mul_nonneg hC₁ hB₂_nonneg]
          exact add_le_add (mul_le_of_le_one_left hCB hr.2) le_rfl
  simpa [u, X₁, X₂, B₂, Wsup, mul_assoc] using
    gronwall_integrating_factor_unit hu_cont K₁.coe_nonneg hu_le t.property

private lemma sq_intervalIntegral_le_mul_integral_sq {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, g s) ^ 2 ≤ r * ∫ s in (0 : ℝ)..r, (g s) ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · set I₁ := ∫ s in (0 : ℝ)..r, g s; set I₂ := ∫ s in (0 : ℝ)..r, (g s) ^ 2; set c := I₁ / r
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..r, (g s - c) ^ 2 :=
      intervalIntegral.integral_nonneg hr fun _ _ ↦ sq_nonneg _
    have hexp : (∫ s in (0 : ℝ)..r, (g s - c) ^ 2) = I₂ - 2 * c * I₁ + c ^ 2 * r := by
      have hrew : (fun s : ℝ ↦ (g s - c) ^ 2) = fun s ↦ (g s) ^ 2 - 2 * c * g s + c ^ 2 :=
        funext fun s ↦ by ring
      have hg2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 r :=
        (hg.pow 2).intervalIntegrable 0 r
      have hgc : IntervalIntegrable (fun s ↦ 2 * c * g s) volume 0 r :=
        (hg.const_mul _).intervalIntegrable 0 r
      rw [hrew, intervalIntegral.integral_add (hg2.sub hgc) intervalIntegrable_const,
        intervalIntegral.integral_sub hg2 hgc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp [I₁, I₂]; ring
    have halg : I₂ - 2 * c * I₁ + c ^ 2 * r = I₂ - I₁ ^ 2 / r := by
      dsimp [c]; field_simp [hr_pos.ne']; ring
    rw [hexp, halg, sub_nonneg, div_le_iff₀ hr_pos] at hnonneg; linarith

/-- Uniform second-moment bound under `ProbabilityTheory.euclideanWienerMeasure d` for the
overdamped Langevin trajectory under globally Lipschitz drift $b$. -/
theorem integral_norm_sq_overdampedLangevinPath_le {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : unitInterval) :
    (∫ w, ‖overdampedLangevinPath b σ x₀ w t‖ ^ 2 ∂euclideanWienerMeasure d) ≤
      (1 + 6 * (K : ℝ) ^ 2 * Real.exp (6 * (K : ℝ) ^ 2)) *
        (3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2 + 3 * σ ^ 2 * (d : ℝ)) := by
  let K' : ℝ := 6 * (K : ℝ) ^ 2
  have hK'_nonneg : 0 ≤ K' := by dsimp [K']; positivity
  let A : (Fin d → C(unitInterval, ℝ)) → unitInterval → ℝ := fun w s ↦
    3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2 +
      3 * σ ^ 2 * ‖euclideanWienerPath d w s - euclideanWienerPath d w 0‖ ^ 2
  have hpt : ∀ w : Fin d → C(unitInterval, ℝ),
      ‖overdampedLangevinPath b σ x₀ w t‖ ^ 2 ≤
        A w t + K' * Real.exp K' * ∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s) := fun w ↦ by
    let X := overdampedLangevinPath b σ x₀ w
    let u : ℝ → ℝ := fun r ↦ ‖X (clampUnitInterval r)‖ ^ 2
    have hu_cont : Continuous u := by dsimp [u]; fun_prop
    have hu_le : ∀ r ∈ Icc (0 : ℝ) 1,
        u r ≤ A w (clampUnitInterval r) + K' * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
      let tr : unitInterval := ⟨r, hr⟩
      have htr : clampUnitInterval r = tr := by ext; exact coe_clampUnitInterval_of_mem hr
      have hX := (solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w).eq_at tr
      have h3sq : ∀ a₁ a₂ a₃ : EuclideanSpace ℝ (Fin d),
          ‖a₁ + a₂ + a₃‖ ^ 2 ≤ 3 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2) := fun a₁ a₂ a₃ ↦ by
        have h1 : ‖a₁ + a₂ + a₃‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ := by
          linarith [norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
        nlinarith [norm_nonneg (a₁ + a₂ + a₃), sq_nonneg (‖a₁‖ - ‖a₂‖),
          sq_nonneg (‖a₂‖ - ‖a₃‖), sq_nonneg (‖a₁‖ - ‖a₃‖)]
      have hint_sq : ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ ^ 2 ≤
          2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s := by
        have hbX : Continuous (fun s : ℝ ↦ b (X (clampUnitInterval s))) :=
          hb.continuous.comp (X.continuous.comp continuous_clampUnitInterval)
        have h1 : ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ ≤
            ∫ s in (0 : ℝ)..r, ‖b (X (clampUnitInterval s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
        have h2 := sq_intervalIntegral_le_mul_integral_sq (continuous_norm.comp hbX) hr.1
        have h3 : ∫ s in (0 : ℝ)..r, ‖b (X (clampUnitInterval s))‖ ^ 2 ≤
            2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s := by
          calc ∫ s in (0 : ℝ)..r, ‖b (X (clampUnitInterval s))‖ ^ 2
              ≤ ∫ s in (0 : ℝ)..r, (2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * u s) := by
                refine intervalIntegral.integral_mono_on hr.1
                  (((continuous_norm.comp hbX).pow 2).intervalIntegrable 0 r)
                  ((continuous_const.add (hu_cont.const_mul _)).intervalIntegrable 0 r) fun s _ ↦ ?_
                have hlip : ‖b (X (clampUnitInterval s)) - b 0‖ ≤
                    (K : ℝ) * ‖X (clampUnitInterval s)‖ := by
                  simpa [dist_eq_norm] using hb.dist_le_mul (X (clampUnitInterval s)) 0
                have htri : ‖b (X (clampUnitInterval s))‖ ≤
                    ‖b 0‖ + (K : ℝ) * ‖X (clampUnitInterval s)‖ := by
                  have hadd := norm_add_le (b 0) (b (X (clampUnitInterval s)) - b 0)
                  rw [show b 0 + (b (X (clampUnitInterval s)) - b 0) =
                    b (X (clampUnitInterval s)) by abel] at hadd
                  linarith
                dsimp [u]
                nlinarith [norm_nonneg (b (X (clampUnitInterval s))), norm_nonneg (b 0),
                  norm_nonneg (X (clampUnitInterval s)), K.coe_nonneg,
                  sq_nonneg (‖b 0‖ - (K : ℝ) * ‖X (clampUnitInterval s)‖)]
            _ = (∫ _ in (0 : ℝ)..r, 2 * ‖b 0‖ ^ 2) +
                2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s := by
                rw [intervalIntegral.integral_add intervalIntegrable_const
                  ((hu_cont.const_mul _).intervalIntegrable 0 r)]
                congr 1; exact intervalIntegral.integral_const_mul _ _
            _ ≤ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s := by
                rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
                nlinarith [hr.2, sq_nonneg ‖b 0‖]
        have hpos_int : 0 ≤ ∫ s in (0 : ℝ)..r, ‖b (X (clampUnitInterval s))‖ ^ 2 :=
          intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _
        have h1sq : ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ ^ 2 ≤
            (∫ s in (0 : ℝ)..r, ‖b (X (clampUnitInterval s))‖) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _)]
            exact h1)
        dsimp [Function.comp] at h2; nlinarith [hr.1, hr.2]
      calc u r = ‖X tr‖ ^ 2 := by simp [u, htr]
        _ ≤ 3 * (‖x₀‖ ^ 2 + ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ ^ 2 +
              ‖σ • (euclideanWienerPath d w tr - euclideanWienerPath d w 0)‖ ^ 2) := by
            rw [hX]; exact h3sq _ _ _
        _ ≤ 3 * (‖x₀‖ ^ 2 + (2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s) +
              σ ^ 2 * ‖euclideanWienerPath d w tr - euclideanWienerPath d w 0‖ ^ 2) := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; linarith
        _ = A w (clampUnitInterval r) + K' * ∫ s in (0 : ℝ)..r, u s := by
            dsimp [A, K']; rw [htr]; ring
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
    let F : ℝ → ℝ := fun r ↦ Real.exp (-K' * r) * I r
    have hF_deriv : ∀ r : ℝ, HasDerivAt F (Real.exp (-K' * r) * (u r - K' * I r)) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-K' * x)) (Real.exp (-K' * r) * (-K')) r := by
        simpa using ((hasDerivAt_id r).const_mul (-K')).exp
      convert h1.mul (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt using 1; ring
    have hF'_cont : Continuous (fun r ↦ Real.exp (-K' * r) * (u r - K' * I r)) := by fun_prop
    have hA_cont : Continuous (fun s : ℝ ↦ A w (clampUnitInterval s)) := by dsimp [A]; fun_prop
    have hftc : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-K' * s) * (u s - K' * I s) =
        F (t : ℝ) - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ hF_deriv r) (hF'_cont.intervalIntegrable 0 (t : ℝ))
    have hmono : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-K' * s) * (u s - K' * I s) ≤
        ∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s) := by
      refine intervalIntegral.integral_mono_on t.property.1
        (hF'_cont.intervalIntegrable 0 (t : ℝ)) (hA_cont.intervalIntegrable 0 (t : ℝ))
        fun s hs ↦ ?_
      have hexp_le : Real.exp (-K' * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)
      have hu_sub : u s - K' * I s ≤ A w (clampUnitInterval s) := by
        linarith [hu_le s ⟨hs.1, hs.2.trans t.property.2⟩]
      exact (mul_le_mul_of_nonneg_left hu_sub (Real.exp_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hexp_le (by dsimp [A]; positivity)).trans_eq (one_mul _))
    have hF0 : F 0 = 0 := by simp [F, I]
    have hIt_le : I (t : ℝ) ≤
        Real.exp K' * ∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s) := by
      have hFt : F (t : ℝ) - F 0 = Real.exp (-(K' * (t : ℝ))) * I (t : ℝ) := by
        rw [hF0, sub_zero]; dsimp [F, K']; congr 2; ring
      have h1 : I (t : ℝ) ≤ Real.exp (K' * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s) :=
        le_exp_mul_of_exp_neg_mul_le (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [t.property.2]))
        (intervalIntegral.integral_nonneg t.property.1 fun _ _ ↦ by dsimp [A]; positivity))
    have hut := hu_le (t : ℝ) t.property
    simp only [u, clampUnitInterval_coe] at hut; dsimp [I] at hIt_le; nlinarith
  let M₀ : ℝ := 3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2 + 3 * σ ^ 2 * (d : ℝ)
  have hA_int : ∀ s : unitInterval,
      Integrable (fun w ↦ A w s) (euclideanWienerMeasure d) := fun s ↦
    (integrable_const _).add ((integrable_norm_sq_euclideanWienerPath_sub_zero d s).const_mul _)
  have hA_expect_eq : ∀ s : unitInterval, (∫ w, A w s ∂euclideanWienerMeasure d) =
      3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2 + 3 * σ ^ 2 * ((d : ℝ) * (s : ℝ)) := fun s ↦ by
    change (∫ w, ((3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2) +
        3 * σ ^ 2 * ‖euclideanWienerPath d w s - euclideanWienerPath d w 0‖ ^ 2)
      ∂euclideanWienerMeasure d) = _
    rw [integral_add (integrable_const _)
      ((integrable_norm_sq_euclideanWienerPath_sub_zero d s).const_mul _),
      integral_const, integral_const_mul, integral_norm_sq_euclideanWienerPath_sub_zero d s]
    simp only [probReal_univ, one_smul]
  have hA_expect_le : ∀ s : unitInterval,
      (∫ w, A w s ∂euclideanWienerMeasure d) ≤ M₀ := fun s ↦ by
    rw [hA_expect_eq s]; dsimp [M₀]
    have hsd : 3 * σ ^ 2 * ((d : ℝ) * (s : ℝ)) ≤ 3 * σ ^ 2 * (d : ℝ) := by
      calc 3 * σ ^ 2 * ((d : ℝ) * (s : ℝ)) = (3 * σ ^ 2 * (d : ℝ)) * (s : ℝ) := by ring
        _ ≤ 3 * σ ^ 2 * (d : ℝ) := mul_le_of_le_one_right (by positivity) (unitInterval.le_one s)
    linarith
  let RHS : (Fin d → C(unitInterval, ℝ)) → ℝ := fun w ↦
    A w t + K' * Real.exp K' * ∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s)
  have hFubini_int : Integrable (fun w ↦ ∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s))
      (euclideanWienerMeasure d) ∧
      (∫ w, (∫ s in (0 : ℝ)..(t : ℝ), A w (clampUnitInterval s)) ∂euclideanWienerMeasure d) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (∫ w, A w (clampUnitInterval s) ∂euclideanWienerMeasure d) := by
    simp_rw [intervalIntegral.integral_of_le t.property.1]
    have hprod : Integrable (Function.uncurry fun w (s : ℝ) ↦ A w (clampUnitInterval s))
        ((euclideanWienerMeasure d).prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ)))) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun w (s : ℝ) ↦ A w (clampUnitInterval s))
          ((euclideanWienerMeasure d).prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ)))) :=
        ((continuous_const.add (continuous_const.mul
          ((((continuous_euclideanWienerPath_uncurry d).comp
            (continuous_fst.prodMk (continuous_clampUnitInterval.comp continuous_snd))).sub
            ((continuous_euclideanWienerPath_uncurry d).comp
              (continuous_fst.prodMk continuous_const))).norm.pow 2)))).aestronglyMeasurable
      refine ⟨hmeas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      rw [MeasureTheory.lintegral_prod_symm _ hmeas.eNorm]
      have hinner : ∀ s : ℝ,
          (∫⁻ w, ‖A w (clampUnitInterval s)‖ₑ ∂euclideanWienerMeasure d) ≤ ENNReal.ofReal M₀ := by
        intro s
        have henorm : (fun w ↦ ‖A w (clampUnitInterval s)‖ₑ) =
            fun w ↦ ENNReal.ofReal (A w (clampUnitInterval s)) :=
          funext fun w ↦ Real.eNorm_eq_ofReal (by dsimp [A]; positivity)
        rw [henorm, ← ofReal_integral_eq_lintegral_ofReal (hA_int _)
          (ae_of_all _ fun _ ↦ by dsimp [A]; positivity)]
        exact ENNReal.ofReal_le_ofReal (hA_expect_le _)
      calc ∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
              ∫⁻ w, ‖A w (clampUnitInterval s)‖ₑ ∂euclideanWienerMeasure d
          ≤ ∫⁻ _ in Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal M₀ :=
            setLIntegral_mono' measurableSet_Ioc fun s _ ↦ hinner s
        _ = ENNReal.ofReal M₀ * volume (Ioc (0 : ℝ) (t : ℝ)) := by simp
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
    exact ⟨hprod.integral_prod_left, integral_integral_swap hprod⟩
  have hRHS_int : Integrable RHS (euclideanWienerMeasure d) :=
    (hA_int t).add (hFubini_int.1.const_mul _)
  have hLHS_int : Integrable (fun w ↦ ‖overdampedLangevinPath b σ x₀ w t‖ ^ 2)
      (euclideanWienerMeasure d) :=
    hRHS_int.mono' (((continuous_eval_const t).comp ((continuous_overdampedLangevinPath hb σ).comp
      (continuous_const.prodMk continuous_id))).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt w)
  calc (∫ w, ‖overdampedLangevinPath b σ x₀ w t‖ ^ 2 ∂euclideanWienerMeasure d)
      ≤ ∫ w, RHS w ∂euclideanWienerMeasure d := integral_mono hLHS_int hRHS_int hpt
    _ = (∫ w, A w t ∂euclideanWienerMeasure d) + K' * Real.exp K' *
          ∫ s in (0 : ℝ)..(t : ℝ), (∫ w, A w (clampUnitInterval s) ∂euclideanWienerMeasure d) := by
        dsimp [RHS]; rw [integral_add (hA_int t) (hFubini_int.1.const_mul _),
          integral_const_mul, hFubini_int.2]
    _ ≤ M₀ + K' * Real.exp K' * ∫ _ in (0 : ℝ)..(t : ℝ), M₀ := by
        refine add_le_add (hA_expect_le t)
          (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK'_nonneg (Real.exp_nonneg _)))
        refine intervalIntegral.integral_mono_on t.property.1
          ((by simp_rw [hA_expect_eq]; fun_prop :
            Continuous fun s : ℝ ↦
              ∫ w, A w (clampUnitInterval s) ∂euclideanWienerMeasure d).intervalIntegrable
            0 (t : ℝ))
          intervalIntegrable_const fun s _ ↦ hA_expect_le _
    _ ≤ (1 + K' * Real.exp K') * M₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have hM₀_nonneg : 0 ≤ M₀ := by dsimp [M₀]; positivity
        have htM : (t : ℝ) * M₀ ≤ M₀ := mul_le_of_le_one_left hM₀_nonneg (unitInterval.le_one t)
        have hKM := mul_le_mul_of_nonneg_left htM (mul_nonneg hK'_nonneg (Real.exp_nonneg K'))
        linarith
end CouplingAndMomentBounds

/-! ### 5. Overdamped Langevin Markov transition kernel -/

section TransitionKernel

/-- Unit-time overdamped Langevin transition map
$(x_0, w) \mapsto X_1^{b,\sigma}(x_0, w) \in \mathbb{R}^d$. -/
@[expose] noncomputable def overdampedLangevinStep {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  overdampedLangevinPath b σ x₀ w 1

/-- Definitional expansion of `ProbabilityTheory.overdampedLangevinStep`. -/
lemma overdampedLangevinStep_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    overdampedLangevinStep b σ = fun x₀ w ↦ overdampedLangevinPath b σ x₀ w 1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.overdampedLangevinStep`. -/
@[simp, grind =]
lemma overdampedLangevinStep_apply {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    overdampedLangevinStep b σ x₀ w = overdampedLangevinPath b σ x₀ w 1 := rfl

/-- Joint continuity of `ProbabilityTheory.overdampedLangevinStep b σ` in `(x₀, w)` under
globally Lipschitz drift $b$. -/
lemma continuous_overdampedLangevinStep {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
      overdampedLangevinStep b σ p.1 p.2) :=
  (continuous_eval_const 1).comp (continuous_overdampedLangevinPath hb σ)

/-- Joint Borel measurability of `ProbabilityTheory.overdampedLangevinStep b σ` under globally
Lipschitz drift $b$. -/
lemma measurable_overdampedLangevinStep {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
      overdampedLangevinStep b σ p.1 p.2) :=
  (continuous_overdampedLangevinStep hb σ).measurable

/-- Unit-time Markov transition kernel $P_{b,\sigma}(x_0, \cdot)$ on $\mathbb{R}^d$ generated
by the overdamped Langevin SDE $X_t = x_0 + \int_0^t b(X_s)\,\mathrm{d}s + \sigma W_t$. -/
@[expose] noncomputable def overdampedLangevinKernel {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
      overdampedLangevinStep b σ p.1 p.2) then
    (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (euclideanWienerMeasure d)).map
      (fun p ↦ overdampedLangevinStep b σ p.1 p.2)
  else Kernel.id

/-- Definitional expansion of `ProbabilityTheory.overdampedLangevinKernel`. -/
lemma overdampedLangevinKernel_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    overdampedLangevinKernel b σ = by
      classical
      exact if Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
          overdampedLangevinStep b σ p.1 p.2) then
        (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (euclideanWienerMeasure d)).map
          (fun p ↦ overdampedLangevinStep b σ p.1 p.2)
      else Kernel.id := rfl

/-- `ProbabilityTheory.overdampedLangevinKernel b σ` is unconditionally a Markov kernel on
$\mathbb{R}^d$. -/
instance instIsMarkovKernelOverdampedLangevinKernel {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsMarkovKernel (overdampedLangevinKernel b σ) := by
  classical
  rw [overdampedLangevinKernel_def]; split
  · next h => exact Kernel.IsMarkovKernel.map _ h.measurable
  · infer_instance

/-- Under globally Lipschitz drift $b$, `ProbabilityTheory.overdampedLangevinKernel b σ x₀` is
the pushforward of `ProbabilityTheory.euclideanWienerMeasure d` under
`ProbabilityTheory.overdampedLangevinStep b σ x₀`. -/
theorem overdampedLangevinKernel_apply {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    overdampedLangevinKernel b σ x₀ =
      (euclideanWienerMeasure d).map (overdampedLangevinStep b σ x₀) := by
  classical
  have hc := continuous_overdampedLangevinStep hb σ
  rw [overdampedLangevinKernel_def]; split; swap
  · next h => exact False.elim (h hc)
  rw [Kernel.map_apply _ hc.measurable, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac x₀).prod (euclideanWienerMeasure d) =
      (euclideanWienerMeasure d).map (fun w : Fin d → C(unitInterval, ℝ) ↦ (x₀, w)) := by
    ext s hs; rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
  rw [hprod, Measure.map_map hc.measurable (by fun_prop)]; rfl

/-- At zero volatility $\sigma = 0$ with globally Lipschitz drift $b$,
`ProbabilityTheory.overdampedLangevinKernel b 0 x₀` collapses to the Dirac mass at the
deterministic ODE solution `overdampedLangevinStep b 0 x₀ 0`. -/
theorem overdampedLangevinKernel_zero_vol {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (x₀ : EuclideanSpace ℝ (Fin d)) :
    overdampedLangevinKernel b 0 x₀ = Measure.dirac (overdampedLangevinStep b 0 x₀ 0) := by
  rw [overdampedLangevinKernel_apply hb 0 x₀]
  have hconst : overdampedLangevinStep b 0 x₀ = fun _ ↦ overdampedLangevinStep b 0 x₀ 0 := by
    ext w i
    have heq : overdampedLangevinPath b 0 x₀ w = overdampedLangevinPath b 0 x₀ 0 :=
      (solvesOverdampedLangevin_overdampedLangevinPath hb 0 x₀ w).unique hb fun t ↦ by
        simpa using (solvesOverdampedLangevin_overdampedLangevinPath hb 0 x₀ 0).eq_at t
    exact congrFun (congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe heq) 1)) i
  rw [hconst, Measure.map_const, measure_univ, one_smul]
end TransitionKernel

/-! ### 6. Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` -/
section NonVacuity

/-- Non-trivial intended-domain witness: on `EuclideanSpace ℝ (Fin 1)`, the drift $-x$ is
$1$-Lipschitz with $1$-strongly monotone negative, generates a Markov transition kernel with
finite second moments, and contracts Euclidean distance synchronously by $e^{-1}$ at unit time. -/
theorem exists_nontrivial_overdampedLangevin_contraction_witness :
    ∃ (gradU : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ LipschitzWith 1 gradU ∧
      (∀ x y, (1 : ℝ) * ‖x - y‖ ^ 2 ≤ ⟪gradU x - gradU y, x - y⟫_ℝ) ∧
      IsMarkovKernel (overdampedLangevinKernel (-gradU) (Real.sqrt 2)) ∧
      ∀ (σ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin 1)) (w : Fin 1 → C(unitInterval, ℝ)),
        ‖overdampedLangevinStep (-gradU) σ x₀ w - overdampedLangevinStep (-gradU) σ y₀ w‖ ≤
          Real.exp (-1) * ‖x₀ - y₀‖ := by
  refine ⟨id, inferInstance, LipschitzWith.id, fun x y ↦ by simp, inferInstance,
    fun σ x₀ y₀ w ↦ ?_⟩
  simpa [overdampedLangevinStep_apply] using
    norm_overdampedLangevinPath_sub_le_of_strongMonotone LipschitzWith.id
      (fun a b ↦ by simp) σ x₀ y₀ w 1
end NonVacuity

end ProbabilityTheory
