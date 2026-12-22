module

public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.LazyKernel
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.StochasticOrder.UpperSets

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.Invariant

/-!
# Hajek Multi-Step Exponential and Polynomial Drift Moment Bounds

Quantitative multi-step stationary exponential and polynomial moment bounds for discrete-time
Markov chains under Hajek-type negative drift and light-tailed increment conditions
(Hajek 1982; Meyn–Tweedie), proved under standard Lean axioms:
1. Exponential MGF transfer under first-order stochastic dominance (`TauCeti.StochasticLE`)
   between real-valued observables on arbitrary measurable spaces.
2. Explicit kernel-independent constants `hajekThetaStar`, `hajekExpBound`, and `hajekMomentBound`
   yielding parameter-uniform stationary moment bounds across families of Markov kernels.
3. Multi-step (`κ ^ T`) stationary exponential and polynomial moment bounds for any `κ`-invariant
   probability measure `π` via Foster–Lyapunov `f`-regularity.
4. Countable irreducible aperiodic ergodic corollary combining unique stationary law existence,
   total-variation convergence of observable pushforwards, and stationary moment bounds.
5. Infinite-state positive witness on `ℕ` (standard lazy reflected walk) and zero-drift sharpness
   witness on `ℤ` (symmetric nearest-neighbor walk).

## Main declarations

* MGF transfer under `TauCeti.StochasticLE`:
  `ProbabilityTheory.integral_exp_mul_le_of_stochasticLE`.
* Explicit Hajek constants: `ProbabilityTheory.Kernel.hajekThetaStar`, `hajekExpBound`,
  `hajekMomentBound`, and associated positivity and ratio inequalities.
* Stationary & ergodic multi-step bounds:
  `ProbabilityTheory.Kernel.integral_exp_le_of_hajek_invariant`,
  `integral_pow_le_of_hajek_invariant`, and `hajek_ergodic_moment_of_stochasticDominance`.
* Witnesses: `ProbabilityTheory.Kernel.hajek_ergodic_moment_stdLazyKernel_reflectedNatWalk`,
  `exists_infinite_hajek_ergodic_moment_reflectedNatWalk`,
  `not_exists_invariant_symmetric_integerWalk`, and
  `exists_zero_drift_exp_step_not_invariant_integerWalk`.

## References

* Xingyu Zhou, Ness Shroff, Adam Wierman, *Asymptotically Optimal Load Balancing in Large-scale
  Heterogeneous Systems with Multiple Dispatchers*, arXiv:2002.08908 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Exponential moment transfer under stochastic dominance -/

section StochasticDominance

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Exponential moment transfer under stochastic dominance (`TauCeti.StochasticLE`).**
For a.e.-measurable observables `f : α → ℝ` under `μ` and `g : β → ℝ` under `ν` satisfying
`TauCeti.StochasticLE (μ.map f) (ν.map g)`, integrability of `exp (θ * g)` (`0 ≤ θ`) under `ν`
implies integrability of `exp (θ * f)` under `μ` and
`∫ x, exp (θ * f x) ∂μ ≤ ∫ w, exp (θ * g w) ∂ν`. -/
theorem integral_exp_mul_le_of_stochasticLE {f : α → ℝ} {μ : Measure α} {g : β → ℝ}
    {ν : Measure β} (hf_meas : AEMeasurable f μ) (hg_meas : AEMeasurable g ν)
    (hdom : TauCeti.StochasticLE (μ.map f) (ν.map g)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hg_int : Integrable (fun w ↦ Real.exp (θ * g w)) ν) :
    Integrable (fun x ↦ Real.exp (θ * f x)) μ ∧
      ∫ x, Real.exp (θ * f x) ∂μ ≤ ∫ w, Real.exp (θ * g w) ∂ν := by
  have hφ_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (θ * t)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_id).exp)
  have hφ_mono : Monotone fun t : ℝ ↦ ENNReal.ofReal (Real.exp (θ * t)) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ))
  have hlint := hdom.lintegral_le hφ_meas hφ_mono
  rw [lintegral_map' hφ_meas.aemeasurable hf_meas,
    lintegral_map' hφ_meas.aemeasurable hg_meas] at hlint
  have hg_nn : 0 ≤ᵐ[ν] fun w ↦ Real.exp (θ * g w) :=
    Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hf_nn : 0 ≤ᵐ[μ] fun x ↦ Real.exp (θ * f x) :=
    Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hg_eq : ∫⁻ w, ENNReal.ofReal (Real.exp (θ * g w)) ∂ν =
      ENNReal.ofReal (∫ w, Real.exp (θ * g w) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  have hf_int : Integrable (fun x ↦ Real.exp (θ * f x)) μ :=
    ⟨(Real.continuous_exp.measurable.comp_aemeasurable
        (hf_meas.const_mul θ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf_nn).mpr
        (lt_of_le_of_lt hlint (hg_eq ▸ ENNReal.ofReal_lt_top))⟩
  refine ⟨hf_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hg_eq] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg_nn)).mp hlint

end StochasticDominance

end ProbabilityTheory

namespace ProbabilityTheory.Kernel

/-! ### 2. Explicit kernel-independent Hajek constants -/

section HajekConstants

/-- Explicit **Hajek exponential tilt parameter**
`θ* = min (θ / 2) (η * θ ^ 2 / (8 * max D 1))`. -/
noncomputable def hajekThetaStar (η θ D : ℝ) : ℝ := min (θ / 2) (η * θ ^ 2 / (8 * max D 1))

/-- Definitional expansion of `ProbabilityTheory.Kernel.hajekThetaStar`. -/
theorem hajekThetaStar_def (η θ D : ℝ) :
    hajekThetaStar η θ D = min (θ / 2) (η * θ ^ 2 / (8 * max D 1)) := by rfl

/-- Positivity of `hajekThetaStar` whenever `0 < η` and `0 < θ`. -/
theorem hajekThetaStar_pos {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (D : ℝ) :
    0 < hajekThetaStar η θ D := by
  rw [hajekThetaStar_def, lt_min_iff]
  have hD : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  exact ⟨half_pos hθ, div_pos (mul_pos hη (sq_pos_of_pos hθ)) (mul_pos (by norm_num) hD)⟩

/-- `hajekThetaStar η θ D` never exceeds `θ / 2`. -/
theorem hajekThetaStar_le_half (η θ D : ℝ) : hajekThetaStar η θ D ≤ θ / 2 := by
  rw [hajekThetaStar_def]; exact min_le_left _ _

/-- `hajekThetaStar η θ D` never exceeds `η * θ ^ 2 / (8 * max D 1)`. -/
theorem hajekThetaStar_le_drift_ratio (η θ D : ℝ) :
    hajekThetaStar η θ D ≤ η * θ ^ 2 / (8 * max D 1) := by
  rw [hajekThetaStar_def]; exact min_le_right _ _

/-- Explicit **Hajek stationary exponential moment bound**
`(1 + 2 * max D 1 / (θ* * η)) * exp (θ* * max κ₀ 0)`. -/
noncomputable def hajekExpBound (η κ₀ θ D : ℝ) : ℝ :=
  (1 + 2 * max D 1 / (hajekThetaStar η θ D * η)) * Real.exp (hajekThetaStar η θ D * max κ₀ 0)

/-- Definitional expansion of `ProbabilityTheory.Kernel.hajekExpBound`. -/
theorem hajekExpBound_def (η κ₀ θ D : ℝ) :
    hajekExpBound η κ₀ θ D = (1 + 2 * max D 1 / (hajekThetaStar η θ D * η)) *
      Real.exp (hajekThetaStar η θ D * max κ₀ 0) := by rfl

/-- When `0 < η` and `0 < θ`, `hajekExpBound η κ₀ θ D` is at least `1`. -/
theorem one_le_hajekExpBound {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (κ₀ D : ℝ) :
    1 ≤ hajekExpBound η κ₀ θ D := by
  rw [hajekExpBound_def]
  have hθs : 0 < hajekThetaStar η θ D := hajekThetaStar_pos hη hθ D
  have hD : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  have h1 : 1 ≤ 1 + 2 * max D 1 / (hajekThetaStar η θ D * η) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hD.le) (mul_pos hθs hη).le)
  have h2 : 1 ≤ Real.exp (hajekThetaStar η θ D * max κ₀ 0) :=
    Real.one_le_exp (mul_nonneg hθs.le (le_max_right κ₀ 0))
  nlinarith

/-- Strict positivity of `hajekExpBound η κ₀ θ D` when `0 < η` and `0 < θ`. -/
theorem hajekExpBound_pos {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (κ₀ D : ℝ) :
    0 < hajekExpBound η κ₀ θ D := lt_of_lt_of_le zero_lt_one (one_le_hajekExpBound hη hθ κ₀ D)

/-- Explicit **Hajek stationary `r`-th polynomial moment bound**
`(r! / (θ*)^r) * hajekExpBound η κ₀ θ D`. -/
noncomputable def hajekMomentBound (η κ₀ θ D : ℝ) (r : ℕ) : ℝ :=
  (r.factorial : ℝ) / (hajekThetaStar η θ D) ^ r * hajekExpBound η κ₀ θ D

/-- Definitional expansion of `ProbabilityTheory.Kernel.hajekMomentBound`. -/
theorem hajekMomentBound_def (η κ₀ θ D : ℝ) (r : ℕ) :
    hajekMomentBound η κ₀ θ D r =
      (r.factorial : ℝ) / (hajekThetaStar η θ D) ^ r * hajekExpBound η κ₀ θ D := by rfl

/-- Strict positivity of `hajekMomentBound η κ₀ θ D r` when `0 < η` and `0 < θ`. -/
theorem hajekMomentBound_pos {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (κ₀ D : ℝ) (r : ℕ) :
    0 < hajekMomentBound η κ₀ θ D r := by
  rw [hajekMomentBound_def]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos r))
    (pow_pos (hajekThetaStar_pos hη hθ D) r)) (hajekExpBound_pos hη hθ κ₀ D)

/-- Nonnegativity of `hajekMomentBound η κ₀ θ D r` when `0 < η` and `0 < θ`. -/
theorem hajekMomentBound_nonneg {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (κ₀ D : ℝ) (r : ℕ) :
    0 ≤ hajekMomentBound η κ₀ θ D r := (hajekMomentBound_pos hη hθ κ₀ D r).le

end HajekConstants

/-! ### 3. Hajek multi-step stationary exponential and polynomial moment bounds -/

section HajekMoments

private lemma exp_le_one_add_add_sq_div_two_mul_exp_abs (z : ℝ) :
    Real.exp z ≤ 1 + z + z ^ 2 / 2 * Real.exp |z| := by
  rcases le_total 0 z with hz | hz
  · let F : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 * Real.exp t - Real.exp t
    have hderiv (t : ℝ) : HasDerivAt F (1 + (t - 1) * Real.exp t + t ^ 2 / 2 * Real.exp t) t := by
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hraw : HasDerivAt F
          (0 + 1 + ((2 * t ^ (2 - 1) / 2) * Real.exp t + t ^ 2 / 2 * Real.exp t) - Real.exp t) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          (ht2.mul (Real.hasDerivAt_exp t))).sub (Real.hasDerivAt_exp t)
      exact hraw.congr_deriv (by ring)
    have hmono : Monotone F := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
      fun t ↦ by
        rw [(hderiv t).deriv]
        have h1 : (1 - t) * Real.exp t ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t)] :
              1 - t ≤ Real.exp (-t)) (Real.exp_nonneg t)).trans_eq
            (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
        linarith [mul_nonneg (div_nonneg (sq_nonneg t) zero_le_two) (Real.exp_nonneg t)]
    have h0 : 0 ≤ F z := by simpa [F] using hmono hz
    dsimp only [F] at h0; rw [abs_of_nonneg hz]; linarith
  · let H : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
    have hderiv (t : ℝ) : HasDerivAt H (1 + t - Real.exp t) t := by
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hraw : HasDerivAt H (0 + 1 + (2 * t ^ (2 - 1) / 2) - Real.exp t) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ht2).sub (Real.hasDerivAt_exp t)
      exact hraw.congr_deriv (by ring)
    have hanti : Antitone H := antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt)
      fun t ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t]
    have h0 : 0 ≤ H z := by simpa [H] using hanti hz
    have hsq := le_mul_of_one_le_right (div_nonneg (sq_nonneg z) zero_le_two)
      (Real.one_le_exp (abs_nonneg z))
    dsimp only [H] at h0; linarith

private lemma exp_mul_le_one_add_mul_add_exp_abs (u : ℝ) {θ lam : ℝ} (hθ : 0 < θ)
    (hlam0 : 0 < lam) (hlam : lam ≤ θ / 2) :
    Real.exp (lam * u) ≤ 1 + lam * u + (4 * lam ^ 2 / θ ^ 2) * Real.exp (θ * |u|) := by
  have hbase := exp_le_one_add_add_sq_div_two_mul_exp_abs (lam * u)
  rw [abs_mul, abs_of_pos hlam0] at hbase
  have hw_nn : 0 ≤ θ * |u| / 2 := div_nonneg (mul_nonneg hθ.le (abs_nonneg u)) zero_le_two
  have hw : (θ * |u| / 2) ^ 2 / 2 ≤ Real.exp (θ * |u| / 2) := by
    linarith [Real.quadratic_le_exp_of_nonneg hw_nn]
  have h4nn : 0 ≤ 4 / θ ^ 2 := div_nonneg (by norm_num) (sq_nonneg θ)
  have hu2 : u ^ 2 / 2 ≤ (4 / θ ^ 2) * Real.exp (θ * |u| / 2) := by
    have : θ ≠ 0 := hθ.ne'
    calc u ^ 2 / 2 = (4 / θ ^ 2) * ((θ * |u| / 2) ^ 2 / 2) := by rw [← sq_abs u]; field_simp; ring
      _ ≤ (4 / θ ^ 2) * Real.exp (θ * |u| / 2) := mul_le_mul_of_nonneg_left hw h4nn
  have hexp_le : Real.exp (lam * |u|) ≤ Real.exp (θ * |u| / 2) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlam (abs_nonneg u)).trans_eq (by ring))
  have hprod : (lam * u) ^ 2 / 2 * Real.exp (lam * |u|) ≤
      (4 * lam ^ 2 / θ ^ 2) * Real.exp (θ * |u|) := by
    calc (lam * u) ^ 2 / 2 * Real.exp (lam * |u|)
        = lam ^ 2 * (u ^ 2 / 2) * Real.exp (lam * |u|) := by ring
      _ ≤ lam ^ 2 * ((4 / θ ^ 2) * Real.exp (θ * |u| / 2)) * Real.exp (θ * |u| / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu2 (sq_nonneg lam)) hexp_le
            (Real.exp_nonneg _) (mul_nonneg (sq_nonneg lam) (mul_nonneg h4nn (Real.exp_nonneg _)))
      _ = (4 * lam ^ 2 / θ ^ 2) * (Real.exp (θ * |u| / 2) * Real.exp (θ * |u| / 2)) := by ring
      _ = (4 * lam ^ 2 / θ ^ 2) * Real.exp (θ * |u|) := by rw [← Real.exp_add]; ring_nf
  linarith

/-- **Hajek multi-step stationary exponential moment bound.**
For a Markov kernel `κ`, `κ`-invariant probability measure `π`, step horizon `T : ℕ`, and
measurable `V : S → ℝ`, uniform `T`-step drift `≤ -η` (`0 < η`) on `{κ₀ ≤ V}` and uniform `T`-step
exponential increment moment `≤ D` at scale `θ > 0` imply `π`-integrability of
`exp (hajekThetaStar η θ D * V)` with expectation bounded by `hajekExpBound η κ₀ θ D`. -/
theorem integral_exp_le_of_hajek_invariant {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (T : ℕ) {V : S → ℝ} (hV_meas : Measurable V)
    {η κ₀ θ D : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hdrift : ∀ x, κ₀ ≤ V x → ∫ y, (V y - V x) ∂((κ ^ T) x) ≤ -η)
    (hexp : ∀ x, Integrable (fun y ↦ Real.exp (θ * |V y - V x|)) ((κ ^ T) x) ∧
      ∫ y, Real.exp (θ * |V y - V x|) ∂((κ ^ T) x) ≤ D) :
    Integrable (fun x ↦ Real.exp (hajekThetaStar η θ D * V x)) π ∧
      ∫ x, Real.exp (hajekThetaStar η θ D * V x) ∂π ≤ hajekExpBound η κ₀ θ D := by
  set K : Kernel S S := κ ^ T
  set θs : ℝ := hajekThetaStar η θ D
  have hθs_pos : 0 < θs := hajekThetaStar_pos hη hθ D
  have hθs_half : θs ≤ θ / 2 := hajekThetaStar_le_half η θ D
  have hθs_le_θ : θs ≤ θ := hθs_half.trans (by linarith)
  let U : S → ℝ := fun x ↦ Real.exp (θs * V x)
  have hU_meas : Measurable U := (hV_meas.const_mul θs).exp
  have hU_pos (x : S) : 0 < U x := Real.exp_pos _
  have hdiff_int (x : S) : Integrable (fun y ↦ V y - V x) (K x) :=
    ((hexp x).1.const_mul θ⁻¹).mono' (hV_meas.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, le_inv_mul_iff₀ hθ]
        linarith [Real.add_one_le_exp (θ * |V y - V x|)])
  have hrel_le (x y : S) : Real.exp (θs * (V y - V x)) ≤ Real.exp (θ * |V y - V x|) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_pos hθs_pos]
      exact mul_le_mul_of_nonneg_right hθs_le_θ (abs_nonneg _)))
  have hrel_int (x : S) : Integrable (fun y ↦ Real.exp (θs * (V y - V x))) (K x) :=
    (hexp x).1.mono' (((hV_meas.sub measurable_const).const_mul θs).exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hrel_le x y)
  have hU_int_step (x : S) : Integrable U (K x) :=
    ((hrel_int x).const_mul (U x)).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp [U]; rw [← Real.exp_add]; ring_nf)
  have hU_eq_step (x : S) : ∫ y, U y ∂(K x) = U x * ∫ y, Real.exp (θs * (V y - V x)) ∂(K x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun y ↦ by dsimp [U]; rw [← Real.exp_add]; ring_nf)
  set D₁ : ℝ := max D 1
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  have hα : 0 < θs * η / 2 := div_pos (mul_pos hθs_pos hη) zero_lt_two
  let f : S → ℝ := fun x ↦ (θs * η / 2) * U x
  let c₀ : ℝ := (θs * η / 2 + D₁) * Real.exp (θs * max κ₀ 0)
  have hc0 : 0 ≤ c₀ := mul_nonneg (add_nonneg hα.le hD₁_pos.le) (Real.exp_nonneg _)
  have hstep_real (x : S) : f x + ∫ y, U y ∂(K x) ≤ U x + c₀ := by
    rw [hU_eq_step x]
    by_cases hx : κ₀ ≤ V x
    · have hi1 : Integrable (fun _ : S ↦ (1 : ℝ)) (K x) := integrable_const 1
      have hi2 : Integrable (fun y ↦ θs * (V y - V x)) (K x) := (hdiff_int x).const_mul θs
      have hi12 : Integrable (fun y ↦ 1 + θs * (V y - V x)) (K x) := hi1.add hi2
      have hi3 : Integrable (fun y ↦ 4 * θs ^ 2 / θ ^ 2 * Real.exp (θ * |V y - V x|)) (K x) :=
        (hexp x).1.const_mul _
      have hi123 : Integrable
          (fun y ↦ 1 + θs * (V y - V x) + 4 * θs ^ 2 / θ ^ 2 * Real.exp (θ * |V y - V x|))
          (K x) := hi12.add hi3
      have hint_le : ∫ y, Real.exp (θs * (V y - V x)) ∂(K x) ≤ 1 - θs * η / 2 := by
        have h1 := integral_mono (hrel_int x) hi123 fun y ↦
          exp_mul_le_one_add_mul_add_exp_abs (V y - V x) hθ hθs_pos hθs_half
        rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const, integral_const_mul,
          integral_const_mul] at h1
        simp only [probReal_univ, smul_eq_mul, mul_one] at h1
        have h2 : θs * ∫ y, (V y - V x) ∂(K x) ≤ -θs * η := by
          linarith [mul_le_mul_of_nonneg_left (hdrift x hx) hθs_pos.le]
        have h3 : (4 * θs ^ 2 / θ ^ 2) * ∫ y, Real.exp (θ * |V y - V x|) ∂(K x) ≤
            (4 * θs ^ 2 / θ ^ 2) * D₁ :=
          mul_le_mul_of_nonneg_left ((hexp x).2.trans (le_max_left D 1))
            (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg θs)) (sq_nonneg θ))
        have hquad : (4 * θs ^ 2 / θ ^ 2) * D₁ ≤ θs * η / 2 := by
          have hmul : 4 * D₁ / θ ^ 2 * θs ≤ 4 * D₁ / θ ^ 2 * (η * θ ^ 2 / (8 * D₁)) :=
            mul_le_mul_of_nonneg_left (hajekThetaStar_le_drift_ratio η θ D)
              (div_nonneg (mul_nonneg (by norm_num) hD₁_pos.le) (sq_nonneg θ))
          have hsimp : 4 * D₁ / θ ^ 2 * (η * θ ^ 2 / (8 * D₁)) = η / 2 := by
            have : θ ≠ 0 := hθ.ne'; have : D₁ ≠ 0 := hD₁_pos.ne'; field_simp; ring
          calc (4 * θs ^ 2 / θ ^ 2) * D₁ = θs * (4 * D₁ / θ ^ 2 * θs) := by ring
            _ ≤ θs * (4 * D₁ / θ ^ 2 * (η * θ ^ 2 / (8 * D₁))) :=
                mul_le_mul_of_nonneg_left hmul hθs_pos.le
            _ = θs * η / 2 := by rw [hsimp]; ring
        linarith
      have hmul_U := mul_le_mul_of_nonneg_left hint_le (hU_pos x).le
      dsimp only [f]; linarith [hc0]
    · push Not at hx
      have hUx_le : U x ≤ Real.exp (θs * max κ₀ 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx.le.trans (le_max_left κ₀ 0)) hθs_pos.le)
      have hint_D : ∫ y, Real.exp (θs * (V y - V x)) ∂(K x) ≤ D₁ :=
        (integral_mono (hrel_int x) (hexp x).1 (hrel_le x)).trans
          ((hexp x).2.trans (le_max_left D 1))
      have hmul_D := mul_le_mul_of_nonneg_left hint_D (hU_pos x).le
      have hcomb : (θs * η / 2 + D₁) * U x ≤ c₀ :=
        mul_le_mul_of_nonneg_left hUx_le (add_nonneg hα.le hD₁_pos.le)
      dsimp only [f]; linarith [hU_pos x]
  have hfoster : ∫⁻ x, ENNReal.ofReal (f x) ∂π ≤ ∫⁻ _, ENNReal.ofReal c₀ ∂π := by
    refine lintegral_ofReal_le_of_foster_invariant K (hπ.pow T) (hU_meas.const_mul _) hU_meas
      fun x ↦ ?_
    have htr : K.transitionOp (fun y ↦ ENNReal.ofReal (U y)) x =
        ENNReal.ofReal (∫ y, U y ∂(K x)) := by
      rw [transitionOp_apply]
      exact (ofReal_integral_eq_lintegral_ofReal (hU_int_step x)
        (Filter.Eventually.of_forall fun y ↦ (hU_pos y).le)).symm
    rw [htr, ← ENNReal.ofReal_add (mul_nonneg hα.le (hU_pos x).le)
      (integral_nonneg fun y ↦ (hU_pos y).le), ← ENNReal.ofReal_add (hU_pos x).le hc0]
    exact ENNReal.ofReal_le_ofReal (hstep_real x)
  rw [MeasureTheory.lintegral_const, measure_univ, mul_one] at hfoster
  have hpull : ∫⁻ x, ENNReal.ofReal (f x) ∂π =
      ENNReal.ofReal (θs * η / 2) * ∫⁻ x, ENNReal.ofReal (U x) ∂π := by
    simp_rw [f, ENNReal.ofReal_mul hα.le]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hU_meas)
  have hc_eq : c₀ = (θs * η / 2) * hajekExpBound η κ₀ θ D := by
    rw [hajekExpBound_def]
    change (θs * η / 2 + D₁) * Real.exp (θs * max κ₀ 0) =
      (θs * η / 2) * ((1 + 2 * D₁ / (θs * η)) * Real.exp (θs * max κ₀ 0))
    have : θs ≠ 0 := hθs_pos.ne'; have : η ≠ 0 := hη.ne'; field_simp
  rw [hpull, hc_eq, ENNReal.ofReal_mul hα.le] at hfoster
  have hU_lint : ∫⁻ x, ENNReal.ofReal (U x) ∂π ≤ ENNReal.ofReal (hajekExpBound η κ₀ θ D) :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top).mp hfoster
  have hU_nn : 0 ≤ᵐ[π] U := Filter.Eventually.of_forall fun x ↦ (hU_pos x).le
  have hU_int_π : Integrable U π :=
    ⟨hU_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hU_nn).mpr (lt_of_le_of_lt hU_lint ENNReal.ofReal_lt_top)⟩
  refine ⟨hU_int_π, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hU_int_π hU_nn] at hU_lint
  exact (ENNReal.ofReal_le_ofReal_iff (hajekExpBound_pos hη hθ κ₀ D).le).mp hU_lint

/-- **Hajek multi-step stationary polynomial moment bound.**
Under the hypotheses of `integral_exp_le_of_hajek_invariant` for nonnegative `V : S → ℝ`, every
moment `V ^ r` (`r : ℕ`) is `π`-integrable with `∫ x, V x ^ r ∂π ≤ hajekMomentBound η κ₀ θ D r`. -/
theorem integral_pow_le_of_hajek_invariant {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (T : ℕ) {V : S → ℝ} (hV_meas : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {η κ₀ θ D : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hdrift : ∀ x, κ₀ ≤ V x → ∫ y, (V y - V x) ∂((κ ^ T) x) ≤ -η)
    (hexp : ∀ x, Integrable (fun y ↦ Real.exp (θ * |V y - V x|)) ((κ ^ T) x) ∧
      ∫ y, Real.exp (θ * |V y - V x|) ∂((κ ^ T) x) ≤ D) (r : ℕ) :
    Integrable (fun x ↦ V x ^ r) π ∧ ∫ x, V x ^ r ∂π ≤ hajekMomentBound η κ₀ θ D r := by
  obtain ⟨hU_int, hU_le⟩ := integral_exp_le_of_hajek_invariant κ hπ T hV_meas hη hθ hdrift hexp
  set θs : ℝ := hajekThetaStar η θ D
  have hθs_pos : 0 < θs := hajekThetaStar_pos hη hθ D
  have hrfac : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hθr : 0 < θs ^ r := pow_pos hθs_pos r
  have hpt (x : S) : V x ^ r ≤ ((r.factorial : ℝ) / θs ^ r) * Real.exp (θs * V x) := by
    have hfac := Real.pow_div_factorial_le_exp (θs * V x) (mul_nonneg hθs_pos.le (hV0 x)) r
    rw [mul_pow, div_le_iff₀ hrfac] at hfac; rw [div_mul_eq_mul_div, le_div_iff₀ hθr]; linarith
  have hVr_int : Integrable (fun x ↦ V x ^ r) π :=
    (hU_int.const_mul ((r.factorial : ℝ) / θs ^ r)).mono'
      (hV_meas.pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hV0 x) r)]; exact hpt x)
  refine ⟨hVr_int, ?_⟩
  calc ∫ x, V x ^ r ∂π
      ≤ ∫ x, ((r.factorial : ℝ) / θs ^ r) * Real.exp (θs * V x) ∂π :=
        integral_mono hVr_int (hU_int.const_mul _) hpt
    _ = ((r.factorial : ℝ) / θs ^ r) * ∫ x, Real.exp (θs * V x) ∂π := integral_const_mul _ _
    _ ≤ ((r.factorial : ℝ) / θs ^ r) * hajekExpBound η κ₀ θ D :=
        mul_le_mul_of_nonneg_left hU_le (div_pos hrfac hθr).le
    _ = hajekMomentBound η κ₀ θ D r := (hajekMomentBound_def η κ₀ θ D r).symm

/-- **Hajek ergodic total-variation and stationary moment theorem under stochastic dominance.**
For an irreducible, aperiodic Markov kernel `κ` on a countable measurable-singleton space `S` with
a positive-recurrent state, uniform `T`-step negative drift `≤ -η` (`0 < η`) on `{κ₀ ≤ V}` and
`T`-step increment stochastic dominance (`TauCeti.StochasticLE`) by a light-tailed random variable
`W` (`D = ∫ exp (θ * W) ∂P_W`) yield a unique stationary probability measure `π`, total-variation
convergence of observable laws `(((κ ^ t) ∘ₘ ν).map V)` to `π.map V`, and explicit exponential and
polynomial moment bounds. -/
theorem hajek_ergodic_moment_of_stochasticDominance {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (hap : κ.IsAperiodic)
    (hpos : ∃ x₀ : S, κ.IsPositiveRecurrent x₀) {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (T : ℕ) {η : ℝ} (hη : 0 < η) (κ₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P_W : Measure Ω) [IsProbabilityMeasure P_W]
    {W : Ω → ℝ} (hW_meas : AEMeasurable W P_W)
    {θ : ℝ} (hθ : 0 < θ) (hW_int : Integrable (fun ω ↦ Real.exp (θ * W ω)) P_W)
    (hdrift : ∀ x, κ₀ ≤ V x → ∫ y, (V y - V x) ∂((κ ^ T) x) ≤ -η)
    (hdom : ∀ x, TauCeti.StochasticLE (((κ ^ T) x).map (fun y ↦ |V y - V x|)) (P_W.map W)) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (∀ (ν : Measure S) [IsProbabilityMeasure ν],
        Tendsto (fun t : ℕ ↦ tvDist (((κ ^ t) ∘ₘ ν).map V) (π.map V)) atTop (𝓝 0)) ∧
      (Integrable
          (fun x ↦ Real.exp (hajekThetaStar η θ (∫ ω, Real.exp (θ * W ω) ∂P_W) * V x)) π ∧
        ∫ x, Real.exp (hajekThetaStar η θ (∫ ω, Real.exp (θ * W ω) ∂P_W) * V x) ∂π ≤
          hajekExpBound η κ₀ θ (∫ ω, Real.exp (θ * W ω) ∂P_W)) ∧
      (∀ r : ℕ, Integrable (fun x ↦ V x ^ r) π ∧
        ∫ x, V x ^ r ∂π ≤ hajekMomentBound η κ₀ θ (∫ ω, Real.exp (θ * W ω) ∂P_W) r) := by
  obtain ⟨x₀, hx₀⟩ := hpos
  let π : Measure S := (κ.meanReturnTime x₀)⁻¹ • κ.cycleOccupation x₀
  have hπ_prob : IsProbabilityMeasure π :=
    hx₀.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
  have hπ_inv : κ.Invariant π := hx₀.invariant_inv_meanReturnTime_smul_cycleOccupation
  have hexp_step (x : S) :
      Integrable (fun y ↦ Real.exp (θ * |V y - V x|)) ((κ ^ T) x) ∧
        ∫ y, Real.exp (θ * |V y - V x|) ∂((κ ^ T) x) ≤ ∫ ω, Real.exp (θ * W ω) ∂P_W :=
    integral_exp_mul_le_of_stochasticLE Measurable.of_discrete.aemeasurable hW_meas
      (hdom x) hθ.le hW_int
  refine ⟨π, hπ_prob, hπ_inv,
    fun π' hprob' hinv' ↦ by
      have := hprob'
      exact hinv'.eq_inv_meanReturnTime_smul_cycleOccupation x₀,
    fun ν _ ↦ squeeze_zero (fun _ ↦ tvDist_nonneg)
      (fun t ↦ tvDist_map_le ((κ ^ t) ∘ₘ ν) π Measurable.of_discrete)
      (hπ_inv.tendsto_tvDist_pow_comp hap ν),
    integral_exp_le_of_hajek_invariant κ hπ_inv T Measurable.of_discrete hη hθ hdrift hexp_step,
    integral_pow_le_of_hajek_invariant κ hπ_inv T Measurable.of_discrete hV0 hη hθ hdrift hexp_step⟩

end HajekMoments

/-! ### 4. Infinite-state positive witness and zero-drift sharpness witness -/

section Witnesses

private lemma integrable_and_integral_two_dirac {α : Type*} [MeasurableSpace α]
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (x y : α) {g : α → ℝ} (hg : Measurable g) :
    Integrable g (a • Measure.dirac x + b • Measure.dirac y) ∧
      ∫ z, g z ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * g x + b.toReal * g y := by
  have h1 : Integrable g (a • Measure.dirac x) :=
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure ha
  have h2 : Integrable g (b • Measure.dirac y) :=
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure hb
  refine ⟨h1.add_measure h2, ?_⟩
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' g x hg.stronglyMeasurable, integral_dirac' g y hg.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]

/-- **Infinite-state ergodic and exponential-moment witness on `ℕ`.**
For `0 < p < 1 / 2`, `(reflectedNatWalk p).stdLazyKernel` on `ℕ` with unbounded `V n = (n : ℝ)`
satisfies `hajek_ergodic_moment_of_stochasticDominance` at `T = 1`, `η = (1 - 2 * p) / 2`,
`κ₀ = 1`, `θ = 1`, and constant dominating step `W = 1` (`D = exp 1`). -/
theorem hajek_ergodic_moment_stdLazyKernel_reflectedNatWalk (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp_half : (p : ℝ) < 1 / 2) :
    let K : Kernel ℕ ℕ := (reflectedNatWalk p).stdLazyKernel
    let η : ℝ := (1 - 2 * (p : ℝ)) / 2
    ∃ π : Measure ℕ, IsProbabilityMeasure π ∧ K.Invariant π ∧
      (∀ π' : Measure ℕ, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      (∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
        Tendsto (fun t : ℕ ↦ tvDist (((K ^ t) ∘ₘ ν).map (fun n : ℕ ↦ (n : ℝ)))
          (π.map (fun n : ℕ ↦ (n : ℝ)))) atTop (𝓝 0)) ∧
      (Integrable (fun n : ℕ ↦ Real.exp (hajekThetaStar η 1 (Real.exp 1) * (n : ℝ))) π ∧
        ∫ n : ℕ, Real.exp (hajekThetaStar η 1 (Real.exp 1) * (n : ℝ)) ∂π ≤
          hajekExpBound η 1 1 (Real.exp 1)) ∧
      (∀ r : ℕ, Integrable (fun n : ℕ ↦ (n : ℝ) ^ r) π ∧
        ∫ n : ℕ, (n : ℝ) ^ r ∂π ≤ hajekMomentBound η 1 1 (Real.exp 1) r) := by
  dsimp only
  set K : Kernel ℕ ℕ := (reflectedNatWalk p).stdLazyKernel
  set η : ℝ := (1 - 2 * (p : ℝ)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hirr_base : (reflectedNatWalk p).IsIrreducible Measure.count :=
    isIrreducible_reflectedNatWalk p hp0 (by linarith)
  have hap : K.IsAperiodic := isAperiodic_stdLazyKernel (reflectedNatWalk p)
  obtain ⟨_, ⟨π₀, ⟨hπ₀_prob, hπ₀_inv⟩, _⟩, _⟩ :=
    isPositiveRecurrent_reflectedNatWalk_of_foster p hp0 hp_half
  have hpos : ∃ x₀ : ℕ, K.IsPositiveRecurrent x₀ := by
    have : IsProbabilityMeasure π₀ := hπ₀_prob
    exact ⟨0, hπ₀_inv.stdLazyKernel.isPositiveRecurrent 0⟩
  have hdrift : ∀ n : ℕ, 1 ≤ (n : ℝ) → ∫ y : ℕ, ((y : ℝ) - (n : ℝ)) ∂((K ^ 1) n) ≤ -η := by
    intro n hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_one]
    let g : ℕ → ℝ := fun y ↦ (y : ℝ) - ((m + 1 : ℕ) : ℝ)
    obtain ⟨hstep_int, hrefl_eq⟩ := integrable_and_integral_two_dirac ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (m + 2) m (g := g) Measurable.of_discrete
    rw [← reflectedNatWalk_succ p m] at hstep_int hrefl_eq
    have hlazy := markovStepOp_stdLazyKernel (reflectedNatWalk p) Measurable.of_discrete hstep_int
    rw [markovStepOp_apply, markovStepOp_apply] at hlazy
    change ∫ y, g y ∂(K (m + 1)) ≤ -η
    rw [hlazy, hrefl_eq, ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal
        (sub_nonneg.mpr p.property.2)]
    dsimp only [g, η]; push_cast; linarith
  have hdom : ∀ n : ℕ, TauCeti.StochasticLE
      (((K ^ 1) n).map (fun y : ℕ ↦ |(y : ℝ) - (n : ℝ)|))
      ((Measure.dirac ()).map (fun _ : Unit ↦ (1 : ℝ))) := fun n ↦ by
    have hconst : ((K ^ 1) n).map (fun _ : ℕ ↦ (1 : ℝ)) =
        (Measure.dirac ()).map (fun _ : Unit ↦ (1 : ℝ)) := by
      rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    rw [← hconst]
    refine TauCeti.stochasticLE_map_of_ae_le Measurable.of_discrete.aemeasurable
      aemeasurable_const ?_
    rw [pow_one, ae_iff]
    have hdz {k : ℕ} (hk : |(k : ℝ) - (n : ℝ)| ≤ 1) :
        Measure.dirac k {a : ℕ | ¬ |(a : ℝ) - (n : ℝ)| ≤ 1} = 0 := by
      rw [Measure.dirac_apply' k MeasurableSet.of_discrete]
      exact Set.indicator_of_notMem (by simp [hk]) _
    cases n with
    | zero =>
      rw [show K 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 by
        simp [K, stdLazyKernel_apply]]
      have h00 : |((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| ≤ 1 := by norm_num
      have h10 : |((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| ≤ 1 := by norm_num
      simp only [add_apply, smul_apply, smul_eq_mul, hdz h00, hdz h10, mul_zero, add_zero]
    | succ m =>
      rw [show K (m + 1) = (1 / 2 : ℝ≥0∞) • Measure.dirac (m + 1) +
          (1 / 2 : ℝ≥0∞) • (ENNReal.ofReal (p : ℝ) • Measure.dirac (m + 2) +
            ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac m) by
        simp [K, stdLazyKernel_apply, reflectedNatWalk_succ]]
      have hm1 : |((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)| ≤ 1 := by norm_num
      have hm2 : |((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)| ≤ 1 := by
        push_cast; rw [show (m : ℝ) + 2 - (m + 1) = 1 by ring]; norm_num
      have hm0 : |(m : ℝ) - ((m + 1 : ℕ) : ℝ)| ≤ 1 := by
        push_cast; rw [show (m : ℝ) - (m + 1) = -1 by ring]; norm_num
      simp only [add_apply, smul_apply, smul_eq_mul, hdz hm1, hdz hm2, hdz hm0, mul_zero, add_zero]
  have hD_eq : (∫ _ : Unit, Real.exp (1 * (1 : ℝ)) ∂Measure.dirac ()) = Real.exp 1 := by simp
  simpa only [hD_eq] using hajek_ergodic_moment_of_stochasticDominance K hap hpos
    (fun n : ℕ ↦ Nat.cast_nonneg n) 1 hη 1 (Measure.dirac ()) aemeasurable_const
    zero_lt_one (integrable_const _) hdrift hdom

/-- **Concrete `[Nontrivial]` infinite-state positive witness (`p = 1 / 3`).** -/
theorem exists_infinite_hajek_ergodic_moment_reflectedNatWalk :
    Nontrivial ℕ ∧ Infinite ℕ ∧
      ∃ π : Measure ℕ, IsProbabilityMeasure π ∧
        ((reflectedNatWalk ⟨1 / 3, by constructor <;> norm_num⟩).stdLazyKernel).Invariant π ∧
        (Integrable (fun n : ℕ ↦ Real.exp
          (hajekThetaStar (1 / 6) 1 (Real.exp 1) * (n : ℝ))) π ∧
          ∫ n : ℕ, Real.exp (hajekThetaStar (1 / 6) 1 (Real.exp 1) * (n : ℝ)) ∂π ≤
            hajekExpBound (1 / 6) 1 1 (Real.exp 1)) ∧
        ∀ r : ℕ, Integrable (fun n : ℕ ↦ (n : ℝ) ^ r) π ∧
          ∫ n : ℕ, (n : ℝ) ^ r ∂π ≤ hajekMomentBound (1 / 6) 1 1 (Real.exp 1) r := by
  let p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  obtain ⟨π, hprob, hinv, _, _, hexp, hmom⟩ :=
    hajek_ergodic_moment_stdLazyKernel_reflectedNatWalk p (by norm_num [p]) (by norm_num [p])
  have hη : (1 - 2 * (p : ℝ)) / 2 = 1 / 6 := by norm_num [p]
  rw [hη] at hexp hmom
  exact ⟨inferInstance, inferInstance, π, hprob, hinv, hexp, hmom⟩

/-- **Sharpness witness (`0 < η` cannot be weakened to `η = 0`):** the symmetric nearest-neighbor
walk `integerWalk (1 / 2)` on `ℤ` admits no invariant probability measure. -/
theorem not_exists_invariant_symmetric_integerWalk :
    ¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧
      (integerWalk ⟨1 / 2, by constructor <;> norm_num⟩).Invariant π := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hirr : (integerWalk p).IsIrreducible Measure.count :=
    (integerWalk_isIrreducible_iff p).2 ⟨by norm_num [p], by norm_num [p]⟩
  rintro ⟨π, hprob, hinv⟩
  have : IsProbabilityMeasure π := hprob
  exact integerWalk_not_isPositiveRecurrent p 0 (hinv.isPositiveRecurrent 0)

/-- **Full zero-drift sharpness witness on `ℤ`:** `integerWalk (1 / 2)` with `V k = |(k : ℝ)|`
has bounded exponential step moments (`∫ y, exp |V y - V k| ≤ exp 1`) and zero drift outside `{0}`
(`∫ y, (V y - V k) ≤ 0` for `1 ≤ V k`), yet admits no invariant probability measure. -/
theorem exists_zero_drift_exp_step_not_invariant_integerWalk :
    let κ : Kernel ℤ ℤ := integerWalk ⟨1 / 2, by constructor <;> norm_num⟩
    let V : ℤ → ℝ := fun k ↦ |(k : ℝ)|
    (∀ k : ℤ, 1 ≤ V k → ∫ y : ℤ, (V y - V k) ∂((κ ^ 1) k) ≤ 0) ∧
      (∀ k : ℤ, Integrable (fun y : ℤ ↦ Real.exp (1 * |V y - V k|)) ((κ ^ 1) k) ∧
        ∫ y : ℤ, Real.exp (1 * |V y - V k|) ∂((κ ^ 1) k) ≤ Real.exp 1) ∧
      ¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧ κ.Invariant π := by
  dsimp only
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let V : ℤ → ℝ := fun k ↦ |(k : ℝ)|
  have hint_eval (k : ℤ) (g : ℤ → ℝ) : Integrable g ((integerWalk p ^ 1) k) ∧
      ∫ y, g y ∂((integerWalk p ^ 1) k) = (1 / 2) * g (k + 1) + (1 / 2) * g (k - 1) := by
    have hmeas : ((integerWalk p ^ 1) k) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (k + 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (k - 1) := by
      rw [pow_one, integerWalk_apply, bernoulliMeasure_def, ENNReal.smul_def, ENNReal.smul_def]
      have hq (q : unitInterval) (hq : (q : ℝ) = 1 / 2) :
          (unitInterval.toNNReal q : ℝ≥0∞) = 1 / 2 :=
        (congrArg ENNReal.ofNNReal (show unitInterval.toNNReal q = (1 / 2 : NNReal) from
          NNReal.eq (by simpa using hq))).trans (by simp)
      simp only [hq p rfl, hq (unitInterval.symm p) (by norm_num [p])]
    rw [hmeas]
    obtain ⟨hi, heq⟩ := integrable_and_integral_two_dirac (a := (1 / 2 : ℝ≥0∞))
      (b := (1 / 2 : ℝ≥0∞)) (by norm_num) (by norm_num) (k + 1) (k - 1) (g := g)
      Measurable.of_discrete
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    exact ⟨hi, heq.trans (by rw [hhalf])⟩
  refine ⟨?_, ?_, not_exists_invariant_symmetric_integerWalk⟩
  · intro k hk
    rw [(hint_eval k (fun y ↦ V y - V k)).2]
    have hk_ne : k ≠ 0 := by rintro rfl; norm_num [V] at hk
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · have h1 : V (k + 1) = -(k : ℝ) - 1 := by
        dsimp [V]; push_cast; rw [abs_of_nonpos (by exact_mod_cast (by omega : k + 1 ≤ 0))]; ring
      have h2 : V (k - 1) = -(k : ℝ) + 1 := by
        dsimp [V]; push_cast; rw [abs_of_nonpos (by exact_mod_cast (by omega : k - 1 ≤ 0))]; ring
      have h0 : V k = -(k : ℝ) := abs_of_nonpos (by exact_mod_cast (by omega : k ≤ 0))
      rw [h1, h2, h0]; linarith
    · have h1 : V (k + 1) = (k : ℝ) + 1 := by
        dsimp [V]; push_cast; exact abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k + 1))
      have h2 : V (k - 1) = (k : ℝ) - 1 := by
        dsimp [V]; push_cast; exact abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k - 1))
      have h0 : V k = (k : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k))
      rw [h1, h2, h0]; linarith
  · intro k
    obtain ⟨hint, heq⟩ := hint_eval k (fun y ↦ Real.exp (1 * |V y - V k|))
    refine ⟨hint, ?_⟩; rw [heq]
    have hb1 : |V (k + 1) - V k| ≤ 1 :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by push_cast; norm_num)
    have hb2 : |V (k - 1) - V k| ≤ 1 :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by push_cast; norm_num)
    linarith [Real.exp_le_exp.mpr (by linarith : 1 * |V (k + 1) - V k| ≤ 1),
      Real.exp_le_exp.mpr (by linarith : 1 * |V (k - 1) - V k| ≤ 1)]

end Witnesses

end ProbabilityTheory.Kernel
