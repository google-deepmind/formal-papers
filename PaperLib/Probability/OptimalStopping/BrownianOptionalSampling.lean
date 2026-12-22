module

public import PaperLib.Probability.OptimalStopping.DayanikKaratzas
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale

import PaperLib.Probability.Control.FiniteFuelSingular
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.TimeIntegral

/-!
# Brownian Martingales, Quadratic Running-Cost IBP, and Continuous-Time Optional Sampling

Probabilistic foundation connecting `PaperLib.Probability.OptimalStopping.DayanikKaratzas`
fundamental solutions (`brownianPhi`, `brownianPsi`) and the quadratic running-cost potential
`quadraticRunningCostPotential` to a filtered pre-Brownian motion
`TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P` with continuous sample paths on `[0, ∞)`,
together with continuous-time optional sampling on raw filtrations via dyadic ceiling
approximations.

## Main declarations

All declarations live in `ProbabilityTheory` (zero proxy structs, zero stochastic integrals):

* **Discounted exponential martingales and negation symmetry**:
  `isFilteredPreBrownianReal_neg`,
  `discountedBrownianPsi_eq_mul_exponentialMartingale`,
  `discountedBrownianPhi_eq_mul_exponentialMartingale`,
  `martingale_discountedBrownianPsi`, `martingale_discountedBrownianPhi`.
* **Quadratic running-cost integration-by-parts martingale and local domination**:
  `quadraticPotentialMartingale`, `quadraticPotentialMartingale_def`,
  `quadraticPotentialMartingale_zero`, `quadraticPotentialMartingale_nonneg`,
  `continuous_quadraticPotentialMartingale`,
  `integrable_add_sq_of_isFilteredPreBrownianReal`,
  `setIntegral_add_sq_of_isFilteredPreBrownianReal`,
  `martingale_quadraticPotentialMartingale`,
  `exists_integrable_bound_exponentialMartingale`,
  `exists_integrable_bound_quadraticPotentialMartingale`.
* **Continuous-time optional sampling (unconditional and on stopping-time events)**:
  `stoppedValueReal`, `stoppedValueReal_def`, `stoppedValueReal_coe`, `stoppedValueReal_top`,
  `stoppedValueReal_eq_stoppedValue_of_ne_top`,
  `integral_stoppedValue_min_eq_of_dominated`, `integral_stoppedValueReal_eq_of_dominated`,
  `setIntegral_stoppedValue_min_eq_of_le_of_dominated`,
  `setIntegral_stoppedValueReal_eq_of_le_of_dominated`.
* **Non-vacuity witnesses**:
  `quadraticPotentialMartingale_zero_process_witness`, `stoppedValueReal_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Discounted Fundamental-Solution Martingales and Negation Symmetry -/

section ExponentialMartingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Negation symmetry for a filtered pre-Brownian motion: `-W` is also an
`IsFilteredPreBrownianReal` on the same filtration `ℱ`. -/
theorem isFilteredPreBrownianReal_neg (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ -W t ω) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.neg
  adapted t := (hW.adapted t).neg
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    have heq : (fun ω ↦ -W t ω) - (fun ω ↦ -W s ω) = (fun r : ℝ ↦ -r) ∘ (W t - W s) := by
      ext ω; simp [sub_eq_add_neg, add_comm]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_neg.comap_le

/-- Pointwise identity linking `e^{-α t} ψ_α(x + W_t)` to `exponentialMartingale (√(2α)) W`. -/
theorem discountedBrownianPsi_eq_mul_exponentialMartingale {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω) =
      brownianPsi α x * exponentialMartingale (Real.sqrt (2 * α)) W t ω := by
  rw [brownianPsi_def, brownianPsi_def, exponentialMartingale_def, ← Real.exp_add, ← Real.exp_add,
    Real.sq_sqrt (by linarith : 0 ≤ 2 * α)]
  congr 1; ring

/-- Pointwise identity linking `e^{-α t} φ_α(x + W_t)` to `exponentialMartingale (-√(2α)) W`. -/
theorem discountedBrownianPhi_eq_mul_exponentialMartingale {α : ℝ} (hα : 0 ≤ α) (x : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω) =
      brownianPhi α x * exponentialMartingale (-Real.sqrt (2 * α)) W t ω := by
  rw [brownianPhi_def, brownianPhi_def, exponentialMartingale_def, ← Real.exp_add, ← Real.exp_add,
    neg_sq, Real.sq_sqrt (by linarith : 0 ≤ 2 * α)]
  congr 1; ring

/-- The discounted fundamental solution `e^{-α t} ψ_α(x + W_t)` is a martingale for `0 ≤ α`. -/
theorem martingale_discountedBrownianPsi (hW : IsFilteredPreBrownianReal ℱ W P)
    {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)) ℱ P := by
  have heq : (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)) =
      fun (t : ℝ≥0) ω ↦ brownianPsi α x • exponentialMartingale (Real.sqrt (2 * α)) W t ω := by
    ext t ω
    simpa only [smul_eq_mul] using
      discountedBrownianPsi_eq_mul_exponentialMartingale hα x W t ω
  rw [heq]
  exact (hW.martingale_exponentialMartingale (Real.sqrt (2 * α))).smul (brownianPsi α x)

/-- The discounted fundamental solution `e^{-α t} φ_α(x + W_t)` is a martingale for `0 ≤ α`. -/
theorem martingale_discountedBrownianPhi (hW : IsFilteredPreBrownianReal ℱ W P)
    {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) ℱ P := by
  have heq : (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) =
      fun (t : ℝ≥0) ω ↦ brownianPhi α x • exponentialMartingale (-Real.sqrt (2 * α)) W t ω := by
    ext t ω
    simpa only [smul_eq_mul] using
      discountedBrownianPhi_eq_mul_exponentialMartingale hα x W t ω
  rw [heq]
  exact (hW.martingale_exponentialMartingale (-Real.sqrt (2 * α))).smul (brownianPhi α x)

end ExponentialMartingales

/-! ### 2. Quadratic Running-Cost Integration-by-Parts Martingale and Local Domination -/

section QuadraticPotentialMartingale

variable {Ω : Type*}

/-- Integration-by-parts quadratic potential process
`N_t(ω) = e^{-α t} u(x + W_t(ω)) + ∫_{(0, t]} e^{-α s} λ (x + W_s(ω))² ds`,
where `u = quadraticRunningCostPotential α lam`. -/
def quadraticPotentialMartingale (α lam x : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω) +
    ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2

/-- Definitional unfolding of `quadraticPotentialMartingale`. -/
lemma quadraticPotentialMartingale_def (α lam x : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    quadraticPotentialMartingale α lam x W t ω =
      Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω) +
        ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2 := rfl

@[simp]
theorem quadraticPotentialMartingale_zero (α lam x : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    quadraticPotentialMartingale α lam x W 0 ω =
      quadraticRunningCostPotential α lam (x + W 0 ω) := by
  simp [quadraticPotentialMartingale_def]

/-- Nonnegativity of `quadraticPotentialMartingale` for `0 < α` and `0 ≤ lam`. -/
theorem quadraticPotentialMartingale_nonneg {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (x : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ quadraticPotentialMartingale α lam x W t ω := by
  rw [quadraticPotentialMartingale_def, quadraticRunningCostPotential_def]
  have h1 : 0 ≤ Real.exp (-α * (t : ℝ)) * (lam / α ^ 2 + lam / α * (x + W t ω) ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (div_nonneg hlam (sq_nonneg α))
      (mul_nonneg (div_nonneg hlam hα.le) (sq_nonneg _)))
  have h2 : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
      Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam) (sq_nonneg _)
  linarith

/-- Sample-path continuity of `quadraticPotentialMartingale` from path continuity of `W`. -/
theorem continuous_quadraticPotentialMartingale (α lam x : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    Continuous (fun t ↦ quadraticPotentialMartingale α lam x W t ω) := by
  have h1 : Continuous (fun t : ℝ≥0 ↦
      Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω)) := by
    simp_rw [quadraticRunningCostPotential_def]
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_const.add (continuous_const.mul ((continuous_const.add hcont).pow 2)))
  let f : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2
  have hf_cont : Continuous f :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
      ((continuous_const.add (hcont.comp continuous_real_toNNReal)).pow 2)
  have h2 : Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s) := by
    have heq : (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s) =
        fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s :=
      funext fun t ↦ (intervalIntegral.integral_of_le t.coe_nonneg).symm
    rw [heq]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  exact h1.add h2

/-- 1D FTC identity underlying the quadratic potential martingale property:
`e^{-α t} (λ/α² + λ/α (z² + t - s)) + ∫_{s}^{t} e^{-α u} λ (z² + u - s) du = e^{-α s} u(z)`. -/
private lemma ftc_quadratic_running_cost {α : ℝ} (hα : 0 < α) (lam z s t : ℝ) (hst : s ≤ t) :
    Real.exp (-α * t) * (lam / α ^ 2 + lam / α * (z ^ 2 + (t - s))) +
        ∫ u in Set.Ioc s t, Real.exp (-α * u) * lam * (z ^ 2 + (u - s)) =
      Real.exp (-α * s) * quadraticRunningCostPotential α lam z := by
  let F : ℝ → ℝ := fun u ↦ Real.exp (-α * u) * (lam / α ^ 2 + lam / α * (z ^ 2 + (u - s)))
  have hF_deriv : ∀ u, HasDerivAt F (-(Real.exp (-α * u) * lam * (z ^ 2 + (u - s)))) u := by
    intro u
    have hα_ne : α ≠ 0 := hα.ne'
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (-α * v)) (-α * Real.exp (-α * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-α)).exp
    have h2 : HasDerivAt (fun v : ℝ ↦ lam / α ^ 2 + lam / α * (z ^ 2 + (v - s))) (lam / α) u := by
      have hd := (((hasDerivAt_id u).sub_const s).const_add (z ^ 2)).const_mul (lam / α)
        |>.const_add (lam / α ^ 2)
      simpa only [id_eq, mul_one] using hd
    convert h1.mul h2 using 1
    field_simp [hα_ne]; ring
  have hint : IntervalIntegrable (fun u ↦ -(Real.exp (-α * u) * lam * (z ^ 2 + (u - s))))
      volume s t := by
    refine Continuous.intervalIntegrable ?_ s t
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).mul (continuous_const.add (continuous_id.sub continuous_const))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u) hint
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hst] at hftc
  simp only [F, sub_self, add_zero] at hftc
  rw [quadraticRunningCostPotential_def]
  linarith

/-- Square integrability of the shifted Brownian position `x + W_t`. -/
theorem integrable_add_sq_of_isFilteredPreBrownianReal {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (x : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (x + W t ω) ^ 2) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ W t ω ^ 2) P := (hW.memLp_eval t (p := 2) (by simp)).integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * x * W t ω) P := (hW.integrable_eval t).const_mul (2 * x)
  have heq : (fun ω ↦ (x + W t ω) ^ 2) = fun ω ↦ x ^ 2 + 2 * x * W t ω + W t ω ^ 2 := by
    ext ω; ring
  rw [heq]
  exact ((integrable_const (x ^ 2)).add h2).add h1

private lemma condExp_shift_sq {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (x : ℝ) {s u : ℝ≥0} (hsu : s ≤ u) :
    P[fun ω ↦ (x + W u ω) ^ 2 | ℱ s] =ᵐ[P] fun ω ↦ (x + W s ω) ^ 2 + ((u : ℝ) - s) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_int : Integrable (W u) P := hW.integrable_eval u
  have hWsq_int : Integrable (fun ω ↦ W u ω ^ 2) P :=
    (hW.memLp_eval u (p := 2) (by simp)).integrable_sq
  have heq : (fun ω ↦ (x + W u ω) ^ 2) = fun ω ↦ x ^ 2 + (2 * x) * W u ω + W u ω ^ 2 := by
    ext ω; ring
  rw [heq]
  have hlin1 := condExp_add (m := ℱ s) (μ := P)
    ((integrable_const (x ^ 2)).add (hW_int.const_mul (2 * x))) hWsq_int
  have hlin2 := condExp_add (m := ℱ s) (μ := P)
    (integrable_const (x ^ 2)) (hW_int.const_mul (2 * x))
  have hsmul := condExp_smul (μ := P) (2 * x) (W u) (ℱ s)
  have hM := hW.martingale.condExp_ae_eq hsu
  have hsq := hW.condExp_sq hsu
  simp only [Pi.add_def, Pi.smul_def, smul_eq_mul] at hlin1 hlin2 hsmul
  filter_upwards [hlin1, hlin2, hsmul, hM, hsq] with ω h1 h2 h3 h4 h5
  rw [h1, h2, condExp_const (ℱ.le s), h3, h4, h5]
  ring

/-- Conditional second-moment increment on any `ℱ s`-measurable event `A` for `s ≤ u`:
`∫_A (x + W_u)² dP = ∫_A ((x + W_s)² + (u - s)) dP`. -/
theorem setIntegral_add_sq_of_isFilteredPreBrownianReal {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (x : ℝ) {s u : ℝ≥0} (hsu : s ≤ u)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (x + W u ω) ^ 2 ∂P = ∫ ω in A, ((x + W s ω) ^ 2 + ((u : ℝ) - s)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  calc ∫ ω in A, (x + W u ω) ^ 2 ∂P
      = ∫ ω in A, P[fun ω' ↦ (x + W u ω') ^ 2 | ℱ s] ω ∂P :=
        (setIntegral_condExp (ℱ.le s) (integrable_add_sq_of_isFilteredPreBrownianReal hW x u)
          hA).symm
    _ = ∫ ω in A, ((x + W s ω) ^ 2 + ((u : ℝ) - s)) ∂P :=
        setIntegral_congr_ae (ℱ.le s A hA) ((condExp_shift_sq hW x hsu).mono fun _ h _ ↦ h)

/-- Helper: joint integrability of `(u, ω) ↦ e^{-α u} * λ * (x + W_u(ω))²` on `(Ioc s t) × Ω`. -/
private lemma integrable_prod_running_cost {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (α lam x : ℝ) (s t : ℝ≥0) :
    Integrable
      (fun p : ℝ × Ω ↦ Real.exp (-α * p.1) * lam * (x + W p.1.toNNReal p.2) ^ 2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μI : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hprog : StronglyMeasurable (fun p : ℝ × Ω ↦ W p.1.toNNReal p.2) := by
    have hm : ∀ u : ℝ, StronglyMeasurable (fun ω ↦ W u.toNNReal ω) := fun u ↦
      ((hW.adapted u.toNNReal).mono (ℱ.le _) le_rfl).stronglyMeasurable
    exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω ↦ (hcont ω).comp continuous_real_toNNReal) hm
  have hsm : StronglyMeasurable
      (fun p : ℝ × Ω ↦ Real.exp (-α * p.1) * lam * (x + W p.1.toNNReal p.2) ^ 2) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      measurable_fst).stronglyMeasurable.mul stronglyMeasurable_const).mul
      ((stronglyMeasurable_const.add hprog).pow 2)
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Ioc (s : ℝ) (t : ℝ),
      |Real.exp (-α * u) * lam| ≤ C := by
    refine ⟨max (Real.exp (-α * s)) (Real.exp (-α * t)) * |lam|, by positivity, fun u hu ↦ ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg lam)
    by_cases hα : 0 ≤ α
    · exact le_trans (Real.exp_le_exp.mpr (by nlinarith [hu.1.le])) (le_max_left _ _)
    · push Not at hα
      exact le_trans (Real.exp_le_exp.mpr (by nlinarith [hu.2])) (le_max_right _ _)
  obtain ⟨C, hC_nn, hC_bd⟩ := hC
  refine ⟨Eventually.of_forall fun u ↦ by
    simpa only using (integrable_add_sq_of_isFilteredPreBrownianReal hW x u.toNNReal).const_mul
      (Real.exp (-α * u) * lam), ?_⟩
  have hsec : ∀ u ∈ Set.Ioc (s : ℝ) (t : ℝ),
      ∫ ω, ‖Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2‖ ∂P ≤
        C * (x ^ 2 + (t : ℝ)) := by
    intro u hu
    have hu_nn : 0 ≤ u := s.coe_nonneg.trans hu.1.le
    calc ∫ ω, ‖Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2‖ ∂P
        = |Real.exp (-α * u) * lam| * ∫ ω, (x + W u.toNNReal ω) ^ 2 ∂P := by
          simp_rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
          exact integral_const_mul _ _
      _ = |Real.exp (-α * u) * lam| * (x ^ 2 + u) := by
          congr 1
          have h0 := setIntegral_add_sq_of_isFilteredPreBrownianReal hW x
            (zero_le : (0 : ℝ≥0) ≤ u.toNNReal) (@MeasurableSet.univ Ω (ℱ 0))
          simp only [Measure.restrict_univ, NNReal.coe_zero, sub_zero,
            Real.coe_toNNReal u hu_nn] at h0
          rw [h0]
          have hae : (fun ω ↦ (x + W 0 ω) ^ 2 + u) =ᵐ[P] fun _ ↦ x ^ 2 + u :=
            hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [hω]
          rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ C * (x ^ 2 + (t : ℝ)) :=
          mul_le_mul (hC_bd u hu) (by linarith [hu.2]) (by linarith [sq_nonneg x]) hC_nn
  refine Integrable.mono' (integrable_const (C * (x ^ 2 + (t : ℝ))))
    hsm.norm.aestronglyMeasurable.integral_prod_right' ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun u hu ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hsec u hu

private lemma stronglyAdapted_running_cost {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (α lam x : ℝ) :
    StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦
      ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2) := by
  intro t
  have hprog_W := (hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hcont) t
  let : MeasurableSpace Ω := ℱ t
  let G : Ω × ℝ → ℝ := fun p ↦
    (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
      (fun u ↦ Real.exp (-α * u) * lam * (x + W (min u.toNNReal t) p.1) ^ 2) p.2
  have hG_sm : StronglyMeasurable G := by
    have hin : Measurable (fun p : Ω × ℝ ↦
        (⟨min p.2.toNNReal t, min_le_right _ _⟩, p.1) : Ω × ℝ → Iic t × Ω) :=
      ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
        measurable_fst
    have hW_sm : StronglyMeasurable (fun p : Ω × ℝ ↦ W (min p.2.toNNReal t) p.1) :=
      hprog_W.comp_measurable hin
    have hbody : StronglyMeasurable
        (fun p : Ω × ℝ ↦ Real.exp (-α * p.2) * lam * (x + W (min p.2.toNNReal t) p.1) ^ 2) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        measurable_snd).stronglyMeasurable.mul stronglyMeasurable_const).mul
        ((stronglyMeasurable_const.add hW_sm).pow 2)
    exact hbody.indicator (measurableSet_Ioc.preimage measurable_snd)
  convert hG_sm.integral_prod_right' (ν := volume) using 1
  ext ω
  dsimp only
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ioc (0 : ℝ) (t : ℝ)
  · have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    simp only [G, indicator_of_mem hu, min_eq_left hle]
  · simp only [G, indicator_of_notMem hu]

private lemma fubini_tail_running_cost {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (α lam x : ℝ) (s t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
        Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2) ∂P =
      ∫ ω in A, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
        Real.exp (-α * u) * lam * ((x + W s ω) ^ 2 + (u - s))) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μI : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have htail_prod : Integrable
      (fun p : ℝ × Ω ↦ Real.exp (-α * p.1) * lam * (x + W p.1.toNNReal p.2) ^ 2)
      (μI.prod (P.restrict A)) :=
    (integrable_prod_running_cost hW hcont α lam x s t).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hRHS_prod : Integrable
      (fun p : ℝ × Ω ↦ Real.exp (-α * p.1) * lam * ((x + W s p.2) ^ 2 + (p.1 - (s : ℝ))))
      (μI.prod (P.restrict A)) := by
    have hbd1 : Integrable (fun p : ℝ × Ω ↦
        Real.exp (-α * p.1) * lam * (x + W s p.2) ^ 2) (μI.prod (P.restrict A)) := by
      have h1 : Integrable (fun u : ℝ ↦ Real.exp (-α * u) * lam) μI :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).integrableOn_Ioc
      exact h1.mul_prod (integrable_add_sq_of_isFilteredPreBrownianReal hW x s).integrableOn
    have hbd2 : Integrable (fun p : ℝ × Ω ↦
        Real.exp (-α * p.1) * lam * (p.1 - (s : ℝ))) (μI.prod (P.restrict A)) := by
      have h2 : Integrable (fun u : ℝ ↦ Real.exp (-α * u) * lam * (u - (s : ℝ))) μI :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
          (continuous_id.sub continuous_const)).integrableOn_Ioc
      simpa using h2.mul_prod (integrable_const (1 : ℝ) (μ := P.restrict A))
    have hsum : (fun p : ℝ × Ω ↦
          Real.exp (-α * p.1) * lam * ((x + W s p.2) ^ 2 + (p.1 - (s : ℝ)))) =
        fun p ↦ Real.exp (-α * p.1) * lam * (x + W s p.2) ^ 2 +
          Real.exp (-α * p.1) * lam * (p.1 - (s : ℝ)) := by ext p; ring
    rw [hsum]
    exact hbd1.add hbd2
  have hswap1 := (integral_integral_swap (f := fun u ω ↦
    Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2) htail_prod).symm
  have hswap2 := (integral_integral_swap (f := fun u ω ↦
    Real.exp (-α * u) * lam * ((x + W s ω) ^ 2 + (u - (s : ℝ)))) hRHS_prod).symm
  rw [hswap1, hswap2]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (s.coe_nonneg.trans hu.1.le)
  have hsu : s ≤ u.toNNReal := by rw [← NNReal.coe_le_coe, hcoe]; exact hu.1.le
  rw [integral_const_mul, integral_const_mul,
    setIntegral_add_sq_of_isFilteredPreBrownianReal hW x hsu hA, hcoe]

/-- **Quadratic running-cost integration-by-parts martingale**:
for `0 < α`, `lam x : ℝ`, and a continuous filtered pre-Brownian motion `W`, the process
`N_t = e^{-α t} u(x + W_t) + ∫_0^t e^{-α s} λ (x + W_s)² ds` is a genuine `Martingale · ℱ P`
(proved purely via Fubini and the 1D Fundamental Theorem of Calculus, requiring zero stochastic
integrals). -/
theorem martingale_quadraticPotentialMartingale {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {α : ℝ} (hα : 0 < α) (lam x : ℝ) :
    Martingale (quadraticPotentialMartingale α lam x W) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let run : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2
  have hrun_adapt : StronglyAdapted ℱ run := stronglyAdapted_running_cost hW hcont α lam x
  have hadapt : StronglyAdapted ℱ (quadraticPotentialMartingale α lam x W) := fun t ↦ by
    have ht1 : StronglyMeasurable[ℱ t]
        (fun ω ↦ Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω)) := by
      simp_rw [quadraticRunningCostPotential_def]
      exact stronglyMeasurable_const.mul (stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul
          ((stronglyMeasurable_const.add (hW.adapted t).stronglyMeasurable).pow 2)))
    exact ht1.add (hrun_adapt t)
  have hint_run : ∀ t : ℝ≥0, Integrable (run t) P := fun t ↦ by
    have hprod := integrable_prod_running_cost hW hcont α lam x 0 t
    simpa only [run, NNReal.coe_zero, Function.comp_apply, Prod.swap_prod_mk] using
      hprod.swap.integral_prod_left
  have hint_term : ∀ t : ℝ≥0, Integrable
      (fun ω ↦ Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω)) P :=
    fun t ↦ by
      simp_rw [quadraticRunningCostPotential_def]
      exact ((integrable_const (lam / α ^ 2)).add
        ((integrable_add_sq_of_isFilteredPreBrownianReal hW x t).const_mul (lam / α))).const_mul _
  have hint : ∀ t : ℝ≥0, Integrable (quadraticPotentialMartingale α lam x W t) P := fun t ↦
    (hint_term t).add (hint_run t)
  rw [hadapt.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  have hA_meas : MeasurableSet A := ℱ.le s A hA
  have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hsplit : ∀ ω, run t ω = run s ω +
      ∫ u in Set.Ioc (s : ℝ) (t : ℝ), Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2 := by
    intro ω
    have hf_cont : Continuous
        (fun u : ℝ ↦ Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
        ((continuous_const.add ((hcont ω).comp continuous_real_toNNReal)).pow 2)
    have h1 := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (d := (t : ℝ))
      (le_refl (s : ℝ))) measurableSet_Ioc (hf_cont.integrableOn_Ioc (μ := volume))
      (hf_cont.integrableOn_Ioc (μ := volume))
    rw [Set.Ioc_union_Ioc_eq_Ioc s.coe_nonneg hstR] at h1
    exact h1
  have htail_int : Integrable
      (fun ω ↦ ∫ u in Set.Ioc (s : ℝ) (t : ℝ), Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2)
      (P.restrict A) :=
    ((integrable_prod_running_cost hW hcont α lam x s t).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).swap.integral_prod_left
  have ht1_eq : ∫ ω in A,
      Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω) ∂P =
      ∫ ω in A, Real.exp (-α * (t : ℝ)) *
        (lam / α ^ 2 + lam / α * ((x + W s ω) ^ 2 + ((t : ℝ) - s))) ∂P := by
    simp_rw [quadraticRunningCostPotential_def]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    have hint_rhs : Integrable (fun ω ↦ lam / α * ((x + W s ω) ^ 2 + ((t : ℝ) - s)))
        (P.restrict A) :=
      ((integrable_add_sq_of_isFilteredPreBrownianReal hW x s).add
        (integrable_const ((t : ℝ) - s))).const_mul (lam / α) |>.integrableOn
    rw [integral_add (integrable_const _).integrableOn
          ((integrable_add_sq_of_isFilteredPreBrownianReal hW x t).const_mul _).integrableOn,
      integral_add (integrable_const _).integrableOn hint_rhs]
    congr 1
    rw [integral_const_mul, integral_const_mul,
      setIntegral_add_sq_of_isFilteredPreBrownianReal hW x hst hA]
  have hRHS_int_ω : Integrable (fun ω ↦
      ∫ u in Set.Ioc (s : ℝ) (t : ℝ),
        Real.exp (-α * u) * lam * ((x + W s ω) ^ 2 + (u - (s : ℝ)))) (P.restrict A) := by
    have h1 : Integrable (fun ω ↦
        (∫ u in Set.Ioc (s : ℝ) (t : ℝ), Real.exp (-α * u) * lam) * (x + W s ω) ^ 2 +
        ∫ u in Set.Ioc (s : ℝ) (t : ℝ), Real.exp (-α * u) * lam * (u - (s : ℝ))) (P.restrict A) :=
      ((integrable_add_sq_of_isFilteredPreBrownianReal hW x s).integrableOn.const_mul _).add
        (integrable_const _)
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    have hc1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * u) * lam * (x + W s ω) ^ 2)
        (Set.Ioc (s : ℝ) (t : ℝ)) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
        continuous_const).integrableOn_Ioc
    have hc2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * u) * lam * (u - (s : ℝ)))
        (Set.Ioc (s : ℝ) (t : ℝ)) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
        (continuous_id.sub continuous_const)).integrableOn_Ioc
    have hlin := integral_add hc1 hc2
    rw [integral_mul_const] at hlin
    exact hlin.symm.trans (setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring)
  symm
  calc ∫ ω in A, quadraticPotentialMartingale α lam x W t ω ∂P
      = (∫ ω in A, Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω) ∂P) +
          ∫ ω in A, run t ω ∂P :=
        integral_add (hint_term t).integrableOn (hint_run t).integrableOn
    _ = (∫ ω in A, Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω) ∂P) +
          ((∫ ω in A, run s ω ∂P) +
            ∫ ω in A, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
              Real.exp (-α * u) * lam * (x + W u.toNNReal ω) ^ 2) ∂P) := by
        congr 1
        simp_rw [hsplit]
        exact integral_add (hint_run s).integrableOn htail_int
    _ = ((∫ ω in A, Real.exp (-α * (t : ℝ)) *
            (lam / α ^ 2 + lam / α * ((x + W s ω) ^ 2 + ((t : ℝ) - s))) ∂P) +
          ∫ ω in A, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            Real.exp (-α * u) * lam * ((x + W s ω) ^ 2 + (u - (s : ℝ)))) ∂P) +
          ∫ ω in A, run s ω ∂P := by
        rw [ht1_eq, fubini_tail_running_cost hW hcont α lam x s t hA]; ring
    _ = (∫ ω in A, Real.exp (-α * (s : ℝ)) * quadraticRunningCostPotential α lam (x + W s ω) ∂P) +
          ∫ ω in A, run s ω ∂P := by
        congr 1
        have hdom_t : Integrable (fun ω ↦ Real.exp (-α * (t : ℝ)) *
            (lam / α ^ 2 + lam / α * ((x + W s ω) ^ 2 + ((t : ℝ) - s)))) (P.restrict A) :=
          ((integrable_const _).add (((integrable_add_sq_of_isFilteredPreBrownianReal hW x
            s).integrableOn.add (integrable_const _)).const_mul _)).const_mul _
        rw [← integral_add hdom_t hRHS_int_ω]
        exact setIntegral_congr_fun hA_meas fun ω _ ↦
          ftc_quadratic_running_cost hα lam (x + W s ω) (s : ℝ) (t : ℝ) hstR
    _ = ∫ ω in A, quadraticPotentialMartingale α lam x W s ω ∂P :=
        (integral_add (hint_term s).integrableOn (hint_run s).integrableOn).symm

/-- Local running-maximum integrable bound for `exponentialMartingale θ W` on `[0, T]`. -/
theorem exists_integrable_bound_exponentialMartingale {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (θ : ℝ) (T : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |exponentialMartingale θ W t ω| ≤ Z ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Ioi t) t :=
    Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt
  have hlt := hW.lintegral_iSup_exponentialMartingale_lt_top hrc θ
  have hmeas : AEMeasurable
      (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) P :=
    aemeasurable_iSup_le_ofReal (fun t ↦ (hW.integrable_exponentialMartingale θ t).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hcont ω).continuousAt.continuousWithinAt).const_mul θ).sub
          (((NNReal.continuous_coe.const_mul (θ ^ 2)).div_const 2).continuousWithinAt)).rexp)
  refine ⟨fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)).toReal,
    integrable_toReal_of_lintegral_ne_top hmeas hlt.ne, ?_⟩
  filter_upwards [ae_lt_top' hmeas hlt.ne] with ω hfin t ht
  rw [abs_of_pos (exponentialMartingale_pos θ W t ω)]
  have hmono := ENNReal.toReal_mono hfin.ne
    (le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ T) ↦
      ENNReal.ofReal (exponentialMartingale θ W s ω)) t ht)
  rwa [ENNReal.toReal_ofReal (exponentialMartingale_pos θ W t ω).le] at hmono

/-- Local running-maximum integrable bound for `quadraticPotentialMartingale α lam x W` on
`[0, T]`. -/
theorem exists_integrable_bound_quadraticPotentialMartingale {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {α : ℝ} (hα : 0 < α) (lam x : ℝ) (T : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |quadraticPotentialMartingale α lam x W t ω| ≤ Z ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Ioi t) t :=
    Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt
  have hsup_lt : ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2) ∂P < ∞ :=
    lintegral_iSup_sq_lt_top hW hrc
  have hmeas_sup : AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2)) P :=
    aemeasurable_iSup_le_ofReal
      (fun t ↦ (((hW.adapted t).mono (ℱ.le t) le_rfl).pow_const 2).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ ((hcont ω).pow 2).continuousAt.continuousWithinAt)
  let S : Ω → ℝ := fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2)).toReal
  have hS_int : Integrable S P := integrable_toReal_of_lintegral_ne_top hmeas_sup hsup_lt.ne
  let c0 : ℝ := |lam| / α ^ 2 + (|lam| / α + |lam| * (T : ℝ)) * (2 * x ^ 2)
  let c1 : ℝ := (|lam| / α + |lam| * (T : ℝ)) * 2
  refine ⟨fun ω ↦ c0 + c1 * S ω, (integrable_const c0).add (hS_int.const_mul c1), ?_⟩
  filter_upwards [ae_lt_top' hmeas_sup hsup_lt.ne] with ω hfin t ht
  have hS_bd : ∀ u : ℝ≥0, u ≤ T → W u ω ^ 2 ≤ S ω := fun u hu ↦ by
    have hm := ENNReal.toReal_mono hfin.ne
      (le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ T) ↦ ENNReal.ofReal (W s ω ^ 2)) u hu)
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hm
  have hS_nn : 0 ≤ S ω := ENNReal.toReal_nonneg
  have hexp_le : ∀ s : ℝ, 0 ≤ s → Real.exp (-α * s) ≤ 1 := fun s hs ↦
    Real.exp_le_one_iff.mpr (by nlinarith)
  have ht1 : |Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω)| ≤
      |lam| / α ^ 2 + |lam| / α * (2 * x ^ 2 + 2 * S ω) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), quadraticRunningCostPotential_def]
    calc Real.exp (-α * (t : ℝ)) * |lam / α ^ 2 + lam / α * (x + W t ω) ^ 2|
        ≤ 1 * (|lam / α ^ 2| + |lam / α * (x + W t ω) ^ 2|) :=
          mul_le_mul (hexp_le t t.coe_nonneg) (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ = |lam| / α ^ 2 + |lam| / α * (x + W t ω) ^ 2 := by
          rw [one_mul, abs_div, abs_of_pos (sq_pos_of_pos hα), abs_mul, abs_div,
            abs_of_pos hα, abs_of_nonneg (sq_nonneg (x + W t ω))]
      _ ≤ |lam| / α ^ 2 + |lam| / α * (2 * x ^ 2 + 2 * S ω) := by
          have hsq : (x + W t ω) ^ 2 ≤ 2 * x ^ 2 + 2 * W t ω ^ 2 := by
            nlinarith [sq_nonneg (x - W t ω)]
          have hWle := hS_bd t ht
          have : 0 ≤ |lam| / α := div_nonneg (abs_nonneg _) hα.le
          nlinarith
  have ht2 : |∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
      Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2| ≤
      |lam| * (T : ℝ) * (2 * x ^ 2 + 2 * S ω) := by
    have hint_g : IntegrableOn (fun _ : ℝ ↦ |lam| * (2 * x ^ 2 + 2 * S ω))
        (Set.Ioc (0 : ℝ) (t : ℝ)) := integrableOn_const (by simp [Real.volume_Ioc])
    calc |∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
            Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2|
        ≤ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
            |Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) (t : ℝ), |lam| * (2 * x ^ 2 + 2 * S ω) := by
          refine setIntegral_mono_on ?_ hint_g measurableSet_Ioc fun s hs ↦ ?_
          · exact ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).mul ((continuous_const.add
              ((hcont ω).comp continuous_real_toNNReal)).pow 2)).abs).integrableOn_Ioc
          · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (sq_nonneg (x + W s.toNNReal ω))]
            have hsu : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
            have hsq : (x + W s.toNNReal ω) ^ 2 ≤ 2 * x ^ 2 + 2 * S ω := by
              nlinarith [sq_nonneg (x - W s.toNNReal ω), hS_bd s.toNNReal hsu]
            have h1 : Real.exp (-α * s) * |lam| ≤ |lam| := by
              nlinarith [hexp_le s hs.1.le, abs_nonneg lam]
            exact mul_le_mul h1 hsq (sq_nonneg _) (abs_nonneg _)
      _ = (t : ℝ) * (|lam| * (2 * x ^ 2 + 2 * S ω)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal t.coe_nonneg]
      _ ≤ (T : ℝ) * (|lam| * (2 * x ^ 2 + 2 * S ω)) :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
            (mul_nonneg (abs_nonneg _) (by positivity))
      _ = |lam| * (T : ℝ) * (2 * x ^ 2 + 2 * S ω) := by ring
  rw [quadraticPotentialMartingale_def]
  calc |Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω) +
          ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2|
      ≤ |Real.exp (-α * (t : ℝ)) * quadraticRunningCostPotential α lam (x + W t ω)| +
          |∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
            Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2| := abs_add_le _ _
    _ ≤ (|lam| / α ^ 2 + |lam| / α * (2 * x ^ 2 + 2 * S ω)) +
          |lam| * (T : ℝ) * (2 * x ^ 2 + 2 * S ω) := add_le_add ht1 ht2
    _ = c0 + c1 * S ω := by dsimp only [c0, c1]; ring

end QuadraticPotentialMartingale

/-! ### 3. Continuous-Time Optional Sampling (Unconditional and on Stopping-Time Events) -/

section OptionalSampling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Real-valued stopped evaluation of a process `M : ℝ≥0 → Ω → ℝ` at a random time
`τ : Ω → WithTop ℝ≥0`: equals `M t ω` when `τ ω = (t : WithTop ℝ≥0)` and `0` when `τ ω = ⊤`. -/
def stoppedValueReal (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  match τ ω with
  | (t : ℝ≥0) => M t ω
  | ⊤ => 0

/-- Definitional unfolding of `stoppedValueReal`. -/
lemma stoppedValueReal_def (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedValueReal M τ ω = match τ ω with | (t : ℝ≥0) => M t ω | ⊤ => 0 := rfl

lemma stoppedValueReal_coe (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω}
    (h : τ ω = (t : WithTop ℝ≥0)) : stoppedValueReal M τ ω = M t ω := by
  rw [stoppedValueReal_def, h]

@[simp]
lemma stoppedValueReal_top (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {ω : Ω}
    (h : τ ω = ⊤) : stoppedValueReal M τ ω = 0 := by
  rw [stoppedValueReal_def, h]

lemma stoppedValueReal_eq_stoppedValue_of_ne_top (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {ω : Ω}
    (h : τ ω ≠ ⊤) : stoppedValueReal M τ ω = stoppedValue M τ ω := by
  cases hτ : τ ω with
  | top => exact absurd hτ h
  | coe t =>
    rw [stoppedValueReal_coe M τ hτ]
    exact (stoppedValue_of_eq hτ).symm

private lemma untopA_min_le_coe (u : WithTop ℝ≥0) (T : ℝ≥0) :
    (min u (T : WithTop ℝ≥0)).untopA ≤ T := by
  cases hval : min u (T : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ min_le_right _ _))
  | coe v => simpa using WithTop.coe_le_coe.mp (hval ▸ min_le_right _ _)

private lemma coe_untopA_min_le_left (u : WithTop ℝ≥0) (T : ℝ≥0) :
    ((min u (T : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) ≤ u := by
  cases hval : min u (T : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ min_le_right _ _))
  | coe v => exact hval ▸ min_le_left _ _

/-- **Finite-horizon continuous-time optional sampling** via dyadic ceiling approximations:
for any continuous martingale `M` on `ℝ≥0` uniformly dominated on `[0, T]` by an integrable `Y`,
and any `ℱ`-stopping time `τ`, we have `E[M_{τ ∧ T}] = E[M_0]` and `M_{τ ∧ T}` is integrable. -/
theorem integral_stoppedValue_min_eq_of_dominated [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hcont : ∀ ω, Continuous (M · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    (hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Y ω) :
    Integrable (stoppedValue M (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) P ∧
      ∫ ω, stoppedValue M (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) ω ∂P = ∫ ω, M 0 ω ∂P := by
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (countable_range_dyadicCeilTime τ n).range_comp₂
      ((countable_singleton _).mono range_const_subset) min
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun _ _ ↦ min_le_right _ _
  have hint_n : ∀ n, Integrable (stoppedValue M (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue M (σn n) ω ∂P = ∫ ω, M 0 ω ∂P := fun n ↦ by
    have hce := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)
    rw [integral_congr_ae hce, integral_condExp]
    have h0T := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) (@MeasurableSet.univ Ω (ℱ 0))
    simpa only [Measure.restrict_univ] using h0T.symm
  have hdom_n : ∀ n, ∀ᵐ ω ∂P, ‖stoppedValue M (σn n) ω‖ ≤ Y ω := fun n ↦
    hdom.mono fun ω hω ↦ by
      rw [stoppedValue, Real.norm_eq_abs]
      exact hω _ (untopA_min_le_coe _ T)
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue M (σn n) ω)
      atTop (𝓝 (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    have hconv := tendsto_stoppedProcess_dyadicCeilTime M τ T ω
      (hcont ω).continuousAt.continuousWithinAt
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using hconv
  have haesm : AEStronglyMeasurable
      (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hint_n n).aestronglyMeasurable)
      (Eventually.of_forall hlim_pt)
  have hint_lim : Integrable (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P := by
    refine hY.mono' haesm (hdom.mono fun ω hω ↦ ?_)
    rw [stoppedValue, Real.norm_eq_abs]
    exact hω _ (untopA_min_le_coe _ T)
  have hlim := tendsto_integral_of_dominated_convergence Y
    (fun n ↦ (hint_n n).aestronglyMeasurable) hY hdom_n (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim
  exact ⟨hint_lim, tendsto_nhds_unique hlim tendsto_const_nhds⟩

/-- **Unbounded-horizon optional sampling** for an a.s. finite stopping time `τ`:
if `M` is a continuous martingale dominated on each `[0, T]` by an integrable bound and
`M_t` for `t ≤ τ` is uniformly dominated by a single integrable `Y`, then `E[M_τ] = E[M_0]`. -/
theorem integral_stoppedValueReal_eq_of_dominated [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hcont : ∀ ω, Continuous (M · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hloc : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Z ω)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    (hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → |M t ω| ≤ Y ω) :
    Integrable (stoppedValueReal M τ) P ∧
      ∫ ω, stoppedValueReal M τ ω ∂P = ∫ ω, M 0 ω ∂P := by
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue M (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hstep : ∀ N : ℕ, Integrable (fn N) P ∧ ∫ ω, fn N ω ∂P = ∫ ω, M 0 ω ∂P := fun N ↦ by
    obtain ⟨Z, hZ_int, hZ_bd⟩ := hloc (N : ℝ≥0)
    exact integral_stoppedValue_min_eq_of_dominated hM hcont hτ (N : ℝ≥0) hZ_int hZ_bd
  have hdom_N : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ Y ω := fun N ↦
    hdom.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]
      exact hω _ (coe_untopA_min_le_left _ _)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (stoppedValueReal M τ ω)) :=
    hfin.mono fun ω hω ↦ by
      cases hval : τ ω with
      | top => exact absurd hval hω.ne
      | coe u =>
        rw [stoppedValueReal_coe M τ hval]
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
        have huN : u ≤ (N : ℝ≥0) :=
          NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
        have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
          rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN)]
        exact stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) hmin
  have haesm : AEStronglyMeasurable (stoppedValueReal M τ) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hstep N).1.aestronglyMeasurable) hlim_ae
  have hint : Integrable (stoppedValueReal M τ) P := by
    refine hY.mono' haesm ?_
    filter_upwards [hfin, hdom] with ω hω hbd
    cases hval : τ ω with
    | top => exact absurd hval hω.ne
    | coe u =>
      rw [stoppedValueReal_coe M τ hval, Real.norm_eq_abs]
      exact hbd u (hval ▸ le_rfl)
  have hlim := tendsto_integral_of_dominated_convergence Y
    (fun N ↦ (hstep N).1.aestronglyMeasurable) hY hdom_N hlim_ae
  simp_rw [fun N ↦ (hstep N).2] at hlim
  exact ⟨hint, tendsto_nhds_unique hlim tendsto_const_nhds⟩

/-- **Finite-horizon set-integral optional sampling on stopping-time events**:
for a continuous martingale `M`, stopping times `σ ≤ τ`, deterministic horizon `T`, local `[0, T]`
integrable domination `Y`, and any `ℱ_σ`-measurable event `A`, we have
`∫_A M_{τ ∧ T} dP = ∫_A M_{σ ∧ T} dP`. -/
theorem setIntegral_stoppedValue_min_eq_of_le_of_dominated [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hcont : ∀ ω, Continuous (M · ω))
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) (T : ℝ≥0)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    (hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Y ω)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    Integrable (stoppedValue M (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      Integrable (stoppedValue M (fun ω ↦ min (σ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      ∫ ω in A, stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue M (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω ∂P := by
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ dyadicCeilTime n (σ ω)
  let τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  let σnT : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (σ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦ hσ.dyadicCeilTime n
  have hτn_st : ∀ n, IsStoppingTime ℱ (τn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσnT_st : ∀ n, IsStoppingTime ℱ (σnT n) := fun n ↦
    (hσ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦ countable_range_dyadicCeilTime σ n
  have hτn_cnt : ∀ n, (range (τn n)).Countable := fun n ↦
    (countable_range_dyadicCeilTime τ n).range_comp₂
      ((countable_singleton _).mono range_const_subset) min
  have hσnT_cnt : ∀ n, (range (σnT n)).Countable := fun n ↦
    (countable_range_dyadicCeilTime σ n).range_comp₂
      ((countable_singleton _).mono range_const_subset) min
  have hmin_eq : ∀ n, (fun ω ↦ min (σn n ω) (τn n ω)) = σnT n := fun n ↦ by
    ext ω
    dsimp only [σn, τn, σnT]
    rw [← min_assoc, min_eq_left (monotone_dyadicCeilTime n (hστ ω))]
  have hint_τn : ∀ n, Integrable (stoppedValue M (τn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hτn_st n) (hτn_cnt n) (fun _ ↦ min_le_right _ _)
  have hint_σnT : ∀ n, Integrable (stoppedValue M (σnT n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσnT_st n) (hσnT_cnt n)
      (fun _ ↦ min_le_right _ _)
  have hA_m : MeasurableSet A := hσ.measurableSpace_le A hA
  have hset_n : ∀ n, ∫ ω in A, stoppedValue M (τn n) ω ∂P =
      ∫ ω in A, stoppedValue M (σnT n) ω ∂P := fun n ↦ by
    have hce := hM.stoppedValue_min_ae_eq_condExp_of_countable_range
      (hτn_st n) (hσn_st n) (hτn_cnt n) (hσn_cnt n) (fun _ ↦ min_le_right _ _)
    rw [hmin_eq n] at hce
    have hAn : MeasurableSet[(hσn_st n).measurableSpace] A :=
      hσ.measurableSpace_mono (hσn_st n) (fun ω ↦ le_dyadicCeilTime n (σ ω)) A hA
    calc ∫ ω in A, stoppedValue M (τn n) ω ∂P
        = ∫ ω in A, P[stoppedValue M (τn n) | (hσn_st n).measurableSpace] ω ∂P :=
          (setIntegral_condExp (hσn_st n).measurableSpace_le (hint_τn n) hAn).symm
      _ = ∫ ω in A, stoppedValue M (σnT n) ω ∂P :=
          setIntegral_congr_ae hA_m (hce.symm.mono fun _ h _ ↦ h)
  have hdom_A : ∀ᵐ ω ∂(P.restrict A), ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Y ω :=
    ae_restrict_of_ae hdom
  have hdom_τn : ∀ n, ∀ᵐ ω ∂(P.restrict A), ‖stoppedValue M (τn n) ω‖ ≤ Y ω := fun n ↦
    hdom_A.mono fun ω hω ↦ by
      rw [stoppedValue, Real.norm_eq_abs]; exact hω _ (untopA_min_le_coe _ T)
  have hdom_σnT : ∀ n, ∀ᵐ ω ∂(P.restrict A), ‖stoppedValue M (σnT n) ω‖ ≤ Y ω := fun n ↦
    hdom_A.mono fun ω hω ↦ by
      rw [stoppedValue, Real.norm_eq_abs]; exact hω _ (untopA_min_le_coe _ T)
  have hlim_τ : ∀ ω, Tendsto (fun n ↦ stoppedValue M (τn n) ω)
      atTop (𝓝 (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    have hconv := tendsto_stoppedProcess_dyadicCeilTime M τ T ω
      (hcont ω).continuousAt.continuousWithinAt
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), τn] using hconv
  have hlim_σ : ∀ ω, Tendsto (fun n ↦ stoppedValue M (σnT n) ω)
      atTop (𝓝 (stoppedValue M (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    have hconv := tendsto_stoppedProcess_dyadicCeilTime M σ T ω
      (hcont ω).continuousAt.continuousWithinAt
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σnT] using hconv
  have hint_τ : Integrable (stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)))
      (P.restrict A) := by
    have haesm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hint_τn n).integrableOn (s := A) |>.aestronglyMeasurable)
      (Eventually.of_forall hlim_τ)
    exact hY.integrableOn.mono' haesm (hdom_A.mono fun ω hω ↦ by
      rw [stoppedValue, Real.norm_eq_abs]; exact hω _ (untopA_min_le_coe _ T))
  have hint_σ : Integrable (stoppedValue M (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)))
      (P.restrict A) := by
    have haesm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hint_σnT n).integrableOn (s := A) |>.aestronglyMeasurable)
      (Eventually.of_forall hlim_σ)
    exact hY.integrableOn.mono' haesm (hdom_A.mono fun ω hω ↦ by
      rw [stoppedValue, Real.norm_eq_abs]; exact hω _ (untopA_min_le_coe _ T))
  have hL_τ := tendsto_integral_of_dominated_convergence Y
    (fun n ↦ (hint_τn n).integrableOn.aestronglyMeasurable) hY.integrableOn hdom_τn
    (Eventually.of_forall hlim_τ)
  have hL_σ := tendsto_integral_of_dominated_convergence Y
    (fun n ↦ (hint_σnT n).integrableOn.aestronglyMeasurable) hY.integrableOn hdom_σnT
    (Eventually.of_forall hlim_σ)
  simp_rw [hset_n] at hL_τ
  exact ⟨hint_τ, hint_σ, tendsto_nhds_unique hL_τ hL_σ⟩

/-- **Unbounded-horizon set-integral optional sampling on stopping-time events**:
for a continuous martingale `M`, stopping times `σ ≤ τ`, an `ℱ_σ`-measurable event `A` on which
`τ < ⊤` a.s. and `|M_t| ≤ Y` for `t ≤ τ` with `Y ∈ L¹(P|_A)` (plus local `[0, T]` integrable
domination under `P`), we have `∫_A M_τ dP = ∫_A M_σ dP`. -/
theorem setIntegral_stoppedValueReal_eq_of_le_of_dominated [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hcont : ∀ ω, Continuous (M · ω))
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hfin : ∀ᵐ ω ∂(P.restrict A), τ ω < ⊤)
    (hloc : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Z ω)
    {Y : Ω → ℝ} (hY : Integrable Y (P.restrict A))
    (hdom : ∀ᵐ ω ∂(P.restrict A), ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → |M t ω| ≤ Y ω) :
    Integrable (stoppedValueReal M τ) (P.restrict A) ∧
      Integrable (stoppedValueReal M σ) (P.restrict A) ∧
      ∫ ω in A, stoppedValueReal M τ ω ∂P = ∫ ω in A, stoppedValueReal M σ ω ∂P := by
  let fτ : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue M (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  let fσ : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue M (fun ω' ↦ min (σ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hstep : ∀ N : ℕ, Integrable (fτ N) (P.restrict A) ∧ Integrable (fσ N) (P.restrict A) ∧
      ∫ ω in A, fτ N ω ∂P = ∫ ω in A, fσ N ω ∂P := fun N ↦ by
    obtain ⟨Z, hZ_int, hZ_bd⟩ := hloc (N : ℝ≥0)
    exact setIntegral_stoppedValue_min_eq_of_le_of_dominated hM hcont hσ hτ hστ (N : ℝ≥0)
      hZ_int hZ_bd hA
  have hfin_σ : ∀ᵐ ω ∂(P.restrict A), σ ω < ⊤ :=
    hfin.mono fun ω hω ↦ (hστ ω).trans_lt hω
  have hdom_τ : ∀ N : ℕ, ∀ᵐ ω ∂(P.restrict A), ‖fτ N ω‖ ≤ Y ω := fun N ↦
    hdom.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]; exact hω _ (coe_untopA_min_le_left _ _)
  have hdom_σ : ∀ N : ℕ, ∀ᵐ ω ∂(P.restrict A), ‖fσ N ω‖ ≤ Y ω := fun N ↦
    hdom.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]; exact hω _ ((coe_untopA_min_le_left _ _).trans (hστ ω))
  have hlim_τ : ∀ᵐ ω ∂(P.restrict A), Tendsto (fun N ↦ fτ N ω) atTop
      (𝓝 (stoppedValueReal M τ ω)) :=
    hfin.mono fun ω hω ↦ by
      cases hval : τ ω with
      | top => exact absurd hval hω.ne
      | coe u =>
        rw [stoppedValueReal_coe M τ hval]
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
        have huN : u ≤ (N : ℝ≥0) :=
          NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
        have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
          rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN)]
        exact stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) hmin
  have hlim_σ : ∀ᵐ ω ∂(P.restrict A), Tendsto (fun N ↦ fσ N ω) atTop
      (𝓝 (stoppedValueReal M σ ω)) :=
    hfin_σ.mono fun ω hω ↦ by
      cases hval : σ ω with
      | top => exact absurd hval hω.ne
      | coe u =>
        rw [stoppedValueReal_coe M σ hval]
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
        have huN : u ≤ (N : ℝ≥0) :=
          NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
        have hmin : min (σ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
          rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN)]
        exact stoppedValue_of_eq (τ := fun ω' ↦ min (σ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) hmin
  have hint_τ : Integrable (stoppedValueReal M τ) (P.restrict A) := by
    have haesm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (hstep N).1.aestronglyMeasurable) hlim_τ
    refine hY.mono' haesm ?_
    filter_upwards [hfin, hdom] with ω hω hbd
    cases hval : τ ω with
    | top => exact absurd hval hω.ne
    | coe u =>
      rw [stoppedValueReal_coe M τ hval, Real.norm_eq_abs]
      exact hbd u (hval ▸ le_rfl)
  have hint_σ : Integrable (stoppedValueReal M σ) (P.restrict A) := by
    have haesm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (hstep N).2.1.aestronglyMeasurable) hlim_σ
    refine hY.mono' haesm ?_
    filter_upwards [hfin_σ, hdom] with ω hω hbd
    cases hval : σ ω with
    | top => exact absurd hval hω.ne
    | coe u =>
      rw [stoppedValueReal_coe M σ hval, Real.norm_eq_abs]
      exact hbd u (hval ▸ hστ ω)
  have hL_τ := tendsto_integral_of_dominated_convergence Y
    (fun N ↦ (hstep N).1.aestronglyMeasurable) hY hdom_τ hlim_τ
  have hL_σ := tendsto_integral_of_dominated_convergence Y
    (fun N ↦ (hstep N).2.1.aestronglyMeasurable) hY hdom_σ hlim_σ
  simp_rw [fun N ↦ (hstep N).2.2] at hL_τ
  exact ⟨hint_τ, hint_σ, tendsto_nhds_unique hL_τ hL_σ⟩

end OptionalSampling

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Nontrivial witness for `quadraticPotentialMartingale` at `t = 0` on `Ω = Bool`:
evaluates to `1 + x²` for `α = 1`, `lam = 1`, and the zero process `W ≡ 0`. -/
theorem quadraticPotentialMartingale_zero_process_witness (x : ℝ) (ω : Bool) :
    quadraticPotentialMartingale 1 1 x (fun (_ : ℝ≥0) (_ : Bool) ↦ (0 : ℝ)) 0 ω = 1 + x ^ 2 := by
  rw [quadraticPotentialMartingale_zero, add_zero, quadraticRunningCostPotential_def]
  ring

/-- Nontrivial witness for `stoppedValueReal` on `Ω = Bool`, showing distinct finite-time
evaluation and infinity fallback `0`. -/
theorem stoppedValueReal_witness :
    stoppedValueReal (fun (t : ℝ≥0) (b : Bool) ↦ if b then (t : ℝ) + 1 else 2)
        (fun b : Bool ↦ if b then ((3 : ℝ≥0) : WithTop ℝ≥0) else ⊤) true = 4 ∧
      stoppedValueReal (fun (t : ℝ≥0) (b : Bool) ↦ if b then (t : ℝ) + 1 else 2)
        (fun b : Bool ↦ if b then ((3 : ℝ≥0) : WithTop ℝ≥0) else ⊤) false = 0 := by
  constructor
  · rw [stoppedValueReal_def]
    norm_num
  · exact stoppedValueReal_top _ _ (by simp)

end Witnesses

end ProbabilityTheory
