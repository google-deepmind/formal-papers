module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.MeasureTheory.Function.Lp.BallAverage

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Ball Averages, Fubini Heat Representation, and Radial Identities

On a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` equipped
with its canonical Lebesgue–Haar measure `volume`, this module develops analytic, geometric, and
radial properties of the Euclidean ball-average operator `TauCeti.ballAverage` and its interface
with the Gauss–Weierstrass Cauchy heat potential `TauCeti.heatCauchyPotential`:

* **Euclidean ball-average properties and regularity**: integral-ratio unfolding for positive
  radii, volume scaling and Gamma-function normalization of Euclidean balls, affine linearity,
  translation covariance, `L^∞` contraction, unit-ball rescaling, right-continuity at `0`,
  continuity on `(0, ∞)` and of the piecewise extension on `[0, ∞)`, and `L^∞` vs pointwise
  boundedness equivalences for continuous functions on `E` and `[0, ∞)`.
* **Fubini ball-average representation**: identity expressing `TauCeti.heatCauchyPotential φ t x`
  for `t > 0` and bounded measurable `φ` as a unit-mass Gaussian radial integral of
  `TauCeti.ballAverage volume (√(4 * t) * z) φ x` over `z ∈ (0, ∞)`.
* **Orthogonal invariance, radial formulas, differential identity, and slow derivative decay**:
  commutation of `TauCeti.heatCauchyPotential` with linear isometries, radial preservation, radial
  integral formulas for `heatCauchyPotential` and `ballAverage` at the origin, the radial ordinary
  differential equation and its converse reconstruction formula, and scale-invariant `O(t^{-1/2})`,
  `O(t^{-1})`, and `O(τ^{-1})` bounds on spatial, temporal, and ball-average derivatives.

## Main declarations

* `PDE.ballAverage_eq_div_of_pos`, `PDE.volume_real_ball_eq`, `PDE.volume_real_unitBall_pos`,
  `PDE.volume_real_unitBall_div_pi_rpow`: positive-radius integral-ratio formula, volume scaling,
  and Gamma normalization of Euclidean balls.
* `PDE.ballAverage_const_mul`, `PDE.ballAverage_neg`, `PDE.ballAverage_comp_add_left`,
  `PDE.ballAverage_add_const`, `PDE.ballAverage_sub_const`, `PDE.abs_ballAverage_le`,
  `PDE.ballAverage_eq_average_unitBall`: algebraic, translation, rescaling, and `L^∞` contraction
  properties of `TauCeti.ballAverage`.
* `PDE.continuousOn_if_pos_ballAverage`, `PDE.continuousOn_ballAverage_Ioi`,
  `PDE.tendsto_ballAverage_nhdsWithin_zero_right`, `PDE.memLp_top_iff_exists_abs_le`,
  `PDE.memLp_top_Ici_iff_exists_abs_le`: continuity on `(0, ∞)`, limit as `τ → 0⁺`, piecewise
  continuity on `[0, ∞)`, and `L^∞` boundedness equivalences.
* `PDE.integral_exp_neg_sq_mul_pow_finrank_add_one`,
  `PDE.heatCauchyPotential_eq_integral_ballAverage`: Fubini ball-average representation of the
  Cauchy heat potential and unit-mass normalization of its Gaussian weight.
* `PDE.heatCauchyPotential_comp_linearIsometryEquiv`,
  `PDE.heatCauchyPotential_radial_of_norm_eq`,
  `PDE.integral_exp_neg_sq_mul_pow_finrank_sub_one`,
  `PDE.heatCauchyPotential_norm_zero_eq`, `PDE.ballAverage_norm_zero_eq`,
  `PDE.hasDerivAt_ballAverage_norm_zero`, `PDE.ballAverage_norm_zero_eq_of_radial_ode`:
  orthogonal invariance, radial integral representations, and radial differential equation.
* `PDE.exists_norm_gradient_heatCauchyPotential_le`,
  `PDE.exists_abs_deriv_time_heatCauchyPotential_le`,
  `PDE.differentiableAt_and_abs_deriv_ballAverage_le`: spatial, temporal, and ball-average
  derivative bounds for bounded initial data.

## References

* Dong-Ho Tsai, *Prescribing Oscillation Behavior of Solutions to the Heat Equation on
  $\mathbb{R}^n$ via the Initial Data and its Average Integral*, arXiv:2103.06448 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped Convolution ENNReal Gradient NNReal Pointwise Topology

/-! ### Half-line `L^∞` characterization and helper lemmas -/

/-- A function `f : ℝ → ℝ` continuous on `[0, ∞)` belongs to `L^∞([0, ∞))` with respect to
restricted Lebesgue measure if and only if it is uniformly bounded on `[0, ∞)`. -/
theorem memLp_top_Ici_iff_exists_abs_le {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) :
    MemLp f ⊤ (volume.restrict (Set.Ici 0)) ↔ ∃ M ≥ 0, ∀ τ ≥ 0, |f τ| ≤ M := by
  constructor
  · intro hLp
    set μ := volume.restrict (Set.Ici (0 : ℝ))
    refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, fun τ hτ ↦ ?_⟩
    have hae : ∀ᵐ s ∂μ, ‖f s‖ ≤ (eLpNorm f ⊤ μ).toReal :=
      (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun s hs ↦ by
        rw [← eLpNorm_exponent_top hLp.aestronglyMeasurable] at hs
        have h1 := ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hs
        rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] at h1
    by_contra! hgt
    have hcont : ContinuousWithinAt (fun s ↦ |f s|) (Set.Ici 0) τ :=
      (continuous_abs.comp_continuousOn hf) τ hτ
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
      (|f τ| - (eLpNorm f ⊤ μ).toReal) (sub_pos.mpr hgt)
    have hsub : Set.Ioo τ (τ + δ) ⊆ {s | ¬‖f s‖ ≤ (eLpNorm f ⊤ μ).toReal} := fun s hs ↦ by
      have hdist : dist s τ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
      have hclose := hball (le_trans hτ hs.1.le) hdist
      rw [Real.dist_eq] at hclose
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, not_le]
      linarith [(abs_lt.mp hclose).1]
    have hnull : μ {s | ¬‖f s‖ ≤ (eLpNorm f ⊤ μ).toReal} = 0 := by rwa [ae_iff] at hae
    have hpos : 0 < μ (Set.Ioo τ (τ + δ)) := by
      have hinter : Set.Ioo τ (τ + δ) ∩ Set.Ici 0 = Set.Ioo τ (τ + δ) :=
        Set.inter_eq_self_of_subset_left fun s hs ↦ le_trans hτ hs.1.le
      rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (hpos.trans_le (measure_mono hsub)).ne' hnull
  · rintro ⟨M, -, hM⟩
    refine memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Ici) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    simpa [Real.norm_eq_abs] using hM τ hτ

private theorem smul_unitBall_eq_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    r • Metric.ball (0 : E) 1 = Metric.ball (0 : E) r := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Metric.mem_ball, Metric.mem_ball,
    dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_lt_iff₀ hr, mul_one]

private theorem hasDerivAt_neg_exp_neg_sq (z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.exp (-s ^ 2)) (2 * z * Real.exp (-z ^ 2)) z := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-(2 * z)) z :=
    ((hasDerivAt_pow 2 z).neg).congr_deriv (by ring)
  exact (h1.exp.neg).congr_deriv (by ring)

private theorem hasDerivAt_exp_neg_sq (z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-(2 * z * Real.exp (-z ^ 2))) z := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-(2 * z)) z :=
    ((hasDerivAt_pow 2 z).neg).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

private theorem integral_Ioi_two_mul_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ z in Set.Ioi (0 : ℝ),
      (Set.Ioi a).indicator (fun z ↦ 2 * z * Real.exp (-z ^ 2)) z = Real.exp (-a ^ 2) := by
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi ha)]
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-s ^ 2)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(0 : ℝ) by ring]
    exact Tendsto.neg (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num))))
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun z _ ↦ hasDerivAt_neg_exp_neg_sq z)
    (fun z hz ↦ by have : 0 ≤ z := ha.trans hz.out.le; positivity) htend
  linarith

private theorem integrableOn_Ioi_two_mul_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z : ℝ ↦ 2 * z * Real.exp (-z ^ 2)) (Set.Ioi a) volume := by
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-s ^ 2)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(0 : ℝ) by ring]
    exact Tendsto.neg (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num))))
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun z _ ↦ hasDerivAt_neg_exp_neg_sq z)
    (fun z hz ↦ by have : 0 ≤ z := ha.trans hz.out.le; positivity) htend

private theorem integrableOn_Ioi_exp_neg_sq_mul_pow (k : ℕ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k) (Set.Ioi 0) volume := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpos_int := integral_rpow_mul_exp_neg_rpow (p := 2) (q := k) two_pos (by linarith)
  have hnz : ∫ x in Set.Ioi (0 : ℝ), x ^ (k : ℝ) * Real.exp (-x ^ (2 : ℝ)) ≠ 0 := by
    rw [hpos_int]
    exact mul_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hi : IntegrableOn (fun x : ℝ ↦ x ^ (k : ℝ) * Real.exp (-x ^ (2 : ℝ))) (Set.Ioi 0) volume :=
    Integrable.of_integral_ne_zero hnz
  exact hi.congr_fun (fun z _ ↦ by
    dsimp only; rw [Real.rpow_two, Real.rpow_natCast, mul_comm]) measurableSet_Ioi

/-! ### Euclidean ball-average operator and basic properties -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volume scaling of open Euclidean balls: for `τ > 0`,
`volume.real (Metric.ball x τ) = τ ^ dim E * volume.real (Metric.ball 0 1)`. -/
theorem volume_real_ball_eq {x : E} {τ : ℝ} (hτ : 0 < τ) :
    volume.real (Metric.ball x τ) =
      τ ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hτ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hτ.le _), ← measureReal_def]

/-- For `τ > 0`, the Euclidean ball average `TauCeti.ballAverage volume τ φ x` equals the integral
over `Metric.ball x τ` divided by the scaled Euclidean ball volume
`τ ^ dim E * volume.real (Metric.ball 0 1)`. -/
theorem ballAverage_eq_div_of_pos {φ : E → ℝ} {x : E} {τ : ℝ} (hτ : 0 < τ) :
    ballAverage volume τ φ x =
      (τ ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1))⁻¹ *
        ∫ y in Metric.ball x τ, φ y := by
  rw [ballAverage_apply, MeasureTheory.setAverage_eq, smul_eq_mul, volume_real_ball_eq hτ]

/-- The real Lebesgue–Haar volume of the open unit ball in `E` is strictly positive. -/
theorem volume_real_unitBall_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
    measure_ball_lt_top.ne

/-- Gamma-function normalization of the unit-ball volume:
`volume.real (Metric.ball 0 1) / π ^ (dim E / 2) = (Γ(dim E / 2 + 1))⁻¹`. -/
theorem volume_real_unitBall_div_pi_rpow :
    volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) =
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ := by
  have hgauss : ∫ x : E, Real.exp (-‖x‖ ^ (2 : ℝ)) =
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    simpa [Real.rpow_two] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) one_pos
  have hvol := MeasureTheory.measure_unitBall_eq_integral_div_gamma (volume : Measure E) two_pos
  have hgam : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [hgauss] at hvol
  have hreal : volume.real (Metric.ball (0 : E) 1) =
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  rw [hreal]
  field_simp [hgam.ne']

/-- Constant-multiple homogeneity of `TauCeti.ballAverage` with respect to `volume`. -/
theorem ballAverage_const_mul (c : ℝ) (τ : ℝ) (φ : E → ℝ) (x : E) :
    ballAverage volume τ (fun y ↦ c * φ y) x = c * ballAverage volume τ φ x :=
  ballAverage_smul c x

/-- Negation commutes with `TauCeti.ballAverage` with respect to `volume`. -/
theorem ballAverage_neg (τ : ℝ) (φ : E → ℝ) (x : E) :
    ballAverage volume τ (-φ) x = -ballAverage volume τ φ x := by
  rw [ballAverage_apply, ballAverage_apply]
  exact average_neg _ φ

/-- Left-translation covariance of `TauCeti.ballAverage`: shifting the argument by `a` on the left
shifts the ball center by `a`. -/
theorem ballAverage_comp_add_left (φ : E → ℝ) (a x : E) (τ : ℝ) :
    ballAverage volume τ (fun y ↦ φ (a + y)) x = ballAverage volume τ φ (a + x) := by
  have heq : (fun y : E ↦ φ (a + y)) = fun y ↦ φ (y + a) := by
    ext y; rw [add_comm]
  rw [heq, ballAverage_comp_add, add_comm]

private theorem integrableOn_ball_of_abs_le {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) (τ : ℝ) :
    IntegrableOn φ (Metric.ball x τ) volume := by
  refine Integrable.mono (integrableOn_const (C := M) measure_ball_lt_top.ne) hφ.restrict ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hM0]
  exact hM y

/-- Adding a constant `c` to a bounded measurable function `φ` shifts `TauCeti.ballAverage` by `c`
for every positive radius `τ > 0`. -/
theorem ballAverage_add_const {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (c : ℝ) (x : E) {τ : ℝ} (hτ : 0 < τ) :
    ballAverage volume τ (fun y ↦ φ y + c) x = ballAverage volume τ φ x + c := by
  have heq : (fun y ↦ φ y + c) = φ + fun _ ↦ c := rfl
  rw [heq, ballAverage_add (integrableOn_ball_of_abs_le hφ hM0 hM x τ)
    (integrableOn_const measure_ball_lt_top.ne), ballAverage_const hτ]

/-- Subtracting a constant `c` from a bounded measurable function `φ` shifts `TauCeti.ballAverage`
by `-c` for every positive radius `τ > 0`. -/
theorem ballAverage_sub_const {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (c : ℝ) (x : E) {τ : ℝ} (hτ : 0 < τ) :
    ballAverage volume τ (fun y ↦ φ y - c) x = ballAverage volume τ φ x - c := by
  simpa only [sub_eq_add_neg] using ballAverage_add_const hφ hM0 hM (-c) x hτ

/-- Pointwise `L^∞` contraction bound for `TauCeti.ballAverage`: if `φ` is measurable and bounded in
absolute value by `M ≥ 0`, then `|ballAverage volume τ φ x| ≤ M` for every `x : E` and `τ : ℝ`. -/
theorem abs_ballAverage_le {φ : E → ℝ} {M : ℝ} (hφ : AEStronglyMeasurable φ volume)
    (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) (τ : ℝ) :
    |ballAverage volume τ φ x| ≤ M := by
  by_cases hτ : 0 < τ
  · have hconst : IntegrableOn (fun _ : E ↦ M) (Metric.ball x τ) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hint : IntegrableOn φ (Metric.ball x τ) volume :=
      integrableOn_ball_of_abs_le hφ hM0 hM x τ
    have hvpos : 0 < τ ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) :=
      mul_pos (pow_pos hτ _) volume_real_unitBall_pos
    rw [abs_le]
    constructor
    · rw [← ballAverage_const (mu := volume) hτ (-M) x, ballAverage_eq_div_of_pos hτ,
        ballAverage_eq_div_of_pos hτ]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hconst.neg hint measurableSet_ball fun y _ ↦ (abs_le.mp (hM y)).1)
        (inv_nonneg.mpr hvpos.le)
    · rw [← ballAverage_const (mu := volume) hτ M x, ballAverage_eq_div_of_pos hτ,
        ballAverage_eq_div_of_pos hτ]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hint hconst measurableSet_ball fun y _ ↦ (abs_le.mp (hM y)).2)
        (inv_nonneg.mpr hvpos.le)
  · rw [ballAverage_eq_zero_of_nonpos (not_lt.mp hτ), Pi.zero_apply, abs_zero]
    exact hM0

/-- Affine rescaling of `TauCeti.ballAverage` onto the open unit ball for `τ > 0`:
`ballAverage volume τ φ x = ⨍ z in Metric.ball 0 1, φ (x + τ • z)`. -/
theorem ballAverage_eq_average_unitBall {φ : E → ℝ} {x : E} {τ : ℝ} (hτ : 0 < τ) :
    ballAverage volume τ φ x = ⨍ z in Metric.ball (0 : E) 1, φ (x + τ • z) := by
  conv_lhs => rw [← add_zero x, ← ballAverage_comp_add_left φ x 0 τ]
  rw [ballAverage_eq_div_of_pos hτ, MeasureTheory.setAverage_eq, smul_eq_mul,
    volume.setIntegral_comp_smul_of_pos (fun y ↦ φ (x + y)) (Metric.ball 0 1) hτ,
    smul_eq_mul, smul_unitBall_eq_ball hτ, mul_inv,
    mul_comm (τ ^ Module.finrank ℝ E)⁻¹, mul_assoc]

/-- If `φ : E → ℝ` is continuous, then the piecewise extension
`τ ↦ if 0 < τ then ballAverage volume τ φ x else φ x` is continuous on `[0, ∞)` for every
center `x : E`. -/
theorem continuousOn_if_pos_ballAverage {φ : E → ℝ} (hφ : Continuous φ) (x : E) :
    ContinuousOn (fun τ ↦ if 0 < τ then ballAverage volume τ φ x else φ x) (Set.Ici 0) := by
  intro τ₀ hτ₀
  rw [Set.mem_Ici] at hτ₀
  have hK : IsCompact (Set.Icc (0 : ℝ) (τ₀ + 1) ×ˢ Metric.closedBall (0 : E) 1) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : E) 1)
  have hF_cont : Continuous fun p : ℝ × E ↦ φ (x + p.1 • p.2) :=
    hφ.comp (continuous_const.add (continuous_fst.smul continuous_snd))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  set μ₁ : Measure E := (volume (Metric.ball (0 : E) 1))⁻¹ • volume.restrict (Metric.ball (0 : E) 1)
  have hfin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simp only [μ₁, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    by_cases h0 : volume (Metric.ball (0 : E) 1) = 0
    · simp [h0]
    · rw [ENNReal.inv_mul_cancel h0 measure_ball_lt_top.ne]; exact ENNReal.one_lt_top
  have hcont_Icc : ContinuousOn (fun τ : ℝ ↦ ∫ z, φ (x + τ • z) ∂μ₁) (Set.Icc 0 (τ₀ + 1)) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : E ↦ C)
      (fun τ _ ↦ (hφ.comp (continuous_const.add
        (continuous_const.smul continuous_id))).aestronglyMeasurable)
      (fun τ hτ ↦ ?_) (integrable_const C)
      (ae_of_all _ fun z ↦ (hφ.comp (continuous_const.add
        (continuous_id.smul continuous_const))).continuousOn)
    filter_upwards [Measure.ae_smul_measure_le _ (ae_restrict_mem measurableSet_ball)] with z hz
    exact hC (τ, z) ⟨hτ, Metric.ball_subset_closedBall hz⟩
  have heq : Set.EqOn (fun τ : ℝ ↦ ∫ z, φ (x + τ • z) ∂μ₁)
      (fun τ ↦ if 0 < τ then ballAverage volume τ φ x else φ x)
      (Set.Icc 0 (τ₀ + 1)) := fun τ hτ ↦ by
    dsimp only
    split_ifs with hpos
    · rw [ballAverage_eq_average_unitBall hpos, MeasureTheory.setAverage_eq']
    · have h0 : τ = 0 := le_antisymm (not_lt.mp hpos) hτ.1
      subst h0
      simp only [zero_smul, add_zero]
      rw [show (∫ _ : E, φ x ∂μ₁) = ⨍ _ in Metric.ball (0 : E) 1, φ x ∂volume by
        rw [MeasureTheory.setAverage_eq']]
      exact setAverage_const
        (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
        measure_ball_lt_top.ne (φ x)
  have hmem : Set.Icc (0 : ℝ) (τ₀ + 1) ∈ 𝓝[Set.Ici 0] τ₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (τ₀ + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith), fun τ ⟨h1, h2⟩ ↦ ?_⟩
    exact ⟨Set.mem_Ici.mp h2, (Set.mem_Iio.mp h1).le⟩
  exact ((hcont_Icc.congr heq.symm) τ₀ ⟨hτ₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- If `φ : E → ℝ` is continuous, then `τ ↦ ballAverage volume τ φ x` is continuous on `(0, ∞)`
for every center `x : E`. -/
theorem continuousOn_ballAverage_Ioi {φ : E → ℝ} (hφ : Continuous φ) (x : E) :
    ContinuousOn (fun τ ↦ ballAverage volume τ φ x) (Set.Ioi 0) :=
  ((continuousOn_if_pos_ballAverage hφ x).mono Set.Ioi_subset_Ici_self).congr fun _ hτ ↦
    (ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hτ) h).symm

/-- Lebesgue differentiation at the center for continuous functions: if `φ : E → ℝ` is continuous,
then `ballAverage volume τ φ x → φ x` as `τ → 0⁺`. -/
theorem tendsto_ballAverage_nhdsWithin_zero_right {φ : E → ℝ} (hφ : Continuous φ) (x : E) :
    Tendsto (fun τ ↦ ballAverage volume τ φ x) (𝓝[>] 0) (𝓝 (φ x)) := by
  have h0 : ContinuousWithinAt
      (fun τ ↦ if 0 < τ then ballAverage volume τ φ x else φ x) (Set.Ici 0) 0 :=
    continuousOn_if_pos_ballAverage hφ x 0 (Set.mem_Ici.mpr le_rfl)
  have h1 : Tendsto (fun τ ↦ if 0 < τ then ballAverage volume τ φ x else φ x)
      (𝓝[>] 0) (𝓝 (φ x)) := by
    have ht : Tendsto (fun τ ↦ if 0 < τ then ballAverage volume τ φ x else φ x)
        (𝓝[Set.Ici 0] 0) (𝓝 (if (0 : ℝ) < 0 then ballAverage volume 0 φ x else φ x)) := h0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)] at ht
    exact ht.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hτ) h

/-- A continuous function `φ : E → ℝ` belongs to `L^∞(E)` with respect to Lebesgue–Haar measure if
and only if it is uniformly bounded on `E`. -/
theorem memLp_top_iff_exists_abs_le {φ : E → ℝ} (hφ : Continuous φ) :
    MemLp φ ⊤ volume ↔ ∃ M ≥ 0, ∀ y : E, |φ y| ≤ M := by
  constructor
  · intro hLp
    refine ⟨(eLpNorm φ ⊤ (volume : Measure E)).toReal, ENNReal.toReal_nonneg, fun y ↦ ?_⟩
    have hae : ∀ᵐ z ∂(volume : Measure E), ‖φ z‖ ≤ (eLpNorm φ ⊤ (volume : Measure E)).toReal :=
      (ae_le_eLpNormEssSup (f := φ) (μ := (volume : Measure E))).mono fun z hz ↦ by
        rw [← eLpNorm_exponent_top hLp.aestronglyMeasurable] at hz
        have h1 := ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hz
        rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] at h1
    by_contra! hgt
    have hpos : 0 < volume {z : E | (eLpNorm φ ⊤ (volume : Measure E)).toReal < |φ z|} :=
      (isOpen_lt continuous_const hφ.abs).measure_pos volume ⟨y, hgt⟩
    have hnull : volume {z : E | ¬‖φ z‖ ≤ (eLpNorm φ ⊤ (volume : Measure E)).toReal} = 0 := by
      rwa [ae_iff] at hae
    have hsub : {z : E | (eLpNorm φ ⊤ (volume : Measure E)).toReal < |φ z|} ⊆
        {z : E | ¬‖φ z‖ ≤ (eLpNorm φ ⊤ (volume : Measure E)).toReal} := fun z hz ↦ by
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, not_le]; exact hz
    exact (hpos.trans_le (measure_mono hsub)).ne' hnull
  · rintro ⟨M, -, hM⟩
    exact memLp_top_of_bound hφ.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)

/-! ### Fubini ball-average representation of the Cauchy heat potential -/

/-- Unit-mass normalization of the Gaussian ball-average weight:
`(2 * ω_n / π ^ (n / 2)) * ∫_0^∞ exp(-z^2) * z ^ (n + 1) dz = 1`. -/
theorem integral_exp_neg_sq_mul_pow_finrank_add_one :
    (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1)) = 1 := by
  have hn_nonneg : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hint : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) =
      (1 / 2) * Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    have hcongr : Set.EqOn
        (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1))
        (fun z : ℝ ↦ z ^ ((Module.finrank ℝ E : ℝ) + 1) * Real.exp (-z ^ (2 : ℝ)))
        (Set.Ioi 0) := fun z _ ↦ by
      dsimp only; rw [Real.rpow_two, ← Nat.cast_add_one, Real.rpow_natCast, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_rpow two_pos (by linarith)]
    congr 2; ring
  have hgam : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [mul_div_assoc, volume_real_unitBall_div_pi_rpow, hint]
  field_simp [hgam.ne']

/-- Rescaled unit-Gaussian integral form of `TauCeti.heatCauchyPotential`. -/
private theorem heatCauchyPotential_eq_pi_rpow_mul_integral (φ : E → ℝ) (t : ℝ) (x : E) :
    heatCauchyPotential φ t x = Real.pi ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ u : E, Real.exp (-‖u‖ ^ 2) * φ (x + √(4 * t) • u) := by
  set n := Module.finrank ℝ E
  set c := √(4 * t)
  rw [heatCauchyPotential_def]
  simp_rw [smul_eq_mul]
  rw [← integral_neg_eq_self (fun y : E ↦ heatKernel 1 y * φ (x - √t • y)) volume]
  have hsub := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
    (fun u : E ↦ heatKernel 1 ((2 : ℝ) • u) * φ (x + c • u)) (R := 2) (by norm_num)
  have hcongr : (fun y : E ↦ heatKernel 1 (-y) * φ (x - √t • -y)) =
      fun y : E ↦ heatKernel 1 ((2 : ℝ) • ((2 : ℝ)⁻¹ • y)) * φ (x + c • ((2 : ℝ)⁻¹ • y)) := by
    ext y
    have hcs : c • ((2 : ℝ)⁻¹ • y) = √t • y := by
      rw [smul_smul]; congr 1; simp only [c]
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]; ring
    rw [heatKernel_neg, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0), smul_neg, sub_neg_eq_add, hcs]
  rw [hcongr, hsub, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1; ext u; rw [heatKernel_apply]
  have hnorm : -‖(2 : ℝ) • u‖ ^ 2 / (4 * 1) = -‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
  have hconst : (2 : ℝ) ^ n * (4 * Real.pi * 1) ^ (-(n : ℝ) / 2) = Real.pi ^ (-(n : ℝ) / 2) := by
    rw [mul_one, show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
      Real.mul_rpow (by norm_num) Real.pi_pos.le, ← Real.rpow_natCast 2 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((2 : ℕ) * (-(n : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      convert Real.rpow_zero (2 : ℝ); push_cast; ring
    rw [Real.rpow_natCast 2 n] at hexp
    calc (2 : ℝ) ^ n * ((2 : ℝ) ^ ((2 : ℕ) * (-(n : ℝ) / 2)) * Real.pi ^ (-(n : ℝ) / 2))
        = ((2 : ℝ) ^ n * (2 : ℝ) ^ ((2 : ℕ) * (-(n : ℝ) / 2))) *
            Real.pi ^ (-(n : ℝ) / 2) := by ring
      _ = Real.pi ^ (-(n : ℝ) / 2) := by rw [hexp, one_mul]
  rw [hnorm]
  calc (2 : ℝ) ^ n * ((4 * Real.pi * 1) ^ (-(n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2) * φ (x + c • u))
      = ((2 : ℝ) ^ n * (4 * Real.pi * 1) ^ (-(n : ℝ) / 2)) *
          (Real.exp (-‖u‖ ^ 2) * φ (x + c • u)) := by ring
    _ = Real.pi ^ (-(n : ℝ) / 2) * (Real.exp (-‖u‖ ^ 2) * φ (x + c • u)) := by rw [hconst]

/-- **Fubini ball-average representation of the Cauchy heat potential.** For any measurable datum
`φ : E → ℝ` bounded in absolute value by `M ≥ 0`, every positive time `t > 0`, and every `x : E`,
`heatCauchyPotential φ t x` equals the Gaussian radial average of
`ballAverage volume (√(4 * t) * z) φ x` over `z ∈ (0, ∞)`. -/
theorem heatCauchyPotential_eq_integral_ballAverage {φ : E → ℝ} {M t : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (ht : 0 < t) (x : E) :
    heatCauchyPotential φ t x =
      (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
            ballAverage volume (√(4 * t) * z) φ x := by
  set n := Module.finrank ℝ E
  set c := √(4 * t)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  set ψ : E → ℝ := fun u ↦ φ (x + c • u)
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hsmul_ac : Measure.map (fun u : E ↦ c • u) (volume : Measure E) ≪ volume := by
      rw [Measure.map_addHaar_smul (volume : Measure E) hc.ne']
      exact Measure.smul_absolutelyContinuous
    have hqmp_smul : QuasiMeasurePreserving (fun u : E ↦ c • u) (volume : Measure E) volume :=
      ⟨(continuous_const_smul c).measurable.aemeasurable, hsmul_ac⟩
    exact hφ.comp_quasiMeasurePreserving
      ((measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving.comp hqmp_smul)
  set F : E × ℝ → ℝ :=
    {p : E × ℝ | ‖p.1‖ < p.2}.indicator fun p ↦ 2 * p.2 * Real.exp (-p.2 ^ 2) * ψ p.1
  have hS_meas : MeasurableSet {p : E × ℝ | ‖p.1‖ < p.2} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd).measurableSet
  have hF_meas : AEStronglyMeasurable F ((volume : Measure E).prod ν) := by
    have h1 : Continuous fun p : E × ℝ ↦ 2 * p.2 * Real.exp (-p.2 ^ 2) := by fun_prop
    exact (h1.aestronglyMeasurable.mul hψ_meas.comp_fst).indicator hS_meas
  have hF_int : Integrable F ((volume : Measure E).prod ν) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
    · have hslice : (fun z : ℝ ↦ F (u, z)) =
          (Set.Ioi ‖u‖).indicator (fun z ↦ (2 * z * Real.exp (-z ^ 2)) * ψ u) := by
        ext z; simp [F, Set.indicator_apply]
      rw [hslice]
      exact ((integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_Ioi_two_mul_exp_neg_sq (norm_nonneg u)).mul_const (ψ u))).integrableOn
    · have hgauss_int : Integrable (fun u : E ↦ Real.exp (-‖u‖ ^ 2) * M) volume := by
        have hK := ((integrable_heatKernel (E := E) (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
          (Real.pi ^ ((n : ℝ) / 2))).mul_const M
        refine hK.congr (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hpi_pos : 0 < Real.pi ^ ((n : ℝ) / 2) := by positivity
        rw [heatKernel_apply, show (4 : ℝ) * Real.pi * (1 / 4) = Real.pi by ring,
          show -‖u‖ ^ 2 / (4 * (1 / 4)) = -‖u‖ ^ 2 by ring, neg_div, Real.rpow_neg Real.pi_pos.le]
        change Real.pi ^ ((n : ℝ) / 2) * ((Real.pi ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-‖u‖ ^ 2)) * M =
          Real.exp (-‖u‖ ^ 2) * M
        rw [← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul]
      refine hgauss_int.mono hF_meas.norm.integral_prod_right' (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hM0),
        ← integral_Ioi_two_mul_exp_neg_sq (norm_nonneg u), ← integral_mul_const]
      have hdom_int : Integrable
          (fun z : ℝ ↦ (Set.Ioi ‖u‖).indicator (fun z ↦ 2 * z * Real.exp (-z ^ 2)) z * M) ν := by
        have hi := (integrable_indicator_iff measurableSet_Ioi).mpr
          ((integrableOn_Ioi_two_mul_exp_neg_sq (norm_nonneg u)).mul_const M)
        refine hi.integrableOn.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
        by_cases huz : ‖u‖ < z <;> simp [huz]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Set.mem_Ioi] at hz
      by_cases huz : ‖u‖ < z
      · simp only [F, Set.indicator_of_mem (show (u, z) ∈ {p : E × ℝ | ‖p.1‖ < p.2} from huz),
          Set.indicator_of_mem (Set.mem_Ioi.mpr huz), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * z * Real.exp (-z ^ 2))]
        exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
      · simp only [F, Set.indicator_of_notMem (show (u, z) ∉ {p : E × ℝ | ‖p.1‖ < p.2} from huz),
          Set.indicator_of_notMem (show z ∉ Set.Ioi ‖u‖ from huz), norm_zero, zero_mul]
        exact le_rfl
  have hswap : (∫ u : E, ∫ z, F (u, z) ∂ν) = ∫ z, (∫ u : E, F (u, z)) ∂ν :=
    (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hlhs : (∫ u : E, ∫ z, F (u, z) ∂ν) = ∫ u : E, Real.exp (-‖u‖ ^ 2) * ψ u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have h1 : (fun z : ℝ ↦ F (u, z)) =
        fun z : ℝ ↦ (Set.Ioi ‖u‖).indicator (fun z ↦ 2 * z * Real.exp (-z ^ 2)) z * ψ u := by
      ext z; by_cases huz : ‖u‖ < z <;> simp [F, huz]
    rw [h1, integral_mul_const, integral_Ioi_two_mul_exp_neg_sq (norm_nonneg u)]
  have hrhs : (∫ z, (∫ u : E, F (u, z)) ∂ν) =
      ∫ z in Set.Ioi (0 : ℝ), 2 * volume.real (Metric.ball (0 : E) 1) *
        (Real.exp (-z ^ 2) * z ^ (n + 1) * ballAverage volume (c * z) φ x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [Set.mem_Ioi] at hz
    have h1 : (fun u : E ↦ F (u, z)) =
        (Metric.ball (0 : E) z).indicator (fun u ↦ 2 * z * Real.exp (-z ^ 2) * ψ u) := by
      ext u; by_cases huz : ‖u‖ < z <;> simp [F, huz, Metric.mem_ball, dist_zero_right]
    have hball_int : ∫ u in Metric.ball (0 : E) z, ψ u =
        z ^ n * volume.real (Metric.ball (0 : E) 1) * ballAverage volume (c * z) φ x := by
      have hsc := (volume : Measure E).setIntegral_comp_smul_of_pos ψ (Metric.ball 0 1) hz
      rw [smul_unitBall_eq_ball hz, smul_eq_mul] at hsc
      have hsc' : ∫ u in Metric.ball (0 : E) z, ψ u =
          z ^ n * ∫ w in Metric.ball (0 : E) 1, ψ (z • w) := by
        rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hz.ne'), one_mul]
      have havg : ∫ w in Metric.ball (0 : E) 1, ψ (z • w) =
          volume.real (Metric.ball (0 : E) 1) * ballAverage volume (c * z) φ x := by
        rw [ballAverage_eq_average_unitBall (mul_pos hc hz),
          MeasureTheory.setAverage_eq, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ volume_real_unitBall_pos.ne', one_mul]
        exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by simp only [ψ, smul_smul]
      rw [hsc', havg, mul_assoc]
    rw [h1, integral_indicator measurableSet_ball, integral_const_mul, hball_int]
    ring
  rw [heatCauchyPotential_eq_pi_rpow_mul_integral φ t x, ← hlhs, hswap, hrhs,
    integral_const_mul, neg_div, Real.rpow_neg Real.pi_pos.le]
  ring

/-! ### Orthogonal invariance and general derivative decay for the heat potential -/

/-- Commutation of `TauCeti.heatCauchyPotential` with linear isometry equivalences of `E`. -/
theorem heatCauchyPotential_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (φ : E → ℝ) (t : ℝ)
    (x : E) :
    heatCauchyPotential (φ ∘ U) t x = heatCauchyPotential φ t (U x) := by
  rw [heatCauchyPotential_def, heatCauchyPotential_def]
  have hcongr : (fun y : E ↦ heatKernel 1 y • (φ ∘ U) (x - √t • y)) =
      fun y : E ↦ heatKernel 1 (U y) • φ (U x - √t • U y) := by
    ext y; simp [heatKernel_apply, map_sub, map_smul]
  rw [hcongr]
  exact U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    fun z ↦ heatKernel 1 z • φ (U x - √t • z)

/-- Radial preservation of `TauCeti.heatCauchyPotential`: if the initial datum depends only on the
norm, then every time slice depends only on the norm. -/
theorem heatCauchyPotential_radial_of_norm_eq (φ₀ : ℝ → ℝ) (t : ℝ) {x₁ x₂ : E}
    (h : ‖x₁‖ = ‖x₂‖) :
    heatCauchyPotential (fun y ↦ φ₀ ‖y‖) t x₁ = heatCauchyPotential (fun y ↦ φ₀ ‖y‖) t x₂ := by
  let U : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (x₁ - x₂))ᗮ
  have hU : U x₁ = x₂ := Submodule.reflection_sub h
  have hcomp : (fun y : E ↦ φ₀ ‖y‖) ∘ U = fun y : E ↦ φ₀ ‖y‖ := by ext y; simp
  rw [← hU, ← heatCauchyPotential_comp_linearIsometryEquiv, hcomp]

/-- Scale-invariant spatial gradient bound for the Cauchy heat potential of bounded measurable
initial data: `‖∇_x u(t, x)‖ ≤ c * M / √t` for `t > 0`, with `c > 0` depending only on `E`. -/
theorem exists_norm_gradient_heatCauchyPotential_le :
    ∃ c > 0, ∀ {φ : E → ℝ} {M : ℝ},
      AEStronglyMeasurable φ volume → 0 ≤ M → (∀ y, |φ y| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x : E,
        DifferentiableAt ℝ (heatCauchyPotential φ t) x ∧
          ‖gradient (heatCauchyPotential φ t) x‖ ≤ c * M / √t := by
  obtain ⟨c, hc0, hc⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 1 (α := 0) le_rfl
  refine ⟨c, hc0, fun {φ M} _ hM0 hM {t} ht x ↦ ?_⟩
  have hM' : ∀ᵐ y ∂volume, ‖φ y‖ ≤ M :=
    ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have heq : heatCauchyPotential φ t = heatKernel t ⋆ φ :=
    heatCauchyPotential_eq_convolution_fun φ ht
  refine ⟨heq ▸ (contDiff_heatKernel_convolution ht hM').differentiable (by simp) x, ?_⟩
  have hgrad : ‖gradient (heatCauchyPotential φ t) x‖ =
      ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ φ) x‖ := by
    rw [← LinearIsometryEquiv.norm_map (toDual ℝ E), toDual_gradient, heq, norm_iteratedFDeriv_one]
  have hker : ∫ z : E, ‖iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z‖ ≤ c * (√t)⁻¹ := by
    have h1 := hc t ht
    simp only [Real.rpow_zero, mul_one, zero_sub, Nat.cast_one] at h1
    rwa [neg_div, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at h1
  rw [hgrad]
  calc ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ φ) x‖
      ≤ (∫ z : E, ‖iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z‖) * M :=
          norm_iteratedFDeriv_heatKernel_convolution_le ht hM' 1 x
    _ ≤ (c * (√t)⁻¹) * M := mul_le_mul_of_nonneg_right hker hM0
    _ = c * M / √t := by ring

/-- Scale-invariant time-derivative bound for the Cauchy heat potential of bounded measurable
initial data: `|∂_t u(t, x)| ≤ C * M / t` for `t > 0`, with `C > 0` depending only on `E`. -/
theorem exists_abs_deriv_time_heatCauchyPotential_le :
    ∃ C > 0, ∀ {φ : E → ℝ} {M : ℝ},
      AEStronglyMeasurable φ volume → 0 ≤ M → (∀ y, |φ y| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x : E,
        DifferentiableAt ℝ (fun s ↦ heatCauchyPotential φ s x) t ∧
          |deriv (fun s ↦ heatCauchyPotential φ s x) t| ≤ C * M / t := by
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 2 (α := 0) le_rfl
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set C : ℝ := max (n * C₂) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {φ M} _ hM0 hM {t} ht x ↦ ?_⟩
  have hM' : ∀ᵐ y ∂volume, ‖φ y‖ ≤ M :=
    ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have hdt := hasDerivAt_heatCauchyPotential_of_ae_norm_le hM' ht x
  refine ⟨hdt.differentiableAt, ?_⟩
  rw [hdt.deriv, ← Real.norm_eq_abs, heatCauchyPotential_eq_convolution_fun φ ht]
  have hlap : ‖Δ (heatKernel t ⋆ φ) x‖ ≤ n * ‖iteratedFDeriv ℝ 2 (heatKernel t ⋆ φ) x‖ := by
    have h1 := norm_laplacian_le (heatKernel t ⋆ φ) x
    rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at h1
  have hker : ∫ z : E, ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z‖ ≤ C₂ * t⁻¹ := by
    have h1 := hC₂ t ht
    simp only [Real.rpow_zero, mul_one, zero_sub, Nat.cast_ofNat] at h1
    rwa [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one] at h1
  calc ‖Δ (heatKernel t ⋆ φ) x‖
      ≤ n * ‖iteratedFDeriv ℝ 2 (heatKernel t ⋆ φ) x‖ := hlap
    _ ≤ n * ((∫ z : E, ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z‖) * M) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_heatKernel_convolution_le ht hM' 2 x) hn
    _ ≤ n * ((C₂ * t⁻¹) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hker hM0) hn
    _ = (n * C₂) * (M / t) := by ring
    _ ≤ C * (M / t) := mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hM0 ht.le)
    _ = C * M / t := by ring

end Basic

/-! ### Radial integral representations, differential equation, and ball-average derivative bound -/

section Nontrivial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Unit-mass normalization of the radial Gaussian kernel:
`(dim E * ω_n / π ^ (dim E / 2)) * ∫_0^∞ exp(-z^2) * z ^ (dim E - 1) dz = 1`. -/
theorem integral_exp_neg_sq_mul_pow_finrank_sub_one :
    ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
        Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1)) = 1 := by
  have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn_real : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn_pos
  have hint : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) =
      (1 / 2) * Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
    have hcongr : Set.EqOn
        (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1))
        (fun z : ℝ ↦ z ^ ((Module.finrank ℝ E : ℝ) - 1) * Real.exp (-z ^ (2 : ℝ)))
        (Set.Ioi 0) := fun z _ ↦ by
      dsimp only; rw [Real.rpow_two, ← Nat.cast_pred hn_pos, Real.rpow_natCast, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_rpow two_pos (by linarith)]
    congr 2; ring
  have hgam0 : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hgam1 : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) =
      ((Module.finrank ℝ E : ℝ) / 2) * Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  rw [mul_div_assoc, volume_real_unitBall_div_pi_rpow, hgam1, hint]
  field_simp [hn_real.ne', hgam0.ne']

/-- Polar-coordinate decomposition of the integral of a continuous function over `Metric.ball 0 τ`
into a radial interval integral of spherical integrals against `(volume : Measure E).toSphere`. -/
private theorem setIntegral_ball_zero_eq_spherical {ψ : E → ℝ} {τ : ℝ}
    (hψ : ContinuousOn ψ (Metric.closedBall (0 : E) τ)) (hτ : 0 < τ) :
    ∫ y in Metric.ball (0 : E) τ, ψ y =
      ∫ r in (0 : ℝ)..τ, r ^ (Module.finrank ℝ E - 1) *
        ∫ ω, ψ (r • (ω : E)) ∂(volume : Measure E).toSphere := by
  set n := Module.finrank ℝ E
  set σ := (volume : Measure E).toSphere
  set ρ := Measure.volumeIoiPow (n - 1)
  set g : E → ℝ := (Metric.ball (0 : E) τ).indicator ψ
  set G : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ :=
    fun p ↦ (Set.Iio τ).indicator (fun r : ℝ ↦ ψ (r • (p.1 : E))) (p.2 : ℝ)
  have hcomp : G ∘ homeomorphUnitSphereProd E = fun y : ({(0 : E)}ᶜ : Set E) ↦ g y.val := by
    ext y
    have hy_eq : ((homeomorphUnitSphereProd E y).2 : ℝ) •
        (((homeomorphUnitSphereProd E y).1 : Metric.sphere (0 : E) 1) : E) = y.val := by
      have hsymm := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply y)
      rwa [homeomorphUnitSphereProd_symm_apply_coe] at hsymm
    have hmem : ((homeomorphUnitSphereProd E y).2 : ℝ) ∈ Set.Iio τ ↔
        (y : E) ∈ Metric.ball (0 : E) τ := by
      rw [Set.mem_Iio, homeomorphUnitSphereProd_apply_snd_coe, Metric.mem_ball, dist_zero_right]
    by_cases h : (y : E) ∈ Metric.ball (0 : E) τ
    · simp only [Function.comp_apply, G, g, Set.indicator_of_mem (hmem.mpr h),
        Set.indicator_of_mem h, hy_eq]
    · simp only [Function.comp_apply, G, g, Set.indicator_of_notMem (mt hmem.mp h),
        Set.indicator_of_notMem h]
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hψ.integrableOn_compact (isCompact_closedBall 0 τ)).mono_set
      Metric.ball_subset_closedBall
  have hG_int : Integrable G (σ.prod ρ) := by
    rw [← (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (homeomorphUnitSphereProd E).measurableEmbedding, hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp
      hg_int.integrableOn
  have h1 : ∫ y in Metric.ball (0 : E) τ, ψ y = ∫ p, G p ∂(σ.prod ρ) := by
    rw [← integral_indicator measurableSet_ball,
      ← restrict_compl_singleton (μ := (volume : Measure E)) (0 : E),
      ← integral_subtype_comap (measurableSet_singleton (0 : E)).compl g]
    change ∫ y : ({(0 : E)}ᶜ : Set E), (fun z : ({(0 : E)}ᶜ : Set E) ↦ g z.val) y
      ∂(volume : Measure E).comap Subtype.val = _
    rw [← hcomp]
    exact (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
      (homeomorphUnitSphereProd E).measurableEmbedding G
  rw [h1, integral_prod_symm G hG_int]
  set H : ℝ → ℝ := (Set.Iio τ).indicator fun r : ℝ ↦ ∫ ω, ψ (r • (ω : E)) ∂σ
  have hslice : ∀ r : Set.Ioi (0 : ℝ), (∫ ω, G (ω, r) ∂σ) = H r.val := fun r ↦ by
    by_cases hr : (r : ℝ) < τ
    · simp [G, H, Set.mem_Iio.mpr hr]
    · simp [G, H, show (r : ℝ) ∉ Set.Iio τ from hr]
  simp_rw [hslice]
  simp only [ρ, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi (fun a : ℝ ↦ Real.toNNReal (a ^ (n - 1)) • H a)]
  have hcongr_Ioi : Set.EqOn
      (fun a : ℝ ↦ Real.toNNReal (a ^ (n - 1)) • H a)
      ((Set.Iio τ).indicator fun a : ℝ ↦ a ^ (n - 1) * ∫ ω, ψ (a • (ω : E)) ∂σ)
      (Set.Ioi 0) := fun a ha ↦ by
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ha.out.le _), smul_eq_mul]
    by_cases haτ : a < τ
    · simp [H, Set.mem_Iio.mpr haτ]
    · simp [H, show a ∉ Set.Iio τ from haτ]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi,
    setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le]

/-- Radial integral formula for `TauCeti.ballAverage` at the origin: for `φ₀` continuous on
`[0, ∞)` and `τ > 0`,
`ballAverage volume τ (fun y ↦ φ₀ ‖y‖) 0 = (dim E / τ ^ dim E) * ∫_0^τ φ₀ r * r ^ (dim E - 1) dr`.
-/
theorem ballAverage_norm_zero_eq {φ₀ : ℝ → ℝ} (hφ₀ : ContinuousOn φ₀ (Set.Ici 0))
    {τ : ℝ} (hτ : 0 < τ) :
    ballAverage volume τ (fun y : E ↦ φ₀ ‖y‖) 0 =
      ((Module.finrank ℝ E : ℝ) / τ ^ Module.finrank ℝ E) *
        ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (Module.finrank ℝ E - 1) := by
  have hcont : ContinuousOn (fun y : E ↦ φ₀ ‖y‖) (Metric.closedBall (0 : E) τ) :=
    (hφ₀.comp_continuous continuous_norm fun y ↦ norm_nonneg y).continuousOn
  rw [ballAverage_eq_div_of_pos hτ,
    setIntegral_ball_zero_eq_spherical hcont hτ]
  have hint_eq : (∫ r in (0 : ℝ)..τ, r ^ (Module.finrank ℝ E - 1) *
      ∫ ω, φ₀ ‖r • (ω : E)‖ ∂(volume : Measure E).toSphere) =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1)) *
        ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (Module.finrank ℝ E - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hτ.le] at hr
    have hnorm : ∀ ω : Metric.sphere (0 : E) 1, ‖r • (ω : E)‖ = r := fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, mem_sphere_zero_iff_norm.mp ω.property,
        mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ]
    ring
  rw [hint_eq]
  field_simp [volume_real_unitBall_pos.ne', pow_ne_zero (Module.finrank ℝ E) hτ.ne']

/-- Radial ordinary differential equation for `TauCeti.ballAverage` at the origin: for `φ₀`
continuous on `[0, ∞)` and `τ > 0`, `H(τ) = ballAverage volume τ (fun y ↦ φ₀ ‖y‖) 0` satisfies
`H'(τ) = -(dim E / τ) * H(τ) + (dim E / τ) * φ₀(τ)`. -/
theorem hasDerivAt_ballAverage_norm_zero {φ₀ : ℝ → ℝ} (hφ₀ : ContinuousOn φ₀ (Set.Ici 0))
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ ballAverage volume s (fun y : E ↦ φ₀ ‖y‖) 0)
      (-((Module.finrank ℝ E : ℝ) / τ) *
          ballAverage volume τ (fun y : E ↦ φ₀ ‖y‖) 0 +
        ((Module.finrank ℝ E : ℝ) / τ) * φ₀ τ) τ := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  set g : ℝ → ℝ := fun r ↦ φ₀ r * r ^ (n - 1)
  have hg_cont : ContinuousOn g (Set.Ici 0) := hφ₀.mul (continuous_pow (n - 1)).continuousOn
  have hg_int : IntervalIntegrable g volume 0 τ :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hτ.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hF_deriv : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) (g τ) τ :=
    intervalIntegral.integral_hasDerivAt_right hg_int
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hg_cont.mono Set.Ioi_subset_Ici_self) τ hτ)
      (hg_cont.continuousAt (Ici_mem_nhds hτ))
  have hpow_ne : τ ^ n ≠ 0 := pow_ne_zero n hτ.ne'
  have hτn : τ ^ n = τ ^ (n - 1) * τ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
  have hinv_deriv : HasDerivAt (fun r : ℝ ↦ (n : ℝ) / r ^ n)
      (-((n : ℝ) / τ) * ((n : ℝ) / τ ^ n)) τ := by
    refine (((hasDerivAt_const τ (n : ℝ)).div (hasDerivAt_pow n τ) hpow_ne)).congr_deriv ?_
    field_simp [hτ.ne', hpow_ne]; rw [hτn]; ring
  have heq : (fun r : ℝ ↦ ((n : ℝ) / r ^ n) * ∫ s in (0 : ℝ)..r, g s) =ᶠ[𝓝 τ]
      fun s ↦ ballAverage volume s (fun y : E ↦ φ₀ ‖y‖) 0 := by
    filter_upwards [Ioi_mem_nhds hτ] with r hr using (ballAverage_norm_zero_eq hφ₀ hr).symm
  refine ((hinv_deriv.mul hF_deriv).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [ballAverage_norm_zero_eq hφ₀ hτ]
  simp only [g]; field_simp [hτ.ne', hpow_ne]; rw [hτn]; ring

/-- Converse radial reconstruction identity: if `G` is continuous on `[0, ∞)` and differentiable on
`(0, ∞)`, and `φ₀` is continuous on `[0, ∞)` with `φ₀ r = (r / dim E) * deriv G r + G r` for all
`r > 0`, then `ballAverage volume τ (fun y ↦ φ₀ ‖y‖) 0 = G τ` for every `τ > 0`. -/
theorem ballAverage_norm_zero_eq_of_radial_ode {G φ₀ : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Ici 0))
    (hG_diff : ∀ r > 0, DifferentiableAt ℝ G r)
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hode : ∀ r > 0, φ₀ r = (r / (Module.finrank ℝ E : ℝ)) * deriv G r + G r)
    {τ : ℝ} (hτ : 0 < τ) :
    ballAverage volume τ (fun y : E ↦ φ₀ ‖y‖) 0 = G τ := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set H : ℝ → ℝ := fun r ↦ r ^ n * G r
  have hH_cont : ContinuousOn H (Set.Icc 0 τ) :=
    (continuous_pow n).continuousOn.mul (hG_cont.mono Set.Icc_subset_Ici_self)
  have hH_deriv : ∀ r ∈ Set.Ioo 0 τ,
      HasDerivAt H ((n : ℝ) * (φ₀ r * r ^ (n - 1))) r := fun r hr ↦ by
    refine ((hasDerivAt_pow n r).mul (hG_diff r hr.1).hasDerivAt).congr_deriv ?_
    rw [hode r hr.1]
    have hrn : r * r ^ (n - 1) = r ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
    field_simp [hn_ne]; rw [← hrn]; ring
  have h_int : IntervalIntegrable (fun r : ℝ ↦ (n : ℝ) * (φ₀ r * r ^ (n - 1))) volume 0 τ :=
    (((hφ₀_cont.mul (continuous_pow (n - 1)).continuousOn).const_mul (n : ℝ)).mono
      (by rw [Set.uIcc_of_le hτ.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hτ.le hH_cont hH_deriv h_int
  simp only [H, zero_pow hn_pos.ne', zero_mul, sub_zero] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [ballAverage_norm_zero_eq hφ₀_cont hτ]
  calc ((n : ℝ) / τ ^ n) * ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (n - 1)
      = ((n : ℝ) * ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (n - 1)) / τ ^ n := by ring
    _ = (τ ^ n * G τ) / τ ^ n := by rw [hftc]
    _ = G τ := mul_div_cancel_left₀ (G τ) (pow_ne_zero n hτ.ne')

/-- Radial Gaussian formula for `TauCeti.heatCauchyPotential` at the origin: for `φ₀` continuous and
bounded by `M ≥ 0` on `[0, ∞)` and `t > 0`, `heatCauchyPotential (fun y ↦ φ₀ ‖y‖) t 0` equals
`(dim E * ω_n / π ^ (dim E / 2)) * ∫_0^∞ exp(-z^2) * z ^ (dim E - 1) * φ₀(√(4t) z) dz`. -/
theorem heatCauchyPotential_norm_zero_eq {φ₀ : ℝ → ℝ} {M t : ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Ici 0)) (hM0 : 0 ≤ M) (hM : ∀ r ≥ 0, |φ₀ r| ≤ M)
    (ht : 0 < t) :
    heatCauchyPotential (fun y : E ↦ φ₀ ‖y‖) t 0 =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * φ₀ (√(4 * t) * z) := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  set c := √(4 * t)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set φ : E → ℝ := fun y ↦ φ₀ ‖y‖
  have hφ_cont : Continuous φ := hφ₀.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hφ_bound : ∀ y : E, |φ y| ≤ M := fun y ↦ hM ‖y‖ (norm_nonneg y)
  rw [heatCauchyPotential_eq_integral_ballAverage hφ_cont.aestronglyMeasurable hM0 hφ_bound ht 0]
  set g : ℝ → ℝ := fun r ↦ φ₀ r * r ^ (n - 1)
  set F : ℝ → ℝ := fun z ↦ z ^ n * ballAverage volume (c * z) φ 0
  have hF_zero : F 0 = 0 := by simp [F, zero_pow hn_pos.ne']
  have hF_eq : ∀ z > 0, F z = ((n : ℝ) / c ^ n) * ∫ r in (0 : ℝ)..(c * z), g r := fun z hz ↦ by
    simp only [F, g]
    rw [ballAverage_norm_zero_eq hφ₀ (mul_pos hc hz), mul_pow c z n]
    field_simp [hc.ne', hz.ne']; rfl
  have hg_cont : ContinuousOn g (Set.Ici 0) := hφ₀.mul (continuous_pow (n - 1)).continuousOn
  have hF_deriv : ∀ z > 0, HasDerivAt F ((n : ℝ) * z ^ (n - 1) * φ₀ (c * z)) z := fun z hz ↦ by
    have hcz : 0 < c * z := mul_pos hc hz
    have hg_int : IntervalIntegrable g volume 0 (c * z) :=
      (hg_cont.mono
        (by rw [Set.uIcc_of_le hcz.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    have h1 : HasDerivAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, g r) (g (c * z)) (c * z) :=
      intervalIntegral.integral_hasDerivAt_right hg_int
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
          (hg_cont.mono Set.Ioi_subset_Ici_self) (c * z) hcz)
        (hg_cont.continuousAt (Ici_mem_nhds hcz))
    have hlin : HasDerivAt (fun z : ℝ ↦ c * z) c z := by simpa using (hasDerivAt_id z).const_mul c
    have heq_nhds : (fun s : ℝ ↦ ((n : ℝ) / c ^ n) * ∫ r in (0 : ℝ)..(c * s), g r) =ᶠ[𝓝 z] F := by
      filter_upwards [Ioi_mem_nhds hz] with s hs using (hF_eq s hs).symm
    refine (((h1.comp z hlin).const_mul
      ((n : ℝ) / c ^ n)).congr_of_eventuallyEq heq_nhds.symm).congr_deriv ?_
    simp only [g]
    have hcn : c ^ n = c ^ (n - 1) * c := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
    rw [mul_pow c z (n - 1)]; field_simp [hc.ne']; rw [hcn]; ring
  have hF_cont : ContinuousWithinAt (fun z : ℝ ↦ Real.exp (-z ^ 2) * F z) (Set.Ici 0) 0 := by
    have hF_ext : ContinuousOn
        (fun z : ℝ ↦ z ^ n * (if 0 < c * z then ballAverage volume (c * z) φ 0 else φ 0))
        (Set.Ici 0) :=
      (continuous_pow n).continuousOn.mul
        ((continuousOn_if_pos_ballAverage hφ_cont 0).comp
          (continuous_const.mul continuous_id).continuousOn fun z hz ↦ mul_nonneg hc.le hz)
    have hF_eq_Ici : Set.EqOn
        (fun z : ℝ ↦ z ^ n * (if 0 < c * z then ballAverage volume (c * z) φ 0 else φ 0))
        F (Set.Ici 0) := fun z hz ↦ by
      rcases (Set.mem_Ici.mp hz).eq_or_lt with rfl | hz_pos
      · simp [F, zero_pow hn_pos.ne']
      · simp [F, mul_pos hc hz_pos]
    exact ((Real.continuous_exp.comp (continuous_pow 2).neg).continuousOn.mul
      (hF_ext.congr hF_eq_Ici.symm)) 0 (Set.mem_Ici.mpr le_rfl)
  set I₁ : ℝ → ℝ := fun z ↦ (n : ℝ) * (Real.exp (-z ^ 2) * z ^ (n - 1) * φ₀ (c * z))
  set I₂ : ℝ → ℝ := fun z ↦ 2 * (Real.exp (-z ^ 2) * z ^ (n + 1) * ballAverage volume (c * z) φ 0)
  have hI₁_int : IntegrableOn I₁ (Set.Ioi 0) volume := by
    refine ((integrableOn_Ioi_exp_neg_sq_mul_pow (n - 1)).const_mul ((n : ℝ) * M)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact continuousOn_const.mul
        ((((Real.continuous_exp.comp (continuous_pow 2).neg).mul
          (continuous_pow (n - 1))).continuousOn).mul
          (hφ₀.comp (continuous_const.mul continuous_id).continuousOn
            fun z hz ↦ mul_nonneg hc.le hz.out.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Set.mem_Ioi] at hz
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp only [I₁, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn0,
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (pow_nonneg hz.le _)]
      calc (n : ℝ) * (Real.exp (-z ^ 2) * z ^ (n - 1) * |φ₀ (c * z)|)
          ≤ (n : ℝ) * (Real.exp (-z ^ 2) * z ^ (n - 1) * M) := by
            gcongr; exact hM (c * z) (mul_nonneg hc.le hz.le)
        _ = (n : ℝ) * M * (Real.exp (-z ^ 2) * z ^ (n - 1)) := by ring
  have hI₂_int : IntegrableOn I₂ (Set.Ioi 0) volume := by
    refine ((integrableOn_Ioi_exp_neg_sq_mul_pow (n + 1)).const_mul (2 * M)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact continuousOn_const.mul
        ((((Real.continuous_exp.comp (continuous_pow 2).neg).mul
          (continuous_pow (n + 1))).continuousOn).mul
          ((continuousOn_ballAverage_Ioi hφ_cont 0).comp
            (continuous_const.mul continuous_id).continuousOn
            fun z hz ↦ mul_pos hc (Set.mem_Ioi.mp hz)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Set.mem_Ioi] at hz
      simp only [I₂, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (pow_nonneg hz.le _)]
      calc 2 * (Real.exp (-z ^ 2) * z ^ (n + 1) * |ballAverage volume (c * z) φ 0|)
          ≤ 2 * (Real.exp (-z ^ 2) * z ^ (n + 1) * M) := by
            gcongr; exact abs_ballAverage_le hφ_cont.aestronglyMeasurable hM0 hφ_bound 0 (c * z)
        _ = 2 * M * (Real.exp (-z ^ 2) * z ^ (n + 1)) := by ring
  have hprod_deriv : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2) * F s) (I₁ z - I₂ z) z := fun z hz ↦ by
    refine ((hasDerivAt_exp_neg_sq z).mul (hF_deriv z (Set.mem_Ioi.mp hz))).congr_deriv ?_
    simp only [F, I₁, I₂]; ring
  have htend : Tendsto (fun z : ℝ ↦ Real.exp (-z ^ 2) * F z) atTop (𝓝 0) := by
    have hlim : Tendsto (fun z : ℝ ↦ (z ^ 2) ^ n * Real.exp (-z ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (Filter.tendsto_pow_atTop (by norm_num))
    refine squeeze_zero_norm' ?_ (by simpa using hlim.const_mul M)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : 0 ≤ z := zero_le_one.trans hz
    have hzn : z ^ n ≤ (z ^ 2) ^ n := pow_le_pow_left₀ hz0 (by nlinarith) n
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (pow_nonneg hz0 n)]
    calc Real.exp (-z ^ 2) * (z ^ n * |ballAverage volume (c * z) φ 0|)
        ≤ Real.exp (-z ^ 2) * ((z ^ 2) ^ n * M) := by
          gcongr; exact abs_ballAverage_le hφ_cont.aestronglyMeasurable hM0 hφ_bound 0 (c * z)
      _ = M * ((z ^ 2) ^ n * Real.exp (-z ^ 2)) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hprod_deriv
    (hI₁_int.sub hI₂_int) htend
  rw [hF_zero, mul_zero, sub_zero, integral_sub hI₁_int hI₂_int, sub_eq_zero] at hftc
  simp only [I₁, I₂, integral_const_mul] at hftc
  calc (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((n : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (n + 1) * ballAverage volume (c * z) φ 0
      = (volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((n : ℝ) / 2)) *
          (2 * ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ (n + 1) * ballAverage volume (c * z) φ 0) := by ring
    _ = (volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((n : ℝ) / 2)) *
          ((n : ℝ) * ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ (n - 1) * φ₀ (c * z)) := by rw [← hftc]
    _ = ((n : ℝ) * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((n : ℝ) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (n - 1) * φ₀ (c * z) := by ring

/-- Differentiability and `O(τ⁻¹)` derivative bound for `TauCeti.ballAverage` of any bounded
continuous function `φ : E → ℝ`: for every `x : E` and `τ > 0`, `s ↦ ballAverage volume s φ x` is
differentiable at `τ` with `|deriv (fun s ↦ ballAverage volume s φ x) τ| ≤ 2 * dim E * M / τ`. -/
theorem differentiableAt_and_abs_deriv_ballAverage_le {φ : E → ℝ} {M : ℝ}
    (hφ : Continuous φ) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) {τ : ℝ}
    (hτ : 0 < τ) :
    DifferentiableAt ℝ (fun s ↦ ballAverage volume s φ x) τ ∧
      |deriv (fun s ↦ ballAverage volume s φ x) τ| ≤
        2 * (Module.finrank ℝ E : ℝ) * M / τ := by
  set n := Module.finrank ℝ E
  set σ := (volume : Measure E).toSphere
  set μₛ : Measure (Metric.sphere (0 : E) 1) := (σ Set.univ)⁻¹ • σ
  have hσ_univ_ne : σ Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure E))
  have hμₛ_fin : IsFiniteMeasure μₛ := by
    refine ⟨?_⟩
    simp only [μₛ, smul_apply, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel hσ_univ_ne (measure_ne_top σ Set.univ)]
    exact ENNReal.one_lt_top
  set φ₀ : ℝ → ℝ := fun r ↦ ⨍ ω, φ (x + r • (ω : E)) ∂σ
  have hφ₀_cont : Continuous φ₀ :=
    MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M)
      (fun _ ↦ (hφ.comp (continuous_const.add
        (continuous_const.smul continuous_subtypeVal))).aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
      (integrable_const M)
      (ae_of_all _ fun _ ↦ hφ.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hφ₀_bound : ∀ r : ℝ, |φ₀ r| ≤ M := fun r ↦ by
    have hσ_real_pos : 0 < σ.real Set.univ :=
      ENNReal.toReal_pos hσ_univ_ne (measure_ne_top σ Set.univ)
    have hint_ω : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ φ (x + r • (ω : E))) σ := by
      refine (integrable_const M).mono
        (hφ.comp (continuous_const.add
          (continuous_const.smul continuous_subtypeVal))).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hM0]
      exact hM _
    rw [abs_le]
    constructor
    · have hle := integral_mono (integrable_const (-M)) hint_ω
        fun ω ↦ (abs_le.mp (hM (x + r • (ω : E)))).1
      rw [integral_const, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hσ_real_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hσ_real_pos.ne', one_mul] at hmul
      simpa [φ₀, MeasureTheory.average_eq, smul_eq_mul] using hmul
    · have hle := integral_mono hint_ω (integrable_const M)
        fun ω ↦ (abs_le.mp (hM (x + r • (ω : E)))).2
      rw [integral_const, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hσ_real_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hσ_real_pos.ne', one_mul] at hmul
      simpa [φ₀, MeasureTheory.average_eq, smul_eq_mul] using hmul
  have heq_pos : ∀ r > 0,
      ballAverage volume r φ x = ballAverage volume r (fun y : E ↦ φ₀ ‖y‖) 0 := fun r hr ↦ by
    conv_lhs => rw [← add_zero x, ← ballAverage_comp_add_left φ x 0 r]
    rw [ballAverage_eq_div_of_pos hr,
      setIntegral_ball_zero_eq_spherical (ψ := fun y : E ↦ φ (x + y)) (by fun_prop) hr,
      ballAverage_norm_zero_eq hφ₀_cont.continuousOn hr]
    have hint_eq : (∫ s in (0 : ℝ)..r, s ^ (n - 1) * ∫ ω, φ (x + s • (ω : E)) ∂σ) =
        ((n : ℝ) * volume.real (Metric.ball (0 : E) 1)) *
          ∫ s in (0 : ℝ)..r, φ₀ s * s ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have havg : ∫ ω, φ (x + s • (ω : E)) ∂σ =
          ((n : ℝ) * volume.real (Metric.ball (0 : E) 1)) * φ₀ s := by
        rw [← Measure.toSphere_real_apply_univ (volume : Measure E),
          ← smul_eq_mul, MeasureTheory.measure_smul_average]
      rw [havg]; ring
    rw [hint_eq]
    field_simp [volume_real_unitBall_pos.ne', pow_ne_zero n hr.ne']
    rfl
  have heq_nhds : (fun s ↦ ballAverage volume s (fun y : E ↦ φ₀ ‖y‖) 0) =ᶠ[𝓝 τ]
      fun s ↦ ballAverage volume s φ x := by
    filter_upwards [Ioi_mem_nhds hτ] with r hr using (heq_pos r hr).symm
  have hd := (hasDerivAt_ballAverage_norm_zero (E := E) hφ₀_cont.continuousOn hτ
    |>.congr_of_eventuallyEq heq_nhds.symm)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, ← heq_pos τ hτ]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : |-((n : ℝ) / τ) * ballAverage volume τ φ x + ((n : ℝ) / τ) * φ₀ τ| ≤
      ((n : ℝ) / τ) * |ballAverage volume τ φ x| + ((n : ℝ) / τ) * |φ₀ τ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hn0 hτ.le)]
  calc |-((n : ℝ) / τ) * ballAverage volume τ φ x + ((n : ℝ) / τ) * φ₀ τ|
      ≤ ((n : ℝ) / τ) * |ballAverage volume τ φ x| + ((n : ℝ) / τ) * |φ₀ τ| := h1
    _ ≤ ((n : ℝ) / τ) * M + ((n : ℝ) / τ) * M := by
        gcongr
        · exact abs_ballAverage_le hφ.aestronglyMeasurable hM0 hM x τ
        · exact hφ₀_bound τ
    _ = 2 * (n : ℝ) * M / τ := by ring

end Nontrivial

end PDE
