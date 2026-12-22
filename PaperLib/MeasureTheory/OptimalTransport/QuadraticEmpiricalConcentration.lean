module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.SignedSquareReduction

import PaperLib.MeasureTheory.OptimalTransport.StretchedExponentialEmpirical
import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# One-Dimensional Empirical Quadratic Wasserstein Concentration

This module establishes non-asymptotic concentration and rate optimality for the empirical
$2$-Wasserstein distance `TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)` on `ℝ` under
standard Lean axioms:

1. **Two-regime empirical $W_2$ concentration for $\alpha > 2$**: combining the signed-square
   $W_2$--$W_1$ reduction (`PaperLib.MeasureTheory.OptimalTransport.SignedSquareReduction`),
   small-deviation empirical $W_1$ concentration under stretched-exponential tails
   (`PaperLib.MeasureTheory.OptimalTransport.StretchedExponentialEmpirical`), and a
   large-deviation product-coupling Chernoff–Jensen bound,
   `MeasureTheory.wassersteinEDist_two_empirical_exp_rpow_tail` proves the uniform tail bound
   `c₁ * Real.exp (-c₂ * N * if ε ≤ 1 then ε ^ 4 else ε ^ α)` across `N ≥ 1` and `ε > 0`, and
   `MeasureTheory.wassersteinEDist_two_empirical_bounded_tail` specializes to compact intervals
   `[a, b]`.
2. **Sharpness against $N^{-1/2}$ decay**: on `MeasureTheory.halfDiracZeroOne`,
   `MeasureTheory.not_wassersteinEDist_two_empirical_sqrtN_rate` refutes any universal
   `c₁ * Real.exp (-c₂ * N * ε ^ 2)` bound across `N ≥ 1` and `ε > 0`.

## Main declarations

- `MeasureTheory.wassersteinEDist_two_empirical_exp_rpow_tail`,
  `MeasureTheory.wassersteinEDist_two_empirical_bounded_tail`.
- `MeasureTheory.halfDiracZeroOne`, `MeasureTheory.halfDiracZeroOne_def`,
  `MeasureTheory.instIsProbabilityMeasureHalfDiracZeroOne`, `MeasureTheory.halfDiracZeroOne_apply`,
  `MeasureTheory.halfDiracZeroOne_Icc_compl_eq_zero`,
  `MeasureTheory.halfDiracZeroOne_ae_mem_zero_one`,
  `MeasureTheory.not_wassersteinEDist_two_empirical_sqrtN_rate`.

## References

* Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang, *A Distributionally Robust
  Optimization Approach to Quick Response Models under Demand Uncertainty*, arXiv:2508.00541
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set
open scoped ENNReal NNReal symmDiff

namespace MeasureTheory

/-! ### 1. Empirical $W_2$ concentration on `ℝ` for $\alpha > 2$ -/

section EmpiricalConcentration

private lemma integrable_and_markov_exp_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β A : ℝ} (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hlight : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A) :
    Integrable (fun z ↦ Real.exp (|z| ^ β)) μ ∧
      (∫ z, Real.exp (|z| ^ β) ∂μ ≤ A) ∧
      ∀ {S : Set ℝ}, MeasurableSet S → ∀ {r : ℝ}, 0 ≤ r → (∀ z ∈ S, r ≤ |z|) →
        μ.real S ≤ A * Real.exp (-r ^ β) := by
  have hm : Measurable fun z : ℝ ↦ Real.exp (|z| ^ β) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const β)
  have hlt_top : ∫⁻ z, ‖Real.exp (|z| ^ β)‖ₑ ∂μ < ⊤ := by
    have heq : (fun z : ℝ ↦ ‖Real.exp (|z| ^ β)‖ₑ) = fun z ↦ ENNReal.ofReal (Real.exp (|z| ^ β)) :=
      funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq]; exact hlight.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun z ↦ Real.exp (|z| ^ β)) μ := ⟨hm.aestronglyMeasurable, hlt_top⟩
  have hint_le : ∫ z, Real.exp (|z| ^ β) ∂μ ≤ A := by
    refine (ENNReal.ofReal_le_ofReal_iff hA).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlight
  refine ⟨hint, hint_le, fun {S} hS {r} hr hSr ↦ ?_⟩
  have hmarkov : Real.exp (r ^ β) * μ.real S ≤ ∫ z, Real.exp (|z| ^ β) ∂μ := by
    calc Real.exp (r ^ β) * μ.real S
        = ∫ _z in S, Real.exp (r ^ β) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in S, Real.exp (|z| ^ β) ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μ S)) hint.integrableOn hS
            fun z hz ↦ Real.exp_le_exp.2 (Real.rpow_le_rpow hr (hSr z hz) hβ)
      _ ≤ ∫ z, Real.exp (|z| ^ β) ∂μ :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hmarkov.trans hint_le

private lemma large_dev_w2_exp_rpow_tail {P : Measure ℝ} [IsProbabilityMeasure P]
    {α A : ℝ} (hα : 2 < α) (hA : 1 ≤ A)
    (hlight : ∫⁻ x, ENNReal.ofReal (Real.exp (|x| ^ α)) ∂P ≤ ENNReal.ofReal A)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε : max (Real.sqrt (4 * A)) (2 * (2 * Real.log A + 1) ^ (1 / α)) ≤ ε) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {d : Fin N → ℝ | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ≤
      Real.exp (-(1 / (2 * (2 : ℝ) ^ α)) * (N : ℝ) * ε ^ α) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hε_sqrt : Real.sqrt (4 * A) ≤ ε := (le_max_left _ _).trans hε
  have hε_pos : 0 < ε := (Real.sqrt_pos.2 (by positivity)).trans_le hε_sqrt
  have h4A : 4 * A ≤ ε ^ 2 := by
    calc 4 * A = Real.sqrt (4 * A) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hε_sqrt 2
  rcases integrable_and_markov_exp_rpow (by linarith only [hα]) (by linarith only [hA]) hlight with
    ⟨hint, hint_le, _⟩
  have hsq_le_exp : ∀ x : ℝ, x ^ 2 ≤ Real.exp (|x| ^ α) := fun x ↦ by
    rcases le_or_gt |x| 1 with hx | hx
    · calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        _ ≤ Real.exp (|x| ^ α) := Real.one_le_exp (Real.rpow_nonneg (abs_nonneg x) α)
    · calc x ^ 2 = |x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
        _ ≤ |x| ^ α := Real.rpow_le_rpow_of_exponent_le hx.le hα.le
        _ ≤ Real.exp (|x| ^ α) := by linarith only [Real.add_one_le_exp (|x| ^ α)]
  have hw2_prod : ∀ d : Fin N → ℝ,
      TauCeti.wassersteinEDist 2 P (uniformProbMeasure d) ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * A + 2 * (N : ℝ)⁻¹ * ∑ i : Fin N, (d i) ^ 2) := fun d ↦ by
    let ν := uniformProbMeasure d
    have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformProbMeasure d
    let f₂ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 * x ^ 2)
    have hf₂_m : Measurable f₂ :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const 2))
    have hcost : TauCeti.wassersteinEDist 2 P ν ^ (2 : ℝ) ≤
        ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂P.prod ν := by
      simpa only [ENNReal.toReal_ofNat] using TauCeti.wassersteinEDist_rpow_le_lintegral
        measurable_edist two_ne_zero ENNReal.ofNat_ne_top (TauCeti.isCoupling_prod P ν)
    have hpt : ∀ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ≤ f₂ z.1 + f₂ z.2 := fun z ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
      dsimp [f₂]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (z.1 + z.2)])
    have hfst : ∫⁻ z : ℝ × ℝ, f₂ z.1 ∂P.prod ν ≤ ENNReal.ofReal (2 * A) := by
      rw [lintegral_prod (fun z : ℝ × ℝ ↦ f₂ z.1) (hf₂_m.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      calc ∫⁻ x, f₂ x ∂P
          ≤ ∫⁻ x, ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (|x| ^ α)) ∂P :=
            lintegral_mono fun x ↦ by
              dsimp [f₂]; rw [ENNReal.ofReal_mul zero_le_two]
              exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hsq_le_exp x)) _
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal A := by
            rw [lintegral_const_mul (f := fun x ↦ ENNReal.ofReal (Real.exp (|x| ^ α))) _
              (ENNReal.measurable_ofReal.comp
                (Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const α)))]
            exact mul_le_mul_right hlight _
        _ = ENNReal.ofReal (2 * A) := (ENNReal.ofReal_mul zero_le_two).symm
    have hsnd : ∫⁻ z : ℝ × ℝ, f₂ z.2 ∂P.prod ν =
        ENNReal.ofReal (2 * (N : ℝ)⁻¹ * ∑ i : Fin N, (d i) ^ 2) := by
      rw [lintegral_prod (fun z : ℝ × ℝ ↦ f₂ z.2) (hf₂_m.comp measurable_snd).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      dsimp [ν, f₂]
      rw [uniformProbMeasure_def, lintegral_finiteProbMeasure, Fintype.card_fin,
        Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_mul (by positivity)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
      congr 1; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    refine hcost.trans ((lintegral_mono hpt).trans ?_)
    rw [lintegral_add_left (f := fun z : ℝ × ℝ ↦ f₂ z.1) (hf₂_m.comp measurable_fst), hsnd]
    exact (add_le_add hfst le_rfl).trans_eq
      (ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (d i)))).symm
  let Bad : Set (Fin N → ℝ) := {d | (N : ℝ) * (ε / 2) ^ α ≤ ∑ i : Fin N, |d i| ^ α}
  have hBad_m : MeasurableSet Bad := measurableSet_le measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_abs.measurable.comp (measurable_pi_apply i)).pow_const α)
  have hev_sub : {d | ENNReal.ofReal ε < TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ⊆
      Bad := by
    intro d hd
    have hrpow := (ENNReal.rpow_lt_rpow hd zero_lt_two).trans_le (hw2_prod d)
    rw [ENNReal.ofReal_rpow_of_pos hε_pos, Real.rpow_two] at hrpow
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (d i))))).1 hrpow
    have hmean_sq : (ε / 2) ^ 2 ≤ ∑ i : Fin N, (N : ℝ)⁻¹ * (d i) ^ 2 := by
      rw [← Finset.mul_sum]; linarith only [hlt, h4A,
        show 2 * (N : ℝ)⁻¹ * ∑ i : Fin N, d i ^ 2 = 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, d i ^ 2) by ring,
        show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring]
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin N))
      (fun _ ↦ (N : ℝ)⁻¹) (fun i ↦ (d i) ^ 2) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hN_pos.ne']) (fun i _ ↦ sq_nonneg (d i))
      (show 1 ≤ α / 2 by linarith only [hα])
    have hlhs : ((ε / 2) ^ 2) ^ (α / 2) = (ε / 2) ^ α := by
      rw [← Real.rpow_natCast (ε / 2), Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
        mul_div_cancel₀ _ two_ne_zero]
    have hrhs : ∑ i : Fin N, (N : ℝ)⁻¹ * ((d i) ^ 2) ^ (α / 2) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, |d i| ^ α := by
      rw [← Finset.mul_sum]
      refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← sq_abs (d i), ← Real.rpow_natCast |d i|, Nat.cast_ofNat,
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
    have hle := (Real.rpow_le_rpow (by positivity) hmean_sq (by positivity)).trans hjensen
    rw [hlhs, hrhs] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hN_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
  let P_N := Measure.pi fun _ : Fin N ↦ P
  let F : (Fin N → ℝ) → ℝ := fun d ↦ ∏ i : Fin N, Real.exp (|d i| ^ α)
  have hF_int : Integrable F P_N :=
    MeasureTheory.Integrable.fintype_prod (f := fun _ x ↦ Real.exp (|x| ^ α)) fun _ ↦ hint
  have hF_mean : ∫ d, F d ∂P_N ≤ Real.exp ((N : ℝ) * Real.log A) := by
    have heq := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin N)
      (fun x ↦ Real.exp (|x| ^ α)) (μ := P)
    rw [Fintype.card_fin] at heq
    calc ∫ d, F d ∂P_N = (∫ x, Real.exp (|x| ^ α) ∂P) ^ N := heq
      _ ≤ A ^ N := pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hint_le N
      _ = Real.exp ((N : ℝ) * Real.log A) := by
          conv_lhs => rw [← Real.exp_log (by positivity : 0 < A)]
          rw [← Real.exp_natCast_mul]
  have hmarkov : Real.exp ((N : ℝ) * (ε / 2) ^ α) * P_N.real Bad ≤ ∫ d, F d ∂P_N := by
    calc Real.exp ((N : ℝ) * (ε / 2) ^ α) * P_N.real Bad
        = ∫ _d in Bad, Real.exp ((N : ℝ) * (ε / 2) ^ α) ∂P_N := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ d in Bad, F d ∂P_N :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top P_N _)) hF_int.integrableOn
            hBad_m fun d hd ↦ by dsimp [F]; rw [← Real.exp_sum]; exact Real.exp_le_exp.2 hd
      _ ≤ ∫ d, F d ∂P_N := setIntegral_le_integral hF_int
          (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogA_le : Real.log A ≤ (1 / 2 : ℝ) * (ε / 2) ^ α := by
    have h1 : (2 * Real.log A + 1) ^ (1 / α) ≤ ε / 2 := by
      linarith only [(le_max_right _ _).trans hε]
    have h2 : 2 * Real.log A + 1 ≤ (ε / 2) ^ α := by
      calc 2 * Real.log A + 1 = ((2 * Real.log A + 1) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity),
              one_div_mul_cancel (by linarith only [hα]), Real.rpow_one]
        _ ≤ (ε / 2) ^ α := Real.rpow_le_rpow (by positivity) h1 (by linarith only [hα])
    linarith only [h2]
  have hBad_le : P_N.real Bad ≤ Real.exp (-(1 / (2 * (2 : ℝ) ^ α)) * (N : ℝ) * ε ^ α) := by
    have h1 : P_N.real Bad ≤ Real.exp ((N : ℝ) * Real.log A) /
        Real.exp ((N : ℝ) * (ε / 2) ^ α) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmarkov.trans hF_mean
    rw [← Real.exp_sub] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hdiv_pow : (ε / 2) ^ α = ε ^ α / (2 : ℝ) ^ α := Real.div_rpow hε_pos.le zero_le_two α
    have hdiff : Real.log A - (ε / 2) ^ α ≤ -(1 / (2 * (2 : ℝ) ^ α)) * ε ^ α := by
      rw [hdiv_pow] at hlogA_le ⊢
      linarith only [hlogA_le,
        show (1 / 2 : ℝ) * (ε ^ α / (2 : ℝ) ^ α) = 1 / (2 * (2 : ℝ) ^ α) * ε ^ α by ring,
        show ε ^ α / (2 : ℝ) ^ α = 2 * (1 / (2 * (2 : ℝ) ^ α) * ε ^ α) by ring]
    have hmul := mul_le_mul_of_nonneg_left hdiff hN_pos.le
    linarith only [hmul, show (N : ℝ) * (Real.log A - (ε / 2) ^ α) =
      (N : ℝ) * Real.log A - (N : ℝ) * (ε / 2) ^ α by ring,
      show (N : ℝ) * (-(1 / (2 * (2 : ℝ) ^ α)) * ε ^ α) =
        -(1 / (2 * (2 : ℝ) ^ α)) * (N : ℝ) * ε ^ α by ring]
  exact (MeasureTheory.measureReal_mono (μ := P_N) hev_sub (measure_ne_top P_N _)).trans hBad_le

/-- **Fournier–Guillin empirical $2$-Wasserstein concentration on `ℝ` ($\alpha > 2$).** Given
$\alpha > 2$ and $A > 0$, there exist constants $c_1 > 0$ and $c_2 > 0$ depending only on $\alpha$
and $A$ such that for every Borel probability measure $P$ on `ℝ` satisfying
`∫⁻ x, ENNReal.ofReal (Real.exp (|x| ^ α)) ∂P ≤ ENNReal.ofReal A`, every `N ≥ 1`, and every
`ε > 0`, the empirical $2$-Wasserstein tail probability is at most
`c₁ * Real.exp (-c₂ * N * if ε ≤ 1 then ε ^ 4 else ε ^ α)`. -/
theorem wassersteinEDist_two_empirical_exp_rpow_tail {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      ∫⁻ x, ENNReal.ofReal (Real.exp (|x| ^ α)) ∂P ≤ ENNReal.ofReal A →
      ∀ N ≥ 1, ∀ ε > (0 : ℝ),
        (Measure.pi fun _ : Fin N ↦ P).real
          {d : Fin N → ℝ | ENNReal.ofReal ε <
            TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ≤
          c₁ * Real.exp (-c₂ * (N : ℝ) * if ε ≤ 1 then ε ^ 4 else ε ^ α) := by
  let A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right A 1
  let β : ℝ := α / 2
  have hβ : 1 < β := by dsimp [β]; linarith only [hα]
  obtain ⟨c₁_lo, hc₁_lo, c₂_lo, hc₂_lo, hsmall_w1⟩ :=
    wassersteinEDist_one_empirical_small_exp_rpow_tail hβ (lt_of_lt_of_le hA (le_max_left A 1))
  let R₀ : ℝ := max (Real.sqrt (4 * A')) (2 * (2 * Real.log A' + 1) ^ (1 / α))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (Real.sqrt_pos.2 (by positivity)) (le_max_left _ _)
  let c₁ : ℝ := max c₁_lo 1
  let c₂ : ℝ := min (min (c₂_lo / 4) ((c₂_lo / 4) / R₀ ^ α)) (1 / (2 * (2 : ℝ) ^ α))
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₁_lo (le_max_left _ _)
  have hc₂ : 0 < c₂ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨c₁, hc₁, c₂, hc₂, fun P _ hlight N hN ε hε ↦ ?_⟩
  have hlight' : ∫⁻ x, ENNReal.ofReal (Real.exp (|x| ^ α)) ∂P ≤ ENNReal.ofReal A' :=
    hlight.trans (ENNReal.ofReal_le_ofReal (le_max_left A 1))
  let P_N := Measure.pi fun _ : Fin N ↦ P
  have hsmall_w2 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      P_N.real {d | ENNReal.ofReal δ < TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ≤
        c₁_lo * Real.exp (-(c₂_lo / 4) * (N : ℝ) * δ ^ 4) := by
    intro δ hδ0 hδ1
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    let e := signedSquareEquiv
    let μ : Measure ℝ := P.map e
    have : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hμ_light : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A' := by
      rw [lintegral_map (f := fun z ↦ ENNReal.ofReal (Real.exp (|z| ^ β)))
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const β)))
        e.measurable]
      refine (lintegral_congr fun x ↦ ?_).trans_le hlight'
      have he_abs : |e x| ^ β = |x| ^ α := by
        dsimp [e, β]
        rw [signedSquareEquiv_apply, abs_mul, abs_abs, ← sq, ← Real.rpow_natCast |x|,
          Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ two_ne_zero]
      rw [he_abs]
    let E_N : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := MeasurableEquiv.piCongrRight fun _ ↦ e
    have hpi_map : (Measure.pi fun _ : Fin N ↦ μ) = P_N.map E_N :=
      (Measure.pi_map_pi fun _ ↦ e.measurable.aemeasurable).symm
    let u : ℝ := δ ^ 2 / 2
    have hu0 : 0 < u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 / 2 := by dsimp [u]; linarith only [pow_le_one₀ (n := 2) hδ0.le hδ1]
    have hsub : {d | ENNReal.ofReal δ < TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ⊆
        E_N ⁻¹' {z | ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)} := by
      intro d hd
      have : IsProbabilityMeasure (uniformProbMeasure d) :=
        isProbabilityMeasure_uniformProbMeasure d
      have hrpow := (ENNReal.rpow_lt_rpow hd zero_lt_two).trans_le
        (wassersteinEDist_two_sq_le_two_mul_wassersteinEDist_one_map P (uniformProbMeasure d))
      rw [ENNReal.ofReal_rpow_of_pos hδ0, Real.rpow_two, map_uniformProbMeasure d e.measurable]
        at hrpow
      have h2u : ENNReal.ofReal (δ ^ 2) = 2 * ENNReal.ofReal u := by
        dsimp [u]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring
      rw [h2u] at hrpow
      change ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure (e ∘ d))
      by_contra hle
      exact not_le_of_gt hrpow (mul_le_mul_right (le_of_not_gt hle) _)
    calc P_N.real {d | ENNReal.ofReal δ < TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)}
        ≤ P_N.real (E_N ⁻¹'
            {z | ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)}) :=
          MeasureTheory.measureReal_mono (μ := P_N) hsub (measure_ne_top P_N _)
      _ = (Measure.pi fun _ : Fin N ↦ μ).real
            {z | ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)} := by
          rw [hpi_map, Measure.real_def, Measure.real_def, MeasurableEquiv.map_apply]
      _ ≤ c₁_lo * Real.exp (-c₂_lo * (N : ℝ) * u ^ 2) := hsmall_w1 μ hμ_light N hN hu0 hu1
      _ = c₁_lo * Real.exp (-(c₂_lo / 4) * (N : ℝ) * δ ^ 4) := by dsimp [u]; ring_nf
  split_ifs with hε1
  · have hc₂_le : c₂ ≤ c₂_lo / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hNε4 : 0 ≤ (N : ℝ) * ε ^ 4 := by positivity
    refine (hsmall_w2 hε hε1).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2
      (by nlinarith only [hc₂_le, hNε4,
        show -(c₂_lo / 4) * (N : ℝ) * ε ^ 4 = -(c₂_lo / 4) * ((N : ℝ) * ε ^ 4) by ring,
        show -c₂ * (N : ℝ) * ε ^ 4 = -c₂ * ((N : ℝ) * ε ^ 4) by ring]))
      (Real.exp_pos _).le hc₁.le
  · push Not at hε1
    rcases lt_or_ge ε R₀ with hmid | hfar
    · have hsub1 :
          {d : Fin N → ℝ | ENNReal.ofReal ε <
              TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ⊆
            {d : Fin N → ℝ | ENNReal.ofReal 1 <
              TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} :=
        fun _ hd ↦ (ENNReal.ofReal_le_ofReal hε1.le).trans_lt hd
      have h1 := (MeasureTheory.measureReal_mono (μ := P_N) hsub1 (measure_ne_top P_N _)).trans
        (hsmall_w2 zero_lt_one le_rfl)
      have hc₂_le : c₂ ≤ (c₂_lo / 4) / R₀ ^ α := (min_le_left _ _).trans (min_le_right _ _)
      have hε_pow : ε ^ α ≤ R₀ ^ α := Real.rpow_le_rpow hε.le hmid.le (by linarith only [hα])
      have hrate : c₂ * ε ^ α ≤ c₂_lo / 4 := by
        calc c₂ * ε ^ α ≤ ((c₂_lo / 4) / R₀ ^ α) * R₀ ^ α :=
              mul_le_mul hc₂_le hε_pow (by positivity) (by positivity)
          _ = c₂_lo / 4 := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR₀_pos α).ne'
      have hNrate := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg N)
      refine h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le hc₁.le)
      linarith only [hNrate, show -(c₂_lo / 4) * (N : ℝ) * 1 ^ 4 = -((N : ℝ) * (c₂_lo / 4)) by ring,
        show -c₂ * (N : ℝ) * ε ^ α = -((N : ℝ) * (c₂ * ε ^ α)) by ring]
    · have hfar_p := large_dev_w2_exp_rpow_tail hα hA' hlight' hN hfar
      have hc₂_le : c₂ ≤ 1 / (2 * (2 : ℝ) ^ α) := min_le_right _ _
      have hNεα : 0 ≤ (N : ℝ) * ε ^ α := by positivity
      calc P_N.real {d | ENNReal.ofReal ε < TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)}
          ≤ 1 * Real.exp (-(1 / (2 * (2 : ℝ) ^ α)) * (N : ℝ) * ε ^ α) := by
            rw [one_mul]; exact hfar_p
        _ ≤ c₁ * Real.exp (-c₂ * (N : ℝ) * ε ^ α) :=
            mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2
              (by nlinarith only [hc₂_le, hNεα,
                show -(1 / (2 * (2 : ℝ) ^ α)) * (N : ℝ) * ε ^ α =
                  -(1 / (2 * (2 : ℝ) ^ α)) * ((N : ℝ) * ε ^ α) by ring,
                show -c₂ * (N : ℝ) * ε ^ α = -c₂ * ((N : ℝ) * ε ^ α) by ring]))
              (Real.exp_pos _).le hc₁.le

/-- **Bounded-support $N^{-1/4}$ empirical $2$-Wasserstein concentration on `ℝ`.** Given
`a, b : ℝ`, there exist constants `c₁ > 0` and `c₂ > 0` depending only on `a` and `b` such that
for every Borel probability measure `P` on `ℝ` supported on `Set.Icc a b` (`P (Set.Icc a b)ᶜ = 0`),
every `N ≥ 1`, and every `ε > 0`, the empirical $2$-Wasserstein tail probability is at most
`c₁ * Real.exp (-c₂ * N * min (ε ^ 4) (ε ^ 3))`. -/
theorem wassersteinEDist_two_empirical_bounded_tail (a b : ℝ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      P (Set.Icc a b)ᶜ = 0 → ∀ N ≥ 1, ∀ ε > (0 : ℝ),
        (Measure.pi fun _ : Fin N ↦ P).real
          {d : Fin N → ℝ | ENNReal.ofReal ε <
            TauCeti.wassersteinEDist 2 P (uniformProbMeasure d)} ≤
          c₁ * Real.exp (-c₂ * (N : ℝ) * min (ε ^ 4) (ε ^ 3)) := by
  let M : ℝ := max |a| |b|
  let A : ℝ := Real.exp (M ^ (3 : ℝ))
  obtain ⟨c₁, hc₁, c₂, hc₂, hfg⟩ :=
    wassersteinEDist_two_empirical_exp_rpow_tail (α := 3) (A := A) (by norm_num) (Real.exp_pos _)
  refine ⟨c₁, hc₁, c₂, hc₂, fun P _ hsupp N hN ε hε ↦ ?_⟩
  have hae : ∀ᵐ x ∂P, x ∈ Set.Icc a b := ae_iff.2 hsupp
  have hlight : ∫⁻ x, ENNReal.ofReal (Real.exp (|x| ^ (3 : ℝ))) ∂P ≤ ENNReal.ofReal A := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (|x| ^ (3 : ℝ))) ∂P
        ≤ ∫⁻ _x, ENNReal.ofReal A ∂P := lintegral_mono_ae (hae.mono fun x hx ↦ by
          have hxM : |x| ≤ M := abs_le.2 ⟨by linarith [le_max_left |a| |b|, neg_abs_le a, hx.1],
            by linarith [le_max_right |a| |b|, le_abs_self b, hx.2]⟩
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
            (Real.rpow_le_rpow (abs_nonneg x) hxM (by norm_num))))
      _ = ENNReal.ofReal A := by rw [lintegral_const, measure_univ, mul_one]
  have hmin_eq : (if ε ≤ 1 then ε ^ 4 else ε ^ (3 : ℝ)) = min (ε ^ 4) (ε ^ 3) := by
    rw [show ε ^ (3 : ℝ) = ε ^ 3 by rw [← Real.rpow_natCast]; norm_num]
    split_ifs with hle
    · exact (min_eq_left (by nlinarith [pow_pos hε 3])).symm
    · exact (min_eq_right (by nlinarith [pow_pos hε 3])).symm
  simpa only [hmin_eq] using hfg P hlight N hN ε hε

end EmpiricalConcentration

/-! ### 2. Symmetric two-point law and refutation of the $N^{-1/2}$ rate -/

section HalfDiracZeroOne

/-- Symmetric two-point Borel probability measure `(1 / 2) • δ₀ + (1 / 2) • δ₁` on `ℝ`. -/
def halfDiracZeroOne : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `MeasureTheory.halfDiracZeroOne`. -/
theorem halfDiracZeroOne_def :
    halfDiracZeroOne =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  rfl

/-- `MeasureTheory.halfDiracZeroOne` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureHalfDiracZeroOne : IsProbabilityMeasure halfDiracZeroOne where
  measure_univ := by rw [halfDiracZeroOne_def]; simp [ENNReal.inv_two_add_inv_two]

/-- Evaluation of `MeasureTheory.halfDiracZeroOne` on a measurable set `s : Set ℝ`. -/
@[simp, grind =]
theorem halfDiracZeroOne_apply {s : Set ℝ} (hs : MeasurableSet s) :
    halfDiracZeroOne s =
      (1 / 2 : ℝ≥0∞) * s.indicator 1 0 + (1 / 2 : ℝ≥0∞) * s.indicator 1 1 := by
  rw [halfDiracZeroOne_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

/-- `MeasureTheory.halfDiracZeroOne` assigns zero mass to the complement of `[0, 1]`. -/
theorem halfDiracZeroOne_Icc_compl_eq_zero : halfDiracZeroOne (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [halfDiracZeroOne_apply measurableSet_Icc.compl]
  simp [show (0 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ by simp, show (1 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ by simp]

/-- Almost every point under `MeasureTheory.halfDiracZeroOne` equals `0` or `1`. -/
theorem halfDiracZeroOne_ae_mem_zero_one : ∀ᵐ x ∂halfDiracZeroOne, x = 0 ∨ x = 1 := by
  have hs : MeasurableSet {x : ℝ | ¬(x = 0 ∨ x = 1)} :=
    ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)).compl
  rw [ae_iff, halfDiracZeroOne_apply hs]; simp

private lemma integral_halfDiracZeroOne (f : ℝ → ℝ) :
    ∫ x, f x ∂halfDiracZeroOne = (f 0 + f 1) / 2 := by
  rw [halfDiracZeroOne_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
  ring

private lemma cdf_halfDiracZeroOne_zero : cdf halfDiracZeroOne 0 = 1 / 2 := by
  rw [cdf_eq_real, Measure.real_def, halfDiracZeroOne_apply measurableSet_Iic]
  simp [show (0 : ℝ) ∈ Set.Iic (0 : ℝ) from le_rfl, show (1 : ℝ) ∉ Set.Iic (0 : ℝ) by norm_num]

private lemma cdf_uniformProbMeasure_zero_of_zero_one {N : ℕ} (hN : 1 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ k, d k = 0 ∨ d k = 1) :
    cdf (uniformProbMeasure d) 0 = 1 - (N : ℝ)⁻¹ * ∑ k : Fin N, d k := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (uniformProbMeasure d) := isProbabilityMeasure_uniformProbMeasure d
  rw [cdf_eq_real, Measure.real_def, uniformProbMeasure_def,
    finiteProbMeasure_apply _ _ measurableSet_Iic]
  have hterm : ∀ k : Fin N,
      ENNReal.ofReal (Fintype.card (Fin N) : ℝ)⁻¹ * (Set.Iic (0 : ℝ)).indicator 1 (d k) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * (1 - d k)) := fun k ↦ by
    rw [Fintype.card_fin]
    rcases hd k with hk | hk <;> rw [hk]
    · simp
    · simp [show (1 : ℝ) ∉ Set.Iic (0 : ℝ) by norm_num]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (N : ℝ)⁻¹ * (1 - d k) := fun k _ ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (by rcases hd k with hk | hk <;> linarith)
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← ENNReal.ofReal_sum_of_nonneg hnn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hnn), ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))]

private lemma abs_rademacherSum_div_le_wassersteinEDist_two_sq {N : ℕ} (hN : 1 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ k, d k = 0 ∨ d k = 1) :
    ENNReal.ofReal (|∑ k : Fin N, (2 * d k - 1)| / (2 * (N : ℝ))) ≤
      TauCeti.wassersteinEDist 2 halfDiracZeroOne (uniformProbMeasure d) ^ (2 : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let ν := uniformProbMeasure d
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformProbMeasure d
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top halfDiracZeroOne ν
    ⟨halfDiracZeroOne.prod ν, TauCeti.isCoupling_prod halfDiracZeroOne ν⟩
  have hcost_eq : TauCeti.wassersteinEDist 2 halfDiracZeroOne ν ^ (2 : ℝ) =
      ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
    rw [← hπ_opt, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  let S01 : Set ℝ := {x : ℝ | x = 0 ∨ x = 1}
  have hS01 : MeasurableSet S01 :=
    (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)
  have hfst_ae : ∀ᵐ z : ℝ × ℝ ∂π, z.1 ∈ S01 := by
    rw [ae_iff, show {z : ℝ × ℝ | z.1 ∉ S01} = S01ᶜ ×ˢ Set.univ by ext ⟨x, y⟩; simp,
      hπ.measure_prod_univ hS01.compl]
    exact ae_iff.1 halfDiracZeroOne_ae_mem_zero_one
  have hsnd_ae : ∀ᵐ z : ℝ × ℝ ∂π, z.2 ∈ S01 := by
    rw [ae_iff, show {z : ℝ × ℝ | z.2 ∉ S01} = Set.univ ×ˢ S01ᶜ by ext ⟨x, y⟩; simp,
      hπ.measure_univ_prod hS01.compl]
    dsimp [ν]
    rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ hS01.compl]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show d k ∉ S01ᶜ by simp [S01, hd k]]
  let Δset : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ≤ 0} ∆ {z : ℝ × ℝ | z.2 ≤ 0}
  have hΔ_meas : MeasurableSet Δset :=
    (measurableSet_le measurable_fst measurable_const).symmDiff
      (measurableSet_le measurable_snd measurable_const)
  have hae_le : ∀ᵐ z : ℝ × ℝ ∂π, Δset.indicator 1 z ≤ edist z.1 z.2 ^ (2 : ℝ) := by
    filter_upwards [hfst_ae, hsnd_ae] with ⟨x, y⟩ hx hy
    by_cases hmem : (x, y) ∈ Δset
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp [Δset, Set.mem_symmDiff] at hmem
      · rw [edist_dist]; norm_num
      · rw [edist_dist]; norm_num
      · simp [Δset, Set.mem_symmDiff] at hmem; linarith
    · rw [Set.indicator_of_notMem hmem]; exact bot_le
  have hsymm_le : π Δset ≤ TauCeti.wassersteinEDist 2 halfDiracZeroOne ν ^ (2 : ℝ) := by
    rw [hcost_eq, ← lintegral_indicator_one hΔ_meas]; exact lintegral_mono_ae hae_le
  have hcdf_eq : |cdf halfDiracZeroOne 0 - cdf ν 0| =
      |∑ k : Fin N, (2 * d k - 1)| / (2 * (N : ℝ)) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [cdf_halfDiracZeroOne_zero, cdf_uniformProbMeasure_zero_of_zero_one hN hd,
      show (1 / 2 : ℝ) - (1 - (N : ℝ)⁻¹ * ∑ k : Fin N, d k) =
        (∑ k : Fin N, (2 * d k - 1)) / (2 * (N : ℝ)) by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp [hN0]; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
  rw [← hcdf_eq, ← Real.eNorm_eq_ofReal_abs]
  exact (TauCeti.enorm_cdf_sub_le_measure_symmDiff hπ 0).trans hsymm_le

private lemma rademacher_finset_moments {N : ℕ} (s : Finset (Fin N)) :
    let P_N := Measure.pi fun _ : Fin N ↦ halfDiracZeroOne
    let Y : Fin N → (Fin N → ℝ) → ℝ := fun k d ↦ 2 * d k - 1
    (∫ d, (∑ k ∈ s, Y k d) ∂P_N = 0) ∧
      (∫ d, (∑ k ∈ s, Y k d) ^ 2 ∂P_N = (s.card : ℝ)) ∧
      (∫ d, (∑ k ∈ s, Y k d) ^ 4 ∂P_N ≤ 3 * (s.card : ℝ) ^ 2) := by
  intro P_N Y
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_const.mul (measurable_pi_apply k)).sub measurable_const
  have h_indep : iIndepFun Y P_N := ProbabilityTheory.iIndepFun_pi fun _ ↦
    ((measurable_const.mul measurable_id).sub measurable_const).aemeasurable
  have hY_ae : ∀ k : Fin N, ∀ᵐ d ∂P_N, |Y k d| ≤ 1 ∧ (Y k d) ^ 2 = 1 := fun k ↦ by
    filter_upwards [(MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ halfDiracZeroOne) k
      ).quasiMeasurePreserving.ae halfDiracZeroOne_ae_mem_zero_one] with d hd
    rcases hd with hk | hk <;> norm_num [Y, hk]
  have hsum_bdd : ∀ (t : Finset (Fin N)) (p : ℕ),
      Integrable (fun d ↦ (∑ k ∈ t, Y k d) ^ p) P_N := fun t p ↦ by
    refine Integrable.of_bound
      ((Finset.measurable_sum t fun k _ ↦ hY_meas k).pow_const p).aestronglyMeasurable
      ((t.card : ℝ) ^ p) ?_
    filter_upwards [(eventually_all_finset t).2 fun k _ ↦ (hY_ae k).mono fun _ h ↦ h.1] with d hd
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hd).trans_eq (by simp))) p
  have hY_pow_bdd : ∀ (k : Fin N) (p : ℕ), Integrable (fun d ↦ (Y k d) ^ p) P_N :=
    fun k p ↦ by simpa using hsum_bdd {k} p
  have hY_mean : ∀ k, ∫ d, Y k d ∂P_N = 0 := fun k ↦ by
    have h := MeasureTheory.integral_comp_eval (μ := fun _ : Fin N ↦ halfDiracZeroOne) (i := k)
      (f := fun x : ℝ ↦ 2 * x - 1)
      ((measurable_const.mul measurable_id).sub measurable_const).aestronglyMeasurable
    change ∫ d, (2 * d k - 1) ∂P_N = 0
    rw [h, integral_halfDiracZeroOne]; norm_num
  have hY_sq : ∀ k, ∫ d, (Y k d) ^ 2 ∂P_N = 1 := fun k ↦ by
    rw [integral_congr_ae ((hY_ae k).mono fun _ h ↦ h.2)]; simp [P_N]
  have hY_fourth : ∀ k, ∫ d, (Y k d) ^ 4 ∂P_N = 1 := fun k ↦ by
    rw [integral_congr_ae ((hY_ae k).mono fun d h ↦ by
      rw [show (Y k d) ^ 4 = ((Y k d) ^ 2) ^ 2 by ring, h.2, one_pow])]
    simp [P_N]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    let Z : (Fin N → ℝ) → ℝ := fun d ↦ ∑ k ∈ t, Y k d
    have hZ_meas : Measurable Z := Finset.measurable_sum t fun k _ ↦ hY_meas k
    have hind_aZ : IndepFun (Y a) Z P_N := by
      have hfs := h_indep.indepFun_finset {a} t (Finset.disjoint_singleton_left.2 hat) hY_meas
      have hc := hfs.comp (measurable_pi_apply ⟨a, Finset.mem_singleton_self a⟩)
        (Finset.measurable_sum Finset.univ fun j : t ↦ fun _ ↦ measurable_pi_apply j)
      simpa only [Function.comp_def, show (fun d ↦ ∑ j : t, Y j.val d) = Z from
        funext fun d ↦ Finset.sum_attach t fun k ↦ Y k d] using hc
    have hind_mul : ∀ (p q : ℕ),
        Integrable (fun d ↦ (Y a d) ^ p * (Z d) ^ q) P_N ∧
          ∫ d, (Y a d) ^ p * (Z d) ^ q ∂P_N =
            (∫ d, (Y a d) ^ p ∂P_N) * (∫ d, (Z d) ^ q ∂P_N) := fun p q ↦ by
      refine ⟨?_, (hind_aZ.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
        ).integral_fun_mul_eq_mul_integral ((hY_meas a).pow_const p).aestronglyMeasurable
        (hZ_meas.pow_const q).aestronglyMeasurable⟩
      refine Integrable.of_bound
        (((hY_meas a).pow_const p).mul (hZ_meas.pow_const q)).aestronglyMeasurable
        ((t.card : ℝ) ^ q) ?_
      filter_upwards [hY_ae a, (eventually_all_finset t).2 fun k _ ↦
        (hY_ae k).mono fun _ h ↦ h.1] with d ha ht
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      have ht1 : |Z d| ^ q ≤ (t.card : ℝ) ^ q := pow_le_pow_left₀ (abs_nonneg _)
        ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq (by simp))) q
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) ha.1) ht1 (by positivity) zero_le_one).trans_eq
        (one_mul _)
    have hmean_ins : ∫ d, (∑ k ∈ insert a t, Y k d) ∂P_N = 0 := by
      rw [show (fun d ↦ ∑ k ∈ insert a t, Y k d) = fun d ↦ Y a d + Z d from
          funext fun d ↦ Finset.sum_insert hat,
        integral_add (by simpa using hY_pow_bdd a 1) (by simpa [Z] using hsum_bdd t 1),
        hY_mean a, ih1, add_zero]
    have hsq_ins : ∫ d, (∑ k ∈ insert a t, Y k d) ^ 2 ∂P_N = ((insert a t).card : ℝ) := by
      have hi11 : Integrable (fun d ↦ 2 * ((Y a d) ^ 1 * (Z d) ^ 1)) P_N :=
        (hind_mul 1 1).1.const_mul 2
      have hiZ2 : Integrable (fun d ↦ (Z d) ^ 2) P_N := hsum_bdd t 2
      have hisum : Integrable (fun d ↦ 2 * ((Y a d) ^ 1 * (Z d) ^ 1) + (Z d) ^ 2) P_N :=
        hi11.add hiZ2
      rw [show (fun d ↦ (∑ k ∈ insert a t, Y k d) ^ 2) =
          fun d ↦ (Y a d) ^ 2 + (2 * ((Y a d) ^ 1 * (Z d) ^ 1) + (Z d) ^ 2) by
          ext d; rw [Finset.sum_insert hat]; ring,
        integral_add (hY_pow_bdd a 2) hisum, integral_add hi11 hiZ2,
        integral_const_mul, (hind_mul 1 1).2]
      simp only [pow_one]
      rw [hY_sq a, hY_mean a, show ∫ d, Z d ^ 2 ∂P_N = t.card from ih2,
        Finset.card_insert_of_notMem hat, Nat.cast_add_one]; ring
    have hfourth_ins : ∫ d, (∑ k ∈ insert a t, Y k d) ^ 4 ∂P_N ≤
        3 * ((insert a t).card : ℝ) ^ 2 := by
      have hi31 : Integrable (fun d ↦ 4 * ((Y a d) ^ 3 * (Z d) ^ 1)) P_N :=
        (hind_mul 3 1).1.const_mul 4
      have hi22 : Integrable (fun d ↦ 6 * ((Y a d) ^ 2 * (Z d) ^ 2)) P_N :=
        (hind_mul 2 2).1.const_mul 6
      have hi13 : Integrable (fun d ↦ 4 * ((Y a d) ^ 1 * (Z d) ^ 3)) P_N :=
        (hind_mul 1 3).1.const_mul 4
      have hi4 : Integrable (fun d ↦ (Z d) ^ 4) P_N := hsum_bdd t 4
      have hs1 : Integrable (fun d ↦ 4 * ((Y a d) ^ 1 * (Z d) ^ 3) + (Z d) ^ 4) P_N :=
        hi13.add hi4
      have hs2 : Integrable (fun d ↦ 6 * ((Y a d) ^ 2 * (Z d) ^ 2) +
          (4 * ((Y a d) ^ 1 * (Z d) ^ 3) + (Z d) ^ 4)) P_N := hi22.add hs1
      have hs3 : Integrable (fun d ↦ 4 * ((Y a d) ^ 3 * (Z d) ^ 1) +
          (6 * ((Y a d) ^ 2 * (Z d) ^ 2) +
            (4 * ((Y a d) ^ 1 * (Z d) ^ 3) + (Z d) ^ 4))) P_N := hi31.add hs2
      rw [show (fun d ↦ (∑ k ∈ insert a t, Y k d) ^ 4) = fun d ↦
          (Y a d) ^ 4 + (4 * ((Y a d) ^ 3 * (Z d) ^ 1) + (6 * ((Y a d) ^ 2 * (Z d) ^ 2) +
            (4 * ((Y a d) ^ 1 * (Z d) ^ 3) + (Z d) ^ 4))) by
          ext d; rw [Finset.sum_insert hat]; ring,
        integral_add (hY_pow_bdd a 4) hs3, integral_add hi31 hs2,
        integral_add hi22 hs1, integral_add hi13 hi4, integral_const_mul, integral_const_mul,
        integral_const_mul, (hind_mul 3 1).2, (hind_mul 2 2).2, (hind_mul 1 3).2,
        hY_fourth a, show ∫ d, (Z d) ^ 1 ∂P_N = 0 by simpa [Z] using ih1, hY_sq a,
        show ∫ d, (Z d) ^ 2 ∂P_N = t.card from ih2,
        show ∫ d, (Y a d) ^ 1 ∂P_N = 0 by simpa using hY_mean a,
        Finset.card_insert_of_notMem hat, Nat.cast_add_one]
      linarith [show ∫ d, (Z d) ^ 4 ∂P_N ≤ 3 * (t.card : ℝ) ^ 2 from ih3]
    exact ⟨hmean_ins, hsq_ins, hfourth_ins⟩

/-- **Failure of the $N^{-1/2}$ empirical $W_2$ concentration rate on `ℝ`.** For the symmetric
two-point probability law `MeasureTheory.halfDiracZeroOne`, there do not exist constants `c₁ > 0`
and `c₂ > 0` bounding `(Measure.pi fun _ : Fin N ↦ halfDiracZeroOne).real {W₂ > ε}` by
`c₁ * exp (-c₂ * N * ε ^ 2)` across all `N ≥ 1` and `ε > 0`. -/
theorem not_wassersteinEDist_two_empirical_sqrtN_rate :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ N ≥ 1, ∀ ε > (0 : ℝ),
      (Measure.pi fun _ : Fin N ↦ halfDiracZeroOne).real
        {d : Fin N → ℝ | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 2 halfDiracZeroOne (uniformProbMeasure d)} ≤
        c₁ * Real.exp (-c₂ * (N : ℝ) * ε ^ 2) := by
  rintro ⟨c₁, hc₁, c₂, hc₂, hbound⟩
  let N : ℕ := ⌈((4 * c₁ + 1) * 16 / c₂) ^ 2⌉₊ + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  let P_N := Measure.pi fun _ : Fin N ↦ halfDiracZeroOne
  let S : (Fin N → ℝ) → ℝ := fun d ↦ ∑ k : Fin N, (2 * d k - 1)
  let X : (Fin N → ℝ) → ℝ := fun d ↦ (S d) ^ 2
  have hmoms := rademacher_finset_moments (Finset.univ : Finset (Fin N))
  simp only [Finset.card_univ, Fintype.card_fin] at hmoms
  rcases hmoms with ⟨_, hEX, hEX2⟩
  have hX_meas : Measurable X :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_const.mul (measurable_pi_apply k)).sub measurable_const).pow_const 2
  have hae_01 : ∀ᵐ d ∂P_N, ∀ k : Fin N, d k = 0 ∨ d k = 1 :=
    eventually_all.2 fun k ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ halfDiracZeroOne) k).quasiMeasurePreserving.ae
      halfDiracZeroOne_ae_mem_zero_one
  have hX_L2 : MemLp X 2 P_N := by
    refine MemLp.of_bound hX_meas.aestronglyMeasurable ((N : ℝ) ^ 2) ?_
    filter_upwards [hae_01] with d hd
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hS : |S d| ≤ N := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
        rcases hd k with hk | hk <;> norm_num [hk]).trans_eq (by simp))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (S d)) hS 2
  have hEX_eq : P_N[X] = (N : ℝ) := hEX
  have hvar_le : variance X P_N ≤ 2 * (N : ℝ) ^ 2 := by
    rw [variance_eq_sub hX_L2, Pi.pow_def, hEX_eq,
      show (fun d ↦ X d ^ 2) = fun d ↦ (S d) ^ 4 by ext d; dsimp [X]; ring]
    linarith [hEX2]
  have hpz := ProbabilityTheory.cantelli_paley_zygmund_gt hX_L2
    (by rw [hEX_eq]; exact hN_pos) (show (1 / 64 : ℝ) < 1 by norm_num)
  rw [hEX_eq] at hpz
  have hquarter : (1 / 4 : ℝ) ≤ P_N.real {d : Fin N → ℝ | (1 / 64 : ℝ) * (N : ℝ) < X d} := by
    refine le_trans ?_ hpz
    have hvar_nn : 0 ≤ variance X P_N := variance_nonneg X P_N
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hN_pos]
  let ε : ℝ := (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))
  have hε_pos : 0 < ε := by positivity
  let Ev := {d : Fin N → ℝ | ENNReal.ofReal ε <
    TauCeti.wassersteinEDist 2 halfDiracZeroOne (uniformProbMeasure d)}
  let Good := {d : Fin N → ℝ | ∀ k : Fin N, d k = 0 ∨ d k = 1}
  have hGood_compl : P_N.real Goodᶜ = 0 := by rw [measureReal_eq_zero_iff]; exact ae_iff.1 hae_01
  let sN : ℝ := Real.sqrt N
  have hsN_pos : 0 < sN := Real.sqrt_pos.2 hN_pos
  have hN_sq : (N : ℝ) = sN * sN := (Real.mul_self_sqrt hN_pos.le).symm
  have hε2 : ε ^ 2 = (1 / 16 : ℝ) * sN⁻¹ := by
    dsimp [ε, sN]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hN_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
    norm_num
  have hsub : {d : Fin N → ℝ | (1 / 64 : ℝ) * (N : ℝ) < X d} ⊆ Ev ∪ Goodᶜ := by
    intro d hd
    by_cases hg : d ∈ Good
    · left
      change ENNReal.ofReal ε < TauCeti.wassersteinEDist 2 halfDiracZeroOne (uniformProbMeasure d)
      have hd' : (1 / 64 : ℝ) * (N : ℝ) < X d := hd
      have hS_pos : (1 / 8 : ℝ) * sN < |S d| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
        (by rw [mul_pow, Real.sq_sqrt hN_pos.le, sq_abs]; linarith [hd'])
      have hε_sq : ε ^ 2 < |S d| / (2 * (N : ℝ)) := by
        rw [hε2, ← show ((1 / 8 : ℝ) * sN) / (2 * (N : ℝ)) = (1 / 16 : ℝ) * sN⁻¹ by
          rw [div_eq_iff (by positivity : (2 * (N : ℝ)) ≠ 0), hN_sq]
          field_simp [hsN_pos.ne']; ring]
        exact div_lt_div_of_pos_right hS_pos (by positivity)
      have hlt_rpow : ENNReal.ofReal ε ^ (2 : ℝ) <
          TauCeti.wassersteinEDist 2 halfDiracZeroOne (uniformProbMeasure d) ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_pos hε_pos, Real.rpow_two]
        exact ((ENNReal.ofReal_lt_ofReal_iff ((sq_pos_of_pos hε_pos).trans hε_sq)).2
          hε_sq).trans_le (abs_rademacherSum_div_le_wassersteinEDist_two_sq hN hg)
      by_contra hnot
      exact not_le_of_gt hlt_rpow (ENNReal.rpow_le_rpow (le_of_not_gt hnot) zero_le_two)
    · exact Or.inr hg
  have hlow_Ev : (1 / 4 : ℝ) ≤ P_N.real Ev := by
    have h1 := (MeasureTheory.measureReal_mono (μ := P_N) hsub (measure_ne_top P_N _)).trans
      (MeasureTheory.measureReal_union_le _ _)
    rw [hGood_compl, add_zero] at h1
    exact hquarter.trans h1
  have hlt_N : ((4 * c₁ + 1) * 16 / c₂) ^ 2 < (N : ℝ) := by
    dsimp [N]; push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hlt_sqrt : (4 * c₁ + 1) * 16 / c₂ < sN := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 * c₁ + 1) * 16 / c₂)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_N
  have hsqrt_large : 4 * c₁ + 1 < c₂ / 16 * sN := by linarith [(div_lt_iff₀ hc₂).1 hlt_sqrt]
  have hsmall : c₁ * Real.exp (-c₂ * (N : ℝ) * ε ^ 2) < 1 / 4 := by
    rw [show -c₂ * (N : ℝ) * ε ^ 2 = -(c₂ / 16 * sN) by rw [hε2, hN_sq]; field_simp [hsN_pos.ne'],
      Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (c₂ / 16 * sN)]
  linarith [hlow_Ev, hbound N hN ε hε_pos, hsmall]

end HalfDiracZeroOne

end MeasureTheory
