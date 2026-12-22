module

public import PaperLib.Probability.Distributions.ChiSquaredLimit
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Tilted

/-!
# Gaussian Euclidean-Norm Exponential Integrals and Laplace Asymptotics

This module establishes the chi-squared bridge, non-asymptotic log-MGF upper bound, variational
optimization (`hatGammaPos`, `phiPos`, `hatGammaNeg`, `phiNeg`), and asymptotic Laplace limits
for exponential moments of the Euclidean norm of a standard Gaussian vector.

## Main declarations

* `ProbabilityTheory.integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal`
* `ProbabilityTheory.integral_exp_mul_sqrt_sum_sq_eq_chiSquared`
* `ProbabilityTheory.inv_mul_log_integral_exp_pos_norm_le`
* `ProbabilityTheory.hatGammaPos`, `ProbabilityTheory.phiPos`,
  `ProbabilityTheory.div_two_lt_hatGammaPos`, `ProbabilityTheory.isMinOn_phiPos`
* `ProbabilityTheory.hatGammaNeg`, `ProbabilityTheory.phiNeg`,
  `ProbabilityTheory.hatGammaNeg_pos`, `ProbabilityTheory.isMaxOn_phiNeg`
* `ProbabilityTheory.limsup_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal_le`
* `ProbabilityTheory.tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal`
* `ProbabilityTheory.limsup_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal_le`
* `ProbabilityTheory.tendsto_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal`

## References

* Mihailo Stojnic, *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, arXiv:2606.25501 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian Euclidean-norm exponential bridge to chi-squared -/

section ChiSquaredBridge

/-- Pushing the `m`-fold standard Gaussian product measure forward by the squared Euclidean norm
`g ↦ ∑ j : Fin m, g j ^ 2` produces `chiSquaredMeasure m`. -/
theorem map_sum_sq_pi_gaussianReal_one (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
        (fun g : Fin m → ℝ ↦ ∑ j : Fin m, g j ^ 2) =
      chiSquaredMeasure m := by
  have hmap := map_sum_sq_pi_gaussianReal (ι := Fin m) 1
  simp only [NNReal.coe_one, one_mul, Fintype.card_fin] at hmap
  have hid : ((fun x : ℝ ↦ x) : ℝ → ℝ) = id := rfl
  rwa [hid, Measure.map_id] at hmap

/-- For every `m : ℕ` and `t : ℝ`, `x ↦ exp (t * √x)` is integrable under `chiSquaredMeasure m`. -/
theorem integrable_exp_mul_sqrt_chiSquaredMeasure (m : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * √x)) (chiSquaredMeasure m) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure m) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x)) (chiSquaredMeasure m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, chiSquaredMeasure_zero]
      exact integrable_dirac (by simp)
    · have hmem : (1 / 4 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure m) := by
        rw [integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hm), Set.mem_Iio]
        norm_num
      simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hint_dom :
      Integrable (fun x : ℝ ↦ Real.exp (t ^ 2) * Real.exp ((1 / 4 : ℝ) * x))
        (chiSquaredMeasure m) :=
    hint_exp.const_mul _
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * √x)) (chiSquaredMeasure m) :=
    (Real.continuous_exp.comp
      (continuous_const.mul Real.continuous_sqrt)).measurable.aestronglyMeasurable
  refine hint_dom.mono' haesm ?_
  filter_upwards [ae_nonneg_chiSquaredMeasure (m : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (|t| - √x / 2) ^ 2 := sq_nonneg _
  have hmul : t * √x ≤ |t| * √x :=
    mul_le_mul_of_nonneg_right (le_abs_self t) (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt hx, sq_abs t]

/-- For every `m : ℕ` and `t : ℝ`, `g ↦ exp (t * √(∑ j : Fin m, g j ^ 2))` is integrable under the
`m`-dimensional standard Gaussian product measure. -/
theorem integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal (m : ℕ) (t : ℝ) :
    Integrable (fun g : Fin m → ℝ ↦ Real.exp (t * √(∑ j : Fin m, g j ^ 2)))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have hint := integrable_exp_mul_sqrt_chiSquaredMeasure m t
  rw [← map_sum_sq_pi_gaussianReal_one m] at hint
  have hf_meas : Measurable (fun x : ℝ ↦ Real.exp (t * √x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul Real.continuous_sqrt.measurable)
  have hg_meas : Measurable (fun g : Fin m → ℝ ↦ ∑ j : Fin m, g j ^ 2) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2
  exact (integrable_map_measure hf_meas.aestronglyMeasurable hg_meas.aemeasurable).mp hint

/-- For every `m : ℕ` and `t : ℝ`, the Gaussian Euclidean-norm exponential integral equals the
corresponding `chiSquaredMeasure m` integral. -/
theorem integral_exp_mul_sqrt_sum_sq_eq_chiSquared (m : ℕ) (t : ℝ) :
    (∫ g : Fin m → ℝ, Real.exp (t * √(∑ j : Fin m, g j ^ 2))
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) =
      ∫ x : ℝ, Real.exp (t * √x) ∂(chiSquaredMeasure m) := by
  have hf_meas : Measurable (fun x : ℝ ↦ Real.exp (t * √x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul Real.continuous_sqrt.measurable)
  have hg_meas : Measurable (fun g : Fin m → ℝ ↦ ∑ j : Fin m, g j ^ 2) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2
  rw [← map_sum_sq_pi_gaussianReal_one m,
    integral_map hg_meas.aemeasurable hf_meas.aestronglyMeasurable]

end ChiSquaredBridge

/-! ### 2. Non-asymptotic upper bound for positive exponent -/

section NonAsymptoticUpperBound

/-- **Non-asymptotic upper bound for positive-exponent Gaussian norm exponential integrals.**
For `m n : ℕ`, `0 < n`, `0 ≤ c`, and `c / 2 < γ`,
`n⁻¹ * log ∫ exp (c * √n * √(∑ j, g j ^ 2)) ≤ γ * c - m / (2 * n) * log (1 - c / (2 * γ))`. -/
theorem inv_mul_log_integral_exp_pos_norm_le (m : ℕ) {n : ℕ} (hn : 0 < n) {c γ : ℝ}
    (hc : 0 ≤ c) (hγ : c / 2 < γ) :
    (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin m → ℝ, Real.exp (c * √n * √(∑ j : Fin m, g j ^ 2))
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) ≤
      γ * c - (m : ℝ) / (2 * n) * Real.log (1 - c / (2 * γ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ_pos : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  have h1_pos : 0 < 1 - c / (2 * γ) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  let t : ℝ := c / (4 * γ)
  have ht_lt : t < 2⁻¹ := by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let _ : IsProbabilityMeasure (chiSquaredMeasure m) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, chiSquaredMeasure_zero]
      exact integrable_dirac (by simp)
    · have hmem : t ∈ integrableExpSet id (chiSquaredMeasure m) := by
        rw [integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hm), Set.mem_Iio, one_div]
        exact ht_lt
      simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hint_lhs :
      Integrable (fun x : ℝ ↦ Real.exp (c * √n * √x)) (chiSquaredMeasure m) :=
    integrable_exp_mul_sqrt_chiSquaredMeasure m (c * √n)
  have hint_rhs :
      Integrable (fun x : ℝ ↦ Real.exp ((n : ℝ) * γ * c) * Real.exp (t * x))
        (chiSquaredMeasure m) :=
    hint_exp.const_mul _
  have hmono :
      (∫ x : ℝ, Real.exp (c * √n * √x) ∂(chiSquaredMeasure m)) ≤
        ∫ x : ℝ, Real.exp ((n : ℝ) * γ * c) * Real.exp (t * x) ∂(chiSquaredMeasure m) := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure (m : ℝ)] with x hx
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    let r : ℝ := √x / √n
    have hquad : c * r ≤ γ * c + t * r ^ 2 := by
      have hsq : 0 ≤ (r - 2 * γ) ^ 2 := sq_nonneg _
      dsimp only [t]
      have hnonneg : 0 ≤ c / (4 * γ) := by positivity
      have hmul : 0 ≤ (c / (4 * γ)) * (r - 2 * γ) ^ 2 := mul_nonneg hnonneg hsq
      have hid : (c / (4 * γ)) * (r - 2 * γ) ^ 2 = γ * c + (c / (4 * γ)) * r ^ 2 - c * r := by
        field_simp [hγ_pos.ne']
        ring
      linarith
    have hr_mul : c * √n * √x = (n : ℝ) * (c * r) := by
      dsimp only [r]
      have hsq_n : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnR.le
      have hsn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      calc c * √n * √x = (√n * √n) * (c * (√x / √n)) := by field_simp [hsn_ne]
        _ = (n : ℝ) * (c * (√x / √n)) := by rw [hsq_n]
    have hr_sq : (n : ℝ) * r ^ 2 = x := by
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt hx, Real.sq_sqrt hnR.le]
      field_simp [hnR.ne']
    calc c * √n * √x = (n : ℝ) * (c * r) := hr_mul
      _ ≤ (n : ℝ) * (γ * c + t * r ^ 2) := mul_le_mul_of_nonneg_left hquad hnR.le
      _ = (n : ℝ) * γ * c + t * ((n : ℝ) * r ^ 2) := by ring
      _ = (n : ℝ) * γ * c + t * x := by rw [hr_sq]
  have hrhs_eq :
      (∫ x : ℝ, Real.exp ((n : ℝ) * γ * c) * Real.exp (t * x) ∂(chiSquaredMeasure m)) =
        Real.exp ((n : ℝ) * γ * c) * (1 - c / (2 * γ)) ^ (-((m : ℝ) / 2)) := by
    rw [integral_const_mul]
    have hmgf : (∫ x : ℝ, Real.exp (t * x) ∂(chiSquaredMeasure m)) =
        (1 - 2 * t) ^ (-((m : ℝ) / 2)) := by
      simpa [mgf] using mgf_id_chiSquaredMeasure (Nat.cast_nonneg m) ht_lt
    rw [hmgf]
    congr 2
    dsimp only [t]
    field_simp [hγ_pos.ne']
    ring
  rw [integral_exp_mul_sqrt_sum_sq_eq_chiSquared m (c * √n)]
  have hpos_lhs : 0 < ∫ x : ℝ, Real.exp (c * √n * √x) ∂(chiSquaredMeasure m) :=
    integral_exp_pos hint_lhs
  have hlog := Real.log_le_log hpos_lhs (hmono.trans_eq hrhs_eq)
  rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos h1_pos _).ne',
    Real.log_exp, Real.log_rpow h1_pos] at hlog
  have hlog_mul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
  refine hlog_mul.trans_eq ?_
  field_simp [hnR.ne']
  ring

end NonAsymptoticUpperBound

/-! ### 3. Variational optimization formulas -/

section VariationalFormulas

/-- Optimal positive-exponent rate parameter `(c + √(c ^ 2 + 4 * α)) / 4`. -/
@[expose] def hatGammaPos (c α : ℝ) : ℝ := (c + √(c ^ 2 + 4 * α)) / 4

/-- Positive-exponent variational objective `γ * c - (α / 2) * log (1 - c / (2 * γ))`. -/
@[expose] def phiPos (c α γ : ℝ) : ℝ := γ * c - (α / 2) * Real.log (1 - c / (2 * γ))

/-- Optimal negative-exponent rate parameter `(-c + √(c ^ 2 + 4 * α)) / 4`. -/
@[expose] def hatGammaNeg (c α : ℝ) : ℝ := (-c + √(c ^ 2 + 4 * α)) / 4

/-- Negative-exponent variational objective `-γ * c - (α / 2) * log (1 + c / (2 * γ))`. -/
@[expose] def phiNeg (c α γ : ℝ) : ℝ := -γ * c - (α / 2) * Real.log (1 + c / (2 * γ))

theorem hatGammaPos_def (c α : ℝ) : hatGammaPos c α = (c + √(c ^ 2 + 4 * α)) / 4 := rfl

theorem phiPos_def (c α γ : ℝ) :
    phiPos c α γ = γ * c - (α / 2) * Real.log (1 - c / (2 * γ)) := rfl

theorem hatGammaNeg_def (c α : ℝ) : hatGammaNeg c α = (-c + √(c ^ 2 + 4 * α)) / 4 := rfl

theorem phiNeg_def (c α γ : ℝ) :
    phiNeg c α γ = -γ * c - (α / 2) * Real.log (1 + c / (2 * γ)) := rfl

@[simp, grind =]
theorem phiPos_zero (α γ : ℝ) : phiPos 0 α γ = 0 := by
  simp [phiPos]

@[simp, grind =]
theorem phiNeg_zero (α γ : ℝ) : phiNeg 0 α γ = 0 := by
  simp [phiNeg]

@[simp, grind =]
theorem phiPos_zero_right (c γ : ℝ) : phiPos c 0 γ = γ * c := by
  simp [phiPos]

@[simp, grind =]
theorem phiNeg_zero_right (c γ : ℝ) : phiNeg c 0 γ = -γ * c := by
  simp [phiNeg]

/-- Quadratic equation satisfied by `hatGammaPos c α`: `4 * γ ^ 2 - 2 * c * γ - α = 0`. -/
theorem hatGammaPos_quadratic (c : ℝ) {α : ℝ} (hα : 0 < α) :
    4 * (hatGammaPos c α) ^ 2 - 2 * c * hatGammaPos c α - α = 0 := by
  have hD : 0 ≤ c ^ 2 + 4 * α := by positivity
  have hsq : √(c ^ 2 + 4 * α) ^ 2 = c ^ 2 + 4 * α := Real.sq_sqrt hD
  dsimp only [hatGammaPos]
  linear_combination (1 / 4 : ℝ) * hsq

/-- Quadratic equation satisfied by `hatGammaNeg c α`: `4 * γ ^ 2 + 2 * c * γ - α = 0`. -/
theorem hatGammaNeg_quadratic (c : ℝ) {α : ℝ} (hα : 0 < α) :
    4 * (hatGammaNeg c α) ^ 2 + 2 * c * hatGammaNeg c α - α = 0 := by
  have hD : 0 ≤ c ^ 2 + 4 * α := by positivity
  have hsq : √(c ^ 2 + 4 * α) ^ 2 = c ^ 2 + 4 * α := Real.sq_sqrt hD
  dsimp only [hatGammaNeg]
  linear_combination (1 / 4 : ℝ) * hsq

/-- For every `c : ℝ` and `0 < α`, `c / 2 < hatGammaPos c α`. -/
theorem div_two_lt_hatGammaPos (c : ℝ) {α : ℝ} (hα : 0 < α) :
    c / 2 < hatGammaPos c α := by
  dsimp only [hatGammaPos]
  have hlt : c < √(c ^ 2 + 4 * α) := by
    have hlt_sq : c ^ 2 < c ^ 2 + 4 * α := by linarith
    calc c ≤ |c| := le_abs_self c
      _ = √(c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ < √(c ^ 2 + 4 * α) := Real.sqrt_lt_sqrt (sq_nonneg c) hlt_sq
  linarith

/-- For `0 ≤ c` and `0 < α`, `0 < hatGammaPos c α`. -/
theorem hatGammaPos_pos {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) :
    0 < hatGammaPos c α :=
  lt_of_le_of_lt (by positivity) (div_two_lt_hatGammaPos c hα)

/-- For every `c : ℝ` and `0 < α`, `0 < hatGammaNeg c α`. -/
theorem hatGammaNeg_pos (c : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < hatGammaNeg c α := by
  dsimp only [hatGammaNeg]
  have hlt : c < √(c ^ 2 + 4 * α) := by
    have hlt_sq : c ^ 2 < c ^ 2 + 4 * α := by linarith
    calc c ≤ |c| := le_abs_self c
      _ = √(c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ < √(c ^ 2 + 4 * α) := Real.sqrt_lt_sqrt (sq_nonneg c) hlt_sq
  linarith

private lemma hasDerivAt_phiPos {c α x : ℝ} (hc : 0 ≤ c) (hx : c / 2 < x) :
    HasDerivAt (phiPos c α)
      (c * (4 * x ^ 2 - 2 * c * x - α) / (2 * x * (2 * x - c))) x := by
  have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hx
  have h2xc_pos : 0 < 2 * x - c := by linarith
  have harg_ne : 1 - c / (2 * x) ≠ 0 := by
    have harg_pos : 0 < 1 - c / (2 * x) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    exact harg_pos.ne'
  have hd_lin : HasDerivAt (fun y : ℝ ↦ y * c) c x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const c
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 - c / (2 * y)) (c / (2 * x ^ 2)) x := by
    have hrew : (fun y : ℝ ↦ 1 - c / (2 * y)) = fun y : ℝ ↦ 1 - (c / 2) * y⁻¹ := by
      funext y; ring
    rw [hrew]
    have h1 := ((hasDerivAt_inv hx_pos.ne').const_mul (c / 2)).const_sub 1
    refine h1.congr_deriv ?_
    field_simp [hx_pos.ne']
  have hd_log := (hd_inv.log harg_ne).const_mul (α / 2)
  refine (hd_lin.sub hd_log).congr_deriv ?_
  field_simp [hx_pos.ne', h2xc_pos.ne', harg_ne]
  ring

/-- For `0 ≤ c` and `0 < α`, `hatGammaPos c α` minimizes `phiPos c α` on `Set.Ioi (c / 2)`. -/
theorem isMinOn_phiPos {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) :
    IsMinOn (phiPos c α) (Set.Ioi (c / 2)) (hatGammaPos c α) := by
  let γ₀ := hatGammaPos c α
  have hγ₀_mem : c / 2 < γ₀ := div_two_lt_hatGammaPos c hα
  have hquad : 4 * γ₀ ^ 2 - 2 * c * γ₀ - α = 0 := hatGammaPos_quadratic c hα
  have hpos_sum : 0 < 4 * γ₀ - 2 * c := by linarith
  have hderiv : ∀ x ∈ Ioi (c / 2),
      HasDerivAt (phiPos c α)
        (c * (4 * x ^ 2 - 2 * c * x - α) / (2 * x * (2 * x - c))) x :=
    fun x hx ↦ hasDerivAt_phiPos hc hx
  have hanti : AntitoneOn (phiPos c α) (Ioc (c / 2) γ₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
      (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    have hx' := interior_subset hx
    have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hx'.1
    have h2xc_pos : 0 < 2 * x - c := by linarith [hx'.1]
    have hfac : 4 * x ^ 2 - 2 * c * x - α = (x - γ₀) * (4 * x + (4 * γ₀ - 2 * c)) := by
      linear_combination hquad
    rw [hfac]
    have hnum_np : c * ((x - γ₀) * (4 * x + (4 * γ₀ - 2 * c))) ≤ 0 := by
      have h1 : (x - γ₀) * (4 * x + (4 * γ₀ - 2 * c)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx'.2) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos hc h1
    exact div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)
  have hmono : MonotoneOn (phiPos c α) (Ici γ₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx ↦ (hderiv x (hγ₀_mem.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hderiv x (hγ₀_mem.trans_le (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    have hx' : γ₀ ≤ x := interior_subset hx
    have hx_gt : c / 2 < x := hγ₀_mem.trans_le hx'
    have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hx_gt
    have h2xc_pos : 0 < 2 * x - c := by linarith
    have hfac : 4 * x ^ 2 - 2 * c * x - α = (x - γ₀) * (4 * x + (4 * γ₀ - 2 * c)) := by
      linear_combination hquad
    rw [hfac]
    have hnum_nn : 0 ≤ c * ((x - γ₀) * (4 * x + (4 * γ₀ - 2 * c))) :=
      mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hx') (by linarith))
    exact div_nonneg hnum_nn (by positivity)
  intro γ hγ
  rcases le_total γ γ₀ with hle | hge
  · exact hanti ⟨hγ, hle⟩ ⟨hγ₀_mem, le_rfl⟩ hle
  · exact hmono le_rfl hge hge

private lemma hasDerivAt_phiNeg {c α x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    HasDerivAt (phiNeg c α)
      (-c * (4 * x ^ 2 + 2 * c * x - α) / (2 * x * (2 * x + c))) x := by
  have h2xc_pos : 0 < 2 * x + c := by linarith
  have harg_ne : 1 + c / (2 * x) ≠ 0 := by
    have harg_pos : 0 < 1 + c / (2 * x) := by positivity
    exact harg_pos.ne'
  have hd_lin : HasDerivAt (fun y : ℝ ↦ -y * c) (-c) x := by
    have h := ((hasDerivAt_id' x).neg).mul_const c
    refine h.congr_deriv ?_
    ring
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 + c / (2 * y)) (-(c / (2 * x ^ 2))) x := by
    have hrew : (fun y : ℝ ↦ 1 + c / (2 * y)) = fun y : ℝ ↦ 1 + (c / 2) * y⁻¹ := by
      funext y; ring
    rw [hrew]
    have h1 := ((hasDerivAt_inv hx.ne').const_mul (c / 2)).const_add 1
    refine h1.congr_deriv ?_
    field_simp [hx.ne']
  have hd_log := (hd_inv.log harg_ne).const_mul (α / 2)
  refine (hd_lin.sub hd_log).congr_deriv ?_
  field_simp [hx.ne', h2xc_pos.ne', harg_ne]
  ring

/-- For `0 ≤ c` and `0 < α`, `hatGammaNeg c α` maximizes `phiNeg c α` on `Set.Ioi 0`. -/
theorem isMaxOn_phiNeg {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) :
    IsMaxOn (phiNeg c α) (Set.Ioi 0) (hatGammaNeg c α) := by
  let γ₁ := hatGammaNeg c α
  have hγ₁_mem : 0 < γ₁ := hatGammaNeg_pos c hα
  have hquad : 4 * γ₁ ^ 2 + 2 * c * γ₁ - α = 0 := hatGammaNeg_quadratic c hα
  have hpos_sum : 0 < 4 * γ₁ + 2 * c := by linarith
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (phiNeg c α)
        (-c * (4 * x ^ 2 + 2 * c * x - α) / (2 * x * (2 * x + c))) x :=
    fun x hx ↦ hasDerivAt_phiNeg hc hx
  have hmono : MonotoneOn (phiNeg c α) (Ioc 0 γ₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    have hx' := interior_subset hx
    have hx_pos : 0 < x := hx'.1
    have h2xc_pos : 0 < 2 * x + c := by linarith
    have hfac : 4 * x ^ 2 + 2 * c * x - α = (x - γ₁) * (4 * x + (4 * γ₁ + 2 * c)) := by
      linear_combination hquad
    rw [hfac]
    have hnum_nn : 0 ≤ -c * ((x - γ₁) * (4 * x + (4 * γ₁ + 2 * c))) := by
      have h1 : (x - γ₁) * (4 * x + (4 * γ₁ + 2 * c)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx'.2) (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) h1
    exact div_nonneg hnum_nn (by positivity)
  have hanti : AntitoneOn (phiNeg c α) (Ici γ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x hx ↦ (hderiv x (hγ₁_mem.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hderiv x (hγ₁_mem.trans_le (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    have hx' : γ₁ ≤ x := interior_subset hx
    have hx_pos : 0 < x := hγ₁_mem.trans_le hx'
    have h2xc_pos : 0 < 2 * x + c := by linarith
    have hfac : 4 * x ^ 2 + 2 * c * x - α = (x - γ₁) * (4 * x + (4 * γ₁ + 2 * c)) := by
      linear_combination hquad
    rw [hfac]
    have hnum_np : -c * ((x - γ₁) * (4 * x + (4 * γ₁ + 2 * c))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
        (mul_nonneg (sub_nonneg.mpr hx') (by linarith))
    exact div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)
  intro γ hγ
  rcases le_total γ γ₁ with hle | hge
  · exact hmono ⟨hγ, hle⟩ ⟨hγ₁_mem, le_rfl⟩ hle
  · exact hanti le_rfl hge hge

end VariationalFormulas

/-! ### 4. Asymptotic Laplace limits -/

section LaplaceAsymptotics

private lemma tendsto_natCast_mul_div_atTop {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
  have hmul : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n) * (n : ℝ)) atTop atTop :=
    hm.pos_mul_atTop hα tendsto_natCast_atTop_atTop
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hnR]

/-- Unified tilted-Gamma Chebyshev lower bound: for any `β : ℝ`, `y₀ > 0`, `α > 0`, and
`m n / n → α`, eventually
`n⁻¹ * log ∫ exp (β * √n * √x) ∂χ²(m n) ≥ β * √y₀ - (y₀ - α - α * log (y₀ / α)) / 2 - ε`. -/
private lemma eventually_lower_bound_chiSquared_exp_sqrt {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (β y₀ : ℝ) (hy₀ : 0 < y₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      β * √y₀ - (y₀ - α - α * Real.log (y₀ / α)) / 2 - ε ≤
        (n : ℝ)⁻¹ * Real.log
          (∫ x : ℝ, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n))) := by
  let target : ℝ := β * √y₀ - (y₀ - α - α * Real.log (y₀ / α)) / 2
  let tInf : ℝ := 1 / 2 - α / (2 * y₀)
  let B : ℝ → ℝ := fun δ ↦ min (β * √(y₀ - δ)) (β * √(y₀ + δ))
  let LInf : ℝ → ℝ := fun δ ↦
    B δ - tInf * y₀ - |tInf| * δ + (α / 2) * Real.log (y₀ / α)
  have hLInf0 : LInf 0 = target := by
    dsimp only [LInf, B, target, tInf]
    rw [sub_zero, add_zero, min_self, mul_zero, sub_zero]
    field_simp [hy₀.ne']
    ring
  have hcont : ContinuousAt LInf 0 := by
    dsimp only [LInf, B]
    have h1 : ContinuousAt (fun δ : ℝ ↦ β * √(y₀ - δ)) 0 :=
      continuousAt_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
    have h2 : ContinuousAt (fun δ : ℝ ↦ β * √(y₀ + δ)) 0 :=
      continuousAt_const.mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt
    exact ((((h1.min h2).sub continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id)).add continuousAt_const)
  have hmem : LInf ⁻¹' Ioi (target - ε) ∈ 𝓝 (0 : ℝ) := by
    refine hcont.preimage_mem_nhds ?_
    rw [hLInf0]
    exact Ioi_mem_nhds (by linarith)
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_gt⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < y₀ / 2 ∧ target - ε < LInf δ := by
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨η, hη_pos, hη⟩ := hmem
    let δ := min (η / 2) (y₀ / 4)
    refine ⟨δ, lt_min (by positivity) (by positivity),
      (min_le_right _ _).trans_lt (by linarith), ?_⟩
    have hdist : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by positivity))]
      exact (min_le_left _ _).trans_lt (by linarith)
    exact hη hdist
  have hm_top : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_mul_div_atTop hα hm
  have hr_tend : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (2 * n * y₀)) atTop (𝓝 (α / (2 * y₀))) := by
    have hrew : (fun n : ℕ ↦ (m n : ℝ) / (2 * n * y₀)) =
        fun n : ℕ ↦ ((m n : ℝ) / n) / (2 * y₀) := by
      funext n; ring
    rw [hrew]
    exact hm.div_const (2 * y₀)
  have ht_tend : Tendsto (fun n : ℕ ↦ 1 / 2 - (m n : ℝ) / (2 * n * y₀)) atTop (𝓝 tInf) :=
    tendsto_const_nhds.sub hr_tend
  have hZ_tend : Tendsto (fun n : ℕ ↦
      -((m n : ℝ) / (2 * n)) * Real.log (2 * ((m n : ℝ) / (2 * n * y₀)))) atTop
      (𝓝 ((α / 2) * Real.log (y₀ / α))) := by
    have harg : Tendsto (fun n : ℕ ↦ 2 * ((m n : ℝ) / (2 * n * y₀))) atTop (𝓝 (α / y₀)) := by
      have h1 := hr_tend.const_mul 2
      have heq : 2 * (α / (2 * y₀)) = α / y₀ := by field_simp [hy₀.ne']
      rwa [heq] at h1
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (2 * ((m n : ℝ) / (2 * n * y₀)))) atTop
        (𝓝 (Real.log (α / y₀))) :=
      (Real.continuousAt_log (div_pos hα hy₀).ne').tendsto.comp harg
    have hcoef : Tendsto (fun n : ℕ ↦ -((m n : ℝ) / (2 * n))) atTop (𝓝 (-(α / 2))) := by
      have hrew : (fun n : ℕ ↦ -((m n : ℝ) / (2 * n))) =
          fun n : ℕ ↦ -(((m n : ℝ) / n) / 2) := by
        funext n; ring
      rw [hrew]
      exact (hm.div_const 2).neg
    have hlim : -(α / 2) * Real.log (α / y₀) = (α / 2) * Real.log (y₀ / α) := by
      rw [← inv_div α y₀, Real.log_inv]
      ring
    simpa only [hlim] using hcoef.mul hlog
  have hLn_tend : Tendsto (fun n : ℕ ↦
      B δ - (1 / 2 - (m n : ℝ) / (2 * n * y₀)) * y₀ -
        |1 / 2 - (m n : ℝ) / (2 * n * y₀)| * δ +
        -((m n : ℝ) / (2 * n)) * Real.log (2 * ((m n : ℝ) / (2 * n * y₀))) +
        (n : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 (LInf δ)) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log (1 / 2))
    have hsub1 : Tendsto (fun n : ℕ ↦
        B δ - (1 / 2 - (m n : ℝ) / (2 * n * y₀)) * y₀) atTop (𝓝 (B δ - tInf * y₀)) :=
      tendsto_const_nhds.sub (ht_tend.mul_const y₀)
    have hsub2 := hsub1.sub (ht_tend.abs.mul_const δ)
    have h1 := (hsub2.add hZ_tend).add hinv_log
    simpa only [LInf, add_zero] using h1
  have hcheb_small : ∀ᶠ n : ℕ in atTop, 2 * y₀ ^ 2 / ((m n : ℝ) * δ ^ 2) ≤ 1 / 2 := by
    have ht0 : Tendsto (fun n : ℕ ↦ 2 * y₀ ^ 2 / ((m n : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hm_top.atTop_mul_const (sq_pos_of_pos hδ_pos))
    exact ht0 (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hLn_gt : ∀ᶠ n : ℕ in atTop, target - ε <
      B δ - (1 / 2 - (m n : ℝ) / (2 * n * y₀)) * y₀ -
        |1 / 2 - (m n : ℝ) / (2 * n * y₀)| * δ +
        -((m n : ℝ) / (2 * n)) * Real.log (2 * ((m n : ℝ) / (2 * n * y₀))) +
        (n : ℝ)⁻¹ * Real.log (1 / 2) :=
    hLn_tend (Ioi_mem_nhds hδ_gt)
  filter_upwards [eventually_gt_atTop 0,
    hm (Ioi_mem_nhds (by linarith : α / 2 < α)), hcheb_small, hLn_gt]
    with n hn hm_gt hcheb hLn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m n := by
    have h1 : (α / 2) * n < m n := (lt_div_iff₀ hnR).mp hm_gt
    linarith [mul_pos (half_pos hα) hnR]
  have ha_pos : (0 : ℝ) < (m n : ℝ) / 2 := half_pos hmR
  let r : ℝ := (m n : ℝ) / (2 * n * y₀)
  have hr_pos : 0 < r := by positivity
  let t : ℝ := 1 / 2 - r
  have ht_lt : t < 1 / 2 := by dsimp only [t]; linarith
  let ν : Measure ℝ := gammaMeasure ((m n : ℝ) / 2) r
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure ha_pos hr_pos
  let _ : IsProbabilityMeasure (chiSquaredMeasure (m n)) :=
    isProbabilityMeasure_chiSquaredMeasure hmR.le
  have htilt : (chiSquaredMeasure (m n)).tilted (t * ·) = ν := by
    rw [chiSquaredMeasure_eq_gammaMeasure hmR]
    rw [gammaMeasure_tilted_mul ha_pos one_half_pos ht_lt]
    congr 1
    dsimp only [t]
    ring
  let s : Set ℝ := Icc ((n : ℝ) * (y₀ - δ)) ((n : ℝ) * (y₀ + δ))
  have hs_meas : MeasurableSet s := measurableSet_Icc
  have hint_t : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure (m n)) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure (m n)) := by
      rw [integrableExpSet_id_chiSquaredMeasure hmR, Set.mem_Iio]
      exact ht_lt
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hZ_eq : (∫ x : ℝ, Real.exp (t * x) ∂(chiSquaredMeasure (m n))) =
      (2 * r) ^ (-((m n : ℝ) / 2)) := by
    have hmgf := mgf_id_chiSquaredMeasure hmR.le (by simpa only [one_div] using ht_lt)
    simp only [mgf, id_eq] at hmgf
    rw [hmgf]
    congr 1
    dsimp only [t]; ring
  have hZ_pos : 0 < (2 * r) ^ (-((m n : ℝ) / 2)) := Real.rpow_pos_of_pos (by positivity) _
  have hset_tilt : (∫ x in s, Real.exp (t * x) ∂(chiSquaredMeasure (m n))) =
      (2 * r) ^ (-((m n : ℝ) / 2)) * ν.real s := by
    have hst := setIntegral_tilted' (μ := chiSquaredMeasure (m n)) (t * ·)
      (fun _ ↦ (1 : ℝ)) hs_meas
    rw [htilt, setIntegral_const, smul_eq_mul, mul_one] at hst
    have hrhs : (∫ x in s, (Real.exp (t * x) /
          ∫ y : ℝ, Real.exp (t * y) ∂(chiSquaredMeasure (m n))) • (1 : ℝ)
          ∂(chiSquaredMeasure (m n))) =
        (∫ x in s, Real.exp (t * x) ∂(chiSquaredMeasure (m n))) /
          (2 * r) ^ (-((m n : ℝ) / 2)) := by
      simp only [smul_eq_mul, mul_one, hZ_eq]
      exact integral_div _ _
    rw [hrhs] at hst
    exact ((div_eq_iff hZ_pos.ne').mp hst.symm).trans (mul_comm _ _)
  have hcheb_s : 1 / 2 ≤ ν.real s := by
    have hmemLp : MemLp id 2 ν := memLp_id_gammaMeasure ha_pos hr_pos
    have hmean : ν[id] = (n : ℝ) * y₀ := by
      change ∫ x : ℝ, x ∂ν = (n : ℝ) * y₀
      rw [integral_id_gammaMeasure ha_pos hr_pos]
      dsimp only [r]
      field_simp [hmR.ne', hnR.ne', hy₀.ne']
    have hvar : variance id ν = 2 * (n : ℝ) ^ 2 * y₀ ^ 2 / (m n : ℝ) := by
      rw [variance_id_gammaMeasure ha_pos hr_pos]
      dsimp only [r]
      field_simp [hmR.ne', hnR.ne', hy₀.ne']
    have hmeas_ge := meas_ge_le_variance_div_sq hmemLp (c := (n : ℝ) * δ) (mul_pos hnR hδ_pos)
    rw [hmean, hvar] at hmeas_ge
    have hsub : sᶜ ⊆ {x : ℝ | (n : ℝ) * δ ≤ |x - (n : ℝ) * y₀|} := by
      intro x hx
      simp only [s, mem_compl_iff, mem_Icc, not_and, not_le] at hx
      simp only [Set.mem_ofPred_eq]
      rcases lt_or_ge x ((n : ℝ) * (y₀ - δ)) with hlt | hge
      · have h1 : (n : ℝ) * δ < (n : ℝ) * y₀ - x := by linarith
        exact h1.le.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      · have h2 := hx hge
        have h3 : (n : ℝ) * δ < x - (n : ℝ) * y₀ := by linarith
        exact h3.le.trans (le_abs_self _)
    have hcompl_le : ν.real sᶜ ≤ 2 * y₀ ^ 2 / ((m n : ℝ) * δ ^ 2) := by
      have hm1 : ν.real sᶜ ≤ ν.real {x : ℝ | (n : ℝ) * δ ≤ |x - (n : ℝ) * y₀|} :=
        measureReal_mono hsub
      have hm2 : ν.real {x : ℝ | (n : ℝ) * δ ≤ |x - (n : ℝ) * y₀|} ≤
          (2 * (n : ℝ) ^ 2 * y₀ ^ 2 / (m n : ℝ)) / ((n : ℝ) * δ) ^ 2 := by
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_ge
        rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
        exact htoReal
      have heq : (2 * (n : ℝ) ^ 2 * y₀ ^ 2 / (m n : ℝ)) / ((n : ℝ) * δ) ^ 2 =
          2 * y₀ ^ 2 / ((m n : ℝ) * δ ^ 2) := by
        field_simp [hmR.ne', hnR.ne', hδ_pos.ne']
      exact hm1.trans (hm2.trans_eq heq)
    have hcompl_eq : ν.real sᶜ = 1 - ν.real s := probReal_compl_eq_one_sub hs_meas
    linarith
  have hint_full :
      Integrable (fun x : ℝ ↦ Real.exp (β * √n * √x)) (chiSquaredMeasure (m n)) :=
    integrable_exp_mul_sqrt_chiSquaredMeasure (m n) (β * √n)
  have hpt : ∀ x ∈ s,
      Real.exp ((n : ℝ) * (B δ - t * y₀ - |t| * δ)) * Real.exp (t * x) ≤
        Real.exp (β * √n * √x) := fun x hx ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hyδ_pos : 0 < y₀ - δ := by linarith
    have hsqrt_lo : (n : ℝ) * √(y₀ - δ) ≤ √n * √x := by
      have h1 : √((n : ℝ) * (y₀ - δ)) ≤ √x := Real.sqrt_le_sqrt hx.1
      rw [Real.sqrt_mul hnR.le] at h1
      calc (n : ℝ) * √(y₀ - δ) = (√n * √n) * √(y₀ - δ) := by rw [Real.mul_self_sqrt hnR.le]
        _ = √n * (√n * √(y₀ - δ)) := by ring
        _ ≤ √n * √x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg n)
    have hsqrt_hi : √n * √x ≤ (n : ℝ) * √(y₀ + δ) := by
      have h1 : √x ≤ √((n : ℝ) * (y₀ + δ)) := Real.sqrt_le_sqrt hx.2
      rw [Real.sqrt_mul hnR.le] at h1
      calc √n * √x ≤ √n * (√n * √(y₀ + δ)) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg n)
        _ = (√n * √n) * √(y₀ + δ) := by ring
        _ = (n : ℝ) * √(y₀ + δ) := by rw [Real.mul_self_sqrt hnR.le]
    have hβ_bound : (n : ℝ) * B δ ≤ β * √n * √x := by
      rcases le_total 0 β with hβ | hβ
      · calc (n : ℝ) * B δ ≤ (n : ℝ) * (β * √(y₀ - δ)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hnR.le
          _ = β * ((n : ℝ) * √(y₀ - δ)) := by ring
          _ ≤ β * (√n * √x) := mul_le_mul_of_nonneg_left hsqrt_lo hβ
          _ = β * √n * √x := by ring
      · calc (n : ℝ) * B δ ≤ (n : ℝ) * (β * √(y₀ + δ)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hnR.le
          _ = β * ((n : ℝ) * √(y₀ + δ)) := by ring
          _ ≤ β * (√n * √x) := mul_le_mul_of_nonpos_left hsqrt_hi hβ
          _ = β * √n * √x := by ring
    have ht_bound : t * x ≤ (n : ℝ) * (t * y₀ + |t| * δ) := by
      have habs : |x - (n : ℝ) * y₀| ≤ (n : ℝ) * δ := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have hmul : t * (x - (n : ℝ) * y₀) ≤ |t| * ((n : ℝ) * δ) :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg t))
      linarith
    linarith
  have hmono_s :
      Real.exp ((n : ℝ) * (B δ - t * y₀ - |t| * δ)) *
          ∫ x in s, Real.exp (t * x) ∂(chiSquaredMeasure (m n)) ≤
        ∫ x in s, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_t.integrableOn.const_mul _) hint_full.integrableOn
      hs_meas hpt
  have hfull_ge :
      ∫ x in s, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n)) ≤
        ∫ x : ℝ, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n)) :=
    setIntegral_le_integral hint_full (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hlower_prod :
      Real.exp ((n : ℝ) * (B δ - t * y₀ - |t| * δ)) * (2 * r) ^ (-((m n : ℝ) / 2)) * (1 / 2) ≤
        ∫ x : ℝ, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n)) := by
    calc Real.exp ((n : ℝ) * (B δ - t * y₀ - |t| * δ)) * (2 * r) ^ (-((m n : ℝ) / 2)) * (1 / 2)
        ≤ Real.exp ((n : ℝ) * (B δ - t * y₀ - |t| * δ)) *
            ((2 * r) ^ (-((m n : ℝ) / 2)) * ν.real s) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hcheb_s (by positivity)
      _ = Real.exp ((n : ℝ) * (B δ - t * y₀ - |t| * δ)) *
            ∫ x in s, Real.exp (t * x) ∂(chiSquaredMeasure (m n)) := by rw [hset_tilt]
      _ ≤ ∫ x in s, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n)) := hmono_s
      _ ≤ ∫ x : ℝ, Real.exp (β * √n * √x) ∂(chiSquaredMeasure (m n)) := hfull_ge
  have hlog := Real.log_le_log (by positivity) hlower_prod
  rw [Real.log_mul (by positivity) (by norm_num),
    Real.log_mul (Real.exp_ne_zero _) hZ_pos.ne',
    Real.log_exp, Real.log_rpow (by positivity)] at hlog
  have hlog_mul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
  have heq_rhs : (n : ℝ)⁻¹ * (((n : ℝ) * (B δ - t * y₀ - |t| * δ) +
        -((m n : ℝ) / 2) * Real.log (2 * r)) + Real.log (1 / 2)) =
      B δ - (1 / 2 - (m n : ℝ) / (2 * n * y₀)) * y₀ -
        |1 / 2 - (m n : ℝ) / (2 * n * y₀)| * δ +
        -((m n : ℝ) / (2 * n)) * Real.log (2 * ((m n : ℝ) / (2 * n * y₀))) +
        (n : ℝ)⁻¹ * Real.log (1 / 2) := by
    dsimp only [t, r]
    field_simp [hnR.ne', hy₀.ne']
  rw [heq_rhs] at hlog_mul
  exact hLn.le.trans hlog_mul

private lemma phiPos_eq_psi {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) :
    let γ₀ := hatGammaPos c α
    let y₀ := 4 * γ₀ ^ 2
    phiPos c α γ₀ = c * √y₀ - (y₀ - α - α * Real.log (y₀ / α)) / 2 := by
  intro γ₀ y₀
  have hγ₀_pos : 0 < γ₀ := hatGammaPos_pos hc hα
  have hquad : 4 * γ₀ ^ 2 - 2 * c * γ₀ - α = 0 := hatGammaPos_quadratic c hα
  have h2γc_pos : 0 < 2 * γ₀ - c := by
    have h := div_two_lt_hatGammaPos c hα
    linarith
  have hy₀_sqrt : √y₀ = 2 * γ₀ := by
    dsimp only [y₀]
    rw [show (4 : ℝ) * γ₀ ^ 2 = (2 * γ₀) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hratio : y₀ / α = (1 - c / (2 * γ₀))⁻¹ := by
    dsimp only [y₀]
    have hα_eq : α = 2 * γ₀ * (2 * γ₀ - c) := by linarith
    rw [hα_eq]
    field_simp [hγ₀_pos.ne', h2γc_pos.ne']
    ring
  dsimp only [phiPos]
  rw [hy₀_sqrt, hratio, Real.log_inv]
  dsimp only [y₀]
  linear_combination (1 / 2 : ℝ) * hquad

private lemma psiNeg_eq_phiNeg {c α : ℝ} (hα : 0 < α) :
    let γ₁ := hatGammaNeg c α
    let y₁ := 4 * γ₁ ^ 2
    phiNeg c α γ₁ = -c * √y₁ - (y₁ - α - α * Real.log (y₁ / α)) / 2 := by
  intro γ₁ y₁
  have hγ₁_pos : 0 < γ₁ := hatGammaNeg_pos c hα
  have hquad : 4 * γ₁ ^ 2 + 2 * c * γ₁ - α = 0 := hatGammaNeg_quadratic c hα
  have h2γc_pos : 0 < 2 * γ₁ + c := by
    have hα_eq : α = 2 * γ₁ * (2 * γ₁ + c) := by linarith
    have hmul_pos : 0 < 2 * γ₁ * (2 * γ₁ + c) := hα_eq ▸ hα
    exact pos_of_mul_pos_right hmul_pos (by positivity)
  have hy₁_sqrt : √y₁ = 2 * γ₁ := by
    dsimp only [y₁]
    rw [show (4 : ℝ) * γ₁ ^ 2 = (2 * γ₁) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hratio : y₁ / α = (1 + c / (2 * γ₁))⁻¹ := by
    dsimp only [y₁]
    have hα_eq : α = 2 * γ₁ * (2 * γ₁ + c) := by linarith
    rw [hα_eq]
    field_simp [hγ₁_pos.ne', h2γc_pos.ne']
    ring
  dsimp only [phiNeg]
  rw [hy₁_sqrt, hratio, Real.log_inv]
  dsimp only [y₁]
  linear_combination (1 / 2 : ℝ) * hquad

/-- Upper bound for `psiNeg c α y`: for every `α > 0`, `c : ℝ`, and `y > 0`,
`-c * √y - (y - α - α * log (y / α)) / 2 ≤ phiNeg c α (hatGammaNeg c α)`. -/
private lemma psiNeg_le_phiNeg {c α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    -c * √y - (y - α - α * Real.log (y / α)) / 2 ≤ phiNeg c α (hatGammaNeg c α) := by
  let γ₁ := hatGammaNeg c α
  let s₁ := 2 * γ₁
  have hγ₁_pos : 0 < γ₁ := hatGammaNeg_pos c hα
  have hs₁_pos : 0 < s₁ := by positivity
  have hquad : s₁ ^ 2 + c * s₁ - α = 0 := by
    dsimp only [s₁, γ₁]
    linear_combination hatGammaNeg_quadratic c hα
  have hy₁_pos : 0 < s₁ ^ 2 := sq_pos_of_pos hs₁_pos
  have hphi_eq : phiNeg c α γ₁ =
      -c * s₁ - (s₁ ^ 2 - α - α * Real.log (s₁ ^ 2 / α)) / 2 := by
    have h := psiNeg_eq_phiNeg (c := c) hα
    dsimp only at h
    have hy1 : 4 * γ₁ ^ 2 = s₁ ^ 2 := by dsimp only [s₁]; ring
    have hsq : √(4 * γ₁ ^ 2) = s₁ := by
      rw [show (4 : ℝ) * γ₁ ^ 2 = s₁ ^ 2 by dsimp only [s₁]; ring, Real.sqrt_sq hs₁_pos.le]
    rwa [hsq, hy1] at h
  let s := √y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hlog_div : Real.log (y / s₁ ^ 2) = 2 * Real.log (s / s₁) := by
    rw [show y / s₁ ^ 2 = (s / s₁) ^ 2 by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt hy.le]]
    exact Real.log_pow (s / s₁) 2
  have hlog_le : Real.log (s / s₁) ≤ s / s₁ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hs_pos hs₁_pos)
  have hlog_split : Real.log (y / α) = Real.log (y / s₁ ^ 2) + Real.log (s₁ ^ 2 / α) := by
    rw [← Real.log_mul (div_pos hy hy₁_pos).ne' (div_pos hy₁_pos hα).ne']
    congr 1
    field_simp [hy₁_pos.ne']
  rw [hphi_eq, hlog_split, hlog_div]
  have h1 : α * Real.log (s / s₁) ≤ α * (s / s₁ - 1) :=
    mul_le_mul_of_nonneg_left hlog_le hα.le
  have h2 : α * (s / s₁ - 1) = (s₁ + c) * (s - s₁) := by
    have hα_eq : α = s₁ * (s₁ + c) := by linarith
    rw [hα_eq]
    field_simp [hs₁_pos.ne']
  have hy_eq : y = s ^ 2 := (Real.sq_sqrt hy.le).symm
  have hsq : 0 ≤ (s - s₁) ^ 2 / 2 := by positivity
  linarith [h1, h2, hy_eq]

/-- **Asymptotic Laplace `limsup` upper bound for positive exponent.** -/
theorem limsup_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal_le
    {m : ℕ → ℕ} {α c : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hc : 0 ≤ c) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1))) atTop ≤
      phiPos c α (hatGammaPos c α) := by
  let γ₀ := hatGammaPos c α
  have hγ₀_gt : c / 2 < γ₀ := div_two_lt_hatGammaPos c hα
  let rhs : ℕ → ℝ := fun n ↦
    γ₀ * c - (m n : ℝ) / (2 * n) * Real.log (1 - c / (2 * γ₀))
  have hrhs_tend : Tendsto rhs atTop (𝓝 (phiPos c α γ₀)) := by
    dsimp only [rhs, phiPos]
    have hrew : (fun n : ℕ ↦ (m n : ℝ) / (2 * n)) = fun n : ℕ ↦ ((m n : ℝ) / n) / 2 := by
      funext n; ring
    have h1 : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (2 * n)) atTop (𝓝 (α / 2)) := by
      rw [hrew]; exact hm.div_const 2
    exact tendsto_const_nhds.sub (h1.mul_const _)
  have hle : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)) ≤ rhs n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_mul_log_integral_exp_pos_norm_le (m n) hn hc hγ₀_gt
  have hnn : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : IsProbabilityMeasure (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) :=
      Measure.pi.instIsProbabilityMeasure _
    have hint := integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal (m n) (c * √n)
    have hge1 : (1 : ℝ) ≤ ∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
        ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) := by
      have h1 : (1 : ℝ) = ∫ _ : Fin (m n) → ℝ, (1 : ℝ)
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) := by simp
      rw [h1]
      refine integral_mono (integrable_const 1) hint fun g ↦ ?_
      exact Real.one_le_exp (by positivity)
    exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
  have hcob : atTop.IsCoboundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1))) :=
    (isBoundedUnder_of_eventually_ge hnn).isCoboundedUnder_le
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) rhs := hrhs_tend.isBoundedUnder_le
  exact (limsup_le_limsup hle hcob hbdd).trans_eq hrhs_tend.limsup_eq

/-- **Asymptotic Laplace limit for positive exponent.** If `m n / n → α > 0` and `0 ≤ c`, then
`n⁻¹ * log ∫ exp (c * √n * √(∑ j, g j ^ 2)) → phiPos c α (hatGammaPos c α)`. -/
theorem tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal
    {m : ℕ → ℕ} {α c : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)))
      atTop (𝓝 (phiPos c α (hatGammaPos c α))) := by
  let γ₀ := hatGammaPos c α
  let y₀ := 4 * γ₀ ^ 2
  have hγ₀_pos : 0 < γ₀ := hatGammaPos_pos hc hα
  have hy₀_pos : 0 < y₀ := by positivity
  have hγ₀_gt : c / 2 < γ₀ := div_two_lt_hatGammaPos c hα
  have hphi_eq : phiPos c α γ₀ = c * √y₀ - (y₀ - α - α * Real.log (y₀ / α)) / 2 :=
    phiPos_eq_psi hc hα
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup_tend : Tendsto (fun n : ℕ ↦
      γ₀ * c - (m n : ℝ) / (2 * n) * Real.log (1 - c / (2 * γ₀)))
      atTop (𝓝 (phiPos c α γ₀)) := by
    dsimp only [phiPos]
    have hrew : (fun n : ℕ ↦ (m n : ℝ) / (2 * n)) = fun n : ℕ ↦ ((m n : ℝ) / n) / 2 := by
      funext n; ring
    have h1 : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (2 * n)) atTop (𝓝 (α / 2)) := by
      rw [hrew]; exact hm.div_const 2
    exact tendsto_const_nhds.sub (h1.mul_const _)
  have hup_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)) < phiPos c α γ₀ + ε := by
    filter_upwards [eventually_gt_atTop 0,
      hup_tend (Iio_mem_nhds (by linarith : phiPos c α γ₀ < phiPos c α γ₀ + ε))] with n hn hlt
    exact (inv_mul_log_integral_exp_pos_norm_le (m n) hn hc hγ₀_gt).trans_lt hlt
  have hlo_ev : ∀ᶠ n : ℕ in atTop,
      phiPos c α γ₀ - ε / 2 ≤ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)) := by
    have hlo := eventually_lower_bound_chiSquared_exp_sqrt hα hm c y₀ hy₀_pos
      (by positivity : 0 < ε / 2)
    filter_upwards [hlo] with n hn
    rw [← hphi_eq] at hn
    rw [integral_exp_mul_sqrt_sum_sq_eq_chiSquared (m n) (c * √n)]
    exact hn
  have hboth := (hup_ev.and hlo_ev)
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N, hN⟩ := hboth
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma setIntegral_Ioc_partition {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (y : ℕ → ℝ) (hy_mono : ∀ k : ℕ, y k ≤ y (k + 1)) (K : ℕ) :
    (∫ x in Ioc (y 0) (y K), f x ∂μ) =
      ∑ k ∈ Finset.range K, ∫ x in Ioc (y k) (y (k + 1)), f x ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hy0K : y 0 ≤ y K := by
      clear ih
      induction K with
      | zero => exact le_rfl
      | succ k ihk => exact ihk.trans (hy_mono k)
    have hunion : Ioc (y 0) (y (K + 1)) = Ioc (y 0) (y K) ∪ Ioc (y K) (y (K + 1)) :=
      (Ioc_union_Ioc_eq_Ioc hy0K (hy_mono K)).symm
    have hdisj : Disjoint (Ioc (y 0) (y K)) (Ioc (y K) (y (K + 1))) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn,
      ih, Finset.sum_range_succ]

private lemma eventually_upper_bound_chiSquared_neg_exp_sqrt {m : ℕ → ℕ} {α c : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hc : 0 ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log
          (∫ x : ℝ, Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
        phiNeg c α (hatGammaNeg c α) + ε := by
  let φ := phiNeg c α (hatGammaNeg c α)
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hφ0 : phiNeg 0 α (hatGammaNeg 0 α) = 0 := by simp [phiNeg]
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : IsProbabilityMeasure (chiSquaredMeasure (m n)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Real.log_one, mul_zero]
    rw [hφ0, zero_add]
    exact hε.le
  let t₀ : ℝ := min (1 / 2) (Real.exp (-1 + 2 * φ / α))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (Real.exp_pos _)
  have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_left _ _
  let a : ℝ := t₀ * α
  have ha_pos : 0 < a := mul_pos ht₀_pos hα
  have ha_rate : -(α / 2) * (-(1 - a / α) - Real.log (a / α)) < φ + ε / 4 := by
    have ha_div : a / α = t₀ := by dsimp only [a]; field_simp [hα.ne']
    rw [ha_div]
    have hlog_t₀ : Real.log t₀ ≤ -1 + 2 * φ / α :=
      (Real.log_le_log ht₀_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
    have h1 : -(α / 2) * (-(1 - t₀) - Real.log t₀) =
        (α / 2) * (1 + Real.log t₀) - (α / 2) * t₀ := by ring
    have h2 : (α / 2) * (1 + Real.log t₀) ≤ φ := by
      calc (α / 2) * (1 + Real.log t₀) ≤ (α / 2) * (1 + (-1 + 2 * φ / α)) := by gcongr
        _ = φ := by field_simp [hα.ne']; ring
    linarith [mul_pos (half_pos hα) ht₀_pos]
  have hcont_b : ContinuousAt (fun x : ℝ ↦ -c * √x) α :=
    continuousAt_const.mul (Continuous.continuousAt Real.continuous_sqrt)
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousAt_iff.mp hcont_b (ε / 4) (by positivity)
  let b : ℝ := α - min (δb / 2) (α / 4)
  have hb_gt : a < b := by
    have h1 : α - α / 4 ≤ b := by dsimp only [b]; linarith [min_le_right (δb / 2) (α / 4)]
    have ha_le_half : a ≤ α / 2 := by
      calc a = t₀ * α := rfl
        _ ≤ (1 / 2) * α := mul_le_mul_of_nonneg_right ht₀_le_half hα.le
        _ = α / 2 := by ring
    linarith
  have hb_lt : b < α := by
    have h1 : 0 < min (δb / 2) (α / 4) := lt_min (by positivity) (by positivity)
    dsimp only [b]; linarith
  have hb_rate : -c * √b ≤ φ + ε / 4 := by
    have hdist : dist b α < δb := by
      dsimp only [b]
      have hneg : α - min (δb / 2) (α / 4) - α < 0 := by
        linarith [lt_min (half_pos hδb_pos) (by linarith : 0 < α / 4)]
      rw [Real.dist_eq, abs_of_neg hneg]
      linarith [min_le_left (δb / 2) (α / 4)]
    have hclose := hδb hdist
    rw [Real.dist_eq] at hclose
    have hα_le : -c * √α ≤ φ := by
      have h := psiNeg_le_phiNeg (c := c) hα hα
      simpa only [div_self hα.ne', Real.log_one, mul_zero, sub_self, sub_zero, zero_div] using h
    linarith [(abs_lt.mp hclose).2]
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (c * (b - a) / (2 * √a * (ε / 4)))
  have hK_pos : 0 < K :=
    Nat.cast_pos.mp ((by positivity : 0 ≤ c * (b - a) / (2 * √a * (ε / 4))).trans_lt hK_gt)
  let y : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / K
  have hy_mono : ∀ k : ℕ, y k ≤ y (k + 1) := fun k ↦ by
    dsimp only [y]
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
    have hstep : 0 ≤ (b - a) / K := div_nonneg (sub_nonneg.mpr hb_gt.le) (Nat.cast_nonneg K)
    gcongr
  have hy0 : y 0 = a := by dsimp only [y]; simp
  have hyK : y K = b := by
    dsimp only [y]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']; ring
  have hy_pos : ∀ k : ℕ, 0 < y k := fun k ↦ by
    dsimp only [y]; linarith [show 0 ≤ (k : ℝ) * (b - a) / K by positivity]
  have hy_le_b : ∀ k ≤ K, y k ≤ b := fun k hk ↦ by
    dsimp only [y]
    have hkR : (k : ℝ) ≤ K := Nat.cast_le.mpr hk
    calc a + (k : ℝ) * (b - a) / K ≤ a + (K : ℝ) * (b - a) / K := by gcongr
      _ = b := by field_simp [(Nat.cast_pos.mpr hK_pos).ne']; ring
  have hy_step_sqrt : ∀ k : ℕ, c * (√(y (k + 1)) - √(y k)) < ε / 4 := fun k ↦ by
    have ha_le_yk : a ≤ y k := by
      dsimp only [y]; linarith [show (0 : ℝ) ≤ (k : ℝ) * (b - a) / K by positivity]
    have hsqrt_ge : 2 * √a ≤ √(y (k + 1)) + √(y k) := by
      linarith [Real.sqrt_le_sqrt ha_le_yk, Real.sqrt_le_sqrt (ha_le_yk.trans (hy_mono k))]
    have hsqrt_pos : 0 < √(y (k + 1)) + √(y k) := by positivity
    have hdiff_sq : (√(y (k + 1)) - √(y k)) * (√(y (k + 1)) + √(y k)) = y (k + 1) - y k := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hy_pos (k + 1)).le, Real.sq_sqrt (hy_pos k).le]
    have hdiff_eq : y (k + 1) - y k = (b - a) / K := by
      dsimp only [y]; push_cast; ring
    have hsqrt_diff : √(y (k + 1)) - √(y k) ≤ ((b - a) / K) / (2 * √a) := by
      calc √(y (k + 1)) - √(y k) = (y (k + 1) - y k) / (√(y (k + 1)) + √(y k)) := by
            rw [eq_div_iff hsqrt_pos.ne', hdiff_sq]
        _ = ((b - a) / K) / (√(y (k + 1)) + √(y k)) := by rw [hdiff_eq]
        _ ≤ ((b - a) / K) / (2 * √a) := by gcongr
    have hbound : c * (((b - a) / K) / (2 * √a)) < ε / 4 := by
      have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      have h1 : c * (b - a) / (2 * √a * (ε / 4)) < K := hK_gt
      rw [div_lt_iff₀ (by positivity)] at h1
      calc c * (((b - a) / K) / (2 * √a)) = (c * (b - a)) / (2 * √a * K) := by ring
        _ < ε / 4 := by
            rw [div_lt_iff₀ (by positivity)]
            linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsqrt_diff hc) hbound
  have hpiece1 : ∀ᶠ n : ℕ in atTop,
      (∫ x in Iic (a * n), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
        Real.exp ((n : ℝ) * (φ + ε / 2)) := by
    have hrate_tend : Tendsto (fun n : ℕ ↦
        -((m n : ℝ) / n) * (-(1 - a / ((m n : ℝ) / n)) - Real.log (a / ((m n : ℝ) / n))) / 2)
        atTop (𝓝 (-(α / 2) * (-(1 - a / α) - Real.log (a / α)))) := by
      have h1 : Tendsto (fun n : ℕ ↦ a / ((m n : ℝ) / n)) atTop (𝓝 (a / α)) :=
        tendsto_const_nhds.div hm hα.ne'
      have h2 : Tendsto (fun n : ℕ ↦ Real.log (a / ((m n : ℝ) / n)))
          atTop (𝓝 (Real.log (a / α))) :=
        (Real.continuousAt_log (div_pos ha_pos hα).ne').tendsto.comp h1
      have hsub1 : Tendsto (fun n : ℕ ↦ 1 - a / ((m n : ℝ) / n)) atTop (𝓝 (1 - a / α)) :=
        tendsto_const_nhds.sub h1
      have h3 := (hm.neg.mul (hsub1.neg.sub h2)).div_const 2
      have hlim_eq : -α * (-(1 - a / α) - Real.log (a / α)) / 2 =
          -(α / 2) * (-(1 - a / α) - Real.log (a / α)) := by ring
      rwa [hlim_eq] at h3
    have hrate_mem := hrate_tend
      (Iio_mem_nhds (by linarith : -(α / 2) * (-(1 - a / α) - Real.log (a / α)) < φ + ε / 2))
    filter_upwards [eventually_gt_atTop 0, hm (Ioi_mem_nhds hb_lt), hrate_mem]
      with n hn hm_gt hrate_lt
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn_pos : 0 < (m n : ℝ) / n := (ha_pos.trans hb_gt).trans hm_gt
    have hm_pos : (0 : ℝ) < m n := by
      have h : b * n < m n := (lt_div_iff₀ hnR).mp hm_gt
      linarith [mul_pos (ha_pos.trans hb_gt) hnR]
    let _ : IsProbabilityMeasure (chiSquaredMeasure (m n)) :=
      isProbabilityMeasure_chiSquaredMeasure hm_pos.le
    let εn : ℝ := 1 - a / ((m n : ℝ) / n)
    have hεn0 : 0 < εn := by
      dsimp only [εn]
      rw [sub_pos, div_lt_one hmn_pos]
      exact hb_gt.trans hm_gt
    have hεn1 : εn < 1 := by
      dsimp only [εn]
      have : 0 < a / ((m n : ℝ) / n) := div_pos ha_pos hmn_pos
      linarith
    have hthresh : (1 - εn) * (m n : ℝ) = a * n := by
      dsimp only [εn]
      rw [sub_sub_cancel]
      field_simp [hnR.ne', hmn_pos.ne']
    have htail := measureReal_chiSquaredMeasure_Iic_le_exp hm_pos hεn0 hεn1
    rw [hthresh] at htail
    have hexp_bound :
        (∫ x in Iic (a * n), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
          (chiSquaredMeasure (m n)).real (Iic (a * n)) := by
      have hint := integrable_exp_mul_sqrt_chiSquaredMeasure (m n) (-c * √n)
      calc (∫ x in Iic (a * n), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)))
          ≤ ∫ _ in Iic (a * n), (1 : ℝ) ∂(chiSquaredMeasure (m n)) := by
            refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
              measurableSet_Iic fun x _ ↦ ?_
            have hle0 : -c * √n * √x ≤ 0 := by
              have hnn : 0 ≤ c * √n * √x := by positivity
              linarith
            exact Real.exp_le_one_iff.mpr hle0
        _ = (chiSquaredMeasure (m n)).real (Iic (a * n)) := by simp
    have hrate_eq : -((m n : ℝ)) * (-εn - Real.log (1 - εn)) / 2 =
        (n : ℝ) * (-((m n : ℝ) / n) *
          (-(1 - a / ((m n : ℝ) / n)) - Real.log (a / ((m n : ℝ) / n))) / 2) := by
      dsimp only [εn]
      rw [sub_sub_cancel]
      field_simp [hnR.ne']
    refine hexp_bound.trans (htail.trans ?_)
    rw [hrate_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrate_lt.le hnR.le)
  have hpiece2_k : ∀ k ∈ Finset.range K, ∀ᶠ n : ℕ in atTop,
      (∫ x in Ioc ((n : ℝ) * y k) ((n : ℝ) * y (k + 1)),
          Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
        Real.exp ((n : ℝ) * (φ + ε / 2)) := fun k hk ↦ by
    have hk_lt : k < K := Finset.mem_range.mp hk
    let yk := y k
    let yk1 := y (k + 1)
    have hyk_pos : 0 < yk := hy_pos k
    have hyk1_pos : 0 < yk1 := hy_pos (k + 1)
    have hyk1_le_b : yk1 ≤ b := hy_le_b (k + 1) hk_lt
    let lim_k : ℝ := -c * √yk - (yk1 - α - α * Real.log (yk1 / α)) / 2
    have hlim_k_lt : lim_k < φ + ε / 2 := by
      dsimp only [lim_k]
      have h1 : -c * √yk1 - (yk1 - α - α * Real.log (yk1 / α)) / 2 ≤ φ :=
        psiNeg_le_phiNeg hα hyk1_pos
      have h2 := hy_step_sqrt k
      linarith
    have hrate_tend : Tendsto (fun n : ℕ ↦
        -c * √yk - ((m n : ℝ) / n) * (-(1 - yk1 / ((m n : ℝ) / n)) -
          Real.log (yk1 / ((m n : ℝ) / n))) / 2) atTop (𝓝 lim_k) := by
      have h1 : Tendsto (fun n : ℕ ↦ yk1 / ((m n : ℝ) / n)) atTop (𝓝 (yk1 / α)) :=
        tendsto_const_nhds.div hm hα.ne'
      have h2 : Tendsto (fun n : ℕ ↦ Real.log (yk1 / ((m n : ℝ) / n))) atTop
          (𝓝 (Real.log (yk1 / α))) :=
        (Real.continuousAt_log (div_pos hyk1_pos hα).ne').tendsto.comp h1
      have hsub1 : Tendsto (fun n : ℕ ↦ 1 - yk1 / ((m n : ℝ) / n)) atTop (𝓝 (1 - yk1 / α)) :=
        tendsto_const_nhds.sub h1
      have h3 : Tendsto (fun n : ℕ ↦
          -c * √yk - ((m n : ℝ) / n) * (-(1 - yk1 / ((m n : ℝ) / n)) -
            Real.log (yk1 / ((m n : ℝ) / n))) / 2) atTop
          (𝓝 (-c * √yk - α * (-(1 - yk1 / α) - Real.log (yk1 / α)) / 2)) :=
        tendsto_const_nhds.sub ((hm.mul (hsub1.neg.sub h2)).div_const 2)
      have hlim_eq : -c * √yk - α * (-(1 - yk1 / α) - Real.log (yk1 / α)) / 2 = lim_k := by
        dsimp only [lim_k]
        field_simp [hα.ne']
        ring
      rwa [hlim_eq] at h3
    filter_upwards [eventually_gt_atTop 0, hm (Ioi_mem_nhds hb_lt),
      hrate_tend (Iio_mem_nhds hlim_k_lt)] with n hn hm_gt hrate_lt
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn_pos : 0 < (m n : ℝ) / n := (ha_pos.trans hb_gt).trans hm_gt
    have hm_pos : (0 : ℝ) < m n := by
      have h1 : b * n < m n := (lt_div_iff₀ hnR).mp hm_gt
      linarith [mul_pos (ha_pos.trans hb_gt) hnR]
    let _ : IsProbabilityMeasure (chiSquaredMeasure (m n)) :=
      isProbabilityMeasure_chiSquaredMeasure hm_pos.le
    let εn : ℝ := 1 - yk1 / ((m n : ℝ) / n)
    have hεn0 : 0 < εn := by
      dsimp only [εn]
      rw [sub_pos, div_lt_one hmn_pos]
      exact hyk1_le_b.trans_lt hm_gt
    have hεn1 : εn < 1 := by
      dsimp only [εn]
      have : 0 < yk1 / ((m n : ℝ) / n) := div_pos hyk1_pos hmn_pos
      linarith
    have hthresh : (1 - εn) * (m n : ℝ) = (n : ℝ) * yk1 := by
      dsimp only [εn]
      rw [sub_sub_cancel]
      field_simp [hnR.ne', hmn_pos.ne']
    have htail := measureReal_chiSquaredMeasure_Iic_le_exp hm_pos hεn0 hεn1
    rw [hthresh] at htail
    have hmeas_le : (chiSquaredMeasure (m n)).real (Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1)) ≤
        (chiSquaredMeasure (m n)).real (Iic ((n : ℝ) * yk1)) :=
      measureReal_mono Ioc_subset_Iic_self
    have hint := integrable_exp_mul_sqrt_chiSquaredMeasure (m n) (-c * √n)
    have hint_bound :
        (∫ x in Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1),
            Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
          Real.exp (-((n : ℝ) * c * √yk)) *
            (chiSquaredMeasure (m n)).real (Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1)) := by
      calc (∫ x in Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1),
              Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)))
          ≤ ∫ _ in Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1),
              Real.exp (-((n : ℝ) * c * √yk)) ∂(chiSquaredMeasure (m n)) := by
            refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
              measurableSet_Ioc fun x hx ↦ Real.exp_le_exp.mpr ?_
            have hx_sqrt : √n * √((n : ℝ) * yk) ≤ √n * √x :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1.le) (Real.sqrt_nonneg n)
            rw [Real.sqrt_mul hnR.le, ← mul_assoc, Real.mul_self_sqrt hnR.le] at hx_sqrt
            nlinarith
        _ = Real.exp (-((n : ℝ) * c * √yk)) *
              (chiSquaredMeasure (m n)).real (Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hrate_eq : -((n : ℝ) * c * √yk) + -((m n : ℝ)) * (-εn - Real.log (1 - εn)) / 2 =
        (n : ℝ) * (-c * √yk - ((m n : ℝ) / n) * (-(1 - yk1 / ((m n : ℝ) / n)) -
          Real.log (yk1 / ((m n : ℝ) / n))) / 2) := by
      dsimp only [εn]
      rw [sub_sub_cancel]
      field_simp [hnR.ne']
      ring
    calc (∫ x in Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1),
            Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)))
        ≤ Real.exp (-((n : ℝ) * c * √yk)) *
            (chiSquaredMeasure (m n)).real (Ioc ((n : ℝ) * yk) ((n : ℝ) * yk1)) := hint_bound
      _ ≤ Real.exp (-((n : ℝ) * c * √yk)) *
            Real.exp (-((m n : ℝ)) * (-εn - Real.log (1 - εn)) / 2) :=
          mul_le_mul_of_nonneg_left (hmeas_le.trans htail) (Real.exp_pos _).le
      _ = Real.exp (-((n : ℝ) * c * √yk) + -((m n : ℝ)) * (-εn - Real.log (1 - εn)) / 2) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp ((n : ℝ) * (φ + ε / 2)) := by
          rw [hrate_eq]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrate_lt.le hnR.le)
  have hpiece2_all : ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.range K,
        (∫ x in Ioc ((n : ℝ) * y k) ((n : ℝ) * y (k + 1)),
            Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
          Real.exp ((n : ℝ) * (φ + ε / 2)) :=
    (Filter.eventually_all_finset (Finset.range K)).mpr hpiece2_k
  have hlog_const : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log ((K : ℝ) + 2) ≤ ε / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((K : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log ((K : ℝ) + 2))
    exact ht (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  filter_upwards [eventually_gt_atTop 0, hpiece1, hpiece2_all, hlog_const] with n hn hp1 hp2 hlogK
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let _ : IsProbabilityMeasure (chiSquaredMeasure (m n)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hint := integrable_exp_mul_sqrt_chiSquaredMeasure (m n) (-c * √n)
  have hsplit1 : (∫ x : ℝ, Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) =
      (∫ x in Iic ((n : ℝ) * b), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) +
        ∫ x in Ioi ((n : ℝ) * b), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (n : ℝ) * b),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  have hsplit2 : (∫ x in Iic ((n : ℝ) * b), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) =
      (∫ x in Iic (a * n), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) +
        ∫ x in Ioc ((n : ℝ) * a) ((n : ℝ) * b),
          Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)) := by
    rw [show a * (n : ℝ) = (n : ℝ) * a by ring,
      ← Iic_union_Ioc_eq_Iic (mul_le_mul_of_nonneg_left hb_gt.le hnR.le),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
  have hp2_sum :
      (∫ x in Ioc ((n : ℝ) * a) ((n : ℝ) * b),
          Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
        (K : ℝ) * Real.exp ((n : ℝ) * (φ + ε / 2)) := by
    have hpart := setIntegral_Ioc_partition hint (fun k ↦ (n : ℝ) * y k)
      (fun k ↦ mul_le_mul_of_nonneg_left (hy_mono k) hnR.le) K
    rw [hy0, hyK] at hpart
    rw [hpart]
    calc ∑ k ∈ Finset.range K,
            ∫ x in Ioc ((n : ℝ) * y k) ((n : ℝ) * y (k + 1)),
              Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))
        ≤ ∑ _k ∈ Finset.range K, Real.exp ((n : ℝ) * (φ + ε / 2)) :=
          Finset.sum_le_sum hp2
      _ = (K : ℝ) * Real.exp ((n : ℝ) * (φ + ε / 2)) := by simp
  have hp3 : (∫ x in Ioi ((n : ℝ) * b), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
      Real.exp ((n : ℝ) * (φ + ε / 2)) := by
    calc (∫ x in Ioi ((n : ℝ) * b), Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)))
        ≤ ∫ _ in Ioi ((n : ℝ) * b),
            Real.exp (-((n : ℝ) * c * √b)) ∂(chiSquaredMeasure (m n)) := by
          refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
            measurableSet_Ioi fun x hx ↦ Real.exp_le_exp.mpr ?_
          have hx_sqrt : √n * √((n : ℝ) * b) ≤ √n * √x :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt hx)) (Real.sqrt_nonneg n)
          rw [Real.sqrt_mul hnR.le, ← mul_assoc, Real.mul_self_sqrt hnR.le] at hx_sqrt
          nlinarith
      _ = Real.exp (-((n : ℝ) * c * √b)) * (chiSquaredMeasure (m n)).real (Ioi ((n : ℝ) * b)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Real.exp (-((n : ℝ) * c * √b)) * 1 :=
          mul_le_mul_of_nonneg_left (measureReal_le_one) (Real.exp_pos _).le
      _ ≤ Real.exp ((n : ℝ) * (φ + ε / 2)) := by
          rw [mul_one, show -((n : ℝ) * c * √b) = (n : ℝ) * (-c * √b) by ring]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hnR.le)
  have htotal :
      (∫ x : ℝ, Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n))) ≤
        ((K : ℝ) + 2) * Real.exp ((n : ℝ) * (φ + ε / 2)) := by
    rw [hsplit1, hsplit2]
    linarith
  have hpos_int : 0 < ∫ x : ℝ, Real.exp (-c * √n * √x) ∂(chiSquaredMeasure (m n)) :=
    integral_exp_pos hint
  have hlog := Real.log_le_log hpos_int htotal
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hlog_mul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
  have heq : (n : ℝ)⁻¹ * (Real.log ((K : ℝ) + 2) + (n : ℝ) * (φ + ε / 2)) =
      (n : ℝ)⁻¹ * Real.log ((K : ℝ) + 2) + φ + ε / 2 := by
    field_simp [hnR.ne']
    ring
  rw [heq] at hlog_mul
  linarith

/-- **Asymptotic Laplace `limsup` upper bound for negative exponent.** -/
theorem limsup_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal_le
    {m : ℕ → ℕ} {α c : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hc : 0 ≤ c) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (-c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1))) atTop ≤
      phiNeg c α (hatGammaNeg c α) := by
  let γ₁ := hatGammaNeg c α
  let y₁ := 4 * γ₁ ^ 2
  have hγ₁_pos : 0 < γ₁ := hatGammaNeg_pos c hα
  have hy₁_pos : 0 < y₁ := by positivity
  have hphi_eq : phiNeg c α γ₁ = -c * √y₁ - (y₁ - α - α * Real.log (y₁ / α)) / 2 :=
    psiNeg_eq_phiNeg hα
  have hcob : atTop.IsCoboundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (-c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1))) := by
    have hlo := eventually_lower_bound_chiSquared_exp_sqrt hα hm (-c) y₁ hy₁_pos one_pos
    have hlo' : ∀ᶠ n : ℕ in atTop, phiNeg c α γ₁ - 1 ≤ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (-c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)) := by
      filter_upwards [hlo] with n hn
      rw [← hphi_eq] at hn
      rwa [integral_exp_mul_sqrt_sum_sq_eq_chiSquared (m n) (-c * √n)]
    exact (isBoundedUnder_of_eventually_ge hlo').isCoboundedUnder_le
  have hbdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (-c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1))) := by
    have hup := eventually_upper_bound_chiSquared_neg_exp_sqrt hα hm hc one_pos
    refine isBoundedUnder_of_eventually_le (a := phiNeg c α γ₁ + 1) ?_
    filter_upwards [hup] with n hn
    rwa [integral_exp_mul_sqrt_sum_sq_eq_chiSquared (m n) (-c * √n)]
  rw [limsup_le_iff' hcob hbdd]
  intro y hy
  have hup := eventually_upper_bound_chiSquared_neg_exp_sqrt hα hm hc (sub_pos.mpr hy)
  filter_upwards [hup] with n hn
  rw [integral_exp_mul_sqrt_sum_sq_eq_chiSquared (m n) (-c * √n)]
  linarith

/-- **Asymptotic Laplace limit for negative exponent.** If `m n / n → α > 0` and `0 ≤ c`, then
`n⁻¹ * log ∫ exp (-c * √n * √(∑ j, g j ^ 2)) → phiNeg c α (hatGammaNeg c α)`. -/
theorem tendsto_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal
    {m : ℕ → ℕ} {α c : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin (m n) → ℝ, Real.exp (-c * √n * √(∑ j : Fin (m n), g j ^ 2))
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)))
      atTop (𝓝 (phiNeg c α (hatGammaNeg c α))) := by
  let γ₁ := hatGammaNeg c α
  let y₁ := 4 * γ₁ ^ 2
  have hγ₁_pos : 0 < γ₁ := hatGammaNeg_pos c hα
  have hy₁_pos : 0 < y₁ := by positivity
  have hphi_eq : phiNeg c α γ₁ = -c * √y₁ - (y₁ - α - α * Real.log (y₁ / α)) / 2 :=
    psiNeg_eq_phiNeg hα
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_upper_bound_chiSquared_neg_exp_sqrt hα hm hc (by positivity : 0 < ε / 2)
  have hlo := eventually_lower_bound_chiSquared_exp_sqrt hα hm (-c) y₁ hy₁_pos
    (by positivity : 0 < ε / 2)
  have hboth := hup.and hlo
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N, hN⟩ := hboth
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [← hphi_eq] at h2
  rw [integral_exp_mul_sqrt_sum_sq_eq_chiSquared (m n) (-c * √n)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LaplaceAsymptotics

/-! ### 5. Non-vacuity and boundary witnesses -/

section Witnesses

/-- Concrete boundary witness at `α = 1`, `c = 0`: the optimal parameters are
`hatGammaPos 0 1 = 1 / 2` and `hatGammaNeg 0 1 = 1 / 2`, both variational values vanish, and the
Laplace limits for `m n = n` equal `0`. -/
theorem gaussianNormLaplace_witness_alpha_one_c_zero :
    hatGammaPos 0 1 = 1 / 2 ∧
      hatGammaNeg 0 1 = 1 / 2 ∧
      phiPos 0 1 (hatGammaPos 0 1) = 0 ∧
      phiNeg 0 1 (hatGammaNeg 0 1) = 0 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
          (∫ g : Fin n → ℝ, Real.exp (0 * √n * √(∑ j : Fin n, g j ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
          (∫ g : Fin n → ℝ, Real.exp (-0 * √n * √(∑ j : Fin n, g j ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
        atTop (𝓝 0) := by
  have hgp : hatGammaPos 0 1 = 1 / 2 := by
    rw [hatGammaPos, show (0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    norm_num
  have hgn : hatGammaNeg 0 1 = 1 / 2 := by
    rw [hatGammaNeg, show (0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    norm_num
  have hm : Tendsto (fun n : ℕ ↦ (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (Nat.cast_pos.mpr hn).ne').symm
  have htpos := tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal
    (m := id) one_pos hm le_rfl
  have htneg := tendsto_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal
    (m := id) one_pos hm le_rfl
  simp only [phiPos_zero, phiNeg_zero] at htpos htneg
  exact ⟨hgp, hgn, phiPos_zero 1 _, phiNeg_zero 1 _, htpos, htneg⟩

/-- Concrete non-vacuity witness at `α = 1`, `c = 1`: explicit golden-ratio optimal rates,
strict positivity of `phiPos 1 1 (hatGammaPos 1 1)`, strict negativity of
`phiNeg 1 1 (hatGammaNeg 1 1)`, non-asymptotic upper bound at `m = 1, n = 1, γ = 1`, and
asymptotic Laplace convergence for `m n = n`. -/
theorem gaussianNormLaplace_witness_alpha_one_c_one :
    hatGammaPos 1 1 = (1 + √5) / 4 ∧
      hatGammaNeg 1 1 = (-1 + √5) / 4 ∧
      0 < phiPos 1 1 (hatGammaPos 1 1) ∧
      phiNeg 1 1 (hatGammaNeg 1 1) < 0 ∧
      Real.log (∫ g : Fin 1 → ℝ, Real.exp (√(g 0 ^ 2))
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) ≤
        1 - (1 / 2 : ℝ) * Real.log (1 / 2) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
          (∫ g : Fin n → ℝ, Real.exp (1 * √n * √(∑ j : Fin n, g j ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
        atTop (𝓝 (phiPos 1 1 ((1 + √5) / 4))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
          (∫ g : Fin n → ℝ, Real.exp (-1 * √n * √(∑ j : Fin n, g j ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
        atTop (𝓝 (phiNeg 1 1 ((-1 + √5) / 4))) := by
  have hgp : hatGammaPos 1 1 = (1 + √5) / 4 := by rw [hatGammaPos]; norm_num
  have hgn : hatGammaNeg 1 1 = (-1 + √5) / 4 := by rw [hatGammaNeg]; norm_num
  have hpos_val : 0 < phiPos 1 1 (hatGammaPos 1 1) := by
    have hgt := div_two_lt_hatGammaPos 1 one_pos
    have hγ₀_pos : 0 < hatGammaPos 1 1 := hatGammaPos_pos zero_le_one one_pos
    have h1_lt : 1 - 1 / (2 * hatGammaPos 1 1) < 1 := by
      linarith [show 0 < 1 / (2 * hatGammaPos 1 1) by positivity]
    have h1_pos : 0 < 1 - 1 / (2 * hatGammaPos 1 1) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hlog_neg := Real.log_neg h1_pos h1_lt
    dsimp only [phiPos]; nlinarith
  have hneg_val : phiNeg 1 1 (hatGammaNeg 1 1) < 0 := by
    have hγ₁_pos : 0 < hatGammaNeg 1 1 := hatGammaNeg_pos 1 one_pos
    have h1_gt : 1 < 1 + 1 / (2 * hatGammaNeg 1 1) := by
      linarith [show 0 < 1 / (2 * hatGammaNeg 1 1) by positivity]
    have hlog_pos := Real.log_pos h1_gt
    dsimp only [phiNeg]; nlinarith
  have hnonasymp := inv_mul_log_integral_exp_pos_norm_le 1 (n := 1) one_pos zero_le_one
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hnonasymp' :
      Real.log (∫ g : Fin 1 → ℝ, Real.exp (√(g 0 ^ 2))
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) ≤
        1 - (1 / 2 : ℝ) * Real.log (1 / 2) := by
    rw [show (1 : ℝ) - 1 / (2 * 1) = 1 / 2 by norm_num] at hnonasymp
    simpa only [Nat.cast_one, inv_one, one_mul, Real.sqrt_one, mul_one,
      Fin.sum_univ_one] using hnonasymp
  have hm : Tendsto (fun n : ℕ ↦ (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (Nat.cast_pos.mpr hn).ne').symm
  have htpos := tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal
    (m := id) one_pos hm zero_le_one
  have htneg := tendsto_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal
    (m := id) one_pos hm zero_le_one
  rw [hgp] at htpos; rw [hgn] at htneg
  exact ⟨hgp, hgn, hpos_val, hneg_val, hnonasymp', htpos, htneg⟩

end Witnesses
end ProbabilityTheory
end
