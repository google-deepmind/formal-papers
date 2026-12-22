module

public import PaperLib.Probability.Concentration.VectorBernstein
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Hilbert-Space Bernstein and Two-Sample Product-Grid Concentration

This module develops logarithmic Caponnetto–De Vito / Pinelis–Bernstein concentration inequalities
in separable real Hilbert spaces together with two-sample product-grid U-statistic concentration,
proved directly from the Pinelis–Gross vector Bernstein inequality
`PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein`:

1. **Hilbert-space variance contraction and logarithmic Bernstein bounds**:
   for `n ≥ 1` mutually independent random vectors `ξ i : Ω → E` in a separable real Hilbert space
   with common Bochner mean `m` and almost-sure norm bound `‖ξ i ω‖ ≤ C`, centered variance
   satisfies `∫ ω, ‖ξ i ω - m‖ ^ 2 ∂P ≤ C ^ 2`, and for every `η ∈ (0, 1)`,
   `P.real {ω | (6 * C / √n) * log (2 / η) < ‖n⁻¹ • ∑ i, ξ i ω - m‖} ≤ η / 2` and
   `P.real {ω | (6 * C / √n) * log (4 / η) < ‖n⁻¹ • ∑ i, ξ i ω - m‖} ≤ η / 4`,
   together with the corresponding high-probability complementary lower bounds.
2. **Two-sample product-grid U-statistic Hilbert concentration**:
   for jointly measurable bounded `Φ : α → β → E` (`‖Φ a b‖ ≤ C`) with product expectation
   `M = ∫ p, Φ p.1 p.2 ∂(μX.prod μU)` and two independent i.i.d. samples `X : Fin n → Ω → α` and
   `U : Fin m → Ω → β` (`n, m ≥ 1`), the product-grid average
   `(n * m)⁻¹ • ∑ i, ∑ j, Φ (X i ω) (U j ω)` deviates from `M` by more than
   `(6 * C / √n + 6 * C / √m) * log (4 / η)` with probability at most `η / 2`.
3. **Non-vacuity witness**: an explicit Rademacher-coordinate witness on `EuclideanSpace ℝ (Fin 2)`
   realizing both single-sample logarithmic Hilbert Bernstein and two-sample product-grid
   concentration with strictly positive high-probability guarantee `1 - η > 0`.

## Main declarations

- Hilbert-space variance contraction:
  `ProbabilityTheory.integral_norm_sub_mean_sq_le`.
- Single-sample Caponnetto–De Vito logarithmic Hilbert Bernstein inequalities:
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_gt_log_two_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_le_log_two_ge`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_gt_log_four_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_le_log_four_ge`.
- Two-sample product-grid U-statistic Hilbert concentration:
  `ProbabilityTheory.measureReal_norm_productGridAverage_sub_mean_gt_le`,
  `ProbabilityTheory.measureReal_norm_productGridAverage_sub_mean_le_ge`,
  `ProbabilityTheory.measureReal_norm_productGridAverage_sub_mean_le_ge_half`.
- Concrete non-vacuity witness:
  `ProbabilityTheory.exists_nontrivial_hilbertBernstein_witness`.

## References

* Gilles Germain, *The general regularisation scheme applied to conditional density estimation*,
  arXiv:2605.09717 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset Filter
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### 1. Hilbert-space variance contraction and logarithmic Bernstein bounds -/

section LogarithmicHilbertBernstein

private lemma bernstein_exponent_ge_of_log_two_le {n : ℕ} (hn : 0 < n) {C L : ℝ}
    (hC : 0 < C) (hL : Real.log 2 ≤ L) :
    L ≤ (C * Real.sqrt n * (6 * L - 1)) ^ 2 /
      (2 * ((n : ℝ) * C ^ 2 + 2 * C * (C * Real.sqrt n * (6 * L - 1)) / 3)) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_gt : (0.69 : ℝ) < L := hlog2.trans_le hL
  have h6L : 0 < 6 * L - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt hn_ge_one
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hdenom_pos :
      0 < 2 * ((n : ℝ) * C ^ 2 + 2 * C * (C * Real.sqrt n * (6 * L - 1)) / 3) := by
    positivity
  rw [le_div_iff₀ hdenom_pos]
  have h_le_sqrt : Real.sqrt n ≤ (n : ℝ) := by
    nlinarith [hsqrt_ge_one, hsqrt_sq]
  have h_poly : (0 : ℝ) ≤ 28 * L ^ 2 - (38 / 3 : ℝ) * L + 1 := by
    nlinarith [sq_nonneg (L - 19 / 84)]
  have h_core :
      L * (2 * (1 + 2 * (6 * L - 1) / 3)) ≤ (6 * L - 1) ^ 2 := by
    linarith
  have h_step :
      L * (2 * ((n : ℝ) * C ^ 2 + 2 * C * (C * Real.sqrt n * (6 * L - 1)) / 3)) ≤
        ((n : ℝ) * C ^ 2) * (L * (2 * (1 + 2 * (6 * L - 1) / 3))) := by
    have h_inner :
        2 * C * (C * Real.sqrt n * (6 * L - 1)) / 3 ≤
          2 * C * (C * (n : ℝ) * (6 * L - 1)) / 3 := by
      have hmul : 0 ≤ 2 * C * C * (6 * L - 1) / 3 := by positivity
      nlinarith
    have hL_nonneg : 0 ≤ L := by linarith
    have h_sum :
        (n : ℝ) * C ^ 2 + 2 * C * (C * Real.sqrt n * (6 * L - 1)) / 3 ≤
          (n : ℝ) * C ^ 2 * (1 + 2 * (6 * L - 1) / 3) := by
      linarith
    nlinarith
  have h_rhs :
      (C * Real.sqrt n * (6 * L - 1)) ^ 2 = ((n : ℝ) * C ^ 2) * (6 * L - 1) ^ 2 := by
    calc
      (C * Real.sqrt n * (6 * L - 1)) ^ 2 = Real.sqrt n ^ 2 * C ^ 2 * (6 * L - 1) ^ 2 := by ring
      _ = ((n : ℝ) * C ^ 2) * (6 * L - 1) ^ 2 := by rw [hsqrt_sq]
  rw [h_rhs]
  exact h_step.trans (mul_le_mul_of_nonneg_left h_core (by positivity))

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Hilbert-space variance contraction**: for an almost surely bounded random vector `ξ` on a
probability space taking values in a separable real Hilbert space with Bochner mean `m` and
`‖ξ ω‖ ≤ C` almost surely (`0 ≤ C`), the centered second moment satisfies
`∫ ω, ‖ξ ω - m‖ ^ 2 ∂P ≤ C ^ 2`. -/
theorem integral_norm_sub_mean_sq_le [IsProbabilityMeasure P] {ξ : Ω → E}
    (hξ : AEMeasurable ξ P) {m : E} (hmean : ∫ ω, ξ ω ∂P = m) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ C) :
    ∫ ω, ‖ξ ω - m‖ ^ 2 ∂P ≤ C ^ 2 := by
  have hξ_int : Integrable ξ P := Integrable.of_bound hξ.aestronglyMeasurable C hbound
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P := by
    refine (integrable_const (C ^ 2)).mono' (hξ.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (ξ ω)]
  have h_inner_int : Integrable (fun ω ↦ ⟪ξ ω, m⟫) P := by
    have h_meas : AEStronglyMeasurable (fun ω ↦ ⟪ξ ω, m⟫) P :=
      ((continuous_id.inner continuous_const).comp_aestronglyMeasurable hξ.aestronglyMeasurable)
    refine (integrable_const (C * ‖m‖)).mono' h_meas ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (ξ ω) m).trans
      (mul_le_mul_of_nonneg_right hω (norm_nonneg m))
  have h_inner_eq : ∫ ω, ⟪ξ ω, m⟫ ∂P = ‖m‖ ^ 2 := by
    have h_swap : (fun ω ↦ ⟪ξ ω, m⟫) = fun ω ↦ ⟪m, ξ ω⟫ := by
      ext ω; exact real_inner_comm _ _
    rw [h_swap, integral_inner hξ_int m, hmean, real_inner_self_eq_norm_sq]
  have h_sq_le : ∫ ω, ‖ξ ω‖ ^ 2 ∂P ≤ C ^ 2 := by
    refine (integral_mono_ae hξ_sq_int (integrable_const (C ^ 2)) ?_).trans_eq ?_
    · filter_upwards [hbound] with ω hω
      nlinarith [norm_nonneg (ξ ω)]
    · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have h_expand :
      ∫ ω, ‖ξ ω - m‖ ^ 2 ∂P = (∫ ω, ‖ξ ω‖ ^ 2 ∂P) - ‖m‖ ^ 2 := by
    simp_rw [fun ω ↦ norm_sub_sq_real (ξ ω) m]
    have h12 : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2 - 2 * ⟪ξ ω, m⟫) P :=
      hξ_sq_int.sub (h_inner_int.const_mul 2)
    rw [integral_add h12 (integrable_const (‖m‖ ^ 2)),
      integral_sub hξ_sq_int (h_inner_int.const_mul 2), integral_const_mul, h_inner_eq,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    ring
  rw [h_expand]
  nlinarith [sq_nonneg ‖m‖]

private lemma iIndepFun.measureReal_norm_average_sub_mean_gt_le_exp_neg
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {m : E} (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = m)
    {C L : ℝ} (hC : 0 ≤ C) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C) (hL : Real.log 2 ≤ L) :
    P.real {ω | (6 * C / Real.sqrt n) * L < ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖} ≤
      Real.exp (-L) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hξ_zero : ∀ i, ∀ᵐ ω ∂P, ξ i ω = 0 := fun i ↦ by
      filter_upwards [h_bound i] with ω hω
      exact norm_le_zero_iff.mp hω
    have hm_zero : m = 0 := by
      have i0 : Fin n := ⟨0, hn⟩
      rw [← h_mean i0, integral_congr_ae (hξ_zero i0), integral_zero]
    have h_ae_zero : ∀ᵐ ω ∂P, (n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m = 0 := by
      have h_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ξ i ω = 0 := ae_all_iff.mpr hξ_zero
      filter_upwards [h_all] with ω hω
      simp [hω, hm_zero]
    have h_null :
        P {ω | (6 * (0 : ℝ) / Real.sqrt n) * L < ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖} = 0 := by
      refine measure_mono_null (t := {ω | (n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m ≠ 0}) ?_
        (ae_iff.mp h_ae_zero)
      intro ω hω
      simp only [Set.mem_ofPred_eq, mul_zero, zero_div, zero_mul] at hω
      intro h_eq
      simp [h_eq] at hω
    rw [measureReal_def, h_null, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h6L : 0 ≤ 6 * L - 1 := by linarith
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    let X : Fin n → Ω → E := fun i ω ↦ ξ i ω - m
    have hX_indep : iIndepFun X P :=
      h_indep.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_id.sub measurable_const)
    have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (h_meas i).sub aemeasurable_const
    have hm_norm : ‖m‖ ≤ C := by
      have i0 : Fin n := ⟨0, hn⟩
      rw [← h_mean i0]
      refine (norm_integral_le_integral_norm (ξ i0)).trans ?_
      refine (integral_mono_ae (Integrable.of_bound (h_meas i0).aestronglyMeasurable C
        (h_bound i0)).norm (integrable_const C) (h_bound i0)).trans_eq ?_
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P = 0 := fun i _ ↦ by
      dsimp [X]
      rw [integral_sub (Integrable.of_bound (h_meas i).aestronglyMeasurable C (h_bound i))
        (integrable_const m), h_mean i, integral_const, probReal_univ, one_smul, sub_self]
    have hX_bound : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 2 * C := fun i _ ↦ by
      filter_upwards [h_bound i] with ω hω
      dsimp [X]
      linarith [norm_sub_le (ξ i ω) m]
    have hX_sq : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ C ^ 2 := fun i _ ↦
      integral_norm_sub_mean_sq_le (h_meas i) (h_mean i) hC (h_bound i)
    set u : ℝ := C * Real.sqrt n * (6 * L - 1)
    have hu₀ : 0 ≤ u := by positivity
    have hV : 0 < (#(Finset.univ : Finset (Fin n)) : ℝ) * C ^ 2 := by
      rw [Finset.card_univ, Fintype.card_fin]
      positivity
    have h_avg_eq (ω : Ω) :
        (n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m = (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω := by
      simp_rw [X, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    have h_sub :
        {ω | (6 * C / Real.sqrt n) * L < ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖} ⊆
          {ω | Real.sqrt ((#(Finset.univ : Finset (Fin n)) : ℝ) * C ^ 2) + u ≤
            ‖∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, h_avg_eq ω, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hω ⊢
      have h_sqrt_V :
          Real.sqrt ((#(Finset.univ : Finset (Fin n)) : ℝ) * C ^ 2) = C * Real.sqrt n := by
        rw [Finset.card_univ, Fintype.card_fin, Real.sqrt_mul hn_pos.le, Real.sqrt_sq hC, mul_comm]
      rw [h_sqrt_V]
      have h_mul := mul_lt_mul_of_pos_left hω hn_pos
      have h_lhs : (n : ℝ) * ((6 * C / Real.sqrt n) * L) = C * Real.sqrt n + u := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        dsimp [u]
        have hsqrt_ne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
        field_simp
        nlinarith [hsq]
      have h_rhs : (n : ℝ) * ((n : ℝ)⁻¹ * ‖∑ i : Fin n, X i ω‖) = ‖∑ i : Fin n, X i ω‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
      linarith
    have h_bern :=
      PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein
        hX_indep hX_meas (s := Finset.univ) (μ := 2 * C) (σ := C) (u := u)
        hX_mean hX_bound hX_sq hV hu₀
    refine (measureReal_mono h_sub).trans (h_bern.trans (Real.exp_le_exp.mpr ?_))
    rw [Finset.card_univ, Fintype.card_fin, neg_div]
    exact neg_le_neg (bernstein_exponent_ge_of_log_two_le hn hC_pos hL)

omit [CompleteSpace E] in
private lemma nullMeasurableSet_norm_average_sub_mean_gt
    {n : ℕ} {ξ : Fin n → Ω → E} (h_meas : ∀ i, AEMeasurable (ξ i) P) (m : E) (r : ℝ) :
    NullMeasurableSet
      {ω | r < ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖} P := by
  have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, ξ i ω) P :=
    (Finset.univ.aemeasurable_sum fun i _ ↦ h_meas i).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ ξ)
  have hnorm : AEMeasurable (fun ω ↦ ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖) P :=
    ((hsum.const_smul (n : ℝ)⁻¹).sub aemeasurable_const).norm
  exact hnorm.nullMeasurable measurableSet_Ioi

/-- **Caponnetto–De Vito logarithmic Hilbert Bernstein inequality (`log (2 / η)` tail).** For
`n ≥ 1` mutually independent random vectors `ξ i` in a separable real Hilbert space with common
Bochner mean `m` and almost-sure norm bound `‖ξ i ω‖ ≤ C` (`0 ≤ C`), every `η ∈ (0, 1)` satisfies
`P.real {ω | (6 * C / √n) * log (2 / η) < ‖n⁻¹ • ∑ i, ξ i ω - m‖} ≤ η / 2`. -/
theorem iIndepFun.measureReal_norm_average_sub_mean_gt_log_two_le
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {m : E} (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = m)
    {C η : ℝ} (hC : 0 ≤ C) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C)
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    P.real {ω | (6 * C / Real.sqrt n) * Real.log (2 / η) <
        ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖} ≤ η / 2 := by
  have hL : Real.log 2 ≤ Real.log (2 / η) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hη₀]
    linarith
  refine (h_indep.measureReal_norm_average_sub_mean_gt_le_exp_neg hn h_meas h_mean hC h_bound
    hL).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη₀), inv_div]

/-- **Caponnetto–De Vito logarithmic Hilbert Bernstein inequality (`log (2 / η)` high-probability
bound).** Under the hypotheses of
`ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_gt_log_two_le`,
`‖n⁻¹ • ∑ i, ξ i ω - m‖ ≤ (6 * C / √n) * log (2 / η)` holds with probability at least `1 - η`. -/
theorem iIndepFun.measureReal_norm_average_sub_mean_le_log_two_ge
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {m : E} (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = m)
    {C η : ℝ} (hC : 0 ≤ C) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C)
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η ≤ P.real {ω | ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖ ≤
      (6 * C / Real.sqrt n) * Real.log (2 / η)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_compl :
      {ω | ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖ ≤ (6 * C / Real.sqrt n) * Real.log (2 / η)} =
        {ω | (6 * C / Real.sqrt n) * Real.log (2 / η) <
          ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖}ᶜ := by
    ext ω; simp [not_lt]
  rw [h_compl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_norm_average_sub_mean_gt h_meas m _)]
  linarith [h_indep.measureReal_norm_average_sub_mean_gt_log_two_le hn h_meas h_mean hC h_bound
    hη₀ hη₁]

/-- **Caponnetto–De Vito logarithmic Hilbert Bernstein inequality (`log (4 / η)` tail).** For
`n ≥ 1` mutually independent random vectors `ξ i` in a separable real Hilbert space with common
Bochner mean `m` and almost-sure norm bound `‖ξ i ω‖ ≤ C` (`0 ≤ C`), every `η ∈ (0, 1)` satisfies
`P.real {ω | (6 * C / √n) * log (4 / η) < ‖n⁻¹ • ∑ i, ξ i ω - m‖} ≤ η / 4`. -/
theorem iIndepFun.measureReal_norm_average_sub_mean_gt_log_four_le
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {m : E} (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = m)
    {C η : ℝ} (hC : 0 ≤ C) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C)
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    P.real {ω | (6 * C / Real.sqrt n) * Real.log (4 / η) <
        ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖} ≤ η / 4 := by
  have hL : Real.log 2 ≤ Real.log (4 / η) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hη₀]
    linarith
  refine (h_indep.measureReal_norm_average_sub_mean_gt_le_exp_neg hn h_meas h_mean hC h_bound
    hL).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη₀), inv_div]

/-- **Caponnetto–De Vito logarithmic Hilbert Bernstein inequality (`log (4 / η)` high-probability
bound).** Under the hypotheses of
`ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_gt_log_four_le`,
`‖n⁻¹ • ∑ i, ξ i ω - m‖ ≤ (6 * C / √n) * log (4 / η)` holds with probability at least `1 - η / 2`.
-/
theorem iIndepFun.measureReal_norm_average_sub_mean_le_log_four_ge
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) {m : E} (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = m)
    {C η : ℝ} (hC : 0 ≤ C) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C)
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η / 2 ≤ P.real {ω | ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖ ≤
      (6 * C / Real.sqrt n) * Real.log (4 / η)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_compl :
      {ω | ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖ ≤ (6 * C / Real.sqrt n) * Real.log (4 / η)} =
        {ω | (6 * C / Real.sqrt n) * Real.log (4 / η) <
          ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖}ᶜ := by
    ext ω; simp [not_lt]
  rw [h_compl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_norm_average_sub_mean_gt h_meas m _)]
  linarith [h_indep.measureReal_norm_average_sub_mean_gt_log_four_le hn h_meas h_mean hC h_bound
    hη₀ hη₁]

end LogarithmicHilbertBernstein

/-! ### 2. Two-sample product-grid U-statistic Hilbert concentration -/

section TwoSampleHelpers

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μX : Measure α} {μU : Measure β}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma integrable_uncurry_of_bound [IsFiniteMeasure μX] [IsFiniteMeasure μU]
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C) :
    Integrable (Function.uncurry Φ) (μX.prod μU) :=
  Integrable.of_bound hΦ_meas.aestronglyMeasurable C
    (Eventually.of_forall fun p ↦ hΦ_bound p.1 p.2)

private lemma integrable_section_of_bound [IsFiniteMeasure μU]
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C) (a : α) :
    Integrable (fun b ↦ Φ a b) μU :=
  Integrable.of_bound
    ((hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) C
    (Eventually.of_forall fun b ↦ hΦ_bound a b)

private lemma measurable_productGridAverage [NormedSpace ℝ E] {n m : ℕ}
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ)) :
    Measurable (fun p : (Fin n → α) × (Fin m → β) ↦
      ((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (p.1 i) (p.2 j)) := by
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hpair : Measurable (fun p : (Fin n → α) × (Fin m → β) ↦ (p.1 i, p.2 j)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact hΦ_meas.comp hpair

private lemma productGrid_decomp [NormedSpace ℝ E] {n m : ℕ}
    [IsProbabilityMeasure μU] {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C) (M : E)
    (x : Fin n → α) (u : Fin m → β) :
    (((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (x i) (u j)) - M =
      ((m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i) (u j)) -
        ∫ b, ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i) b) ∂μU) +
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (∫ b, Φ (x i) b ∂μU) - M) := by
  have h_int_avg :
      ∫ b, ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i) b) ∂μU =
        (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ b, Φ (x i) b ∂μU := by
    rw [integral_smul, integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_section_of_bound hΦ_meas hΦ_bound (x i))]
  have h_sum_eq :
      ((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (x i) (u j) =
        (m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i) (u j)) := by
    rw [Nat.cast_mul, mul_inv_rev, mul_smul, Finset.sum_comm, ← Finset.smul_sum]
  rw [h_sum_eq, h_int_avg, sub_add_sub_cancel]

end TwoSampleHelpers

section TwoSampleProductGrid

variable {Ω α β E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {P : Measure Ω} {μX : Measure α} {μU : Measure β}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma measureReal_productGrid_tail_pi [IsProbabilityMeasure μX] [IsProbabilityMeasure μU]
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hC : 0 ≤ C) (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    let Q := (Measure.pi (fun _ : Fin n ↦ μX)).prod (Measure.pi (fun _ : Fin m ↦ μU))
    let M : E := ∫ p : α × β, Φ p.1 p.2 ∂(μX.prod μU)
    Q.real {p | (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η) <
      ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (p.1 i) (p.2 j)) - M‖} ≤ η / 2 := by
  intro Q M
  set PX : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μX)
  set PU : Measure (Fin m → β) := Measure.pi (fun _ : Fin m ↦ μU)
  set r₁ : ℝ := (6 * C / Real.sqrt m) * Real.log (4 / η)
  set r₂ : ℝ := (6 * C / Real.sqrt n) * Real.log (4 / η)
  let g : α → E := fun a ↦ ∫ b, Φ a b ∂μU
  let h : (Fin n → α) → β → E := fun x b ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i) b
  let S₁ : Set ((Fin n → α) × (Fin m → β)) :=
    {p | r₁ < ‖(m : ℝ)⁻¹ • (∑ j : Fin m, h p.1 (p.2 j)) - ∫ b, h p.1 b ∂μU‖}
  let S₂ : Set ((Fin n → α) × (Fin m → β)) :=
    {p | r₂ < ‖(n : ℝ)⁻¹ • (∑ i : Fin n, g (p.1 i)) - M‖}
  have hg_meas : Measurable g :=
    (hΦ_meas.stronglyMeasurable.integral_prod_right).measurable
  have hS₁_meas : MeasurableSet S₁ := by
    have h_avg_meas : Measurable (fun p : (Fin n → α) × (Fin m → β) ↦
        (m : ℝ)⁻¹ • ∑ j : Fin m, h p.1 (p.2 j)) := by
      refine Measurable.const_smul ?_ _
      refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.const_smul ?_ _
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hpair : Measurable (fun p : (Fin n → α) × (Fin m → β) ↦ (p.1 i, p.2 j)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      exact hΦ_meas.comp hpair
    have h_mean_meas : Measurable (fun p : (Fin n → α) × (Fin m → β) ↦
        ∫ b, h p.1 b ∂μU) := by
      have h_eq : (fun p : (Fin n → α) × (Fin m → β) ↦ ∫ b, h p.1 b ∂μU) =
          fun p ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g (p.1 i) := by
        ext p
        dsimp [h, g]
        rw [integral_smul, integral_finsetSum Finset.univ
          (fun i _ ↦ integrable_section_of_bound hΦ_meas hΦ_bound (p.1 i))]
      rw [h_eq]
      refine Measurable.const_smul ?_ _
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        hg_meas.comp ((measurable_pi_apply i).comp measurable_fst)
    exact measurableSet_lt measurable_const (h_avg_meas.sub h_mean_meas).norm
  have hS₁_bound : Q.real S₁ ≤ η / 4 := by
    have h_slice (x : Fin n → α) : PU {u | (x, u) ∈ S₁} ≤ ENNReal.ofReal (η / 4) := by
      have hx_meas : Measurable (h x) :=
        Measurable.const_smul
          (Finset.measurable_sum Finset.univ fun i _ ↦
            hΦ_meas.comp (measurable_const.prodMk measurable_id)) _
      have hξ_indep : iIndepFun (fun j (u : Fin m → β) ↦ h x (u j)) PU :=
        iIndepFun_pi (μ := fun _ : Fin m ↦ μU) (X := fun _ b ↦ h x b)
          (fun _ ↦ hx_meas.aemeasurable)
      have hξ_meas (j : Fin m) : AEMeasurable (fun u : Fin m → β ↦ h x (u j)) PU :=
        (hx_meas.comp (measurable_pi_apply j)).aemeasurable
      have hξ_mean (j : Fin m) : ∫ u, h x (u j) ∂PU = ∫ b, h x b ∂μU := by
        have heval := measurePreserving_eval (fun _ : Fin m ↦ μU) j
        rw [← heval.map_eq, integral_map heval.measurable.aemeasurable hx_meas.aestronglyMeasurable]
      have hξ_bound (j : Fin m) : ∀ᵐ u ∂PU, ‖h x (u j)‖ ≤ C := Eventually.of_forall fun u ↦ by
        dsimp [h]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        calc
          (n : ℝ)⁻¹ * ‖∑ i : Fin n, Φ (x i) (u j)‖
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Φ (x i) (u j)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
          _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΦ_bound (x i) (u j))
              (inv_nonneg.mpr hn_pos.le)
          _ = C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
      have h_real := hξ_indep.measureReal_norm_average_sub_mean_gt_log_four_le hm hξ_meas
        hξ_mean hC hξ_bound hη₀ hη₁
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h_real
    have h_enn : Q S₁ ≤ ENNReal.ofReal (η / 4) := by
      change (PX.prod PU) S₁ ≤ ENNReal.ofReal (η / 4)
      rw [Measure.prod_apply hS₁_meas]
      calc
        ∫⁻ x, PU (Prod.mk x ⁻¹' S₁) ∂PX ≤ ∫⁻ _x, ENNReal.ofReal (η / 4) ∂PX :=
          lintegral_mono h_slice
        _ = ENNReal.ofReal (η / 4) := by simp
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hS₂_bound : Q.real S₂ ≤ η / 4 := by
    let T₂ : Set (Fin n → α) := {x | r₂ < ‖(n : ℝ)⁻¹ • (∑ i : Fin n, g (x i)) - M‖}
    have hS₂_eq : S₂ = T₂ ×ˢ (Set.univ : Set (Fin m → β)) := by
      ext ⟨x, u⟩; simp [S₂, T₂]
    have hξ_indep : iIndepFun (fun i (x : Fin n → α) ↦ g (x i)) PX :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ μX) (X := fun _ a ↦ g a)
        (fun _ ↦ hg_meas.aemeasurable)
    have hξ_meas (i : Fin n) : AEMeasurable (fun x : Fin n → α ↦ g (x i)) PX :=
      (hg_meas.comp (measurable_pi_apply i)).aemeasurable
    have hξ_mean (i : Fin n) : ∫ x, g (x i) ∂PX = M := by
      have heval := measurePreserving_eval (fun _ : Fin n ↦ μX) i
      have h_map : ∫ x, g (x i) ∂PX = ∫ a, g a ∂μX := by
        rw [← heval.map_eq, integral_map heval.measurable.aemeasurable hg_meas.aestronglyMeasurable]
      rw [h_map]
      exact (integral_prod (Function.uncurry Φ) (integrable_uncurry_of_bound hΦ_meas hΦ_bound)).symm
    have hξ_bound (i : Fin n) : ∀ᵐ x ∂PX, ‖g (x i)‖ ≤ C := Eventually.of_forall fun x ↦ by
      dsimp [g]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (integrable_section_of_bound hΦ_meas hΦ_bound (x i)).norm
        (integrable_const C) (fun b ↦ hΦ_bound (x i) b)).trans_eq ?_
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h_T₂ := hξ_indep.measureReal_norm_average_sub_mean_gt_log_four_le hn hξ_meas
      hξ_mean hC hξ_bound hη₀ hη₁
    rw [hS₂_eq]
    change (PX.prod PU).real (T₂ ×ˢ Set.univ) ≤ η / 4
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact h_T₂
  have h_sub :
      {p : (Fin n → α) × (Fin m → β) |
        (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η) <
          ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (p.1 i) (p.2 j)) - M‖} ⊆
        S₁ ∪ S₂ := by
    intro ⟨x, u⟩ hxu
    simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂] at hxu ⊢
    by_contra! h_le
    have h_tri := norm_add_le
      ((m : ℝ)⁻¹ • ∑ j : Fin m, h x (u j) - ∫ b, h x b ∂μU)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, g (x i) - M)
    rw [← productGrid_decomp hΦ_meas hΦ_bound M x u] at h_tri
    have h_rad : (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η) = r₁ + r₂ := by
      dsimp [r₁, r₂]; ring
    linarith
  exact (measureReal_mono h_sub).trans ((measureReal_union_le S₁ S₂).trans (by linarith))

/-- **Two-sample product-grid U-statistic Hilbert concentration (upper tail).** Let `Φ : α → β → E`
be jointly measurable into a separable real Hilbert space with `‖Φ a b‖ ≤ C` (`0 ≤ C`) and product
expectation `M = ∫ p, Φ p.1 p.2 ∂(μX.prod μU)`. For `n, m ≥ 1` and two mutually independent i.i.d.
samples `X : Fin n → Ω → α` (law `μX`) and `U : Fin m → Ω → β` (law `μU`), every `η ∈ (0, 1)`
satisfies
`P.real {ω | (6 * C / √n + 6 * C / √m) * log (4 / η) <`
`  ‖(n * m)⁻¹ • ∑ i, ∑ j, Φ (X i ω) (U j ω) - M‖} ≤ η / 2`. -/
theorem measureReal_norm_productGridAverage_sub_mean_gt_le
    [IsProbabilityMeasure P] [IsProbabilityMeasure μX] [IsProbabilityMeasure μU]
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hC : 0 ≤ C) (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → α} {U : Fin m → Ω → β}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    P.real {ω | (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η) <
      ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) -
        ∫ p : α × β, Φ p.1 p.2 ∂(μX.prod μU)‖} ≤ η / 2 := by
  let fX : Ω → Fin n → α := fun ω i ↦ X i ω
  let fU : Ω → Fin m → β := fun ω j ↦ U j ω
  let f : Ω → (Fin n → α) × (Fin m → β) := fun ω ↦ (fX ω, fU ω)
  have hfX_meas : Measurable fX := Measurable.of_eval hX_meas
  have hfU_meas : Measurable fU := Measurable.of_eval hU_meas
  have hf_meas : Measurable f := hfX_meas.prodMk hfU_meas
  have hmap_X : P.map fX = Measure.pi (fun _ : Fin n ↦ μX) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp hX_indep]
    simp_rw [hX_law]
  have hmap_U : P.map fU = Measure.pi (fun _ : Fin m ↦ μU) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hU_meas j).aemeasurable)).mp hU_indep]
    simp_rw [hU_law]
  have hmap_f : P.map f =
      (Measure.pi (fun _ : Fin n ↦ μX)).prod (Measure.pi (fun _ : Fin m ↦ μU)) := by
    rw [hXU_indep.map_prod_eq_prod_map_map hfX_meas.aemeasurable hfU_meas.aemeasurable,
      hmap_X, hmap_U]
  set M : E := ∫ p : α × β, Φ p.1 p.2 ∂(μX.prod μU)
  set r : ℝ := (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η)
  let A : Set ((Fin n → α) × (Fin m → β)) :=
    {p | r < ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (p.1 i) (p.2 j)) - M‖}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const
      ((measurable_productGridAverage hΦ_meas).sub measurable_const).norm
  have h_pre : P.real (f ⁻¹' A) = (P.map f).real A := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hf_meas hA_meas]
  have h_tail : ((Measure.pi (fun _ : Fin n ↦ μX)).prod (Measure.pi (fun _ : Fin m ↦ μU))).real A ≤
      η / 2 := measureReal_productGrid_tail_pi hΦ_meas hC hΦ_bound hn hm hη₀ hη₁
  have h_eq_set :
      {ω | r < ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) - M‖} =
        f ⁻¹' A := rfl
  rw [h_eq_set, h_pre, hmap_f]
  exact h_tail

/-- **Two-sample product-grid U-statistic Hilbert concentration (`1 - η / 2` lower bound).** Under
the hypotheses of `ProbabilityTheory.measureReal_norm_productGridAverage_sub_mean_gt_le`, the
product-grid average stays within `(6 * C / √n + 6 * C / √m) * log (4 / η)` of `M` with probability
at least `1 - η / 2`. -/
theorem measureReal_norm_productGridAverage_sub_mean_le_ge_half
    [IsProbabilityMeasure P] [IsProbabilityMeasure μX] [IsProbabilityMeasure μU]
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hC : 0 ≤ C) (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → α} {U : Fin m → Ω → β}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η / 2 ≤ P.real {ω |
      ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) -
        ∫ p : α × β, Φ p.1 p.2 ∂(μX.prod μU)‖ ≤
      (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η)} := by
  set M : E := ∫ p : α × β, Φ p.1 p.2 ∂(μX.prod μU)
  set r : ℝ := (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η)
  have h_meas_avg : Measurable (fun ω ↦
      ((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) :=
    (measurable_productGridAverage hΦ_meas).comp
      ((Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hU_meas))
  have h_gt_meas : MeasurableSet
      {ω | r < ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) - M‖} :=
    measurableSet_lt measurable_const (h_meas_avg.sub measurable_const).norm
  have h_compl :
      {ω | ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) - M‖ ≤ r} =
        {ω | r < ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m,
          Φ (X i ω) (U j ω)) - M‖}ᶜ := by
    ext ω; simp [not_lt]
  rw [h_compl, probReal_compl_eq_one_sub h_gt_meas]
  linarith [measureReal_norm_productGridAverage_sub_mean_gt_le hΦ_meas hC hΦ_bound hn hm
    hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hη₀ hη₁]

/-- **Two-sample product-grid U-statistic Hilbert concentration (`1 - η` lower bound).** Under the
hypotheses of `ProbabilityTheory.measureReal_norm_productGridAverage_sub_mean_gt_le`, the
product-grid average stays within `(6 * C / √n + 6 * C / √m) * log (4 / η)` of `M` with probability
at least `1 - η`. -/
theorem measureReal_norm_productGridAverage_sub_mean_le_ge
    [IsProbabilityMeasure P] [IsProbabilityMeasure μX] [IsProbabilityMeasure μU]
    {Φ : α → β → E} (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hC : 0 ≤ C) (hΦ_bound : ∀ a b, ‖Φ a b‖ ≤ C)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → α} {U : Fin m → Ω → β}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η ≤ P.real {ω |
      ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) -
        ∫ p : α × β, Φ p.1 p.2 ∂(μX.prod μU)‖ ≤
      (6 * C / Real.sqrt n + 6 * C / Real.sqrt m) * Real.log (4 / η)} := by
  linarith [measureReal_norm_productGridAverage_sub_mean_le_ge_half hΦ_meas hC hΦ_bound hn hm
    hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hη₀ hη₁]

end TwoSampleProductGrid

/-! ### 3. Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- **Non-vacuity witness for logarithmic Hilbert Bernstein and two-sample product-grid
concentration**: on the nontrivial real Hilbert space `EuclideanSpace ℝ (Fin 2)` equipped with
independent Rademacher coordinates (`TauCeti.Probability.rademacherMeasure`), both the
single-sample Caponnetto–De Vito logarithmic Hilbert Bernstein inequality and the two-sample
product-grid U-statistic concentration inequality hold with strictly positive probability guarantee
`1 - η = 1 / 2 > 0`. -/
theorem exists_nontrivial_hilbertBernstein_witness :
    ∃ (P₁ : Measure (Fin 2 → ℝ))
      (ξ : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (P₂ : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
        IsProbabilityMeasure P₁ ∧
        IsProbabilityMeasure P₂ ∧
        (0 : ℝ) < 1 - (1 / 2 : ℝ) ∧
        1 - (1 / 2 : ℝ) ≤ P₁.real {ω |
          ‖((2 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 2, ξ i ω) - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤
            (6 * (1 : ℝ) / Real.sqrt (2 : ℕ)) * Real.log (2 / (1 / 2 : ℝ))} ∧
        1 - (1 / 2 : ℝ) ≤ P₂.real {p |
          ‖(((2 * 2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, ∑ j : Fin 2, Φ (p.1 i) (p.2 j)) -
            ∫ q : ℝ × ℝ, Φ q.1 q.2 ∂(TauCeti.Probability.rademacherMeasure.prod
              TauCeti.Probability.rademacherMeasure)‖ ≤
            (6 * (1 : ℝ) / Real.sqrt (2 : ℕ) + 6 * (1 : ℝ) / Real.sqrt (2 : ℕ)) *
              Real.log (4 / (1 / 2 : ℝ))} := by
  let μR : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P₁ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μR)
  let P₂ : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := P₁.prod P₁
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let ξ : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
  let Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ Real.sin (a * b) • e 0
  have hcoord_cont (i : Fin 2) : Continuous (fun r : ℝ ↦ r • e i) :=
    continuous_id.smul continuous_const
  have hξ_indep : iIndepFun ξ P₁ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ μR) (X := fun i r ↦ r • e i)
      (fun i ↦ (hcoord_cont i).measurable.aemeasurable)
  have hξ_meas (i : Fin 2) : AEMeasurable (ξ i) P₁ :=
    ((hcoord_cont i).comp (continuous_apply i)).measurable.aemeasurable
  have heval (i : Fin 2) : MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P₁ μR :=
    measurePreserving_eval (fun _ : Fin 2 ↦ μR) i
  have hξ_mean (i : Fin 2) : ∫ ω, ξ i ω ∂P₁ = 0 := by
    have h_int : ∫ ω, ω i • e i ∂P₁ = ∫ r, r • e i ∂μR := by
      rw [← (heval i).map_eq,
        integral_map (heval i).measurable.aemeasurable (hcoord_cont i).aestronglyMeasurable]
    rw [show ∫ ω, ξ i ω ∂P₁ = ∫ ω, ω i • e i ∂P₁ from rfl, h_int,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have hξ_bound (i : Fin 2) : ∀ᵐ ω ∂P₁, ‖ξ i ω‖ ≤ (1 : ℝ) := by
    filter_upwards [(heval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := μR) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [ξ, e, show ω i = _ from h]
  have h1 := hξ_indep.measureReal_norm_average_sub_mean_le_log_two_ge (by norm_num) hξ_meas
    hξ_mean (by norm_num) hξ_bound (η := 1 / 2) (by norm_num) (by norm_num)
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ((Real.continuous_sin.comp (continuous_fst.mul continuous_snd)).smul
      continuous_const).measurable
  have hΦ_bound (a b : ℝ) : ‖Φ a b‖ ≤ (1 : ℝ) := by
    simp [Φ, e, norm_smul, Real.abs_sin_le_one]
  let X : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun i p ↦ p.1 i
  let U : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun j p ↦ p.2 j
  have hX_meas (i : Fin 2) : Measurable (X i) := (measurable_pi_apply i).comp measurable_fst
  have hU_meas (j : Fin 2) : Measurable (U j) := (measurable_pi_apply j).comp measurable_snd
  have hX_law (i : Fin 2) : P₂.map (X i) = μR := by
    change (P₁.prod P₁).map ((fun x : Fin 2 → ℝ ↦ x i) ∘ Prod.fst) = μR
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (heval i).map_eq
  have hU_law (j : Fin 2) : P₂.map (U j) = μR := by
    change (P₁.prod P₁).map ((fun u : Fin 2 → ℝ ↦ u j) ∘ Prod.snd) = μR
    rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (heval j).map_eq
  have hX_indep : iIndepFun X P₂ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    simp_rw [hX_law]
    change (P₁.prod P₁).map Prod.fst = P₁
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hU_indep : iIndepFun U P₂ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hU_meas j).aemeasurable)]
    simp_rw [hU_law]
    change (P₁.prod P₁).map Prod.snd = P₁
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hXU_indep : IndepFun (fun p i ↦ X i p) (fun p j ↦ U j p) P₂ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    change (P₁.prod P₁).map id = ((P₁.prod P₁).map Prod.fst).prod ((P₁.prod P₁).map Prod.snd)
    rw [Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
  have h2 := measureReal_norm_productGridAverage_sub_mean_le_ge hΦ_meas (by norm_num) hΦ_bound
    (by norm_num) (by norm_num) hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep
    (η := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨P₁, ξ, P₂, Φ, inferInstance, inferInstance, inferInstance, by norm_num, h1, h2⟩

end NonVacuityWitness

end ProbabilityTheory
