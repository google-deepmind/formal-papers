module

public import PaperLib.Analysis.Fourier.Modulus
public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Dirichlet–Jordan Pointwise Fourier Convergence Theorem

This module proves the classical **Dirichlet–Jordan Pointwise Convergence Theorem** for symmetric
Fourier partial sums of periodic functions of bounded Jordan variation on `AddCircle T` (`T > 0`)
and on `ℝ` (`fourierCoeffOn`), under standard Lean axioms.

1. **Uniform Dirichlet sine-integral and bounded-variation multiplier estimates
   (`namespace MeasureTheory`)**:
   * `MeasureTheory.abs_integral_sin_mul_div_le_four`: uniform bound
     `|∫ t in a..b, Real.sin (ω * t) / t| ≤ 4` for all `0 ≤ a ≤ b` and `0 ≤ ω`.
   * `MeasureTheory.norm_integral_sin_mul_div_smul_le_of_bv` and
     `MeasureTheory.abs_integral_monotoneOn_mul_sin_div_le`: Banach-space bounded-variation and
     nonnegative monotone multiplier bounds on `[0, δ]` with universal constant `4`.
   * `MeasureTheory.norm_integral_sin_mul_smul_le_of_boundedVariationOn`,
     `MeasureTheory.tendsto_integral_sin_mul_smul_of_boundedVariationOn`, and
     `MeasureTheory.tendsto_integral_mul_sin_of_boundedVariationOn`: quantitative `O(ω⁻¹)`
     oscillatory decay on compact intervals for functions of bounded variation.
2. **One-sided limits and Dirichlet–Jordan pointwise convergence (`namespace AddCircle`)**:
   * `AddCircle.boundedVariationOn_Icc_of_periodic`,
     `AddCircle.tendsto_leftLim_of_periodic_of_boundedVariationOn`, and
     `AddCircle.tendsto_rightLim_of_periodic_of_boundedVariationOn`: extension of bounded
     variation from `[0, T]` to every compact interval `[a, b]` and existence of left and right
     limits at every `x : ℝ`.
   * `AddCircle.tendsto_circlePartialSum_of_bv` and
     `AddCircle.tendsto_circlePartialSum_of_bv_of_continuousAt`: convergence of
     `AddCircle.circlePartialSum N f (x : AddCircle T)` to the midpoint average
     `2⁻¹ • (leftLim f x + rightLim f x)` (and to `f x` at continuity points) in any complex
     Banach space `E`.
   * `AddCircle.tendsto_fourierPartialSum_periodic_of_boundedVariationOn` and
     `AddCircle.tendsto_fourierPartialSum_periodic_of_boundedVariationOn_of_continuousAt`:
     `T`-periodic `ℝ → E` bridge in terms of `fourierCoeffOn`.
   * `AddCircle.tendsto_fourierPartialSum_halfPeriodStep_of_mem_Ioo_left`,
     `AddCircle.tendsto_fourierPartialSum_halfPeriodStep_of_mem_Ioo_right`, and
     `AddCircle.tendsto_fourierPartialSum_halfPeriodStep_half`: concrete convergence benchmarks
     for `AddCircle.halfPeriodStep` on `(0, 1 / 2)`, on `(1 / 2, 1)`, and to `1 / 2` at the jump
     discontinuity `1 / 2`.

## Main declarations

* `MeasureTheory.abs_integral_sin_mul_div_le_four`
* `MeasureTheory.norm_integral_sin_mul_div_smul_le_of_bv`
* `MeasureTheory.abs_integral_monotoneOn_mul_sin_div_le`
* `MeasureTheory.norm_integral_sin_mul_smul_le_of_boundedVariationOn`
* `MeasureTheory.tendsto_integral_sin_mul_smul_of_boundedVariationOn`
* `MeasureTheory.tendsto_integral_mul_sin_of_boundedVariationOn`
* `AddCircle.boundedVariationOn_Icc_of_periodic`
* `AddCircle.tendsto_leftLim_of_periodic_of_boundedVariationOn`
* `AddCircle.tendsto_rightLim_of_periodic_of_boundedVariationOn`
* `AddCircle.tendsto_circlePartialSum_of_bv`
* `AddCircle.tendsto_circlePartialSum_of_bv_of_continuousAt`
* `AddCircle.tendsto_fourierPartialSum_periodic_of_boundedVariationOn`
* `AddCircle.tendsto_fourierPartialSum_periodic_of_boundedVariationOn_of_continuousAt`
* `AddCircle.tendsto_fourierPartialSum_halfPeriodStep_of_mem_Ioo_left`
* `AddCircle.tendsto_fourierPartialSum_halfPeriodStep_of_mem_Ioo_right`
* `AddCircle.tendsto_fourierPartialSum_halfPeriodStep_half`

## References

* George Farmakis, Jing Kang, Peter J. Olver, Changzheng Qu, Zihan Yin, *New Revival Phenomena
  for Bidirectional Dispersive Hyperbolic Equations*, arXiv:2309.14890 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Uniform Dirichlet Sine-Integral and Bounded-Variation Multiplier Estimates -/

private lemma ae_sin_mul_div_eq_mul_sinc (ω : ℝ) :
    (fun t : ℝ ↦ Real.sin (ω * t) / t) =ᵐ[volume] fun t : ℝ ↦ ω * Real.sinc (ω * t) := by
  filter_upwards [mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ)ᶜᶜ = 0)] with t ht
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
    field_simp [hω, ht]

private lemma abs_integral_sinc_le_of_le_one {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1) :
    |∫ u in A..B, Real.sinc u| ≤ 1 := by
  have hle : ‖∫ u in A..B, Real.sinc u‖ ≤ 1 * |B - A| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one u
  rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hAB)] at hle
  linarith

private lemma abs_integral_sinc_le_two_div {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    |∫ u in A..B, Real.sinc u| ≤ 2 / A := by
  have hu_pos : ∀ u ∈ Set.uIcc A B, 0 < u := by
    rw [Set.uIcc_of_le hAB]; exact fun u hu ↦ hA.trans_le hu.1
  have hderiv_F : ∀ u ∈ Set.uIcc A B,
      HasDerivAt (fun x : ℝ ↦ -Real.cos x / x) (Real.sinc u + Real.cos u / u ^ 2) u := by
    intro u hu
    have hup : u ≠ 0 := (hu_pos u hu).ne'
    have hcos : HasDerivAt (fun x : ℝ ↦ -Real.cos x) (Real.sin u) u := by
      simpa [neg_neg] using (Real.hasDerivAt_cos u).fun_neg
    refine (hcos.div (hasDerivAt_id u) hup).congr_deriv ?_
    rw [Real.sinc_of_ne_zero hup]
    simp only [id_eq]
    field_simp [hup]; ring
  have hint_sinc : IntervalIntegrable Real.sinc volume A B :=
    Real.continuous_sinc.intervalIntegrable A B
  have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.cos u / u ^ 2) volume A B :=
    (ContinuousOn.div Real.continuous_cos.continuousOn (continuousOn_pow 2)
      fun u hu ↦ pow_ne_zero 2 (hu_pos u hu).ne').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F (hint_sinc.add hint_cos)
  rw [intervalIntegral.integral_add hint_sinc hint_cos] at hftc
  have hderiv_inv : ∀ u ∈ Set.uIcc A B, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((u ^ 2)⁻¹) u := by
    intro u hu
    simpa using (hasDerivAt_inv (hu_pos u hu).ne').fun_neg
  have hint_inv : IntervalIntegrable (fun u : ℝ ↦ (u ^ 2)⁻¹) volume A B :=
    (ContinuousOn.inv₀ (continuousOn_pow 2) fun u hu ↦
      pow_ne_zero 2 (hu_pos u hu).ne').intervalIntegrable
  have hftc_inv := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hint_inv
  have hcos_le : |∫ u in A..B, Real.cos u / u ^ 2| ≤ -B⁻¹ - -A⁻¹ := by
    rw [← hftc_inv, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hAB (Eventually.of_forall fun u _ ↦ ?_)
      hint_inv
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg u)) (Real.abs_cos_le_one u)
  have hB : 0 < B := hA.trans_le hAB
  have hA_cos : |Real.cos A / A| ≤ A⁻¹ := by
    rw [abs_div, abs_of_pos hA, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hA.le) (Real.abs_cos_le_one A)
  have hB_cos : |Real.cos B / B| ≤ B⁻¹ := by
    rw [abs_div, abs_of_pos hB, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hB.le) (Real.abs_cos_le_one B)
  have heq : ∫ u in A..B, Real.sinc u =
      Real.cos A / A - Real.cos B / B - ∫ u in A..B, Real.cos u / u ^ 2 := by
    have : -Real.cos B / B - -Real.cos A / A = Real.cos A / A - Real.cos B / B := by ring
    linarith
  rw [heq]
  have h1 := abs_sub (Real.cos A / A - Real.cos B / B) (∫ u in A..B, Real.cos u / u ^ 2)
  have h2 := abs_sub (Real.cos A / A) (Real.cos B / B)
  linarith [show A⁻¹ + B⁻¹ + (-B⁻¹ - -A⁻¹) = 2 / A by ring]

/-- **Uniform Dirichlet Sine-Integral Bound**: for all `0 ≤ a ≤ b` and `0 ≤ ω`,
`|∫ t in a..b, Real.sin (ω * t) / t| ≤ 4`. -/
theorem abs_integral_sin_mul_div_le_four {a b ω : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hω : 0 ≤ ω) :
    |∫ t in a..b, Real.sin (ω * t) / t| ≤ 4 := by
  have hcongr : (∫ t in a..b, Real.sin (ω * t) / t) = ∫ t in a..b, ω * Real.sinc (ω * t) :=
    intervalIntegral.integral_congr_ae
      ((ae_sin_mul_div_eq_mul_sinc ω).mono fun t ht _ ↦ ht)
  rw [hcongr, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left]
  set A : ℝ := ω * a
  set B : ℝ := ω * b
  have hA : 0 ≤ A := mul_nonneg hω ha
  have hAB : A ≤ B := mul_le_mul_of_nonneg_left hab hω
  rcases le_or_gt B 1 with hB1 | h1B
  · linarith [abs_integral_sinc_le_of_le_one hA hAB hB1]
  · rcases le_or_gt 1 A with h1A | hA1
    · have h2 : 2 / A ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact (abs_integral_sinc_le_two_div (by positivity) hAB).trans (by linarith)
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable A 1)
        (Real.continuous_sinc.intervalIntegrable 1 B)]
      have hleft := abs_integral_sinc_le_of_le_one hA hA1.le le_rfl
      have hright := abs_integral_sinc_le_two_div zero_lt_one h1B.le
      linarith [abs_add_le (∫ u in A..1, Real.sinc u) (∫ u in 1..B, Real.sinc u)]

private lemma sum_sub_succ_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : ℕ → ℝ) (v : ℕ → E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (S j - S (j + 1)) • v j =
      S 0 • v 0 - S (m + 1) • v m +
        ∑ j ∈ Finset.range m, S (j + 1) • (v (j + 1) - v j) := by
  induction m with
  | zero => simp [sub_smul]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [sub_smul, smul_sub]
    abel

private lemma norm_integral_smul_le_of_tail_bound_of_boundedVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b C M : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_bound : ∀ t ∈ Set.Icc a b, |φ t| ≤ M)
    (hφ_tail : ∀ c ∈ Set.Icc a b, |∫ t in c..b, φ t| ≤ C)
    {g : ℝ → E} (hbv : BoundedVariationOn g (Set.Icc a b)) :
    ‖∫ t in a..b, φ t • g t‖ ≤ C * (‖g a‖ + (eVariationOn g (Set.Icc a b)).toReal) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp only [intervalIntegral.integral_same, norm_zero, Icc_self, subsingleton_singleton,
      eVariationOn.subsingleton, ENNReal.toReal_zero, add_zero]
    exact mul_nonneg hC (norm_nonneg _)
  set V : ℝ := (eVariationOn g (Set.Icc a b)).toReal
  have hstep (m : ℕ) :
      ‖∫ t in a..b, φ t • g t‖ ≤ C * (‖g a‖ + V) + M * (b - a) * V / ((m : ℝ) + 1) := by
    set K : ℕ := m + 1
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast Nat.succ_pos m
    set Δ : ℝ := (b - a) / K
    have hΔ_nonneg : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) hK_pos.le
    set u : ℕ → ℝ := fun j ↦ a + (j : ℝ) * Δ
    have hu0 : u 0 = a := by simp [u]
    have huK : u K = b := by simp only [u, Δ]; rw [mul_div_cancel₀ _ hK_pos.ne']; ring
    have hu_mono : Monotone u := fun i j hij ↦ by dsimp only [u]; gcongr
    have hu_mem (j : ℕ) (hj : j ≤ K) : u j ∈ Set.Icc a b :=
      ⟨hu0 ▸ hu_mono (Nat.zero_le j), huK ▸ hu_mono hj⟩
    have hu_sub (j : ℕ) (hj : j < K) : Set.Icc (u j) (u (j + 1)) ⊆ Set.Icc a b := fun t ht ↦
      ⟨(hu_mem j hj.le).1.trans ht.1, ht.2.trans (hu_mem (j + 1) (Nat.succ_le_of_lt hj)).2⟩
    have hint_φ {c d : ℝ} (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
        IntervalIntegrable φ volume c d :=
      (hφ_cont.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
    have hint_φg (j : ℕ) (hj : j < K) :
        IntervalIntegrable (fun t ↦ φ t • g t) volume (u j) (u (j + 1)) := by
      have hsub_u : Set.uIcc (u j) (u (j + 1)) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le (hu_mono (Nat.le_succ j))]; exact hu_sub j hj
      exact (hbv.intervalIntegrable hsub_u).continuousOn_smul (hφ_cont.mono hsub_u)
    set S : ℕ → ℝ := fun j ↦ ∫ t in u j..b, φ t
    have hSK : S K = 0 := by simp [S, huK]
    have hS_diff (j : ℕ) (hj : j < K) : ∫ t in u j..u (j + 1), φ t = S j - S (j + 1) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_φ (hu_mem j hj.le) (hu_mem (j + 1) (Nat.succ_le_of_lt hj)))
        (hint_φ (hu_mem (j + 1) (Nat.succ_le_of_lt hj)) (right_mem_Icc.mpr hab))
      dsimp only [S]; linarith
    have hsplit_j (j : ℕ) (hj : j < K) :
        ∫ t in u j..u (j + 1), φ t • g t =
          (S j - S (j + 1)) • g (u j) +
            ∫ t in u j..u (j + 1), φ t • (g t - g (u j)) := by
      have hsub_u : Set.Icc (u j) (u (j + 1)) ⊆ Set.Icc a b := hu_sub j hj
      have hconst : IntervalIntegrable (fun t ↦ φ t • g (u j)) volume (u j) (u (j + 1)) :=
        ((hφ_cont.mono hsub_u).smul continuousOn_const).intervalIntegrable_of_Icc
          (hu_mono (Nat.le_succ j))
      have hrem :
          IntervalIntegrable (fun t ↦ φ t • (g t - g (u j))) volume (u j) (u (j + 1)) := by
        simpa only [smul_sub] using (hint_φg j hj).sub hconst
      rw [show (fun t ↦ φ t • g t) = fun t ↦ φ t • g (u j) + φ t • (g t - g (u j)) by
            ext t; rw [← smul_add, add_sub_cancel],
        intervalIntegral.integral_add hconst hrem, intervalIntegral.integral_smul_const,
        hS_diff j hj]
    have hadj_all : ∫ t in a..b, φ t • g t =
        ∑ j ∈ Finset.range K, ∫ t in u j..u (j + 1), φ t • g t := by
      rw [← hu0, ← huK]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ hint_φg j hj).symm
    rw [hadj_all, Finset.sum_congr rfl fun j hj ↦ hsplit_j j (Finset.mem_range.mp hj),
      Finset.sum_add_distrib]
    have hvar_sum :
        ∑ j ∈ Finset.range K, (eVariationOn g (Set.Icc (u j) (u (j + 1)))).toReal = V := by
      rw [← ENNReal.toReal_sum fun j hj ↦ hbv.mono (hu_sub j (Finset.mem_range.mp hj)),
        eVariationOn.sum' g hu_mono, hu0, huK]
    have hnorm_first :
        ‖∑ j ∈ Finset.range K, (S j - S (j + 1)) • g (u j)‖ ≤ C * (‖g a‖ + V) := by
      rw [sum_sub_succ_smul_eq S (fun j ↦ g (u j)) m]
      change ‖S 0 • g (u 0) - S K • g (u m) +
        ∑ j ∈ Finset.range m, S (j + 1) • (g (u (j + 1)) - g (u j))‖ ≤ C * (‖g a‖ + V)
      rw [hSK, zero_smul, sub_zero, hu0]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hS0 : |S 0| * ‖g a‖ ≤ C * ‖g a‖ :=
        mul_le_mul_of_nonneg_right (hφ_tail (u 0) (hu_mem 0 (Nat.zero_le K))) (norm_nonneg _)
      have hsum_m : ‖∑ j ∈ Finset.range m, S (j + 1) • (g (u (j + 1)) - g (u j))‖ ≤ C * V := by
        calc
          ‖∑ j ∈ Finset.range m, S (j + 1) • (g (u (j + 1)) - g (u j))‖
              ≤ ∑ j ∈ Finset.range m, ‖S (j + 1) • (g (u (j + 1)) - g (u j))‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range m, C * ‖g (u (j + 1)) - g (u j)‖ := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_lt : j < m := Finset.mem_range.mp hj
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right
                  (hφ_tail (u (j + 1)) (hu_mem (j + 1) (by omega))) (norm_nonneg _)
          _ ≤ ∑ j ∈ Finset.range K, C * ‖g (u (j + 1)) - g (u j)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.le_succ m)) fun _ _ _ ↦ by positivity
          _ ≤ ∑ j ∈ Finset.range K,
                C * (eVariationOn g (Set.Icc (u j) (u (j + 1)))).toReal := by
                refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ hC
                have hle_j : u j ≤ u (j + 1) := hu_mono (Nat.le_succ j)
                rw [← dist_eq_norm]
                exact (hbv.mono (hu_sub j (Finset.mem_range.mp hj))).dist_le
                  (right_mem_Icc.mpr hle_j) (left_mem_Icc.mpr hle_j)
          _ = C * V := by rw [← Finset.mul_sum, hvar_sum]
      linarith
    have hnorm_rem :
        ‖∑ j ∈ Finset.range K, ∫ t in u j..u (j + 1), φ t • (g t - g (u j))‖ ≤
          M * (b - a) * V / ((m : ℝ) + 1) := by
      calc
        ‖∑ j ∈ Finset.range K, ∫ t in u j..u (j + 1), φ t • (g t - g (u j))‖
            ≤ ∑ j ∈ Finset.range K, ‖∫ t in u j..u (j + 1), φ t • (g t - g (u j))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K,
              (M * (eVariationOn g (Set.Icc (u j) (u (j + 1)))).toReal) *
                |u (j + 1) - u j| := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hle_j : u j ≤ u (j + 1) := hu_mono (Nat.le_succ j)
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
              rw [Set.uIoc_of_le hle_j] at ht
              have ht_Icc : t ∈ Set.Icc (u j) (u (j + 1)) := Set.Ioc_subset_Icc_self ht
              rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
              exact mul_le_mul (hφ_bound t (hu_sub j (Finset.mem_range.mp hj) ht_Icc))
                ((hbv.mono (hu_sub j (Finset.mem_range.mp hj))).dist_le ht_Icc
                  (left_mem_Icc.mpr hle_j))
                dist_nonneg hM
        _ = M * (b - a) * V / ((m : ℝ) + 1) := by
              have hlen (j : ℕ) : |u (j + 1) - u j| = Δ := by
                rw [show u (j + 1) - u j = Δ by simp only [u, Nat.cast_add, Nat.cast_one]; ring,
                  abs_of_nonneg hΔ_nonneg]
              simp_rw [hlen, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hvar_sum]
              have hK_eq : (K : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
              simp only [Δ, hK_eq]; ring
    exact (norm_add_le _ _).trans (add_le_add hnorm_first hnorm_rem)
  have htend :
      Tendsto (fun m : ℕ ↦ C * (‖g a‖ + V) + M * (b - a) * V / ((m : ℝ) + 1))
        atTop (𝓝 (C * (‖g a‖ + V))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- **Banach-Space Bounded-Variation Dirichlet Multiplier Bound**: for any `g : ℝ → E` of bounded
variation on `[0, δ]` (`0 ≤ δ`) and any frequency `0 ≤ ω`,
`‖∫ t in 0..δ, (Real.sin (ω * t) / t) • g t‖` is at most
`4 * (‖g 0‖ + (eVariationOn g (Set.Icc 0 δ)).toReal)`. -/
theorem norm_integral_sin_mul_div_smul_le_of_bv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {δ ω : ℝ} (hδ : 0 ≤ δ) (hω : 0 ≤ ω)
    (hbv : BoundedVariationOn g (Set.Icc 0 δ)) :
    ‖∫ t in (0 : ℝ)..δ, (Real.sin (ω * t) / t) • g t‖ ≤
      4 * (‖g 0‖ + (eVariationOn g (Set.Icc 0 δ)).toReal) := by
  have hcongr : (∫ t in (0 : ℝ)..δ, (Real.sin (ω * t) / t) • g t) =
      ∫ t in (0 : ℝ)..δ, (ω * Real.sinc (ω * t)) • g t :=
    intervalIntegral.integral_congr_ae
      ((ae_sin_mul_div_eq_mul_sinc ω).mono fun t ht _ ↦ congrArg (· • g t) ht)
  rw [hcongr]
  refine norm_integral_smul_le_of_tail_bound_of_boundedVariationOn hδ (by norm_num) hω
    (by fun_prop) (fun t _ ↦ ?_) (fun c hc ↦ ?_) hbv
  · rw [abs_mul, abs_of_nonneg hω]
    exact mul_le_of_le_one_right hω (Real.abs_sinc_le_one _)
  · have hc_eq : (∫ t in c..δ, ω * Real.sinc (ω * t)) = ∫ t in c..δ, Real.sin (ω * t) / t :=
      (intervalIntegral.integral_congr_ae
        ((ae_sin_mul_div_eq_mul_sinc ω).mono fun t ht _ ↦ ht)).symm
    rw [hc_eq]
    exact abs_integral_sin_mul_div_le_four hc.1 hc.2 hω

/-- **Monotone Dirichlet Multiplier Bound (Second Mean Value Form)**: for a nonnegative
monotone function `p : ℝ → ℝ` bounded above by `B` on `[0, δ]` (`0 ≤ δ`) and `0 ≤ ω`,
`|∫ t in 0..δ, p t * (Real.sin (ω * t) / t)| ≤ 4 * B`. -/
theorem abs_integral_monotoneOn_mul_sin_div_le
    {p : ℝ → ℝ} {δ B ω : ℝ} (hδ : 0 ≤ δ) (hω : 0 ≤ ω)
    (hp_mono : MonotoneOn p (Set.Icc 0 δ))
    (hp_nonneg : ∀ t ∈ Set.Icc 0 δ, 0 ≤ p t)
    (hp_le : ∀ t ∈ Set.Icc 0 δ, p t ≤ B) :
    |∫ t in (0 : ℝ)..δ, p t * (Real.sin (ω * t) / t)| ≤ 4 * B := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 δ := left_mem_Icc.mpr hδ
  have hδ_mem : δ ∈ Set.Icc 0 δ := right_mem_Icc.mpr hδ
  have hvar_eq : eVariationOn p (Set.Icc 0 δ) = ENNReal.ofReal (p δ - p 0) := by
    simpa only [Set.inter_self] using hp_mono.eVariationOn_eq h0_mem hδ_mem
  have hbv : BoundedVariationOn p (Set.Icc 0 δ) := by
    simp [BoundedVariationOn, hvar_eq]
  have hcomm : (∫ t in (0 : ℝ)..δ, p t * (Real.sin (ω * t) / t)) =
      ∫ t in (0 : ℝ)..δ, (Real.sin (ω * t) / t) • p t := by
    congr 1; ext t; simp [smul_eq_mul, mul_comm]
  rw [hcomm, ← Real.norm_eq_abs]
  refine (norm_integral_sin_mul_div_smul_le_of_bv hδ hω hbv).trans ?_
  rw [hvar_eq, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp_mono h0_mem hδ_mem hδ)),
    Real.norm_of_nonneg (hp_nonneg 0 h0_mem)]
  linarith [hp_le δ hδ_mem]

/-- **Quantitative Bounded-Variation Sine-Integral Decay**: for any `h : ℝ → E` of bounded
variation on `[a, b]` (`a ≤ b`) and `0 < ω`,
`‖∫ t in a..b, Real.sin (ω * t) • h t‖ ≤ 2 * (‖h a‖ + (eVariationOn h (Set.Icc a b)).toReal) / ω`.
-/
theorem norm_integral_sin_mul_smul_le_of_boundedVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    (hbv : BoundedVariationOn h (Set.Icc a b)) :
    ‖∫ t in a..b, Real.sin (ω * t) • h t‖ ≤
      2 * (‖h a‖ + (eVariationOn h (Set.Icc a b)).toReal) / ω := by
  have htail (c : ℝ) (_ : c ∈ Set.Icc a b) : |∫ t in c..b, Real.sin (ω * t)| ≤ 2 / ω := by
    have hint_sin : IntervalIntegrable (fun t : ℝ ↦ Real.sin (ω * t)) volume c b :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable c b
    let F : ℝ → ℝ := fun t ↦ -Real.cos (ω * t) / ω
    have hderiv (t : ℝ) (_ : t ∈ Set.uIcc c b) : HasDerivAt F (Real.sin (ω * t)) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hd := (((Real.hasDerivAt_cos (ω * t)).comp t hmul).fun_neg).div_const ω
      exact hd.congr_deriv (by field_simp [hω.ne'])
    have hftc : (∫ t in c..b, Real.sin (ω * t)) = F b - F c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sin
    rw [hftc, show F b - F c = (Real.cos (ω * c) - Real.cos (ω * b)) / ω by dsimp [F]; ring,
      abs_div, abs_of_pos hω]
    refine div_le_div_of_nonneg_right ?_ hω.le
    linarith [(abs_sub (Real.cos (ω * c)) (Real.cos (ω * b))).trans
      (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))]
  exact (norm_integral_smul_le_of_tail_bound_of_boundedVariationOn hab (by positivity) zero_le_one
    (by fun_prop) (fun t _ ↦ Real.abs_sin_le_one _) htail hbv).trans_eq (by ring)

/-- **Banach-Space Riemann–Lebesgue Decay for Bounded-Variation Profiles**: for any `h : ℝ → E` of
bounded variation on `[a, b]` (`a ≤ b`), `∫ t in a..b, Real.sin (ω * t) • h t → 0` as `ω → ∞`. -/
theorem tendsto_integral_sin_mul_smul_of_boundedVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn h (Set.Icc a b)) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, Real.sin (ω * t) • h t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := 2 * (‖h a‖ + (eVariationOn h (Set.Icc a b)).toReal)
  have hlim : Tendsto (fun ω : ℝ ↦ C / ω) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  exact norm_integral_sin_mul_smul_le_of_boundedVariationOn hab hω hbv

/-- **Scalar Riemann–Lebesgue Decay for Bounded-Variation Functions**: for any `h : ℝ → ℝ` of
bounded variation on `[δ, L]` (`δ ≤ L`), `∫ t in δ..L, h t * Real.sin (ω * t) → 0` as `ω → ∞`. -/
theorem tendsto_integral_mul_sin_of_boundedVariationOn
    {h : ℝ → ℝ} {δ L : ℝ} (hδL : δ ≤ L)
    (hbv : BoundedVariationOn h (Set.Icc δ L)) :
    Tendsto (fun ω : ℝ ↦ ∫ t in δ..L, h t * Real.sin (ω * t)) atTop (𝓝 0) := by
  have heq : (fun ω : ℝ ↦ ∫ t in δ..L, h t * Real.sin (ω * t)) =
      fun ω : ℝ ↦ ∫ t in δ..L, Real.sin (ω * t) • h t := by
    ext ω; congr 1; ext t; simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact tendsto_integral_sin_mul_smul_of_boundedVariationOn hδL hbv

end MeasureTheory

namespace AddCircle

/-! ### 2. One-Sided Limits of Periodic Bounded-Variation Functions -/

/-- A `T`-periodic function (`0 < T`) of bounded variation on `[0, T]` has bounded variation on
every compact interval `[a, b]`. -/
theorem boundedVariationOn_Icc_of_periodic
    {T : ℝ} (hT : 0 < T) {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
    (hper : Function.Periodic f T) (hbv : BoundedVariationOn f (Set.Icc 0 T))
    (a b : ℝ) : BoundedVariationOn f (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty (not_le.mpr hba)]
    exact BoundedVariationOn.of_finite f ∅
  have hshift (k : ℤ) : BoundedVariationOn f (Set.Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) := by
    let φ : ℝ → ℝ := fun t ↦ t - (k : ℝ) * T
    have hφ_mono : MonotoneOn φ (Set.Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) :=
      fun x _ y _ hxy ↦ sub_le_sub_right hxy _
    have hφ_maps : MapsTo φ (Set.Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) (Set.Icc 0 T) :=
      fun t ht ↦ ⟨by dsimp [φ]; linarith [ht.1], by dsimp [φ]; linarith [ht.2]⟩
    have hcomp : f ∘ φ = f := by
      ext t; dsimp [φ]
      simpa [zsmul_eq_mul] using hper.sub_zsmul_eq k
    rw [BoundedVariationOn, ← hcomp]
    exact ((eVariationOn.comp_le_of_monotoneOn f φ hφ_mono hφ_maps).trans_lt hbv.lt_top).ne
  have hmulti (k : ℤ) (n : ℕ) :
      BoundedVariationOn f (Set.Icc ((k : ℝ) * T) (((k : ℝ) + (n : ℝ)) * T)) := by
    induction n with
    | zero =>
        rw [Nat.cast_zero, add_zero, Set.Icc_self]
        exact BoundedVariationOn.of_finite f _
    | succ n ih =>
        have hab₁ : (k : ℝ) * T ≤ ((k : ℝ) + (n : ℝ)) * T := by nlinarith
        have hbc₁ : ((k : ℝ) + (n : ℝ)) * T ≤ ((k : ℝ) + ((n + 1 : ℕ) : ℝ)) * T := by
          push_cast; nlinarith
        have hadd := eVariationOn.Icc_add_Icc f (s := Set.univ) hab₁ hbc₁ (Set.mem_univ _)
        simp only [Set.univ_inter] at hadd
        have h2 : BoundedVariationOn f
            (Set.Icc (((k : ℝ) + (n : ℝ)) * T) (((k : ℝ) + ((n + 1 : ℕ) : ℝ)) * T)) := by
          simpa [Int.cast_add, add_assoc, Nat.cast_add, Nat.cast_one] using hshift (k + n)
        rw [BoundedVariationOn, ← hadd]
        exact ENNReal.add_ne_top.mpr ⟨ih, h2⟩
  set k : ℤ := ⌊a / T⌋
  set n : ℕ := ⌈(b - (k : ℝ) * T) / T⌉₊
  have hk_le : (k : ℝ) * T ≤ a := by
    have := Int.floor_le (a / T); rwa [le_div_iff₀ hT] at this
  have hb_le : b ≤ ((k : ℝ) + (n : ℝ)) * T := by
    have := Nat.le_ceil ((b - (k : ℝ) * T) / T); rw [div_le_iff₀ hT] at this; linarith
  exact (hmulti k n).mono (Set.Icc_subset_Icc hk_le hb_le)

/-- Every `T`-periodic function (`0 < T`) of bounded variation on `[0, T]` with values in a
complete metric space admits a left limit `Function.leftLim f x` at every `x : ℝ`. -/
theorem tendsto_leftLim_of_periodic_of_boundedVariationOn
    {T : ℝ} (hT : 0 < T) {E : Type*} [MetricSpace E] [CompleteSpace E] {f : ℝ → E}
    (hper : Function.Periodic f T) (hbv : BoundedVariationOn f (Set.Icc 0 T))
    (x : ℝ) : Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
  apply tendsto_leftLim_of_tendsto
  obtain ⟨l, hl⟩ :=
    (boundedVariationOn_Icc_of_periodic hT hper hbv (x - 1) x).exists_tendsto_left x
  have hnhds : 𝓝[Set.Icc (x - 1) x ∩ Set.Iio x] x = 𝓝[<] x := by
    rw [show Set.Icc (x - 1) x ∩ Set.Iio x = Set.Iio x ∩ Set.Ici (x - 1) by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ici]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by linarith)))
  exact ⟨l, hnhds ▸ hl⟩

/-- Every `T`-periodic function (`0 < T`) of bounded variation on `[0, T]` with values in a
complete metric space admits a right limit `Function.rightLim f x` at every `x : ℝ`. -/
theorem tendsto_rightLim_of_periodic_of_boundedVariationOn
    {T : ℝ} (hT : 0 < T) {E : Type*} [MetricSpace E] [CompleteSpace E] {f : ℝ → E}
    (hper : Function.Periodic f T) (hbv : BoundedVariationOn f (Set.Icc 0 T))
    (x : ℝ) : Tendsto f (𝓝[>] x) (𝓝 (Function.rightLim f x)) := by
  apply tendsto_rightLim_of_tendsto
  obtain ⟨r, hr⟩ :=
    (boundedVariationOn_Icc_of_periodic hT hper hbv x (x + 1)).exists_tendsto_right x
  have hnhds : 𝓝[Set.Icc x (x + 1) ∩ Set.Ioi x] x = 𝓝[>] x := by
    rw [show Set.Icc x (x + 1) ∩ Set.Ioi x = Set.Ioi x ∩ Set.Iic (x + 1) by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iic]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h2.le, h1⟩, h2⟩⟩]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  exact ⟨r, hnhds ▸ hr⟩

/-! ### 3. Dirichlet–Jordan Pointwise Convergence on `AddCircle T` and `ℝ` -/

private lemma boundedVariationOn_update {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {s : Set ℝ} (hg : BoundedVariationOn g s) (c : ℝ) (y : E) :
    BoundedVariationOn (Function.update g c y) s := by
  classical
  let v : E := y - g c
  let h : Bool → E := fun b ↦ if b then v else 0
  have hh : BoundedVariationOn h Set.univ := BoundedVariationOn.of_finite h Set.univ
  have hm₁ : Monotone (fun t : ℝ ↦ decide (c ≤ t)) := fun a b hab ↦ by
    by_cases hca : c ≤ a
    · simp [hca, hca.trans hab]
    · simp [hca]
  have hm₂ : Monotone (fun t : ℝ ↦ decide (c < t)) := fun a b hab ↦ by
    by_cases hca : c < a
    · simp [hca, hca.trans_le hab]
    · simp [hca]
  have hbv₁ : BoundedVariationOn (h ∘ fun t : ℝ ↦ decide (c ≤ t)) s :=
    ((eVariationOn.comp_le_of_monotoneOn h _ (hm₁.monotoneOn s) (mapsTo_univ _ _)).trans_lt
      hh.lt_top).ne
  have hbv₂ : BoundedVariationOn (h ∘ fun t : ℝ ↦ decide (c < t)) s :=
    ((eVariationOn.comp_le_of_monotoneOn h _ (hm₂.monotoneOn s) (mapsTo_univ _ _)).trans_lt
      hh.lt_top).ne
  have hupd_eq : Function.update g c y =
      g + ((h ∘ fun t : ℝ ↦ decide (c ≤ t)) - (h ∘ fun t : ℝ ↦ decide (c < t))) := by
    ext t
    rcases lt_trichotomy t c with htc | rfl | hct
    · simp [Function.update_of_ne htc.ne, h, not_le.mpr htc, not_lt.mpr htc.le]
    · simp [h, v]
    · simp [Function.update_of_ne hct.ne', h, hct.le, hct]
  rw [hupd_eq]
  exact hg.add (hbv₁.sub hbv₂)

private lemma boundedVariationOn_smul_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ} {g : ℝ → E}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hg : BoundedVariationOn g (Set.Icc a b)) :
    BoundedVariationOn (fun t ↦ α t • g t) (Set.Icc a b) := by
  have ha_mem : a ∈ Set.Icc a b := left_mem_Icc.mpr hab
  set Mα : ℝ := ‖α a‖ + (eVariationOn α (Set.Icc a b)).toReal
  set Mg : ℝ := ‖g a‖ + (eVariationOn g (Set.Icc a b)).toReal
  have hMα_nonneg : 0 ≤ Mα := by positivity
  have hMg_nonneg : 0 ≤ Mg := by positivity
  have hα_le (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖α t‖ ≤ Mα := by
    have hd := hα.dist_le ht ha_mem; rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (α t) (α a)]
  have hg_le (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖g t‖ ≤ Mg := by
    have hd := hg.dist_le ht ha_mem; rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (g t) (g a)]
  have hbound : eVariationOn (fun t ↦ α t • g t) (Set.Icc a b) ≤
      ENNReal.ofReal Mg * eVariationOn α (Set.Icc a b) +
        ENNReal.ofReal Mα * eVariationOn g (Set.Icc a b) := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n, edist (α (u (i + 1)) • g (u (i + 1))) (α (u i) • g (u i))
          ≤ ∑ i ∈ Finset.range n,
              (ENNReal.ofReal Mg * edist (α (u (i + 1))) (α (u i)) +
                ENNReal.ofReal Mα * edist (g (u (i + 1))) (g (u i))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [edist_dist, edist_dist (α _), edist_dist (g _),
              ← ENNReal.ofReal_mul hMg_nonneg, ← ENNReal.ofReal_mul hMα_nonneg,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
              show α (u (i + 1)) • g (u (i + 1)) - α (u i) • g (u i) =
                (α (u (i + 1)) - α (u i)) • g (u (i + 1)) +
                  α (u i) • (g (u (i + 1)) - g (u i)) by
                simp [sub_smul, smul_sub]]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, mul_comm ‖α (u (i + 1)) - α (u i)‖]
            exact add_le_add
              (mul_le_mul_of_nonneg_right (hg_le _ (hus (i + 1))) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hα_le _ (hus i)) (norm_nonneg _))
      _ = ENNReal.ofReal Mg * ∑ i ∈ Finset.range n, edist (α (u (i + 1))) (α (u i)) +
            ENNReal.ofReal Mα * ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal Mg * eVariationOn α (Set.Icc a b) +
            ENNReal.ofReal Mα * eVariationOn g (Set.Icc a b) :=
            add_le_add (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hu hus) zero_le)
              (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hu hus) zero_le)
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hα,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg⟩) hbound

private lemma abs_inv_sin_sub_inv_le_one {u : ℝ} (hu₀ : 0 < u) (hu_pi : u ≤ Real.pi / 2) :
    |(Real.sin u)⁻¹ - u⁻¹| ≤ 1 := by
  have hsin_ge : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu₀.le hu_pi
  have hsin_pos : 0 < Real.sin u := (mul_pos (div_pos two_pos Real.pi_pos) hu₀).trans_le hsin_ge
  have hdiff_eq : (Real.sin u)⁻¹ - u⁻¹ = (u - Real.sin u) / (u * Real.sin u) := by
    field_simp [hu₀.ne', hsin_pos.ne']
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hu₀ hsin_pos)]
  have hnum : |u - Real.sin u| ≤ u ^ 3 / 6 := by
    simpa [abs_of_pos hu₀] using Real.abs_sub_sin_le u
  have hden : 2 / Real.pi * u ^ 2 ≤ u * Real.sin u := by nlinarith
  have hquot : |u - Real.sin u| / (u * Real.sin u) ≤ (u ^ 3 / 6) / (2 / Real.pi * u ^ 2) :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hsimp : (u ^ 3 / 6) / (2 / Real.pi * u ^ 2) = Real.pi * u / 12 := by
    field_simp [hu₀.ne', Real.pi_ne_zero]; ring
  rw [hsimp] at hquot
  exact hquot.trans (by nlinarith [Real.pi_lt_four, Real.pi_pos])

private lemma circlePartialSum_eq_half_period_integral
    {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) {f : AddCircle T → E}
    (hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ f t) volume a b) (x : ℝ) :
    circlePartialSum N f (x : AddCircle T) =
      (1 / T : ℝ) • ∫ t in (0 : ℝ)..(T / 2),
        circleDirichletKernel N (t : AddCircle T) •
          (f ((x + t : ℝ) : AddCircle T) + f ((x - t : ℝ) : AddCircle T)) := by
  set F : ℝ → E := fun t ↦ f (t : AddCircle T)
  have hterm (k : ℤ) :
      fourier k (x : AddCircle T) • fourierCoeff f k =
        (1 / T : ℝ) • ∫ u in (x - T / 2)..(x + T / 2),
          fourier k ((x - u : ℝ) : AddCircle T) • F u := by
    rw [fourierCoeff_eq_intervalIntegral f k (x - T / 2),
      show x - T / 2 + T = x + T / 2 by ring, smul_comm,
      ← intervalIntegral.integral_smul]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦ ?_)
    have hfk : fourier k (x : AddCircle T) * fourier (-k) (u : AddCircle T) =
        fourier k ((x - u : ℝ) : AddCircle T) := by
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [smul_smul, hfk]
  rw [circlePartialSum_apply]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  have hint_k (k : ℤ) : IntervalIntegrable
      (fun u : ℝ ↦ fourier k ((x - u : ℝ) : AddCircle T) • F u)
      volume (x - T / 2) (x + T / 2) :=
    (hint _ _).continuousOn_smul
      ((fourier k).continuous.comp ((AddCircle.continuous_mk' T).comp (by fun_prop))).continuousOn
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k]
  have hsum_eq : (fun u : ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier k ((x - u : ℝ) : AddCircle T) • F u) =
      fun u : ℝ ↦ circleDirichletKernel N ((x - u : ℝ) : AddCircle T) • F u := by
    ext u; rw [circleDirichletKernel_def]; simp [Finset.sum_smul]
  rw [hsum_eq]
  have hint_D (a b : ℝ) : IntervalIntegrable
      (fun u : ℝ ↦ circleDirichletKernel N ((x - u : ℝ) : AddCircle T) • F u) volume a b :=
    (hint a b).continuousOn_smul
      ((continuous_circleDirichletKernel N).comp
        ((AddCircle.continuous_mk' T).comp (by fun_prop))).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_D (x - T / 2) x)
    (hint_D x (x + T / 2))]
  have hleft : (∫ u in (x - T / 2)..x,
        circleDirichletKernel N ((x - u : ℝ) : AddCircle T) • F u) =
      ∫ t in (0 : ℝ)..(T / 2), circleDirichletKernel N (t : AddCircle T) • F (x - t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) • F (x - t)) x
      (a := x - T / 2) (b := x)
    simpa [sub_sub_cancel] using hcomp
  have hright' : (∫ t in (0 : ℝ)..(T / 2),
        circleDirichletKernel N ((-t : ℝ) : AddCircle T) • F (x + t)) =
      ∫ t in (0 : ℝ)..(T / 2), circleDirichletKernel N (t : AddCircle T) • F (x + t) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      rw [coe_neg, circleDirichletKernel_neg])
  have hright_full : (∫ u in x..(x + T / 2),
        circleDirichletKernel N ((x - u : ℝ) : AddCircle T) • F u) =
      ∫ t in (0 : ℝ)..(T / 2), circleDirichletKernel N (t : AddCircle T) • F (x + t) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ ↦ circleDirichletKernel N ((-t : ℝ) : AddCircle T) • F (x + t)) x
      (a := x) (b := x + T / 2)
    simp only [sub_self, add_sub_cancel_left] at hcomp
    rw [← hright', ← hcomp]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦ ?_)
    rw [show -(u - x) = x - u by ring, show x + (u - x) = u by ring]
  rw [hleft, hright_full]
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) • F (x - t)) volume 0 (T / 2) := by
    have hc : IntervalIntegrable (fun t : ℝ ↦ F (x - t)) volume 0 (T / 2) := by
      simpa [sub_sub_cancel] using ((hint (x - T / 2) x).comp_sub_left x).symm
    exact hc.continuousOn_smul
      ((continuous_circleDirichletKernel N).comp (AddCircle.continuous_mk' T)).continuousOn
  have hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) • F (x + t)) volume 0 (T / 2) := by
    have hc : IntervalIntegrable (fun t : ℝ ↦ F (x + t)) volume 0 (T / 2) := by
      simpa [add_comm x] using (hint x (x + T / 2)).comp_add_right x
    exact hc.continuousOn_smul
      ((continuous_circleDirichletKernel N).comp (AddCircle.continuous_mk' T)).continuousOn
  rw [← intervalIntegral.integral_add hint₁ hint₂]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
  rw [← smul_add, add_comm (F (x - t))]

private lemma half_period_integral_circleDirichletKernel_smul
    {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (N : ℕ) (v : E) :
    (1 / T : ℝ) • ∫ t in (0 : ℝ)..(T / 2), circleDirichletKernel N (t : AddCircle T) • v =
      (2 : ℂ)⁻¹ • v := by
  have hconst := circlePartialSum_eq_half_period_integral (T := T) N
    (f := fun _ : AddCircle T ↦ (1 : ℂ)) (fun _ _ ↦ intervalIntegrable_const) 0
  have hlhs : circlePartialSum N (fun _ : AddCircle T ↦ (1 : ℂ)) ((0 : ℝ) : AddCircle T) = 1 := by
    rw [circlePartialSum_apply]
    have hf0 : (fun _ : AddCircle T ↦ (1 : ℂ)) = ⇑(fourier (T := T) 0) := by ext y; simp
    rw [hf0]
    simp_rw [fourierCoeff_fourier, Pi.single_apply]
    rw [Finset.sum_eq_single (0 : ℤ) (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  rw [hlhs] at hconst
  simp only [smul_eq_mul, one_add_one_eq_two, Complex.real_smul] at hconst
  rw [intervalIntegral.integral_mul_const] at hconst
  have hscalar : ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..(T / 2),
      circleDirichletKernel N (t : AddCircle T) = (2 : ℂ)⁻¹ := by
    have h2 : (((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..(T / 2),
        circleDirichletKernel N (t : AddCircle T)) * 2 = 1 := by
      rw [mul_assoc]; exact hconst.symm
    exact (eq_div_of_mul_eq two_ne_zero h2).trans (one_div (2 : ℂ))
  rw [intervalIntegral.integral_smul_const, ← Complex.coe_smul, smul_smul, hscalar]

/-- **Dirichlet–Jordan Pointwise Fourier Convergence Theorem on `AddCircle T`**: for any `T > 0`,
complex Banach space `E`, and `f : AddCircle T → E` whose lift `t ↦ f t` has bounded Jordan
variation on `[0, T]`, at every `x : ℝ` the symmetric Fourier partial sums
`circlePartialSum N f (x : AddCircle T)` converge as `N → ∞` to the midpoint average
`(2 : ℂ)⁻¹ • (Function.leftLim (fun t : ℝ ↦ f t) x + Function.rightLim (fun t : ℝ ↦ f t) x)`. -/
theorem tendsto_circlePartialSum_of_bv
    {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : AddCircle T → E}
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f t) (Set.Icc 0 T)) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ circlePartialSum N f (x : AddCircle T)) atTop
      (𝓝 ((2 : ℂ)⁻¹ • (Function.leftLim (fun t : ℝ ↦ f t) x +
        Function.rightLim (fun t : ℝ ↦ f t) x))) := by
  have hT_pos : 0 < T := hT.out
  set F : ℝ → E := fun t ↦ f (t : AddCircle T)
  have hper : Function.Periodic F T := fun t ↦ by simp [F]
  have hbv_all (a b : ℝ) : BoundedVariationOn F (Set.Icc a b) :=
    boundedVariationOn_Icc_of_periodic hT_pos hper hbv a b
  have hint_all (a b : ℝ) : IntervalIntegrable F volume a b :=
    (hbv_all (min a b) (max a b)).intervalIntegrable subset_rfl
  have hleft : Tendsto F (𝓝[<] x) (𝓝 (Function.leftLim F x)) :=
    tendsto_leftLim_of_periodic_of_boundedVariationOn hT_pos hper hbv x
  have hright : Tendsto F (𝓝[>] x) (𝓝 (Function.rightLim F x)) :=
    tendsto_rightLim_of_periodic_of_boundedVariationOn hT_pos hper hbv x
  set g : ℝ → E := fun t ↦
    (F (x + t) - Function.rightLim F x) + (F (x - t) - Function.leftLim F x)
  have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hadd_r : Tendsto (fun t : ℝ ↦ x + t) (𝓝[>] 0) (𝓝[>] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const.add continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp),
          by filter_upwards [self_mem_nhdsWithin] with t ht
             exact lt_add_of_pos_right x (show 0 < t from ht)⟩
    have hsub_l : Tendsto (fun t : ℝ ↦ x - t) (𝓝[>] 0) (𝓝[<] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp),
          by filter_upwards [self_mem_nhdsWithin] with t ht
             exact sub_lt_self x (show 0 < t from ht)⟩
    have hadd := ((hright.comp hadd_r).sub_const (Function.rightLim F x)).add
      ((hleft.comp hsub_l).sub_const (Function.leftLim F x))
    simpa [g] using hadd
  have hbv_g : BoundedVariationOn g (Set.Icc 0 (T / 2)) := by
    have hmaps₁ : MapsTo (fun t : ℝ ↦ x + t) (Set.Icc 0 (T / 2)) (Set.Icc x (x + T / 2)) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmaps₂ : MapsTo (fun t : ℝ ↦ x - t) (Set.Icc 0 (T / 2)) (Set.Icc (x - T / 2) x) :=
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h₁ : BoundedVariationOn (fun t : ℝ ↦ F (x + t)) (Set.Icc 0 (T / 2)) :=
      ((eVariationOn.comp_le_of_monotoneOn F (fun t ↦ x + t)
        (fun _ _ _ _ h ↦ add_le_add_right h x) hmaps₁).trans_lt
          (hbv_all x (x + T / 2)).lt_top).ne
    have h₂ : BoundedVariationOn (fun t : ℝ ↦ F (x - t)) (Set.Icc 0 (T / 2)) :=
      ((eVariationOn.comp_le_of_antitoneOn F (fun t ↦ x - t)
        (fun _ _ _ _ h ↦ sub_le_sub_left h x) hmaps₂).trans_lt
          (hbv_all (x - T / 2) x).lt_top).ne
    have hconst {v : E} : BoundedVariationOn (fun _ : ℝ ↦ v) (Set.Icc 0 (T / 2)) := by
      rw [BoundedVariationOn, eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦
        h1.symm.trans h2)]
      simp
    exact (h₁.sub hconst).add (h₂.sub hconst)
  set g₀ : ℝ → E := Function.update g 0 0
  have hbv_g₀ : BoundedVariationOn g₀ (Set.Icc 0 (T / 2)) := boundedVariationOn_update hbv_g 0 0
  have hc_g₀ : ContinuousWithinAt g₀ (Set.Icc 0 (T / 2) ∩ Set.Ici 0) 0 := by
    refine ContinuousWithinAt.mono ?_ Set.inter_subset_right
    rw [ContinuousWithinAt, show Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} by
      ext t; simp [le_iff_lt_or_eq, eq_comm], nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
    have h0 : g₀ 0 = 0 := by simp [g₀]
    rw [h0]
    refine ⟨hg_tendsto.congr' ?_, tendsto_pure_left.mpr fun s hs ↦ mem_of_mem_nhds (h0 ▸ hs)⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [g₀, Function.update_of_ne ht.ne']
  have hvar_zero := hbv_g₀.tendsto_eVariationOn_Icc_zero_right hc_g₀
  have hdiff_eq (N : ℕ) :
      circlePartialSum N f (x : AddCircle T) -
          (2 : ℂ)⁻¹ • (Function.leftLim F x + Function.rightLim F x) =
        (1 / T : ℝ) • ∫ t in (0 : ℝ)..(T / 2),
          circleDirichletKernel N (t : AddCircle T) • g t := by
    rw [circlePartialSum_eq_half_period_integral N hint_all x,
      ← half_period_integral_circleDirichletKernel_smul (T := T) N
        (Function.leftLim F x + Function.rightLim F x), ← smul_sub]
    congr 1
    have hint_g : IntervalIntegrable g volume 0 (T / 2) :=
      hbv_g.intervalIntegrable (by rw [Set.uIcc_of_le (by positivity)])
    have hint₁ : IntervalIntegrable
        (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) • (F (x + t) + F (x - t)))
        volume 0 (T / 2) := by
      have hsum :
          (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) • (F (x + t) + F (x - t))) =
            fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) •
              (g t + (Function.leftLim F x + Function.rightLim F x)) := by
        ext t; congr 1; simp only [g]; abel
      rw [hsum]
      exact (hint_g.add intervalIntegrable_const).continuousOn_smul
        ((continuous_circleDirichletKernel N).comp (AddCircle.continuous_mk' T)).continuousOn
    have hint₂ : IntervalIntegrable
        (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) •
          (Function.leftLim F x + Function.rightLim F x)) volume 0 (T / 2) :=
      intervalIntegrable_const.continuousOn_smul
        ((continuous_circleDirichletKernel N).comp (AddCircle.continuous_mk' T)).continuousOn
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    rw [← smul_sub]; congr 1; simp only [g]; abel
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  simp_rw [dist_zero_right, hdiff_eq]
  have hT_half_pos : 0 < T / 2 := half_pos hT_pos
  set η_var : ℝ := min (ε / 16) 1
  have hη_var_pos : 0 < η_var := lt_min (by positivity) zero_lt_one
  obtain ⟨r₁, hr₁_pos, hr₁_var⟩ := Metric.mem_nhdsWithin_iff.mp
    (hvar_zero.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη_var_pos)))
  obtain ⟨r₂, hr₂_pos, hr₂_g⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hg_tendsto).eventually (Iio_mem_nhds zero_lt_one))
  set δ : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min (T / 4) (T * ε / 6))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos))
    (lt_min (by positivity) (by positivity))
  have hδ_lt_r₁ : δ < r₁ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
  have hδ_lt_r₂ : δ < r₂ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))
  have hδ_le_T4 : δ ≤ T / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_T2 : δ ≤ T / 2 := by linarith
  have hδ_le_eps : δ ≤ T * ε / 6 := (min_le_right _ _).trans (min_le_right _ _)
  have hvar_δ_lt : (eVariationOn g₀ (Set.Icc 0 δ)).toReal < ε / 16 := by
    have hlt : eVariationOn g₀ (Set.Icc 0 (T / 2) ∩ Set.Icc 0 δ) < ENNReal.ofReal η_var :=
      hr₁_var ⟨by simpa [abs_of_pos hδ_pos] using hδ_lt_r₁, hδ_pos.le, hδ_le_T2⟩
    rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hδ_le_T2)] at hlt
    exact (ENNReal.toReal_lt_of_lt_ofReal hlt).trans_le (min_le_left _ _)
  have hg_norm_le (t : ℝ) (ht : t ∈ Set.Ioc 0 δ) : ‖g t‖ ≤ 1 :=
    (hr₂_g ⟨by simpa [abs_of_pos ht.1] using ht.2.trans_lt hδ_lt_r₂, ht.1⟩).le
  set α : ℝ → ℝ := fun t ↦ (Real.sin (Real.pi * t / T))⁻¹
  have hα_anti : AntitoneOn α (Set.Icc δ (T / 2)) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only [α]
    have hu₁_pos : 0 < Real.pi * t₁ / T :=
      div_pos (mul_pos Real.pi_pos (hδ_pos.trans_le ht₁.1)) hT_pos
    have hu₂_le : Real.pi * t₂ / T ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hT_pos]; linarith [mul_le_mul_of_nonneg_left ht₂.2 Real.pi_pos.le]
    have hsin₁_pos : 0 < Real.sin (Real.pi * t₁ / T) :=
      Real.sin_pos_of_pos_of_lt_pi hu₁_pos
        (by linarith [Real.pi_pos, show Real.pi * t₁ / T ≤ Real.pi * t₂ / T by gcongr])
    exact inv_anti₀ hsin₁_pos
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu₂_le (by gcongr))
  have hbv_α : BoundedVariationOn α (Set.Icc δ (T / 2)) := by
    have hle := hα_anti.neg.eVariationOn_eq
      (left_mem_Icc.mpr hδ_le_T2) (right_mem_Icc.mpr hδ_le_T2)
    rw [Set.inter_self] at hle
    change eVariationOn (-α) (Set.Icc δ (T / 2)) = _ at hle
    rw [eVariationOn.neg] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle.le
  have hbv_αg : BoundedVariationOn (fun t ↦ α t • g t) (Set.Icc δ (T / 2)) :=
    boundedVariationOn_smul_Icc hδ_le_T2 hbv_α (hbv_g.mono (Set.Icc_subset_Icc_left hδ_pos.le))
  set ω : ℕ → ℝ := fun N ↦ (2 * (N : ℝ) + 1) * Real.pi / T
  have hω_atTop : Tendsto ω atTop atTop :=
    (((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      ).atTop_mul_const Real.pi_pos).atTop_div_const hT_pos
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ ‖∫ t in δ..(T / 2), Real.sin (ω N * t) • (α t • g t)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((MeasureTheory.tendsto_integral_sin_mul_smul_of_boundedVariationOn hδ_le_T2 hbv_αg).comp
        hω_atTop)
  filter_upwards [htail_tendsto.eventually (Iio_mem_nhds (show 0 < T * ε / 3 by positivity))]
    with N hN_tail
  have hωN_nonneg : 0 ≤ ω N := by dsimp [ω]; positivity
  have hint_Dg (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T / 2) (hab : a ≤ b) :
      IntervalIntegrable (fun t : ℝ ↦ circleDirichletKernel N (t : AddCircle T) • g t)
        volume a b :=
    (hbv_g.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)
      ).continuousOn_smul
      ((continuous_circleDirichletKernel N).comp (AddCircle.continuous_mk' T)).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_Dg 0 δ le_rfl hδ_le_T2 hδ_pos.le) (hint_Dg δ (T / 2) hδ_pos.le le_rfl hδ_le_T2)]
  have htail_eq :
      (∫ t in δ..(T / 2), circleDirichletKernel N (t : AddCircle T) • g t) =
        ∫ t in δ..(T / 2), Real.sin (ω N * t) • (α t • g t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hδ_le_T2] at ht
    have hsin_pos : 0 < Real.sin (Real.pi * t / T) := by
      refine Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos (hδ_pos.trans ht.1)) hT_pos) ?_
      have : Real.pi * t / T ≤ Real.pi / 2 := by
        rw [div_le_iff₀ hT_pos]; linarith [mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le]
      linarith [Real.pi_pos]
    rw [circleDirichletKernel_coe_of_sin_ne_zero N hsin_pos.ne', Complex.coe_smul,
      show (2 * (N : ℝ) + 1) * Real.pi * t / T = ω N * t by simp only [ω]; ring,
      div_eq_mul_inv, mul_smul]
  have hhead_bound :
      ‖∫ t in (0 : ℝ)..δ, circleDirichletKernel N (t : AddCircle T) • g t‖ ≤
        (T / Real.pi) * (4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal) + δ := by
    set main : ℝ → E := fun t ↦ ((T / Real.pi) * (Real.sin (ω N * t) / t)) • g t
    have hint_main : IntervalIntegrable main volume 0 δ := by
      have hae : (fun t ↦ ((T / Real.pi) * (ω N * Real.sinc (ω N * t))) • g t) =ᵐ[volume.restrict
          (Set.uIoc 0 δ)] main := by
        refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
        filter_upwards [MeasureTheory.ae_sin_mul_div_eq_mul_sinc (ω N)] with t ht _
        simp [main, ht]
      refine ((hbv_g.intervalIntegrable (by
        rw [Set.uIcc_of_le hδ_pos.le]; exact Set.Icc_subset_Icc_right hδ_le_T2)
        ).continuousOn_smul (by fun_prop)).congr_ae hae
    have hsplit_0δ :
        (∫ t in (0 : ℝ)..δ, circleDirichletKernel N (t : AddCircle T) • g t) =
          (∫ t in (0 : ℝ)..δ, main t) +
            ∫ t in (0 : ℝ)..δ, (circleDirichletKernel N (t : AddCircle T) • g t - main t) := by
      rw [← intervalIntegral.integral_add hint_main
        ((hint_Dg 0 δ le_rfl hδ_le_T2 hδ_pos.le).sub hint_main)]
      congr 1; ext t; abel
    rw [hsplit_0δ]
    have hmain_eq : (∫ t in (0 : ℝ)..δ, main t) =
        (T / Real.pi) • ∫ t in (0 : ℝ)..δ, (Real.sin (ω N * t) / t) • g₀ t := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ)ᶜᶜ = 0)] with t ht _
      simp [main, g₀, Function.update_of_ne ht, mul_smul]
    have hmain_le : ‖∫ t in (0 : ℝ)..δ, main t‖ ≤
        (T / Real.pi) * (4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal) := by
      rw [hmain_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb := MeasureTheory.norm_integral_sin_mul_div_smul_le_of_bv hδ_pos.le
        hωN_nonneg (hbv_g₀.mono (Set.Icc_subset_Icc_right hδ_le_T2))
      simpa [g₀] using hb
    have hrem_le :
        ‖∫ t in (0 : ℝ)..δ, (circleDirichletKernel N (t : AddCircle T) • g t - main t)‖ ≤ δ := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (f := fun t ↦ circleDirichletKernel N (t : AddCircle T) • g t - main t)
        (a := 0) (b := δ) fun t ht ↦ ?_
      · simpa [abs_of_pos hδ_pos] using hb
      · rw [Set.uIoc_of_le hδ_pos.le] at ht
        set u : ℝ := Real.pi * t / T
        have hu_pos : 0 < u := div_pos (mul_pos Real.pi_pos ht.1) hT_pos
        have hu_le : u ≤ Real.pi / 2 := by
          dsimp [u]; rw [div_le_iff₀ hT_pos]
          linarith [mul_le_mul_of_nonneg_left (ht.2.trans hδ_le_T2) Real.pi_pos.le]
        have hsin_pos : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
        rw [circleDirichletKernel_coe_of_sin_ne_zero N hsin_pos.ne', Complex.coe_smul]
        have hrew : (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T) / Real.sin u) • g t - main t =
            (Real.sin (ω N * t) * ((Real.sin u)⁻¹ - u⁻¹)) • g t := by
          have ht_ne : t ≠ 0 := ht.1.ne'
          have harg : (2 * (N : ℝ) + 1) * Real.pi * t / T = ω N * t := by simp only [ω]; ring
          have hu_inv : (T / Real.pi) * (Real.sin (ω N * t) / t) =
              Real.sin (ω N * t) * u⁻¹ := by
            dsimp [u]; field_simp [ht_ne, hT_pos.ne', Real.pi_ne_zero]
          dsimp only [main]
          rw [harg, hu_inv, div_eq_mul_inv, ← sub_smul, mul_sub]
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_mul]
        have h1 : |Real.sin (ω N * t)| * |(Real.sin u)⁻¹ - u⁻¹| ≤ 1 := by
          have hs := Real.abs_sin_le_one (ω N * t)
          have hi := abs_inv_sin_sub_inv_le_one hu_pos hu_le
          nlinarith [abs_nonneg (Real.sin (ω N * t)), abs_nonneg ((Real.sin u)⁻¹ - u⁻¹)]
        nlinarith [hg_norm_le t ht, norm_nonneg (g t)]
    exact (norm_add_le _ _).trans (add_le_add hmain_le hrem_le)
  rw [htail_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpi_gt_one : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hmain_eps :
      (1 / T) * ((T / Real.pi) * (4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal)) < ε / 4 := by
    rw [show (1 / T) * ((T / Real.pi) * (4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal)) =
      (4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal) / Real.pi by
        field_simp [hT_pos.ne', Real.pi_ne_zero]]
    have hle : (4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal) / Real.pi ≤
        4 * (eVariationOn g₀ (Set.Icc 0 δ)).toReal :=
      div_le_self (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hpi_gt_one.le
    linarith
  have hδ_div : (1 / T) * δ ≤ ε / 6 := by
    calc (1 / T) * δ = δ / T := by ring
      _ ≤ (T * ε / 6) / T := div_le_div_of_nonneg_right hδ_le_eps hT_pos.le
      _ = ε / 6 := by field_simp [hT_pos.ne']
  have htail_div : (1 / T) * ‖∫ t in δ..(T / 2), Real.sin (ω N * t) • (α t • g t)‖ < ε / 3 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_div_of_pos_right hN_tail hT_pos).trans_eq (by field_simp [hT_pos.ne'])
  have hsum_norm := (norm_add_le
    (∫ t in (0 : ℝ)..δ, circleDirichletKernel N (t : AddCircle T) • g t)
    (∫ t in δ..(T / 2), Real.sin (ω N * t) • (α t • g t))).trans
    (add_le_add hhead_bound le_rfl)
  have hm := mul_le_mul_of_nonneg_left hsum_norm (by positivity : (0 : ℝ) ≤ 1 / T)
  have hnorm_1T : ‖(1 / T : ℝ)‖ = 1 / T := Real.norm_of_nonneg (by positivity)
  rw [hnorm_1T]
  linarith

/-- **Dirichlet–Jordan Convergence at Continuity Points on `AddCircle T`**: if `t ↦ f t` has
bounded variation on `[0, T]` and is continuous at `x : ℝ`, then `circlePartialSum N f (x :
AddCircle T)` converges to `f (x : AddCircle T)` as `N → ∞`. -/
theorem tendsto_circlePartialSum_of_bv_of_continuousAt
    {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : AddCircle T → E}
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f t) (Set.Icc 0 T)) {x : ℝ}
    (hc : ContinuousAt (fun t : ℝ ↦ f t) x) :
    Tendsto (fun N : ℕ ↦ circlePartialSum N f (x : AddCircle T)) atTop
      (𝓝 (f (x : AddCircle T))) := by
  have hl : Function.leftLim (fun t : ℝ ↦ f t) x = f (x : AddCircle T) :=
    hc.continuousWithinAt.leftLim_eq
  have hr : Function.rightLim (fun t : ℝ ↦ f t) x = f (x : AddCircle T) :=
    hc.continuousWithinAt.rightLim_eq
  have hmid : (2 : ℂ)⁻¹ • (Function.leftLim (fun t : ℝ ↦ f t) x +
      Function.rightLim (fun t : ℝ ↦ f t) x) = f (x : AddCircle T) := by
    rw [hl, hr, ← two_smul ℂ, smul_smul]; norm_num
  exact hmid ▸ tendsto_circlePartialSum_of_bv hbv x

/-- **Dirichlet–Jordan Pointwise Convergence for `T`-Periodic Functions on `ℝ`**: for any
`hT : 0 < T`, complex Banach space `E`, and `T`-periodic function `f : ℝ → E` of bounded variation
on `[0, T]`, at every `x : ℝ` the symmetric Fourier partial sums converge to
`(2 : ℂ)⁻¹ • (Function.leftLim f x + Function.rightLim f x)`. -/
theorem tendsto_fourierPartialSum_periodic_of_boundedVariationOn
    {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℝ → E} (hper : Function.Periodic f T)
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier k (x : AddCircle T) • fourierCoeffOn hT f k)
      atTop (𝓝 ((2 : ℂ)⁻¹ • (Function.leftLim f x + Function.rightLim f x))) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  set g : AddCircle T → E := liftIco T 0 f
  have hg_coe : (fun t : ℝ ↦ g (t : AddCircle T)) = f := by
    ext t
    obtain ⟨b, hb_mem, hb_eq⟩ := eq_coe_Ico (p := T) (t : AddCircle T)
    have hdiff : ((b - t : ℝ) : AddCircle T) = 0 := by rw [coe_sub, hb_eq, sub_self]
    obtain ⟨m, hm⟩ := (coe_eq_zero_iff T).mp hdiff
    have hb_shift : b = t + m • T := eq_add_of_sub_eq' hm.symm
    have hb_mem' : b ∈ Set.Ico (0 : ℝ) (0 + T) := by rwa [zero_add]
    rw [← hb_eq]
    dsimp only [g]
    rw [liftIco_coe_apply hb_mem', hb_shift]
    exact hper.zsmul m t
  have hcoeff (k : ℤ) : fourierCoeff g k = fourierCoeffOn hT f k := by
    rw [fourierCoeff_eq_intervalIntegral g k 0, fourierCoeffOn_eq_integral, zero_add, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    rw [show g (t : AddCircle T) = f t from congr_fun hg_coe t]
  have hbv_g : BoundedVariationOn (fun t : ℝ ↦ g (t : AddCircle T)) (Set.Icc 0 T) :=
    hg_coe.symm ▸ hbv
  have hmain := tendsto_circlePartialSum_of_bv hbv_g x
  simpa only [circlePartialSum_apply, hcoeff, hg_coe] using hmain

/-- **Continuity-Point Specialization for `T`-Periodic Functions on `ℝ`**: if `f : ℝ → E` is
`T`-periodic (`0 < T`), has bounded variation on `[0, T]`, and is continuous at `x : ℝ`, then its
symmetric Fourier partial sums at `x` converge to `f x`. -/
theorem tendsto_fourierPartialSum_periodic_of_boundedVariationOn_of_continuousAt
    {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℝ → E} (hper : Function.Periodic f T)
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) {x : ℝ} (hc : ContinuousAt f x) :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier k (x : AddCircle T) • fourierCoeffOn hT f k)
      atTop (𝓝 (f x)) := by
  have hl : Function.leftLim f x = f x := hc.continuousWithinAt.leftLim_eq
  have hr : Function.rightLim f x = f x := hc.continuousWithinAt.rightLim_eq
  have hmid : (2 : ℂ)⁻¹ • (Function.leftLim f x + Function.rightLim f x) = f x := by
    rw [hl, hr, ← two_smul ℂ, smul_smul]; norm_num
  exact hmid ▸ tendsto_fourierPartialSum_periodic_of_boundedVariationOn hT hper hbv x

/-! ### 4. Step-Function Convergence Benchmarks (`AddCircle.halfPeriodStep`) -/

private lemma boundedVariationOn_liftIco_halfPeriodStep :
    BoundedVariationOn (fun t : ℝ ↦ liftIco (1 : ℝ) 0 halfPeriodStep (t : UnitAddCircle))
      (Set.Icc 0 1) := by
  have heq : Set.EqOn
      (fun t : ℝ ↦ liftIco (1 : ℝ) 0 halfPeriodStep (t : UnitAddCircle))
      (Function.update halfPeriodStep 1 1) (Set.Icc 0 1) := by
    intro t ht
    dsimp only
    rcases ht.2.eq_or_lt with rfl | ht1
    · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        have := coe_add_period (1 : ℝ) 0
        rw [zero_add] at this
        exact this
      rw [h10, liftIco_coe_apply (by simp), halfPeriodStep_of_le (by norm_num),
        Function.update_self]
    · rw [liftIco_coe_apply ⟨ht.1, by simp [ht1]⟩, Function.update_of_ne ht1.ne]
  rw [BoundedVariationOn, eVariationOn.eq_of_eqOn heq]
  exact boundedVariationOn_update boundedVariationOn_halfPeriodStep 1 1

/-- **Step-Function Benchmark on `(0, 1 / 2)`**: for every `x ∈ (0, 1 / 2)`, the symmetric Fourier
partial sums of `AddCircle.halfPeriodStep` converge to `1`. -/
theorem tendsto_fourierPartialSum_halfPeriodStep_of_mem_Ioo_left
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier k (x : UnitAddCircle) • fourierCoeffOn zero_lt_one halfPeriodStep k)
      atTop (𝓝 1) := by
  set s : UnitAddCircle → ℂ := liftIco (1 : ℝ) 0 halfPeriodStep
  have hcoeff (k : ℤ) : fourierCoeff s k = fourierCoeffOn zero_lt_one halfPeriodStep k := by
    simpa using fourierCoeff_liftIco_eq (T := 1) (a := 0) halfPeriodStep k
  have hev : (fun t : ℝ ↦ s (t : UnitAddCircle)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    dsimp only [s]
    rw [liftIco_coe_apply (p := (1 : ℝ)) (a := (0 : ℝ)) ⟨ht.1.le, by linarith [ht.2]⟩,
      halfPeriodStep_of_le ht.2.le]
  have hc : ContinuousAt (fun t : ℝ ↦ s (t : UnitAddCircle)) x :=
    continuousAt_const.congr hev.symm
  have hsx : s (x : UnitAddCircle) = 1 := hev.self_of_nhds
  have hmain :=
    tendsto_circlePartialSum_of_bv_of_continuousAt
      boundedVariationOn_liftIco_halfPeriodStep hc
  change Tendsto (fun N : ℕ ↦ circlePartialSum N s (x : UnitAddCircle)) atTop
    (𝓝 (s (x : UnitAddCircle))) at hmain
  rw [hsx] at hmain
  refine hmain.congr fun N ↦ ?_
  rw [circlePartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]

/-- **Step-Function Benchmark on `(1 / 2, 1)`**: for every `x ∈ (1 / 2, 1)`, the symmetric Fourier
partial sums of `AddCircle.halfPeriodStep` converge to `0`. -/
theorem tendsto_fourierPartialSum_halfPeriodStep_of_mem_Ioo_right
    {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier k (x : UnitAddCircle) • fourierCoeffOn zero_lt_one halfPeriodStep k)
      atTop (𝓝 0) := by
  set s : UnitAddCircle → ℂ := liftIco (1 : ℝ) 0 halfPeriodStep
  have hcoeff (k : ℤ) : fourierCoeff s k = fourierCoeffOn zero_lt_one halfPeriodStep k := by
    simpa using fourierCoeff_liftIco_eq (T := 1) (a := 0) halfPeriodStep k
  have hev : (fun t : ℝ ↦ s (t : UnitAddCircle)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    dsimp only [s]
    rw [liftIco_coe_apply (p := (1 : ℝ)) (a := (0 : ℝ)) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      halfPeriodStep_of_gt ht.1]
  have hc : ContinuousAt (fun t : ℝ ↦ s (t : UnitAddCircle)) x :=
    continuousAt_const.congr hev.symm
  have hsx : s (x : UnitAddCircle) = 0 := hev.self_of_nhds
  have hmain :=
    tendsto_circlePartialSum_of_bv_of_continuousAt
      boundedVariationOn_liftIco_halfPeriodStep hc
  change Tendsto (fun N : ℕ ↦ circlePartialSum N s (x : UnitAddCircle)) atTop
    (𝓝 (s (x : UnitAddCircle))) at hmain
  rw [hsx] at hmain
  refine hmain.congr fun N ↦ ?_
  rw [circlePartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]

/-- **Step-Function Midpoint Benchmark at the Jump Discontinuity `1 / 2`**: at `x = 1 / 2` (where
`halfPeriodStep (1 / 2) = 1`, left limit is `1`, and right limit is `0`), the symmetric Fourier
partial sums of `AddCircle.halfPeriodStep` converge to the midpoint value `1 / 2`. -/
theorem tendsto_fourierPartialSum_halfPeriodStep_half :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourier k ((1 / 2 : ℝ) : UnitAddCircle) •
          fourierCoeffOn zero_lt_one halfPeriodStep k)
      atTop (𝓝 (1 / 2 : ℂ)) := by
  set s : UnitAddCircle → ℂ := liftIco (1 : ℝ) 0 halfPeriodStep
  have hcoeff (k : ℤ) : fourierCoeff s k = fourierCoeffOn zero_lt_one halfPeriodStep k := by
    simpa using fourierCoeff_liftIco_eq (T := 1) (a := 0) halfPeriodStep k
  have hper : Function.Periodic (fun t : ℝ ↦ s (t : UnitAddCircle)) 1 :=
    fun t ↦ by simp
  have hl_tend := tendsto_leftLim_of_periodic_of_boundedVariationOn zero_lt_one hper
    boundedVariationOn_liftIco_halfPeriodStep (1 / 2)
  have hr_tend := tendsto_rightLim_of_periodic_of_boundedVariationOn zero_lt_one hper
    boundedVariationOn_liftIco_halfPeriodStep (1 / 2)
  have hl_one : Tendsto (fun t : ℝ ↦ s (t : UnitAddCircle)) (𝓝[<] (1 / 2)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    dsimp only [s]
    rw [liftIco_coe_apply (p := (1 : ℝ)) (a := (0 : ℝ)) ⟨ht.1.le, by linarith [ht.2]⟩,
      halfPeriodStep_of_le ht.2.le]
  have hr_zero : Tendsto (fun t : ℝ ↦ s (t : UnitAddCircle)) (𝓝[>] (1 / 2)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    dsimp only [s]
    rw [liftIco_coe_apply (p := (1 : ℝ)) (a := (0 : ℝ))
        ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      halfPeriodStep_of_gt ht.1]
  have hl_eq : Function.leftLim (fun t : ℝ ↦ s (t : UnitAddCircle)) (1 / 2) = 1 :=
    tendsto_nhds_unique hl_tend hl_one
  have hr_eq : Function.rightLim (fun t : ℝ ↦ s (t : UnitAddCircle)) (1 / 2) = 0 :=
    tendsto_nhds_unique hr_tend hr_zero
  have hmid : (2 : ℂ)⁻¹ • (Function.leftLim (fun t : ℝ ↦ s (t : UnitAddCircle)) (1 / 2) +
      Function.rightLim (fun t : ℝ ↦ s (t : UnitAddCircle)) (1 / 2)) = (1 / 2 : ℂ) := by
    rw [hl_eq, hr_eq]; norm_num
  have hmain := tendsto_circlePartialSum_of_bv
    boundedVariationOn_liftIco_halfPeriodStep (1 / 2)
  change Tendsto (fun N : ℕ ↦ circlePartialSum N s ((1 / 2 : ℝ) : UnitAddCircle)) atTop
    (𝓝 ((2 : ℂ)⁻¹ • (Function.leftLim (fun t : ℝ ↦ s (t : UnitAddCircle)) (1 / 2) +
      Function.rightLim (fun t : ℝ ↦ s (t : UnitAddCircle)) (1 / 2)))) at hmain
  rw [hmid] at hmain
  refine hmain.congr fun N ↦ ?_
  rw [circlePartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]

end AddCircle

end
