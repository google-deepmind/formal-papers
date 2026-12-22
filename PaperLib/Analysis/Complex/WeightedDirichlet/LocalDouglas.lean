/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedDirichlet.ApproachRegion
public import PaperLib.Analysis.Complex.WeightedDirichlet.Spaces

/-!
# The Higher-Order Local Douglas Formula

Formalizes both directions of the Higher-Order Local Douglas Formula
 on `Metric.ball (0: ℂ) 1`, including the local
Douglas isometry for `eWeightedDirichletIntegral` and `weightedDirichletIntegral`, finiteness
characterization, oricyclic boundary convergence, uniqueness, the canonical space-level quotient
map `Complex.localDouglasQuotientSpace`, and Taylor coefficient recurrences.

## Main declarations

* `Complex.eWeightedDirichletIntegral_dirac_eq_of_factorization`,
  `Complex.eWeightedDirichletIntegral_dirac_ne_top_of_factorization`,
  `Complex.weightedDirichletIntegral_dirac_eq_of_factorization`,
  `Complex.localDouglasLimit_eq_of_unitCircleMeasure_factorization`,
  `Complex.eqOn_localDouglasQuotient_of_factorization`,
  `Complex.eqOn_of_unitCircleMeasure_factorization_eq`: backward Local Douglas isometry,
  boundary limit, and uniqueness from a `unitCircleMeasure` factorization.
* `Complex.eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top`,
  `Complex.eWeightedDirichletIntegral_dirac_eq_localDouglasQuotient`,
  `Complex.weightedDirichletIntegral_dirac_eq_localDouglasQuotient`,
  `Complex.tendsto_oricyclicRegion_localDouglasLimit_of_dirac`,
  `Complex.eWeightedDirichletIntegral_dirac_ne_top_iff`: forward Local Douglas theorem and
  equivalence.
* `Complex.localDouglasQuotientSpace`, `Complex.localDouglasQuotientSpace_def`,
  `Complex.weightedDirichletIntegral_dirac_eq_localDouglasQuotientSpace`: canonical quotient map
  from `WeightedDirichletSpace (Measure.dirac ζ) m` to
  `WeightedDirichletSpace unitCircleMeasure (m - 1)`.
* `Complex.diskTaylorCoeff_zero_localDouglasQuotient`,
  `Complex.diskTaylorCoeff_succ_localDouglasQuotient`,
  `Complex.diskTaylorCoeff_localDouglasQuotient_lt_of_vanish`: Taylor coefficient recurrences
  for `Complex.localDouglasQuotient`.

## References

* Li He, Yuanhao Yan, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*,
  arXiv:2510.26133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Combinatorial, Series, and Telescoping Helpers -/

section Helpers

private lemma sub_ne_zero_of_ball_sphere {ζ z : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : z - ζ ≠ 0 := fun h0 ↦ by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  rw [sub_eq_zero.mp h0] at hz1; linarith

private lemma one_sub_ne_zero_of_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  rw [← neg_sub z 1, neg_ne_zero]
  exact sub_ne_zero_of_ball_sphere (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hz

private lemma measurable_ball_indicator_of_continuousOn {φ : ℂ → ℝ≥0∞}
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) : Measurable ((ball (0 : ℂ) 1).indicator φ) := by
  refine measurable_of_restrict_of_restrict_compl
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet ?_ ?_
  · rw [show (ball (0 : ℂ) 1).domRestrict ((ball (0 : ℂ) 1).indicator φ) =
        (ball (0 : ℂ) 1).domRestrict φ by ext z; exact indicator_of_mem z.property _]
    exact (continuousOn_iff_continuous_domRestrict.mp hφ).measurable
  · rw [show (ball (0 : ℂ) 1)ᶜ.domRestrict ((ball (0 : ℂ) 1).indicator φ) = fun _ ↦ 0 by
        ext z; exact indicator_of_notMem z.property _]
    exact measurable_const

private lemma measurable_ennreal_poissonKernel_left (ζ : ℂ) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal (_root_.poissonKernel 0 z ζ)) := by
  refine Measurable.ennreal_ofReal ?_; simp_rw [_root_.poissonKernel_def, sub_zero]
  exact (measurable_const.sub (continuous_norm.measurable.pow_const 2)).div
    ((continuous_const.sub continuous_id).norm.measurable.pow_const 2)

private lemma choose_mul_eq_succ_mul {m n : ℕ} (hm : 1 ≤ m) :
    Nat.choose (n + m) m * m = Nat.choose (n + m) (m - 1) * (n + 1) := by
  have h := Nat.choose_succ_right_eq (n + m) (m - 1)
  rw [Nat.sub_add_cancel hm, show n + m - (m - 1) = n + 1 by omega] at h; exact h

private lemma choose_succ_mul_eq_add_mul {m n : ℕ} (hm : 1 ≤ m) :
    Nat.choose (n + m + 1) m * m = (n + m + 1) * Nat.choose (n + m) (m - 1) := by
  have hmf : m.factorial = m * (m - 1).factorial := by
    cases m with | zero => omega | succ p => simp [Nat.factorial_succ]
  refine Nat.mul_right_cancel (mul_pos (Nat.factorial_pos (m - 1)) (Nat.factorial_pos (n + 1))) ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + m + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m - 1 ≤ n + m)
  rw [show n + m + 1 - m = n + 1 by omega] at h1
  rw [show n + m - (m - 1) = n + 1 by omega] at h2
  calc Nat.choose (n + m + 1) m * m * ((m - 1).factorial * (n + 1).factorial)
      = Nat.choose (n + m + 1) m * m.factorial * (n + 1).factorial := by rw [hmf]; ring
    _ = (n + m + 1) * (n + m).factorial := (Nat.factorial_succ (n + m)).symm ▸ h1
    _ = (n + m + 1) * Nat.choose (n + m) (m - 1) * ((m - 1).factorial * (n + 1).factorial) := by
        rw [← h2]; ring

private lemma choose_eq_factorial_div (k m : ℕ) (hmk : m ≤ k) :
    (Nat.choose k m : ℝ) = (k.factorial : ℝ) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) := by
  have hN : (k.factorial : ℝ) =
      (Nat.choose k m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmk).symm
  rw [hN]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))]

private lemma choose_add_eq_factorial_div (n m : ℕ) :
    (Nat.choose (n + m) m : ℝ) =
      ((n + m).factorial : ℝ) / ((m.factorial : ℝ) * (n.factorial : ℝ)) := by
  rw [choose_eq_factorial_div (n + m) m (Nat.le_add_left m n), Nat.add_sub_cancel]

private lemma sum_range_choose_add {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + (m - 1)) (m - 1) : ℝ) =
      (Nat.choose (n + m) m : ℝ) := by
  induction n with
  | zero => simp [Nat.choose_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + (m - 1) = n + m by omega]
    have hpas := Nat.choose_succ_succ (n + m) (m - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hm] at hpas
    exact_mod_cast (show Nat.choose (n + m) m + Nat.choose (n + m) (m - 1) =
      Nat.choose (n + 1 + m) m by rw [show n + 1 + m = n + m + 1 by omega, hpas, add_comm])

private lemma nat_add_le_choose_add {m n : ℕ} (hm : 1 ≤ m) : n + 1 ≤ Nat.choose (n + m) m := by
  have hle : ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) ≤
      ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + (m - 1)) (m - 1) : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ by exact_mod_cast Nat.choose_pos (Nat.le_add_left (m - 1) j)
  rw [sum_range_choose_add hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
  exact_mod_cast hle

private def douglasTerm (m : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) / ((n + m + 1).factorial : ℝ)) *
    ‖∑ j ∈ Finset.range (n + 1), (Nat.choose (j + m) m : ℂ) * a (j + m)‖ ^ 2

private lemma douglasTerm_nonneg (m : ℕ) (a : ℕ → ℂ) (n : ℕ) : 0 ≤ douglasTerm m a n := by
  dsimp [douglasTerm]; positivity

private lemma eWeightedDirichletIntegral_dirac_one_eq_tsum {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral (Measure.dirac 1) m f =
      ∑' n : ℕ, ENNReal.ofReal (douglasTerm m (diskTaylorCoeff f) n) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_fact : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    cases m with | zero => omega | succ p => simp [Nat.factorial_succ]
  let h : ℂ → ℂ := fun z ↦ iteratedDeriv m f z / (z - 1)
  have hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (differentiableOn_iteratedDeriv hf m).div (differentiableOn_id.sub (differentiableOn_const 1))
      fun z hz ↦ sub_ne_zero_of_ball_sphere (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hz
  have hrel : ∀ z ∈ ball (0 : ℂ) 1, (z - 1) * h z = iteratedDeriv m f z := fun z hz ↦
    mul_div_cancel₀ _ (sub_ne_zero_of_ball_sphere (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hz)
  have hcoeff_sq : ∀ n : ℕ, ‖diskTaylorCoeff h n‖ ^ 2 = (m.factorial : ℝ) ^ 2 *
      ‖∑ j ∈ Finset.range (n + 1),
        (Nat.choose (j + m) m : ℂ) * diskTaylorCoeff f (j + m)‖ ^ 2 := fun n ↦ by
    have hd := diskTaylorCoeff_div_sub_one hh hrel n
    simp_rw [diskTaylorCoeff_iteratedDeriv] at hd
    rw [hd, show (- ∑ j ∈ Finset.range (n + 1), (m.factorial : ℂ) *
        (Nat.choose (j + m) m : ℂ) * diskTaylorCoeff f (j + m)) =
        -(m.factorial : ℂ) * ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (j + m) m : ℂ) * diskTaylorCoeff f (j + m) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_mul, norm_neg, Complex.norm_natCast, mul_pow]
  let Ψ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖h w‖ ^ 2))
  let Φ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2))
  have hΨ_meas : Measurable Ψ := measurable_ball_indicator_of_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn (hh.continuousOn.norm.pow 2))
  have hΦ_meas : Measurable Φ := measurable_ball_indicator_of_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((differentiableOn_iteratedDeriv hf m).continuousOn.norm.pow 2))
  have hkern : ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z 1) * Φ z
        ∂weightedDiskAreaMeasure ((m : ℝ) - 1) =
      ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ) := by
    have h1m : Fact ((-1 : ℝ) < (m : ℝ) - 1) :=
      ⟨by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]⟩
    have hm_fact_inst : Fact ((-1 : ℝ) < (m : ℝ)) :=
      ⟨by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]⟩
    have h_ae_m : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ) =
        ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure (m : ℝ) :=
      lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure (m : ℝ)).mono fun _ hz ↦ by
        simp [Ψ, hz])
    have hw1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ ((m : ℝ) - 1))) := by
      fun_prop
    have hw2 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (m : ℝ))) := by fun_prop
    have hl1 : ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z 1) * Φ z
          ∂weightedDiskAreaMeasure ((m : ℝ) - 1) =
        ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ ((m : ℝ) - 1)) *
          (ENNReal.ofReal (_root_.poissonKernel 0 z 1) * Φ z) ∂diskAreaMeasure := by
      rw [weightedDiskAreaMeasure_def]
      exact lintegral_withDensity_eq_lintegral_mul _ hw1
        ((measurable_ennreal_poissonKernel_left 1).mul hΦ_meas)
    have hl2 : ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure (m : ℝ) =
        ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (m : ℝ)) * Ψ z ∂diskAreaMeasure := by
      rw [weightedDiskAreaMeasure_def]
      exact lintegral_withDensity_eq_lintegral_mul _ hw2 hΨ_meas
    rw [h_ae_m, hl1, hl2]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hkern_nn : 0 ≤ _root_.poissonKernel 0 z 1 := by
      rw [_root_.poissonKernel_def, sub_zero, sub_zero, norm_one, one_pow]
      exact div_nonneg hpos.le (sq_nonneg _)
    have hrpow : (1 - ‖z‖ ^ 2) ^ (m : ℝ) = (1 - ‖z‖ ^ 2) ^ ((m : ℝ) - 1) * (1 - ‖z‖ ^ 2) := by
      calc (1 - ‖z‖ ^ 2) ^ (m : ℝ) = (1 - ‖z‖ ^ 2) ^ (((m : ℝ) - 1) + 1) := by ring_nf
        _ = (1 - ‖z‖ ^ 2) ^ ((m : ℝ) - 1) * (1 - ‖z‖ ^ 2) := by
            rw [Real.rpow_add hpos, Real.rpow_one]
    simp only [Φ, Ψ, indicator_of_mem hz]
    rw [hrpow, ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), mul_assoc]
    congr 1; rw [← ENNReal.ofReal_mul hkern_nn, ← ENNReal.ofReal_mul hpos.le]
    congr 1; rw [_root_.poissonKernel_def, sub_zero, sub_zero, norm_one, one_pow, norm_sub_rev]
    simp only [h, norm_div, div_pow]; ring
  rw [eWeightedDirichletIntegral_dirac_kernel_eq hm hf (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1),
    hkern, lintegral_norm_sq_weightedDiskAreaMeasure_eq_tsum m hh, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hcoeff_sq n, ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [douglasTerm]
  rw [hm_fact]; field_simp [hm_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))]

private def douglasPartialSum (m : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * c (j + (m - 1))

private lemma douglasPartialSum_zero (m : ℕ) (c : ℕ → ℂ) :
    douglasPartialSum m c 0 = c (m - 1) := by simp [douglasPartialSum]

private lemma douglasPartialSum_succ {m : ℕ} (hm : 1 ≤ m) (c : ℕ → ℂ) (n : ℕ) :
    douglasPartialSum m c (n + 1) =
      douglasPartialSum m c n + (Nat.choose (n + m) (m - 1) : ℂ) * c (n + m) := by
  rw [douglasPartialSum, Finset.sum_range_succ, ← douglasPartialSum,
    show n + 1 + (m - 1) = n + m by omega]

private lemma choose_add_div_eq_complex {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (Nat.choose (n + m) m : ℂ) =
      ((n + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (Nat.choose (n + m) m : ℂ) * (m : ℂ) =
      (Nat.choose (n + m) (m - 1) : ℂ) * (n + 1 : ℂ) := by
    exact_mod_cast choose_mul_eq_succ_mul (n := n) hm
  calc (Nat.choose (n + m) m : ℂ)
      = ((Nat.choose (n + m) m : ℂ) * (m : ℂ)) / (m : ℂ) := by field_simp [hm0]
    _ = ((n + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) := by rw [h1]; ring

private lemma choose_add_succ_div_eq_complex {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (Nat.choose (n + 1 + m) m : ℂ) =
      ((n + m + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (Nat.choose (n + 1 + m) m : ℂ) * (m : ℂ) =
      (n + m + 1 : ℂ) * (Nat.choose (n + m) (m - 1) : ℂ) := by
    norm_cast; rw [show n + 1 + m = n + m + 1 by omega]; exact choose_succ_mul_eq_add_mul hm
  calc (Nat.choose (n + 1 + m) m : ℂ)
      = ((Nat.choose (n + 1 + m) m : ℂ) * (m : ℂ)) / (m : ℂ) := by field_simp [hm0]
    _ = ((n + m + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) := by rw [h1]; ring

private lemma sum_range_choose_mul_diff {m : ℕ} (hm : 1 ≤ m) (a c : ℕ → ℂ)
    (hc : ∀ k : ℕ, c k - c (k + 1) = a (k + 1)) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + m) m : ℂ) * a (j + m) =
      douglasPartialSum m c n -
        ((n + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) * c (n + m) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction n with
  | zero =>
    rw [Finset.sum_range_one, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
      show m = (m - 1) + 1 by omega, ← hc (m - 1), show m - 1 + 1 = m by omega,
      douglasPartialSum_zero, show Nat.choose m (m - 1) = m from by
        have h1 := choose_mul_eq_succ_mul (n := 0) hm
        rw [zero_add, Nat.choose_self, one_mul, zero_add, mul_one] at h1; exact h1.symm]
    field_simp [hm0]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, douglasPartialSum_succ hm]
    have hstep := hc (n + m); rw [show n + m + 1 = n + 1 + m by omega] at hstep; rw [← hstep]
    rw [mul_sub]; nth_rw 1 [choose_add_succ_div_eq_complex hm n]
    rw [choose_add_div_eq_complex hm (n + 1)]; push_cast; field_simp [hm0]; ring

private lemma norm_sub_ofReal_mul_sq (S₀ u : ℂ) (t : ℝ) :
    ‖S₀ - (t : ℂ) * u‖ ^ 2 =
      (1 + t) * ‖S₀‖ ^ 2 - t * ‖S₀ + u‖ ^ 2 + (t ^ 2 + t) * ‖u‖ ^ 2 := by
  have h1 : ‖S₀ - (t : ℂ) * u‖ ^ 2 =
      ‖S₀‖ ^ 2 - 2 * t * (S₀ * starRingEnd ℂ u).re + t ^ 2 * ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      show (S₀ * starRingEnd ℂ ((t : ℂ) * u)).re = t * (S₀ * starRingEnd ℂ u).re by
        rw [map_mul, Complex.conj_ofReal, show S₀ * ((t : ℂ) * starRingEnd ℂ u) =
          (t : ℂ) * (S₀ * starRingEnd ℂ u) by ring, Complex.re_ofReal_mul]]; ring
  have h2 : ‖S₀ + u‖ ^ 2 = ‖S₀‖ ^ 2 + 2 * (S₀ * starRingEnd ℂ u).re + ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]; ring
  have hre : 2 * (S₀ * starRingEnd ℂ u).re = ‖S₀ + u‖ ^ 2 - ‖S₀‖ ^ 2 - ‖u‖ ^ 2 := by linarith
  rw [h1, show 2 * t * (S₀ * starRingEnd ℂ u).re = t * (2 * (S₀ * starRingEnd ℂ u).re) by ring,
    hre]; ring

private lemma douglasTerm_eq_telescope {m : ℕ} (hm : 1 ≤ m) (a c : ℕ → ℂ)
    (hc : ∀ k : ℕ, c k - c (k + 1) = a (k + 1)) (n : ℕ) :
    douglasTerm m a n =
      (Nat.choose (n + m) (m - 1) : ℝ) * ‖c (n + m)‖ ^ 2 +
        ‖douglasPartialSum m c n‖ ^ 2 / (Nat.choose (n + m) m : ℝ) -
        ‖douglasPartialSum m c (n + 1)‖ ^ 2 / (Nat.choose (n + m + 1) m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let S₀ : ℂ := douglasPartialSum m c n
  let u : ℂ := (Nat.choose (n + m) (m - 1) : ℂ) * c (n + m)
  have hsum : ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + m) m : ℂ) * a (j + m) =
      S₀ - (((n + 1 : ℝ) / (m : ℝ) : ℝ) : ℂ) * u := by
    rw [sum_range_choose_mul_diff hm a c hc n]
    simp only [S₀, u, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]; ring
  have hnorm_sq := norm_sub_ofReal_mul_sq S₀ u ((n + 1 : ℝ) / (m : ℝ))
  rw [← hsum, (douglasPartialSum_succ hm c n).symm] at hnorm_sq
  have hcm2 : (Nat.choose (n + m + 1) m : ℝ) =
      ((n + m + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
    simpa [add_assoc, add_comm, add_left_comm] using choose_add_eq_factorial_div (n + 1) m
  have hcm3 : (Nat.choose (n + m) (m - 1) : ℝ) =
      ((n + m).factorial : ℝ) / (((m - 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
    rw [choose_eq_factorial_div (n + m) (m - 1) (by omega), show n + m - (m - 1) = n + 1 by omega]
  have hmf : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    cases m with | zero => omega | succ p => simp [Nat.factorial_succ]
  dsimp [douglasTerm]
  rw [hnorm_sq, show ‖u‖ ^ 2 = (Nat.choose (n + m) (m - 1) : ℝ) ^ 2 * ‖c (n + m)‖ ^ 2 by
      simp only [u, norm_mul, Complex.norm_natCast, mul_pow],
    choose_add_eq_factorial_div n m, hcm2, hcm3, hmf, Nat.factorial_succ n,
    Nat.factorial_succ (n + m)]
  push_cast
  field_simp [hm_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1)),
    (by positivity : (n + 1 : ℝ) ≠ 0), (by positivity : (n + m + 1 : ℝ) ≠ 0)]; ring

private lemma sum_range_douglasTerm_eq {m : ℕ} (hm : 1 ≤ m) (a c : ℕ → ℂ)
    (hc : ∀ k : ℕ, c k - c (k + 1) = a (k + 1)) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), douglasTerm m a n =
      (∑ j ∈ Finset.range (N + 2),
        (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖c (j + (m - 1))‖ ^ 2) -
        ‖douglasPartialSum m c (N + 1)‖ ^ 2 / (Nat.choose (N + m + 1) m : ℝ) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, douglasTerm_eq_telescope hm a c hc 0,
      Finset.sum_range_succ, Finset.sum_range_one, douglasPartialSum_zero,
      zero_add, Nat.choose_self, Nat.cast_one, div_one, zero_add,
      show 1 + (m - 1) = m by omega, zero_add, Nat.choose_self, Nat.cast_one, one_mul]; ring
  | succ N ih =>
    have hsum2 : ∑ j ∈ Finset.range (N + 1 + 2),
        (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖c (j + (m - 1))‖ ^ 2 =
        (∑ j ∈ Finset.range (N + 2),
          (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖c (j + (m - 1))‖ ^ 2) +
          (Nat.choose (N + 1 + m) (m - 1) : ℝ) * ‖c (N + 1 + m)‖ ^ 2 := by
      rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.sum_range_succ,
        show N + 2 + (m - 1) = N + 1 + m by omega]
    rw [Finset.sum_range_succ, ih, douglasTerm_eq_telescope hm a c hc (N + 1), hsum2,
      show N + m + 1 = N + 1 + m by omega]; ring

private lemma sum_weighted_norm_sub_div_eq (s : Finset ℕ) (w : ℕ → ℝ) (x : ℕ → ℂ)
    (hW : ∑ j ∈ s, w j ≠ 0) :
    let W := ∑ j ∈ s, w j
    let S := ∑ j ∈ s, (w j : ℂ) * x j
    ∑ j ∈ s, w j * ‖x j - S / (W : ℂ)‖ ^ 2 =
      (∑ j ∈ s, w j * ‖x j‖ ^ 2) - ‖S‖ ^ 2 / W := by
  intro W S
  let M : ℂ := S / (W : ℂ)
  have hM : (W : ℂ) * M = S := by
    dsimp [M]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hW)]
  have h1 : ∀ j : ℕ, w j * ‖x j - M‖ ^ 2 =
      w j * ‖x j‖ ^ 2 - 2 * (((w j : ℂ) * x j) * starRingEnd ℂ M).re + w j * ‖M‖ ^ 2 := fun j ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, show ((w j : ℂ) * x j * starRingEnd ℂ M).re =
        w j * (x j * starRingEnd ℂ M).re by rw [mul_assoc, Complex.re_ofReal_mul]]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have hre_sum : (∑ j ∈ s, ((w j : ℂ) * x j * starRingEnd ℂ M).re) =
      (∑ j ∈ s, (w j : ℂ) * x j * starRingEnd ℂ M).re := (map_sum Complex.reAddGroupHom _ s).symm
  rw [hre_sum, ← Finset.sum_mul]
  change (∑ j ∈ s, w j * ‖x j‖ ^ 2) - 2 * (S * starRingEnd ℂ M).re + W * ‖M‖ ^ 2 = _
  nth_rw 1 [← hM]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
    Complex.ofReal_re, show ‖M‖ ^ 2 = ‖S‖ ^ 2 / W ^ 2 by
      dsimp [M]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]]
  field_simp [hW]; ring

private lemma tendsto_douglasPartialSum_sq_div_zero {m : ℕ} (hm : 1 ≤ m) {b : ℕ → ℂ}
    (hsumb : Summable (fun j : ℕ ↦
      (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖b (j + (m - 1))‖ ^ 2)) :
    Tendsto (fun N : ℕ ↦ ‖douglasPartialSum m b (N + 1)‖ ^ 2 / (Nat.choose (N + m + 1) m : ℝ))
      atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun j ↦ (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖b (j + (m - 1))‖ ^ 2
  have hu_nn : ∀ j : ℕ, 0 ≤ u j := fun j ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsumb.hasSum.tendsto_sum_nat (ε / 4) (by linarith)
  let C : ℝ := ‖∑ j ∈ Finset.range M,
    (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1))‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C ^ 2 / ε)
  refine ⟨max M N₀, fun N hN ↦ ?_⟩
  have hMN : M ≤ N + 2 := by omega
  have hW_ge : (N + 2 : ℝ) ≤ (Nat.choose (N + m + 1) m : ℝ) := by
    rw [show N + m + 1 = N + 1 + m by omega]; exact_mod_cast nat_add_le_choose_add (n := N + 1) hm
  have hW_pos : (0 : ℝ) < (Nat.choose (N + m + 1) m : ℝ) := by
    have h0 : (0 : ℝ) < N + 2 := by positivity
    linarith
  have hsplit : douglasPartialSum m b (N + 1) =
      (∑ j ∈ Finset.range M, (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1))) +
        ∑ j ∈ Finset.Ico M (N + 2),
          (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1)) := by
    rw [douglasPartialSum, ← Finset.sum_range_add_sum_Ico _ hMN]
  have htail_norm : ‖∑ j ∈ Finset.Ico M (N + 2),
      (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1))‖ ^ 2 ≤
      (Nat.choose (N + m + 1) m : ℝ) * (ε / 4) := by
    let w : ℕ → ℝ := fun j ↦ (Nat.choose (j + (m - 1)) (m - 1) : ℝ)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico M (N + 2))
      (fun j ↦ √(w j)) (fun j ↦ √(w j) * ‖b (j + (m - 1))‖)
    have hnorm_le : ‖∑ j ∈ Finset.Ico M (N + 2),
        (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1))‖ ≤
        ∑ j ∈ Finset.Ico M (N + 2), √(w j) * (√(w j) * ‖b (j + (m - 1))‖) :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_mul, Complex.norm_natCast, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)])
    have hw_sum : ∑ j ∈ Finset.Ico M (N + 2), (√(w j)) ^ 2 ≤
        (Nat.choose (N + m + 1) m : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
        ((sum_range_choose_add hm (N + 1)).trans (by rw [show N + 1 + m = N + m + 1 by omega]))
    have hu_sum : ∑ j ∈ Finset.Ico M (N + 2), (√(w j) * ‖b (j + (m - 1))‖) ^ 2 ≤ ε / 4 := by
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)],
        eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico u hMN)]
      have hle_tsum := hsumb.sum_le_tsum (Finset.range (N + 2)) fun _ _ ↦ hu_nn _
      have hdist := hM M le_rfl
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hsumb.sum_le_tsum _ fun _ _ ↦ hu_nn _))] at hdist
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (hcs.trans (mul_le_mul hw_sum hu_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Nat.cast_nonneg _)))
  have hS_sq : ‖douglasPartialSum m b (N + 1)‖ ^ 2 ≤
      2 * C ^ 2 + (Nat.choose (N + m + 1) m : ℝ) * (ε / 2) := by
    have htri := norm_add_le
      (∑ j ∈ Finset.range M, (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1)))
      (∑ j ∈ Finset.Ico M (N + 2), (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1)))
    rw [← hsplit] at htri
    nlinarith [sq_nonneg (C - ‖∑ j ∈ Finset.Ico M (N + 2),
      (Nat.choose (j + (m - 1)) (m - 1) : ℂ) * b (j + (m - 1))‖),
      norm_nonneg (douglasPartialSum m b (N + 1))]
  have hN0_lt : 4 * C ^ 2 / ε < (N : ℝ) + 2 :=
    hN₀.trans_le (by exact_mod_cast (le_max_right M N₀).trans (hN.trans (by omega)))
  have hlt_half : 2 * C ^ 2 / ((N : ℝ) + 2) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
    rw [div_lt_iff₀ hε] at hN0_lt; linarith
  have hle1 : (2 * C ^ 2 + (Nat.choose (N + m + 1) m : ℝ) * (ε / 2)) /
      (Nat.choose (N + m + 1) m : ℝ) =
      2 * C ^ 2 / (Nat.choose (N + m + 1) m : ℝ) + ε / 2 := by field_simp [hW_pos.ne']
  have hle2 : 2 * C ^ 2 / (Nat.choose (N + m + 1) m : ℝ) + ε / 2 ≤
      2 * C ^ 2 / ((N : ℝ) + 2) + ε / 2 := by gcongr
  have hle0 := div_le_div_of_nonneg_right hS_sq hW_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hW_pos.le)]; linarith

private lemma localDouglas_backward_dirac_one {m : ℕ} (hm : 1 ≤ m) {α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - 1) * g z) :
    eWeightedDirichletIntegral (Measure.dirac 1) m f =
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) g := by
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    ((differentiableOn_const α).add
      ((differentiableOn_id.sub (differentiableOn_const 1)).mul hg)).congr fun z hz ↦ hrep z hz
  let b := diskTaylorCoeff g; let a := diskTaylorCoeff f
  have hc : ∀ k : ℕ, b k - b (k + 1) = a (k + 1) := fun k ↦ by
    simpa [b, a, one_mul] using diskTaylorCoeff_succ_of_factorization hg hrep k
  have hsumb := (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff (m - 1) hg).mp hgfin
  have hsum_N : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), douglasTerm m a n) atTop
      (𝓝 (∑' j : ℕ, (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖b (j + (m - 1))‖ ^ 2)) := by
    have hshift := hsumb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    rw [show (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), douglasTerm m a n) =
        fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 2),
          (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖b (j + (m - 1))‖ ^ 2) -
          ‖douglasPartialSum m b (N + 1)‖ ^ 2 / (Nat.choose (N + m + 1) m : ℝ) from
      funext (sum_range_douglasTerm_eq hm a b hc)]
    simpa using hshift.sub (tendsto_douglasPartialSum_sq_div_zero hm hsumb)
  have hsum_T : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, douglasTerm m a n) atTop
      (𝓝 (∑' j : ℕ, (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖b (j + (m - 1))‖ ^ 2)) :=
    (tendsto_add_atTop_iff_nat 1).mp hsum_N
  have hmono : Monotone (fun N : ℕ ↦ ∑ n ∈ Finset.range N, douglasTerm m a n) :=
    fun _ _ hkl ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl)
      fun _ _ _ ↦ douglasTerm_nonneg m a _
  have hsT : Summable (douglasTerm m a) :=
    summable_of_sum_range_le (douglasTerm_nonneg m a) (hmono.ge_of_tendsto hsum_T)
  have htsum_eq := tendsto_nhds_unique hsT.hasSum.tendsto_sum_nat hsum_T
  rw [eWeightedDirichletIntegral_dirac_one_eq_tsum hm hf,
    eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum (m - 1) hg,
    ← ENNReal.ofReal_tsum_of_nonneg (douglasTerm_nonneg m a) hsT, htsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumb]

private lemma localDouglas_forward_dirac_one {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac 1) m f ≠ ⊤) :
    ∃ (α : ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤ ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - 1) * g z := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm_neC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_ne
  have htsum_ne : ∑' n : ℕ, ENNReal.ofReal (douglasTerm m (diskTaylorCoeff f) n) ≠ ⊤ := by
    rwa [← eWeightedDirichletIntegral_dirac_one_eq_tsum hm hf]
  have hsT : Summable (douglasTerm m (diskTaylorCoeff f)) := by
    let u : ℕ → ℝ≥0 := fun n ↦ ⟨douglasTerm m (diskTaylorCoeff f) n, douglasTerm_nonneg m _ n⟩
    rw [show (fun n : ℕ ↦ ENNReal.ofReal (douglasTerm m (diskTaylorCoeff f) n)) =
        fun n : ℕ ↦ (u n : ℝ≥0∞) from funext fun n ↦ ENNReal.ofReal_eq_coe_nnreal (u n).val_nonneg,
      ENNReal.tsum_coe_ne_top_iff_summable_coe] at htsum_ne; exact htsum_ne
  let gTilde : ℂ → ℂ := fun z ↦ f z / (z - 1)
  have hgTilde : DifferentiableOn ℂ gTilde (ball (0 : ℂ) 1) :=
    hf.div (differentiableOn_id.sub (differentiableOn_const 1))
      fun _ hz ↦ sub_ne_zero_of_ball_sphere (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hz
  have hrelTilde : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 + (z - 1) * gTilde z := fun z hz ↦ by
    rw [zero_add, mul_div_cancel₀ _
      (sub_ne_zero_of_ball_sphere (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hz)]
  let bTilde := diskTaylorCoeff gTilde; let a := diskTaylorCoeff f
  have hcTilde : ∀ k : ℕ, bTilde k - bTilde (k + 1) = a (k + 1) := fun k ↦ by
    simpa [bTilde, a, one_mul] using diskTaylorCoeff_succ_of_factorization hgTilde hrelTilde k
  let V : ℕ → ℝ := fun n ↦ (Nat.choose (n + m) m : ℝ)
  have hV_pos : ∀ n : ℕ, 0 < V n := fun n ↦ by
    dsimp [V]; exact_mod_cast Nat.choose_pos (Nat.le_add_left m n)
  let M : ℕ → ℂ := fun n ↦ douglasPartialSum m bTilde n / (V n : ℂ)
  let β : ℕ → ℝ := fun n ↦ (V n)⁻¹
  have hfac_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hβ_diff : ∀ n : ℕ, β n - β (n + 1) =
      (m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) / ((n + m + 1).factorial : ℝ) := fun n ↦ by
    have hV2 : V (n + 1) =
        ((n + m + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
      simpa [V, add_assoc, add_comm, add_left_comm] using choose_add_eq_factorial_div (n + 1) m
    dsimp [β]
    rw [show V n = ((n + m).factorial : ℝ) / ((m.factorial : ℝ) * (n.factorial : ℝ)) from
      choose_add_eq_factorial_div n m, hV2, inv_div, inv_div,
      Nat.factorial_succ n, Nat.factorial_succ (n + m)]
    push_cast; field_simp [hfac_m, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))]; ring
  have hM_diff : ∀ n : ℕ, M (n + 1) - M n =
      ((m : ℂ) / (n + m + 1 : ℂ)) * (bTilde (n + m) - M n) := fun n ↦ by
    have hV_sum1 : (V n : ℂ) = ((n + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) := by
      simpa [V] using choose_add_div_eq_complex hm n
    have hV_sum2 : (V (n + 1) : ℂ) =
        ((n + m + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) := by
      simpa [V, add_assoc, add_comm, add_left_comm] using choose_add_succ_div_eq_complex hm n
    have hV_rel : (V (n + 1) : ℂ) = (V n : ℂ) + (Nat.choose (n + m) (m - 1) : ℂ) := by
      rw [hV_sum1, hV_sum2]; field_simp [hm_neC]; ring
    have hS : douglasPartialSum m bTilde n = (V n : ℂ) * M n := by
      dsimp [M]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hV_pos n).ne')]
    have hden : (V n : ℂ) + (Nat.choose (n + m) (m - 1) : ℂ) ≠ 0 :=
      hV_rel ▸ Complex.ofReal_ne_zero.mpr (hV_pos (n + 1)).ne'
    have hstep : ((V n : ℂ) * M n + (Nat.choose (n + m) (m - 1) : ℂ) * bTilde (n + m)) /
        ((V n : ℂ) + (Nat.choose (n + m) (m - 1) : ℂ)) - M n =
        ((Nat.choose (n + m) (m - 1) : ℂ) / ((V n : ℂ) + (Nat.choose (n + m) (m - 1) : ℂ))) *
          (bTilde (n + m) - M n) := by field_simp [hden]; ring
    change douglasPartialSum m bTilde (n + 1) / (V (n + 1) : ℂ) - M n = _
    rw [douglasPartialSum_succ hm, hS, hV_rel, hstep, ← hV_rel, hV_sum2]
    field_simp [hm_neC, (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne' :
      (Nat.choose (n + m) (m - 1) : ℂ) ≠ 0), (by exact_mod_cast (by omega : n + m + 1 ≠ 0) :
      (n + m + 1 : ℂ) ≠ 0)]
  have hM_sq : ∀ n : ℕ, ‖M (n + 1) - M n‖ ^ 2 = (β n - β (n + 1)) * douglasTerm m a n := by
    intro n
    have hS : douglasPartialSum m bTilde n = (V n : ℂ) * M n := by
      dsimp [M]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hV_pos n).ne')]
    have hsum_V : ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + m) m : ℂ) * a (j + m) =
        (V n : ℂ) * (M n - bTilde (n + m)) := by
      rw [sum_range_choose_mul_diff hm a bTilde hcTilde n, hS,
        show (V n : ℂ) = ((n + 1 : ℂ) / (m : ℂ)) * (Nat.choose (n + m) (m - 1) : ℂ) by
          simpa [V] using choose_add_div_eq_complex hm n]
      field_simp [hm_neC]
    have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_nm : ((n + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
    have hnm1_ne : (n + m + 1 : ℝ) ≠ 0 := by positivity
    have hT_eq : douglasTerm m a n =
        ((m : ℝ) * V n / (n + m + 1 : ℝ)) * ‖bTilde (n + m) - M n‖ ^ 2 := by
      dsimp [douglasTerm]
      rw [hsum_V, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hV_pos n), mul_pow,
        norm_sub_rev, show V n = ((n + m).factorial : ℝ) / ((m.factorial : ℝ) * (n.factorial : ℝ))
          from choose_add_eq_factorial_div n m, Nat.factorial_succ (n + m)]
      push_cast; field_simp [hfac_m, hfac_n, hfac_nm, hnm1_ne]
    rw [hM_diff n, norm_mul, norm_div, Complex.norm_natCast,
      show (n + m + 1 : ℂ) = ((n + m + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < n + m + 1), mul_pow, div_pow,
      hT_eq, hβ_diff n,
      show V n = ((n + m).factorial : ℝ) / ((m.factorial : ℝ) * (n.factorial : ℝ)) from
        choose_add_eq_factorial_div n m, Nat.factorial_succ (n + m)]
    push_cast; field_simp [hfac_m, hfac_n, hfac_nm, hnm1_ne]
  have hsum_dist : Summable (fun n : ℕ ↦ dist (M n) (M (n + 1))) := by
    refine summable_of_sum_range_le (c := 1 + ∑' n : ℕ, douglasTerm m a n)
      (fun _ ↦ dist_nonneg) fun K ↦ ?_
    have hle : ∑ n ∈ Finset.range K, dist (M n) (M (n + 1)) ≤
        ∑ n ∈ Finset.range K, ((β n - β (n + 1)) + douglasTerm m a n) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [dist_comm, dist_eq_norm]
      have hβ_nn : 0 ≤ β n - β (n + 1) := by rw [hβ_diff n]; positivity
      have hsq : (2 * ‖M (n + 1) - M n‖) ^ 2 ≤ ((β n - β (n + 1)) + douglasTerm m a n) ^ 2 := by
        rw [mul_pow, hM_sq n]; nlinarith [sq_nonneg ((β n - β (n + 1)) - douglasTerm m a n)]
      linarith [le_of_sq_le_sq hsq (add_nonneg hβ_nn (douglasTerm_nonneg m a n)),
        norm_nonneg (M (n + 1) - M n)]
    refine hle.trans ?_; rw [Finset.sum_add_distrib, Finset.sum_range_sub' β K]
    have hβ0 : β 0 = 1 := by simp [β, V]
    have hβK : 0 ≤ β K := by dsimp [β]; positivity
    exact add_le_add (by linarith) (hsT.sum_le_tsum _ fun _ _ ↦ douglasTerm_nonneg m a _)
  obtain ⟨α₀, hM_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  let α : ℂ := -α₀; let g : ℂ → ℂ := fun z ↦ gTilde z + α * (1 - z)⁻¹
  have hg_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv fun _ hz ↦ one_sub_ne_zero_of_ball hz
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hgTilde.add ((differentiableOn_const α).mul hg_inv)
  have hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - 1) * g z := fun z hz ↦ by
    dsimp [g, gTilde]; field_simp [one_sub_ne_zero_of_ball hz,
      sub_ne_zero_of_ball_sphere (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hz]; ring
  have hg_coeff : ∀ k : ℕ, diskTaylorCoeff g k = bTilde k + α := fun k ↦ by
    rw [show g = gTilde + α • (fun z : ℂ ↦ (1 - z)⁻¹) from rfl,
      diskTaylorCoeff_add hgTilde (hg_inv.const_smul α) k, diskTaylorCoeff_smul,
      diskTaylorCoeff_inv_one_sub k, mul_one]
  let w : ℕ → ℝ := fun j ↦ (Nat.choose (j + (m - 1)) (m - 1) : ℝ)
  have hvar : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 2), w j * ‖bTilde (j + (m - 1)) - M (N + 1)‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), douglasTerm m a n := fun N ↦ by
    have hW : ∑ j ∈ Finset.range (N + 2), w j = V (N + 1) := by
      simpa [w, V, add_assoc] using sum_range_choose_add hm (N + 1)
    have hS : ∑ j ∈ Finset.range (N + 2), (w j : ℂ) * bTilde (j + (m - 1)) =
        douglasPartialSum m bTilde (N + 1) := rfl
    have hsub := sum_weighted_norm_sub_div_eq (Finset.range (N + 2)) w
      (fun j ↦ bTilde (j + (m - 1))) (hW ▸ (hV_pos (N + 1)).ne')
    dsimp only at hsub; rw [hW, hS] at hsub
    change ∑ j ∈ Finset.range (N + 2), w j * ‖bTilde (j + (m - 1)) - M (N + 1)‖ ^ 2 = _ at hsub
    dsimp only [w, V] at hsub; rw [show N + 1 + m = N + m + 1 by omega] at hsub
    rw [hsub, ← sum_range_douglasTerm_eq hm a bTilde hcTilde N]
  have hsum_K : ∀ K : ℕ, ∑ j ∈ Finset.range K, w j * ‖diskTaylorCoeff g (j + (m - 1))‖ ^ 2 ≤
      ∑' n : ℕ, douglasTerm m a n := fun K ↦ by
    refine le_of_tendsto (tendsto_finsetSum _ fun j _ ↦ by
      rw [hg_coeff (j + (m - 1)), show bTilde (j + (m - 1)) + α = bTilde (j + (m - 1)) - α₀ by
        dsimp [α]; ring]
      exact tendsto_const_nhds.mul
        ((tendsto_const_nhds.sub (hM_lim.comp (tendsto_add_atTop_nat 1))).norm.pow 2)) ?_
    filter_upwards [eventually_ge_atTop K] with N hNK
    calc ∑ j ∈ Finset.range K, w j * ‖bTilde (j + (m - 1)) - M (N + 1)‖ ^ 2
        ≤ ∑ j ∈ Finset.range (N + 2), w j * ‖bTilde (j + (m - 1)) - M (N + 1)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      _ = ∑ n ∈ Finset.range (N + 1), douglasTerm m a n := hvar N
      _ ≤ ∑' n : ℕ, douglasTerm m a n := hsT.sum_le_tsum _ fun _ _ ↦ douglasTerm_nonneg m a _
  exact ⟨α, g, hg, (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff (m - 1) hg).mpr
    (summable_of_sum_range_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hsum_K), hrep⟩

end Helpers

/-! ### Higher-Order Local Douglas Formula -/

section LocalDouglasTheorem

/-- **Backward Local Douglas isometry**: if `1 ≤ m`, `ζ ∈ sphere 0 1`, `g` is holomorphic on
`Metric.ball (0 : ℂ) 1` with finite `D_{σ, m - 1}(g)`, and `f z = α + (z - ζ) * g z` on
`Metric.ball (0 : ℂ) 1`, then `D_{δ_ζ, m}(f) = D_{σ, m - 1}(g)`. -/
theorem eWeightedDirichletIntegral_dirac_eq_of_factorization {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f =
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) g := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    ((differentiableOn_const α).add
      ((differentiableOn_id.sub (differentiableOn_const ζ)).mul hg)).congr fun z hz ↦ hrep z hz
  let fRot : ℂ → ℂ := fun z ↦ f (ζ * z); let gRot : ℂ → ℂ := fun z ↦ ζ * g (ζ * z)
  have hgRot : DifferentiableOn ℂ gRot (ball (0 : ℂ) 1) := (differentiableOn_const ζ).mul
    (hg.comp ((differentiableOn_const ζ).mul differentiableOn_id) fun z hz ↦ by
      simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz)
  have hgRot_eq := eWeightedDirichletIntegral_unitCircleMeasure_comp_mul (m - 1) hζ hζ hg
  have hrepRot : ∀ z ∈ ball (0 : ℂ) 1, fRot z = α + (z - 1) * gRot z := fun z hz ↦ by
    have hmz : ζ * z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz
    dsimp [fRot, gRot]; rw [hrep _ hmz]; ring
  rw [eWeightedDirichletIntegral_dirac_comp_mul hζ hm hf,
    localDouglas_backward_dirac_one hm hgRot (hgRot_eq ▸ hgfin) hrepRot, hgRot_eq]

/-- **Backward Local Douglas finiteness**: under `f z = α + (z - ζ) * g z` with
`D_{σ, m - 1}(g) < ∞`, `D_{δ_ζ, m}(f) ≠ ⊤`. -/
theorem eWeightedDirichletIntegral_dirac_ne_top_of_factorization {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ :=
  (eWeightedDirichletIntegral_dirac_eq_of_factorization hm hζ hg hgfin hrep) ▸ hgfin

/-- Real-valued backward Local Douglas isometry. -/
theorem weightedDirichletIntegral_dirac_eq_of_factorization {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    weightedDirichletIntegral (Measure.dirac ζ) m f =
      weightedDirichletIntegral unitCircleMeasure (m - 1) g := by
  rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_dirac_eq_of_factorization hm hζ hg hgfin hrep]

/-- Under `f z = α + (z - ζ) * g z` with `D_{σ, m}(g) < ∞`, `localDouglasLimit ζ f = α`. -/
theorem localDouglasLimit_eq_of_unitCircleMeasure_factorization {m : ℕ}
    {ζ α : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure m g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    localDouglasLimit ζ f = α :=
  localDouglasLimit_eq_of_factorization hζ hg
    (eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos hg hgfin) hrep

/-- Under `f z = α + (z - ζ) * g z` with `D_{σ, m}(g) < ∞`, `localDouglasQuotient ζ f` agrees
with `g` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_localDouglasQuotient_of_factorization {m : ℕ} {ζ α : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure m g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    Set.EqOn (localDouglasQuotient ζ f) g (ball (0 : ℂ) 1) := by
  have hlim := localDouglasLimit_eq_of_unitCircleMeasure_factorization hζ hg hgfin hrep
  intro z hz
  rw [localDouglasQuotient_apply_of_mem ζ f hz, hlim, hrep z hz, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_ne_zero_of_ball_sphere hζ hz)]

/-- Uniqueness of `(α, g)` in the local Douglas factorization when `D_{σ, m}(g) < ∞`. -/
theorem eqOn_of_unitCircleMeasure_factorization_eq {m₁ m₂ : ℕ} {ζ α₁ α₂ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {f g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1))
    (hg₁_fin : eWeightedDirichletIntegral unitCircleMeasure m₁ g₁ ≠ ⊤)
    (hg₂_fin : eWeightedDirichletIntegral unitCircleMeasure m₂ g₂ ≠ ⊤)
    (hrep₁ : ∀ z ∈ ball (0 : ℂ) 1, f z = α₁ + (z - ζ) * g₁ z)
    (hrep₂ : ∀ z ∈ ball (0 : ℂ) 1, f z = α₂ + (z - ζ) * g₂ z) :
    α₁ = α₂ ∧ Set.EqOn g₁ g₂ (ball (0 : ℂ) 1) :=
  eqOn_of_factorization_eq hζ hg₁ hg₂
    (eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos hg₁ hg₁_fin)
    (eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos hg₂ hg₂_fin) hrep₁ hrep₂

private lemma localDouglas_forward_exists {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    ∃ (α : ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤ ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_inv : ζ⁻¹ ∈ sphere (0 : ℂ) 1 := by simp [hζ1]
  let fRot : ℂ → ℂ := fun z ↦ f (ζ * z)
  have hfRot : DifferentiableOn ℂ fRot (ball (0 : ℂ) 1) :=
    hf.comp ((differentiableOn_const ζ).mul differentiableOn_id) fun z hz ↦ by
      simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz
  obtain ⟨α, gRot, hgRot, hgRot_fin, hrepRot⟩ := localDouglas_forward_dirac_one hm hfRot
    (by rwa [← eWeightedDirichletIntegral_dirac_comp_mul hζ hm hf])
  let g : ℂ → ℂ := fun z ↦ ζ⁻¹ * gRot (ζ⁻¹ * z)
  refine ⟨α, g, (differentiableOn_const ζ⁻¹).mul
    (hgRot.comp ((differentiableOn_const ζ⁻¹).mul differentiableOn_id) fun z hz ↦ by
      simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz),
    by rwa [eWeightedDirichletIntegral_unitCircleMeasure_comp_mul (m - 1) hζ_inv hζ_inv hgRot],
    fun z hz ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ1]; norm_num)
  have hrot_z := hrepRot (ζ⁻¹ * z) (by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz)
  dsimp [fRot] at hrot_z; rw [show ζ * (ζ⁻¹ * z) = z by field_simp [hζ0]] at hrot_z
  rw [hrot_z]; dsimp [g]; field_simp [hζ0]

/-- **Forward Local Douglas finiteness for the canonical quotient**. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top {m : ℕ}
    (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    eWeightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) ≠ ⊤ := by
  obtain ⟨_, g, hg, hg_fin, hrep⟩ := localDouglas_forward_exists hm hζ hf hfin
  rwa [eWeightedDirichletIntegral_congr unitCircleMeasure (m - 1)
    (eqOn_localDouglasQuotient_of_factorization hζ hg hg_fin hrep)]

/-- **Forward Local Douglas isometry**: `D_{δ_ζ, m}(f) = D_{σ, m - 1}(localDouglasQuotient ζ f)`. -/
theorem eWeightedDirichletIntegral_dirac_eq_localDouglasQuotient {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f =
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) :=
  eWeightedDirichletIntegral_dirac_eq_of_factorization hm hζ
    (differentiableOn_localDouglasQuotient hζ hf)
    (eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm hζ hf hfin)
    fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz

/-- Real-valued forward Local Douglas isometry. -/
theorem weightedDirichletIntegral_dirac_eq_localDouglasQuotient {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    weightedDirichletIntegral (Measure.dirac ζ) m f =
      weightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) := by
  rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_dirac_eq_localDouglasQuotient hm hζ hf hfin]

/-- **Oricyclic boundary convergence**: `f z → localDouglasLimit ζ f` along
`oricyclicRegion ζ κ` for every `κ > 0`. -/
theorem tendsto_oricyclicRegion_localDouglasLimit_of_dirac {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    ∀ κ > 0, Tendsto f (𝓝[oricyclicRegion ζ κ] ζ) (𝓝 (localDouglasLimit ζ f)) := fun _ hκ ↦
  tendsto_oricyclicRegion_of_factorization hζ (differentiableOn_localDouglasQuotient hζ hf)
    (eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos
      (differentiableOn_localDouglasQuotient hζ hf)
      (eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm hζ hf hfin))
    (fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz) hκ

/-- **Higher-Order Local Douglas Characterization**: `D_{δ_ζ, m}(f) < ∞` iff
`f(z) = α + (z - ζ) g(z)` on `ball 0 1` for some `α : ℂ` and holomorphic `g` with
`D_{σ, m - 1}(g) < ∞`. -/
theorem eWeightedDirichletIntegral_dirac_ne_top_iff {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ ↔
      ∃ (α : ℂ) (g : ℂ → ℂ),
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤ ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z :=
  ⟨fun hfin ↦ localDouglas_forward_exists hm hζ hf hfin,
   fun ⟨_, _, hg, hg_fin, hrep⟩ ↦
     eWeightedDirichletIntegral_dirac_ne_top_of_factorization hm hζ hg hg_fin hrep⟩

/-- View `Complex.localDouglasQuotient ζ f` as an element of
`WeightedDirichletSpace unitCircleMeasure (m - 1)`. -/
def localDouglasQuotientSpace {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : WeightedDirichletSpace (Measure.dirac ζ) m) :
    WeightedDirichletSpace unitCircleMeasure (m - 1) :=
  WeightedDirichletSpace.mkOfDifferentiableOn unitCircleMeasure (m - 1)
    (localDouglasQuotient ζ f) (differentiableOn_localDouglasQuotient hζ f.differentiableOn)
    (eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm hζ
      f.differentiableOn f.eWeightedDirichletIntegral_ne_top)

/-- Definitional expansion of `Complex.localDouglasQuotientSpace`. -/
theorem localDouglasQuotientSpace_def {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : WeightedDirichletSpace (Measure.dirac ζ) m) (z : ℂ) :
    localDouglasQuotientSpace hm hζ f z =
      (ball (0 : ℂ) 1).indicator (localDouglasQuotient ζ f) z := rfl

@[simp, grind =]
theorem localDouglasQuotientSpace_apply_of_mem {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : WeightedDirichletSpace (Measure.dirac ζ) m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    localDouglasQuotientSpace hm hζ f z = localDouglasQuotient ζ f z :=
  WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz

@[grind =]
theorem localDouglasQuotientSpace_apply_of_notMem {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : WeightedDirichletSpace (Measure.dirac ζ) m)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    localDouglasQuotientSpace hm hζ f z = 0 :=
  WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz

/-- Space-level Local Douglas norm identity for `WeightedDirichletSpace (Measure.dirac ζ) m`. -/
theorem weightedDirichletIntegral_dirac_eq_localDouglasQuotientSpace {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : WeightedDirichletSpace (Measure.dirac ζ) m) :
    weightedDirichletIntegral (Measure.dirac ζ) m f =
      weightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotientSpace hm hζ f) := by
  rw [weightedDirichletIntegral_dirac_eq_localDouglasQuotient hm hζ f.differentiableOn
    f.eWeightedDirichletIntegral_ne_top]
  exact weightedDirichletIntegral_congr unitCircleMeasure (m - 1)
    fun _ hz ↦ (localDouglasQuotientSpace_apply_of_mem hm hζ f hz).symm

/-- Constant-term Taylor recurrence `a_0 = localDouglasLimit ζ f - ζ * b_0`. -/
theorem diskTaylorCoeff_zero_localDouglasQuotient {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskTaylorCoeff f 0 =
      localDouglasLimit ζ f - ζ * diskTaylorCoeff (localDouglasQuotient ζ f) 0 :=
  diskTaylorCoeff_zero_of_factorization (differentiableOn_localDouglasQuotient hζ hf)
    fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz

/-- Higher-term Taylor recurrence `b_k - ζ * b_{k+1} = a_{k+1}`. -/
theorem diskTaylorCoeff_succ_localDouglasQuotient {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (k : ℕ) :
    diskTaylorCoeff (localDouglasQuotient ζ f) k -
        ζ * diskTaylorCoeff (localDouglasQuotient ζ f) (k + 1) =
      diskTaylorCoeff f (k + 1) :=
  diskTaylorCoeff_succ_of_factorization (differentiableOn_localDouglasQuotient hζ hf)
    (fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz) k

/-- Initial Taylor coefficients of `localDouglasQuotient ζ f` when `f` vanishes to order `m`. -/
theorem diskTaylorCoeff_localDouglasQuotient_lt_of_vanish {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {m : ℕ}
    (hvan : ∀ k < m, diskTaylorCoeff f k = 0) {k : ℕ} (hk : k < m) :
    diskTaylorCoeff (localDouglasQuotient ζ f) k =
      starRingEnd ℂ ζ ^ (k + 1) * localDouglasLimit ζ f := by
  rw [← Complex.inv_eq_conj (mem_sphere_zero_iff_norm.mp hζ)]
  exact diskTaylorCoeff_quotient_lt_of_vanish hζ (differentiableOn_localDouglasQuotient hζ hf)
    (fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz) hvan hk

end LocalDouglasTheorem

end Complex
