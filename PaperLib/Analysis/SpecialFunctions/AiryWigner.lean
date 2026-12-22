module

public import PaperLib.Analysis.SpecialFunctions.AiryLaplace

import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Airy Auto-Wigner and Airy–Gaussian Convolution Integrals

This module builds on `PaperLib.Analysis.SpecialFunctions.AiryLaplace` to prove global $L^1$
estimates and exact Fourier/Gaussian integral identities for `Real.airyAi`:

1. **Product-convolution $L^1$ bound**: for every $a \in \mathbb{R}$,
   $t \mapsto \mathrm{Ai}(a - t)\,\mathrm{Ai}(a + t)$ is Lebesgue integrable on $\mathbb{R}$, with
   the bound
   $\int_{\mathbb{R}} |\mathrm{Ai}(a - t)\,\mathrm{Ai}(a + t)|\,\mathrm{d}t
   \le M (1 + \max(-a, 0))$.
2. **Airy auto-Wigner / product-convolution Fourier integral**:
   $\int_{-\infty}^{\infty} \mathrm{Ai}(a - t)\,\mathrm{Ai}(a + t)\,e^{-i p t}\,\mathrm{d}t
   = 2^{-1/3} \mathrm{Ai}(2^{2/3} a + 2^{-4/3} p^2)$ for all $a, p \in \mathbb{R}$.
3. **Airy–Gaussian convolution (Airy–Weierstrass transform)**: for $\xi > 0$ and
   $\eta, c \in \mathbb{R}$,
   $\int_{-\infty}^{\infty} e^{-\xi \varepsilon^2} \mathrm{Ai}(\eta - c \varepsilon)\,\mathrm{d}
   \varepsilon = \sqrt{\pi / \xi}\,\exp\bigl(\tfrac{c^2 \eta}{4\xi} + \tfrac{c^6}{96 \xi^3}
   \bigr) \mathrm{Ai}\bigl(\eta + \tfrac{c^4}{16 \xi^2}\bigr)$.

## Main declarations

* `Real.integrable_airyAi_sub_mul_airyAi_add`,
  `Real.exists_integral_abs_airyAi_sub_mul_airyAi_add_le`: integrability and linear-$a$ $L^1$
  bound for `t ↦ Ai(a - t) * Ai(a + t)`.
* `Real.integral_airyAi_sub_mul_airyAi_add_exp`, `Real.integral_airyAi_sub_mul_airyAi_add`:
  Airy product-convolution Fourier integral and its $p = 0$ specialization.
* `Real.integrable_exp_neg_sq_mul_airyAi_sub`, `Real.integral_exp_neg_sq_mul_airyAi_sub`:
  integrability and exact closed form for the Airy–Gaussian convolution.

## References

* Sergey A. Ponomarenko, Morteza Hajati, *Wigner picture of partially coherent accelerating
  beams*, arXiv:2601.11416 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### 1. Airy Product-Convolution $L^1$ Bound and Fourier Integral -/

private lemma integrable_exp_neg_sq' : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq zero_lt_one

private lemma re_I_mul_cube_div_three_add_one (u x : ℝ) :
    (Complex.I * (((u : ℂ) + Complex.I) ^ 3 / 3 +
      (x : ℂ) * ((u : ℂ) + Complex.I))).re = -u ^ 2 + 1 / 3 - x := by
  have hid : Complex.I * (((u : ℂ) + Complex.I) ^ 3 / 3 +
      (x : ℂ) * ((u : ℂ) + Complex.I)) =
      ((-u ^ 2 + 1 / 3 - x : ℝ) : ℂ) +
        (((u ^ 3 - 3 * u) / 3 + x * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    ring
  rw [hid, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

private lemma integrableOn_abs_airyAi_sub_mul_airyAi_add_Ioi (a C₀ C₁ : ℝ)
    (hC₀_pos : 0 < C₀) (hC₀ : ∀ x : ℝ, |airyAi x| ≤ C₀)
    (hC₁_pos : 0 < C₁) (hC₁ : ∀ t ≥ 0, |airyAi t| ≤ C₁ * Real.exp (-1 * t)) :
    IntegrableOn (fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| ≤
        C₀ ^ 2 * max (-a) 0 + C₀ * C₁ := by
  set r : ℝ := max (-a) 0
  have hr : 0 ≤ r := le_max_right _ _
  let dom : ℝ → ℝ := fun t ↦
    Set.indicator (Set.Ioc 0 r) (fun _ ↦ C₀ ^ 2) t +
      Set.indicator (Set.Ioi r) (fun u ↦ C₀ * C₁ * Real.exp r * Real.exp (-1 * u)) t
  have hint_a : IntegrableOn (Set.indicator (Set.Ioc 0 r) (fun _ ↦ C₀ ^ 2)) (Set.Ioi 0) :=
    ((integrableOn_const (C := C₀ ^ 2) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hint_b : IntegrableOn
      (Set.indicator (Set.Ioi r) (fun u ↦ C₀ * C₁ * Real.exp r * Real.exp (-1 * u)))
      (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ C₀ * C₁ * Real.exp r * Real.exp (-1 * u)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (C₀ * C₁ * Real.exp r)
    exact (h1.mono_set (Set.Ioi_subset_Ioi hr)).integrable_indicator measurableSet_Ioi
      |>.integrableOn
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := hint_a.add hint_b
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ), |airyAi (a - t) * airyAi (a + t)| ≤ dom t := by
    intro t (ht : 0 < t)
    dsimp only [dom]
    rw [abs_mul]
    rcases le_or_gt t r with htr | htr
    · have hmem : t ∈ Set.Ioc 0 r := ⟨ht, htr⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (by simp [htr]), add_zero, sq]
      exact mul_le_mul (hC₀ (a - t)) (hC₀ (a + t)) (abs_nonneg _) hC₀_pos.le
    · rw [Set.indicator_of_notMem (by simp [htr]), Set.indicator_of_mem (htr : t ∈ Set.Ioi r),
        zero_add]
      have hat : 0 ≤ a + t := by linarith [le_max_left (-a) (0 : ℝ)]
      calc |airyAi (a - t)| * |airyAi (a + t)|
          ≤ C₀ * (C₁ * Real.exp (-1 * (a + t))) :=
            mul_le_mul (hC₀ (a - t)) (hC₁ (a + t) hat) (abs_nonneg _) hC₀_pos.le
        _ ≤ C₀ * (C₁ * Real.exp (r - t)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by linarith [le_max_left (-a) (0 : ℝ)])) hC₁_pos.le)
              hC₀_pos.le
        _ = C₀ * C₁ * Real.exp r * Real.exp (-1 * t) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring_nf
  have hf_int_pos : IntegrableOn (fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) (Set.Ioi 0) := by
    refine hdom_int.mono'
      (by fun_prop : Continuous fun t : ℝ ↦
        |airyAi (a - t) * airyAi (a + t)|).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_abs]
    exact hpoint t ht
  refine ⟨hf_int_pos, ?_⟩
  have h1 : ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| ≤ ∫ t in Set.Ioi 0, dom t :=
    setIntegral_mono_on hf_int_pos hdom_int measurableSet_Ioi hpoint
  have hdom_eq : ∫ t in Set.Ioi 0, dom t = C₀ ^ 2 * r + C₀ * C₁ := by
    dsimp only [dom]
    rw [integral_add hint_a hint_b,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, Set.Ioi_inter_Ioi, max_eq_right hr,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr, sub_zero, mul_comm r]
    have hexp1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
        (f := fun u : ℝ ↦ -Real.exp (-u)) (f' := fun u : ℝ ↦ Real.exp (-u)) (m := 0)
        (fun u _ ↦ ((hasDerivAt_id u).neg.exp.neg).congr_deriv (by simp))
        ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
          (fun u _ ↦ by simp) measurableSet_Ioi)
        (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
    have hshift : ∫ u in Set.Ioi r, C₀ * C₁ * Real.exp r * Real.exp (-1 * u) = C₀ * C₁ := by
      rw [integral_const_mul]
      have hIoi := (MeasurePreserving.setIntegral_preimage_emb
        (measurePreserving_add_right volume r)
        (Homeomorph.addRight r).measurableEmbedding (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi r)).symm
      have hpre : (fun t : ℝ ↦ t + r) ⁻¹' Set.Ioi r = Set.Ioi 0 := by ext t; simp
      rw [hpre] at hIoi
      calc C₀ * C₁ * Real.exp r * ∫ u in Set.Ioi r, Real.exp (-1 * u)
          = C₀ * C₁ * Real.exp r * ∫ u in Set.Ioi r, Real.exp (-u) := by
            congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring_nf
        _ = C₀ * C₁ * Real.exp r * ∫ t in Set.Ioi 0, Real.exp (-(t + r)) := by rw [← hIoi]
        _ = C₀ * C₁ * Real.exp r * ∫ t in Set.Ioi 0, Real.exp (-r) * Real.exp (-t) := by
            congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            rw [← Real.exp_add]; congr 1; ring
        _ = C₀ * C₁ * (Real.exp r * Real.exp (-r)) * ∫ t in Set.Ioi 0, Real.exp (-t) := by
            rw [integral_const_mul]; ring
        _ = C₀ * C₁ := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, hexp1, mul_one]
    rw [hshift]
  exact h1.trans_eq hdom_eq

/-- Global uniform bound and linear-in-`max (-a) 0` $L^1$ bound for the shifted Airy product
`t ↦ Ai(a - t) * Ai(a + t)`. -/
theorem exists_integral_abs_airyAi_sub_mul_airyAi_add_le :
    ∃ M > 0, ∀ a : ℝ, ∫ t : ℝ, |airyAi (a - t) * airyAi (a + t)| ≤ M * (1 + max (-a) 0) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_airyAi_le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  refine ⟨max (2 * C₀ ^ 2) (2 * C₀ * C₁), by positivity, fun a ↦ ?_⟩
  set r : ℝ := max (-a) 0
  have hr : 0 ≤ r := le_max_right _ _
  obtain ⟨hf_int_pos, hpos_le⟩ :=
    integrableOn_abs_airyAi_sub_mul_airyAi_add_Ioi a C₀ C₁ hC₀_pos hC₀ hC₁_pos hC₁
  have hf_int_neg : IntegrableOn (fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) (Set.Iic 0) := by
    have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext t; simp
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) (s := Set.Ioi 0)
    rw [hpre] at hcomp
    have hIio : IntegrableOn (fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) (Set.Iio 0) :=
      (hcomp.mpr hf_int_pos).congr_fun
        (fun t _ ↦ by
          dsimp only [Function.comp_def]
          rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm])
        measurableSet_Iio
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hneg_eq : ∫ t in Set.Iic 0, |airyAi (a - t) * airyAi (a + t)| =
      ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| := by
    rw [integral_Iic_eq_integral_Iio]
    have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext t; simp
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) (Set.Ioi 0)
    rw [hpre] at hcomp
    calc ∫ t in Set.Iio 0, |airyAi (a - t) * airyAi (a + t)|
        = ∫ t in Set.Iio 0, |airyAi (a - (-t)) * airyAi (a + (-t))| := by
          refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
          rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
      _ = ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| := hcomp
  have hsplit : ∫ t : ℝ, |airyAi (a - t) * airyAi (a + t)| =
      2 * ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| := by
    calc ∫ t : ℝ, |airyAi (a - t) * airyAi (a + t)|
        = ∫ t in Set.univ, |airyAi (a - t) * airyAi (a + t)| := setIntegral_univ.symm
      _ = ∫ t in Set.Iic 0 ∪ Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| := by
            rw [Set.Iic_union_Ioi]
      _ = (∫ t in Set.Iic 0, |airyAi (a - t) * airyAi (a + t)|) +
            ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| :=
            setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int_neg hf_int_pos
      _ = 2 * ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| := by rw [hneg_eq]; ring
  calc ∫ t : ℝ, |airyAi (a - t) * airyAi (a + t)|
      = 2 * ∫ t in Set.Ioi 0, |airyAi (a - t) * airyAi (a + t)| := hsplit
    _ ≤ 2 * (C₀ ^ 2 * r + C₀ * C₁) := by linarith
    _ = 2 * C₀ ^ 2 * r + 2 * C₀ * C₁ := by ring
    _ ≤ max (2 * C₀ ^ 2) (2 * C₀ * C₁) * r + max (2 * C₀ ^ 2) (2 * C₀ * C₁) * 1 := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) ?_
        rw [mul_one]
        exact le_max_right (2 * C₀ ^ 2) (2 * C₀ * C₁)
    _ = max (2 * C₀ ^ 2) (2 * C₀ * C₁) * (1 + r) := by ring

/-- Integrability of `t ↦ Ai(a - t) * Ai(a + t)` on `ℝ` for every `a : ℝ`. -/
theorem integrable_airyAi_sub_mul_airyAi_add (a : ℝ) :
    Integrable (fun t : ℝ ↦ airyAi (a - t) * airyAi (a + t)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_airyAi_le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  obtain ⟨hf_abs_pos, _⟩ :=
    integrableOn_abs_airyAi_sub_mul_airyAi_add_Ioi a C₀ C₁ hC₀_pos hC₀ hC₁_pos hC₁
  have hpos : IntegrableOn (fun t : ℝ ↦ airyAi (a - t) * airyAi (a + t)) (Set.Ioi 0) :=
    hf_abs_pos.mono'
      (by fun_prop : Continuous fun t : ℝ ↦ airyAi (a - t) * airyAi (a + t)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs])
  have hneg : IntegrableOn (fun t : ℝ ↦ airyAi (a - t) * airyAi (a + t)) (Set.Iic 0) := by
    have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext t; simp
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun t : ℝ ↦ airyAi (a - t) * airyAi (a + t)) (s := Set.Ioi 0)
    rw [hpre] at hcomp
    have hIio : IntegrableOn (fun t : ℝ ↦ airyAi (a - t) * airyAi (a + t)) (Set.Iio 0) :=
      (hcomp.mpr hpos).congr_fun
        (fun t _ ↦ by
          dsimp only [Function.comp_def]
          rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm])
        measurableSet_Iio
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private def airyWignerKernel (a p δ u₁ w : ℝ) : ℂ :=
  Complex.exp (-(w : ℂ) ^ 2 +
    Complex.I * ((((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
      (((u₁ : ℂ) + (p : ℂ) + ((2 * Real.sqrt δ * w : ℝ) : ℂ) + Complex.I) ^ 3 / 3)) +
      (a : ℂ) * ((2 : ℂ) * (u₁ : ℂ) + (p : ℂ) + ((2 * Real.sqrt δ * w : ℝ) : ℂ) +
        (2 : ℂ) * Complex.I)))

private lemma norm_airyWignerKernel (a p δ u₁ w : ℝ) :
    ‖airyWignerKernel a p δ u₁ w‖ ≤
      Real.exp (2 / 3 - 2 * a) * (Real.exp (-u₁ ^ 2) * Real.exp (-w ^ 2)) := by
  dsimp only [airyWignerKernel]
  rw [Complex.norm_exp]
  have h1 := re_I_mul_cube_div_three_add_one u₁ a
  have h2 := re_I_mul_cube_div_three_add_one (u₁ + p + 2 * Real.sqrt δ * w) a
  have halg : -(w : ℂ) ^ 2 + Complex.I * ((((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
      ((u₁ : ℂ) + (p : ℂ) + ((2 * Real.sqrt δ * w : ℝ) : ℂ) + Complex.I) ^ 3 / 3) +
      (a : ℂ) * ((2 : ℂ) * (u₁ : ℂ) + (p : ℂ) + ((2 * Real.sqrt δ * w : ℝ) : ℂ) +
        (2 : ℂ) * Complex.I)) =
      (-(w : ℂ) ^ 2) +
        (Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 + (a : ℂ) * ((u₁ : ℂ) + Complex.I))) +
        (Complex.I * ((((u₁ + p + 2 * Real.sqrt δ * w : ℝ) : ℂ) + Complex.I) ^ 3 / 3 +
          (a : ℂ) * (((u₁ + p + 2 * Real.sqrt δ * w : ℝ) : ℂ) + Complex.I))) := by
    push_cast; ring
  have hre_w : (-(w : ℂ) ^ 2).re = -w ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [halg, Complex.add_re, Complex.add_re, hre_w, h1, h2]
  have hle : -w ^ 2 + (-u₁ ^ 2 + 1 / 3 - a) +
      (-(u₁ + p + 2 * Real.sqrt δ * w) ^ 2 + 1 / 3 - a) ≤
      (2 / 3 - 2 * a) + (-u₁ ^ 2 + -w ^ 2) := by
    linarith [sq_nonneg (u₁ + p + 2 * Real.sqrt δ * w)]
  calc Real.exp (-w ^ 2 + (-u₁ ^ 2 + 1 / 3 - a) +
        (-(u₁ + p + 2 * Real.sqrt δ * w) ^ 2 + 1 / 3 - a))
      ≤ Real.exp ((2 / 3 - 2 * a) + (-u₁ ^ 2 + -w ^ 2)) := Real.exp_le_exp.mpr hle
    _ = Real.exp (2 / 3 - 2 * a) * (Real.exp (-u₁ ^ 2) * Real.exp (-w ^ 2)) := by
        rw [Real.exp_add, Real.exp_add]

private lemma airyWigner_delta_rewrite (a p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t : ℝ, Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
      ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ)) =
      ((2 * Real.pi * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ q : ℝ × ℝ, airyWignerKernel a p δ q.1 q.2 := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let F : ℝ → ℝ × ℝ → ℂ := fun t u ↦
    Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ) +
      Complex.I * (((u.1 : ℂ) + Complex.I) ^ 3 / 3 +
        ((a - t : ℝ) : ℂ) * ((u.1 : ℂ) + Complex.I)) +
      Complex.I * (((u.2 : ℂ) + Complex.I) ^ 3 / 3 +
        ((a + t : ℝ) : ℂ) * ((u.2 : ℂ) + Complex.I)))
  have hF_norm (t u₁ u₂ : ℝ) :
      ‖F t (u₁, u₂)‖ = Real.exp (2 / 3 - 2 * a) * Real.exp (-δ * t ^ 2) *
        (Real.exp (-u₁ ^ 2) * Real.exp (-u₂ ^ 2)) := by
    dsimp only [F]
    rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hre0 : (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)).re = -δ * t ^ 2 := by
      have hid : -(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ) =
          ((-δ * t ^ 2 : ℝ) : ℂ) + ((-p * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hid, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    have hre1 := re_I_mul_cube_div_three_add_one u₁ (a - t)
    have hre2 := re_I_mul_cube_div_three_add_one u₂ (a + t)
    rw [Complex.add_re, Complex.add_re, hre0, hre1, hre2]
    ring
  have hu_int : Integrable (fun u : ℝ × ℝ ↦ Real.exp (-u.1 ^ 2) * Real.exp (-u.2 ^ 2))
      (volume.prod volume) :=
    integrable_exp_neg_sq'.mul_prod integrable_exp_neg_sq'
  have hprod_int : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    have ht_int : Integrable (fun t : ℝ ↦ Real.exp (-δ * t ^ 2)) := integrable_exp_neg_mul_sq hδ
    refine ((ht_int.mul_prod hu_int).const_mul (Real.exp (2 / 3 - 2 * a))).mono'
      ((by dsimp only [Function.uncurry, F]; fun_prop :
        Continuous fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        dsimp only [Function.uncurry]
        rw [hF_norm q.1 q.2.1 q.2.2]
        ring_nf; rfl)
  have hstep1 :
      (∫ t : ℝ, Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
        ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ)) =
        ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ t : ℝ, ∫ u : ℝ × ℝ, F t u := by
    trans ∫ t : ℝ, Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
        (ProbabilityTheory.airyContour 1 ((a - t : ℝ) : ℂ) *
          ProbabilityTheory.airyContour 1 ((a + t : ℝ) : ℂ))
    · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.ofReal_mul, ProbabilityTheory.airyContour_ofReal_eq_airyAi zero_lt_one (a - t),
        ProbabilityTheory.airyContour_ofReal_eq_airyAi zero_lt_one (a + t)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have heq1 : (∫ u₁ : ℝ, Complex.exp (Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
        ((a - t : ℝ) : ℂ) * ((u₁ : ℂ) + Complex.I)))) =
        (2 * Real.pi : ℂ) * ProbabilityTheory.airyContour 1 ((a - t : ℝ) : ℂ) := by
      rw [ProbabilityTheory.airyContour_def, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
      simp only [Complex.ofReal_one, mul_one]
    have heq2 : (∫ u₂ : ℝ, Complex.exp (Complex.I * (((u₂ : ℂ) + Complex.I) ^ 3 / 3 +
        ((a + t : ℝ) : ℂ) * ((u₂ : ℂ) + Complex.I)))) =
        (2 * Real.pi : ℂ) * ProbabilityTheory.airyContour 1 ((a + t : ℝ) : ℂ) := by
      rw [ProbabilityTheory.airyContour_def, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
      simp only [Complex.ofReal_one, mul_one]
    have hmul_prod : (∫ u : ℝ × ℝ, F t u) =
        Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
          ((∫ u₁ : ℝ, Complex.exp (Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
            ((a - t : ℝ) : ℂ) * ((u₁ : ℂ) + Complex.I)))) *
            ∫ u₂ : ℝ, Complex.exp (Complex.I * (((u₂ : ℂ) + Complex.I) ^ 3 / 3 +
              ((a + t : ℝ) : ℂ) * ((u₂ : ℂ) + Complex.I)))) := by
      rw [← integral_prod_mul (f := fun u₁ : ℝ ↦
          Complex.exp (Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
            ((a - t : ℝ) : ℂ) * ((u₁ : ℂ) + Complex.I))))
        (g := fun u₂ : ℝ ↦
          Complex.exp (Complex.I * (((u₂ : ℂ) + Complex.I) ^ 3 / 3 +
            ((a + t : ℝ) : ℂ) * ((u₂ : ℂ) + Complex.I)))),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [F]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [hmul_prod, heq1, heq2]
    symm
    field_simp [h2pi_ne]
  have hstep2 : (∫ t : ℝ, ∫ u : ℝ × ℝ, F t u) =
      ∫ u₁ : ℝ, ∫ u₂ : ℝ,
        (Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(((u₂ : ℂ) - (u₁ : ℂ) - (p : ℂ)) ^ 2 / (4 * (δ : ℂ))) +
            Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 + ((u₂ : ℂ) + Complex.I) ^ 3 / 3 +
              (a : ℂ) * ((u₁ : ℂ) + (u₂ : ℂ) + (2 : ℂ) * Complex.I))) := by
    trans ∫ u : ℝ × ℝ, ∫ t : ℝ, F t u
    · exact integral_integral_swap hprod_int
    trans ∫ u₁ : ℝ, ∫ u₂ : ℝ, ∫ t : ℝ, F t (u₁, u₂)
    · exact integral_prod (fun u : ℝ × ℝ ↦ ∫ t : ℝ, F t u) hprod_int.integral_prod_right
    refine integral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun u₂ ↦ ?_)
    have hid_t (t : ℝ) : F t (u₁, u₂) =
        Complex.exp (Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
          ((u₂ : ℂ) + Complex.I) ^ 3 / 3 +
          (a : ℂ) * ((u₁ : ℂ) + (u₂ : ℂ) + (2 : ℂ) * Complex.I))) *
          Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 +
            (Complex.I * ((u₂ : ℂ) - (u₁ : ℂ) - (p : ℂ))) * (t : ℂ) + 0) := by
      dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hid_t]
    rw [integral_const_mul, integral_cexp_quadratic (b := -(δ : ℂ)) (by simpa using hδ),
      neg_neg, zero_sub]
    have hpow : -((Complex.I * ((u₂ : ℂ) - (u₁ : ℂ) - (p : ℂ))) ^ 2 / (4 * -(δ : ℂ))) =
        -(((u₂ : ℂ) - (u₁ : ℂ) - (p : ℂ)) ^ 2 / (4 * (δ : ℂ))) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
      linear_combination ((u₂ : ℂ) - (u₁ : ℂ) - (p : ℂ)) ^ 2 * hI2
    rw [hpow, mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have h2sq : 0 < 2 * Real.sqrt δ := by positivity [Real.sqrt_pos.mpr hδ]
  have h_inner (u₁ : ℝ) :
      (∫ u₂ : ℝ, (Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((u₂ : ℂ) - (u₁ : ℂ) - (p : ℂ)) ^ 2 / (4 * (δ : ℂ))) +
          Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 + ((u₂ : ℂ) + Complex.I) ^ 3 / 3 +
            (a : ℂ) * ((u₁ : ℂ) + (u₂ : ℂ) + (2 : ℂ) * Complex.I)))) =
      (Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ) * ((2 * Real.sqrt δ : ℝ) : ℂ) *
        ∫ w : ℝ, airyWignerKernel a p δ u₁ w := by
    rw [integral_const_mul, mul_assoc]
    congr 1
    have hadd := integral_add_left_eq_self (μ := volume)
      (fun v : ℝ ↦ Complex.exp (-(((v : ℂ) - (u₁ : ℂ) - (p : ℂ)) ^ 2 / (4 * (δ : ℂ))) +
        Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 + ((v : ℂ) + Complex.I) ^ 3 / 3 +
          (a : ℂ) * ((u₁ : ℂ) + (v : ℂ) + (2 : ℂ) * Complex.I))))
      (u₁ + p)
    rw [← hadd]
    have hscale := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp (-((y : ℂ) ^ 2 / (4 * (δ : ℂ))) +
        Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
          ((y : ℂ) + (u₁ : ℂ) + (p : ℂ) + Complex.I) ^ 3 / 3 +
          (a : ℂ) * ((2 : ℂ) * (u₁ : ℂ) + (p : ℂ) + (y : ℂ) + (2 : ℂ) * Complex.I))))
      (2 * Real.sqrt δ)
    rw [abs_of_pos (inv_pos.mpr h2sq), Complex.real_smul, Complex.ofReal_inv] at hscale
    have hmul_scale := congrArg (((2 * Real.sqrt δ : ℝ) : ℂ) * ·) hscale
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h2sq.ne'), one_mul] at hmul_scale
    have htmp : (∫ y : ℝ, Complex.exp (-((y : ℂ) ^ 2 / (4 * (δ : ℂ))) +
        Complex.I * (((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
          ((y : ℂ) + (u₁ : ℂ) + (p : ℂ) + Complex.I) ^ 3 / 3 +
          (a : ℂ) * ((2 : ℂ) * (u₁ : ℂ) + (p : ℂ) + (y : ℂ) + (2 : ℂ) * Complex.I)))) =
        ((2 * Real.sqrt δ : ℝ) : ℂ) * ∫ w : ℝ, airyWignerKernel a p δ u₁ w := by
      rw [← hmul_scale]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only [airyWignerKernel]
      have hsq : (Real.sqrt δ : ℂ) ^ 2 = (δ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.le]
      congr 1; push_cast; rw [← hsq]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ).ne']
      ring
    rw [← htmp]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact congrArg Complex.exp (by push_cast; ring)
  have hG_int : Integrable (fun q : ℝ × ℝ ↦ airyWignerKernel a p δ q.1 q.2) (volume.prod volume) :=
    (hu_int.const_mul (Real.exp (2 / 3 - 2 * a))).mono'
      ((by dsimp only [airyWignerKernel]; fun_prop :
        Continuous fun q : ℝ × ℝ ↦ airyWignerKernel a p δ q.1 q.2).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ norm_airyWignerKernel a p δ q.1 q.2)
  rw [hstep1, hstep2]
  simp_rw [h_inner, integral_const_mul]
  rw [← integral_prod (fun q : ℝ × ℝ ↦ airyWignerKernel a p δ q.1 q.2) hG_int]
  have hsqrt_pow : ((Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ)) =
      ((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hδ.le)]
    norm_num
  rw [hsqrt_pow, Real.sqrt_div Real.pi_pos.le, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqd : (Real.sqrt δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ).ne'
  have hspi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hspi2 : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  push_cast; field_simp [hpi, hsqd, hspi]
  rw [hspi2]

private lemma airyWigner_delta_zero_eval (a p : ℝ) :
    ((2 * Real.pi * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ q : ℝ × ℝ, airyWignerKernel a p 0 q.1 q.2 =
      (((2 : ℝ) ^ (-1 / 3 : ℝ) *
        airyAi ((2 : ℝ) ^ (2 / 3 : ℝ) * a + (2 : ℝ) ^ (-4 / 3 : ℝ) * p ^ 2) : ℝ) : ℂ) := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let φ : ℝ → ℂ := fun u₁ ↦
    Complex.exp (Complex.I * ((((u₁ : ℂ) + Complex.I) ^ 3 / 3 +
      ((u₁ : ℂ) + (p : ℂ) + Complex.I) ^ 3 / 3) +
      (a : ℂ) * ((2 : ℂ) * (u₁ : ℂ) + (p : ℂ) + (2 : ℂ) * Complex.I)))
  have hsplit_q : ∫ q : ℝ × ℝ, airyWignerKernel a p 0 q.1 q.2 =
      (∫ u₁ : ℝ, φ u₁) * ∫ w : ℝ, Complex.exp (-(w : ℂ) ^ 2) := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only [airyWignerKernel, φ]
    rw [← Complex.exp_add]
    congr 1
    simp only [Real.sqrt_zero, mul_zero, zero_mul, Complex.ofReal_zero, add_zero]
    ring
  have hgauss : ∫ w : ℝ, Complex.exp (-(w : ℂ) ^ 2) = (Real.sqrt Real.pi : ℂ) := by
    have hg := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) 0 0
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    simpa using hg
  have hshift_p : ∫ u₁ : ℝ, φ u₁ =
      ∫ v : ℝ, Complex.exp (Complex.I *
        (2 * ((v : ℂ) + Complex.I) ^ 3 / 3 +
          ((2 * a + p ^ 2 / 2 : ℝ) : ℂ) * ((v : ℂ) + Complex.I))) := by
    have hadd := integral_add_left_eq_self (μ := volume) φ (-p / 2)
    rw [← hadd]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [φ]
    congr 1; push_cast; ring
  set η₁ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  set c₀ : ℝ := (2 : ℝ) ^ (-1 / 3 : ℝ)
  have hη₁_pos : 0 < η₁ := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  have hη₁_cube : η₁ ^ 3 = 2 := by
    rw [← Real.rpow_natCast]
    dsimp only [η₁]
    rw [← Real.rpow_mul zero_le_two]
    norm_num
  have hc₀_inv : c₀ = η₁⁻¹ := by
    dsimp only [c₀, η₁]
    rw [← Real.rpow_neg zero_le_two]
    norm_num
  have hc₀_mul_2 : (2 : ℝ) * c₀ = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [c₀]
    calc (2 : ℝ) * (2 : ℝ) ^ (-1 / 3 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) + (-1 / 3 : ℝ)) := (Real.rpow_add two_pos 1 (-1 / 3)).symm
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  have hc₀_half : (1 / 2 : ℝ) * c₀ = (2 : ℝ) ^ (-4 / 3 : ℝ) := by
    dsimp only [c₀]
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    norm_num
  have hrescale : (∫ v : ℝ, Complex.exp (Complex.I *
      (2 * ((v : ℂ) + Complex.I) ^ 3 / 3 +
        ((2 * a + p ^ 2 / 2 : ℝ) : ℂ) * ((v : ℂ) + Complex.I)))) =
      (c₀ : ℂ) * (2 * Real.pi : ℂ) *
        ProbabilityTheory.airyContour η₁
          (((2 : ℝ) ^ (2 / 3 : ℝ) * a + (2 : ℝ) ^ (-4 / 3 : ℝ) * p ^ 2 : ℝ) : ℂ) := by
    have hsc := Measure.integral_comp_mul_left
      (fun v : ℝ ↦ Complex.exp (Complex.I *
        (2 * ((v : ℂ) + Complex.I) ^ 3 / 3 +
          ((2 * a + p ^ 2 / 2 : ℝ) : ℂ) * ((v : ℂ) + Complex.I))))
      c₀
    rw [abs_of_pos (inv_pos.mpr hc₀_pos), Complex.real_smul, Complex.ofReal_inv] at hsc
    have hmul := congrArg ((c₀ : ℂ) * ·) hsc
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc₀_pos.ne'), one_mul] at hmul
    rw [← hmul, ProbabilityTheory.airyContour_def,
      mul_comm (c₀ : ℂ) (2 * Real.pi : ℂ), mul_assoc (2 * Real.pi : ℂ) (c₀ : ℂ),
      mul_left_comm (c₀ : ℂ) (2 * Real.pi : ℂ)⁻¹, ← mul_assoc (2 * Real.pi : ℂ),
      mul_inv_cancel₀ h2pi_ne, one_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    congr 2
    have hc0η : (c₀ : ℂ) * (η₁ : ℂ) = 1 := by
      rw [hc₀_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hη₁_pos.ne', Complex.ofReal_one]
    have hcube : (2 : ℂ) * ((c₀ : ℂ) * (y : ℂ) + Complex.I) ^ 3 =
        ((y : ℂ) + Complex.I * (η₁ : ℂ)) ^ 3 := by
      have hid : ((y : ℂ) + Complex.I * (η₁ : ℂ)) =
          (η₁ : ℂ) * ((c₀ : ℂ) * (y : ℂ) + Complex.I) := by
        rw [mul_add, ← mul_assoc, mul_comm (η₁ : ℂ) (c₀ : ℂ), hc0η, one_mul, mul_comm (η₁ : ℂ)]
      rw [hid, mul_pow, ← Complex.ofReal_pow, hη₁_cube]
      push_cast; ring
    have hlin : ((2 * a + p ^ 2 / 2 : ℝ) : ℂ) * ((c₀ : ℂ) * (y : ℂ) + Complex.I) =
        (((2 : ℝ) ^ (2 / 3 : ℝ) * a + (2 : ℝ) ^ (-4 / 3 : ℝ) * p ^ 2 : ℝ) : ℂ) *
          ((y : ℂ) + Complex.I * (η₁ : ℂ)) := by
      have h_eq : ((2 * a + p ^ 2 / 2 : ℝ) : ℂ) * (c₀ : ℂ) =
          (((2 : ℝ) ^ (2 / 3 : ℝ) * a + (2 : ℝ) ^ (-4 / 3 : ℝ) * p ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← hc₀_mul_2, ← hc₀_half]
        congr 1; ring
      have hid : ((c₀ : ℂ) * (y : ℂ) + Complex.I) =
          (c₀ : ℂ) * ((y : ℂ) + Complex.I * (η₁ : ℂ)) := by
        rw [mul_add, ← mul_assoc, mul_comm (c₀ : ℂ) Complex.I, mul_assoc, hc0η, mul_one]
      rw [hid, ← mul_assoc, h_eq]
    push_cast at hlin ⊢
    rw [hcube, hlin]
  rw [hsplit_q, hgauss, hshift_p, hrescale,
    ProbabilityTheory.airyContour_ofReal_eq_airyAi hη₁_pos]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hspi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast; field_simp [hpi, hspi]

/-- **Airy auto-Wigner / product-convolution Fourier integral**: for all `a, p : ℝ`,
`∫ t : ℝ, (Ai(a - t) * Ai(a + t) : ℂ) * cexp (-I * p * t)
= 2 ^ (-1 / 3) * Ai(2 ^ (2 / 3) * a + 2 ^ (-4 / 3) * p ^ 2)`. -/
theorem integral_airyAi_sub_mul_airyAi_add_exp (a p : ℝ) :
    ∫ t : ℝ, ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ) * Complex.exp (-Complex.I * p * t) =
      (((2 : ℝ) ^ (-1 / 3 : ℝ) *
        airyAi ((2 : ℝ) ^ (2 / 3 : ℝ) * a + (2 : ℝ) ^ (-4 / 3 : ℝ) * p ^ 2) : ℝ) : ℂ) := by
  have hint_ai := integrable_airyAi_sub_mul_airyAi_add a
  have hreg_lim : Tendsto (fun δ : ℝ ↦
      ∫ t : ℝ, Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
        ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t : ℝ, ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * p * t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ |airyAi (a - t) * airyAi (a + t)|) ?_ ?_ hint_ai.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
          ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      filter_upwards with t
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)).re = -δ * t ^ 2 := by
        have hid : -(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ) =
            ((-δ * t ^ 2 : ℝ) : ℂ) + ((-p * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hid, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
      rw [hre]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
    · filter_upwards with t
      have hc : Continuous fun δ : ℝ ↦
          Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2 - Complex.I * (p : ℂ) * (t : ℂ)) *
            ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ) := by fun_prop
      simpa [mul_comm] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hG_lim : Tendsto (fun δ : ℝ ↦ ((2 * Real.pi * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ q : ℝ × ℝ, airyWignerKernel a p δ q.1 q.2) (𝓝[>] (0 : ℝ))
      (𝓝 (((2 * Real.pi * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ q : ℝ × ℝ, airyWignerKernel a p 0 q.1 q.2)) := by
    refine tendsto_const_nhds.mul ?_
    have huw_int : Integrable (fun q : ℝ × ℝ ↦ Real.exp (2 / 3 - 2 * a) *
        (Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2))) (volume.prod volume) :=
      (integrable_exp_neg_sq'.mul_prod integrable_exp_neg_sq').const_mul _
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ huw_int ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      exact (by dsimp only [airyWignerKernel]; fun_prop :
        Continuous fun q : ℝ × ℝ ↦ airyWignerKernel a p δ q.1 q.2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ _
      exact Eventually.of_forall fun q ↦ norm_airyWignerKernel a p δ q.1 q.2
    · filter_upwards with q
      have hc : Continuous fun δ : ℝ ↦ airyWignerKernel a p δ q.1 q.2 := by
        dsimp only [airyWignerKernel]; fun_prop
      exact (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hre_lim := hG_lim.congr'
    (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (airyWigner_delta_rewrite a p hδ).symm)
  rw [airyWigner_delta_zero_eval a p] at hre_lim
  exact tendsto_nhds_unique hreg_lim hre_lim

/-- Zero-momentum specialization of the Airy auto-Wigner Fourier integral:
`∫ t : ℝ, Ai(a - t) * Ai(a + t) = 2 ^ (-1 / 3) * Ai(2 ^ (2 / 3) * a)`. -/
theorem integral_airyAi_sub_mul_airyAi_add (a : ℝ) :
    ∫ t : ℝ, airyAi (a - t) * airyAi (a + t) =
      (2 : ℝ) ^ (-1 / 3 : ℝ) * airyAi ((2 : ℝ) ^ (2 / 3 : ℝ) * a) := by
  have hc := integral_airyAi_sub_mul_airyAi_add_exp a 0
  have hcoe : (∫ t : ℝ, ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ)) =
      (((2 : ℝ) ^ (-1 / 3 : ℝ) * airyAi ((2 : ℝ) ^ (2 / 3 : ℝ) * a) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using hc
  have hcoe' : ((∫ t : ℝ, airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-1 / 3 : ℝ) * airyAi ((2 : ℝ) ^ (2 / 3 : ℝ) * a) : ℝ) : ℂ) := by
    trans ∫ t : ℝ, ((airyAi (a - t) * airyAi (a + t) : ℝ) : ℂ)
    · exact (integral_ofReal (𝕜 := ℂ)).symm
    · exact hcoe
  exact Complex.ofReal_injective hcoe'

/-! ### 2. Airy–Gaussian Convolution (Airy–Weierstrass Transform) -/

/-- Integrability of `ε ↦ exp (-ξ * ε ^ 2) * Ai(η - c * ε)` on `ℝ` for every `ξ > 0`. -/
theorem integrable_exp_neg_sq_mul_airyAi_sub {ξ : ℝ} (hξ : 0 < ξ) (η c : ℝ) :
    Integrable (fun ε : ℝ ↦ Real.exp (-ξ * ε ^ 2) * airyAi (η - c * ε)) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_abs_airyAi_le
  refine ((integrable_exp_neg_mul_sq hξ).const_mul C₀).mono'
    (by fun_prop : Continuous fun ε : ℝ ↦
      Real.exp (-ξ * ε ^ 2) * airyAi (η - c * ε)).aestronglyMeasurable
    (Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-ξ * ε ^ 2) * |airyAi (η - c * ε)| ≤ Real.exp (-ξ * ε ^ 2) * C₀ :=
        mul_le_mul_of_nonneg_left (hC₀ _) (Real.exp_pos _).le
    _ = C₀ * Real.exp (-ξ * ε ^ 2) := mul_comm _ _

/-- **Airy–Gaussian convolution formula**: for every `ξ > 0` and `η, c : ℝ`,
`∫ ε : ℝ, exp (-ξ * ε ^ 2) * Ai(η - c * ε)
= √(π / ξ) * exp (c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3)) * Ai(η + c ^ 4 / (16 * ξ ^ 2))`. -/
theorem integral_exp_neg_sq_mul_airyAi_sub {ξ : ℝ} (hξ : 0 < ξ) (η c : ℝ) :
    ∫ ε : ℝ, Real.exp (-ξ * ε ^ 2) * airyAi (η - c * ε) =
      Real.sqrt (Real.pi / ξ) *
        Real.exp (c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3)) *
        airyAi (η + c ^ 4 / (16 * ξ ^ 2)) := by
  let F : ℝ → ℝ → ℂ := fun ε t ↦
    Complex.exp (-((ξ : ℂ) * (ε : ℂ) ^ 2) +
      Complex.I * (((t : ℂ) + Complex.I) ^ 3 / 3 +
        ((η - c * ε : ℝ) : ℂ) * ((t : ℂ) + Complex.I)))
  have hF_norm (ε t : ℝ) :
      ‖F ε t‖ = Real.exp (1 / 3 - η) * Real.exp (-ξ * ε ^ 2 + c * ε) * Real.exp (-t ^ 2) := by
    dsimp only [F]
    rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hre0 : (-((ξ : ℂ) * (ε : ℂ) ^ 2)).re = -ξ * ε ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re, neg_mul]
    have hre1 := re_I_mul_cube_div_three_add_one t (η - c * ε)
    rw [Complex.add_re, hre0, hre1]
    ring
  have hε_int : Integrable (fun ε : ℝ ↦ Real.exp (-ξ * ε ^ 2 + c * ε)) := by
    refine (integrable_cexp_quadratic (b := (ξ : ℂ)) (by simpa using hξ) (c : ℂ) 0).norm.congr
      (Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    rw [Complex.norm_exp]
    congr 1
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, neg_mul]
    ring
  have hprod_int : Integrable (Function.uncurry F) (volume.prod volume) :=
    ((hε_int.mul_prod integrable_exp_neg_sq').const_mul (Real.exp (1 / 3 - η))).mono'
      ((by dsimp only [Function.uncurry, F]; fun_prop :
        Continuous fun q : ℝ × ℝ ↦ F q.1 q.2).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        dsimp only [Function.uncurry]
        rw [hF_norm q.1 q.2]
        ring_nf; rfl)
  set α : ℝ := c ^ 2 / (4 * ξ)
  have hη₁_pos : 0 < 1 + α := by positivity
  have hcoe_eq :
      ((∫ ε : ℝ, Real.exp (-ξ * ε ^ 2) * airyAi (η - c * ε) : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / ξ) *
          Real.exp (c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3)) *
          airyAi (η + c ^ 4 / (16 * ξ ^ 2)) : ℝ) : ℂ) := by
    trans ∫ ε : ℝ, ((Real.exp (-ξ * ε ^ 2) * airyAi (η - c * ε) : ℝ) : ℂ)
    · exact (integral_ofReal (𝕜 := ℂ)).symm
    calc (∫ ε : ℝ, ((Real.exp (-ξ * ε ^ 2) * airyAi (η - c * ε) : ℝ) : ℂ))
        = ∫ ε : ℝ, ((Real.exp (-ξ * ε ^ 2) : ℝ) : ℂ) *
            ProbabilityTheory.airyContour 1 ((η - c * ε : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
          dsimp only
          rw [Complex.ofReal_mul,
            ProbabilityTheory.airyContour_ofReal_eq_airyAi zero_lt_one (η - c * ε)]
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ ε : ℝ, ∫ t : ℝ, F ε t := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
          dsimp only
          rw [ProbabilityTheory.airyContour_def, mul_left_comm, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only [F]
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ∫ ε : ℝ, F ε t := by
          congr 1
          exact integral_integral_swap hprod_int
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (Real.pi / (ξ : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-((c : ℂ) ^ 2 / (4 * (ξ : ℂ))) * ((t : ℂ) + Complex.I) ^ 2 +
              Complex.I * (((t : ℂ) + Complex.I) ^ 3 / 3 + (η : ℂ) * ((t : ℂ) + Complex.I))) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          have hid_ε (ε : ℝ) : F ε t =
              Complex.exp (Complex.I * (((t : ℂ) + Complex.I) ^ 3 / 3 +
                (η : ℂ) * ((t : ℂ) + Complex.I))) *
                Complex.exp (-(ξ : ℂ) * (ε : ℂ) ^ 2 +
                  (-Complex.I * (c : ℂ) * ((t : ℂ) + Complex.I)) * (ε : ℂ) + 0) := by
            dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          simp_rw [hid_ε]
          rw [integral_const_mul, integral_cexp_quadratic (b := -(ξ : ℂ)) (by simpa using hξ),
            neg_neg, zero_sub]
          have hpow : -((-Complex.I * (c : ℂ) * ((t : ℂ) + Complex.I)) ^ 2 / (4 * -(ξ : ℂ))) =
              -((c : ℂ) ^ 2 / (4 * (ξ : ℂ))) * ((t : ℂ) + Complex.I) ^ 2 := by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            field_simp [Complex.ofReal_ne_zero.mpr hξ.ne']
            linear_combination (c : ℂ) ^ 2 * ((t : ℂ) + Complex.I) ^ 2 * hI2
          rw [hpow, mul_left_comm, ← Complex.exp_add]
          congr 2; ring
      _ = ((Real.sqrt (Real.pi / ξ) *
            Real.exp (c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3)) : ℝ) : ℂ) *
            ProbabilityTheory.airyContour (1 + α) ((η + c ^ 4 / (16 * ξ ^ 2) : ℝ) : ℂ) := by
          rw [integral_const_mul, ProbabilityTheory.airyContour_def]
          have hsqrt_pow : ((Real.pi / (ξ : ℂ)) ^ (1 / 2 : ℂ)) =
              ((Real.sqrt (Real.pi / ξ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_div, Real.sqrt_eq_rpow,
              Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hξ.le)]
            norm_num
          have h_int_eq :
              (∫ t : ℝ, Complex.exp (-((c : ℂ) ^ 2 / (4 * (ξ : ℂ))) * ((t : ℂ) + Complex.I) ^ 2 +
                Complex.I * (((t : ℂ) + Complex.I) ^ 3 / 3 + (η : ℂ) * ((t : ℂ) + Complex.I)))) =
              ((Real.exp (c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3)) : ℝ) : ℂ) *
                ∫ t : ℝ, Complex.exp (Complex.I *
                  (((t : ℂ) + Complex.I * ((1 + α : ℝ) : ℂ)) ^ 3 / 3 +
                    ((η + c ^ 4 / (16 * ξ ^ 2) : ℝ) : ℂ) *
                      ((t : ℂ) + Complex.I * ((1 + α : ℝ) : ℂ)))) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [Complex.ofReal_exp, ← Complex.exp_add]
            congr 1
            have hα_c : ((c : ℂ) ^ 2 / (4 * (ξ : ℂ))) = (α : ℂ) := by
              dsimp only [α]; push_cast; rfl
            have h1 : c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3) = α * η + 2 * α ^ 3 / 3 := by
              dsimp only [α]; field_simp [hξ.ne']; ring
            have h2 : η + c ^ 4 / (16 * ξ ^ 2) = η + α ^ 2 := by
              dsimp only [α]; field_simp [hξ.ne']; ring
            set Z : ℂ := (t : ℂ) + Complex.I * ((1 + α : ℝ) : ℂ)
            have hw : (t : ℂ) + Complex.I = Z - Complex.I * (α : ℂ) := by
              dsimp only [Z]; push_cast; ring
            rw [hα_c, hw, h1, h2]
            push_cast
            ring_nf
            simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
            ring
          rw [hsqrt_pow, h_int_eq, Complex.ofReal_mul]
          ring
      _ = ((Real.sqrt (Real.pi / ξ) *
            Real.exp (c ^ 2 * η / (4 * ξ) + c ^ 6 / (96 * ξ ^ 3)) *
            airyAi (η + c ^ 4 / (16 * ξ ^ 2)) : ℝ) : ℂ) := by
          rw [ProbabilityTheory.airyContour_ofReal_eq_airyAi hη₁_pos]
          push_cast; rfl
  exact Complex.ofReal_injective hcoe_eq

end Real
