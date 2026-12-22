module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cotangent Mellin Difference Integrals, Complex Gamma--Mellin, and Fourier-Power Integrals

This module develops three families of improper integrals on the positive half-line $(0, \infty)$:

1. **Cotangent Mellin difference integrals**: the unit-interval cotangent integral
   $\int_0^1 (t^c - t^{-c - 1}) / (1 - t)\,dt = \pi \cot(\pi c)$ for $-1 < c < 0$, the half-line
   difference integrals $\int_0^\infty (t^a - t^b) / (t - 1)\,dt = \pi(\cot(\pi b) - \cot(\pi a))$
   for $-1 < a, b < 0$ and
   $\int_0^\infty (t^{-a} - t^{-b}) / (t - 1)\,dt = \pi(\cot(\pi a) - \cot(\pi b))$ for
   $0 < a, b < 1$, together with a sharp non-integrability witness when $a < 0$ and $a \ne b$
   and concrete evaluations.
2. **Complex-parameter Gamma--Mellin integrals**: integrability and closed-form evaluation
   $\int_0^\infty u^{s - 1} e^{-z u^\alpha}\,du = \alpha^{-1} \Gamma(s / \alpha) z^{-s / \alpha}$
   for $\alpha > 0$, $\mathrm{Re}\,s > 0$, and $\mathrm{Re}\,z > 0$, proved on $(0, \infty)$ by
   change of variables and extended to the open right half-plane by analytic continuation.
3. **Complex and real Fourier-power improper integrals**: uniform integration-by-parts tail bounds,
   the Abelian limit
   $\lim_{R \to \infty} \int_0^R u^{-p - 1} e^{i u}\,du = \Gamma(-p) e^{-i \pi p / 2}$ for
   $-1 < p < 0$, the phase-shifted cosine Fourier-power integral, the cosine representation of
   $x_+^p$, uniform finite-interval bounds over $0 \le R_0 \le R_1$, and vanishing tail limits.

## Main declarations

* `Real.integrableOn_rpow_sub_rpow_div_one_sub_Ioo`,
  `Real.integral_rpow_sub_neg_sub_one_div_one_sub_Ioo`: integrability of
  $(t^a - t^b)/(1 - t)$ on $(0, 1)$ for $a, b > -1$ and Euler's cotangent integral on $(0, 1)$
  for $-1 < c < 0$.
* `Real.integrableOn_rpow_sub_rpow_div_sub_one_Ioi`,
  `Real.integral_rpow_sub_rpow_div_sub_one_Ioi`,
  `Real.integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi`,
  `Real.integral_neg_rpow_sub_neg_rpow_div_sub_one_Ioi`: integrability and closed forms of the
  cotangent Mellin difference integrals on $(0, \infty)$.
* `Real.not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_of_lt_zero`,
  `Real.not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_example`,
  `Real.integral_rpow_sub_rpow_div_sub_one_Ioi_neg_half_neg_quarter`: divergence sharpness outside
  the strip $(0, 1)$ and concrete evaluation witness at $(-1/2, -1/4)$.
* `Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi`,
  `Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi`: complex-parameter Gamma--Mellin integral on
  $(0, \infty)$ for $\alpha > 0$, $\mathrm{Re}\,s > 0$, and $\mathrm{Re}\,z > 0$.
* `Complex.norm_integral_rpow_mul_exp_I_mul_Ioc_le`,
  `Complex.tendsto_integral_rpow_mul_exp_I_mul_Ioc`: uniform oscillatory tail estimate and
  improper complex Fourier-power limit for $-1 < p < 0$.
* `Real.abs_integral_rpow_mul_cos_sub_Ioc_le`,
  `Real.abs_integral_rpow_mul_cos_sub_Ioc_le_uniform`,
  `Real.exists_uniform_bound_integral_rpow_mul_cos_sub_Ioc`,
  `Real.tendsto_tail_integral_rpow_mul_cos_sub_Ioc`,
  `Real.tendsto_integral_rpow_mul_cos_sub_Ioc`,
  `Real.tendsto_integral_rpow_mul_cos_sub_pos_part_Ioc`: real cosine Fourier-power tail bounds,
  uniform finite-interval bounds over $0 \le R_0 \le R_1$, vanishing tail limits, general
  phase-shifted evaluation, and the cosine representation of $x_+^p$.

## References

* Morris Ang, Xin Sun, Pu Yu, Zijie Zhuang, *Boundary touching probability and nested-path
  exponent for non-simple CLE*, arXiv:2401.15904 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Cotangent Mellin Difference Integrals on `(0, 1)` and `(0, ∞)` -/

namespace Real

private lemma rpow_le_max_half_one {ξ r : ℝ} (hξ₀ : (1 / 2 : ℝ) ≤ ξ) (hξ₁ : ξ ≤ 1) :
    ξ ^ r ≤ max ((1 / 2 : ℝ) ^ r) 1 := by
  by_cases hr : 0 ≤ r
  · exact (rpow_le_one (by linarith) hξ₁ hr).trans (le_max_right _ _)
  · push Not at hr
    exact (rpow_le_rpow_of_nonpos (by norm_num) hξ₀ hr.le).trans (le_max_left _ _)

private lemma abs_rpow_sub_rpow_div_one_sub_le {a b t : ℝ} (ht₀ : (1 / 2 : ℝ) ≤ t) (ht₁ : t < 1) :
    |(t ^ a - t ^ b) / (1 - t)| ≤
      |a| * max ((1 / 2 : ℝ) ^ (a - 1)) 1 + |b| * max ((1 / 2 : ℝ) ^ (b - 1)) 1 := by
  let g : ℝ → ℝ := fun u ↦ u ^ a - u ^ b
  have hcont : ContinuousOn g (Icc t 1) := by
    refine (ContinuousOn.rpow_const continuousOn_id
      fun u (hu : u ∈ Icc t 1) ↦ Or.inl (show u ≠ 0 by linarith [hu.1])).sub
      (ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc t 1) ↦ Or.inl (show u ≠ 0 by linarith [hu.1]))
  have hderiv : ∀ u ∈ Ioo t 1, HasDerivAt g (a * u ^ (a - 1) - b * u ^ (b - 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have ha : HasDerivAt (fun y : ℝ ↦ y ^ a) (a * u ^ (a - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hu0) (p := a)
    have hb : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * u ^ (b - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hu0) (p := b)
    exact ha.sub hb
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht₁ hcont hderiv
  have hg1 : g 1 = 0 := by simp [g]
  have heq : (t ^ a - t ^ b) / (1 - t) = -(a * ξ ^ (a - 1) - b * ξ ^ (b - 1)) := by
    have h1 : -((g 1 - g t) / (1 - t)) = (t ^ a - t ^ b) / (1 - t) := by
      rw [hg1]
      dsimp only [g]
      ring
    rw [← h1, hslope]
  rw [heq, abs_neg]
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hξ_half : (1 / 2 : ℝ) ≤ ξ := by linarith [hξ.1]
  calc |a * ξ ^ (a - 1) - b * ξ ^ (b - 1)|
      ≤ |a * ξ ^ (a - 1)| + |b * ξ ^ (b - 1)| := abs_sub _ _
    _ = |a| * ξ ^ (a - 1) + |b| * ξ ^ (b - 1) := by
        rw [abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hξ_pos _),
          abs_of_pos (rpow_pos_of_pos hξ_pos _)]
    _ ≤ |a| * max ((1 / 2 : ℝ) ^ (a - 1)) 1 + |b| * max ((1 / 2 : ℝ) ^ (b - 1)) 1 := by
        gcongr
        · exact rpow_le_max_half_one hξ_half hξ.2.le
        · exact rpow_le_max_half_one hξ_half hξ.2.le

/-- For `a > -1` and `b > -1`, `(t ^ a - t ^ b) / (1 - t)` is integrable on `(0, 1)`. -/
theorem integrableOn_rpow_sub_rpow_div_one_sub_Ioo {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (fun t : ℝ ↦ (t ^ a - t ^ b) / (1 - t)) (Ioo 0 1) := by
  have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
    ext t
    simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro ⟨h0, h1⟩
      by_cases h : t < 1 / 2
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨not_lt.mp h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hmeas : ∀ s ⊆ Ioo (0 : ℝ) 1, MeasurableSet s →
      AEStronglyMeasurable (fun t : ℝ ↦ (t ^ a - t ^ b) / (1 - t)) (volume.restrict s) := by
    intro s hs hm
    refine ContinuousOn.aestronglyMeasurable ?_ hm
    refine ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hs ht).1.ne').sub
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hs ht).1.ne')).div
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ sub_ne_zero.mpr (hs ht).2.ne'
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hpow_a : IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioo 0 (1 / 2)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).2 ha
    have hpow_b : IntegrableOn (fun t : ℝ ↦ t ^ b) (Ioo 0 (1 / 2)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).2 hb
    refine ((hpow_a.add hpow_b).const_mul 2).mono'
      (hmeas _ (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
    have h1 : |t ^ a - t ^ b| ≤ t ^ a + t ^ b := by
      calc |t ^ a - t ^ b| ≤ |t ^ a| + |t ^ b| := abs_sub _ _
        _ = t ^ a + t ^ b := by
            rw [abs_of_pos (rpow_pos_of_pos ht.1 _), abs_of_pos (rpow_pos_of_pos ht.1 _)]
    have h2 : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have hnonneg : 0 ≤ t ^ a + t ^ b :=
      add_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg ht.1.le _)
    calc |t ^ a - t ^ b| / (1 - t)
        ≤ (t ^ a + t ^ b) / (1 / 2) :=
          div_le_div₀ hnonneg h1 (by norm_num) h2
      _ = 2 * (t ^ a + t ^ b) := by ring
  · set M : ℝ := |a| * max ((1 / 2 : ℝ) ^ (a - 1)) 1 + |b| * max ((1 / 2 : ℝ) ^ (b - 1)) 1
    refine (integrableOn_const (C := M) (by simp)).mono'
      (hmeas _ (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) measurableSet_Ico) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs]
    exact abs_rpow_sub_rpow_div_one_sub_le ht.1 ht.2

private lemma integral_Ioo_zero_one_rpow {r : ℝ} (hr : -1 < r) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ r = (r + 1)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr)]
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [one_rpow, zero_rpow hr1, sub_zero, one_div]

private lemma sum_partial_cot_identity {c : ℝ} (hc0 : -1 < c) (hc1 : c < 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((c + (n : ℝ) + 1)⁻¹ - (-c + (n : ℝ))⁻¹) =
      1 / c + 1 / (c + ((N : ℝ) + 1)) +
        ∑ k ∈ Finset.range N, (1 / (c - ((k : ℝ) + 1)) + 1 / (c + ((k : ℝ) + 1))) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
      Finset.range_zero, Finset.sum_empty]
    have hc_ne : c ≠ 0 := hc1.ne
    have hc1_ne : c + 1 ≠ 0 := by linarith
    field_simp [hc_ne, hc1_ne]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    have h1 : (-c + ((N : ℝ) + 1))⁻¹ = -(1 / (c - ((N : ℝ) + 1))) := by
      have hne : c - ((N : ℝ) + 1) ≠ 0 := by linarith
      have hne' : -c + ((N : ℝ) + 1) ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    rw [h1]
    ring

private lemma ofReal_mem_integerComplement_of_Ioo {c : ℝ} (hc0 : -1 < c) (hc1 : c < 0) :
    (c : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have hnR : (n : ℝ) = c := by exact_mod_cast hn
  have h1 : (-1 : ℤ) < n := Int.cast_lt.mp (by simpa [Int.cast_neg, Int.cast_one] using hnR ▸ hc0)
  have h2 : n < 0 := Int.cast_lt.mp (by simpa using hnR ▸ hc1)
  omega

/-- **Euler's unit-interval cotangent integral**: for `-1 < c < 0`,
`∫ t in Ioo 0 1, (t ^ c - t ^ (-c - 1)) / (1 - t) = π * cot (π * c)`. -/
theorem integral_rpow_sub_neg_sub_one_div_one_sub_Ioo {c : ℝ} (hc0 : -1 < c) (hc1 : c < 0) :
    ∫ t in Ioo (0 : ℝ) 1, (t ^ c - t ^ (-c - 1)) / (1 - t) = π * cot (π * c) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ c - t ^ (-c - 1)) / (1 - t)) (Ioo 0 1) :=
    integrableOn_rpow_sub_rpow_div_one_sub_Ioo hc0 (by linarith)
  -- Partial sums of the geometric series `(1 - t)⁻¹ = ∑ t ^ n` converge to the integral by DCT.
  let F : ℕ → ℝ → ℝ := fun N t ↦ ∑ n ∈ Finset.range (N + 1), (t ^ (c + n) - t ^ (-c - 1 + n))
  have hF_eq : ∀ N : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1,
      F N t = (t ^ c - t ^ (-c - 1)) / (1 - t) * (1 - t ^ (N + 1)) := by
    intro N t ht
    have hgeom : (∑ n ∈ Finset.range (N + 1), t ^ n) * (1 - t) = 1 - t ^ (N + 1) := by
      have h := geom_sum_mul t (N + 1)
      linarith
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hsum : F N t = (t ^ c - t ^ (-c - 1)) * ∑ n ∈ Finset.range (N + 1), t ^ n := by
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [rpow_add ht.1, rpow_add ht.1, rpow_natCast]
      ring
    rw [hsum, div_mul_eq_mul_div, ← hgeom, ← mul_assoc, mul_div_cancel_right₀ _ h1t]
  have hF_tendsto_int :
      Tendsto (fun N : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, F N t) atTop
        (𝓝 (∫ t in Ioo (0 : ℝ) 1, (t ^ c - t ^ (-c - 1)) / (1 - t))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ |(t ^ c - t ^ (-c - 1)) / (1 - t)|) ?_ hint.abs ?_ ?_
    · intro N
      have hprod : AEStronglyMeasurable
          (fun t : ℝ ↦ (t ^ c - t ^ (-c - 1)) / (1 - t) * (1 - t ^ (N + 1)))
          (volume.restrict (Ioo 0 1)) :=
        hint.1.mul (by fun_prop)
      refine hprod.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hF_eq N t ht).symm
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hF_eq N t ht, Real.norm_eq_abs, abs_mul]
      have htn0 : 0 ≤ t ^ (N + 1) := pow_nonneg ht.1.le _
      have htn1 : t ^ (N + 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      rw [abs_of_nonneg (sub_nonneg.mpr htn1)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpow : Tendsto (fun N : ℕ ↦ t ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).comp (tendsto_add_atTop_nat 1)
      have hlim : Tendsto (fun N : ℕ ↦ (t ^ c - t ^ (-c - 1)) / (1 - t) * (1 - t ^ (N + 1)))
          atTop (𝓝 ((t ^ c - t ^ (-c - 1)) / (1 - t))) := by
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
            ((t ^ c - t ^ (-c - 1)) / (1 - t))
      exact hlim.congr fun N ↦ (hF_eq N t ht).symm
  -- Evaluate each partial sum integral termwise.
  have hF_eval : ∀ N : ℕ,
      ∫ t in Ioo (0 : ℝ) 1, F N t =
        ∑ n ∈ Finset.range (N + 1), ((c + (n : ℝ) + 1)⁻¹ - (-c + (n : ℝ))⁻¹) := by
    intro N
    dsimp only [F]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (c + (n : ℝ))) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
      have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-c - 1 + (n : ℝ))) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
      rw [integral_sub h1 h2, integral_Ioo_zero_one_rpow (by linarith),
        integral_Ioo_zero_one_rpow (by linarith)]
      congr 2; ring
    · intro n _
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (c + (n : ℝ))) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
      have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-c - 1 + (n : ℝ))) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
      exact h1.sub h2
  -- Pass to the limit via Mathlib's Mittag-Leffler cotangent series.
  have hcZ : (c : ℂ) ∈ Complex.integerComplement := ofReal_mem_integerComplement_of_Ioo hc0 hc1
  have hcot_C := tendsto_logDeriv_euler_cot_sub hcZ
  have hcot_R :
      Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (1 / (c - ((k : ℝ) + 1)) + 1 / (c + ((k : ℝ) + 1))))
        atTop (𝓝 (π * cot (π * c) - 1 / c)) := by
    have hre := (Complex.continuous_re.continuousAt.tendsto.comp hcot_C)
    have hrhs : (↑π * Complex.cot (↑π * (c : ℂ)) - 1 / (c : ℂ)).re = π * cot (π * c) - 1 / c := by
      have hcot_ofReal : Complex.cot ((π * c : ℝ) : ℂ) = ((cot (π * c) : ℝ) : ℂ) := by
        rw [Complex.cot_eq_cos_div_sin, cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_cos,
          Complex.ofReal_sin]
      rw [← Complex.ofReal_mul, hcot_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [hrhs] at hre
    refine hre.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : cotTerm (c : ℂ) k =
        (((1 / (c - ((k : ℝ) + 1)) + 1 / (c + ((k : ℝ) + 1))) : ℝ) : ℂ) := by
      simp only [cotTerm, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [hterm, Complex.ofReal_re]
  have htail : Tendsto (fun N : ℕ ↦ 1 / (c + ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ c + ((N : ℝ) + 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, F N t) atTop (𝓝 (π * cot (π * c))) := by
    have h := (tendsto_const_nhds (x := 1 / c)).add htail |>.add hcot_R
    rw [add_zero, add_sub_cancel] at h
    exact h.congr fun N ↦ by rw [hF_eval N, sum_partial_cot_identity hc0 hc1 N]
  exact tendsto_nhds_unique hF_tendsto_int hsum_tendsto

private lemma inv_image_Ioo_zero_one : (fun u : ℝ ↦ u⁻¹) '' Ioo 0 1 = Ioi 1 := by
  ext t
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact one_lt_inv₀ hu0 |>.mpr hu1
  · intro ht
    refine ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩

private lemma hasDerivWithinAt_inv_Ioo :
    ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) (Ioo 0 1) u :=
  fun _ hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt

/-- For `-1 < a < 0` and `-1 < b < 0`, `(t ^ a - t ^ b) / (t - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_sub_rpow_div_sub_one_Ioi {a b : ℝ} (ha0 : -1 < a) (ha1 : a < 0)
    (hb0 : -1 < b) (hb1 : b < 0) :
    IntegrableOn (fun t : ℝ ↦ (t ^ a - t ^ b) / (t - 1)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ ({1} ∪ Ioi 1) := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · intro ht
      rcases lt_trichotomy t 1 with h | rfl | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    · rintro (⟨ht, _⟩ | rfl | ht)
      · exact ht
      · exact zero_lt_one
      · exact zero_lt_one.trans ht
  have hsing : IntegrableOn (fun t : ℝ ↦ (t ^ a - t ^ b) / (t - 1)) {1} :=
    integrableOn_singleton (by simp) (by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union hsing ?_)
  · refine (integrableOn_rpow_sub_rpow_div_one_sub_Ioo hb0 ha0).congr_fun ?_ measurableSet_Ioo
    intro t (ht : t ∈ Ioo 0 1)
    dsimp only
    have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have h2 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
    field_simp [h1, h2]
    ring
  · rw [← inv_image_Ioo_zero_one,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hasDerivWithinAt_inv_Ioo (inv_injective.injOn)]
    refine (integrableOn_rpow_sub_rpow_div_one_sub_Ioo (by linarith : -1 < -a - 1)
      (by linarith : -1 < -b - 1)).congr_fun ?_ measurableSet_Ioo
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu.1
    have hu1 : u ≠ 1 := hu.2.ne
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), smul_eq_mul,
      inv_rpow hu0.le, inv_rpow hu0.le, ← rpow_neg hu0.le, ← rpow_neg hu0.le]
    have hpow_a : u ^ (-a - 1) = u ^ (-a) * u⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hu0, rpow_neg_one]
    have hpow_b : u ^ (-b - 1) = u ^ (-b) * u⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hu0, rpow_neg_one]
    rw [hpow_a, hpow_b]
    field_simp [hu0.ne', sub_ne_zero.mpr hu1.symm]

/-- **Cotangent Mellin difference integral**: for `-1 < a < 0` and `-1 < b < 0`,
`∫ t in Ioi 0, (t ^ a - t ^ b) / (t - 1) = π * (cot (π * b) - cot (π * a))`. -/
theorem integral_rpow_sub_rpow_div_sub_one_Ioi {a b : ℝ} (ha0 : -1 < a) (ha1 : a < 0)
    (hb0 : -1 < b) (hb1 : b < 0) :
    ∫ t in Ioi (0 : ℝ), (t ^ a - t ^ b) / (t - 1) = π * (cot (π * b) - cot (π * a)) := by
  have hint := integrableOn_rpow_sub_rpow_div_sub_one_Ioi ha0 ha1 hb0 hb1
  have h1 : IntegrableOn (fun t : ℝ ↦ (t ^ a - t ^ b) / (t - 1)) (Ioo 0 1) :=
    hint.mono_set (fun _ ht ↦ ht.1)
  have h2 : IntegrableOn (fun t : ℝ ↦ (t ^ a - t ^ b) / (t - 1)) (Ioi 1) :=
    hint.mono_set (fun _ ht ↦ zero_lt_one.trans ht)
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 1 ∪ Ioi 1 : Set ℝ) := by
    have hdiff : (Ioi (0 : ℝ) \ (Ioo 0 1 ∪ Ioi 1) : Set ℝ) = {1} := by
      ext t
      simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · intro ⟨ht, hnot⟩
        rcases lt_trichotomy t 1 with h | rfl | h
        · exact False.elim (hnot (Or.inl ⟨ht, h⟩))
        · rfl
        · exact False.elim (hnot (Or.inr h))
      · rintro rfl
        exact ⟨zero_lt_one, by norm_num⟩
    have hsub : (Ioo (0 : ℝ) 1 ∪ Ioi 1) ⊆ Ioi 0 :=
      union_subset (fun _ ht ↦ ht.1) (fun _ ht ↦ zero_lt_one.trans ht)
    rw [ae_eq_set]
    exact ⟨by rw [hdiff]; simp, by rw [sdiff_eq_empty.mpr hsub]; simp⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioi h1 h2]
  have hleft : ∫ t in Ioo (0 : ℝ) 1, (t ^ a - t ^ b) / (t - 1) =
      ∫ t in Ioo (0 : ℝ) 1, (t ^ b - t ^ a) / (1 - t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [← neg_sub (t ^ b) (t ^ a), ← neg_sub 1 t, neg_div_neg_eq]
  have hright : ∫ t in Ioi (1 : ℝ), (t ^ a - t ^ b) / (t - 1) =
      ∫ u in Ioo (0 : ℝ) 1, (u ^ (-a - 1) - u ^ (-b - 1)) / (1 - u) := by
    rw [← inv_image_Ioo_zero_one,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        hasDerivWithinAt_inv_Ioo (inv_injective.injOn)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hu1 : u ≠ 1 := hu.2.ne
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), smul_eq_mul,
      inv_rpow hu0.le, inv_rpow hu0.le, ← rpow_neg hu0.le, ← rpow_neg hu0.le]
    have hpow_a : u ^ (-a - 1) = u ^ (-a) * u⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hu0, rpow_neg_one]
    have hpow_b : u ^ (-b - 1) = u ^ (-b) * u⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hu0, rpow_neg_one]
    rw [hpow_a, hpow_b]
    field_simp [hu0.ne', sub_ne_zero.mpr hu1.symm]
  rw [hleft, hright, ← integral_add (integrableOn_rpow_sub_rpow_div_one_sub_Ioo hb0 ha0)
    (integrableOn_rpow_sub_rpow_div_one_sub_Ioo (by linarith) (by linarith))]
  have hcomb :
      ∫ t in Ioo (0 : ℝ) 1, ((t ^ b - t ^ a) / (1 - t) + (t ^ (-a - 1) - t ^ (-b - 1)) / (1 - t)) =
        (∫ t in Ioo (0 : ℝ) 1, (t ^ b - t ^ (-b - 1)) / (1 - t)) -
          ∫ t in Ioo (0 : ℝ) 1, (t ^ a - t ^ (-a - 1)) / (1 - t) := by
    rw [← integral_sub (integrableOn_rpow_sub_rpow_div_one_sub_Ioo hb0 (by linarith))
      (integrableOn_rpow_sub_rpow_div_one_sub_Ioo ha0 (by linarith))]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    ring
  rw [hcomb, integral_rpow_sub_neg_sub_one_div_one_sub_Ioo hb0 hb1,
    integral_rpow_sub_neg_sub_one_div_one_sub_Ioo ha0 ha1]
  ring

/-- For `0 < a < 1` and `0 < b < 1`, `(t ^ (-a) - t ^ (-b)) / (t - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun t : ℝ ↦ (t ^ (-a) - t ^ (-b)) / (t - 1)) (Ioi 0) :=
  integrableOn_rpow_sub_rpow_div_sub_one_Ioi (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Cotangent Mellin difference integral with negated exponents**: for `0 < a < 1` and
`0 < b < 1`, `∫ t in Ioi 0, (t ^ (-a) - t ^ (-b)) / (t - 1) = π * (cot (π * a) - cot (π * b))`. -/
theorem integral_neg_rpow_sub_neg_rpow_div_sub_one_Ioi {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    ∫ t in Ioi (0 : ℝ), (t ^ (-a) - t ^ (-b)) / (t - 1) = π * (cot (π * a) - cot (π * b)) := by
  rw [integral_rpow_sub_rpow_div_sub_one_Ioi (by linarith) (by linarith)
    (by linarith) (by linarith)]
  have hcot_neg (x : ℝ) : cot (-x) = -cot x := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_neg, sin_neg, div_neg]
  rw [mul_neg, mul_neg, hcot_neg, hcot_neg]
  ring

private lemma not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_of_lt {a b : ℝ}
    (ha : a < 0) (hab : a < b) :
    ¬ IntegrableOn (fun t : ℝ ↦ (t ^ (-a) - t ^ (-b)) / (t - 1)) (Ioi 0) := by
  intro hint
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (a - b)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hab) |>.congr fun t ↦ by rw [neg_sub]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_gt_atTop (1 : ℝ)))
  have hT_pos : 0 < T := zero_lt_one.trans (hT T le_rfl).2
  have hsub : Ioi T ⊆ Ioi (0 : ℝ) := fun t ht ↦ hT_pos.trans ht
  have hint_T : IntegrableOn (fun t : ℝ ↦ (t ^ (-a) - t ^ (-b)) / (t - 1)) (Ioi T) :=
    hint.mono_set hsub
  have hdom : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-a - 1)) (Ioi T) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-a - 1)) (Ioi T) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun t (ht : t ∈ Ioi T) ↦ Or.inl (hT_pos.trans ht).ne').const_mul (1 / 2)
    refine hint_T.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := (hT t ht.le).2
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hsmall : t ^ (a - b) < 1 / 2 := (hT t ht.le).1
    have hnum : (1 / 2 : ℝ) * t ^ (-a) ≤ t ^ (-a) - t ^ (-b) := by
      have htb : t ^ (-b) = t ^ (-a) * t ^ (a - b) := by
        rw [← rpow_add ht0]; congr 1; ring
      rw [htb]
      nlinarith [rpow_pos_of_pos ht0 (-a)]
    have hden : t - 1 ≤ t := by linarith
    have hpos_lhs : 0 ≤ (1 / 2 : ℝ) * t ^ (-a - 1) := by positivity
    have hpos_rhs : 0 ≤ (t ^ (-a) - t ^ (-b)) / (t - 1) :=
      div_nonneg (le_trans (by positivity) hnum) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos_lhs]
    calc (1 / 2 : ℝ) * t ^ (-a - 1)
        = (1 / 2 : ℝ) * t ^ (-a) / t := by
          rw [sub_eq_add_neg, rpow_add ht0, rpow_neg_one]; ring
      _ ≤ (t ^ (-a) - t ^ (-b)) / (t - 1) :=
          div_le_div₀ (le_trans (by positivity) hnum) hnum (by linarith) hden
  have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-a - 1)) (Ioi T) := by
    refine IntegrableOn.congr_fun (hdom.const_mul 2) (fun t _ ↦ ?_) measurableSet_Ioi
    change 2 * (1 / 2 * t ^ (-a - 1)) = t ^ (-a - 1)
    ring
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := T) (s := -a - 1) (by linarith) hpow_int

/-- **Divergence sharpness witness**: whenever `a < 0` and `a ≠ b`, the integrand
`t ↦ (t ^ (-a) - t ^ (-b)) / (t - 1)` fails to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_of_lt_zero {a b : ℝ}
    (ha : a < 0) (hab : a ≠ b) :
    ¬ IntegrableOn (fun t : ℝ ↦ (t ^ (-a) - t ^ (-b)) / (t - 1)) (Ioi 0) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_of_lt ha hlt
  · intro hint
    have hneg : IntegrableOn (fun t : ℝ ↦ (t ^ (-b) - t ^ (-a)) / (t - 1)) (Ioi 0) := by
      refine IntegrableOn.congr_fun hint.neg (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.neg_apply]
      ring
    exact not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_of_lt (hgt.trans ha) hgt hneg

/-- Concrete divergence sharpness witness at `a = -1/4` and `b = -1/2`. -/
theorem not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_example :
    ¬ IntegrableOn (fun t : ℝ ↦ (t ^ (-(-(1 / 4 : ℝ))) - t ^ (-(-(1 / 2 : ℝ)))) / (t - 1))
      (Ioi 0) :=
  not_integrableOn_neg_rpow_sub_neg_rpow_div_sub_one_Ioi_of_lt_zero (by norm_num) (by norm_num)

/-- Concrete evaluation witness: at `a = -1/2` and `b = -1/4`,
`∫ t in Ioi 0, (t ^ (-1/2) - t ^ (-1/4)) / (t - 1) = -π`. -/
theorem integral_rpow_sub_rpow_div_sub_one_Ioi_neg_half_neg_quarter :
    ∫ t in Ioi (0 : ℝ), (t ^ (-(1 / 2 : ℝ)) - t ^ (-(1 / 4 : ℝ))) / (t - 1) = -π := by
  rw [integral_rpow_sub_rpow_div_sub_one_Ioi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  have hcot1 : cot (π * -(1 / 4 : ℝ)) = -1 := by
    rw [show π * -(1 / 4 : ℝ) = -(π / 4) by ring, cot_eq_cos_div_sin, cos_neg, sin_neg,
      cos_pi_div_four, sin_pi_div_four, div_neg, div_self (by positivity)]
  have hcot2 : cot (π * -(1 / 2 : ℝ)) = 0 := by
    rw [show π * -(1 / 2 : ℝ) = -(π / 2) by ring, cot_eq_cos_div_sin, cos_neg, cos_pi_div_two,
      zero_div]
  rw [hcot1, hcot2]
  ring

end Real

/-! ### Part 2: Complex-Parameter Gamma--Mellin Integrals on `(0, ∞)` -/

namespace Complex

/-- For `α > 0`, `0 < s.re`, and `0 < z.re`, the complex-parameter Gamma--Mellin integrand
`u ↦ (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * z)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi {α : ℝ} {s z : ℂ} (hα : 0 < α)
    (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * z)) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (s.re - 1) * Real.exp (-z.re * u ^ α)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hα hz
  have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * z))
      (Ioi 0) := by
    refine (ContinuousOn.cpow_const continuous_ofReal.continuousOn
      fun u hu ↦ Or.inl (by simpa using hu)).mul ?_
    refine ContinuousOn.cexp (((ContinuousOn.cpow_const continuous_ofReal.continuousOn
      fun u hu ↦ Or.inl (by simpa using hu)).neg).mul continuousOn_const)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, norm_exp,
    ← ofReal_cpow hu.le α]
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [mul_comm (u ^ α) z.re]

private lemma integral_cpow_mul_exp_neg_rpow_mul_ofReal_Ioi {α r : ℝ} {s : ℂ} (hα : 0 < α)
    (hs : 0 < s.re) (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * (r : ℂ)) =
      ((α : ℂ)⁻¹) * Gamma (s / α) * (r : ℂ) ^ (-s / α) := by
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  -- Step 1: substitute `u = x ^ α⁻¹` via `integral_comp_rpow_Ioi_of_pos`.
  have hstep1 :
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * (r : ℂ)) =
        ((α : ℂ)⁻¹) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / α - 1) * exp (-(r : ℂ) * (x : ℂ)) := by
    rw [← integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * (r : ℂ))) hα_inv_pos,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [Complex.real_smul, ofReal_mul, ofReal_inv, ofReal_cpow hx.le (α⁻¹ - 1),
      ofReal_cpow hx.le α⁻¹]
    have hpow1 : ((x : ℂ) ^ ((α⁻¹ : ℝ) : ℂ)) ^ (s - 1) =
        (x : ℂ) ^ (((α⁻¹ : ℝ) : ℂ) * (s - 1)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
        cpow_def_of_ne_zero (exp_ne_zero _), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
      have hlog : log (exp (log (x : ℂ) * ((α⁻¹ : ℝ) : ℂ))) =
          log (x : ℂ) * ((α⁻¹ : ℝ) : ℂ) := by
        rw [← ofReal_log hx.le, ← ofReal_mul, ← ofReal_exp,
          ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
      rw [hlog]
      congr 1; ring
    have hpow2 : ((x : ℂ) ^ ((α⁻¹ : ℝ) : ℂ)) ^ (α : ℂ) = (x : ℂ) := by
      rw [← ofReal_cpow hx.le α⁻¹, ← ofReal_cpow (Real.rpow_pos_of_pos hx _).le α,
        ← Real.rpow_mul hx.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    rw [hpow1, hpow2]
    have hcomb : (x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) * (x : ℂ) ^ (((α⁻¹ : ℝ) : ℂ) * (s - 1)) =
        (x : ℂ) ^ (s / α - 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
      congr 1
      push_cast
      have hαC : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
      field_simp [hαC]
      ring
    calc ((α : ℂ)⁻¹ * (x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ)) *
            ((x : ℂ) ^ (((α⁻¹ : ℝ) : ℂ) * (s - 1)) * exp (-(x : ℂ) * (r : ℂ)))
        = (α : ℂ)⁻¹ * (((x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) *
            (x : ℂ) ^ (((α⁻¹ : ℝ) : ℂ) * (s - 1))) * exp (-(r : ℂ) * (x : ℂ))) := by
              rw [neg_mul, mul_comm (x : ℂ) (r : ℂ), ← neg_mul]; ring
      _ = (α : ℂ)⁻¹ * ((x : ℂ) ^ (s / α - 1) * exp (-(r : ℂ) * (x : ℂ))) := by rw [hcomb]
  -- Step 2: substitute `t = r * x` to recover `GammaIntegral (s / α)`.
  have hstep2 :
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / α - 1) * exp (-(r : ℂ) * (x : ℂ)) =
        Gamma (s / α) * (r : ℂ) ^ (-s / α) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (t : ℂ) ^ (s / α - 1) * exp (-(t : ℂ))) 0 hr
    rw [mul_zero, Complex.real_smul, ofReal_inv] at hcomp
    have hgamma : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / α - 1) * exp (-(t : ℂ)) = Gamma (s / α) := by
      have hsα : 0 < (s / (α : ℂ)).re := by
        rw [div_ofReal_re]
        exact div_pos hs hα
      rw [Gamma_eq_integral hsα, GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [ofReal_exp, ofReal_neg, mul_comm]
    rw [hgamma] at hcomp
    have hpull :
        ∫ x in Ioi (0 : ℝ), ((r * x : ℝ) : ℂ) ^ (s / α - 1) * exp (-((r * x : ℝ) : ℂ)) =
          (r : ℂ) ^ (s / α - 1) *
            ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / α - 1) * exp (-(r : ℂ) * (x : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [ofReal_mul, ofReal_mul_cpow hr.le, neg_mul, mul_assoc]
    rw [hpull] at hcomp
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hpow_ne : (r : ℂ) ^ (s / α - 1) ≠ 0 := by
      rw [cpow_def_of_ne_zero hrC]; exact exp_ne_zero _
    have hinv : ((r : ℂ) ^ (s / α - 1))⁻¹ * (r : ℂ)⁻¹ = (r : ℂ) ^ (-s / α) := by
      rw [← cpow_neg, ← cpow_neg_one, ← cpow_add _ _ hrC]
      congr 1; ring
    calc ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / α - 1) * exp (-(r : ℂ) * (x : ℂ))
        = ((r : ℂ) ^ (s / α - 1))⁻¹ *
            ((r : ℂ) ^ (s / α - 1) *
              ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / α - 1) * exp (-(r : ℂ) * (x : ℂ))) := by
          rw [inv_mul_cancel_left₀ hpow_ne]
      _ = ((r : ℂ) ^ (s / α - 1))⁻¹ * ((r : ℂ)⁻¹ * Gamma (s / α)) := by rw [hcomp]
      _ = Gamma (s / α) * (((r : ℂ) ^ (s / α - 1))⁻¹ * (r : ℂ)⁻¹) := by ring
      _ = Gamma (s / α) * (r : ℂ) ^ (-s / α) := by rw [hinv]
  rw [hstep1, hstep2, mul_assoc]

/-- **Complex-parameter Gamma--Mellin integral**: for `α > 0`, `0 < s.re`, and `0 < z.re`,
`∫ u in Ioi 0, (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * z) =
  ((α : ℂ)⁻¹) * Gamma (s / α) * z ^ (-s / α)`. -/
theorem integral_cpow_mul_exp_neg_rpow_mul_Ioi {α : ℝ} {s z : ℂ} (hα : 0 < α)
    (hs : 0 < s.re) (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * z) =
      ((α : ℂ)⁻¹) * Gamma (s / α) * z ^ (-s / α) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * w)
  let G : ℂ → ℂ := fun w ↦ ((α : ℂ)⁻¹) * Gamma (s / α) * w ^ (-s / α)
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  -- Analyticity of `F` on `U` via differentiation under the integral sign.
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w₀ (hw₀ : 0 < w₀.re)
    have hδ : 0 < w₀.re / 2 := half_pos hw₀
    let B : Set ℂ := Metric.ball w₀ (w₀.re / 2)
    have hB_re : ∀ w ∈ B, w₀.re / 2 < w.re := by
      intro w hw
      have hdist : |w.re - w₀.re| < w₀.re / 2 := by
        calc |w.re - w₀.re| = |(w - w₀).re| := by simp
          _ ≤ ‖w - w₀‖ := abs_re_le_norm _
          _ < w₀.re / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      linarith [(abs_lt.mp hdist).1]
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun w (u : ℝ) ↦ (u : ℂ) ^ (s - 1) * exp (-((u : ℂ) ^ (α : ℂ)) * w))
      (F' := fun w (u : ℝ) ↦
        (u : ℂ) ^ (s - 1) * (exp (-((u : ℂ) ^ (α : ℂ)) * w) * -((u : ℂ) ^ (α : ℂ))))
      (bound := fun u : ℝ ↦ u ^ (s.re + α - 1) * Real.exp (-(w₀.re / 2) * u ^ α))
      (Metric.ball_mem_nhds w₀ hδ)
      (by
        filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
        exact (integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi hα hs (hδ.trans (hB_re w hw))).1)
      (integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi hα hs hw₀)
      (by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (ContinuousOn.cpow_const continuous_ofReal.continuousOn
          fun u hu ↦ Or.inl (by simpa using hu)).mul ?_
        refine (ContinuousOn.cexp (((ContinuousOn.cpow_const continuous_ofReal.continuousOn
          fun u hu ↦ Or.inl (by simpa using hu)).neg).mul continuousOn_const)).mul
          ((ContinuousOn.cpow_const continuous_ofReal.continuousOn
            fun u hu ↦ Or.inl (by simpa using hu)).neg))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        intro w hw
        rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu,
          norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, ofReal_re, norm_exp,
          ← ofReal_cpow hu.le α]
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have hexp : Real.exp (-(u ^ α * w.re)) ≤ Real.exp (-(w₀.re / 2 * u ^ α)) := by
          refine Real.exp_le_exp.mpr ?_
          have hre := hB_re w hw
          have huα : 0 ≤ u ^ α := Real.rpow_nonneg hu.le α
          nlinarith
        calc u ^ (s.re - 1) * (Real.exp (-(u ^ α * w.re)) * u ^ α)
            = (u ^ (s.re - 1) * u ^ α) * Real.exp (-(u ^ α * w.re)) := by ring
          _ = u ^ (s.re + α - 1) * Real.exp (-(u ^ α * w.re)) := by
              rw [← Real.rpow_add hu]; congr 2; ring
          _ ≤ u ^ (s.re + α - 1) * Real.exp (-(w₀.re / 2 * u ^ α)) :=
              mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu.le _))
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hα hδ)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        intro w _
        have hlin : HasDerivAt (fun t : ℂ ↦ -((u : ℂ) ^ (α : ℂ)) * t)
            (-((u : ℂ) ^ (α : ℂ))) w := by
          simpa using (hasDerivAt_id w).const_mul (-((u : ℂ) ^ (α : ℂ)))
        exact (hlin.cexp).const_mul ((u : ℂ) ^ (s - 1)))
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  -- Analyticity of `G` on `U`.
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w₀ (hw₀ : 0 < w₀.re)
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (-s / α)) w₀ :=
      differentiableAt_id.cpow_const (Or.inl hw₀)
    exact (hpow.const_mul _).differentiableWithinAt
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  -- Agreement along positive reals accumulating at `1 ∈ U`.
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hmem_clos : (1 : ℂ) ∈ closure ({w : ℂ | F w = G w} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact integral_cpow_mul_exp_neg_rpow_mul_ofReal_Ioi hα hs (by linarith)
    · simp only [mem_singleton_iff]
      intro h
      have hR : (1 + ε / 2 : ℝ) = 1 := by exact_mod_cast h
      linarith
    · rw [dist_comm, Complex.dist_eq]
      have hsub : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  exact hF_ana.eqOn_of_preconnected_of_mem_closure hG_ana hU_preconn h1U hmem_clos hz

/-! ### Part 3: Oscillatory Tail Bounds and Complex Fourier-Power Limit -/

/-- Master integration-by-parts tail estimate for damped or undamped oscillatory power integrals:
for `-1 < p < 0`, `ε ≥ 0`, `ω ≠ 0`, and `0 < R₀ ≤ R₁`,
`‖∫ u in Ioc R₀ R₁, (u : ℂ) ^ (-p - 1) * exp ((-(ε : ℂ) + I * ω) * u)‖ ≤
  2 * R₀ ^ (-p - 1) * Real.exp (-ε * R₀) / |ω|`. -/
private lemma norm_integral_rpow_mul_exp_damped_Ioc_le {p ε ω R₀ R₁ : ℝ}
    (hp₀ : -1 < p) (_hp₁ : p < 0) (hε : 0 ≤ ε) (hω : ω ≠ 0) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    ‖∫ u in Ioc R₀ R₁,
        (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * exp ((-(ε : ℂ) + I * (ω : ℂ)) * (u : ℂ))‖ ≤
      2 * R₀ ^ (-p - 1) * Real.exp (-ε * R₀) / |ω| := by
  let a : ℝ → ℝ := fun u ↦ u ^ (-p - 1) * Real.exp (-ε * u)
  let a' : ℝ → ℝ := fun u ↦ ((-p - 1) * u ^ (-p - 2) - ε * u ^ (-p - 1)) * Real.exp (-ε * u)
  let u_fn : ℝ → ℂ := fun u ↦ (a u : ℂ)
  let u'_fn : ℝ → ℂ := fun u ↦ (a' u : ℂ)
  let v_fn : ℝ → ℂ := fun u ↦ exp (I * (ω : ℂ) * (u : ℂ)) / (I * (ω : ℂ))
  let v'_fn : ℝ → ℂ := fun u ↦ exp (I * (ω : ℂ) * (u : ℂ))
  have hiω : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hω)
  have hnorm_v : ∀ u : ℝ, ‖v_fn u‖ = |ω|⁻¹ := by
    intro u
    dsimp only [v_fn]
    rw [norm_div, norm_exp, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    have hre : (I * (ω : ℂ) * (u : ℂ)).re = 0 := by
      rw [mul_assoc, ← ofReal_mul, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [hre, Real.exp_zero, one_div]
  have ha_deriv : ∀ u ∈ Icc R₀ R₁, HasDerivAt a (a' u) u := by
    intro u hu
    have hu0 : 0 < u := hR₀.trans_le hu.1
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-p - 1)) ((-p - 1) * u ^ (-p - 2)) u := by
      have h := (hasDerivAt_id u).rpow_const (p := -p - 1) (Or.inl hu0.ne')
      simpa [show -p - 1 - 1 = -p - 2 by ring] using h
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-ε * t)) (Real.exp (-ε * u) * -ε) u := by
      simpa using ((hasDerivAt_id u).const_mul (-ε)).exp
    convert h1.mul h2 using 1
    dsimp only [a']
    ring
  have hu_deriv : ∀ u ∈ Icc R₀ R₁, HasDerivAt u_fn (u'_fn u) u := fun u hu ↦
    (ha_deriv u hu).ofReal_comp
  have hv_deriv : ∀ u : ℝ, HasDerivAt v_fn (v'_fn u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ I * (ω : ℂ) * (t : ℂ)) (I * (ω : ℂ)) u := by
      simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul (I * (ω : ℂ))
    have h2 := (h1.cexp).div_const (I * (ω : ℂ))
    convert h2 using 1
    dsimp only [v'_fn]
    rw [mul_div_cancel_right₀ _ hiω]
  have hrew : ∫ u in Ioc R₀ R₁,
      (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * exp ((-(ε : ℂ) + I * (ω : ℂ)) * (u : ℂ)) =
      ∫ u in R₀..R₁, u_fn u * v'_fn u := by
    rw [intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := hR₀.trans hu.1
    dsimp only [u_fn, a, v'_fn]
    rw [ofReal_mul, ofReal_cpow hu0.le (-p - 1), ofReal_exp, ofReal_mul, ofReal_neg,
      add_mul, exp_add]
    ring
  have ha'_cont : ContinuousOn a' (Icc R₀ R₁) := by
    refine (((ContinuousOn.rpow_const continuousOn_id
      fun u (hu : u ∈ Icc R₀ R₁) ↦ Or.inl (hR₀.trans_le hu.1).ne').const_mul _).sub
      ((ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc R₀ R₁) ↦ Or.inl (hR₀.trans_le hu.1).ne').const_mul _)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hu'_int : IntervalIntegrable u'_fn volume R₀ R₁ :=
    (continuous_ofReal.comp_continuousOn ha'_cont).intervalIntegrable_of_Icc hR
  have hv'_int : IntervalIntegrable v'_fn volume R₀ R₁ :=
    (Continuous.cexp ((continuous_const.mul continuous_ofReal))).intervalIntegrable R₀ R₁
  have hibp : ∫ u in R₀..R₁, u_fn u * v'_fn u =
      u_fn R₁ * v_fn R₁ - u_fn R₀ * v_fn R₀ - ∫ u in R₀..R₁, u'_fn u * v_fn u := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun u hu ↦ (hu_deriv u (by rwa [uIcc_of_le hR] at hu)).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hv_deriv u).continuousAt.continuousWithinAt)
      (fun u hu ↦ hu_deriv u ⟨(min_eq_left hR ▸ hu.1).le, (max_eq_right hR ▸ hu.2).le⟩)
      (fun u _ ↦ hv_deriv u) hu'_int hv'_int
  -- Since `a' u ≤ 0` on `[R₀, R₁]`, `∫ |a'| = a R₀ - a R₁`.
  have ha'_nonpos : ∀ u ∈ Icc R₀ R₁, a' u ≤ 0 := by
    intro u hu
    have hu0 : 0 < u := hR₀.trans_le hu.1
    have h1 : (-p - 1) * u ^ (-p - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hu0.le _)
    have h2 : 0 ≤ ε * u ^ (-p - 1) := mul_nonneg hε (Real.rpow_nonneg hu0.le _)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hint_bound : ‖∫ u in R₀..R₁, u'_fn u * v_fn u‖ ≤ (a R₀ - a R₁) / |ω| := by
    have hle : ‖∫ u in R₀..R₁, u'_fn u * v_fn u‖ ≤ ∫ u in R₀..R₁, (-a' u) * |ω|⁻¹ := by
      calc ‖∫ u in R₀..R₁, u'_fn u * v_fn u‖
          ≤ ∫ u in R₀..R₁, ‖u'_fn u * v_fn u‖ :=
            intervalIntegral.norm_integral_le_integral_norm hR
        _ = ∫ u in R₀..R₁, (-a' u) * |ω|⁻¹ := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le hR] at hu
            rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonpos (ha'_nonpos u hu), hnorm_v]
    have hftc : ∫ u in R₀..R₁, (-a' u) = a R₀ - a R₁ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ -a u) (f' := fun u ↦ -a' u)
        (fun u hu ↦ (ha_deriv u (by rwa [uIcc_of_le hR] at hu)).neg)
        (ha'_cont.neg.intervalIntegrable_of_Icc hR)
      linarith
    rw [intervalIntegral.integral_mul_const, hftc, ← div_eq_mul_inv] at hle
    exact hle
  have ha_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ a u :=
    mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have hR₁_pos : 0 < R₁ := hR₀.trans_le hR
  rw [hrew, hibp]
  calc ‖u_fn R₁ * v_fn R₁ - u_fn R₀ * v_fn R₀ - ∫ u in R₀..R₁, u'_fn u * v_fn u‖
      ≤ ‖u_fn R₁ * v_fn R₁ - u_fn R₀ * v_fn R₀‖ + ‖∫ u in R₀..R₁, u'_fn u * v_fn u‖ :=
        norm_sub_le _ _
    _ ≤ (‖u_fn R₁ * v_fn R₁‖ + ‖u_fn R₀ * v_fn R₀‖) + (a R₀ - a R₁) / |ω| := by
        gcongr
        exact norm_sub_le _ _
    _ = a R₁ / |ω| + a R₀ / |ω| + (a R₀ - a R₁) / |ω| := by
        rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (ha_nonneg R₁ hR₁_pos),
          Real.norm_of_nonneg (ha_nonneg R₀ hR₀), hnorm_v, hnorm_v, ← div_eq_mul_inv,
          ← div_eq_mul_inv]
    _ = 2 * R₀ ^ (-p - 1) * Real.exp (-ε * R₀) / |ω| := by
        dsimp only [a]; ring

/-- **Oscillatory complex Fourier-power tail bound**: for `-1 < p < 0`, `ω ≠ 0`, and
`0 < R₀ ≤ R₁`,
`‖∫ u in Ioc R₀ R₁, (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * exp (I * (ω * u))‖ ≤
  2 * R₀ ^ (-p - 1) / |ω|`. -/
theorem norm_integral_rpow_mul_exp_I_mul_Ioc_le {p ω R₀ R₁ : ℝ} (hp₀ : -1 < p) (hp₁ : p < 0)
    (hω : ω ≠ 0) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    ‖∫ u in Ioc R₀ R₁, (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * exp (I * (ω * u))‖ ≤
      2 * R₀ ^ (-p - 1) / |ω| := by
  have h := norm_integral_rpow_mul_exp_damped_Ioc_le hp₀ hp₁ le_rfl hω hR₀ hR
  simp only [ofReal_zero, neg_zero, zero_add, zero_mul, Real.exp_zero, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [mul_assoc]

private lemma integrableOn_rpow_mul_exp_I_mul_Ioc {p R : ℝ} (hp₁ : p < 0) (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u)) (Ioc 0 R) := by
  have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1)) (Ioc 0 R) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by linarith)
  refine hpow.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact (ContinuousOn.cpow_const continuous_ofReal.continuousOn
      fun u hu ↦ Or.inl (by simpa using hu.1)).mul
      (Continuous.cexp (continuous_const.mul continuous_ofReal)).continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu.1, norm_exp]
    have hre : (I * (u : ℂ)).re = 0 := by simp [mul_re]
    rw [hre, Real.exp_zero, mul_one]
    simp

private lemma norm_integral_rpow_mul_exp_damped_Ioi_le {p ε R₀ : ℝ} (hp₀ : -1 < p) (hp₁ : p < 0)
    (hε : 0 < ε) (hR₀ : 0 < R₀)
    (hdamped_int : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))) (Ioi 0)) :
    ‖∫ u in Ioi R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))‖ ≤
      2 * R₀ ^ (-p - 1) := by
  have hlim_tail :
      Tendsto (fun R₁ : ℝ ↦
          ∫ u in Ioc R₀ R₁, (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ)))
        atTop (𝓝 (∫ u in Ioi R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ)))) :=
    intervalIntegral_tendsto_integral_Ioi R₀
      (hdamped_int.mono_set (fun _ hu ↦ hR₀.trans hu)) tendsto_id
      |>.congr' (by
        filter_upwards [eventually_ge_atTop R₀] with R₁ hR₁
        exact intervalIntegral.integral_of_le hR₁)
  refine le_of_tendsto hlim_tail.norm ?_
  filter_upwards [eventually_ge_atTop R₀] with R₁ hR₁
  have h := norm_integral_rpow_mul_exp_damped_Ioc_le hp₀ hp₁ hε.le one_ne_zero hR₀ hR₁
  rw [abs_one, div_one] at h
  have hexp_le : Real.exp (-ε * R₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hle : 2 * R₀ ^ (-p - 1) * Real.exp (-ε * R₀) ≤ 2 * R₀ ^ (-p - 1) :=
    mul_le_of_le_one_right (by positivity) hexp_le
  refine le_trans (le_of_eq ?_) (h.trans hle)
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  push_cast; simp

private lemma norm_integral_rpow_mul_exp_I_sub_damped_Ioc_le {p ε R₀ : ℝ} (hp₁ : p < 0)
    (hε : 0 < ε) (hR₀ : 0 < R₀)
    (hdamped_int : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))) (Ioi 0)) :
    ‖(∫ u in Ioc 0 R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u)) -
      ∫ u in Ioc 0 R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))‖ ≤
      ε * (R₀ ^ (1 - p) / (1 - p)) := by
  have hlocal := integrableOn_rpow_mul_exp_I_mul_Ioc hp₁ hR₀
  rw [← integral_sub hlocal (hdamped_int.mono_set (fun _ hu ↦ hu.1))]
  have hpow_int : IntegrableOn (fun u : ℝ ↦ ε * u ^ (-p)) (Ioc 0 R₀) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hR₀).2 (by linarith)).const_mul ε
  calc ‖∫ u in Ioc 0 R₀, ((u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u) -
          (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ)))‖
      ≤ ∫ u in Ioc 0 R₀, ‖(u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u) -
          (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioc 0 R₀, ε * u ^ (-p) := by
        refine setIntegral_mono_on
          ((hlocal.sub (hdamped_int.mono_set (fun _ hu ↦ hu.1))).norm)
          hpow_int measurableSet_Ioc fun u hu ↦ ?_
        have hu0 : 0 < u := hu.1
        have hfac : (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u) -
            (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ)) =
            (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u) * (((1 - Real.exp (-ε * u) : ℝ) : ℂ)) := by
          rw [add_mul, exp_add, ofReal_sub, ofReal_one, ofReal_exp, ofReal_mul, ofReal_neg]
          ring
        rw [hfac, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu0, norm_exp, norm_real,
          Real.norm_eq_abs]
        have hre : (I * (u : ℂ)).re = 0 := by simp [mul_re]
        rw [hre, Real.exp_zero, mul_one]
        have h1e : 0 ≤ 1 - Real.exp (-ε * u) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        have hle : 1 - Real.exp (-ε * u) ≤ ε * u := by
          linarith [Real.add_one_le_exp (-ε * u)]
        rw [abs_of_nonneg h1e]
        simp only [sub_re, neg_re, ofReal_re, one_re]
        calc u ^ (-p - 1) * (1 - Real.exp (-ε * u))
            ≤ u ^ (-p - 1) * (ε * u) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
          _ = ε * u ^ (-p) := by
              rw [mul_left_comm, ← Real.rpow_add_one hu0.ne', sub_add_cancel]
    _ = ε * (R₀ ^ (1 - p) / (1 - p)) := by
        rw [← intervalIntegral.integral_of_le hR₀.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), show -p + 1 = 1 - p by ring,
          Real.zero_rpow (by linarith), sub_zero]

/-- **Complex Fourier-power improper integral**: for `-1 < p < 0`,
`∫ u in Ioc 0 R, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u)` converges as `R → ∞` to
`Gamma (-p) * exp (-I * π * p / 2)`. -/
theorem tendsto_integral_rpow_mul_exp_I_mul_Ioc {p : ℝ} (hp₀ : -1 < p) (hp₁ : p < 0) :
    Tendsto (fun R : ℝ ↦ ∫ u in Ioc 0 R, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u))
      atTop (𝓝 (Gamma (-p) * exp (-I * Real.pi * p / 2))) := by
  set L : ℂ := Gamma (-p) * exp (-I * Real.pi * p / 2)
  -- Identify the limit of `Gamma (-p) * (ε - I) ^ p` as `ε → 0⁺`.
  have hnegI_pow : (-I : ℂ) ^ (p : ℂ) = exp (-I * Real.pi * p / 2) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
    congr 1; ring
  have hlim_eps :
      Tendsto (fun ε : ℝ ↦ Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ)) (𝓝[>] 0) (𝓝 L) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ Gamma (-p) * z ^ (p : ℂ)) (-I) :=
      (continuousAt_cpow_const (Or.inr (by simp))).const_mul _
    have harg : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - I) (𝓝[>] 0) (𝓝 (-I)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      simpa using h0.sub tendsto_const_nhds
    simpa [L, hnegI_pow, Function.comp_def] using hcont.tendsto.comp harg
  -- Use the ε/4 argument with the uniform IBP tail bound.
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη4 : 0 < η / 4 := by linarith
  -- Choose `R₀ > 0` so that `2 * R₀ ^ (-p - 1) < η / 4`.
  have htail_lim : Tendsto (fun R : ℝ ↦ 2 * R ^ (-p - 1)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by linarith : 0 < p + 1)
    simpa [show -(p + 1) = -p - 1 by ring] using h.const_mul 2
  obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ 2 * R₀ ^ (-p - 1) < η / 4 := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((htail_lim.eventually (gt_mem_nhds hη4)).and (eventually_gt_atTop (0 : ℝ)))
    exact ⟨R, (hR R le_rfl).2, (hR R le_rfl).1⟩
  -- Choose `ε > 0` small enough for the Gamma-limit and finite-interval damping errors.
  have hev_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      dist (Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ)) L < η / 4 ∧
        ε * (R₀ ^ (1 - p) / (1 - p)) < η / 4 ∧ 0 < ε := by
    have h1 := hlim_eps.eventually (Metric.ball_mem_nhds L hη4)
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (R₀ ^ (1 - p) / (1 - p)) < η / 4 := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε * (R₀ ^ (1 - p) / (1 - p))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
          (R₀ ^ (1 - p) / (1 - p))
      exact h0.eventually (gt_mem_nhds hη4)
    exact (h1.and (h2.and self_mem_nhdsWithin)).mono fun ε ⟨ha, hb, hc⟩ ↦ ⟨ha, hb, hc⟩
  obtain ⟨ε, hε_lim, hε_damp, hε_pos⟩ := hev_eps.exists
  -- Evaluate the damped full half-line integral via `integral_cpow_mul_exp_neg_rpow_mul_Ioi`.
  have hdamped_int :
      IntegrableOn
        (fun u : ℝ ↦ (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))) (Ioi 0) := by
    have h := integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) (s := -(p : ℂ))
      (z := (ε : ℂ) - I) one_pos (by simp [hp₁]) (by simp [hε_pos])
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [ofReal_one, cpow_one]
    congr 2; ring
  have hdamped_val :
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ)) =
        Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) := by
    have h := integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) (s := -(p : ℂ))
      (z := (ε : ℂ) - I) one_pos (by simp [hp₁]) (by simp [hε_pos])
    simp only [ofReal_one, inv_one, one_mul, div_one, neg_neg] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [cpow_one]
    congr 2; ring
  -- Bound the damped tail on `Ioi R₀` and the damping difference on `Ioc 0 R₀`.
  have hdamped_tail :=
    norm_integral_rpow_mul_exp_damped_Ioi_le hp₀ hp₁ hε_pos hR₀_pos hdamped_int
  have hdamp_diff :=
    norm_integral_rpow_mul_exp_I_sub_damped_Ioc_le hp₁ hε_pos hR₀_pos hdamped_int
  -- Split the damped full integral into `Ioc 0 R₀` and `Ioi R₀`.
  set I_0 : ℂ := ∫ u in Ioc 0 R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u)
  set J_0 : ℂ := ∫ u in Ioc 0 R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))
  set J_tail : ℂ := ∫ u in Ioi R₀, (u : ℂ) ^ (-p - 1 : ℂ) * exp ((-(ε : ℂ) + I) * (u : ℂ))
  have hdamped_split : Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) = J_0 + J_tail := by
    have hdisj : Disjoint (Ioc (0 : ℝ) R₀) (Ioi R₀) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
    have hsub1 : Ioc (0 : ℝ) R₀ ⊆ Ioi 0 := fun _ hu ↦ hu.1
    have hsub2 : Ioi R₀ ⊆ Ioi (0 : ℝ) := fun _ hu ↦ hR₀_pos.trans hu
    rw [← hdamped_val, ← setIntegral_union hdisj measurableSet_Ioi
      (hdamped_int.mono_set hsub1) (hdamped_int.mono_set hsub2),
      Ioc_union_Ioi_eq_Ioi hR₀_pos.le]
  -- Conclude for all `R ≥ R₀`.
  refine ⟨R₀, fun R hR ↦ ?_⟩
  set I_R : ℂ := ∫ u in Ioc 0 R, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u)
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hsplit_R : I_R - I_0 = ∫ u in Ioc R₀ R, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u) := by
    have hunion : Ioc (0 : ℝ) R = Ioc 0 R₀ ∪ Ioc R₀ R := (Ioc_union_Ioc_eq_Ioc hR₀_pos.le hR).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) R₀) (Ioc R₀ R) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hintR := integrableOn_rpow_mul_exp_I_mul_Ioc hp₁ hR_pos
    rw [show I_R = ∫ u in Ioc 0 R, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u) from rfl,
      hunion, setIntegral_union hdisj measurableSet_Ioc
      (hintR.mono_set (Ioc_subset_Ioc_right hR))
      (hintR.mono_set (Ioc_subset_Ioc_left hR₀_pos.le)), add_sub_cancel_left]
  have htail_R :
      ‖∫ u in Ioc R₀ R, (u : ℂ) ^ (-p - 1 : ℂ) * exp (I * u)‖ ≤ 2 * R₀ ^ (-p - 1) := by
    have h := norm_integral_rpow_mul_exp_I_mul_Ioc_le hp₀ hp₁ one_ne_zero hR₀_pos hR
    rw [abs_one, div_one] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    push_cast; simp
  rw [Complex.dist_eq]
  have hdecomp : I_R - L =
      (I_R - I_0) + (I_0 - J_0) - J_tail + (Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) - L) := by
    rw [hdamped_split]; ring
  have h1 : ‖I_R - I_0‖ < η / 4 := by rw [hsplit_R]; exact htail_R.trans_lt hR₀_lt
  have h2 : ‖I_0 - J_0‖ < η / 4 := hdamp_diff.trans_lt hε_damp
  have h3 : ‖J_tail‖ < η / 4 := hdamped_tail.trans_lt hR₀_lt
  have h4 : ‖Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) - L‖ < η / 4 := by rwa [← Complex.dist_eq]
  rw [hdecomp]
  calc ‖(I_R - I_0) + (I_0 - J_0) - J_tail + (Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) - L)‖
      ≤ ‖(I_R - I_0) + (I_0 - J_0) - J_tail‖ + ‖Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) - L‖ :=
        norm_add_le _ _
    _ ≤ (‖(I_R - I_0) + (I_0 - J_0)‖ + ‖J_tail‖) +
          ‖Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) - L‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ((‖I_R - I_0‖ + ‖I_0 - J_0‖) + ‖J_tail‖) +
          ‖Gamma (-p) * ((ε : ℂ) - I) ^ (p : ℂ) - L‖ := by
        gcongr; exact norm_add_le _ _
    _ < η := by linarith

end Complex

/-! ### Part 4: Real Cosine Fourier-Power Representation and Uniform Tail Estimates -/

namespace Real

private lemma integrableOn_rpow_mul_cos_sub_Ioc {p x θ R₀ R₁ : ℝ} (hp₁ : p < 0) (hR₀ : 0 ≤ R₀) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1) * cos (u * x - θ)) (Ioc R₀ R₁) := by
  by_cases hR : R₀ < R₁
  · have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1)) (Ioc 0 R₁) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff (hR₀.trans_lt hR)).2 (by linarith)
    refine (hpow.mono_set (Ioc_subset_Ioc_left hR₀)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Ioc R₀ R₁) ↦ Or.inl (hR₀.trans_lt hu.1).ne').mul
        ((continuous_cos.comp
          ((continuous_id.mul continuous_const).sub continuous_const)).continuousOn)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hR₀.trans_lt hu.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hu0 _)]
      exact mul_le_of_le_one_right (rpow_nonneg hu0.le _) (abs_cos_le_one _)
  · rw [Ioc_eq_empty hR]
    exact integrableOn_empty

/-- **Real cosine Fourier-power tail estimate**: for `-1 < p < 0`, `x ≠ 0`, `θ : ℝ`, and
`0 < R₀ ≤ R₁`,
`|∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ)| ≤ 2 * R₀ ^ (-p - 1) / |x|`. -/
theorem abs_integral_rpow_mul_cos_sub_Ioc_le {p x θ R₀ R₁ : ℝ} (hp₀ : -1 < p) (hp₁ : p < 0)
    (hx : x ≠ 0) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    |∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ)| ≤ 2 * R₀ ^ (-p - 1) / |x| := by
  have hint_C : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (u : ℂ))))
      (Ioc R₀ R₁) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      fun u (hu : u ∈ Icc R₀ R₁) ↦ Or.inl (by simpa using hR₀.trans_le hu.1)).mul ?_
    exact (Continuous.cexp (continuous_const.mul
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  have hre_eq :
      ∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ) =
        (Complex.exp (-Complex.I * (θ : ℂ)) *
          ∫ u in Ioc R₀ R₁,
            (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (u : ℂ)))).re := by
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hint_C.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := hR₀.trans hu.1
    rw [Complex.reCLM_apply, ← Complex.ofReal_cpow hu0.le (-p - 1), ← mul_assoc,
      mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    have hre : (-Complex.I * (θ : ℂ) + Complex.I * ((x : ℂ) * (u : ℂ))).re = 0 := by
      simp [Complex.mul_re]
    have him : (-Complex.I * (θ : ℂ) + Complex.I * ((x : ℂ) * (u : ℂ))).im = u * x - θ := by
      simp [Complex.mul_im]; ring
    rw [hre, Real.exp_zero, one_mul, him]
  have hnorm_phase : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [hre_eq]
  calc |(Complex.exp (-Complex.I * (θ : ℂ)) *
          ∫ u in Ioc R₀ R₁,
            (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (u : ℂ)))).re|
      ≤ ‖Complex.exp (-Complex.I * (θ : ℂ)) *
          ∫ u in Ioc R₀ R₁,
            (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (u : ℂ)))‖ :=
        Complex.abs_re_le_norm _
    _ = ‖∫ u in Ioc R₀ R₁,
          (u : ℂ) ^ ((-p - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (u : ℂ)))‖ := by
        rw [norm_mul, hnorm_phase, one_mul]
    _ ≤ 2 * R₀ ^ (-p - 1) / |x| :=
        Complex.norm_integral_rpow_mul_exp_I_mul_Ioc_le hp₀ hp₁ hx hR₀ hR

/-- **Uniform finite-interval bound for real cosine Fourier-power integrals**: for `-1 < p < 0`,
`x ≠ 0`, `θ : ℝ`, and ALL `0 ≤ R₀ ≤ R₁`,
`|∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ)| ≤ |x| ^ p * ((-p)⁻¹ + 2)`. -/
theorem abs_integral_rpow_mul_cos_sub_Ioc_le_uniform {p x θ R₀ R₁ : ℝ} (hp₀ : -1 < p)
    (hp₁ : p < 0) (hx : x ≠ 0) (hR₀ : 0 ≤ R₀) (hR : R₀ ≤ R₁) :
    |∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ)| ≤ |x| ^ p * ((-p)⁻¹ + 2) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  set c : ℝ := |x|⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hx_pos
  have hc_pow : c ^ (-p) = |x| ^ p := by
    rw [inv_rpow hx_pos.le, ← rpow_neg hx_pos.le, neg_neg]
  have hhead : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      |∫ u in Ioc a b, u ^ (-p - 1) * cos (u * x - θ)| ≤ |x| ^ p * (-p)⁻¹ := by
    intro a b ha hab hbc
    have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1)) (Ioc 0 c) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff hc_pos).2 (by linarith)
    calc |∫ u in Ioc a b, u ^ (-p - 1) * cos (u * x - θ)|
        ≤ ∫ u in Ioc a b, |u ^ (-p - 1) * cos (u * x - θ)| := abs_integral_le_integral_abs
      _ ≤ ∫ u in Ioc a b, u ^ (-p - 1) := by
          refine setIntegral_mono_on (integrableOn_rpow_mul_cos_sub_Ioc hp₁ ha).abs
            (hpow.mono_set (Ioc_subset_Ioc ha hbc)) measurableSet_Ioc fun u hu ↦ ?_
          have hu0 : 0 < u := ha.trans_lt hu.1
          rw [abs_mul, abs_of_pos (rpow_pos_of_pos hu0 _)]
          exact mul_le_of_le_one_right (rpow_nonneg hu0.le _) (abs_cos_le_one _)
      _ ≤ ∫ u in Ioc 0 c, u ^ (-p - 1) := by
          refine setIntegral_mono_set hpow
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                exact rpow_nonneg hu.1.le _)
            (Eventually.of_forall (Ioc_subset_Ioc ha hbc))
      _ = |x| ^ p * (-p)⁻¹ := by
          rw [← intervalIntegral.integral_of_le hc_pos.le, integral_rpow (Or.inl (by linarith)),
            show -p - 1 + 1 = -p by ring, zero_rpow (by linarith), sub_zero, hc_pow, div_eq_mul_inv]
  have htail : ∀ a b : ℝ, c ≤ a → a ≤ b →
      |∫ u in Ioc a b, u ^ (-p - 1) * cos (u * x - θ)| ≤ |x| ^ p * 2 := by
    intro a b hca hab
    have h1 := abs_integral_rpow_mul_cos_sub_Ioc_le hp₀ hp₁ hx (hc_pos.trans_le hca) hab (θ := θ)
    have h2 : a ^ (-p - 1) ≤ c ^ (-p - 1) :=
      rpow_le_rpow_of_nonpos hc_pos hca (by linarith)
    have hc_tail : 2 * c ^ (-p - 1) / |x| = |x| ^ p * 2 := by
      rw [inv_rpow hx_pos.le, ← rpow_neg hx_pos.le, show -(-p - 1) = p + 1 by ring,
        rpow_add_one hx_pos.ne']
      field_simp [hx_pos.ne']
    calc |∫ u in Ioc a b, u ^ (-p - 1) * cos (u * x - θ)|
        ≤ 2 * a ^ (-p - 1) / |x| := h1
      _ ≤ 2 * c ^ (-p - 1) / |x| := by gcongr
      _ = |x| ^ p * 2 := hc_tail
  by_cases h1 : R₁ ≤ c
  · exact (hhead R₀ R₁ hR₀ hR h1).trans (by nlinarith [rpow_pos_of_pos hx_pos p])
  · push Not at h1
    by_cases h0 : c ≤ R₀
    · exact (htail R₀ R₁ h0 hR).trans
        (by nlinarith [rpow_pos_of_pos hx_pos p, inv_pos.mpr (neg_pos.mpr hp₁)])
    · push Not at h0
      have hunion : Ioc R₀ R₁ = Ioc R₀ c ∪ Ioc c R₁ := (Ioc_union_Ioc_eq_Ioc h0.le h1.le).symm
      have hdisj : Disjoint (Ioc R₀ c) (Ioc c R₁) :=
        disjoint_left.mpr fun _ ha hb ↦ ha.2.not_gt hb.1
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (integrableOn_rpow_mul_cos_sub_Ioc hp₁ hR₀)
        (integrableOn_rpow_mul_cos_sub_Ioc hp₁ hc_pos.le)]
      calc |(∫ u in Ioc R₀ c, u ^ (-p - 1) * cos (u * x - θ)) +
              ∫ u in Ioc c R₁, u ^ (-p - 1) * cos (u * x - θ)|
          ≤ |∫ u in Ioc R₀ c, u ^ (-p - 1) * cos (u * x - θ)| +
              |∫ u in Ioc c R₁, u ^ (-p - 1) * cos (u * x - θ)| := abs_add_le _ _
        _ ≤ |x| ^ p * (-p)⁻¹ + |x| ^ p * 2 :=
            add_le_add (hhead R₀ c hR₀ h0.le le_rfl) (htail c R₁ le_rfl h1.le)
        _ = |x| ^ p * ((-p)⁻¹ + 2) := by ring

/-- **Existential uniform bound**: for `-1 < p < 0`, `x ≠ 0`, and `θ : ℝ`, the finite-interval
integrals `∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ)` are uniformly bounded over all
`0 ≤ R₀ ≤ R₁`. -/
theorem exists_uniform_bound_integral_rpow_mul_cos_sub_Ioc {p x θ : ℝ} (hp₀ : -1 < p)
    (hp₁ : p < 0) (hx : x ≠ 0) :
    ∃ M : ℝ, ∀ R₀ R₁ : ℝ, 0 ≤ R₀ → R₀ ≤ R₁ →
      |∫ u in Ioc R₀ R₁, u ^ (-p - 1) * cos (u * x - θ)| ≤ M :=
  ⟨|x| ^ p * ((-p)⁻¹ + 2), fun _ _ hR₀ hR ↦
    abs_integral_rpow_mul_cos_sub_Ioc_le_uniform hp₀ hp₁ hx hR₀ hR⟩

/-- **Vanishing tail limit**: for `-1 < p < 0`, `x ≠ 0`, `θ : ℝ`, and any upper cutoff
`R₁ : ℝ → ℝ` with `R ≤ R₁ R` eventually,
`∫ u in Ioc R (R₁ R), u ^ (-p - 1) * cos (u * x - θ) → 0` as `R → ∞`. -/
theorem tendsto_tail_integral_rpow_mul_cos_sub_Ioc {p x θ : ℝ} {R₁ : ℝ → ℝ} (hp₀ : -1 < p)
    (hp₁ : p < 0) (hx : x ≠ 0) (hR : ∀ᶠ R in atTop, R ≤ R₁ R) :
    Tendsto (fun R : ℝ ↦ ∫ u in Ioc R (R₁ R), u ^ (-p - 1) * cos (u * x - θ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun R : ℝ ↦ 2 * R ^ (-p - 1) / |x|) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by linarith : 0 < p + 1)
    simpa [show -(p + 1) = -p - 1 by ring] using (h.const_mul 2).div_const |x|
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ), hR] with R hR_pos hle
  rw [Real.norm_eq_abs]
  exact abs_integral_rpow_mul_cos_sub_Ioc_le hp₀ hp₁ hx hR_pos hle

/-- **Phase-shifted cosine Fourier-power integral**: for `-1 < p < 0`, `x ≠ 0`, and `θ : ℝ`,
`∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - θ)` converges as `R → ∞` to
`|x| ^ p * Gamma (-p) * cos (π * p / 2 + Real.sign x * θ)`. -/
theorem tendsto_integral_rpow_mul_cos_sub_Ioc {p x θ : ℝ} (hp₀ : -1 < p) (hp₁ : p < 0)
    (hx : x ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - θ))
      atTop (𝓝 (|x| ^ p * Gamma (-p) * cos (π * p / 2 + Real.sign x * θ))) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  -- Reduce to positive frequency `|x|` by evenness of `cos`.
  have hcos_eq : ∀ u : ℝ, cos (u * x - θ) = cos (|x| * u - Real.sign x * θ) := by
    intro u
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg, sign_of_neg hneg]
      rw [show -x * u - -1 * θ = -(u * x - θ) by ring, cos_neg]
    · rw [abs_of_pos hpos, sign_of_pos hpos]
      ring_nf
  -- Change variable `v = |x| * u` on `Ioc 0 R`.
  have hscale : ∀ R : ℝ, 0 ≤ R →
      ∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - θ) =
        |x| ^ p * ∫ v in Ioc 0 (|x| * R), v ^ (-p - 1) * cos (v - Real.sign x * θ) := by
    intro R hR
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ ↦ v ^ (-p - 1) * cos (v - Real.sign x * θ)) (a := 0) (b := R) hx_pos.ne'
    rw [mul_zero, smul_eq_mul, intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_of_le (mul_nonneg hx_pos.le hR)] at hcomp
    have hpull :
        ∫ u in Ioc 0 R, (|x| * u) ^ (-p - 1) * cos (|x| * u - Real.sign x * θ) =
          |x| ^ (-p - 1) * ∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - θ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [mul_rpow hx_pos.le hu.1.le, hcos_eq u, mul_assoc]
    rw [hpull] at hcomp
    have hpow_ne : |x| ^ (-p - 1) ≠ 0 := (rpow_pos_of_pos hx_pos _).ne'
    have hpow_comb : (|x| ^ (-p - 1))⁻¹ * |x|⁻¹ = |x| ^ p := by
      rw [← rpow_neg hx_pos.le, ← rpow_neg_one, ← rpow_add hx_pos]
      congr 1; ring
    calc ∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - θ)
        = (|x| ^ (-p - 1))⁻¹ *
            (|x| ^ (-p - 1) * ∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - θ)) := by
          rw [inv_mul_cancel_left₀ hpow_ne]
      _ = (|x| ^ (-p - 1))⁻¹ * (|x|⁻¹ *
            ∫ v in Ioc 0 (|x| * R), v ^ (-p - 1) * cos (v - Real.sign x * θ)) := by rw [hcomp]
      _ = |x| ^ p * ∫ v in Ioc 0 (|x| * R), v ^ (-p - 1) * cos (v - Real.sign x * θ) := by
          rw [← mul_assoc, hpow_comb]
  -- Extract the unit-frequency cosine integral as the real part of the complex Fourier-power limit.
  set φ : ℝ := Real.sign x * θ
  have hunit :
      Tendsto (fun S : ℝ ↦ ∫ v in Ioc 0 S, v ^ (-p - 1) * cos (v - φ))
        atTop (𝓝 (Gamma (-p) * cos (π * p / 2 + φ))) := by
    have hC := (Complex.tendsto_integral_rpow_mul_exp_I_mul_Ioc hp₀ hp₁).const_mul
      (Complex.exp (-Complex.I * (φ : ℂ)))
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
    have hlim_re :
        (Complex.exp (-Complex.I * (φ : ℂ)) *
          (Complex.Gamma (-p) * Complex.exp (-Complex.I * Real.pi * p / 2))).re =
          Gamma (-p) * cos (π * p / 2 + φ) := by
      have hG : Complex.Gamma (-(p : ℂ)) = ((Gamma (-p) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.Gamma_ofReal]
      rw [hG, ← mul_assoc, mul_comm (Complex.exp (-Complex.I * (φ : ℂ))), mul_assoc,
        ← Complex.exp_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_re]
      have h1 : (-Complex.I * (φ : ℂ) + -Complex.I * Real.pi * p / 2).re = 0 := by
        simp [Complex.mul_re]
      have h2 : (-Complex.I * (φ : ℂ) + -Complex.I * Real.pi * p / 2).im = -(π * p / 2 + φ) := by
        simp [Complex.mul_im]; ring
      rw [h1, Real.exp_zero, one_mul, h2, cos_neg]
    rw [hlim_re] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    simp only [Function.comp_apply]
    have hint_C : IntegrableOn
        (fun v : ℝ ↦ (v : ℂ) ^ (-p - 1 : ℂ) * Complex.exp (Complex.I * v)) (Ioc 0 S) := by
      have hpow : IntegrableOn (fun v : ℝ ↦ v ^ (-p - 1)) (Ioc 0 S) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegral.integrableOn_Ioo_rpow_iff hS).2 (by linarith)
      refine hpow.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
          fun v hv ↦ Or.inl (by simpa using hv.1)).mul
          (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1, Complex.norm_exp]
        have hre0 : (Complex.I * (v : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [hre0, Real.exp_zero, mul_one]
        simp
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hint_C.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hv0 : 0 < v := hv.1
    have hpowC : (v : ℂ) ^ (-p - 1 : ℂ) = ((v ^ (-p - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hv0.le (-p - 1)]
      push_cast; rfl
    rw [Complex.reCLM_apply, hpowC, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
      ← Complex.exp_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re]
    have h1 : (-Complex.I * (φ : ℂ) + Complex.I * (v : ℂ)).re = 0 := by simp [Complex.mul_re]
    have h2 : (-Complex.I * (φ : ℂ) + Complex.I * (v : ℂ)).im = v - φ := by
      simp [Complex.mul_im]; ring
    rw [h1, Real.exp_zero, one_mul, h2]
  have hcomp_lim :
      Tendsto (fun R : ℝ ↦ |x| ^ p * ∫ v in Ioc 0 (|x| * R), v ^ (-p - 1) * cos (v - φ))
        atTop (𝓝 (|x| ^ p * (Gamma (-p) * cos (π * p / 2 + φ)))) :=
    (hunit.comp (tendsto_id.const_mul_atTop hx_pos)).const_mul (|x| ^ p)
  rw [← mul_assoc] at hcomp_lim
  refine hcomp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (hscale R hR).symm

/-- **Cosine Fourier representation of the truncated power `x_+^p`**: for `-1 < p < 0` and
`x ≠ 0`,
`∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - π * (p + 1) / 2)` converges as `R → ∞` to
`π / Gamma (p + 1) * x ^ p` when `0 < x` and to `0` when `x < 0`. -/
theorem tendsto_integral_rpow_mul_cos_sub_pos_part_Ioc {p x : ℝ} (hp₀ : -1 < p) (hp₁ : p < 0)
    (hx : x ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ u in Ioc 0 R, u ^ (-p - 1) * cos (u * x - π * (p + 1) / 2))
      atTop (𝓝 (if 0 < x then π / Gamma (p + 1) * x ^ p else 0)) := by
  have h := tendsto_integral_rpow_mul_cos_sub_Ioc (θ := π * (p + 1) / 2) hp₀ hp₁ hx
  convert h using 2
  split_ifs with hpos
  · rw [abs_of_pos hpos, sign_of_pos hpos, one_mul,
      show π * p / 2 + π * (p + 1) / 2 = π * p + π / 2 by ring, cos_add_pi_div_two]
    have href := Gamma_mul_Gamma_one_sub (p + 1)
    rw [show 1 - (p + 1) = -p by ring,
      show π * (p + 1) = π * p + π by ring, sin_add_pi] at href
    have hG : Gamma (p + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hsin : sin (π * p) ≠ 0 := by
      have hneg : sin (π * (-p)) ≠ 0 :=
        (sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])).ne'
      rwa [mul_neg, sin_neg, neg_ne_zero] at hneg
    have hgamma_sin : Gamma (-p) * (-sin (π * p)) = π / Gamma (p + 1) := by
      have h1 : Gamma (p + 1) * Gamma (-p) * (-sin (π * p)) = π := by
        rw [href, div_mul_cancel₀ _ (neg_ne_zero.mpr hsin)]
      rw [eq_div_iff hG]
      linarith
    rw [mul_assoc, hgamma_sin, mul_comm]
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    rw [sign_of_neg hneg, neg_one_mul,
      show π * p / 2 + -(π * (p + 1) / 2) = -(π / 2) by ring, cos_neg, cos_pi_div_two, mul_zero]

end Real
