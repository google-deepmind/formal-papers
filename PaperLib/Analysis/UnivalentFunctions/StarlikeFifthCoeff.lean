module

public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlikeExtremal

import Mathlib.Analysis.Calculus.FDeriv.Pow
import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Sharp Fifth-Coefficient Bounds for Strongly Starlike Functions

Proves the sharp upper bounds due to Ali and Singh (1996) on the fifth Taylor coefficient $|a_5|$
for functions $f \in \mathcal{S}^*_\alpha$ (`Complex.IsStronglyStarlikeOfOrder α f`) in both
explicit regimes $0 < \alpha \le \alpha_1$ and $\alpha_2 \le \alpha \le 1$, together with sharp
extremal realizations in both regimes.

## Main declarations

- `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_poly_nonpos`,
  `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_le_aliSinghAlphaOne`: sharp bound
  $\|a_5(f)\| \le \alpha / 2$ for $0 < \alpha \le 1$ satisfying
  $228\alpha^4 - 194\alpha^3 + 2\alpha^2 + 39\alpha - 9 \le 0$ (equivalently
  $0 < \alpha \le \alpha_1$, where $\alpha_1 =$ `Complex.aliSinghAlphaOne`).
- `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_poly_nonneg`,
  `Complex.IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_aliSinghAlphaTwo_le`: sharp bound
  $\|a_5(f)\| \le \alpha^2(7 + 38\alpha^2)/9$ for $0 < \alpha \le 1$ satisfying
  $76\alpha^3 - 60\alpha^2 + 32\alpha - 9 \ge 0$ (equivalently
  $\alpha_2 \le \alpha \le 1$, where $\alpha_2 =$ `Complex.aliSinghAlphaTwo`).
- `Complex.norm_taylorCoeff_five_stronglyStarlikeAsymExtremal`: exact modulus equality
  $\|a_5(f_{\mathrm{ext},1,\alpha})\| = \alpha^2(7 + 38\alpha^2)/9$ for $\alpha \ge 0$.
- `Complex.exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_five_eq_half`: four-fold symmetric
  realization via $p(z) = (1 + z^4) / (1 - z^4)$ attaining $\|a_5(f)\| = \alpha / 2$ for all
  $0 < \alpha \le 1$.

## References

* Pradip Das, Nabadwip Sarkar, *Directional Coefficient Inequalities for Strongly Starlike
  Mappings in Complex Banach Spaces*, arXiv:2610.20849 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### Private circle-moment Cauchy–Schwarz inequalities -/

section CircleMomentCS

private lemma circle_conj_mul_self (ζ : Circle) :
    starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private lemma circle_integrable {f : Circle → ℂ} (μ : Measure Circle) [IsFiniteMeasure μ]
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma circle_integral_const (μ : Measure Circle) [IsProbabilityMeasure μ] (c : ℂ) :
    ∫ _ : Circle, c ∂μ = c := by
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma norm_integral_sq_le_integral_norm_sq (μ : Measure Circle)
    {φ : Circle → ℂ} :
    ‖∫ ζ : Circle, φ ζ ^ 2 ∂μ‖ ≤ ∫ ζ : Circle, ‖φ ζ‖ ^ 2 ∂μ := by
  calc ‖∫ ζ : Circle, φ ζ ^ 2 ∂μ‖
      ≤ ∫ ζ : Circle, ‖φ ζ ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ ζ : Circle, ‖φ ζ‖ ^ 2 ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        dsimp only
        rw [norm_pow]

private lemma integral_circle_val (μ : Measure Circle) :
    ∫ ζ : Circle, (ζ : ℂ) ∂μ = starRingEnd ℂ (circleMoment μ 1) := by
  rw [circleMoment_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp

private lemma norm_circleMoment_two_sub_sq_le (μ : Measure Circle) [IsProbabilityMeasure μ] :
    ‖circleMoment μ 2 - circleMoment μ 1 ^ 2‖ ≤ 1 - ‖circleMoment μ 1‖ ^ 2 := by
  set m₁ : ℂ := circleMoment μ 1
  let φ : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ) - m₁
  have hξ : Continuous (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ)) :=
    continuous_conj.comp continuous_subtypeVal
  have hi1 : Integrable (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ)) μ := circle_integrable μ hξ
  have hi2 : Integrable (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) ^ 2) μ :=
    circle_integrable μ (hξ.pow 2)
  have hm1 : ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ = m₁ := by
    simpa [m₁] using (circleMoment_def μ 1).symm
  have hm2 : ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ^ 2 ∂μ = circleMoment μ 2 :=
    (circleMoment_def μ 2).symm
  have hint_sq : ∫ ζ : Circle, φ ζ ^ 2 ∂μ = circleMoment μ 2 - m₁ ^ 2 := by
    have heq : (fun ζ : Circle ↦ φ ζ ^ 2) = fun ζ : Circle ↦
        (starRingEnd ℂ (ζ : ℂ) ^ 2 - (2 * m₁) * starRingEnd ℂ (ζ : ℂ)) + m₁ ^ 2 := by
      ext ζ; dsimp only [φ]; ring
    rw [heq]
    have hadd := integral_add (f := fun ζ : Circle ↦
        starRingEnd ℂ (ζ : ℂ) ^ 2 - (2 * m₁) * starRingEnd ℂ (ζ : ℂ))
      (g := fun _ : Circle ↦ m₁ ^ 2) (hi2.sub (hi1.const_mul (2 * m₁))) (integrable_const _)
    have hsub := integral_sub (f := fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) ^ 2)
      (g := fun ζ : Circle ↦ (2 * m₁) * starRingEnd ℂ (ζ : ℂ)) hi2 (hi1.const_mul (2 * m₁))
    rw [hadd, hsub, integral_const_mul, circle_integral_const μ _, hm1, hm2]
    ring
  have hint_norm : ∫ ζ : Circle, ‖φ ζ‖ ^ 2 ∂μ = 1 - ‖m₁‖ ^ 2 := by
    have hcoe : ((∫ ζ : Circle, ‖φ ζ‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ ζ : Circle, ((‖φ ζ‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_ofReal.symm
    have heq : (fun ζ : Circle ↦ ((‖φ ζ‖ ^ 2 : ℝ) : ℂ)) = fun ζ : Circle ↦
        ((1 : ℂ) - m₁ * (ζ : ℂ) - starRingEnd ℂ m₁ * starRingEnd ℂ (ζ : ℂ)) +
          starRingEnd ℂ m₁ * m₁ := by
      ext ζ
      dsimp only [φ]
      rw [ofReal_pow, ← conj_mul', map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hc := circle_conj_mul_self ζ
      linear_combination hc
    have hj0 : Integrable (fun _ : Circle ↦ (1 : ℂ)) μ := integrable_const _
    have hj1 : Integrable (fun ζ : Circle ↦ m₁ * (ζ : ℂ)) μ :=
      circle_integrable μ (continuous_const.mul continuous_subtypeVal)
    have hj2 : Integrable (fun ζ : Circle ↦ starRingEnd ℂ m₁ * starRingEnd ℂ (ζ : ℂ)) μ :=
      circle_integrable μ (continuous_const.mul hξ)
    rw [heq] at hcoe
    have hadd := integral_add
      (f := fun ζ : Circle ↦ (1 : ℂ) - m₁ * (ζ : ℂ) - starRingEnd ℂ m₁ * starRingEnd ℂ (ζ : ℂ))
      (g := fun _ : Circle ↦ starRingEnd ℂ m₁ * m₁) ((hj0.sub hj1).sub hj2) (integrable_const _)
    have hsub2 := integral_sub (f := fun ζ : Circle ↦ (1 : ℂ) - m₁ * (ζ : ℂ))
      (g := fun ζ : Circle ↦ starRingEnd ℂ m₁ * starRingEnd ℂ (ζ : ℂ)) (hj0.sub hj1) hj2
    have hsub1 := integral_sub (f := fun _ : Circle ↦ (1 : ℂ))
      (g := fun ζ : Circle ↦ m₁ * (ζ : ℂ)) hj0 hj1
    rw [hadd, hsub2, hsub1, integral_const_mul, integral_const_mul, circle_integral_const μ _,
      circle_integral_const μ _, integral_circle_val μ, hm1] at hcoe
    have hnorm : ((1 - ‖m₁‖ ^ 2 : ℝ) : ℂ) =
        1 - m₁ * starRingEnd ℂ m₁ - starRingEnd ℂ m₁ * m₁ + starRingEnd ℂ m₁ * m₁ := by
      rw [ofReal_sub, ofReal_one, ofReal_pow, ← conj_mul']
      ring
    rw [← hnorm] at hcoe
    exact ofReal_inj.mp hcoe
  calc ‖circleMoment μ 2 - m₁ ^ 2‖
      = ‖∫ ζ : Circle, φ ζ ^ 2 ∂μ‖ := by rw [hint_sq]
    _ ≤ ∫ ζ : Circle, ‖φ ζ‖ ^ 2 ∂μ := norm_integral_sq_le_integral_norm_sq μ
    _ = 1 - ‖m₁‖ ^ 2 := hint_norm

private lemma herglotz_quad_integrals (μ : Measure Circle) [IsProbabilityMeasure μ]
    (A r : ℝ) (hm₁ : circleMoment μ 1 = (r : ℂ)) :
    let U : Circle → ℂ := fun ζ ↦
      starRingEnd ℂ (ζ : ℂ) ^ 2 - (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ)
    Continuous U ∧
      (∫ ζ : Circle, U ζ ∂μ = circleMoment μ 2 - ((A * r ^ 2 : ℝ) : ℂ)) ∧
      (∫ ζ : Circle, U ζ ^ 2 ∂μ =
        circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
          ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2) ∧
      (∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ = 1 + (A ^ 2 - 2 * A) * r ^ 2) := by
  intro U
  have hξ : Continuous (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ)) :=
    continuous_conj.comp continuous_subtypeVal
  have hζ : Continuous (fun ζ : Circle ↦ (ζ : ℂ)) := continuous_subtypeVal
  have hU : Continuous U := (hξ.pow 2).sub (continuous_const.mul hξ)
  have hm_eq : ∀ k : ℕ, ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ^ k ∂μ = circleMoment μ k :=
    fun k ↦ (circleMoment_def μ k).symm
  have hm1' : ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ = (r : ℂ) := by
    simpa [hm₁] using hm_eq 1
  have hconj1 : ∫ ζ : Circle, (ζ : ℂ) ∂μ = (r : ℂ) := by
    rw [integral_circle_val μ, hm₁, conj_ofReal]
  have h1 : ∫ ζ : Circle, U ζ ∂μ = circleMoment μ 2 - ((A * r ^ 2 : ℝ) : ℂ) := by
    dsimp only [U]
    have hsub := integral_sub (f := fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) ^ 2)
      (g := fun ζ : Circle ↦ (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ))
      (circle_integrable μ (hξ.pow 2)) (circle_integrable μ (continuous_const.mul hξ))
    rw [hsub, integral_const_mul, hm_eq 2, hm1']
    push_cast; ring
  have h2 : ∫ ζ : Circle, U ζ ^ 2 ∂μ =
      circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
        ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2 := by
    have heq : (fun ζ : Circle ↦ U ζ ^ 2) = fun ζ : Circle ↦
        (starRingEnd ℂ (ζ : ℂ) ^ 4 - 2 * (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ) ^ 3) +
          ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ζ : ℂ) ^ 2 := by
      ext ζ; dsimp only [U]; push_cast; ring
    have hi4 : Integrable (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) ^ 4) μ :=
      circle_integrable μ (hξ.pow 4)
    have hi3 : Integrable (fun ζ : Circle ↦ 2 * (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ) ^ 3) μ :=
      circle_integrable μ (continuous_const.mul (hξ.pow 3))
    rw [heq]
    have hadd := integral_add
      (f := fun ζ : Circle ↦
        starRingEnd ℂ (ζ : ℂ) ^ 4 - 2 * (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ) ^ 3)
      (g := fun ζ : Circle ↦ ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ζ : ℂ) ^ 2)
      (hi4.sub hi3) (circle_integrable μ (continuous_const.mul (hξ.pow 2)))
    have hsub := integral_sub (f := fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) ^ 4)
      (g := fun ζ : Circle ↦ 2 * (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ) ^ 3) hi4 hi3
    rw [hadd, hsub, integral_const_mul, integral_const_mul, hm_eq 4, hm_eq 3, hm_eq 2]
  have h3 : ∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ = 1 + (A ^ 2 - 2 * A) * r ^ 2 := by
    have hcoe : ((∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ ζ : Circle, ((‖U ζ‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_ofReal.symm
    have heq : (fun ζ : Circle ↦ ((‖U ζ‖ ^ 2 : ℝ) : ℂ)) = fun ζ : Circle ↦
        ((1 : ℂ) - (A * r : ℂ) * (ζ : ℂ) - (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ)) +
          ((A ^ 2 * r ^ 2 : ℝ) : ℂ) := by
      ext ζ
      dsimp only [U]
      rw [ofReal_pow, ← conj_mul']
      simp only [map_sub, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
        conj_ofReal]
      have hc := circle_conj_mul_self ζ
      push_cast
      linear_combination (1 + (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) + (A * r : ℂ) ^ 2) * hc -
        (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ) * hc - (A * r : ℂ) * (ζ : ℂ) * hc
    have hj0 : Integrable (fun _ : Circle ↦ (1 : ℂ)) μ := integrable_const _
    have hj1 : Integrable (fun ζ : Circle ↦ (A * r : ℂ) * (ζ : ℂ)) μ :=
      circle_integrable μ (continuous_const.mul hζ)
    have hj2 : Integrable (fun ζ : Circle ↦ (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ)) μ :=
      circle_integrable μ (continuous_const.mul hξ)
    rw [heq] at hcoe
    have hadd := integral_add
      (f := fun ζ : Circle ↦ (1 : ℂ) - (A * r : ℂ) * (ζ : ℂ) -
        (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ))
      (g := fun _ : Circle ↦ ((A ^ 2 * r ^ 2 : ℝ) : ℂ))
      ((hj0.sub hj1).sub hj2) (integrable_const _)
    have hsub2 := integral_sub (f := fun ζ : Circle ↦ (1 : ℂ) - (A * r : ℂ) * (ζ : ℂ))
      (g := fun ζ : Circle ↦ (A * r : ℂ) * starRingEnd ℂ (ζ : ℂ)) (hj0.sub hj1) hj2
    have hsub1 := integral_sub (f := fun _ : Circle ↦ (1 : ℂ))
      (g := fun ζ : Circle ↦ (A * r : ℂ) * (ζ : ℂ)) hj0 hj1
    rw [hadd, hsub2, hsub1, integral_const_mul, integral_const_mul, circle_integral_const μ _,
      circle_integral_const μ _, hconj1, hm1'] at hcoe
    have hrhs : ((1 + (A ^ 2 - 2 * A) * r ^ 2 : ℝ) : ℂ) =
        (1 : ℂ) - (A * r : ℂ) * (r : ℂ) - (A * r : ℂ) * (r : ℂ) +
          ((A ^ 2 * r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [← hrhs] at hcoe
    exact ofReal_inj.mp hcoe
  exact ⟨hU, h1, h2, h3⟩

private lemma norm_integral_sub_const_sq_le (μ : Measure Circle) [IsProbabilityMeasure μ]
    {U : Circle → ℂ} (hU : Continuous U) {C : ℂ} (hC : ∫ ζ : Circle, U ζ ∂μ = C) :
    ‖(∫ ζ : Circle, U ζ ^ 2 ∂μ) - C ^ 2‖ ≤ (∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ) - ‖C‖ ^ 2 := by
  have hiU : Integrable U μ := circle_integrable μ hU
  have hiU2 : Integrable (fun ζ : Circle ↦ U ζ ^ 2) μ := circle_integrable μ (hU.pow 2)
  have hL : ∫ ζ : Circle, (U ζ - C) ^ 2 ∂μ = (∫ ζ : Circle, U ζ ^ 2 ∂μ) - C ^ 2 := by
    have heq : (fun ζ : Circle ↦ (U ζ - C) ^ 2) =
        fun ζ : Circle ↦ (U ζ ^ 2 - (2 * C) * U ζ) + C ^ 2 := by
      ext ζ; ring
    rw [heq]
    have hadd := integral_add (f := fun ζ : Circle ↦ U ζ ^ 2 - (2 * C) * U ζ)
      (g := fun _ : Circle ↦ C ^ 2) (hiU2.sub (hiU.const_mul (2 * C))) (integrable_const _)
    have hsub := integral_sub (f := fun ζ : Circle ↦ U ζ ^ 2)
      (g := fun ζ : Circle ↦ (2 * C) * U ζ) hiU2 (hiU.const_mul (2 * C))
    rw [hadd, hsub, integral_const_mul, circle_integral_const μ _, hC]
    ring
  have hR : ∫ ζ : Circle, ‖U ζ - C‖ ^ 2 ∂μ = (∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ) - ‖C‖ ^ 2 := by
    have hcoe : ((∫ ζ : Circle, ‖U ζ - C‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ ζ : Circle, ((‖U ζ - C‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_ofReal.symm
    have hint_u : ∫ ζ : Circle, ((‖U ζ‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ((∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
    have heq : (fun ζ : Circle ↦ ((‖U ζ - C‖ ^ 2 : ℝ) : ℂ)) = fun ζ : Circle ↦
        (((‖U ζ‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ C * U ζ - C * starRingEnd ℂ (U ζ)) +
          starRingEnd ℂ C * C := by
      ext ζ
      rw [ofReal_pow, ← conj_mul', ofReal_pow, ← conj_mul', map_sub]
      ring
    have hj0 : Integrable (fun ζ : Circle ↦ ((‖U ζ‖ ^ 2 : ℝ) : ℂ)) μ :=
      circle_integrable μ (continuous_ofReal.comp (hU.norm.pow 2))
    have hj1 : Integrable (fun ζ : Circle ↦ starRingEnd ℂ C * U ζ) μ :=
      hiU.const_mul (starRingEnd ℂ C)
    have hj2 : Integrable (fun ζ : Circle ↦ C * starRingEnd ℂ (U ζ)) μ :=
      circle_integrable μ (continuous_const.mul (continuous_conj.comp hU))
    rw [heq] at hcoe
    have hadd := integral_add
      (f := fun ζ : Circle ↦ ((‖U ζ‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ C * U ζ -
        C * starRingEnd ℂ (U ζ))
      (g := fun _ : Circle ↦ starRingEnd ℂ C * C) ((hj0.sub hj1).sub hj2) (integrable_const _)
    have hsub2 := integral_sub
      (f := fun ζ : Circle ↦ ((‖U ζ‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ C * U ζ)
      (g := fun ζ : Circle ↦ C * starRingEnd ℂ (U ζ)) (hj0.sub hj1) hj2
    have hsub1 := integral_sub (f := fun ζ : Circle ↦ ((‖U ζ‖ ^ 2 : ℝ) : ℂ))
      (g := fun ζ : Circle ↦ starRingEnd ℂ C * U ζ) hj0 hj1
    rw [hadd, hsub2, hsub1, integral_const_mul, integral_const_mul, circle_integral_const μ _,
      integral_conj, hC, hint_u] at hcoe
    have hnorm : (((∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ) - ‖C‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ : ℝ) : ℂ) - starRingEnd ℂ C * C -
          C * starRingEnd ℂ C + starRingEnd ℂ C * C := by
      rw [ofReal_sub, ofReal_pow, ← conj_mul']
      ring
    rw [← hnorm] at hcoe
    exact ofReal_inj.mp hcoe
  calc ‖(∫ ζ : Circle, U ζ ^ 2 ∂μ) - C ^ 2‖
      = ‖∫ ζ : Circle, (U ζ - C) ^ 2 ∂μ‖ := by rw [hL]
    _ ≤ ∫ ζ : Circle, ‖U ζ - C‖ ^ 2 ∂μ := norm_integral_sq_le_integral_norm_sq μ
    _ = (∫ ζ : Circle, ‖U ζ‖ ^ 2 ∂μ) - ‖C‖ ^ 2 := hR

end CircleMomentCS

/-! ### Reduction of strongly starlike fifth coefficients to circle moments -/

section Reduction

private lemma exists_circle_moment_repr_of_stronglyStarlike {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ∃ (μ : Measure Circle) (_ : IsProbabilityMeasure μ) (r : ℝ) (t₂ : ℂ),
      0 ≤ r ∧ r ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧
      circleMoment μ 1 = (r : ℂ) ∧
      circleMoment μ 2 = (r ^ 2 : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * t₂ ∧
      ‖taylorCoeffZero f 5‖ = (α / 2) *
        ‖circleMoment μ 4 + (2 * (α : ℂ) - 1) * circleMoment μ 2 ^ 2 +
          ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
          ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) *
            circleMoment μ 2 +
          (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
            76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4‖ := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let u : ℂ := if a₂ = 0 then 1 else starRingEnd ℂ a₂ / (‖a₂‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    by_cases h0 : a₂ = 0
    · simp [u, h0]
    · simp only [u, h0, ↓reduceIte, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg a₂)]
      exact div_self (norm_ne_zero_iff.mpr h0)
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hg : IsStronglyStarlikeOfOrder α g := hf.conj_unit hu
  have hg_norm : IsNormalizedAnalytic g := hg.isNormalizedAnalytic
  have hga2 : taylorCoeffZero g 2 = (‖a₂‖ : ℂ) := by
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1, pow_one]
    by_cases h0 : a₂ = 0
    · simp [u, h0, a₂]
    · simp only [u, h0, ↓reduceIte, a₂]
      rw [div_mul_eq_mul_div, conj_mul',
        div_eq_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
      ring
  have hga5 : ‖taylorCoeffZero g 5‖ = ‖taylorCoeffZero f 5‖ := by
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 4, norm_mul, norm_pow, hu, one_pow,
      one_mul]
  obtain ⟨_, hd, p, hp, heq⟩ :=
    (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hg
  obtain ⟨h2, _⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hg_norm hd hp heq
  have h5 := taylorCoeffZero_five_of_stronglyStarlike_cpow hg_norm hd hp heq
  obtain ⟨μ, hμ, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hp
  have hp_ev : p =ᶠ[𝓝 (0 : ℂ)] μ.herglotzTransform :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hrep
  have hck : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero p k = 2 * circleMoment μ k := fun k hk ↦ by
    rw [taylorCoeffZero_def, hp_ev.iteratedDeriv_eq k,
      iteratedDeriv_herglotzTransform_zero_div_factorial μ hk]
  have hc1 := hck 1 le_rfl
  have hc2 := hck 2 (by decide)
  have hc3 := hck 3 (by decide)
  have hc4 := hck 4 (by decide)
  let r : ℝ := ‖a₂‖ / (2 * α)
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (by positivity)
  have hm1 : circleMoment μ 1 = (r : ℂ) := by
    have h2' : (‖a₂‖ : ℂ) = 2 * (α : ℂ) * circleMoment μ 1 := by
      rw [← hga2, h2, hc1]; ring
    have h2α : (2 * (α : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 2 * α ≠ 0)
    dsimp only [r]
    push_cast
    rw [eq_div_iff h2α]
    linear_combination -h2'
  have hr1 : r ≤ 1 := by
    have hnorm := norm_circleMoment_le_one μ 1
    rw [hm1, Complex.norm_real, Real.norm_of_nonneg hr0] at hnorm
    exact hnorm
  have hm2_sub := norm_circleMoment_two_sub_sq_le μ
  rw [hm1, Complex.norm_real, Real.norm_of_nonneg hr0] at hm2_sub
  obtain ⟨t₂, ht₂_norm, ht₂_eq⟩ : ∃ t₂ : ℂ, ‖t₂‖ ≤ 1 ∧
      circleMoment μ 2 = (r ^ 2 : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by
    by_cases hr_eq : r = 1
    · refine ⟨0, by norm_num, ?_⟩
      rw [hr_eq] at hm2_sub ⊢
      norm_num at hm2_sub ⊢
      exact sub_eq_zero.mp hm2_sub
    · have hs_pos : 0 < 1 - r ^ 2 := by nlinarith [lt_of_le_of_ne hr1 hr_eq]
      refine ⟨(circleMoment μ 2 - (r : ℂ) ^ 2) / ((1 - r ^ 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_le_one hs_pos]
        exact hm2_sub
      · have hs_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs_pos.ne'
        rw [mul_div_cancel₀ _ hs_ne]
        ring
  have h5_rew : taylorCoeffZero g 5 = ((α / 2 : ℝ) : ℂ) *
      (circleMoment μ 4 + (2 * (α : ℂ) - 1) * circleMoment μ 2 ^ 2 +
        ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
        ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) *
          circleMoment μ 2 +
        (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
          76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4) := by
    rw [h5, hc1, hc2, hc3, hc4, hm1]
    push_cast
    ring
  refine ⟨μ, hμ, r, t₂, hr0, hr1, ht₂_norm, hm1, ht₂_eq, ?_⟩
  rw [← hga5, h5_rew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end Reduction

/-! ### Large-order regime (`76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9 ≥ 0`) -/

section RegimeTwo

private lemma regime2_moment_bound {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hpoly : 0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (μ : Measure Circle) [IsProbabilityMeasure μ] (hm₁ : circleMoment μ 1 = (r : ℂ)) :
    ‖circleMoment μ 4 + (2 * (α : ℂ) - 1) * circleMoment μ 2 ^ 2 +
      ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
      ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) *
        circleMoment μ 2 +
      (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
        76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4‖ ≤
      (14 * α + 76 * α ^ 3) / 9 := by
  let A : ℝ := 1 - 7 * α / 3
  obtain ⟨hU, _, hU2, hU_norm⟩ := herglotz_quad_integrals μ A r hm₁
  have hQ_bound : ‖circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
      ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2‖ ≤ 1 + (A ^ 2 - 2 * A) * r ^ 2 := by
    rw [← hU2, ← hU_norm]
    exact norm_integral_sq_le_integral_norm_sq μ
  set m₂ := circleMoment μ 2
  set Q := circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
    ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * m₂
  set δ := m₂ - (r ^ 2 : ℂ)
  have hS_eq : circleMoment μ 4 + (2 * (α : ℂ) - 1) * m₂ ^ 2 +
      ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
      ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) * m₂ +
      (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
        76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4 =
      Q + ((2 * α - 1 : ℝ) : ℂ) * δ ^ 2 +
        (((1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 : ℝ) : ℂ) * δ +
        (((14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * r ^ 4 : ℝ) : ℂ) := by
    dsimp only [Q, δ, A]
    push_cast
    ring
  have hδ_norm : ‖δ‖ ≤ 1 - r ^ 2 := by
    have h := norm_circleMoment_two_sub_sq_le μ
    rw [hm₁, Complex.norm_real, Real.norm_of_nonneg hr₀] at h
    simpa [δ] using h
  have hA_id : A ^ 2 - 2 * A = 49 * α ^ 2 / 9 - 1 := by dsimp only [A]; ring
  have hc_lin_nonneg : 0 ≤ (1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 := by
    have hq : 0 ≤ 9 - 42 * α + 71 * α ^ 2 := by
      have hsq : 71 * (9 - 42 * α + 71 * α ^ 2) = (71 * α - 21) ^ 2 + 198 := by ring
      nlinarith only [hsq, sq_nonneg (71 * α - 21)]
    exact mul_nonneg (by linarith only [hq]) (sq_nonneg r)
  have hc_r4_nonneg : 0 ≤ (14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * r ^ 4 := by
    have hq : 0 ≤ 14 - 49 * α + 76 * α ^ 2 := by
      have hsq : 76 * (14 - 49 * α + 76 * α ^ 2) = (76 * α - 49 / 2) ^ 2 + 1855 / 4 := by ring
      nlinarith only [hsq, sq_nonneg (76 * α - 49 / 2)]
    have hmul : 0 ≤ 14 * α - 49 * α ^ 2 + 76 * α ^ 3 := by
      rw [show 14 * α - 49 * α ^ 2 + 76 * α ^ 3 = α * (14 - 49 * α + 76 * α ^ 2) by ring]
      exact mul_nonneg hα₀.le hq
    exact mul_nonneg (div_nonneg hmul (by norm_num)) (pow_nonneg hr₀ 4)
  have hnorm_S : ‖circleMoment μ 4 + (2 * (α : ℂ) - 1) * m₂ ^ 2 +
      ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
      ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) * m₂ +
      (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
        76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4‖ ≤
      (1 + (49 * α ^ 2 / 9 - 1) * r ^ 2) + |2 * α - 1| * (1 - r ^ 2) ^ 2 +
        (1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 * (1 - r ^ 2) +
        (14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * r ^ 4 := by
    rw [hS_eq]
    have htri1 := norm_add_le (Q + ((2 * α - 1 : ℝ) : ℂ) * δ ^ 2 +
      (((1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 : ℝ) : ℂ) * δ)
      (((14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * r ^ 4 : ℝ) : ℂ)
    have htri2 := norm_add_le (Q + ((2 * α - 1 : ℝ) : ℂ) * δ ^ 2)
      ((((1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 : ℝ) : ℂ) * δ)
    have htri3 := norm_add_le Q (((2 * α - 1 : ℝ) : ℂ) * δ ^ 2)
    have hQ' : ‖Q‖ ≤ 1 + (49 * α ^ 2 / 9 - 1) * r ^ 2 := by simpa [hA_id] using hQ_bound
    have hs0 : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr₀, hr₁]
    have hδ2 : ‖((2 * α - 1 : ℝ) : ℂ) * δ ^ 2‖ ≤ |2 * α - 1| * (1 - r ^ 2) ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2) (abs_nonneg _)
    have hδ1 : ‖(((1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 : ℝ) : ℂ) * δ‖ ≤
        (1 - 14 * α / 3 + 71 * α ^ 2 / 9) * r ^ 2 * (1 - r ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_lin_nonneg]
      exact mul_le_mul_of_nonneg_left hδ_norm hc_lin_nonneg
    have hconst : ‖(((14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * r ^ 4 : ℝ) : ℂ)‖ =
        (14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * r ^ 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hc_r4_nonneg]
    linarith only [htri1, htri2, htri3, hQ', hδ2, hδ1, hconst]
  have hα_ge : (442 / 1000 : ℝ) < α := by
    have hmem : α ∈ Set.Ioc (0 : ℝ) 1 := ⟨hα₀, hα₁⟩
    exact aliSinghAlphaTwo_bounds.1.trans_le ((aliSinghAlphaTwo_ge_iff hmem).mp hpoly)
  set v : ℝ := r ^ 2
  have hv0 : 0 ≤ v := sq_nonneg r
  have hv1 : v ≤ 1 := by nlinarith only [hr₀, hr₁]
  have hs0 : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  let c₀ : ℝ := (14 * α + 76 * α ^ 3) / 9 - 1 - |2 * α - 1|
  let c₁ : ℝ := 2 * ((14 * α + 76 * α ^ 3) / 9) - 1 - (1 - 14 * α / 3 + 40 * α ^ 2 / 3)
  have hc0 : 0 ≤ c₀ := by
    dsimp only [c₀]
    rcases le_or_gt (1 / 2 : ℝ) α with hge | hlt
    · rw [abs_of_nonneg (by linarith only [hge])]
      have h19 : 0 ≤ 19 * α ^ 2 - 1 := by nlinarith only [hge]
      have hid : (14 * α + 76 * α ^ 3) / 9 - 1 - (2 * α - 1) =
          4 * α * (19 * α ^ 2 - 1) / 9 := by ring
      rw [hid]
      positivity
    · rw [abs_of_neg (by linarith only [hlt])]
      have h60 : 0 ≤ 60 * α ^ 2 - 9 := by nlinarith only [hα_ge]
      have hid : (14 * α + 76 * α ^ 3) / 9 - 1 - -(2 * α - 1) =
          ((76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9) + (60 * α ^ 2 - 9)) / 9 := by ring
      rw [hid]
      positivity
  have hc1 : 0 ≤ c₁ := by
    have hid : c₁ = 2 * (76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9) / 9 + 2 * α / 3 := by
      dsimp only [c₁]; ring
    rw [hid]
    positivity
  have hdiff : (14 * α + 76 * α ^ 3) / 9 -
      ((1 + (49 * α ^ 2 / 9 - 1) * v) + |2 * α - 1| * (1 - v) ^ 2 +
        (1 - 14 * α / 3 + 71 * α ^ 2 / 9) * v * (1 - v) +
        (14 * α - 49 * α ^ 2 + 76 * α ^ 3) / 9 * v ^ 2) =
      (1 - v) * ((1 - v) * c₀ + v * c₁) := by
    dsimp only [c₀, c₁]
    ring
  have hcomb : 0 ≤ (1 - v) * ((1 - v) * c₀ + v * c₁) :=
    mul_nonneg hs0 (add_nonneg (mul_nonneg hs0 hc0) (mul_nonneg hv0 hc1))
  rw [← hdiff] at hcomb
  change _ ≤ _ at hnorm_S
  dsimp only [v] at hcomb
  linarith only [hnorm_S, hcomb]

end RegimeTwo

/-! ### Small-order regime (`228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0`) -/

section RegimeOne

private lemma regime1_alpha_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000) :
    α ^ 2 ≤ (35017 / 100000) ^ 2 ∧
      α ^ 2 ≤ 1 / 8 ∧
      0 ≤ 1 - 49 * α ^ 2 / 9 ∧
      0 ≤ 1 - 4 * α ^ 2 ∧
      0 ≤ 1 - 2 * α ∧
      0 ≤ 84 - 608 * α ^ 2 ∧
      0 ≤ 1 - (14 * α + 76 * α ^ 3) / 9 := by
  have ht : α ^ 2 ≤ (35017 / 100000) ^ 2 := by nlinarith only [hα₀, hα₁]
  have ht_eighth : α ^ 2 ≤ 1 / 8 := ht.trans (by norm_num)
  have hα3 : α ^ 3 ≤ (35017 / 100000) ^ 3 := by
    nlinarith only [hα₀, hα₁, ht]
  refine ⟨ht, ht_eighth, by linarith only [ht_eighth], by linarith only [ht_eighth],
    by linarith only [hα₁], by linarith only [ht_eighth], by linarith only [hα₁, hα3]⟩

private lemma quad_nonneg_of_pos {a b c x : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x + c := by
  have h : 0 ≤ 4 * a * (a * x ^ 2 + b * x + c) := by
    have hid : 4 * a * (a * x ^ 2 + b * x + c) =
        (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by ring
    linarith only [hid, hdisc, sq_nonneg (2 * a * x + b)]
  nlinarith only [ha, h]

private lemma quad_nonneg_on_Icc_zero_one {a b c u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hsum : 0 ≤ a + b + c)
    (hdisc : -2 * a < b → b < 0 → b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * u ^ 2 + b * u + c := by
  by_cases hb0 : 0 ≤ b
  · nlinarith only [hu0, ha, hc0, hb0, sq_nonneg u]
  · have hb_lt : b < 0 := lt_of_not_ge hb0
    by_cases hb2 : b ≤ -2 * a
    · have hid : a * u ^ 2 + b * u + c =
          a * (1 - u) ^ 2 + (-2 * a - b) * (1 - u) + (a + b + c) := by ring
      rw [hid]
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      nlinarith only [ha, h1u, hb2, hsum, sq_nonneg (1 - u)]
    · have ha_pos : 0 < a := by linarith only [hb_lt, not_le.mp hb2]
      exact quad_nonneg_of_pos ha_pos (hdisc (not_le.mp hb2) hb_lt)

private lemma quad_nonneg_of_sq_le {a b c x u : ℝ} (hu : 0 ≤ u) (hx : x ^ 2 ≤ u) (ha : 0 ≤ a)
    (hpos : 0 ≤ a * u + b * Real.sqrt u + c) (hneg : 0 ≤ a * u - b * Real.sqrt u + c)
    (hint : 0 ≤ c - a * u) :
    0 ≤ a * x ^ 2 + b * x + c := by
  have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hx_le : x ≤ Real.sqrt u := Real.le_sqrt_of_sq_le hx
  have hneg_le : -Real.sqrt u ≤ x := by
    have := Real.le_sqrt_of_sq_le (by simpa [neg_sq] using hx : (-x) ^ 2 ≤ u)
    linarith only [this]
  by_cases hcase : 2 * a * Real.sqrt u ≤ |b|
  · rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_nonpos hb] at hcase
      have hid : a * x ^ 2 + b * x + c =
          (a * u + b * Real.sqrt u + c) + a * (Real.sqrt u - x) ^ 2 +
            (-b - 2 * a * Real.sqrt u) * (Real.sqrt u - x) := by
        linear_combination a * hsq
      rw [hid]
      have hdx : 0 ≤ Real.sqrt u - x := sub_nonneg.mpr hx_le
      nlinarith only [hpos, ha, hcase, hdx, sq_nonneg (Real.sqrt u - x)]
    · rw [abs_of_pos hb] at hcase
      have hid : a * x ^ 2 + b * x + c =
          (a * u - b * Real.sqrt u + c) + a * (x + Real.sqrt u) ^ 2 +
            (b - 2 * a * Real.sqrt u) * (x + Real.sqrt u) := by
        linear_combination a * hsq
      rw [hid]
      have hdx : 0 ≤ x + Real.sqrt u := by linarith only [hneg_le]
      nlinarith only [hneg, ha, hcase, hdx, sq_nonneg (x + Real.sqrt u)]
  · have hlt : |b| < 2 * a * Real.sqrt u := lt_of_not_ge hcase
    have ha_pos : 0 < a := by
      by_contra hle
      have ha0 : a = 0 := le_antisymm (le_of_not_gt hle) ha
      rw [ha0, mul_zero, zero_mul] at hlt
      exact not_lt_of_ge (abs_nonneg b) hlt
    have hbsq : b ^ 2 < 4 * a ^ 2 * u := by
      have h1 : |b| ^ 2 < (2 * a * Real.sqrt u) ^ 2 :=
        sq_lt_sq' (by linarith only [abs_nonneg b, hlt]) hlt
      rw [sq_abs, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq] at h1
      exact h1
    exact quad_nonneg_of_pos ha_pos (by nlinarith only [ha_pos, hint, hbsq])

private lemma poly_bm1_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 35017 / 100000) :
    0 ≤ 4 * (1 - 2 * α) * (1 - (14 * α + 76 * α ^ 3) / 9) -
      (1 - 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2 := by
  let astar : ℝ := 35017 / 100000
  have hval : 0 ≤ 243 - 396 * astar - 2034 * astar ^ 2 + 3228 * astar ^ 3 +
      431 * astar ^ 4 := by
    dsimp only [astar]; norm_num
  have hid : 81 * (4 * (1 - 2 * α) * (1 - (14 * α + 76 * α ^ 3) / 9) -
        (1 - 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2) =
      (243 - 396 * astar - 2034 * astar ^ 2 + 3228 * astar ^ 3 + 431 * astar ^ 4) +
        (astar - α) * ((396 + 2034 * astar - 3228 * astar ^ 2 - 431 * astar ^ 3) +
          (2034 - 3228 * astar - 431 * astar ^ 2) * α -
          (3228 + 431 * astar) * α ^ 2 - 431 * α ^ 3) := by
    ring
  have hq0 : 693 < 396 + 2034 * astar - 3228 * astar ^ 2 - 431 * astar ^ 3 := by
    dsimp only [astar]; norm_num
  have hq1 : 850 < 2034 - 3228 * astar - 431 * astar ^ 2 := by
    dsimp only [astar]; norm_num
  have hq2 : 3228 + 431 * astar < 3380 := by dsimp only [astar]; norm_num
  have hα2 : α ^ 2 ≤ 123 / 1000 := by nlinarith only [h0, h1]
  have hα3 : α ^ 3 ≤ 44 / 1000 := by nlinarith only [h0, h1, hα2]
  have hq : 0 ≤ (396 + 2034 * astar - 3228 * astar ^ 2 - 431 * astar ^ 3) +
      (2034 - 3228 * astar - 431 * astar ^ 2) * α -
      (3228 + 431 * astar) * α ^ 2 - 431 * α ^ 3 := by
    nlinarith only [h0, hq0, hq1, hq2, hα2, hα3]
  have h81 : 0 ≤ 81 * (4 * (1 - 2 * α) * (1 - (14 * α + 76 * α ^ 3) / 9) -
      (1 - 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2) := by
    rw [hid]
    exact add_nonneg hval (mul_nonneg (sub_nonneg.mpr h1) hq)
  linarith only [h81]

private lemma poly_bp1_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 35017 / 100000) :
    0 ≤ 4 * (1 + 2 * α) * (1 + (14 * α + 76 * α ^ 3) / 9) -
      (1 + 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2 := by
  let astar : ℝ := 35017 / 100000
  have hval : 0 ≤ 243 + 396 * astar - 2034 * astar ^ 2 - 3228 * astar ^ 3 +
      431 * astar ^ 4 := by
    dsimp only [astar]; norm_num
  have hid : 81 * (4 * (1 + 2 * α) * (1 + (14 * α + 76 * α ^ 3) / 9) -
        (1 + 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2) =
      (243 + 396 * astar - 2034 * astar ^ 2 - 3228 * astar ^ 3 + 431 * astar ^ 4) +
        (astar - α) * ((-396 + 2034 * astar + 3228 * astar ^ 2 - 431 * astar ^ 3) +
          (2034 + 3228 * astar - 431 * astar ^ 2) * α +
          (3228 - 431 * astar) * α ^ 2 - 431 * α ^ 3) := by
    ring
  have hq0 : 693 < -396 + 2034 * astar + 3228 * astar ^ 2 - 431 * astar ^ 3 := by
    dsimp only [astar]; norm_num
  have hq1 : 3111 < 2034 + 3228 * astar - 431 * astar ^ 2 := by
    dsimp only [astar]; norm_num
  have hq2 : 3077 < 3228 - 431 * astar := by dsimp only [astar]; norm_num
  have hq : 0 ≤ (-396 + 2034 * astar + 3228 * astar ^ 2 - 431 * astar ^ 3) +
      (2034 + 3228 * astar - 431 * astar ^ 2) * α +
      (3228 - 431 * astar) * α ^ 2 - 431 * α ^ 3 := by
    nlinarith only [h0, h1, hq0, hq1, hq2, sq_nonneg α]
  have h81 : 0 ≤ 81 * (4 * (1 + 2 * α) * (1 + (14 * α + 76 * α ^ 3) / 9) -
      (1 + 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2) := by
    rw [hid]
    exact add_nonneg hval (mul_nonneg (sub_nonneg.mpr h1) hq)
  linarith only [h81]

private lemma d_poly_quartic_nonneg {c₀ c₁ c₂ c₃ c₄ t t₀ : ℝ}
    (ht : 0 ≤ t) (htt₀ : t ≤ t₀)
    (hval : 0 ≤ c₀ + c₁ * t₀ + c₂ * t₀ ^ 2 + c₃ * t₀ ^ 3 + c₄ * t₀ ^ 4)
    (hq0 : 0 ≤ -c₁ - c₂ * t₀ - c₃ * t₀ ^ 2 - c₄ * t₀ ^ 3)
    (hq1 : 0 ≤ -c₂ - c₃ * t₀ - c₄ * t₀ ^ 2 + (-c₃ - c₄ * t₀) * t)
    (hq3 : 0 ≤ -c₄) :
    0 ≤ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
  have hid : c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 =
      (c₀ + c₁ * t₀ + c₂ * t₀ ^ 2 + c₃ * t₀ ^ 3 + c₄ * t₀ ^ 4) +
        (t₀ - t) * ((-c₁ - c₂ * t₀ - c₃ * t₀ ^ 2 - c₄ * t₀ ^ 3) +
          ((-c₂ - c₃ * t₀ - c₄ * t₀ ^ 2) + (-c₃ - c₄ * t₀) * t) * t +
          (-c₄) * t ^ 3) := by
    ring
  rw [hid]
  have h1 : 0 ≤ (-c₂ - c₃ * t₀ - c₄ * t₀ ^ 2 + (-c₃ - c₄ * t₀) * t) * t := mul_nonneg hq1 ht
  have h2 : 0 ≤ (-c₄) * t ^ 3 := mul_nonneg hq3 (pow_nonneg ht 3)
  exact add_nonneg hval (mul_nonneg (sub_nonneg.mpr htt₀) (add_nonneg (add_nonneg hq0 h1) h2))

private lemma d_at_045_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (35017 / 100000) ^ 2) :
    0 ≤ 639 / 400 + 3 * t - (87733 / 600) * t ^ 2 + (10631 / 27) * t ^ 3 -
      (2544193 / 32400) * t ^ 4 := by
  let t₀ : ℝ := (35017 / 100000) ^ 2
  have hval : 0 ≤ 639 / 400 + 3 * t₀ + (-87733 / 600) * t₀ ^ 2 +
      (10631 / 27) * t₀ ^ 3 + (-2544193 / 32400) * t₀ ^ 4 := by dsimp only [t₀]; norm_num
  have hq0 : 0 ≤ -(3 : ℝ) - (-87733 / 600) * t₀ - (10631 / 27) * t₀ ^ 2 -
      (-2544193 / 32400) * t₀ ^ 3 := by dsimp only [t₀]; norm_num
  have hb1 : 99 < -(-87733 / 600 : ℝ) - (10631 / 27) * t₀ - (-2544193 / 32400) * t₀ ^ 2 := by
    dsimp only [t₀]; norm_num
  have hb2 : -385 < -(10631 / 27 : ℝ) - (-2544193 / 32400) * t₀ := by dsimp only [t₀]; norm_num
  have ht_hi : t ≤ 13 / 100 := ht1.trans (by norm_num)
  have hq1 : 0 ≤ -(-87733 / 600 : ℝ) - (10631 / 27) * t₀ - (-2544193 / 32400) * t₀ ^ 2 +
      (-(10631 / 27) - (-2544193 / 32400) * t₀) * t := by nlinarith only [ht0, ht_hi, hb1, hb2]
  have hmain := d_poly_quartic_nonneg ht0 ht1 hval hq0 hq1 (by norm_num)
  linarith only [hmain]

private lemma d_at_090_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (35017 / 100000) ^ 2) :
    0 ≤ 279 / 100 + (58 / 5) * t - (197899 / 450) * t ^ 2 + (111598 / 81) * t ^ 3 -
      (2544193 / 8100) * t ^ 4 := by
  let t₀ : ℝ := (35017 / 100000) ^ 2
  have hval : 0 ≤ 279 / 100 + (58 / 5) * t₀ + (-197899 / 450) * t₀ ^ 2 +
      (111598 / 81) * t₀ ^ 3 + (-2544193 / 8100) * t₀ ^ 4 := by dsimp only [t₀]; norm_num
  have hq0 : 0 ≤ -(58 / 5 : ℝ) - (-197899 / 450) * t₀ - (111598 / 81) * t₀ ^ 2 -
      (-2544193 / 8100) * t₀ ^ 3 := by dsimp only [t₀]; norm_num
  have hb1 : 275 < -(-197899 / 450 : ℝ) - (111598 / 81) * t₀ -
      (-2544193 / 8100) * t₀ ^ 2 := by dsimp only [t₀]; norm_num
  have hb2 : -1340 < -(111598 / 81 : ℝ) - (-2544193 / 8100) * t₀ := by dsimp only [t₀]; norm_num
  have ht_hi : t ≤ 13 / 100 := ht1.trans (by norm_num)
  have hq1 : 0 ≤ -(-197899 / 450 : ℝ) - (111598 / 81) * t₀ - (-2544193 / 8100) * t₀ ^ 2 +
      (-(111598 / 81) - (-2544193 / 8100) * t₀) * t := by nlinarith only [ht0, ht_hi, hb1, hb2]
  have hmain := d_poly_quartic_nonneg ht0 ht1 hval hq0 hq1 (by norm_num)
  linarith only [hmain]

private lemma d_at_100_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (29 / 100) ^ 2) :
    0 ≤ 3 + (980 / 81) * t - (40610 / 81) * t ^ 2 + (1175276 / 729) * t ^ 3 -
      (2544193 / 6561) * t ^ 4 := by
  let t₀ : ℝ := (29 / 100) ^ 2
  have hval : 0 ≤ (3 : ℝ) + (980 / 81) * t₀ + (-40610 / 81) * t₀ ^ 2 +
      (1175276 / 729) * t₀ ^ 3 + (-2544193 / 6561) * t₀ ^ 4 := by dsimp only [t₀]; norm_num
  have hq0 : 0 ≤ -(980 / 81 : ℝ) - (-40610 / 81) * t₀ - (1175276 / 729) * t₀ ^ 2 -
      (-2544193 / 6561) * t₀ ^ 3 := by dsimp only [t₀]; norm_num
  have hb1 : 368 < -(-40610 / 81 : ℝ) - (1175276 / 729) * t₀ -
      (-2544193 / 6561) * t₀ ^ 2 := by dsimp only [t₀]; norm_num
  have hb2 : -1580 < -(1175276 / 729 : ℝ) - (-2544193 / 6561) * t₀ := by dsimp only [t₀]; norm_num
  have ht_hi : t ≤ 9 / 100 := ht1.trans (by norm_num)
  have hq1 : 0 ≤ -(-40610 / 81 : ℝ) - (1175276 / 729) * t₀ - (-2544193 / 6561) * t₀ ^ 2 +
      (-(1175276 / 729) - (-2544193 / 6561) * t₀) * t := by nlinarith only [ht0, ht_hi, hb1, hb2]
  have hmain := d_poly_quartic_nonneg ht0 ht1 hval hq0 hq1 (by norm_num)
  linarith only [hmain]

private lemma regime1_plin_sub_qreal_nonneg {α v : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (y : ℝ) :
    let s := 1 - v
    let K₀ := v * (1 - 49 * α ^ 2 / 9 * s)
    let L₀ := (14 * α / 3) * v * s
    let A₀ := (14 * α + 76 * α ^ 3) / 9 * v ^ 2
    let B₀ := (1 + 71 * α ^ 2 / 9) * v * s
    let C₀ := 2 * α * s ^ 2
    0 ≤ (K₀ + L₀ * y + s ^ 2 * y ^ 2) - (A₀ + B₀ * y + C₀ * y ^ 2) := by
  intro s K₀ L₀ A₀ B₀ C₀
  obtain ⟨_, _, h49, _, h2a, _, hth⟩ := regime1_alpha_bounds hα₀ hα₁
  have hs0 : 0 ≤ s := sub_nonneg.mpr hv1
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have hv_one : v = 1 := by linarith only [hs_zero, show s = 1 - v from rfl]
    have hid : (K₀ + L₀ * y + s ^ 2 * y ^ 2) - (A₀ + B₀ * y + C₀ * y ^ 2) =
        1 - (14 * α + 76 * α ^ 3) / 9 := by
      dsimp only [K₀, L₀, A₀, B₀, C₀]
      rw [← hs_zero, hv_one]; ring
    rw [hid]
    exact hth
  · have ha2_pos : 0 < (1 - 2 * α) * s ^ 2 := by
      have h2a_pos : 0 < 1 - 2 * α := by linarith only [hα₁]
      exact mul_pos h2a_pos (sq_pos_of_pos hs_pos)
    let bm0 : ℝ := 4 * (1 - 2 * α) * (1 - 49 * α ^ 2 / 9)
    let bm1 : ℝ := 4 * (1 - 2 * α) * (1 - (14 * α + 76 * α ^ 3) / 9) -
      (1 - 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2
    have hbm0 : 0 ≤ bm0 := mul_nonneg (by linarith only [h2a]) h49
    have hbm1 : 0 ≤ bm1 := poly_bm1_nonneg hα₀.le hα₁
    have hid : 4 * ((1 - 2 * α) * s ^ 2) * (K₀ - A₀) -
        ((14 * α / 3 - 1 - 71 * α ^ 2 / 9) * v * s) ^ 2 =
        v * s ^ 2 * (s * bm0 + v * bm1) := by
      dsimp only [bm0, bm1, K₀, A₀, s]
      ring
    have hpos_rhs : 0 ≤ v * s ^ 2 * (s * bm0 + v * bm1) :=
      mul_nonneg (mul_nonneg hv0 (sq_nonneg s))
        (add_nonneg (mul_nonneg hs0 hbm0) (mul_nonneg hv0 hbm1))
    have hdisc : ((14 * α / 3 - 1 - 71 * α ^ 2 / 9) * v * s) ^ 2 ≤
        4 * ((1 - 2 * α) * s ^ 2) * (K₀ - A₀) := by linarith only [hid, hpos_rhs]
    have hq := quad_nonneg_of_pos ha2_pos hdisc (x := y)
    have hrew : (K₀ + L₀ * y + s ^ 2 * y ^ 2) - (A₀ + B₀ * y + C₀ * y ^ 2) =
        ((1 - 2 * α) * s ^ 2) * y ^ 2 +
          ((14 * α / 3 - 1 - 71 * α ^ 2 / 9) * v * s) * y + (K₀ - A₀) := by
      dsimp only [L₀, B₀, C₀]; ring
    rw [hrew]
    exact hq

private lemma regime1_plin_add_qreal_nonneg {α v : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (y : ℝ) :
    let s := 1 - v
    let K₀ := v * (1 - 49 * α ^ 2 / 9 * s)
    let L₀ := (14 * α / 3) * v * s
    let A₀ := (14 * α + 76 * α ^ 3) / 9 * v ^ 2
    let B₀ := (1 + 71 * α ^ 2 / 9) * v * s
    let C₀ := 2 * α * s ^ 2
    0 ≤ (K₀ + L₀ * y + s ^ 2 * y ^ 2) + (A₀ + B₀ * y + C₀ * y ^ 2) := by
  intro s K₀ L₀ A₀ B₀ C₀
  obtain ⟨_, _, h49, _, _, _, _⟩ := regime1_alpha_bounds hα₀ hα₁
  have hs0 : 0 ≤ s := sub_nonneg.mpr hv1
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have hv_one : v = 1 := by linarith only [hs_zero, show s = 1 - v from rfl]
    have hid : (K₀ + L₀ * y + s ^ 2 * y ^ 2) + (A₀ + B₀ * y + C₀ * y ^ 2) =
        1 + (14 * α + 76 * α ^ 3) / 9 := by
      dsimp only [K₀, L₀, A₀, B₀, C₀]
      rw [← hs_zero, hv_one]; ring
    rw [hid]
    positivity
  · have ha2_pos : 0 < (1 + 2 * α) * s ^ 2 := by positivity
    let bp0 : ℝ := 4 * (1 + 2 * α) * (1 - 49 * α ^ 2 / 9)
    let bp1 : ℝ := 4 * (1 + 2 * α) * (1 + (14 * α + 76 * α ^ 3) / 9) -
      (1 + 14 * α / 3 + 71 * α ^ 2 / 9) ^ 2
    have hbp0 : 0 ≤ bp0 := mul_nonneg (by linarith only [hα₀]) h49
    have hbp1 : 0 ≤ bp1 := poly_bp1_nonneg hα₀.le hα₁
    have hid : 4 * ((1 + 2 * α) * s ^ 2) * (K₀ + A₀) -
        ((14 * α / 3 + 1 + 71 * α ^ 2 / 9) * v * s) ^ 2 =
        v * s ^ 2 * (s * bp0 + v * bp1) := by
      dsimp only [bp0, bp1, K₀, A₀, s]
      ring
    have hpos_rhs : 0 ≤ v * s ^ 2 * (s * bp0 + v * bp1) :=
      mul_nonneg (mul_nonneg hv0 (sq_nonneg s))
        (add_nonneg (mul_nonneg hs0 hbp0) (mul_nonneg hv0 hbp1))
    have hdisc : ((14 * α / 3 + 1 + 71 * α ^ 2 / 9) * v * s) ^ 2 ≤
        4 * ((1 + 2 * α) * s ^ 2) * (K₀ + A₀) := by linarith only [hid, hpos_rhs]
    have hq := quad_nonneg_of_pos ha2_pos hdisc (x := y)
    have hrew : (K₀ + L₀ * y + s ^ 2 * y ^ 2) + (A₀ + B₀ * y + C₀ * y ^ 2) =
        ((1 + 2 * α) * s ^ 2) * y ^ 2 +
          ((14 * α / 3 + 1 + 71 * α ^ 2 / 9) * v * s) * y + (K₀ + A₀) := by
      dsimp only [L₀, B₀, C₀]; ring
    rw [hrew]
    exact hq

private noncomputable def r1U₂ (α v : ℝ) : ℝ :=
  (1 - v) ^ 4 - (2 * α * (1 - v) ^ 2) ^ 2

private noncomputable def r1U₁ (α v : ℝ) : ℝ :=
  2 * (v * (1 - 49 * α ^ 2 / 9 * (1 - v))) * (1 - v) ^ 2 +
    2 * ((14 * α + 76 * α ^ 3) / 9 * v ^ 2) * (2 * α * (1 - v) ^ 2) -
    ((1 + 71 * α ^ 2 / 9) * v * (1 - v)) ^ 2 -
    α ^ 2 / 9 * (84 - 608 * α ^ 2) * v ^ 2 * (1 - v) ^ 2

private noncomputable def r1U₀ (α v : ℝ) : ℝ :=
  (v * (1 - 49 * α ^ 2 / 9 * (1 - v))) ^ 2 - ((14 * α + 76 * α ^ 3) / 9 * v ^ 2) ^ 2

private lemma regime1_u_quad_sum_nonneg {α v : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ r1U₂ α v + r1U₁ α v + r1U₀ α v := by
  obtain ⟨_, ht_eighth, h49, h4a, _, _, hth⟩ := regime1_alpha_bounds hα₀ hα₁
  let s : ℝ := 1 - v
  have hs0 : 0 ≤ s := sub_nonneg.mpr hv1
  let θ : ℝ := (14 * α + 76 * α ^ 3) / 9
  let k0 : ℝ := 1 - 49 * α ^ 2 / 9
  let bc : ℝ := 1 + 71 * α ^ 2 / 9
  let cx2c : ℝ := (14 * α / 3) ^ 2 - 8 * α * θ
  let b1 : ℝ := 2 * k0
  let b2 : ℝ := 2 + k0 ^ 2 + 4 * α * θ - bc ^ 2 - cx2c
  have hid : r1U₂ α v + r1U₁ α v + r1U₀ α v =
      (1 - θ ^ 2) * v ^ 4 + (1 - 4 * α ^ 2) * s ^ 4 +
        2 * k0 * v * s * (s - v) ^ 2 + (2 * b1 + b2) * v ^ 2 * s ^ 2 := by
    dsimp only [r1U₂, r1U₁, r1U₀, b1, b2, θ, k0, bc, cx2c, s]
    ring
  have hth2 : 0 ≤ 1 - θ ^ 2 := by
    have hth0 : 0 ≤ θ := by dsimp only [θ]; positivity
    have hth1 : θ ≤ 1 := by dsimp only [θ]; linarith only [hth]
    nlinarith only [hth0, hth1]
  have hb12 : 0 ≤ 2 * b1 + b2 := by
    have h81 : 81 * (2 * b1 + b2) = 486 - 4176 * α ^ 2 + 5568 * α ^ 4 := by
      dsimp only [b1, b2, k0, θ, bc, cx2c]; ring
    have h1 : 0 ≤ 1 / 8 - α ^ 2 := sub_nonneg.mpr ht_eighth
    have h2 : 0 ≤ 4176 - 5568 * (1 / 8 + α ^ 2) := by linarith only [ht_eighth, sq_nonneg α]
    have hid81 : 486 - 4176 * α ^ 2 + 5568 * α ^ 4 =
        51 + (1 / 8 - α ^ 2) * (4176 - 5568 * (1 / 8 + α ^ 2)) := by ring
    have hpos81 : 0 ≤ 486 - 4176 * α ^ 2 + 5568 * α ^ 4 := by
      rw [hid81]
      exact add_nonneg (by norm_num) (mul_nonneg h1 h2)
    linarith only [h81, hpos81]
  rw [hid]
  have hk0 : 0 ≤ k0 := h49
  positivity

private noncomputable def r1Q₀ (α : ℝ) : ℝ :=
  2 * (1 - 49 * α ^ 2 / 9)

private noncomputable def r1Q₁ (α : ℝ) : ℝ :=
  98 * α ^ 2 / 9 + 4 * α * ((14 * α + 76 * α ^ 3) / 9) -
    (1 + 71 * α ^ 2 / 9) ^ 2 - ((14 * α / 3) ^ 2 - 8 * α * ((14 * α + 76 * α ^ 3) / 9))

private lemma regime1_v_gt_045 {α v : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hv0 : 0 ≤ v) (hqv_neg : r1Q₀ α + r1Q₁ α * v < 0) :
    9 / 20 < v := by
  obtain ⟨_, ht_eighth, h49, _, _, _, _⟩ := regime1_alpha_bounds hα₀ hα₁
  have ht0 : 0 ≤ α ^ 2 := sq_nonneg α
  have hq0_pos : 0 ≤ r1Q₀ α := by dsimp only [r1Q₀]; linarith only [h49]
  have hq045_pos : 0 ≤ r1Q₀ α + r1Q₁ α * (9 / 20) := by
    have h81 : 81 * 20 * (r1Q₀ α + r1Q₁ α * (9 / 20)) =
        2511 - 23472 * α ^ 2 + 28503 * α ^ 4 := by
      dsimp only [r1Q₀, r1Q₁]; ring
    have h1 : 0 ≤ 1 / 8 - α ^ 2 := sub_nonneg.mpr ht_eighth
    have h2 : 0 ≤ 23472 - 28503 * (1 / 8 + α ^ 2) := by linarith only [ht_eighth, ht0]
    have hid : 2511 - 23472 * α ^ 2 + 28503 * α ^ 4 =
        (2511 - 23472 / 8 + 28503 / 64) +
          (1 / 8 - α ^ 2) * (23472 - 28503 * (1 / 8 + α ^ 2)) := by ring
    have hpos81 : 0 ≤ 2511 - 23472 * α ^ 2 + 28503 * α ^ 4 := by
      rw [hid]; exact add_nonneg (by norm_num) (mul_nonneg h1 h2)
    linarith only [h81, hpos81]
  by_contra hle
  have hv_le : v ≤ 9 / 20 := not_lt.mp hle
  have hid : r1Q₀ α + r1Q₁ α * v =
      (1 - 20 / 9 * v) * r1Q₀ α + (20 / 9 * v) * (r1Q₀ α + r1Q₁ α * (9 / 20)) := by ring
  have hqv_nn : 0 ≤ r1Q₀ α + r1Q₁ α * v := by
    rw [hid]
    exact add_nonneg (mul_nonneg (by linarith only [hv_le]) hq0_pos)
      (mul_nonneg (by linarith only [hv0]) hq045_pos)
  linarith only [hqv_neg, hqv_nn]

private lemma regime1_v_lt_090 {α v : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hα_hi : 29 / 100 < α) (hv1 : v ≤ 1) (hs_pos : 0 < 1 - v)
    (hlow' : -2 * ((1 - v) ^ 4 * (1 - 4 * α ^ 2)) <
      v * (1 - v) ^ 2 * (r1Q₀ α + r1Q₁ α * v)) :
    v < 9 / 10 := by
  obtain ⟨_, ht_eighth, _, h4a, _, _, _⟩ := regime1_alpha_bounds hα₀ hα₁
  have ht0 : 0 ≤ α ^ 2 := sq_nonneg α
  have hα_mid_sq : (29 / 100) ^ 2 ≤ α ^ 2 := by nlinarith only [hα_hi]
  let m2c : ℝ := 1 - 4 * α ^ 2
  have hq1_neg : r1Q₁ α ≤ 0 := by
    have h81 : 81 * r1Q₁ α = -81 - 648 * α ^ 2 + 3167 * (α ^ 2) ^ 2 := by
      dsimp only [r1Q₁]; ring
    have ht4 : (α ^ 2) ^ 2 ≤ 1 / 64 := by nlinarith only [ht0, ht_eighth]
    linarith only [h81, ht0, ht4]
  have he090 : (9 / 10) * (r1Q₀ α + r1Q₁ α * (9 / 10)) + 2 * m2c * (1 - 9 / 10) < 0 := by
    have h8100 : 8100 * ((9 / 10) * (r1Q₀ α + r1Q₁ α * (9 / 10)) + 2 * m2c * (1 - 9 / 10)) =
        9639 - 138348 * α ^ 2 + 256527 * (α ^ 2) ^ 2 := by
      dsimp only [r1Q₀, r1Q₁, m2c]; ring
    have hval_e : 9639 - 138348 * (841 / 10000 : ℝ) +
        256527 * (841 / 10000 : ℝ) ^ 2 < 0 := by norm_num
    have h1 : 0 ≤ α ^ 2 - 841 / 10000 := by linarith only [hα_mid_sq]
    have h2 : 0 ≤ 138348 - 256527 * (841 / 10000 + α ^ 2) := by linarith only [ht_eighth]
    have hid : 9639 - 138348 * α ^ 2 + 256527 * (α ^ 2) ^ 2 =
        (9639 - 138348 * (841 / 10000) + 256527 * (841 / 10000) ^ 2) -
          (α ^ 2 - 841 / 10000) * (138348 - 256527 * (841 / 10000 + α ^ 2)) := by ring
    have hneg_e : 9639 - 138348 * α ^ 2 + 256527 * (α ^ 2) ^ 2 < 0 := by
      rw [hid]; linarith only [hval_e, mul_nonneg h1 h2]
    linarith only [h8100, hneg_e]
  have hq090_neg : r1Q₀ α + r1Q₁ α * (9 / 10) < 0 := by
    have hm2_nn : 0 ≤ m2c := h4a
    linarith only [he090, hm2_nn]
  by_contra hle
  have hv_ge : 9 / 10 ≤ v := not_lt.mp hle
  have hqv_le : r1Q₀ α + r1Q₁ α * v ≤ r1Q₀ α + r1Q₁ α * (9 / 10) := by
    nlinarith only [hq1_neg, hv_ge]
  have he_v : v * (r1Q₀ α + r1Q₁ α * v) + 2 * m2c * (1 - v) ≤
      (9 / 10) * (r1Q₀ α + r1Q₁ α * (9 / 10)) + 2 * m2c * (1 - 9 / 10) := by
    have h1 : v * (r1Q₀ α + r1Q₁ α * v) ≤ (9 / 10) * (r1Q₀ α + r1Q₁ α * (9 / 10)) := by
      nlinarith only [hv_ge, hqv_le, hq090_neg]
    have h2 : 2 * m2c * (1 - v) ≤ 2 * m2c * (1 - 9 / 10) := by nlinarith only [h4a, hv_ge]
    linarith only [h1, h2]
  have hs2_le : (1 - v) ^ 2 ≤ 1 - v := by nlinarith only [hv_ge, hv1]
  have hle_m : v * (r1Q₀ α + r1Q₁ α * v) + 2 * m2c * (1 - v) ^ 2 ≤
      v * (r1Q₀ α + r1Q₁ α * v) + 2 * m2c * (1 - v) := by
    have hm2_nn : 0 ≤ m2c := h4a
    nlinarith only [hm2_nn, hs2_le]
  have hid : (1 - v) ^ 2 * (v * (r1Q₀ α + r1Q₁ α * v) + 2 * m2c * (1 - v) ^ 2) =
      v * (1 - v) ^ 2 * (r1Q₀ α + r1Q₁ α * v) + 2 * ((1 - v) ^ 4 * m2c) := by ring
  have hpos_lhs : 0 < (1 - v) ^ 2 * (v * (r1Q₀ α + r1Q₁ α * v) + 2 * m2c * (1 - v) ^ 2) := by
    dsimp only [m2c] at hid ⊢
    linarith only [hid, hlow']
  have he_pos : 0 < v * (r1Q₀ α + r1Q₁ α * v) + 2 * m2c * (1 - v) ^ 2 :=
    (mul_pos_iff.mp hpos_lhs).elim And.right (fun h ↦ absurd h.1 (sq_pos_of_pos hs_pos).not_gt)
  linarith only [he090, he_v, hle_m, he_pos]

private lemma regime1_u_quad_disc_nonneg {α v : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (-2 * r1U₂ α v) < r1U₁ α v → r1U₁ α v < 0 →
      r1U₁ α v ^ 2 ≤ 4 * r1U₂ α v * r1U₀ α v := by
  intro hlow hhigh
  obtain ⟨ht, _, _, h4a, _, _, _⟩ := regime1_alpha_bounds hα₀ hα₁
  have ht0 : 0 ≤ α ^ 2 := sq_nonneg α
  let s : ℝ := 1 - v
  have hs0 : 0 ≤ s := sub_nonneg.mpr hv1
  have hs_pos : 0 < s := by
    by_contra hle
    have hs0' : s = 0 := le_antisymm (le_of_not_gt hle) hs0
    have hu10 : r1U₁ α v = 0 := by dsimp only [r1U₁]; rw [show 1 - v = 0 from hs0']; ring
    linarith only [hhigh, hu10]
  have hv_pos : 0 < v := by
    by_contra hle
    have hv0' : v = 0 := le_antisymm (le_of_not_gt hle) hv0
    have hu10 : r1U₁ α v = 0 := by dsimp only [r1U₁]; rw [hv0']; ring
    linarith only [hhigh, hu10]
  let k0c : ℝ := 1 - 49 * α ^ 2 / 9
  let k1c : ℝ := 49 * α ^ 2 / 9
  let ac : ℝ := (14 * α + 76 * α ^ 3) / 9
  let q0 : ℝ := r1Q₀ α
  let q1 : ℝ := r1Q₁ α
  let qv : ℝ := q0 + q1 * v
  have hu1_fac : r1U₁ α v = v * s ^ 2 * qv := by
    dsimp only [r1U₁, qv, q0, q1, r1Q₀, r1Q₁, s]; ring
  have hqv_neg : qv < 0 := by
    have hvs_pos : 0 < v * s ^ 2 := mul_pos hv_pos (sq_pos_of_pos hs_pos)
    rw [hu1_fac] at hhigh
    exact (mul_neg_iff.mp hhigh).elim And.right (fun h ↦ absurd h.1 hvs_pos.not_gt)
  have hv_gt_045 : 9 / 20 < v := regime1_v_gt_045 hα₀ hα₁ hv0 hqv_neg
  let m2c : ℝ := 1 - 4 * α ^ 2
  let d0 : ℝ := 4 * m2c * k0c ^ 2 - q0 ^ 2
  let d1 : ℝ := 8 * m2c * k0c * k1c - 2 * q0 * q1
  let d2 : ℝ := 4 * m2c * (k1c ^ 2 - ac ^ 2) - q1 ^ 2
  let dv : ℝ := d0 + d1 * v + d2 * v ^ 2
  have hdisc_fac : 4 * r1U₂ α v * r1U₀ α v - r1U₁ α v ^ 2 = v ^ 2 * s ^ 4 * dv := by
    dsimp only [r1U₂, r1U₀, r1U₁, dv, d0, d1, d2, m2c, k0c, k1c, ac, q0, q1, r1Q₀, r1Q₁, s]
    ring
  have hd2_neg : d2 ≤ 0 := by
    have hk_ac : k1c ≤ ac := by
      have hq : 0 ≤ 14 - 49 * α + 76 * α ^ 2 := by
        have hsq : 76 * (14 - 49 * α + 76 * α ^ 2) = (76 * α - 49 / 2) ^ 2 + 1855 / 4 := by
          ring
        nlinarith only [hsq, sq_nonneg (76 * α - 49 / 2)]
      have hid : ac - k1c = α * (14 - 49 * α + 76 * α ^ 2) / 9 := by
        dsimp only [ac, k1c]; ring
      linarith only [hid, div_nonneg (mul_nonneg hα₀.le hq) (by norm_num : (0 : ℝ) ≤ 9)]
    have hk1_nn : 0 ≤ k1c := by dsimp only [k1c]; positivity
    have hac_nn : 0 ≤ ac := by dsimp only [ac]; positivity
    have hsq_le : k1c ^ 2 - ac ^ 2 ≤ 0 := by nlinarith only [hk_ac, hk1_nn, hac_nn]
    have hprod_le : m2c * (k1c ^ 2 - ac ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h4a hsq_le
    dsimp only [d2]
    linarith only [hprod_le, sq_nonneg q1]
  have hd045 : 0 ≤ d0 + d1 * (9 / 20) + d2 * (9 / 20) ^ 2 := by
    have hid : d0 + d1 * (9 / 20) + d2 * (9 / 20) ^ 2 =
        639 / 400 + 3 * α ^ 2 - (87733 / 600) * (α ^ 2) ^ 2 +
          (10631 / 27) * (α ^ 2) ^ 3 - (2544193 / 32400) * (α ^ 2) ^ 4 := by
      dsimp only [d0, d1, d2, m2c, k0c, k1c, ac, q0, q1, r1Q₀, r1Q₁]; ring
    rw [hid]
    exact d_at_045_nonneg ht0 ht
  suffices hdv_nn : 0 ≤ dv by
    have hprod := mul_nonneg (mul_nonneg (sq_nonneg v) (pow_nonneg hs0 4)) hdv_nn
    linarith only [hdisc_fac, hprod]
  have hneg_d2 : 0 ≤ -d2 := neg_nonneg.mpr hd2_neg
  have hsub1 : 0 ≤ v - 9 / 20 := by linarith only [hv_gt_045]
  rcases le_or_gt α (29 / 100) with hα_lo | hα_hi
  · have ht_mid : α ^ 2 ≤ (29 / 100) ^ 2 := by nlinarith only [hα₀, hα_lo]
    have hd100 : 0 ≤ d0 + d1 * 1 + d2 * 1 ^ 2 := by
      have hid : d0 + d1 * 1 + d2 * 1 ^ 2 =
          3 + (980 / 81) * α ^ 2 - (40610 / 81) * (α ^ 2) ^ 2 +
            (1175276 / 729) * (α ^ 2) ^ 3 - (2544193 / 6561) * (α ^ 2) ^ 4 := by
        dsimp only [d0, d1, d2, m2c, k0c, k1c, ac, q0, q1, r1Q₀, r1Q₁]; ring
      rw [hid]
      exact d_at_100_nonneg ht0 ht_mid
    have hid : dv =
        (1 - v) / (11 / 20) * (d0 + d1 * (9 / 20) + d2 * (9 / 20) ^ 2) +
          (v - 9 / 20) / (11 / 20) * (d0 + d1 * 1 + d2 * 1 ^ 2) +
          (-d2) * (v - 9 / 20) * (1 - v) := by
      dsimp only [dv]; ring
    rw [hid]
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hs0 (by norm_num)) hd045)
        (mul_nonneg (div_nonneg hsub1 (by norm_num)) hd100))
      (mul_nonneg (mul_nonneg hneg_d2 hsub1) hs0)
  · have hlow' : -2 * (s ^ 4 * m2c) < v * s ^ 2 * qv := by
      rwa [← hu1_fac, ← show r1U₂ α v = s ^ 4 * m2c by dsimp only [r1U₂, m2c, s]; ring]
    have hv_lt_090 : v < 9 / 10 := regime1_v_lt_090 hα₀ hα₁ hα_hi hv1 hs_pos hlow'
    have hd090 : 0 ≤ d0 + d1 * (9 / 10) + d2 * (9 / 10) ^ 2 := by
      have hid : d0 + d1 * (9 / 10) + d2 * (9 / 10) ^ 2 =
          279 / 100 + (58 / 5) * α ^ 2 - (197899 / 450) * (α ^ 2) ^ 2 +
            (111598 / 81) * (α ^ 2) ^ 3 - (2544193 / 8100) * (α ^ 2) ^ 4 := by
        dsimp only [d0, d1, d2, m2c, k0c, k1c, ac, q0, q1, r1Q₀, r1Q₁]; ring
      rw [hid]
      exact d_at_090_nonneg ht0 ht
    have hid : dv =
        (9 / 10 - v) / (9 / 20) * (d0 + d1 * (9 / 20) + d2 * (9 / 20) ^ 2) +
          (v - 9 / 20) / (9 / 20) * (d0 + d1 * (9 / 10) + d2 * (9 / 10) ^ 2) +
          (-d2) * (v - 9 / 20) * (9 / 10 - v) := by
      dsimp only [dv]; ring
    rw [hid]
    have hsub2 : 0 ≤ 9 / 10 - v := by linarith only [hv_lt_090]
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hsub2 (by norm_num)) hd045)
        (mul_nonneg (div_nonneg hsub1 (by norm_num)) hd090))
      (mul_nonneg (mul_nonneg hneg_d2 hsub1) hsub2)

private lemma regime1_u_quad_nonneg {α v u : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let s := 1 - v
    let K₀ := v * (1 - 49 * α ^ 2 / 9 * s)
    let A₀ := (14 * α + 76 * α ^ 3) / 9 * v ^ 2
    let B₀ := (1 + 71 * α ^ 2 / 9) * v * s
    let C₀ := 2 * α * s ^ 2
    let Cx₂ := α ^ 2 / 9 * (84 - 608 * α ^ 2) * v ^ 2 * s ^ 2
    0 ≤ (K₀ + s ^ 2 * u) ^ 2 - (A₀ ^ 2 - 2 * A₀ * C₀ * u + B₀ ^ 2 * u + C₀ ^ 2 * u ^ 2) -
      Cx₂ * u := by
  intro s K₀ A₀ B₀ C₀ Cx₂
  obtain ⟨_, _, h49, h4a, _, _, hth⟩ := regime1_alpha_bounds hα₀ hα₁
  have hs0 : 0 ≤ s := sub_nonneg.mpr hv1
  have hsplit : (K₀ + s ^ 2 * u) ^ 2 -
      (A₀ ^ 2 - 2 * A₀ * C₀ * u + B₀ ^ 2 * u + C₀ ^ 2 * u ^ 2) - Cx₂ * u =
      r1U₂ α v * u ^ 2 + r1U₁ α v * u + r1U₀ α v := by
    dsimp only [r1U₂, r1U₁, r1U₀, K₀, A₀, B₀, C₀, Cx₂, s]; ring
  rw [hsplit]
  have hu2c_nonneg : 0 ≤ r1U₂ α v := by
    rw [show r1U₂ α v = (1 - 4 * α ^ 2) * s ^ 4 by dsimp only [r1U₂, s]; ring]
    positivity
  have hu0c_nonneg : 0 ≤ r1U₀ α v := by
    have hKA : 0 ≤ K₀ - A₀ := by
      have hid : K₀ - A₀ =
          v * (s * (1 - 49 * α ^ 2 / 9) + v * (1 - (14 * α + 76 * α ^ 3) / 9)) := by
        dsimp only [K₀, A₀, s]; ring
      rw [hid]
      positivity
    have hKA_add : 0 ≤ K₀ + A₀ := by
      have h49s : 0 ≤ 1 - 49 * α ^ 2 / 9 * s := by
        nlinarith only [h49, hs0, hv0, show s = 1 - v from rfl]
      dsimp only [K₀, A₀]
      positivity
    rw [show r1U₀ α v = (K₀ - A₀) * (K₀ + A₀) by dsimp only [r1U₀, K₀, A₀, s]; ring]
    exact mul_nonneg hKA hKA_add
  exact quad_nonneg_on_Icc_zero_one hu0 hu1 hu2c_nonneg hu0c_nonneg
    (regime1_u_quad_sum_nonneg hα₀ hα₁ hv0 hv1)
    (regime1_u_quad_disc_nonneg hα₀ hα₁ hv0 hv1)

private lemma regime1_core_ineq {α r : ℝ} {t₂ : ℂ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht₂ : ‖t₂‖ ≤ 1) :
    let m₂ : ℂ := (r ^ 2 : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * t₂
    let rhs : ℝ := 1 - ‖m₂‖ ^ 2 + (1 - 7 * α / 3) ^ 2 * r ^ 2 * (1 - r ^ 2) -
      2 * (1 - 7 * α / 3) * r ^ 2 * (1 - m₂.re)
    let R : ℂ := (((14 * α + 76 * α ^ 3) / 9 * (r ^ 2) ^ 2 : ℝ) : ℂ) +
      (((1 + 71 * α ^ 2 / 9) * r ^ 2 * (1 - r ^ 2) : ℝ) : ℂ) * t₂ +
      ((2 * α * (1 - r ^ 2) ^ 2 : ℝ) : ℂ) * t₂ ^ 2
    ‖R‖ ≤ 1 - rhs := by
  intro m₂ rhs R
  obtain ⟨_, _, h49, _, _, h84, _⟩ := regime1_alpha_bounds hα₀ hα₁
  let A : ℝ := 1 - 7 * α / 3
  let v : ℝ := r ^ 2
  let s : ℝ := 1 - v
  let x : ℝ := t₂.re
  let u : ℝ := ‖t₂‖ ^ 2
  have hv0 : 0 ≤ v := sq_nonneg r
  have hv1 : v ≤ 1 := by nlinarith only [hr₀, hr₁]
  have hs0 : 0 ≤ s := sub_nonneg.mpr hv1
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by nlinarith only [norm_nonneg t₂, ht₂]
  have hx2u : x ^ 2 ≤ u := by
    have hns : u = t₂.re ^ 2 + t₂.im ^ 2 := by
      dsimp only [u]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    linarith only [hns, sq_nonneg t₂.im, show x = t₂.re from rfl]
  let K₀ : ℝ := v * (1 - 49 * α ^ 2 / 9 * s)
  let L₀ : ℝ := (14 * α / 3) * v * s
  let A₀ : ℝ := (14 * α + 76 * α ^ 3) / 9 * v ^ 2
  let B₀ : ℝ := (1 + 71 * α ^ 2 / 9) * v * s
  let C₀ : ℝ := 2 * α * s ^ 2
  have hm2_v : m₂ = (v : ℂ) + (s : ℂ) * t₂ := by dsimp only [m₂, v, s]; push_cast; rfl
  have him2 : t₂.im ^ 2 = u - x ^ 2 := by
    dsimp only [u, x]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hm2_re : m₂.re = v + s * x := by
    rw [hm2_v]; dsimp only [x]; simp [Complex.add_re, Complex.mul_re]
  have hm2_norm : ‖m₂‖ ^ 2 = v ^ 2 + 2 * v * s * x + s ^ 2 * u := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hm2_im : m₂.im = s * t₂.im := by
      rw [hm2_v]; simp [Complex.add_im, Complex.mul_im]
    rw [hm2_re, hm2_im]
    linear_combination s ^ 2 * him2
  have h1mr : 1 - rhs = K₀ + L₀ * x + s ^ 2 * u := by
    dsimp only [rhs, K₀, L₀]
    rw [hm2_norm, hm2_re]
    dsimp only [v, s]
    ring
  have hone_mr_nonneg : 0 ≤ 1 - rhs := by
    rw [h1mr]
    have hid : K₀ + L₀ * x + s ^ 2 * u =
        s ^ 2 * (u - x ^ 2) + (s * x + 7 * α / 3 * v) ^ 2 + v * (1 - 49 * α ^ 2 / 9) := by
      dsimp only [K₀, L₀, s]
      ring
    rw [hid]
    have hx2u' : 0 ≤ u - x ^ 2 := sub_nonneg.mpr hx2u
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) hx2u')
      (sq_nonneg (s * x + 7 * α / 3 * v))) (mul_nonneg hv0 h49)
  suffices hsq : ‖R‖ ^ 2 ≤ (1 - rhs) ^ 2 by nlinarith only [norm_nonneg R, hone_mr_nonneg, hsq]
  have hR_norm : ‖R‖ ^ 2 =
      A₀ ^ 2 - 2 * A₀ * C₀ * u + B₀ ^ 2 * u + C₀ ^ 2 * u ^ 2 +
        2 * B₀ * (A₀ + C₀ * u) * x + 4 * A₀ * C₀ * x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hRre : R.re = A₀ + B₀ * x + C₀ * (2 * x ^ 2 - u) := by
      have ht2sq : (t₂ ^ 2).re = 2 * x ^ 2 - u := by
        dsimp only [u, x]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re]
        ring
      dsimp only [R, A₀, B₀, C₀, v, s]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [ht2sq]
    have hRim : R.im = t₂.im * (B₀ + 2 * C₀ * x) := by
      have ht2sq : (t₂ ^ 2).im = 2 * x * t₂.im := by
        dsimp only [x]; rw [sq, Complex.mul_im]; ring
      dsimp only [R, A₀, B₀, C₀, v, s]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, zero_add]
      rw [ht2sq]; ring
    rw [hRre, hRim]
    linear_combination (B₀ + 2 * C₀ * x) ^ 2 * him2
  let Cx₂ : ℝ := α ^ 2 / 9 * (84 - 608 * α ^ 2) * v ^ 2 * s ^ 2
  let Cx₁ : ℝ := 2 * L₀ * (K₀ + s ^ 2 * u) - 2 * B₀ * (A₀ + C₀ * u)
  let Cx₀ : ℝ := (K₀ + s ^ 2 * u) ^ 2 - (A₀ ^ 2 - 2 * A₀ * C₀ * u + B₀ ^ 2 * u + C₀ ^ 2 * u ^ 2)
  have hD_eq : (1 - rhs) ^ 2 - ‖R‖ ^ 2 = Cx₂ * x ^ 2 + Cx₁ * x + Cx₀ := by
    rw [h1mr, hR_norm]
    dsimp only [Cx₂, Cx₁, Cx₀, L₀, A₀, C₀]
    ring
  have hCx2_nonneg : 0 ≤ Cx₂ := by dsimp only [Cx₂]; positivity
  have hbd_eval : ∀ y : ℝ, y ^ 2 = u → 0 ≤ Cx₂ * u + Cx₁ * y + Cx₀ := fun y hy ↦ by
    have hid : Cx₂ * u + Cx₁ * y + Cx₀ =
        ((K₀ + L₀ * y + s ^ 2 * y ^ 2) - (A₀ + B₀ * y + C₀ * y ^ 2)) *
          ((K₀ + L₀ * y + s ^ 2 * y ^ 2) + (A₀ + B₀ * y + C₀ * y ^ 2)) := by
      dsimp only [Cx₂, Cx₁, Cx₀]
      rw [← hy]
      dsimp only [L₀, A₀, C₀]
      ring
    rw [hid]
    exact mul_nonneg (regime1_plin_sub_qreal_nonneg hα₀ hα₁ hv0 hv1 y)
      (regime1_plin_add_qreal_nonneg hα₀ hα₁ hv0 hv1 y)
  have hpos : 0 ≤ Cx₂ * u + Cx₁ * Real.sqrt u + Cx₀ :=
    hbd_eval (Real.sqrt u) (Real.sq_sqrt hu0)
  have hneg : 0 ≤ Cx₂ * u - Cx₁ * Real.sqrt u + Cx₀ := by
    have h := hbd_eval (-Real.sqrt u) (by rw [neg_sq, Real.sq_sqrt hu0])
    linarith only [h]
  have hint : 0 ≤ Cx₀ - Cx₂ * u := regime1_u_quad_nonneg hα₀ hα₁ hv0 hv1 hu0 hu1
  have hD_nn := quad_nonneg_of_sq_le hu0 hx2u hCx2_nonneg hpos hneg hint
  linarith only [hD_eq, hD_nn]

private lemma regime1_moment_bound {α r : ℝ} {t₂ : ℂ} (hα₀ : 0 < α) (hα₁ : α ≤ 35017 / 100000)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht₂ : ‖t₂‖ ≤ 1)
    (μ : Measure Circle) [IsProbabilityMeasure μ] (hm₁ : circleMoment μ 1 = (r : ℂ))
    (hm₂ : circleMoment μ 2 = (r ^ 2 : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * t₂) :
    ‖circleMoment μ 4 + (2 * (α : ℂ) - 1) * circleMoment μ 2 ^ 2 +
      ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
      ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) *
        circleMoment μ 2 +
      (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
        76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4‖ ≤ 1 := by
  let A : ℝ := 1 - 7 * α / 3
  obtain ⟨hU, hU1, hU2, hU_norm⟩ := herglotz_quad_integrals μ A r hm₁
  let C : ℂ := circleMoment μ 2 - ((A * r ^ 2 : ℝ) : ℂ)
  have hQ₁ : ‖circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
      ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2 - C ^ 2‖ ≤
      (1 + (A ^ 2 - 2 * A) * r ^ 2) - ‖C‖ ^ 2 := by
    rw [← hU2, ← hU_norm]
    exact norm_integral_sub_const_sq_le μ hU hU1
  have hnorm_C_sq : ‖C‖ ^ 2 =
      ‖circleMoment μ 2‖ ^ 2 - 2 * A * r ^ 2 * (circleMoment μ 2).re + A ^ 2 * (r ^ 2) ^ 2 := by
    have hC_eq : C = circleMoment μ 2 - ((A * r ^ 2 : ℝ) : ℂ) := rfl
    rw [hC_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  have hrhs_eq : (1 + (A ^ 2 - 2 * A) * r ^ 2) - ‖C‖ ^ 2 =
      1 - ‖circleMoment μ 2‖ ^ 2 + A ^ 2 * r ^ 2 * (1 - r ^ 2) -
        2 * A * r ^ 2 * (1 - (circleMoment μ 2).re) := by
    rw [hnorm_C_sq]; ring
  let R : ℂ := (((14 * α + 76 * α ^ 3) / 9 * (r ^ 2) ^ 2 : ℝ) : ℂ) +
    (((1 + 71 * α ^ 2 / 9) * r ^ 2 * (1 - r ^ 2) : ℝ) : ℂ) * t₂ +
    ((2 * α * (1 - r ^ 2) ^ 2 : ℝ) : ℂ) * t₂ ^ 2
  have hS_split : circleMoment μ 4 + (2 * (α : ℂ) - 1) * circleMoment μ 2 ^ 2 +
      ((14 * (α : ℂ) / 3 - 2) * (r : ℂ)) * circleMoment μ 3 +
      ((4 - 40 * (α : ℂ) / 3 + 40 * (α : ℂ) ^ 2 / 3) * (r : ℂ) ^ 2) *
        circleMoment μ 2 +
      (-2 + 74 * (α : ℂ) / 9 - 40 * (α : ℂ) ^ 2 / 3 +
        76 * (α : ℂ) ^ 3 / 9) * (r : ℂ) ^ 4 =
      (circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
        ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2 - C ^ 2) + R := by
    dsimp only [R, C, A]
    rw [hm₂]
    push_cast
    ring
  have hcore := regime1_core_ineq hα₀ hα₁ hr₀ hr₁ ht₂
  dsimp only at hcore
  rw [← hm₂] at hcore
  rw [hS_split]
  calc ‖(circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
          ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2 - C ^ 2) + R‖
      ≤ ‖circleMoment μ 4 - 2 * (A * r : ℂ) * circleMoment μ 3 +
          ((A ^ 2 * r ^ 2 : ℝ) : ℂ) * circleMoment μ 2 - C ^ 2‖ + ‖R‖ := norm_add_le _ _
    _ ≤ (1 - ‖circleMoment μ 2‖ ^ 2 + A ^ 2 * r ^ 2 * (1 - r ^ 2) -
          2 * A * r ^ 2 * (1 - (circleMoment μ 2).re)) + ‖R‖ := by
        linarith only [hQ₁, hrhs_eq]
    _ ≤ 1 := by
        dsimp only [A]
        linarith only [hcore]

end RegimeOne

/-! ### Public fifth-coefficient bounds and sharp extremal realizations -/

section PublicTheorems

/-- **Ali–Singh fifth-coefficient bound (small-$\alpha$ regime, polynomial hypothesis).** For
every `f` in `Complex.IsStronglyStarlikeOfOrder α` with `0 < α ≤ 1` satisfying
`228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0`, `‖taylorCoeffZero f 5‖ ≤ α / 2`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_poly_nonpos {α : ℝ} {f : ℂ → ℂ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hpoly : 228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0)
    (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 5‖ ≤ α / 2 := by
  have hα_lt : α ≤ 35017 / 100000 :=
    ((aliSinghAlphaOne_le_iff ⟨hα₀, hα₁⟩).mp hpoly).trans aliSinghAlphaOne_bounds.2.le
  obtain ⟨μ, hμ, r, t₂, hr₀, hr₁, ht₂, hm₁, hm₂, hrep⟩ :=
    exists_circle_moment_repr_of_stronglyStarlike hα₀ hα₁ hf
  have hmom := regime1_moment_bound hα₀ hα_lt hr₀ hr₁ ht₂ μ hm₁ hm₂
  rw [hrep]
  nlinarith only [hα₀, hmom]

/-- **Ali–Singh fifth-coefficient bound (small-$\alpha$ regime, threshold form).** For every
`f` in `Complex.IsStronglyStarlikeOfOrder α` with `0 < α ≤ Complex.aliSinghAlphaOne`,
`‖taylorCoeffZero f 5‖ ≤ α / 2`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_le_aliSinghAlphaOne {α : ℝ}
    {f : ℂ → ℂ} (hα₀ : 0 < α) (hα₁ : α ≤ aliSinghAlphaOne)
    (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 5‖ ≤ α / 2 := by
  have hα_le_one : α ≤ 1 := hα₁.trans aliSinghAlphaOne_mem_Ioc.2
  have hpoly := (aliSinghAlphaOne_le_iff ⟨hα₀, hα_le_one⟩).mpr hα₁
  exact hf.norm_taylorCoeff_five_le_of_poly_nonpos hα₀ hα_le_one hpoly

/-- **Ali–Singh fifth-coefficient bound (large-$\alpha$ regime, polynomial hypothesis).** For
every `f` in `Complex.IsStronglyStarlikeOfOrder α` with `0 < α ≤ 1` satisfying
`0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9`,
`‖taylorCoeffZero f 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_poly_nonneg {α : ℝ} {f : ℂ → ℂ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hpoly : 0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9)
    (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 := by
  obtain ⟨μ, hμ, r, _, hr₀, hr₁, _, hm₁, _, hrep⟩ :=
    exists_circle_moment_repr_of_stronglyStarlike hα₀ hα₁ hf
  have hmom := regime2_moment_bound hα₀ hα₁ hpoly hr₀ hr₁ μ hm₁
  rw [hrep]
  calc (α / 2) * _ ≤ (α / 2) * ((14 * α + 76 * α ^ 3) / 9) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = α ^ 2 * (7 + 38 * α ^ 2) / 9 := by ring

/-- **Ali–Singh fifth-coefficient bound (large-$\alpha$ regime, threshold form).** For every
`f` in `Complex.IsStronglyStarlikeOfOrder α` with `Complex.aliSinghAlphaTwo ≤ α ≤ 1`,
`‖taylorCoeffZero f 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9`. -/
theorem IsStronglyStarlikeOfOrder.norm_taylorCoeff_five_le_of_aliSinghAlphaTwo_le {α : ℝ}
    {f : ℂ → ℂ} (hα₀ : aliSinghAlphaTwo ≤ α) (hα₁ : α ≤ 1)
    (hf : IsStronglyStarlikeOfOrder α f) :
    ‖taylorCoeffZero f 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 := by
  have hα_pos : 0 < α := aliSinghAlphaTwo_mem_Ioc.1.trans_le hα₀
  have hpoly := (aliSinghAlphaTwo_ge_iff ⟨hα_pos, hα₁⟩).mpr hα₀
  exact hf.norm_taylorCoeff_five_le_of_poly_nonneg hα_pos hα₁ hpoly

/-- **Sharpness of the large-$\alpha$ fifth-coefficient bound.** For every `0 ≤ α`, the asymmetric
extremal mapping `Complex.stronglyStarlikeAsymExtremal α` attains
`‖taylorCoeffZero (stronglyStarlikeAsymExtremal α) 5‖ = α ^ 2 * (7 + 38 * α ^ 2) / 9`. -/
theorem norm_taylorCoeff_five_stronglyStarlikeAsymExtremal {α : ℝ} (hα : 0 ≤ α) :
    ‖taylorCoeffZero (stronglyStarlikeAsymExtremal α) 5‖ = α ^ 2 * (7 + 38 * α ^ 2) / 9 := by
  have h5 := (taylorCoeffZero_two_to_five_stronglyStarlikeAsymExtremal α).2.2.2
  have hnn : 0 ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 :=
    div_nonneg (mul_nonneg (pow_nonneg hα 2) (by positivity)) (by norm_num)
  rw [h5, show ((α : ℂ) ^ 2 * (7 + 38 * (α : ℂ) ^ 2) / 9) =
      ((α ^ 2 * (7 + 38 * α ^ 2) / 9 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hnn]

/-- **Sharpness of the small-$\alpha$ fifth-coefficient bound.** For every `0 < α ≤ 1`, the
four-fold symmetric strongly starlike mapping generated by $p(z) = (1 + z^4) / (1 - z^4)$ belongs
to `Complex.IsStronglyStarlikeOfOrder α` and satisfies `‖taylorCoeffZero f 5‖ = α / 2`. -/
theorem exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_five_eq_half {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧ ‖taylorCoeffZero f 5‖ = α / 2 := by
  let p : ℂ → ℂ := fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)
  have hmaps : MapsTo (fun z : ℂ ↦ z ^ 4) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_pow]
    have hz' := mem_ball_zero_iff.mp hz
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith only [norm_nonneg z, hz']
    nlinarith only [sq_nonneg (‖z‖ ^ 2), hz2]
  have hp_car : IsCaratheodoryOnDisc p := by
    have hcomp := isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo
      (differentiableOn_pow 4) hmaps
    rw [isCaratheodoryOnDisc_iff] at hcomp ⊢
    refine ⟨hcomp.1.congr fun z _ ↦ ?_, fun z hz ↦ ?_⟩
    · simp [p, cayleyCaratheodoryKernel_apply]
    · simpa [p, cayleyCaratheodoryKernel_apply] using hcomp.2 z hz
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff.mpr ⟨hp_car, by simp [p]⟩
  let f : ℂ → ℂ := stronglyStarlikeIntegralKernel p α
  have hf_ss : IsStronglyStarlikeOfOrder α f :=
    isStronglyStarlikeOfOrder_stronglyStarlikeIntegralKernel hα₀ hα₁ hp
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ) :=
    fun z hz ↦ logDerivNormalized_stronglyStarlikeIntegralKernel hp α hz
  have h5 := taylorCoeffZero_five_of_stronglyStarlike_cpow
    hf_ss.isNormalizedAnalytic (fun _ hz ↦ hf_ss.dslope_ne_zero hz) hp hlog
  let q : ℂ → ℂ := fun z ↦ 2 * z ^ 3 / (1 - z ^ 4)
  have hq_an : AnalyticAt ℂ q 0 := by
    have h0 : 1 - (0 : ℂ) ^ 4 ≠ 0 := by norm_num
    fun_prop (disch := exact h0)
  have hp_ev : p =ᶠ[𝓝 (0 : ℂ)] fun z ↦
      1 + 2 * z ^ 4 + z * (z * (z * (z * (z * q z)))) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hne : 1 - z ^ 4 ≠ 0 := by
      have hz4 := mem_ball_zero_iff.mp (hmaps hz)
      dsimp only at hz4
      intro h0
      rw [show z ^ 4 = 1 by linear_combination -h0, norm_one] at hz4
      exact lt_irrefl 1 hz4
    dsimp only [p, q]
    field_simp [hne]
    ring
  have hp_taylor_eq : ∀ k : ℕ, taylorCoeffZero p k =
      taylorCoeffZero (fun z : ℂ ↦ 1 + 2 * z ^ 4) k +
        taylorCoeffZero (fun z : ℂ ↦ z * (z * (z * (z * (z * q z))))) k := fun k ↦ by
    rw [taylorCoeffZero_def, hp_ev.iteratedDeriv_eq k]
    have ha1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 + 2 * z ^ 4) 0 := by fun_prop
    have ha2 : AnalyticAt ℂ (fun z : ℂ ↦ z * (z * (z * (z * (z * q z))))) 0 := by fun_prop
    rw [show (fun z : ℂ ↦ 1 + 2 * z ^ 4 + z * (z * (z * (z * (z * q z))))) =
        (fun z : ℂ ↦ 1 + 2 * z ^ 4) + fun z : ℂ ↦ z * (z * (z * (z * (z * q z)))) from rfl,
      iteratedDeriv_add ha1.contDiffAt ha2.contDiffAt, add_div,
      taylorCoeffZero_def, taylorCoeffZero_def]
  have hpoly_coeff : ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ 1 + 2 * z ^ 4) k =
      if k = 0 then 1 else if k = 4 then 2 else 0 := fun k ↦ by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z : ℂ ↦ 1 + 2 * z ^ 4)
      (a := fun m : ℕ ↦ if m = 0 then (1 : ℂ) else if m = 4 then 2 else 0) (fun z _ ↦ ?_) k
    have hfin : ∑ m ∈ Finset.range 5,
        (if m = 0 then (1 : ℂ) else if m = 4 then 2 else 0) * z ^ m = 1 + 2 * z ^ 4 := by
      simp [Finset.sum_range_succ]
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hm0 : m ≠ 0 := by omega
    have hm4 : m ≠ 4 := by omega
    simp [hm0, hm4]
  have hrem0 : taylorCoeffZero (fun z : ℂ ↦ z * (z * (z * (z * (z * q z))))) 1 = 0 ∧
      taylorCoeffZero (fun z : ℂ ↦ z * (z * (z * (z * (z * q z))))) 2 = 0 ∧
      taylorCoeffZero (fun z : ℂ ↦ z * (z * (z * (z * (z * q z))))) 3 = 0 ∧
      taylorCoeffZero (fun z : ℂ ↦ z * (z * (z * (z * (z * q z))))) 4 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [taylorCoeffZero_id_mul (by fun_prop) 0, taylorCoeffZero_zero]; simp
    · rw [taylorCoeffZero_id_mul (by fun_prop) 1, taylorCoeffZero_id_mul (by fun_prop) 0,
        taylorCoeffZero_zero]; simp
    · rw [taylorCoeffZero_id_mul (by fun_prop) 2, taylorCoeffZero_id_mul (by fun_prop) 1,
        taylorCoeffZero_id_mul (by fun_prop) 0, taylorCoeffZero_zero]; simp
    · rw [taylorCoeffZero_id_mul (by fun_prop) 3, taylorCoeffZero_id_mul (by fun_prop) 2,
        taylorCoeffZero_id_mul (by fun_prop) 1, taylorCoeffZero_id_mul (by fun_prop) 0,
        taylorCoeffZero_zero]; simp
  have hc1 : taylorCoeffZero p 1 = 0 := by rw [hp_taylor_eq 1, hpoly_coeff 1, hrem0.1]; norm_num
  have hc2 : taylorCoeffZero p 2 = 0 := by rw [hp_taylor_eq 2, hpoly_coeff 2, hrem0.2.1]; norm_num
  have hc3 : taylorCoeffZero p 3 = 0 := by
    rw [hp_taylor_eq 3, hpoly_coeff 3, hrem0.2.2.1]; norm_num
  have hc4 : taylorCoeffZero p 4 = 2 := by
    rw [hp_taylor_eq 4, hpoly_coeff 4, hrem0.2.2.2]; norm_num
  have hf5 : taylorCoeffZero f 5 = ((α / 2 : ℝ) : ℂ) := by
    rw [h5, hc1, hc2, hc3, hc4]
    push_cast
    ring
  refine ⟨f, hf_ss, ?_⟩
  rw [hf5, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end PublicTheorems

end Complex
