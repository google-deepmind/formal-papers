module

public import PaperLib.Analysis.FractionalSobolev.CosineGagliardo

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth Cutoff Fractional Gagliardo Estimates

This module develops bounded Lipschitz multiplier theory, rescaled smooth cutoff approximations,
bilinear localization commutators, and smooth radial bump existence in
`PaperLib.RealFracSobolev E s`.

## Main declarations

* `TauCeti.RealFracSobolev.cutoffGagliardoConst`,
  `TauCeti.RealFracSobolev.cutoffGagliardoConst_def`,
  `TauCeti.RealFracSobolev.cutoffGagliardoConst_pos`,
  `TauCeti.RealFracSobolev.cutoffGagliardoConst_pos_of_finrank_pos`:
  scale-invariant cutoff Gagliardo constant and strict positivity.
* `TauCeti.RealFracSobolev.memLp_mul_bounded_continuous`,
  `TauCeti.RealFracSobolev.mulBoundedLipschitz`, `TauCeti.RealFracSobolev.mulBoundedLipschitz_def`,
  `TauCeti.RealFracSobolev.mulBoundedLipschitz_toLp_ae`,
  `TauCeti.RealFracSobolev.mulBoundedLipschitz_zero`,
  `TauCeti.RealFracSobolev.fracSeminormSq_mulBoundedLipschitz_le`,
  `TauCeti.RealFracSobolev.lipschitzWith_sq_of_bdd`,
  `TauCeti.RealFracSobolev.abs_fracSeminormSq_mulBoundedLipschitz_sub_fracDirichletForm_le`:
  bounded Lipschitz multipliers and bilinear localization commutator in `RealFracSobolev E s`.
* `TauCeti.RealFracSobolev.lipschitzWith_rescale`,
  `TauCeti.RealFracSobolev.fracSeminormSq_mulRescaledLipschitz_le`,
  `TauCeti.RealFracSobolev.tendsto_mulRescaledLipschitz_self`,
  `TauCeti.RealFracSobolev.exists_smoothCutoff_ball_one_two`:
  rescaled cutoff seminorm bounds, `H^s(E)` convergence, and smooth radial bump existence.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Cutoff Gagliardo Constant and Radial Kernel Bounds -/

section CutoffConstantAndKernel

variable (E) in
/-- Explicit scale-invariant constant `c_{N, s} * N * ω_N * (1 / (2 (1 - s)) + 2 / s)` governing
fractional Gagliardo smooth cutoff bounds on `RealFracSobolev E s`. -/
def cutoffGagliardoConst (s : ℝ) : ℝ :=
  cosineGagliardoConst E s * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
    (1 / (2 * (1 - s)) + 2 / s)

/-- Definitional formula for `cutoffGagliardoConst`. -/
theorem cutoffGagliardoConst_def (s : ℝ) :
    cutoffGagliardoConst E s =
      cosineGagliardoConst E s * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        (1 / (2 * (1 - s)) + 2 / s) := by rfl

/-- Strict positivity of `cutoffGagliardoConst E s` when `[Nontrivial E]` and `0 < s < 1`. -/
theorem cutoffGagliardoConst_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < cutoffGagliardoConst E s := by
  rw [cutoffGagliardoConst_def]
  have hc := cosineGagliardoConst_pos (E := E) hs₀ hs₁
  have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hvol : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  positivity

/-- Variant of `cutoffGagliardoConst_pos` from `1 ≤ Module.finrank ℝ E` and `0 < s < 1`. -/
theorem cutoffGagliardoConst_pos_of_finrank_pos (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) : 0 < cutoffGagliardoConst E s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  exact cutoffGagliardoConst_pos hs₀ hs₁

/-- Exact exterior radial integral of `x ↦ ‖x‖ ^ α` over `(ball 0 R)ᶜ` for `α < -dim E` and
`0 < R` on a nontrivial finite-dimensional real inner product space `E`. -/
private theorem integral_norm_rpow_compl_ball [Nontrivial E] {α R : ℝ}
    (hα : α < -(Module.finrank ℝ E : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ α) (ball (0 : E) R)ᶜ volume ∧
      ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ α =
        (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
          (R ^ ((Module.finrank ℝ E : ℝ) + α) / -((Module.finrank ℝ E : ℝ) + α)) := by
  have hae : ((closedBall (0 : E) R)ᶜ : Set E) =ᵐ[volume] (ball (0 : E) R)ᶜ :=
    (volume.addHaar_closedBall_ae_eq_ball (0 : E) R).compl
  have hint_cb : IntegrableOn (fun x : E ↦ ‖x‖ ^ α) (closedBall (0 : E) R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := (volume : Measure E)) hR).mpr hα
  have hint : IntegrableOn (fun x : E ↦ ‖x‖ ^ α) (ball (0 : E) R)ᶜ volume :=
    hint_cb.congr_set_ae hae.symm
  refine ⟨hint, ?_⟩
  rw [← setIntegral_congr_set hae]
  exact TauCeti.integral_norm_rpow_compl_closedBall (mu := (volume : Measure E)) hα hR

/-- Translated exterior radial integral of `x ↦ ‖x - y‖ ^ α` over `(ball y R)ᶜ`. -/
theorem integral_norm_sub_rpow_compl_ball [Nontrivial E] {α R : ℝ}
    (hα : α < -(Module.finrank ℝ E : ℝ)) (hR : 0 < R) (y : E) :
    IntegrableOn (fun x : E ↦ ‖x - y‖ ^ α) (ball y R)ᶜ volume ∧
      ∫ x in (ball y R)ᶜ, ‖x - y‖ ^ α =
        (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
          (R ^ ((Module.finrank ℝ E : ℝ) + α) / -((Module.finrank ℝ E : ℝ) + α)) := by
  obtain ⟨hint0, hval0⟩ := integral_norm_rpow_compl_ball (E := E) hα hR
  have hpres := measurePreserving_add_right (volume : Measure E) y
  have hemb := (MeasurableEquiv.addRight y : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E ↦ z + y) ⁻¹' (ball y R)ᶜ = (ball (0 : E) R)ᶜ := by
    ext z; simp [mem_ball]
  have hint : IntegrableOn (fun x : E ↦ ‖x - y‖ ^ α) (ball y R)ᶜ volume := by
    rw [← hpres.integrableOn_comp_preimage hemb, hpre]
    exact hint0.congr_fun (fun z _ ↦ by simp) isOpen_ball.measurableSet.compl
  refine ⟨hint, ?_⟩
  rw [← hpres.setIntegral_preimage_emb hemb, hpre]
  simp only [add_sub_cancel_right]
  exact hval0

/-- Uniform slice bound on `∫ x, (η x - η y)² / ‖x - y‖^{N + 2s}` for a bounded `L`-Lipschitz
multiplier `η : E → ℝ` (`|η x| ≤ M₀`). -/
private theorem integral_lipschitz_cutoff_kernel_le [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) (y : E) :
    Integrable (fun x : E ↦ (η x - η y) ^ 2 /
        ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume ∧
      (∫ x : E, (η x - η y) ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) ≤
        (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
          (1 / (2 * (1 - s)) + 2 / s) * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := N + 2 * s
  have hα_pos : 0 < α := by have := Module.finrank_pos (R := ℝ) (M := E); positivity
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  set g : E → ℝ := fun x ↦ (η x - η y) ^ 2 / ‖x - y‖ ^ α
  have hg_nn : ∀ x : E, 0 ≤ g x := fun _ ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hg_meas : AEStronglyMeasurable g volume :=
    (((hlip.continuous.sub continuous_const).pow 2).measurable.div
      ((continuous_id.sub continuous_const).norm.measurable.pow_const α)).aestronglyMeasurable
  by_cases hLM : (L : ℝ) = 0 ∨ M₀ = 0
  · have hg0 : g = fun _ ↦ 0 := by
      funext x
      rcases hLM with hL0 | hM0
      · have hdist := hlip.dist_le_mul x y
        rw [hL0, zero_mul, Real.dist_eq, abs_nonpos_iff, sub_eq_zero] at hdist
        simp [g, hdist]
      · have hx0 : η x = 0 := abs_nonpos_iff.mp (hM0 ▸ hbdd x)
        have hy0 : η y = 0 := abs_nonpos_iff.mp (hM0 ▸ hbdd y)
        simp [g, hx0, hy0]
    rw [hg0]
    refine ⟨integrable_zero E ℝ volume, ?_⟩
    rw [integral_zero]
    positivity
  · push Not at hLM
    rcases hLM with ⟨hL_ne, hM_ne⟩
    have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg hL_ne.symm
    have hM_pos : 0 < M₀ := lt_of_le_of_ne hM₀ hM_ne.symm
    set ρ : ℝ := M₀ / (L : ℝ)
    have hρ_pos : 0 < ρ := div_pos hM_pos hL_pos
    have hball_ker : IntegrableOn (fun x : E ↦ ‖y - x‖ ^ (2 - α)) (ball y ρ) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (by dsimp [α]; linarith) y
    have hpt_ball : ∀ x : E, g x ≤ (L : ℝ) ^ 2 * ‖y - x‖ ^ (2 - α) := fun x ↦ by
      by_cases hxy : x = y
      · subst hxy
        simp only [g, sub_self, zero_pow two_ne_zero, zero_div]
        positivity
      · have hnp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hd : |η x - η y| ≤ (L : ℝ) * ‖x - y‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x y
        have hsq : (η x - η y) ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
          rw [← sq_abs (η x - η y), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        calc g x ≤ ((L : ℝ) ^ 2 * ‖x - y‖ ^ 2) / ‖x - y‖ ^ α :=
              div_le_div_of_nonneg_right hsq (Real.rpow_nonneg hnp.le _)
          _ = (L : ℝ) ^ 2 * ‖y - x‖ ^ (2 - α) := by
              rw [mul_div_assoc, norm_sub_rev y x, ← Real.rpow_two ‖x - y‖, ← Real.rpow_sub hnp]
    obtain ⟨hcompl_ker, hcompl_val⟩ :=
      integral_norm_sub_rpow_compl_ball (E := E) (α := -α) (R := ρ) (by dsimp [α]; linarith)
        hρ_pos y
    have hpt_compl : ∀ x : E, g x ≤ 4 * M₀ ^ 2 * ‖x - y‖ ^ (-α) := fun x ↦ by
      have habs : |η x - η y| ≤ 2 * M₀ := by
        linarith [abs_sub (η x) (η y), hbdd x, hbdd y]
      have hsq : (η x - η y) ^ 2 ≤ 4 * M₀ ^ 2 := by
        rw [← sq_abs (η x - η y), show 4 * M₀ ^ 2 = (2 * M₀) ^ 2 by ring]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc g x ≤ (4 * M₀ ^ 2) / ‖x - y‖ ^ α :=
            div_le_div_of_nonneg_right hsq (Real.rpow_nonneg (norm_nonneg _) _)
        _ = 4 * M₀ ^ 2 * ‖x - y‖ ^ (-α) := by
            rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg _)]
    have hg_ball : IntegrableOn g (ball y ρ) volume :=
      (hball_ker.const_mul ((L : ℝ) ^ 2)).mono' hg_meas.restrict
        (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hpt_ball x)
    have hg_compl : IntegrableOn g (ball y ρ)ᶜ volume :=
      (hcompl_ker.const_mul (4 * M₀ ^ 2)).mono' hg_meas.restrict
        (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hpt_compl x)
    have hg_int : Integrable g volume := by
      rw [← integrableOn_univ, ← union_compl_self (ball y ρ)]
      exact hg_ball.union hg_compl
    refine ⟨hg_int, ?_⟩
    rw [← integral_add_compl (s := ball y ρ) isOpen_ball.measurableSet hg_int]
    have hI1 : ∫ x in ball y ρ, g x ≤
        N * (volume : Measure E).real (ball (0 : E) 1) * (1 / (2 * (1 - s))) *
          (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
      calc ∫ x in ball y ρ, g x
          ≤ ∫ x in ball y ρ, (L : ℝ) ^ 2 * ‖y - x‖ ^ (2 - α) :=
            setIntegral_mono_on hg_ball (hball_ker.const_mul _) isOpen_ball.measurableSet
              fun x _ ↦ hpt_ball x
        _ = (L : ℝ) ^ 2 * (N * (volume : Measure E).real (ball (0 : E) 1) *
              (ρ ^ (N + (2 - α)) / (N + (2 - α)))) := by
            rw [integral_const_mul,
              TauCeti.integral_norm_sub_rpow_ball (mu := volume) (by dsimp [α]; linarith)
                hρ_pos.le y]
        _ = N * (volume : Measure E).real (ball (0 : E) 1) * (1 / (2 * (1 - s))) *
              ((L : ℝ) ^ 2 * ρ ^ (2 - 2 * s)) := by
            have hexp : N + (2 - α) = 2 - 2 * s := by dsimp [α]; ring
            have hden : (2 - 2 * s)⁻¹ = 1 / (2 * (1 - s)) := by field_simp [h1s.ne']
            rw [hexp, div_eq_mul_inv, hden]; ring
        _ = N * (volume : Measure E).real (ball (0 : E) 1) * (1 / (2 * (1 - s))) *
              (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
            have hρ_pow : (L : ℝ) ^ 2 * ρ ^ (2 - 2 * s) =
                (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
              dsimp only [ρ]
              rw [Real.div_rpow hM_pos.le hL_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hL_pos.le, ← Real.rpow_two (L : ℝ),
                mul_left_comm ((L : ℝ) ^ (2 : ℝ)), ← Real.rpow_add hL_pos,
                show (2 : ℝ) + -(2 - 2 * s) = 2 * s by ring, mul_comm (M₀ ^ _)]
            rw [hρ_pow]; ring
    have hI2 : ∫ x in (ball y ρ)ᶜ, g x ≤
        N * (volume : Measure E).real (ball (0 : E) 1) * (2 / s) *
          (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
      calc ∫ x in (ball y ρ)ᶜ, g x
          ≤ ∫ x in (ball y ρ)ᶜ, 4 * M₀ ^ 2 * ‖x - y‖ ^ (-α) :=
            setIntegral_mono_on hg_compl (hcompl_ker.const_mul _)
              isOpen_ball.measurableSet.compl fun x _ ↦ hpt_compl x
        _ = 4 * M₀ ^ 2 * (N * (volume : Measure E).real (ball (0 : E) 1) *
              (ρ ^ (N + -α) / -(N + -α))) := by
            rw [integral_const_mul, hcompl_val]
        _ = N * (volume : Measure E).real (ball (0 : E) 1) * (2 / s) *
              (M₀ ^ 2 * ρ ^ (-(2 * s))) := by
            have hexp : N + -α = -(2 * s) := by dsimp [α]; ring
            rw [hexp, neg_neg]
            field_simp [hs₀.ne']; ring
        _ = N * (volume : Measure E).real (ball (0 : E) 1) * (2 / s) *
              (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
            have hρ_pow : M₀ ^ 2 * ρ ^ (-(2 * s)) =
                (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by
              dsimp only [ρ]
              rw [Real.div_rpow hM_pos.le hL_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hL_pos.le, neg_neg, ← Real.rpow_two M₀,
                ← mul_assoc, ← Real.rpow_add hM_pos,
                show (2 : ℝ) + -(2 * s) = 2 - 2 * s by ring, mul_comm]
            rw [hρ_pow]; ring
    calc (∫ x in ball y ρ, g x) + ∫ x in (ball y ρ)ᶜ, g x
        ≤ N * (volume : Measure E).real (ball (0 : E) 1) * (1 / (2 * (1 - s))) *
            (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) +
          N * (volume : Measure E).real (ball (0 : E) 1) * (2 / s) *
            (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := add_le_add hI1 hI2
      _ = N * (volume : Measure E).real (ball (0 : E) 1) * (1 / (2 * (1 - s)) + 2 / s) *
            (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) := by ring

end CutoffConstantAndKernel

/-! ### Part 2: Bounded Lipschitz Multipliers and Bilinear Localization Commutator -/

section BoundedLipschitzMultiplier

/-- Pointwise multiplication of any `f : Lp ℝ 2 volume` by a bounded continuous function
`η : E → ℝ` (`∀ x, |η x| ≤ M₀`, `0 ≤ M₀`) belongs to `MemLp · 2 volume`. -/
theorem memLp_mul_bounded_continuous {η : E → ℝ} (hcont : Continuous η) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) (f : Lp ℝ 2 (volume : Measure E)) :
    MemLp (fun x : E ↦ η x * f x) 2 (volume : Measure E) := by
  refine ((Lp.memLp f).norm.const_mul M₀).mono
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hM₀ (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)

private def mulBoundedLipschitzLp {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) (f : Lp ℝ 2 (volume : Measure E)) :
    Lp ℝ 2 (volume : Measure E) :=
  (memLp_mul_bounded_continuous hlip.continuous hM₀ hbdd f).toLp _

private theorem coeFn_mulBoundedLipschitzLp {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) (f : Lp ℝ 2 (volume : Measure E)) :
    (mulBoundedLipschitzLp hlip hM₀ hbdd f : E → ℝ) =ᵐ[volume] fun x : E ↦ η x * f x :=
  (memLp_mul_bounded_continuous hlip.continuous hM₀ hbdd f).coeFn_toLp

private theorem lp_real_norm_sq_eq_integral' (f : Lp ℝ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x : E, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])

private theorem fracSeminormSq_eq_zero_of_subsingleton [Subsingleton E] {s : ℝ} (hs₀ : 0 < s)
    (w : RealFracSobolev E s) : w.fracSeminormSq = 0 := by
  rw [fracSeminormSq_eq_integral hs₀.le]
  refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
  have hξ : ξ = 0 := Subsingleton.elim ξ 0
  simp [hξ, Real.zero_rpow (by linarith : 2 * s ≠ 0)]

private theorem gagliardoLIntegral_eq_lintegral_prod_cutoff [Nontrivial E] (s : ℝ)
    (v : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s v =
      ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ‖v p.1 - v p.2‖ₑ ^ 2 ∂(volume.prod volume) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hmeas_v : AEMeasurable v volume := (Lp.aestronglyMeasurable v).aemeasurable
  have hmeas_prod : AEMeasurable
      (fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2)
      ((volume : Measure E).prod volume) :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const (-α)).aemeasurable.mul
      (((hmeas_v.comp_fst.sub hmeas_v.comp_snd).eNorm).pow_const 2)
  have hmeas_shear : AEMeasurable
      (Function.uncurry fun h x : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2)
      ((volume : Measure E).prod volume) := by
    have hm1 : AEMeasurable (fun q : E × E ↦ v (q.2 + q.1)) ((volume : Measure E).prod volume) :=
      hmeas_v.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_swap _ _)
    exact (measurable_fst.eNorm.pow_const (-α)).aemeasurable.mul
      (((hm1.sub hmeas_v.comp_snd).eNorm).pow_const 2)
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  calc gagliardoLIntegral s v
      = ∫⁻ h : E, ∫⁻ x : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 := by
          rw [gagliardoLIntegral_def]
          refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
          dsimp only
          rw [← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])]
    _ = ∫⁻ x : E, ∫⁻ h : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 :=
          lintegral_lintegral_swap hmeas_shear
    _ = ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (-α) * ‖v x - v y‖ₑ ^ 2 := by
          refine lintegral_congr fun x ↦ ?_
          have hsh := lintegral_sub_right_eq_self
            (μ := (volume : Measure E))
            (fun h : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2) x
          rw [← hsh]
          refine lintegral_congr fun y ↦ ?_
          rw [add_sub_cancel,
            show ‖y - x‖ₑ = ‖x - y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev],
            show ‖v y - v x‖ₑ = ‖v x - v y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]]
    _ = ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2 ∂(volume.prod volume) :=
          (lintegral_prod _ hmeas_prod).symm

/-- Almost every pair `(x, y) : E × E` has `x ≠ y` when `[Nontrivial E]`. -/
theorem ae_prod_ne_cutoff [Nontrivial E] :
    ∀ᵐ p : E × E ∂(volume.prod volume), p.1 ≠ p.2 := by
  have h0 : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  simpa [sub_ne_zero] using (quasiMeasurePreserving_sub volume volume).ae h0

/-- Weighted Gagliardo `lintegral` bound for `mulBoundedLipschitzLp`, retaining `η(p.1)²` inside
the first integral so both the uniform `2 * M₀²` multiplier bound and the `R → ∞` dominated
convergence limit follow from a single estimate. -/
private theorem gagliardoLIntegral_mulBoundedLipschitzLp_le [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) (u : RealFracSobolev E s) :
    gagliardoLIntegral s (mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp) ≤
      ENNReal.ofReal
        (2 * ∫ p : E × E, (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
            ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂(volume.prod volume) +
          2 * ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
            (1 / (2 * (1 - s)) + 2 / s) * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s)) *
            ‖u.toLp‖ ^ 2) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := N + 2 * s
  set K₀ : ℝ := N * (volume : Measure E).real (ball (0 : E) 1) *
    (1 / (2 * (1 - s)) + 2 / s) * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s)
  have hK₀_nn : 0 ≤ K₀ := by
    have h1s : 0 < 1 - s := sub_pos.mpr hs₁
    have hsub : 0 ≤ 2 - 2 * s := by linarith
    positivity
  set A₁ : E × E → ℝ := fun p ↦ (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
  set A₂ : E × E → ℝ := fun p ↦ (u.toLp p.2) ^ 2 * ((η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hA₁_nn : ∀ p : E × E, 0 ≤ A₁ p := fun _ ↦
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hA₁_int : Integrable A₁ (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable A₁ (volume.prod volume) := by
      have hη1 : AEStronglyMeasurable (fun p : E × E ↦ (η p.1) ^ 2) (volume.prod volume) :=
        ((hlip.continuous.comp continuous_fst).pow 2).aestronglyMeasurable
      refine (hη1.mul (integrable_gagliardo_sq hs₀ hs₁ u).aestronglyMeasurable).congr
        (.of_forall fun p ↦ ?_)
      simp only [Pi.mul_apply, A₁, N, α]
      ring
    refine ((integrable_gagliardo_sq hs₀ hs₁ u).const_mul (M₀ ^ 2)).mono' hmeas
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hA₁_nn p)]
    have hη_sq : (η p.1) ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs (η p.1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd p.1) 2
    dsimp only [A₁]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hη_sq
      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hA₂_meas : AEStronglyMeasurable A₂ (volume.prod volume) := by
    have hu2 : AEStronglyMeasurable (fun p : E × E ↦ (u.toLp p.2) ^ 2) (volume.prod volume) :=
      ((Lp.aestronglyMeasurable u.toLp).comp_snd.pow 2)
    have hker : Measurable (fun p : E × E ↦ (η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) :=
      ((((hlip.continuous.comp continuous_fst).sub (hlip.continuous.comp continuous_snd)).pow
        2).measurable.div ((continuous_fst.sub continuous_snd).norm.measurable.pow_const α))
    exact hu2.mul hker.aestronglyMeasurable
  have hA₂_lint : ∫⁻ p : E × E, ENNReal.ofReal (A₂ p) ∂(volume.prod volume) ≤
      ENNReal.ofReal (K₀ * ‖u.toLp‖ ^ 2) := by
    have hswap : ∫⁻ p : E × E, ENNReal.ofReal (A₂ p) ∂(volume.prod volume) =
        ∫⁻ y : E, ∫⁻ x : E, ENNReal.ofReal (A₂ (x, y)) := by
      rw [lintegral_prod_symm _ hA₂_meas.aemeasurable.ennreal_ofReal]
    rw [hswap]
    have hslice : ∀ y : E, ∫⁻ x : E, ENNReal.ofReal (A₂ (x, y)) ≤
        ENNReal.ofReal (K₀ * (u.toLp y) ^ 2) := fun y ↦ by
      obtain ⟨hint_y, hle_y⟩ := integral_lipschitz_cutoff_kernel_le hs₀ hs₁ hlip hM₀ hbdd y
      have heq : (fun x : E ↦ ENNReal.ofReal (A₂ (x, y))) =
          fun x : E ↦ ENNReal.ofReal ((u.toLp y) ^ 2) *
            ENNReal.ofReal ((η x - η y) ^ 2 / ‖x - y‖ ^ α) := by
        funext x
        exact ENNReal.ofReal_mul (sq_nonneg _)
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint_y
          (.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm ((u.toLp y) ^ 2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle_y (sq_nonneg _))
    have hu_sq_int : Integrable (fun y : E ↦ (u.toLp y) ^ 2) volume :=
      (Lp.memLp u.toLp).integrable_sq
    calc ∫⁻ y : E, ∫⁻ x : E, ENNReal.ofReal (A₂ (x, y))
        ≤ ∫⁻ y : E, ENNReal.ofReal (K₀ * (u.toLp y) ^ 2) := lintegral_mono hslice
      _ = ENNReal.ofReal (∫ y : E, K₀ * (u.toLp y) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal (hu_sq_int.const_mul K₀)
            (.of_forall fun _ ↦ mul_nonneg hK₀_nn (sq_nonneg _))).symm
      _ = ENNReal.ofReal (K₀ * ‖u.toLp‖ ^ 2) := by
          rw [integral_const_mul, lp_real_norm_sq_eq_integral']
  rw [gagliardoLIntegral_eq_lintegral_prod_cutoff]
  have hae_v := coeFn_mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp
  have hpt : ∀ᵐ p : E × E ∂(volume.prod volume),
      ‖p.1 - p.2‖ₑ ^ (-α) *
          ‖mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp p.1 -
            mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp p.2‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * A₁ p) + ENNReal.ofReal (2 * A₂ p) := by
    filter_upwards [ae_prod_ne_cutoff, Measure.quasiMeasurePreserving_fst.ae hae_v,
      Measure.quasiMeasurePreserving_snd.ae hae_v] with p hp h1 h2
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    rw [h1, h2]
    have halg : (η p.1 * u.toLp p.1 - η p.2 * u.toLp p.2) ^ 2 ≤
        2 * ((η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2) +
          2 * ((u.toLp p.2) ^ 2 * (η p.1 - η p.2) ^ 2) := by
      have hid : η p.1 * u.toLp p.1 - η p.2 * u.toLp p.2 =
          η p.1 * (u.toLp p.1 - u.toLp p.2) + u.toLp p.2 * (η p.1 - η p.2) := by ring
      rw [hid]
      nlinarith [sq_nonneg (η p.1 * (u.toLp p.1 - u.toLp p.2) - u.toLp p.2 * (η p.1 - η p.2))]
    have hlhs : ‖p.1 - p.2‖ₑ ^ (-α) * ‖η p.1 * u.toLp p.1 - η p.2 * u.toLp p.2‖ₑ ^ 2 =
        ENNReal.ofReal ((η p.1 * u.toLp p.1 - η p.2 * u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) := by
      rw [div_eq_inv_mul, ← Real.rpow_neg hpos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
        ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hA₂_nn : 0 ≤ A₂ p :=
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [hlhs, ← ENNReal.ofReal_add (mul_nonneg zero_le_two (hA₁_nn p))
      (mul_nonneg zero_le_two hA₂_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (η p.1 * u.toLp p.1 - η p.2 * u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
        ≤ (2 * ((η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2) +
            2 * ((u.toLp p.2) ^ 2 * (η p.1 - η p.2) ^ 2)) / ‖p.1 - p.2‖ ^ α :=
          div_le_div_of_nonneg_right halg (Real.rpow_nonneg hpos.le _)
      _ = 2 * A₁ p + 2 * A₂ p := by dsimp only [A₁, A₂]; ring
  calc ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-α) *
          ‖mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp p.1 -
            mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp p.2‖ₑ ^ 2 ∂(volume.prod volume)
      ≤ ∫⁻ p : E × E, (ENNReal.ofReal (2 * A₁ p) + ENNReal.ofReal (2 * A₂ p))
          ∂(volume.prod volume) := lintegral_mono_ae hpt
    _ = (∫⁻ p : E × E, ENNReal.ofReal (2 * A₁ p) ∂(volume.prod volume)) +
          ∫⁻ p : E × E, ENNReal.ofReal (2 * A₂ p) ∂(volume.prod volume) :=
        lintegral_add_left' (hA₁_int.const_mul 2).aemeasurable.ennreal_ofReal _
    _ ≤ ENNReal.ofReal (2 * ∫ p : E × E, A₁ p ∂(volume.prod volume)) +
          ENNReal.ofReal (2 * (K₀ * ‖u.toLp‖ ^ 2)) := by
        have h1 : (∫⁻ p : E × E, ENNReal.ofReal (2 * A₁ p) ∂(volume.prod volume)) =
            ENNReal.ofReal (2 * ∫ p : E × E, A₁ p ∂(volume.prod volume)) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hA₁_int.const_mul 2)
            (.of_forall fun p ↦ mul_nonneg zero_le_two (hA₁_nn p))]
        have h2 : (∫⁻ p : E × E, ENNReal.ofReal (2 * A₂ p) ∂(volume.prod volume)) ≤
            ENNReal.ofReal (2 * (K₀ * ‖u.toLp‖ ^ 2)) := by
          have hm : (fun p : E × E ↦ ENNReal.ofReal (2 * A₂ p)) =
              fun p ↦ ENNReal.ofReal 2 * ENNReal.ofReal (A₂ p) :=
            funext fun _ ↦ ENNReal.ofReal_mul zero_le_two
          rw [hm, lintegral_const_mul'' _ hA₂_meas.aemeasurable.ennreal_ofReal,
            ENNReal.ofReal_mul zero_le_two]
          exact mul_le_mul_right hA₂_lint _
        rw [h1]
        exact add_le_add_right h2 _
    _ = ENNReal.ofReal (2 * ∫ p : E × E, A₁ p ∂(volume.prod volume) +
          2 * K₀ * ‖u.toLp‖ ^ 2) := by
        rw [← ENNReal.ofReal_add (mul_nonneg zero_le_two (integral_nonneg hA₁_nn))
          (by positivity)]
        congr 1; ring

/-- Pointwise multiplication `η · u` in `RealFracSobolev E s` (`0 < s < 1`) by a bounded
`L`-Lipschitz multiplier `η : E → ℝ` (`∀ x, |η x| ≤ M₀`). -/
def mulBoundedLipschitz {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀)
    (u : RealFracSobolev E s) : RealFracSobolev E s where
  toLp := mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp
  mem_sobolev := by
    rw [memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
    set F : Lp ℂ 2 (volume : Measure E) :=
      𝓕 (Complex.ofRealCLM.compLp (mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp))
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
      ((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
        ext ξ
        have hξ : ξ = 0 := Subsingleton.elim ξ 0
        simp [hξ, Real.zero_rpow hs₀.ne']
      rw [hzero]
      exact MemLp.zero
    · have hle_gag := gagliardoLIntegral_mulBoundedLipschitzLp_le hs₀ hs₁ hlip hM₀ hbdd u
      rw [gagliardoLIntegral_eq_mul_fourier hs₀ hs₁
        (mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp)] at hle_gag
      have hfin : gagliardoConst E s *
          (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ :=
        hle_gag.trans_lt ENNReal.ofReal_lt_top
      have hfour_lt : (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
        by_contra htop
        rw [not_lt_top_iff] at htop
        rw [htop, ENNReal.mul_top (gagliardoConst_pos (E := E) s).ne'] at hfin
        exact lt_irrefl ⊤ hfin
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
      simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
      have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
          ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
        rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
          ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
      simp_rw [hpt]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt.ne

/-- Definitional formula for `u.mulBoundedLipschitz` via its underlying `L²` construction. -/
theorem mulBoundedLipschitz_def {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀)
    (u : RealFracSobolev E s) :
    (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).toLp =
      (memLp_mul_bounded_continuous hlip.continuous hM₀ hbdd u.toLp).toLp _ := by rfl

/-- The `L²` representative of `u.mulBoundedLipschitz` agrees almost everywhere with
`x ↦ η x * u.toLp x`. -/
@[simp]
theorem mulBoundedLipschitz_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀)
    (u : RealFracSobolev E s) :
    ((mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).toLp : E → ℝ) =ᵐ[volume]
      fun x : E ↦ η x * u.toLp x :=
  coeFn_mulBoundedLipschitzLp hlip hM₀ hbdd u.toLp

@[simp]
theorem mulBoundedLipschitz_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) :
    mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd (0 : RealFracSobolev E s) = 0 := by
  ext1
  refine Lp.ext ?_
  filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ hlip hM₀ hbdd (0 : RealFracSobolev E s),
    Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2
  rw [h1, toLp_zero, h2, Pi.zero_apply, mul_zero]

/-- Pointwise-weighted fractional seminorm upper bound for `u.mulBoundedLipschitz`, retaining
`η(p.1)²` inside the Gagliardo difference integral. -/
private theorem fracSeminormSq_mulBoundedLipschitz_le_weighted [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) (u : RealFracSobolev E s) :
    (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).fracSeminormSq ≤
      cosineGagliardoConst E s *
          (∫ p : E × E, (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
            ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂(volume.prod volume)) +
        cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) * ‖u.toLp‖ ^ 2 := by
  have hle_gag := gagliardoLIntegral_mulBoundedLipschitzLp_le hs₀ hs₁ hlip hM₀ hbdd u
  change gagliardoLIntegral s (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).toLp ≤ _ at hle_gag
  rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁
    (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u)] at hle_gag
  have hgag_pos : 0 < (gagliardoConst E s).toReal :=
    ENNReal.toReal_pos (gagliardoConst_pos (E := E) s).ne' (gagliardoConst_ne_top hs₀ hs₁)
  set I₁ : ℝ := ∫ p : E × E, (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
    ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂(volume.prod volume)
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun _ ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hsub : 0 ≤ 2 - 2 * s := by linarith
  set B : ℝ := 2 * I₁ +
    2 * ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
      (1 / (2 * (1 - s)) + 2 / s) * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s)) * ‖u.toLp‖ ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_gag
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (fracSeminormSq_nonneg _),
    ENNReal.toReal_ofReal hB_nn] at hto
  have hdiv : (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).fracSeminormSq ≤
      (gagliardoConst E s).toReal⁻¹ * B := by
    calc (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).fracSeminormSq
        = (gagliardoConst E s).toReal⁻¹ *
            ((gagliardoConst E s).toReal *
              (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).fracSeminormSq) := by
          rw [← mul_assoc, inv_mul_cancel₀ hgag_pos.ne', one_mul]
      _ ≤ (gagliardoConst E s).toReal⁻¹ * B :=
          mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr hgag_pos.le)
  refine hdiv.trans_eq ?_
  rw [cutoffGagliardoConst_def, cosineGagliardoConst_eq_two_mul_inv_gagliardoConst hs₀ hs₁]
  dsimp only [B, I₁]
  ring

/-- **Bounded Lipschitz multiplier fractional Gagliardo bound**: for `0 < s < 1`, any bounded
`L`-Lipschitz function `η : E → ℝ` with `∀ x, |η x| ≤ M₀` (`0 ≤ M₀`), and every
`u : RealFracSobolev E s`,
`[η u]_{H^s}² ≤ 2 M₀² [u]_{H^s}² + cutoffGagliardoConst E s * L^{2s} * M₀^{2 - 2s} * ‖u‖_{L²}²`. -/
theorem fracSeminormSq_mulBoundedLipschitz_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ}
    {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀)
    (u : RealFracSobolev E s) :
    (mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).fracSeminormSq ≤
      2 * M₀ ^ 2 * u.fracSeminormSq +
        cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) * ‖u.toLp‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hc0 : cutoffGagliardoConst E s = 0 := by
      simp [cutoffGagliardoConst_def, Module.finrank_zero_of_subsingleton]
    rw [fracSeminormSq_eq_zero_of_subsingleton hs₀, fracSeminormSq_eq_zero_of_subsingleton hs₀, hc0]
    simp
  · refine (fracSeminormSq_mulBoundedLipschitz_le_weighted hs₀ hs₁ hlip hM₀ hbdd u).trans ?_
    refine add_le_add_left ?_ _
    have hc_pos := cosineGagliardoConst_pos (E := E) hs₀ hs₁
    have hint_u := integrable_gagliardo_sq hs₀ hs₁ u
    set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
    have hA₁_int : Integrable (fun p : E × E ↦
        (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E × E ↦
          (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) (volume.prod volume) := by
        have hη1 : AEStronglyMeasurable (fun p : E × E ↦ (η p.1) ^ 2) (volume.prod volume) :=
          ((hlip.continuous.comp continuous_fst).pow 2).aestronglyMeasurable
        exact (hη1.mul hint_u.aestronglyMeasurable).congr
          (.of_forall fun p ↦ by simp only [Pi.mul_apply, α]; ring)
      refine (hint_u.const_mul (M₀ ^ 2)).mono' hmeas (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg
        (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)),
        mul_div_assoc]
      have hη_sq : (η p.1) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs (η p.1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd p.1) 2
      exact mul_le_mul_of_nonneg_right hη_sq
        (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hint_le : (∫ p : E × E, (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ α ∂(volume.prod volume)) ≤
        M₀ ^ 2 * ∫ p : E × E, (u.toLp p.1 - u.toLp p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ α ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine integral_mono hA₁_int (hint_u.const_mul (M₀ ^ 2)) fun p ↦ ?_
      rw [mul_div_assoc]
      have hη_sq : (η p.1) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs (η p.1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd p.1) 2
      exact mul_le_mul_of_nonneg_right hη_sq
        (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    calc cosineGagliardoConst E s *
          ∫ p : E × E, (η p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
            ‖p.1 - p.2‖ ^ α ∂(volume.prod volume)
        ≤ cosineGagliardoConst E s *
            (M₀ ^ 2 * ∫ p : E × E, (u.toLp p.1 - u.toLp p.2) ^ 2 /
              ‖p.1 - p.2‖ ^ α ∂(volume.prod volume)) :=
          mul_le_mul_of_nonneg_left hint_le hc_pos.le
      _ = 2 * M₀ ^ 2 *
            ((cosineGagliardoConst E s / 2) *
              ∫ p : E × E, (u.toLp p.1 - u.toLp p.2) ^ 2 /
                ‖p.1 - p.2‖ ^ α ∂(volume.prod volume)) := by ring
      _ = 2 * M₀ ^ 2 * u.fracSeminormSq := by
          rw [← fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `η : E → ℝ` is `L`-Lipschitz and satisfies `|η x| ≤ M₀` (`0 ≤ M₀`), then `x ↦ (η x) ^ 2`
is `(2 * M₀.toNNReal * L)`-Lipschitz with `|(η x) ^ 2| ≤ M₀ ^ 2`. -/
theorem lipschitzWith_sq_of_bdd {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀) :
    LipschitzWith (2 * Real.toNNReal M₀ * L) (fun x : E ↦ (η x) ^ 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal M₀ hM₀, Real.dist_eq]
  have hsum : |η x + η y| ≤ 2 * M₀ := by
    linarith [abs_add_le (η x) (η y), hbdd x, hbdd y]
  have hdiff : |η x - η y| ≤ (L : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hlip.dist_le_mul x y
  calc |(η x) ^ 2 - (η y) ^ 2|
      = |η x + η y| * |η x - η y| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (2 * M₀) * ((L : ℝ) * dist x y) :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
    _ = 2 * M₀ * (L : ℝ) * dist x y := by ring

/-- **Bilinear localization commutator estimate**: for `0 < s < 1`, any bounded `L`-Lipschitz
multiplier `η : E → ℝ` (`∀ x, |η x| ≤ M₀`), any Lipschitz witness for `η²`, and every
`u : RealFracSobolev E s`,
`|[η u]_{H^s}² - ℰ_s(u, η² u)|` is at most
`(1 / 2) * cutoffGagliardoConst E s * L^{2s} * M₀^{2 - 2s} * ‖u‖_{L²}²`. -/
theorem abs_fracSeminormSq_mulBoundedLipschitz_sub_fracDirichletForm_le {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ} {L L₂ : ℝ≥0} (hlip : LipschitzWith L η)
    {M₀ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀)
    (hlip₂ : LipschitzWith L₂ (fun x : E ↦ (η x) ^ 2)) (hM₂ : 0 ≤ M₂)
    (hbdd₂ : ∀ x : E, |(η x) ^ 2| ≤ M₂) (u : RealFracSobolev E s) :
    |(mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u).fracSeminormSq -
        u.fracDirichletForm (mulBoundedLipschitz hs₀ hs₁ hlip₂ hM₂ hbdd₂ u)| ≤
      (1 / 2) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) *
        ‖u.toLp‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero_form : ∀ v w : RealFracSobolev E s, fracDirichletForm v w = 0 := fun v w ↦ by
      have hcs := abs_fracDirichletForm_le v w
      rw [fracSeminormSq_eq_zero_of_subsingleton hs₀ v, Real.sqrt_zero, zero_mul] at hcs
      exact abs_nonpos_iff.mp hcs
    have hc0 : cutoffGagliardoConst E s = 0 := by
      simp [cutoffGagliardoConst_def, Module.finrank_zero_of_subsingleton]
    rw [fracSeminormSq_eq_zero_of_subsingleton hs₀, hzero_form, hc0]
    simp
  · set N : ℝ := (Module.finrank ℝ E : ℝ)
    set α : ℝ := N + 2 * s
    set v₁ := mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u
    set v₂ := mulBoundedLipschitz hs₀ hs₁ hlip₂ hM₂ hbdd₂ u
    have hc_pos := cosineGagliardoConst_pos (E := E) hs₀ hs₁
    rw [fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ v₁,
      fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u v₂,
      ← mul_sub, ← integral_sub (integrable_gagliardo_sq hs₀ hs₁ v₁)
        (integrable_gagliardo_mul hs₀ hs₁ u v₂)]
    have hae₁ : (v₁.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ η x * u.toLp x :=
      mulBoundedLipschitz_toLp_ae hs₀ hs₁ hlip hM₀ hbdd u
    have hae₂ : (v₂.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ (η x) ^ 2 * u.toLp x :=
      mulBoundedLipschitz_toLp_ae hs₀ hs₁ hlip₂ hM₂ hbdd₂ u
    set D : E × E → ℝ := fun p ↦
      u.toLp p.1 * u.toLp p.2 * (η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
    have hcongr : (fun p : E × E ↦
        (v₁ p.1 - v₁ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α -
          (u p.1 - u p.2) * (v₂ p.1 - v₂ p.2) / ‖p.1 - p.2‖ ^ α) =ᵐ[volume.prod volume] D := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae₁,
        Measure.quasiMeasurePreserving_snd.ae hae₁,
        Measure.quasiMeasurePreserving_fst.ae hae₂,
        Measure.quasiMeasurePreserving_snd.ae hae₂] with p h1x h1y h2x h2y
      simp only [coe_apply, h1x, h1y, h2x, h2y, D, ← sub_div]
      congr 1
      ring
    have hD_int : Integrable D (volume.prod volume) :=
      ((integrable_gagliardo_sq hs₀ hs₁ v₁).sub (integrable_gagliardo_mul hs₀ hs₁ u v₂)).congr
        hcongr
    rw [integral_congr_ae hcongr, abs_mul, abs_of_pos (half_pos hc_pos)]
    set B : E × E → ℝ := fun p ↦ (u.toLp p.2) ^ 2 * ((η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
    have hB_nn : ∀ p : E × E, 0 ≤ B p := fun _ ↦
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hB_meas : AEStronglyMeasurable B (volume.prod volume) :=
      ((Lp.aestronglyMeasurable u.toLp).comp_snd.pow 2).mul
        ((((hlip.continuous.comp continuous_fst).sub (hlip.continuous.comp continuous_snd)).pow
          2).measurable.div ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
          α)).aestronglyMeasurable
    set K₀ : ℝ := N * (volume : Measure E).real (ball (0 : E) 1) *
      (1 / (2 * (1 - s)) + 2 / s) * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s)
    have hK₀_nn : 0 ≤ K₀ := by
      have h1s : 0 < 1 - s := sub_pos.mpr hs₁
      have hsub : 0 ≤ 2 - 2 * s := by linarith
      positivity
    have hB_lint : ∫⁻ p : E × E, ENNReal.ofReal (B p) ∂(volume.prod volume) ≤
        ENNReal.ofReal (K₀ * ‖u.toLp‖ ^ 2) := by
      rw [lintegral_prod_symm _ hB_meas.aemeasurable.ennreal_ofReal]
      have hslice : ∀ y : E, ∫⁻ x : E, ENNReal.ofReal (B (x, y)) ≤
          ENNReal.ofReal (K₀ * (u.toLp y) ^ 2) := fun y ↦ by
        obtain ⟨hint_y, hle_y⟩ := integral_lipschitz_cutoff_kernel_le hs₀ hs₁ hlip hM₀ hbdd y
        have heq : (fun x : E ↦ ENNReal.ofReal (B (x, y))) =
            fun x : E ↦ ENNReal.ofReal ((u.toLp y) ^ 2) *
              ENNReal.ofReal ((η x - η y) ^ 2 / ‖x - y‖ ^ α) :=
          funext fun _ ↦ ENNReal.ofReal_mul (sq_nonneg _)
        rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint_y
            (.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
          ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm ((u.toLp y) ^ 2)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle_y (sq_nonneg _))
      have hu_sq_int : Integrable (fun y : E ↦ (u.toLp y) ^ 2) volume :=
        (Lp.memLp u.toLp).integrable_sq
      calc ∫⁻ y : E, ∫⁻ x : E, ENNReal.ofReal (B (x, y))
          ≤ ∫⁻ y : E, ENNReal.ofReal (K₀ * (u.toLp y) ^ 2) := lintegral_mono hslice
        _ = ENNReal.ofReal (∫ y : E, K₀ * (u.toLp y) ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal (hu_sq_int.const_mul K₀)
              (.of_forall fun _ ↦ mul_nonneg hK₀_nn (sq_nonneg _))).symm
        _ = ENNReal.ofReal (K₀ * ‖u.toLp‖ ^ 2) := by
            rw [integral_const_mul, lp_real_norm_sq_eq_integral']
    have hB_int : Integrable B (volume.prod volume) :=
      ⟨hB_meas, (hasFiniteIntegral_iff_ofReal (.of_forall hB_nn)).mpr
        (hB_lint.trans_lt ENNReal.ofReal_lt_top)⟩
    have hB_int_le : ∫ p : E × E, B p ∂(volume.prod volume) ≤ K₀ * ‖u.toLp‖ ^ 2 := by
      have hof := (ofReal_integral_eq_lintegral_ofReal hB_int (.of_forall hB_nn)).trans_le hB_lint
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK₀_nn (sq_nonneg _))).mp hof
    have hB_swap_int : Integrable (fun p : E × E ↦ B p.swap) (volume.prod volume) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hB_int
    have hB_swap_eq : (∫ p : E × E, B p.swap ∂(volume.prod volume)) =
        ∫ p : E × E, B p ∂(volume.prod volume) :=
      Measure.measurePreserving_swap.integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding B
    have hD_le : ∀ p : E × E, |D p| ≤ (1 / 2) * (B p + B p.swap) := fun p ↦ by
      dsimp only [D, B, Prod.swap]
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_mul (u.toLp p.1 * u.toLp p.2), abs_of_nonneg (sq_nonneg (η p.1 - η p.2)),
        norm_sub_rev p.2 p.1, show (η p.2 - η p.1) ^ 2 = (η p.1 - η p.2) ^ 2 by ring]
      have hamgm : |u.toLp p.1 * u.toLp p.2| ≤
          (1 / 2) * ((u.toLp p.2) ^ 2 + (u.toLp p.1) ^ 2) := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|u.toLp p.1| - |u.toLp p.2|), sq_abs (u.toLp p.1),
          sq_abs (u.toLp p.2)]
      calc |u.toLp p.1 * u.toLp p.2| * (η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
          ≤ ((1 / 2) * ((u.toLp p.2) ^ 2 + (u.toLp p.1) ^ 2)) *
              (η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hamgm (sq_nonneg _))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (1 / 2) * ((u.toLp p.2) ^ 2 * ((η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) +
              (u.toLp p.1) ^ 2 * ((η p.1 - η p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)) := by ring
    have hint_abs : |∫ p : E × E, D p ∂(volume.prod volume)| ≤ K₀ * ‖u.toLp‖ ^ 2 := by
      calc |∫ p : E × E, D p ∂(volume.prod volume)|
          ≤ ∫ p : E × E, |D p| ∂(volume.prod volume) := abs_integral_le_integral_abs
        _ ≤ ∫ p : E × E, (1 / 2) * (B p + B p.swap) ∂(volume.prod volume) :=
            integral_mono hD_int.abs ((hB_int.add hB_swap_int).const_mul (1 / 2)) hD_le
        _ = (1 / 2) * ((∫ p : E × E, B p ∂(volume.prod volume)) +
              ∫ p : E × E, B p.swap ∂(volume.prod volume)) := by
            rw [integral_const_mul, integral_add hB_int hB_swap_int]
        _ = ∫ p : E × E, B p ∂(volume.prod volume) := by rw [hB_swap_eq]; ring
        _ ≤ K₀ * ‖u.toLp‖ ^ 2 := hB_int_le
    calc cosineGagliardoConst E s / 2 * |∫ p : E × E, D p ∂(volume.prod volume)|
        ≤ cosineGagliardoConst E s / 2 * (K₀ * ‖u.toLp‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_abs (half_pos hc_pos).le
      _ = (1 / 2) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) *
            ‖u.toLp‖ ^ 2 := by
          rw [cutoffGagliardoConst_def]
          dsimp only [K₀, N]
          ring

end BoundedLipschitzMultiplier

/-! ### Part 3: Rescaled Cutoff Approximation and Smooth Radial Bump Existence -/

section RescaledCutoffApproximation

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `η : E → ℝ` is `L`-Lipschitz and `R > 0`, then the rescaled function `x ↦ η (R⁻¹ • x)`
is `(Real.toNNReal R⁻¹ * L)`-Lipschitz. -/
theorem lipschitzWith_rescale {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) {R : ℝ}
    (hR : 0 < R) :
    LipschitzWith (Real.toNNReal R⁻¹ * L) (fun x : E ↦ η (R⁻¹ • x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hR_inv : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  simp only [NNReal.coe_mul, Real.coe_toNNReal R⁻¹ hR_inv]
  have h1 : dist (η (R⁻¹ • x)) (η (R⁻¹ • y)) ≤ (L : ℝ) * dist (R⁻¹ • x) (R⁻¹ • y) :=
    hlip.dist_le_mul _ _
  have h2 : dist (R⁻¹ • x) (R⁻¹ • y) = R⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR_inv]
  calc dist (η (R⁻¹ • x)) (η (R⁻¹ • y))
      ≤ (L : ℝ) * (R⁻¹ * dist x y) := h2 ▸ h1
    _ = R⁻¹ * (L : ℝ) * dist x y := by ring

/-- **Rescaled cutoff fractional Gagliardo bound**: for `0 < s < 1`, `R > 0`, and a bounded
`L`-Lipschitz multiplier `η : E → ℝ` (`|η x| ≤ M₀`), the rescaled cutoff `η_R(x) = η (R⁻¹ • x)`
satisfies
`[η_R u]_{H^s}² ≤`
`2 M₀² [u]_{H^s}² + cutoffGagliardoConst E s * L^{2s} * M₀^{2 - 2s} * R^{-2s} * ‖u‖_{L²}²`. -/
theorem fracSeminormSq_mulRescaledLipschitz_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ}
    {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hbdd : ∀ x : E, |η x| ≤ M₀)
    {R : ℝ} (hR : 0 < R) (u : RealFracSobolev E s) :
    (mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR) hM₀
        (fun x ↦ hbdd (R⁻¹ • x)) u).fracSeminormSq ≤
      2 * M₀ ^ 2 * u.fracSeminormSq +
        cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * M₀ ^ (2 - 2 * s) * R ^ (-(2 * s)) *
          ‖u.toLp‖ ^ 2 := by
  have h := fracSeminormSq_mulBoundedLipschitz_le hs₀ hs₁ (lipschitzWith_rescale hlip hR) hM₀
    (fun x ↦ hbdd (R⁻¹ • x)) u
  refine h.trans_eq ?_
  have hR_inv : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hpow : ((Real.toNNReal R⁻¹ * L : ℝ≥0) : ℝ) ^ (2 * s) =
      R ^ (-(2 * s)) * (L : ℝ) ^ (2 * s) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal R⁻¹ hR_inv, Real.mul_rpow hR_inv hL_nn,
      Real.inv_rpow hR.le, Real.rpow_neg hR.le]
  rw [hpow]
  ring

/-- **Rescaled cutoff approximation in `H^s(E)`**: if `η : E → ℝ` is `L`-Lipschitz with
`0 ≤ η x ≤ 1` everywhere and `η x = 1` on `ball 0 1`, then for every `u : RealFracSobolev E s`
(`0 < s < 1`), the rescaled cutoffs `η_R u` (`η_R(x) = η (R⁻¹ • x)`) converge to `u` in
`RealFracSobolev E s` as `R → +∞`. -/
theorem tendsto_mulRescaledLipschitz_self {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E → ℝ}
    {L : ℝ≥0} (hlip : LipschitzWith L η) (hη_nn : ∀ x : E, 0 ≤ η x) (hη_le : ∀ x : E, η x ≤ 1)
    (hη_ball : ∀ x ∈ ball (0 : E) 1, η x = 1) (u : RealFracSobolev E s) :
    Tendsto (fun R : ℝ ↦
        if hR : 0 < R then
          mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR) zero_le_one
            (fun x ↦ abs_le.mpr ⟨by linarith [hη_nn (R⁻¹ • x)], hη_le (R⁻¹ • x)⟩) u
        else 0)
      atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_zero : Tendsto (fun R : ℝ ↦
      ‖(if hR : 0 < R then
          mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR) zero_le_one
            (fun x ↦ abs_le.mpr ⟨by linarith [hη_nn (R⁻¹ • x)], hη_le (R⁻¹ • x)⟩) u
        else 0) - u‖ ^ 2) atTop (𝓝 0) := by
    let ζ : ℝ → E → ℝ := fun R x ↦ 1 - η (R⁻¹ • x)
    have hζ_lip : ∀ {R : ℝ}, 0 < R → LipschitzWith (Real.toNNReal R⁻¹ * L) (ζ R) :=
      fun {R} hR ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [ζ, Real.dist_eq]
        rw [show (1 - η (R⁻¹ • x)) - (1 - η (R⁻¹ • y)) = -(η (R⁻¹ • x) - η (R⁻¹ • y)) by ring,
          abs_neg]
        simpa [Real.dist_eq] using (lipschitzWith_rescale hlip hR).dist_le_mul x y
    have hζ_bdd : ∀ (R : ℝ) (x : E), |ζ R x| ≤ 1 := fun R x ↦ by
      rw [abs_le]
      exact ⟨by linarith [hη_le (R⁻¹ • x)], by linarith [hη_nn (R⁻¹ • x)]⟩
    have hζ_pt : ∀ x : E, ∀ᶠ R : ℝ in atTop, ζ R x = 0 := fun x ↦ by
      filter_upwards [eventually_gt_atTop (max ‖x‖ 0)] with R hR
      have hR_pos : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
      have hxR : ‖x‖ < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hmem : R⁻¹ • x ∈ ball (0 : E) 1 := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le,
          inv_mul_lt_iff₀ hR_pos, mul_one]
        exact hxR
      simp [ζ, hη_ball _ hmem]
    have hL2_sq : Tendsto (fun R : ℝ ↦ ∫ x : E, (ζ R x * u.toLp x) ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun x : E ↦ (u.toLp x) ^ 2) volume :=
        (Lp.memLp u.toLp).integrable_sq
      have hmeas : ∀ᶠ R : ℝ in atTop,
          AEStronglyMeasurable (fun x : E ↦ (ζ R x * u.toLp x) ^ 2) volume :=
        .of_forall fun R ↦
          (((continuous_const.sub (hlip.continuous.comp
            (continuous_const_smul R⁻¹))).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable u.toLp)).pow 2)
      have hbnd : ∀ᶠ R : ℝ in atTop, ∀ᵐ x : E ∂volume,
          ‖(ζ R x * u.toLp x) ^ 2‖ ≤ (u.toLp x) ^ 2 :=
        .of_forall fun R ↦ .of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          have hsq1 : (ζ R x) ^ 2 ≤ 1 := by
            rw [← sq_abs (ζ R x)]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hζ_bdd R x) 2
          exact mul_le_of_le_one_left (sq_nonneg _) hsq1
      have hlim : ∀ᵐ x : E ∂volume,
          Tendsto (fun R : ℝ ↦ (ζ R x * u.toLp x) ^ 2) atTop (𝓝 0) :=
        .of_forall fun x ↦ tendsto_const_nhds.congr' ((hζ_pt x).mono fun R hR ↦ by simp [hR])
      simpa using tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ (u.toLp x) ^ 2)
        hmeas hbnd hdom hlim
    have hbdd_R : ∀ (R : ℝ) (x : E), |η (R⁻¹ • x)| ≤ 1 := fun R x ↦
      abs_le.mpr ⟨by linarith [hη_nn (R⁻¹ • x)], hη_le (R⁻¹ • x)⟩
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hev : ∀ᶠ R : ℝ in atTop,
          ‖(if hR : 0 < R then
              mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR) zero_le_one
                (fun x ↦ abs_le.mpr ⟨by linarith [hη_nn (R⁻¹ • x)], hη_le (R⁻¹ • x)⟩) u
            else 0) - u‖ ^ 2 = ∫ x : E, (ζ R x * u.toLp x) ^ 2 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [dite_eq_left_of_eq_true (eq_true hR), norm_sq_eq,
          fracSeminormSq_eq_zero_of_subsingleton hs₀ _, zero_add]
        have hsub_ae : (((mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR)
            zero_le_one (hbdd_R R) u - u).toLp : E → ℝ)) =ᵐ[volume]
              fun x : E ↦ -(ζ R x * u.toLp x) := by
          filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ (lipschitzWith_rescale hlip hR)
            zero_le_one (hbdd_R R) u,
            Lp.coeFn_sub (mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR)
              zero_le_one (hbdd_R R) u).toLp u.toLp] with x h1 h2
          rw [toLp_sub, h2, Pi.sub_apply, h1]
          dsimp only [ζ]
          ring
        rw [lp_real_norm_sq_eq_integral']
        refine integral_congr_ae (hsub_ae.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx, neg_sq]
      exact hL2_sq.congr' (hev.mono fun _ h ↦ h.symm)
    · have hg_zero : Tendsto (fun R : ℝ ↦
          ∫ p : E × E, (ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
            ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂(volume.prod volume))
          atTop (𝓝 0) := by
        set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
        have hdom := integrable_gagliardo_sq hs₀ hs₁ u
        have hmeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (fun p : E × E ↦
            (ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
            (volume.prod volume) := .of_forall fun R ↦ by
          have hc : Continuous (fun p : E × E ↦ (ζ R p.1) ^ 2) :=
            ((continuous_const.sub (hlip.continuous.comp (continuous_const_smul R⁻¹))).comp
              continuous_fst).pow 2
          exact (hc.aestronglyMeasurable.mul hdom.aestronglyMeasurable).congr
            (.of_forall fun p ↦ by simp only [Pi.mul_apply, α]; ring)
        have hbnd : ∀ᶠ R : ℝ in atTop, ∀ᵐ p : E × E ∂(volume.prod volume),
            ‖(ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α‖ ≤
              (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α := .of_forall fun R ↦
          .of_forall fun p ↦ by
            have hnn : 0 ≤ (ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α :=
              div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                (Real.rpow_nonneg (norm_nonneg _) _)
            rw [Real.norm_of_nonneg hnn, mul_div_assoc]
            have hsq1 : (ζ R p.1) ^ 2 ≤ 1 := by
              rw [← sq_abs (ζ R p.1)]
              simpa using pow_le_pow_left₀ (abs_nonneg _) (hζ_bdd R p.1) 2
            exact mul_le_of_le_one_left
              (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) hsq1
        have hlim : ∀ᵐ p : E × E ∂(volume.prod volume), Tendsto (fun R : ℝ ↦
            (ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) atTop (𝓝 0) :=
          .of_forall fun p ↦ tendsto_const_nhds.congr' ((hζ_pt p.1).mono fun R hR ↦ by simp [hR])
        simpa using tendsto_integral_filter_of_dominated_convergence _ hmeas hbnd hdom hlim
      have hrpow_zero : Tendsto (fun R : ℝ ↦
          cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * (1 : ℝ) ^ (2 - 2 * s) *
            R ^ (-(2 * s)) * ‖u.toLp‖ ^ 2) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun R : ℝ ↦ R ^ (-(2 * s))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith)
        simpa using ((tendsto_const_nhds.mul ht0).mul tendsto_const_nhds)
      have hbound_zero : Tendsto (fun R : ℝ ↦
          (cosineGagliardoConst E s *
              ∫ p : E × E, (ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
                ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂(volume.prod volume) +
            cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * (1 : ℝ) ^ (2 - 2 * s) *
              R ^ (-(2 * s)) * ‖u.toLp‖ ^ 2) +
            ∫ x : E, (ζ R x * u.toLp x) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hg_zero).add hrpow_zero).add hL2_sq
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
        (.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [dite_eq_left_of_eq_true (eq_true hR), norm_sq_eq]
      set w := mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR) zero_le_one
        (hbdd_R R) u
      set z := mulBoundedLipschitz hs₀ hs₁ (hζ_lip hR) zero_le_one (hζ_bdd R) u
      have hzw : w - u = -z := by
        ext1
        refine Lp.ext ?_
        filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ (lipschitzWith_rescale hlip hR)
            zero_le_one (hbdd_R R) u,
          mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hζ_lip hR) zero_le_one (hζ_bdd R) u,
          Lp.coeFn_sub w.toLp u.toLp, Lp.coeFn_neg z.toLp] with x hw hz hsub hneg
        rw [toLp_sub, hsub, Pi.sub_apply, hw, toLp_neg, hneg, Pi.neg_apply, hz]
        dsimp only [ζ]
        ring
      rw [hzw, fracSeminormSq_neg, toLp_neg, norm_neg]
      have hsemi := fracSeminormSq_mulBoundedLipschitz_le_weighted hs₀ hs₁ (hζ_lip hR)
        zero_le_one (hζ_bdd R) u
      have hpow : ((Real.toNNReal R⁻¹ * L : ℝ≥0) : ℝ) ^ (2 * s) =
          R ^ (-(2 * s)) * (L : ℝ) ^ (2 * s) := by
        have hR_inv : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
        rw [NNReal.coe_mul, Real.coe_toNNReal R⁻¹ hR_inv, Real.mul_rpow hR_inv hL_nn,
          Real.inv_rpow hR.le, Real.rpow_neg hR.le]
      have hsemi' : z.fracSeminormSq ≤
          cosineGagliardoConst E s *
            ∫ p : E × E, (ζ R p.1) ^ 2 * (u.toLp p.1 - u.toLp p.2) ^ 2 /
              ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂(volume.prod volume) +
            cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * (1 : ℝ) ^ (2 - 2 * s) *
              R ^ (-(2 * s)) * ‖u.toLp‖ ^ 2 := by
        refine hsemi.trans_eq ?_
        rw [hpow]
        ring
      have hL2_eq : ‖z.toLp‖ ^ 2 = ∫ x : E, (ζ R x * u.toLp x) ^ 2 := by
        rw [lp_real_norm_sq_eq_integral']
        refine integral_congr_ae ?_
        filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hζ_lip hR) zero_le_one
          (hζ_bdd R) u] with x hx
        rw [hx]
      rw [hL2_eq]
      exact add_le_add_left hsemi' _
  have hsqrt : Tendsto (fun R : ℝ ↦ Real.sqrt (‖(if hR : 0 < R then
      mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hR) zero_le_one
        (fun x ↦ abs_le.mpr ⟨by linarith [hη_nn (R⁻¹ • x)], hη_le (R⁻¹ • x)⟩) u
      else 0) - u‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Smooth radial bump existence**: there exists `φ : E → ℝ` that is `C^∞`, compactly
supported, globally `L`-Lipschitz, satisfies `0 ≤ φ x ≤ 1` everywhere, `φ x = 1` on
`closedBall 0 1`, and `φ x = 0` outside `closedBall 0 2`. -/
theorem exists_smoothCutoff_ball_one_two :
    ∃ (φ : E → ℝ) (L : ℝ≥0), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ LipschitzWith L φ ∧
      (∀ x : E, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x : E, ‖x‖ ≤ 1 → φ x = 1) ∧
      (∀ x : E, 2 < ‖x‖ → φ x = 0) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) (χ : E → ℝ) := χ.contDiff
  have hf_cs : HasCompactSupport (χ : E → ℝ) := χ.hasCompactSupport
  have hf_cs_df : HasCompactSupport (fderiv ℝ (χ : E → ℝ)) := hf_cs.fderiv (𝕜 := ℝ)
  have hf_cont_df : Continuous (fderiv ℝ (χ : E → ℝ)) :=
    hf_smooth.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hf_cont_df.bounded_above_of_compact_support hf_cs_df
  set L : ℝ≥0 := Real.toNNReal (max C 0)
  have hlip : LipschitzWith L (χ : E → ℝ) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hf_smooth.differentiable (by simp)) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hC x).trans (le_max_left _ _)
  refine ⟨χ, L, hf_smooth, hf_cs, hlip, fun x ↦ ⟨χ.nonneg, χ.le_one⟩,
    fun x hx ↦ χ.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hx),
    fun x hx ↦ χ.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)⟩

end RescaledCutoffApproximation

end TauCeti.RealFracSobolev
