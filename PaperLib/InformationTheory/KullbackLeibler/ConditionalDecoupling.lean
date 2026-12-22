module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Centered Cumulant Generating Functions, Inverse Fenchel Conjugates, and Conditional Decoupling

This module develops extended-nonnegative centered cumulant generating functions (`centeredCGF`),
extended-nonnegative inverse Fenchel conjugates (`invFenchelConj`), sample-conditioned and
averaged conditional cumulant generating functions (`sampleCondCGF`, `condCGF`), and the
unconditioned and conditional decoupling inequalities (the CD lemma) built on
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv` and `InformationTheory.condMutualInfoRV`.

## Main declarations

* Centered CGF: `InformationTheory.centeredCGF`, `InformationTheory.centeredCGF_def`,
  `InformationTheory.centeredCGF_zero_measure`, `InformationTheory.centeredCGF_zero`,
  `InformationTheory.centeredCGF_const`, `InformationTheory.centeredCGF_neg`,
  `InformationTheory.centeredCGF_congr_ae`, `InformationTheory.one_le_lintegral_ofReal_exp_sub`,
  `InformationTheory.centeredCGF_eq_ofReal_log`,
  `InformationTheory.centeredCGF_ne_top_of_integrable`, `InformationTheory.centeredCGF_map`,
  `InformationTheory.centeredCGF_le_of_hasSubgaussianMGF`, `InformationTheory.centeredCGF_mul_le`.
* Inverse Fenchel conjugate: `InformationTheory.invFenchelConj`,
  `InformationTheory.invFenchelConj_def`, `InformationTheory.invFenchelConj_le`,
  `InformationTheory.invFenchelConj_monotone`, `InformationTheory.invFenchelConj_le_invFenchelConj`,
  `InformationTheory.invFenchelConj_concave`, `InformationTheory.invFenchelConj_le_of_le_mul_sq`,
  `InformationTheory.toReal_invFenchelConj_le_sqrt`,
  `InformationTheory.invFenchelConj_centeredCGF_eq_iInf_rat`.
* Conditional CGFs: `InformationTheory.sampleCondCGF`, `InformationTheory.sampleCondCGF_def`,
  `InformationTheory.condCGF`, `InformationTheory.condCGF_def`,
  `InformationTheory.sampleCondCGF_zero`, `InformationTheory.condCGF_zero`,
  `InformationTheory.condCGF_zero_measure`, `InformationTheory.measurable_sampleCondCGF`,
  `InformationTheory.measurable_invFenchelConj_sampleCondCGF`,
  `InformationTheory.sampleCondCGF_neg`, `InformationTheory.condCGF_neg`,
  `InformationTheory.sampleCondCGF_const_cond`, `InformationTheory.condCGF_const_cond`,
  `InformationTheory.lintegral_invFenchelConj_sampleCondCGF_le`.
* Unconditioned and conditional decoupling:
  `InformationTheory.ofReal_integral_sub_le_invFenchelConj_klDiv`,
  `InformationTheory.unconditionedDecoupling_pos`, `InformationTheory.unconditionedDecoupling_neg`,
  `InformationTheory.toReal_unconditionedDecoupling_pos`,
  `InformationTheory.toReal_unconditionedDecoupling_neg`,
  `InformationTheory.conditionalDecoupling_three_pos`,
  `InformationTheory.conditionalDecoupling_three_neg`,
  `InformationTheory.toReal_conditionalDecoupling_three_pos`,
  `InformationTheory.toReal_conditionalDecoupling_three_neg`,
  `InformationTheory.conditionalDecoupling_pos`, `InformationTheory.conditionalDecoupling_neg`,
  `InformationTheory.toReal_conditionalDecoupling_pos`,
  `InformationTheory.toReal_conditionalDecoupling_neg`.
* Witnesses: `InformationTheory.centeredCGF_rademacher_uniformBoolMeasure`,
  `InformationTheory.invFenchelConj_rademacher_uniformBoolMeasure_le_sqrt`,
  `InformationTheory.invFenchelConj_rademacher_uniformBoolMeasure_log_two`,
  `InformationTheory.exists_conditionalDecoupling_xor_witness`,
  `InformationTheory.exists_conditionalDecoupling_two_var_witness`.

## References

* Ruida Zhou, Chao Tian, Tie Liu, *Individually Conditional Individual Mutual Information Bound
  on Generalization Error*, arXiv:2012.09922 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section CenteredCGF

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The **centered cumulant generating function** of `F : Ω → ℝ` under `μ` at `lam : ℝ`,
valued in `[0, ∞]`. -/
noncomputable def centeredCGF (F : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : ℝ≥0∞ :=
  (ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) ∂μ)).toENNReal

/-- Definitional unfolding of `centeredCGF`. -/
theorem centeredCGF_def (F : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    centeredCGF F μ lam = (ENNReal.log
      (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) ∂μ)).toENNReal := (rfl)

/-- Under the zero measure, `centeredCGF` vanishes everywhere. -/
@[simp, grind =]
theorem centeredCGF_zero_measure (F : Ω → ℝ) (lam : ℝ) :
    centeredCGF F (0 : Measure Ω) lam = 0 := by simp [centeredCGF_def]

/-- Under any probability measure, `centeredCGF F μ 0 = 0`. -/
@[simp, grind =]
theorem centeredCGF_zero (F : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    centeredCGF F μ 0 = 0 := by simp [centeredCGF_def]

/-- Under any probability measure, the centered CGF of a constant function vanishes everywhere. -/
@[simp]
theorem centeredCGF_const (c : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (lam : ℝ) :
    centeredCGF (fun _ ↦ c) μ lam = 0 := by simp [centeredCGF_def]

/-- Negating both the random variable and the parameter leaves `centeredCGF` invariant. -/
theorem centeredCGF_neg (F : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    centeredCGF (-F) μ (-lam) = centeredCGF F μ lam := by
  simp only [centeredCGF_def, Pi.neg_apply, integral_neg]
  congr 2; refine lintegral_congr fun ω ↦ ?_
  rw [show (-lam) * (-F ω - -∫ ω', F ω' ∂μ) = lam * (F ω - ∫ ω', F ω' ∂μ) by ring]

/-- Almost-everywhere equal functions have identical `centeredCGF`. -/
theorem centeredCGF_congr_ae {F G : Ω → ℝ} {μ : Measure Ω} (h : F =ᵐ[μ] G) (lam : ℝ) :
    centeredCGF F μ lam = centeredCGF G μ lam := by
  rw [centeredCGF_def, centeredCGF_def, integral_congr_ae h]
  congr 2; exact lintegral_congr_ae (h.mono fun ω hω ↦ by simp [hω])

/-- Under a probability measure, the centered exponential moment of an integrable random variable
is at least `1` in `[0, ∞]`. -/
theorem one_le_lintegral_ofReal_exp_sub {F : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hF : Integrable F μ) (lam : ℝ) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) ∂μ := by
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) ∂μ = ⊤
  · rw [htop]; exact le_top
  have hexp : Integrable (fun ω ↦ Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) μ := by
    refine ⟨((hF.aemeasurable.sub_const _).const_mul lam).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hnorm : (fun ω ↦ ‖Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) := by
      ext ω; exact Real.eNorm_of_nonneg (Real.exp_pos _).le
    rw [hnorm]; exact lt_top_iff_ne_top.mpr htop
  have hmul : Integrable (fun ω ↦ lam * (F ω - ∫ ω', F ω' ∂μ)) μ :=
    (hF.sub (integrable_const _)).const_mul lam
  have hg_int : Integrable (fun ω ↦ 1 + lam * (F ω - ∫ ω', F ω' ∂μ)) μ :=
    (integrable_const (1 : ℝ)).add hmul
  have hg_val : ∫ ω, (1 + lam * (F ω - ∫ ω', F ω' ∂μ)) ∂μ = 1 := by
    rw [integral_add (integrable_const (1 : ℝ)) hmul, integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_const_mul, integral_sub hF (integrable_const _)]
    simp
  have hle_int : 1 ≤ ∫ ω, Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ)) ∂μ := by
    rw [← hg_val]
    exact integral_mono hg_int hexp fun ω ↦ by
      linarith [Real.add_one_le_exp (lam * (F ω - ∫ ω', F ω' ∂μ))]
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hle_int

/-- When the centered exponential is integrable under a probability measure `μ`, `centeredCGF`
equals `ENNReal.ofReal (Real.log (∫ ω, Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ)) ∂μ))`. -/
theorem centeredCGF_eq_ofReal_log {F : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) μ) :
    centeredCGF F μ lam =
      ENNReal.ofReal (Real.log (∫ ω, Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ)) ∂μ)) := by
  have hpos : 0 < ∫ ω, Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ)) ∂μ := integral_exp_pos hexp
  rw [centeredCGF_def,
    ← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos hpos, EReal.real_coe_toENNReal]

/-- Integrability of the centered exponential implies finiteness of `centeredCGF`. -/
theorem centeredCGF_ne_top_of_integrable {F : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} (hexp : Integrable (fun ω ↦ Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ))) μ) :
    centeredCGF F μ lam ≠ ∞ := by rw [centeredCGF_eq_ofReal_log hexp]; exact ENNReal.ofReal_ne_top

/-- Pushforward invariance of `centeredCGF` along an a.e. measurable map `X`. -/
theorem centeredCGF_map {μ : Measure Ω} {X : Ω → α} {f : α → ℝ}
    (hX : AEMeasurable X μ) (hf : AEStronglyMeasurable f (μ.map X)) (lam : ℝ) :
    centeredCGF (f ∘ X) μ lam = centeredCGF f (μ.map X) lam := by
  have hint : ∫ ω', (f ∘ X) ω' ∂μ = ∫ a', f a' ∂(μ.map X) := (integral_map hX hf).symm
  have hmeas : AEMeasurable
      (fun a ↦ ENNReal.ofReal (Real.exp (lam * (f a - ∫ a', f a' ∂(μ.map X))))) (μ.map X) :=
    ((hf.aemeasurable.sub_const _).const_mul lam).exp.ennreal_ofReal
  rw [centeredCGF_def, centeredCGF_def, hint]; congr 2; exact (lintegral_map' hmeas hX).symm

/-- Sub-Gaussian upper bound on `centeredCGF`. -/
theorem centeredCGF_le_of_hasSubgaussianMGF {F : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ≥0} (hsub : HasSubgaussianMGF (fun ω ↦ F ω - ∫ ω', F ω' ∂μ) c μ) (lam : ℝ) :
    centeredCGF F μ lam ≤ ENNReal.ofReal ((c : ℝ) * lam ^ 2 / 2) := by
  rw [centeredCGF_eq_ofReal_log (hsub.integrable_exp_mul lam)]
  exact ENNReal.ofReal_le_ofReal (hsub.cgf_le lam)

/-- Sub-homogeneity of `centeredCGF` along `[0, 1]` via Hölder's inequality. -/
theorem centeredCGF_mul_le {F : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hF : AEMeasurable F μ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (lam : ℝ) :
    centeredCGF F μ (t * lam) ≤ ENNReal.ofReal t * centeredCGF F μ lam := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam * (F ω - ∫ ω', F ω' ∂μ)))
  have hf : AEMeasurable f μ := ((hF.sub_const _).const_mul lam).exp.ennreal_ofReal
  have hpow : (fun ω ↦ ENNReal.ofReal (Real.exp ((t * lam) * (F ω - ∫ ω', F ω' ∂μ)))) =
      fun ω ↦ f ω ^ t * (1 : ℝ≥0∞) ^ (1 - t) := by
    ext ω
    rw [ENNReal.one_rpow, mul_one,
      show (t * lam) * (F ω - ∫ ω', F ω' ∂μ) = lam * (F ω - ∫ ω', F ω' ∂μ) * t by ring,
      Real.exp_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
  have hholder :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((t * lam) * (F ω - ∫ ω', F ω' ∂μ))) ∂μ ≤
        (∫⁻ ω, f ω ∂μ) ^ t := by
    rw [hpow]
    calc ∫⁻ ω, f ω ^ t * (1 : ℝ≥0∞) ^ (1 - t) ∂μ
        ≤ (∫⁻ ω, f ω ∂μ) ^ t * (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) ^ (1 - t) :=
          ENNReal.lintegral_mul_norm_pow_le hf aemeasurable_const ht0 (sub_nonneg.mpr ht1)
            (add_sub_cancel t 1)
      _ = (∫⁻ ω, f ω ∂μ) ^ t := by simp
  have hlog :
      ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp ((t * lam) * (F ω - ∫ ω', F ω' ∂μ))) ∂μ) ≤
        (t : EReal) * ENNReal.log (∫⁻ ω, f ω ∂μ) := by
    rw [← ENNReal.log_rpow]; exact ENNReal.log_le_log hholder
  rw [centeredCGF_def, centeredCGF_def]
  calc (ENNReal.log
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((t * lam) * (F ω - ∫ ω', F ω' ∂μ))) ∂μ)).toENNReal
      ≤ ((t : EReal) * ENNReal.log (∫⁻ ω, f ω ∂μ)).toENNReal :=
        EReal.toENNReal_le_toENNReal hlog
    _ = ENNReal.ofReal t * (ENNReal.log (∫⁻ ω, f ω ∂μ)).toENNReal := by
        rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr ht0), EReal.real_coe_toENNReal]

end CenteredCGF

section InvFenchelConj

/-- The **inverse Fenchel conjugate** of `ψ : ℝ → ℝ≥0∞` evaluated at `η ∈ [0, ∞]`, defined as
`⨅ (lam : ℝ) (_ : 0 < lam), (η + ψ lam) / ENNReal.ofReal lam`. -/
noncomputable def invFenchelConj (ψ : ℝ → ℝ≥0∞) (η : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (lam : ℝ) (_ : 0 < lam), (η + ψ lam) / ENNReal.ofReal lam

/-- Definitional unfolding of `invFenchelConj`. -/
theorem invFenchelConj_def (ψ : ℝ → ℝ≥0∞) (η : ℝ≥0∞) :
    invFenchelConj ψ η = ⨅ (lam : ℝ) (_ : 0 < lam), (η + ψ lam) / ENNReal.ofReal lam := (rfl)

/-- Upper bound for `invFenchelConj` at any strictly positive parameter `lam > 0`. -/
theorem invFenchelConj_le {ψ : ℝ → ℝ≥0∞} {η : ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam) :
    invFenchelConj ψ η ≤ (η + ψ lam) / ENNReal.ofReal lam := iInf₂_le lam hlam

/-- `invFenchelConj ψ` is monotone in its argument `η : ℝ≥0∞`. -/
theorem invFenchelConj_monotone (ψ : ℝ → ℝ≥0∞) : Monotone (invFenchelConj ψ) :=
  fun _ _ hab ↦ iInf₂_mono fun _ _ ↦ by gcongr

/-- Pointwise dominance `ψ₁ ≤ ψ₂` on `(0, ∞)` implies `invFenchelConj ψ₁ η ≤ invFenchelConj ψ₂ η`.
-/
theorem invFenchelConj_le_invFenchelConj {ψ₁ ψ₂ : ℝ → ℝ≥0∞} (h : ∀ lam > 0, ψ₁ lam ≤ ψ₂ lam)
    (η : ℝ≥0∞) : invFenchelConj ψ₁ η ≤ invFenchelConj ψ₂ η :=
  iInf₂_mono fun lam hlam ↦ by gcongr; exact h lam hlam

/-- Concavity of `invFenchelConj ψ` on `[0, ∞]`. -/
theorem invFenchelConj_concave (ψ : ℝ → ℝ≥0∞) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : ℝ≥0∞) :
    ENNReal.ofReal (1 - t) * invFenchelConj ψ a + ENNReal.ofReal t * invFenchelConj ψ b ≤
      invFenchelConj ψ (ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b) := by
  refine le_iInf₂ fun lam hlam ↦ ?_
  calc ENNReal.ofReal (1 - t) * invFenchelConj ψ a + ENNReal.ofReal t * invFenchelConj ψ b
      ≤ ENNReal.ofReal (1 - t) * ((a + ψ lam) / ENNReal.ofReal lam) +
          ENNReal.ofReal t * ((b + ψ lam) / ENNReal.ofReal lam) := by
        gcongr
        · exact invFenchelConj_le hlam
        · exact invFenchelConj_le hlam
    _ = ((ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b) +
          (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) * ψ lam) / ENNReal.ofReal lam := by
        simp only [div_eq_mul_inv]; ring
    _ = ((ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b) + ψ lam) / ENNReal.ofReal lam := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one,
          one_mul]

private lemma ennreal_eq_zero_of_forall_pos_ofReal_le {x : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ ENNReal.ofReal δ) : x ≤ 0 :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by simpa using h (ε : ℝ) (NNReal.coe_pos.mpr hε)

/-- **Quadratic sub-Gaussian square-root bound**: if `η ≤ ENNReal.ofReal r` and
`ψ lam ≤ ENNReal.ofReal (c * lam ^ 2 / 2)` for all `lam > 0`, with `0 ≤ c` and `0 ≤ r`, then
`invFenchelConj ψ η ≤ ENNReal.ofReal (Real.sqrt (2 * c * r))`. -/
theorem invFenchelConj_le_of_le_mul_sq {ψ : ℝ → ℝ≥0∞} {η : ℝ≥0∞} {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hη : η ≤ ENNReal.ofReal r)
    (hψ : ∀ lam > 0, ψ lam ≤ ENNReal.ofReal (c * lam ^ 2 / 2)) :
    invFenchelConj ψ η ≤ ENNReal.ofReal (Real.sqrt (2 * c * r)) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [mul_zero, zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero]
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hη0 : η = 0 := le_antisymm (hη.trans_eq ENNReal.ofReal_zero) bot_le
      have hψ1 : ψ 1 = 0 := le_antisymm (by simpa using hψ 1 one_pos) bot_le
      exact (invFenchelConj_le (lam := 1) one_pos).trans (by simp [hη0, hψ1])
    · refine ennreal_eq_zero_of_forall_pos_ofReal_le fun δ hδ ↦ ?_
      have hlam : 0 < r / δ := div_pos hr_pos hδ
      have hψlam : ψ (r / δ) = 0 := le_antisymm (by simpa using hψ (r / δ) hlam) bot_le
      calc invFenchelConj ψ η ≤ (η + ψ (r / δ)) / ENNReal.ofReal (r / δ) := invFenchelConj_le hlam
        _ ≤ (ENNReal.ofReal r + 0) / ENNReal.ofReal (r / δ) := by gcongr; exact hψlam.le
        _ = ENNReal.ofReal δ := by
            rw [add_zero, ← ENNReal.ofReal_div_of_pos hlam, div_div_cancel₀ hr_pos.ne']
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
      have hη0 : η = 0 := le_antisymm (hη.trans_eq ENNReal.ofReal_zero) bot_le
      refine ennreal_eq_zero_of_forall_pos_ofReal_le fun δ hδ ↦ ?_
      have hlam : 0 < 2 * δ / c := div_pos (mul_pos two_pos hδ) hc_pos
      calc invFenchelConj ψ η
          ≤ (0 + ψ (2 * δ / c)) / ENNReal.ofReal (2 * δ / c) := by
            simpa [hη0] using invFenchelConj_le (ψ := ψ) (η := η) hlam
        _ ≤ ENNReal.ofReal (c * (2 * δ / c) ^ 2 / 2) / ENNReal.ofReal (2 * δ / c) := by
            rw [zero_add]; exact ENNReal.div_le_div_right (hψ (2 * δ / c) hlam) _
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_div_of_pos hlam]; congr 1; field_simp [hc_pos.ne', hδ.ne']
    · let lam : ℝ := Real.sqrt (2 * r / c)
      have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hr_pos) hc_pos)
      have hval : (r + c * lam ^ 2 / 2) / lam = Real.sqrt (2 * c * r) := by
        have hrhs : Real.sqrt (2 * c * r) * lam = 2 * r := by
          rw [← Real.sqrt_mul (by positivity),
            show 2 * c * r * (2 * r / c) = (2 * r) ^ 2 by field_simp [hc_pos.ne'],
            Real.sqrt_sq (by positivity)]
        have hlhs_num : r + c * lam ^ 2 / 2 = 2 * r := by
          rw [Real.sq_sqrt (div_pos (mul_pos two_pos hr_pos) hc_pos).le]
          field_simp [hc_pos.ne']; ring
        rw [hlhs_num, div_eq_iff hlam.ne', hrhs]
      calc invFenchelConj ψ η ≤ (η + ψ lam) / ENNReal.ofReal lam := invFenchelConj_le hlam
        _ ≤ (ENNReal.ofReal r + ENNReal.ofReal (c * lam ^ 2 / 2)) / ENNReal.ofReal lam := by
            gcongr; exact hψ lam hlam
        _ = ENNReal.ofReal (Real.sqrt (2 * c * r)) := by
            rw [← ENNReal.ofReal_add hr (by positivity), ← ENNReal.ofReal_div_of_pos hlam, hval]

/-- Guarded `.toReal` corollary of `invFenchelConj_le_of_le_mul_sq` when `η ≠ ∞`. -/
theorem toReal_invFenchelConj_le_sqrt {ψ : ℝ → ℝ≥0∞} {η : ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) (hη : η ≠ ∞)
    (hψ : ∀ lam > 0, ψ lam ≤ ENNReal.ofReal (c * lam ^ 2 / 2)) :
    (invFenchelConj ψ η).toReal ≤ Real.sqrt (2 * c * η.toReal) :=
  ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
    (invFenchelConj_le_of_le_mul_sq hc ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hη).ge hψ)

/-- Countable rational infimum representation of `invFenchelConj (centeredCGF F μ) η`. -/
theorem invFenchelConj_centeredCGF_eq_iInf_rat {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hF : AEMeasurable F μ) (η : ℝ≥0∞) :
    invFenchelConj (centeredCGF F μ) η =
      ⨅ (q : ℚ) (_ : (0 : ℚ) < q), (η + centeredCGF F μ q) / ENNReal.ofReal q := by
  refine le_antisymm (le_iInf₂ fun q hq ↦ invFenchelConj_le (Rat.cast_pos.mpr hq))
    (le_iInf₂ fun lam hlam ↦ ?_)
  by_cases hη : η = ⊤
  · simp [hη, ENNReal.top_div, ENNReal.ofReal_lt_top.ne]
  by_cases hcgf : centeredCGF F μ lam = ⊤
  · simp [hcgf, ENNReal.top_div, ENNReal.ofReal_lt_top.ne]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let a : ℝ := lam / (1 + (ε : ℝ) * lam / (η.toReal + 1))
  have hden_gt : 1 < 1 + (ε : ℝ) * lam / (η.toReal + 1) := by
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hden_pos : 0 < η.toReal + 1 := by positivity
    linarith [div_pos (mul_pos hε_pos hlam) hden_pos]
  have ha_pos : 0 < a := div_pos hlam (lt_trans zero_lt_one hden_gt)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (div_lt_self hlam hden_gt)
  have hq_pos_real : (0 : ℝ) < q := ha_pos.trans hq_gt
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos_real
  have hcgf_q : centeredCGF F μ q ≤ ENNReal.ofReal ((q : ℝ) / lam) * centeredCGF F μ lam := by
    have hmul := centeredCGF_mul_le hF (div_pos hq_pos_real hlam).le
      ((div_le_one hlam).mpr hq_lt.le) lam
    rwa [div_mul_cancel₀ _ hlam.ne'] at hmul
  have hdiv_q :
      (ENNReal.ofReal ((q : ℝ) / lam) * centeredCGF F μ lam) / ENNReal.ofReal q =
        centeredCGF F μ lam / ENNReal.ofReal lam := by
    rw [ENNReal.ofReal_div_of_pos hlam, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc (ENNReal.ofReal q * (ENNReal.ofReal lam)⁻¹ * centeredCGF F μ lam) * (ENNReal.ofReal q)⁻¹
        = (ENNReal.ofReal q * (ENNReal.ofReal q)⁻¹) *
            (centeredCGF F μ lam * (ENNReal.ofReal lam)⁻¹) := by ring
      _ = centeredCGF F μ lam * (ENNReal.ofReal lam)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq_pos_real).ne' ENNReal.ofReal_ne_top,
            one_mul]
  have hdiff_inv : 1 / (q : ℝ) - 1 / lam ≤ (ε : ℝ) / (η.toReal + 1) := by
    have h1 : 1 / (q : ℝ) ≤ 1 / a := one_div_le_one_div_of_le ha_pos hq_gt.le
    have h2 : 1 / a - 1 / lam = (ε : ℝ) / (η.toReal + 1) := by
      dsimp only [a]; field_simp [hlam.ne']; ring
    linarith
  have hη_bound : η / ENNReal.ofReal q ≤ η / ENNReal.ofReal lam + ε := by
    rw [← ENNReal.ofReal_toReal hη, ← ENNReal.ofReal_div_of_pos hq_pos_real,
      ← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (div_nonneg ENNReal.toReal_nonneg hlam.le) (NNReal.coe_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hη_mul : η.toReal / (q : ℝ) - η.toReal / lam ≤ (ε : ℝ) := by
      calc η.toReal / (q : ℝ) - η.toReal / lam
          = η.toReal * (1 / (q : ℝ) - 1 / lam) := by ring
        _ ≤ η.toReal * ((ε : ℝ) / (η.toReal + 1)) :=
            mul_le_mul_of_nonneg_left hdiff_inv ENNReal.toReal_nonneg
        _ ≤ (η.toReal + 1) * ((ε : ℝ) / (η.toReal + 1)) := by gcongr; linarith
        _ = (ε : ℝ) := mul_div_cancel₀ _ (by positivity)
    linarith
  calc ⨅ (q : ℚ) (_ : (0 : ℚ) < q), (η + centeredCGF F μ q) / ENNReal.ofReal q
      ≤ (η + centeredCGF F μ q) / ENNReal.ofReal q := iInf₂_le q hq_pos
    _ ≤ (η + ENNReal.ofReal ((q : ℝ) / lam) * centeredCGF F μ lam) / ENNReal.ofReal q := by gcongr
    _ = η / ENNReal.ofReal q +
          (ENNReal.ofReal ((q : ℝ) / lam) * centeredCGF F μ lam) / ENNReal.ofReal q :=
        ENNReal.add_div
    _ = η / ENNReal.ofReal q + centeredCGF F μ lam / ENNReal.ofReal lam := by rw [hdiv_q]
    _ ≤ (η / ENNReal.ofReal lam + ε) + centeredCGF F μ lam / ENNReal.ofReal lam := by gcongr
    _ = (η + centeredCGF F μ lam) / ENNReal.ofReal lam + ε := by rw [ENNReal.add_div]; abel

end InvFenchelConj

section CondCGF

variable {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]

/-- The **sample-conditioned cumulant generating function** `ψ_{F|U}(lam, u)` of `F : Ω → ℝ`
given `U : Ω → γ` under a finite measure `P`, defined as `centeredCGF id (condDistrib F U P u) lam`.
-/
noncomputable def sampleCondCGF (F : Ω → ℝ) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) (u : γ) : ℝ≥0∞ :=
  centeredCGF id (condDistrib F U P u) lam

/-- Definitional unfolding of `sampleCondCGF`. -/
theorem sampleCondCGF_def (F : Ω → ℝ) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P]
    (lam : ℝ) (u : γ) :
    sampleCondCGF F U P lam u = centeredCGF id (condDistrib F U P u) lam := (rfl)

/-- The **averaged conditional cumulant generating function** `bar{ψ}_{F|U}(lam)` of `F : Ω → ℝ`
given `U : Ω → γ` under a finite measure `P`, defined as
`∫⁻ u, sampleCondCGF F U P lam u ∂(P.map U)`. -/
noncomputable def condCGF (F : Ω → ℝ) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, sampleCondCGF F U P lam u ∂(P.map U)

/-- Definitional unfolding of `condCGF`. -/
theorem condCGF_def (F : Ω → ℝ) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] (lam : ℝ) :
    condCGF F U P lam = ∫⁻ u, sampleCondCGF F U P lam u ∂(P.map U) := (rfl)

/-- At `lam = 0`, `sampleCondCGF` vanishes everywhere. -/
@[simp, grind =]
theorem sampleCondCGF_zero (F : Ω → ℝ) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] (u : γ) :
    sampleCondCGF F U P 0 u = 0 := by rw [sampleCondCGF_def, centeredCGF_zero]

/-- At `lam = 0`, `condCGF` vanishes. -/
@[simp, grind =]
theorem condCGF_zero (F : Ω → ℝ) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condCGF F U P 0 = 0 := by simp [condCGF_def]

/-- Under the zero measure, `condCGF` vanishes everywhere. -/
@[simp, grind =]
theorem condCGF_zero_measure (F : Ω → ℝ) (U : Ω → γ) (lam : ℝ) :
    condCGF F U (0 : Measure Ω) lam = 0 := by simp [condCGF_def]

/-- Measurability of `u ↦ sampleCondCGF F U P lam u`. -/
@[fun_prop]
theorem measurable_sampleCondCGF {F : Ω → ℝ} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    {lam : ℝ} : Measurable (sampleCondCGF F U P lam) := by
  let κ : Kernel γ ℝ := condDistrib F U P
  let m : γ → ℝ := fun u ↦ ∫ y : ℝ, y ∂(κ u)
  have hm : Measurable m := (stronglyMeasurable_id.integral_kernel (κ := κ)).measurable
  let g : γ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (lam * (p.2 - m p.1)))
  have hg : Measurable g :=
    (((measurable_snd.sub (hm.comp measurable_fst)).const_mul lam).exp).ennreal_ofReal
  have heq : sampleCondCGF F U P lam =
      fun u ↦ (ENNReal.log (∫⁻ y : ℝ, g (u, y) ∂(κ u))).toENNReal := by
    funext u; rw [sampleCondCGF_def, centeredCGF_def]; rfl
  rw [heq]; exact hg.lintegral_kernel_prod_right'.ennreal_log.ereal_toENNReal

/-- Measurability of `u ↦ invFenchelConj (fun lam ↦ sampleCondCGF F U P lam u) (η u)` whenever
`η : γ → ℝ≥0∞` is measurable. -/
@[fun_prop]
theorem measurable_invFenchelConj_sampleCondCGF {F : Ω → ℝ} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] {η : γ → ℝ≥0∞} (hη : Measurable η) :
    Measurable (fun u ↦ invFenchelConj (fun lam ↦ sampleCondCGF F U P lam u) (η u)) := by
  have heq : (fun u ↦ invFenchelConj (fun lam ↦ sampleCondCGF F U P lam u) (η u)) =
      fun u ↦ ⨅ q : {q : ℚ // (0 : ℚ) < q},
        (η u + sampleCondCGF F U P q.val u) / ENNReal.ofReal q.val := by
    funext u; simp_rw [sampleCondCGF_def]
    rw [invFenchelConj_centeredCGF_eq_iInf_rat (μ := condDistrib F U P u)
        measurable_id.aemeasurable, iInf_subtype']
  rw [heq]; exact Measurable.iInf fun q ↦ (hη.add measurable_sampleCondCGF).div_const _

/-- Negation symmetry of `sampleCondCGF` holds `P.map U`-almost everywhere. -/
theorem sampleCondCGF_neg {F : Ω → ℝ} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hF : AEMeasurable F P) (hU : AEMeasurable U P) (lam : ℝ) :
    ∀ᵐ u ∂(P.map U), sampleCondCGF (-F) U P (-lam) u = sampleCondCGF F U P lam u := by
  filter_upwards [condDistrib_comp (μ := P) hU hF measurable_neg] with u hu
  rw [sampleCondCGF_def, sampleCondCGF_def, show (-F) = Neg.neg ∘ F from rfl, hu,
    Kernel.map_apply _ measurable_neg]
  have hmap := (centeredCGF_map (μ := condDistrib F U P u) measurable_neg.aemeasurable
    measurable_id.aestronglyMeasurable (-lam)).symm
  rw [hmap, show (id ∘ Neg.neg : ℝ → ℝ) = -id from rfl, centeredCGF_neg]

/-- Negation symmetry of `condCGF`: `condCGF (-F) U P (-lam) = condCGF F U P lam`. -/
theorem condCGF_neg {F : Ω → ℝ} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hF : AEMeasurable F P) (hU : AEMeasurable U P) (lam : ℝ) :
    condCGF (-F) U P (-lam) = condCGF F U P lam := by
  rw [condCGF_def, condCGF_def]; exact lintegral_congr_ae (sampleCondCGF_neg hF hU lam)

private lemma condDistrib_const_cond_apply [MeasurableSingletonClass γ] {F : Ω → ℝ}
    (c : γ) {P : Measure Ω} [IsProbabilityMeasure P] (hF : AEMeasurable F P) :
    condDistrib F (fun _ : Ω ↦ c) P c = P.map F := by
  have hmap : P.map (fun _ : Ω ↦ c) = Measure.dirac c := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hcd : condDistrib F (fun _ : Ω ↦ c) P =ᵐ[Measure.dirac c] Kernel.const γ (P.map F) := by
    rw [← hmap]
    refine condDistrib_ae_eq_of_measure_eq_compProd aemeasurable_const hF ?_
    rw [hmap, Measure.compProd_const]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk hF) (hs.prod ht),
      Measure.map_apply_of_aemeasurable hF ht, Measure.dirac_apply' _ hs]
    by_cases hc : c ∈ s <;> simp [hc, Set.mk_preimage_prod]
  simp only [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure, Kernel.const_apply] at hcd
  exact hcd

/-- Conditioning on a constant variable evaluates `sampleCondCGF` at that constant to the
unconditional `centeredCGF`. -/
theorem sampleCondCGF_const_cond [MeasurableSingletonClass γ] {F : Ω → ℝ}
    (c : γ) {P : Measure Ω} [IsProbabilityMeasure P] (hF : AEMeasurable F P) (lam : ℝ) :
    sampleCondCGF F (fun _ : Ω ↦ c) P lam c = centeredCGF F P lam := by
  rw [sampleCondCGF_def, condDistrib_const_cond_apply c hF,
    ← centeredCGF_map hF measurable_id.aestronglyMeasurable lam, Function.id_comp]

/-- Conditioning on a constant variable reduces `condCGF` to the unconditional `centeredCGF`. -/
@[simp]
theorem condCGF_const_cond [MeasurableSingletonClass γ] {F : Ω → ℝ}
    (c : γ) {P : Measure Ω} [IsProbabilityMeasure P] (hF : AEMeasurable F P) (lam : ℝ) :
    condCGF F (fun _ : Ω ↦ c) P lam = centeredCGF F P lam := by
  have hmap : P.map (fun _ : Ω ↦ c) = Measure.dirac c := by
    rw [Measure.map_const, measure_univ, one_smul]
  rw [condCGF_def, hmap, lintegral_dirac' _ measurable_sampleCondCGF,
    sampleCondCGF_const_cond c hF lam]

/-- **Expectation-infimum interchange** for `invFenchelConj` of `sampleCondCGF`. -/
theorem lintegral_invFenchelConj_sampleCondCGF_le {F : Ω → ℝ} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (η : γ → ℝ≥0∞) :
    ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF F U P lam u) (η u) ∂(P.map U) ≤
      invFenchelConj (condCGF F U P) (∫⁻ u, η u ∂(P.map U)) := by
  refine le_iInf₂ fun lam hlam ↦ ?_
  have hpt : ∀ u : γ, invFenchelConj (fun lam' ↦ sampleCondCGF F U P lam' u) (η u) ≤
      (η u + sampleCondCGF F U P lam u) * (ENNReal.ofReal lam)⁻¹ := fun u ↦ by
    simpa [div_eq_mul_inv] using
      invFenchelConj_le (ψ := fun lam' ↦ sampleCondCGF F U P lam' u) (η := η u) hlam
  have hne : (ENNReal.ofReal lam)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hlam).ne'
  calc ∫⁻ u, invFenchelConj (fun lam' ↦ sampleCondCGF F U P lam' u) (η u) ∂(P.map U)
      ≤ ∫⁻ u, (η u + sampleCondCGF F U P lam u) * (ENNReal.ofReal lam)⁻¹ ∂(P.map U) :=
        lintegral_mono hpt
    _ = (∫⁻ u, (η u + sampleCondCGF F U P lam u) ∂(P.map U)) * (ENNReal.ofReal lam)⁻¹ :=
        lintegral_mul_const' _ _ hne
    _ = ((∫⁻ u, η u ∂(P.map U)) + condCGF F U P lam) / ENNReal.ofReal lam := by
        rw [lintegral_add_right _ measurable_sampleCondCGF, condCGF_def, div_eq_mul_inv]

end CondCGF

section UnconditionedDecoupling

/-- **General Donsker–Varadhan variational decoupling inequality** for any two probability measures
`μ, ν` on an arbitrary measurable space `S` and any `g : S → ℝ` integrable under both `μ` and `ν`.
-/
theorem ofReal_integral_sub_le_invFenchelConj_klDiv {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : S → ℝ}
    (hμ : Integrable g μ) (hν : Integrable g ν) :
    ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤ invFenchelConj (centeredCGF g ν) (klDiv μ ν) := by
  refine le_iInf₂ fun lam hlam ↦ ?_
  have hlam_pos : 0 < ENNReal.ofReal lam := ENNReal.ofReal_pos.mpr hlam
  rw [ENNReal.le_div_iff_mul_le (.inl hlam_pos.ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' hlam.le, mul_comm (∫ x, g x ∂μ - ∫ x, g x ∂ν) lam]
  by_cases hexp : Integrable (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂ν))) ν
  · have hφ : Integrable (fun x ↦ lam * (g x - ∫ y, g y ∂ν)) μ :=
      (hμ.sub (integrable_const _)).const_mul lam
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hφ hexp
    have hmean : ∫ x, lam * (g x - ∫ y, g y ∂ν) ∂μ = lam * (∫ x, g x ∂μ - ∫ y, g y ∂ν) := by
      simp [integral_const_mul, integral_sub hμ (integrable_const _)]
    rw [hmean] at hdv
    calc ENNReal.ofReal (lam * (∫ x, g x ∂μ - ∫ y, g y ∂ν))
        ≤ ENNReal.ofReal ((lam * (∫ x, g x ∂μ - ∫ y, g y ∂ν) -
              Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂ν)) ∂ν)) +
            Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂ν)) ∂ν)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (lam * (∫ x, g x ∂μ - ∫ y, g y ∂ν) -
            Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂ν)) ∂ν)) + centeredCGF g ν lam := by
          rw [centeredCGF_eq_ofReal_log hexp]; exact ENNReal.ofReal_add_le
      _ ≤ klDiv μ ν + centeredCGF g ν lam := by gcongr
  · have haesm : AEStronglyMeasurable (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂ν))) ν :=
      ((hν.aemeasurable.sub_const _).const_mul lam).exp.aestronglyMeasurable
    have hnotfin : ¬ HasFiniteIntegral (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂ν))) ν :=
      fun hfin ↦ hexp ⟨haesm, hfin⟩
    have htop : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (g x - ∫ y, g y ∂ν))) ∂ν = ⊤ := by
      rw [HasFiniteIntegral, not_lt, top_le_iff] at hnotfin
      convert hnotfin using 1
      exact lintegral_congr fun x ↦ (Real.eNorm_of_nonneg (Real.exp_pos _).le).symm
    have hcgf_top : centeredCGF g ν lam = ⊤ := by
      rw [centeredCGF_def, htop, ENNReal.log_top, EReal.toENNReal_top]
    rw [hcgf_top, add_top]; exact le_top

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Unconditioned decoupling inequality (positive direction)** on arbitrary measurable spaces. -/
theorem unconditionedDecoupling_pos (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF_dec : Integrable (fun q : α × β ↦ f q.1 q.2) ((P.map X).prod (P.map Y))) :
    ENNReal.ofReal (∫ ω, f (X ω) (Y ω) ∂P - ∫ q, f q.1 q.2 ∂((P.map X).prod (P.map Y))) ≤
      invFenchelConj (centeredCGF (Function.uncurry f) ((P.map X).prod (P.map Y)))
        (mutualInfoRV X Y P) := by
  let μ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  let ν : Measure (α × β) := (P.map X).prod (P.map Y)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  have hμ_int : Integrable (Function.uncurry f) μ :=
    (integrable_map_measure hf.aestronglyMeasurable (hX.prodMk hY)).mpr hF
  have hint_eq : ∫ ω, f (X ω) (Y ω) ∂P = ∫ q, Function.uncurry f q ∂μ :=
    (integral_map (hX.prodMk hY) hf.aestronglyMeasurable).symm
  have hmi_eq : mutualInfoRV X Y P = klDiv μ ν := by
    rw [mutualInfoRV_def, mutualInfo_def]
    congr 1; exact Measure.fst_map_prodMk₀ hX hY ▸ Measure.snd_map_prodMk₀ hX hY ▸ rfl
  rw [hint_eq, hmi_eq]
  exact ofReal_integral_sub_le_invFenchelConj_klDiv hμ_int hF_dec

/-- **Unconditioned decoupling inequality (negative direction)** on arbitrary measurable spaces. -/
theorem unconditionedDecoupling_neg (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF_dec : Integrable (fun q : α × β ↦ f q.1 q.2) ((P.map X).prod (P.map Y))) :
    ENNReal.ofReal (∫ q, f q.1 q.2 ∂((P.map X).prod (P.map Y)) - ∫ ω, f (X ω) (Y ω) ∂P) ≤
      invFenchelConj
        (centeredCGF (Function.uncurry (fun x y ↦ -f x y)) ((P.map X).prod (P.map Y)))
        (mutualInfoRV X Y P) := by
  have hpos := unconditionedDecoupling_pos hX hY (f := fun x y ↦ -f x y) hf.neg hF.neg hF_dec.neg
  have hsub : ∫ ω, -f (X ω) (Y ω) ∂P - ∫ q, -f q.1 q.2 ∂((P.map X).prod (P.map Y)) =
      ∫ q, f q.1 q.2 ∂((P.map X).prod (P.map Y)) - ∫ ω, f (X ω) (Y ω) ∂P := by
    rw [integral_neg, integral_neg]; ring
  rwa [hsub] at hpos

/-- Guarded `.toReal` unconditioned decoupling inequality (positive direction). -/
theorem toReal_unconditionedDecoupling_pos (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF_dec : Integrable (fun q : α × β ↦ f q.1 q.2) ((P.map X).prod (P.map Y)))
    (hfin : invFenchelConj (centeredCGF (Function.uncurry f) ((P.map X).prod (P.map Y)))
      (mutualInfoRV X Y P) ≠ ∞) :
    ∫ ω, f (X ω) (Y ω) ∂P - ∫ q, f q.1 q.2 ∂((P.map X).prod (P.map Y)) ≤
      (invFenchelConj (centeredCGF (Function.uncurry f) ((P.map X).prod (P.map Y)))
        (mutualInfoRV X Y P)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (unconditionedDecoupling_pos hX hY hf hF hF_dec)

/-- Guarded `.toReal` unconditioned decoupling inequality (negative direction). -/
theorem toReal_unconditionedDecoupling_neg (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF_dec : Integrable (fun q : α × β ↦ f q.1 q.2) ((P.map X).prod (P.map Y)))
    (hfin : invFenchelConj
      (centeredCGF (Function.uncurry (fun x y ↦ -f x y)) ((P.map X).prod (P.map Y)))
      (mutualInfoRV X Y P) ≠ ∞) :
    ∫ q, f q.1 q.2 ∂((P.map X).prod (P.map Y)) - ∫ ω, f (X ω) (Y ω) ∂P ≤
      (invFenchelConj
        (centeredCGF (Function.uncurry (fun x y ↦ -f x y)) ((P.map X).prod (P.map Y)))
        (mutualInfoRV X Y P)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (unconditionedDecoupling_neg hX hY hf hF hF_dec)

end UnconditionedDecoupling

section ConditionalDecoupling

variable {Ω Ω' α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]

private lemma condDistrib_comp_three_ae {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ}
    {P' : Measure Ω'} [IsFiniteMeasure P']
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P')
    {f : α → β → γ → ℝ} (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2)) :
    ∀ᵐ u ∂(P'.map U'),
      condDistrib (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' u =
        (condDistrib (fun ω' ↦ (X' ω', Y' ω')) U' P' u).map (fun xy : α × β ↦ f xy.1 xy.2 u) := by
  let κ' : Kernel γ (α × β) := condDistrib (fun ω' ↦ (X' ω', Y' ω')) U' P'
  let g : γ × (α × β) → ℝ := fun p ↦ f p.2.1 p.2.2 p.1
  have hg : Measurable g :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  let η : Kernel γ ℝ := (Kernel.id ×ₖ κ').map g
  have hη_apply : ∀ u : γ, η u = (κ' u).map (fun xy : α × β ↦ f xy.1 xy.2 u) := fun u ↦ by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]; rfl
  have hF'_meas : AEMeasurable (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) P' :=
    hf.comp_aemeasurable (hX'.prodMk (hY'.prodMk hU'))
  have hcd : condDistrib (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' =ᵐ[P'.map U'] η := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hU' hF'_meas ?_
    ext s hs
    have hmap_pair : P'.map (fun ω' ↦ (U' ω', f (X' ω') (Y' ω') (U' ω'))) =
        ((P'.map U') ⊗ₘ κ').map (fun p : γ × (α × β) ↦ (p.1, g p)) := by
      rw [compProd_map_condDistrib hU' (hX'.prodMk hY'),
        AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hg).aemeasurable
          (hU'.prodMk (hX'.prodMk hY'))]; rfl
    rw [hmap_pair, Measure.map_apply (measurable_fst.prodMk hg) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_fst.prodMk hg)),
      Measure.compProd_apply hs]
    have hcomp_eq : ∀ u : γ,
        η u (Prod.mk u ⁻¹' s) = ∫⁻ xy : α × β, s.indicator 1 (u, g (u, xy)) ∂(κ' u) := fun u ↦ by
      have hfu : Measurable (fun xy : α × β ↦ f xy.1 xy.2 u) := hg.comp measurable_prodMk_left
      rw [hη_apply u, Measure.map_apply hfu (measurable_prodMk_left hs),
        ← lintegral_indicator_one ((measurable_prodMk_left hs).preimage hfu)]; rfl
    simp_rw [hcomp_eq]
    change ∫⁻ p, s.indicator 1 (p.1, g p) ∂((P'.map U') ⊗ₘ κ') = _
    exact Measure.lintegral_compProd
      ((measurable_indicator_const_iff 1).mpr (hs.preimage (measurable_fst.prodMk hg)))
  filter_upwards [hcd] with u hu; rw [hu, hη_apply u]

private lemma integrable_compProd_of_integrable_three {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) {f : α → β → γ → ℝ}
    (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω) (U ω)) P) :
    Integrable (fun p : γ × (α × β) ↦ f p.2.1 p.2.2 p.1)
      ((P.map U) ⊗ₘ condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
  let g : γ × (α × β) → ℝ := fun p ↦ f p.2.1 p.2.2 p.1
  have hg : Measurable g :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  rw [compProd_map_condDistrib hU (hX.prodMk hY)]
  exact (integrable_map_measure hg.aestronglyMeasurable (hU.prodMk (hX.prodMk hY))).mpr hF

private lemma integral_three_eq_integral_condDistrib {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) {f : α → β → γ → ℝ}
    (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω) (U ω)) P) :
    ∫ ω, f (X ω) (Y ω) (U ω) ∂P =
      ∫ u, (∫ xy : α × β, f xy.1 xy.2 u ∂(condDistrib (fun ω ↦ (X ω, Y ω)) U P u))
        ∂(P.map U) := by
  let g : γ × (α × β) → ℝ := fun p ↦ f p.2.1 p.2.2 p.1
  have hg : Measurable g :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  calc ∫ ω, f (X ω) (Y ω) (U ω) ∂P
      = ∫ p, g p ∂(P.map fun ω ↦ (U ω, (X ω, Y ω))) :=
        (integral_map (hU.prodMk (hX.prodMk hY)) hg.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map U) ⊗ₘ condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
        rw [compProd_map_condDistrib hU (hX.prodMk hY)]
    _ = ∫ u, (∫ xy : α × β, f xy.1 xy.2 u ∂(condDistrib (fun ω ↦ (X ω, Y ω)) U P u))
          ∂(P.map U) :=
        Measure.integral_compProd (integrable_compProd_of_integrable_three hX hY hU hf hF)

private lemma integrable_fiber_integral_condDistrib {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] {f : α → β → γ → ℝ}
    (hg : Measurable (fun p : γ × (α × β) ↦ f p.2.1 p.2.2 p.1))
    (h_norm : Integrable (fun u ↦ ∫ xy : α × β, ‖f xy.1 xy.2 u‖
      ∂(condDistrib (fun ω ↦ (X ω, Y ω)) U P u)) (P.map U)) :
    Integrable (fun u ↦ ∫ xy : α × β, f xy.1 xy.2 u
      ∂(condDistrib (fun ω ↦ (X ω, Y ω)) U P u)) (P.map U) :=
  Integrable.mono h_norm (hg.stronglyMeasurable.integral_kernel_prod_right).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using
        norm_integral_le_integral_norm (fun xy : α × β ↦ f xy.1 xy.2 u))

section MainTheorems

variable {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
  {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- **Three-variable conditional decoupling lemma (positive direction)**. -/
theorem conditionalDecoupling_three_pos (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → γ → ℝ} (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω) (U ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) P') :
    ENNReal.ofReal (∫ ω, f (X ω) (Y ω) (U ω) ∂P - ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P') ≤
        ∫⁻ u, invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ∧
      ∫⁻ u, invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ≤
        invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
          (condMutualInfoRV X Y U P) := by
  have hmapU : P'.map U' = P.map U := hdec.map_cond_eq hX hU hX' hU'
  have h2 :
      ∫⁻ u, invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ≤
        invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
          (condMutualInfoRV X Y U P) := by
    rw [← hmapU, condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU, ← hmapU]
    exact lintegral_invFenchelConj_sampleCondCGF_le (sampleCondMutualInfo X Y U P)
  refine ⟨?_, h2⟩
  let κ : Kernel γ (α × β) := condDistrib (fun ω ↦ (X ω, Y ω)) U P
  let κ' : Kernel γ (α × β) := condDistrib (fun ω' ↦ (X' ω', Y' ω')) U' P'
  let g : γ × (α × β) → ℝ := fun p ↦ f p.2.1 p.2.2 p.1
  have hg : Measurable g :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hκ_pair := (Measure.integrable_compProd_iff hg.aestronglyMeasurable).mp
    (integrable_compProd_of_integrable_three hX hY hU hf hF)
  have hκ'_pair := (Measure.integrable_compProd_iff hg.aestronglyMeasurable).mp
    (integrable_compProd_of_integrable_three hX' hY' hU' hf hF')
  have hcd_F' : ∀ᵐ u ∂(P.map U),
      condDistrib (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' u =
        (κ' u).map (fun xy : α × β ↦ f xy.1 xy.2 u) := by
    rw [← hmapU]; exact condDistrib_comp_three_ae hX' hY' hU' hf
  have hfiber_ae : ∀ᵐ u ∂(P.map U),
      ENNReal.ofReal
          ((∫ xy : α × β, f xy.1 xy.2 u ∂(κ u)) - ∫ xy : α × β, f xy.1 xy.2 u ∂(κ' u)) ≤
        invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) := by
    filter_upwards [hκ_pair.1, hmapU ▸ hκ'_pair.1, hcd_F',
      hdec.sampleCondMutualInfo_eq_klDiv_ae hX hY hU hX' hY' hU'] with u hu hu' hcd hu_kl
    have hcgf_eq :
        (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u) =
          centeredCGF (fun xy : α × β ↦ f xy.1 xy.2 u) (κ' u) := by
      funext lam
      have hmap_u : centeredCGF id ((κ' u).map (fun xy : α × β ↦ f xy.1 xy.2 u)) lam =
          centeredCGF (fun xy : α × β ↦ f xy.1 xy.2 u) (κ' u) lam :=
        (centeredCGF_map (hg.comp measurable_prodMk_left).aemeasurable
          measurable_id.aestronglyMeasurable lam).symm
      rw [sampleCondCGF_def, hcd, hmap_u]
    rw [hcgf_eq, hu_kl]; exact ofReal_integral_sub_le_invFenchelConj_klDiv hu hu'
  have hint_κ := integrable_fiber_integral_condDistrib hg hκ_pair.2
  have hint_κ' : Integrable (fun u ↦ ∫ xy : α × β, f xy.1 xy.2 u ∂(κ' u)) (P.map U) :=
    hmapU ▸ integrable_fiber_integral_condDistrib hg hκ'_pair.2
  let φ : γ → ℝ := fun u ↦
    (∫ xy : α × β, f xy.1 xy.2 u ∂(κ u)) - ∫ xy : α × β, f xy.1 xy.2 u ∂(κ' u)
  have hφ_int : Integrable φ (P.map U) := hint_κ.sub hint_κ'
  have hφ_integral : ∫ u, φ u ∂(P.map U) =
      ∫ ω, f (X ω) (Y ω) (U ω) ∂P - ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' := by
    rw [integral_sub hint_κ hint_κ',
      integral_three_eq_integral_condDistrib hX hY hU hf hF,
      integral_three_eq_integral_condDistrib hX' hY' hU' hf hF', hmapU]
  have hpos_int : Integrable (fun u ↦ max (φ u) 0) (P.map U) := hφ_int.pos_part
  have hof_max : (fun u ↦ ENNReal.ofReal (max (φ u) 0)) = fun u ↦ ENNReal.ofReal (φ u) :=
    funext fun u ↦ by rcases le_total (φ u) 0 with h | h <;> simp [h]
  have hofReal_le : ENNReal.ofReal (∫ u, φ u ∂(P.map U)) ≤
      ∫⁻ u, ENNReal.ofReal (φ u) ∂(P.map U) := by
    rw [← hof_max, ← ofReal_integral_eq_lintegral_ofReal hpos_int
      (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (integral_mono hφ_int hpos_int fun u ↦ le_max_left _ _)
  calc ENNReal.ofReal (∫ ω, f (X ω) (Y ω) (U ω) ∂P - ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P')
      = ENNReal.ofReal (∫ u, φ u ∂(P.map U)) := by rw [hφ_integral]
    _ ≤ ∫⁻ u, ENNReal.ofReal (φ u) ∂(P.map U) := hofReal_le
    _ ≤ ∫⁻ u, invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) := lintegral_mono_ae hfiber_ae

/-- **Three-variable conditional decoupling lemma (negative direction)**. -/
theorem conditionalDecoupling_three_neg (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → γ → ℝ} (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω) (U ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) P') :
    ENNReal.ofReal (∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' - ∫ ω, f (X ω) (Y ω) (U ω) ∂P) ≤
        ∫⁻ u, invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ∧
      ∫⁻ u, invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ≤
        invFenchelConj (condCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P')
          (condMutualInfoRV X Y U P) := by
  have hpos := conditionalDecoupling_three_pos hX hY hU hX' hY' hU' hdec
    (f := fun x y u ↦ -f x y u) hf.neg hF.neg hF'.neg
  have hsub : ∫ ω, -f (X ω) (Y ω) (U ω) ∂P - ∫ ω', -f (X' ω') (Y' ω') (U' ω') ∂P' =
      ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' - ∫ ω, f (X ω) (Y ω) (U ω) ∂P := by
    rw [integral_neg, integral_neg]; ring
  rwa [hsub] at hpos

/-- Guarded `.toReal` full chain of `conditionalDecoupling_three_pos`. -/
theorem toReal_conditionalDecoupling_three_pos (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → γ → ℝ} (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω) (U ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) P')
    (hfin : invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
      (condMutualInfoRV X Y U P) ≠ ∞) :
    ∫ ω, f (X ω) (Y ω) (U ω) ∂P - ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' ≤
        ∫ u, (invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ∧
      ∫ u, (invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ≤
        (invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
          (condMutualInfoRV X Y U P)).toReal := by
  obtain ⟨h1, h2⟩ := conditionalDecoupling_three_pos hX hY hU hX' hY' hU' hdec hf hF hF'
  have hfin_sample : ∫⁻ u, invFenchelConj
      (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
      (sampleCondMutualInfo X Y U P u) ∂(P.map U) ≠ ∞ := ne_top_of_le_ne_top hfin h2
  have hmeas : Measurable (fun u ↦ invFenchelConj
      (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
      (sampleCondMutualInfo X Y U P u)) :=
    measurable_invFenchelConj_sampleCondCGF measurable_sampleCondMutualInfo
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin_sample)]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin_sample).mp h1, ENNReal.toReal_mono hfin h2⟩

/-- Guarded `.toReal` full chain of `conditionalDecoupling_three_neg`. -/
theorem toReal_conditionalDecoupling_three_neg (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → γ → ℝ} (hf : Measurable (fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω) (U ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) P')
    (hfin : invFenchelConj (condCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P')
      (condMutualInfoRV X Y U P) ≠ ∞) :
    ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' - ∫ ω, f (X ω) (Y ω) (U ω) ∂P ≤
        ∫ u, (invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ∧
      ∫ u, (invFenchelConj
          (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ≤
        (invFenchelConj (condCGF (fun ω' ↦ -f (X' ω') (Y' ω') (U' ω')) U' P')
          (condMutualInfoRV X Y U P)).toReal := by
  have h := toReal_conditionalDecoupling_three_pos hX hY hU hX' hY' hU' hdec
    (f := fun x y u ↦ -f x y u) hf.neg hF.neg hF'.neg hfin
  have hsub : ∫ ω, -f (X ω) (Y ω) (U ω) ∂P - ∫ ω', -f (X' ω') (Y' ω') (U' ω') ∂P' =
      ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' - ∫ ω, f (X ω) (Y ω) (U ω) ∂P := by
    rw [integral_neg, integral_neg]; ring
  rwa [hsub] at h

/-- **Two-variable conditional decoupling lemma (positive direction, CD lemma)**. -/
theorem conditionalDecoupling_pos (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω')) P') :
    ENNReal.ofReal (∫ ω, f (X ω) (Y ω) ∂P - ∫ ω', f (X' ω') (Y' ω') ∂P') ≤
        ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ∧
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ≤
        invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P') (condMutualInfoRV X Y U P) :=
  conditionalDecoupling_three_pos hX hY hU hX' hY' hU' hdec (f := fun x y _ ↦ f x y)
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hF hF'

/-- **Two-variable conditional decoupling lemma (negative direction, CD lemma)**. -/
theorem conditionalDecoupling_neg (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω')) P') :
    ENNReal.ofReal (∫ ω', f (X' ω') (Y' ω') ∂P' - ∫ ω, f (X ω) (Y ω) ∂P) ≤
        ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ∧
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u) ∂(P.map U) ≤
        invFenchelConj (condCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P') (condMutualInfoRV X Y U P) :=
  conditionalDecoupling_three_neg hX hY hU hX' hY' hU' hdec (f := fun x y _ ↦ f x y)
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hF hF'

/-- Guarded `.toReal` full chain of `conditionalDecoupling_pos`. -/
theorem toReal_conditionalDecoupling_pos (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω')) P')
    (hfin : invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P')
      (condMutualInfoRV X Y U P) ≠ ∞) :
    ∫ ω, f (X ω) (Y ω) ∂P - ∫ ω', f (X' ω') (Y' ω') ∂P' ≤
        ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ∧
      ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ≤
        (invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω')) U' P')
          (condMutualInfoRV X Y U P)).toReal :=
  toReal_conditionalDecoupling_three_pos hX hY hU hX' hY' hU' hdec (f := fun x y _ ↦ f x y)
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hF hF' hfin

/-- Guarded `.toReal` full chain of `conditionalDecoupling_neg`. -/
theorem toReal_conditionalDecoupling_neg (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hU : AEMeasurable U P) (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hU' : AEMeasurable U' P') (hdec : IsCondDecoupled X Y U P X' Y' U' P')
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hF : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hF' : Integrable (fun ω' ↦ f (X' ω') (Y' ω')) P')
    (hfin : invFenchelConj (condCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P')
      (condMutualInfoRV X Y U P) ≠ ∞) :
    ∫ ω', f (X' ω') (Y' ω') ∂P' - ∫ ω, f (X ω) (Y ω) ∂P ≤
        ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ∧
      ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P' lam u)
          (sampleCondMutualInfo X Y U P u)).toReal ∂(P.map U) ≤
        (invFenchelConj (condCGF (fun ω' ↦ -f (X' ω') (Y' ω')) U' P')
          (condMutualInfoRV X Y U P)).toReal :=
  toReal_conditionalDecoupling_three_neg hX hY hU hX' hY' hU' hdec (f := fun x y _ ↦ f x y)
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hF hF' hfin

end MainTheorems

end ConditionalDecoupling

section Witnesses

private lemma integral_uniformBoolMeasure_bool (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBoolMeasure = (g true + g false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- **Explicit Rademacher CGF witness** on `uniformBoolMeasure`:
for `s(b) = if b then 1 else -1`,
`centeredCGF s uniformBoolMeasure lam = ENNReal.ofReal (Real.log (Real.cosh lam))`. -/
theorem centeredCGF_rademacher_uniformBoolMeasure (lam : ℝ) :
    centeredCGF (fun b : Bool ↦ if b then (1 : ℝ) else -1) uniformBoolMeasure lam =
      ENNReal.ofReal (Real.log (Real.cosh lam)) := by
  let s : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hs_mean : ∫ b, s b ∂uniformBoolMeasure = 0 := by
    rw [integral_uniformBoolMeasure_bool]; norm_num [s]
  rw [centeredCGF_eq_ofReal_log Integrable.of_finite]
  congr 1; rw [hs_mean]; simp_rw [sub_zero]; rw [integral_uniformBoolMeasure_bool, Real.cosh_eq]
  simp [mul_neg]

private lemma one_le_cosh_real (lam : ℝ) : 1 ≤ Real.cosh lam := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp lam, Real.add_one_le_exp (-lam)]

/-- **Explicit Rademacher inverse Fenchel conjugate bound**: for `0 ≤ r` and `η ≤ ENNReal.ofReal r`,
the inverse Fenchel conjugate of the Rademacher centered CGF is bounded by
`ENNReal.ofReal (Real.sqrt (2 * r))`. -/
theorem invFenchelConj_rademacher_uniformBoolMeasure_le_sqrt {η : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hη : η ≤ ENNReal.ofReal r) :
    invFenchelConj (centeredCGF (fun b : Bool ↦ if b then (1 : ℝ) else -1) uniformBoolMeasure)
        η ≤ ENNReal.ofReal (Real.sqrt (2 * r)) := by
  have hbound : invFenchelConj
      (centeredCGF (fun b : Bool ↦ if b then (1 : ℝ) else -1) uniformBoolMeasure) η ≤
      ENNReal.ofReal (Real.sqrt (2 * 1 * r)) := by
    refine invFenchelConj_le_of_le_mul_sq zero_le_one hr hη fun lam _ ↦ ?_
    rw [centeredCGF_rademacher_uniformBoolMeasure]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_mul, Real.log_le_iff_le_exp (Real.cosh_pos lam)]
    exact Real.cosh_le_exp_half_sq lam
  simpa [mul_one] using hbound

/-- **Exact Rademacher inverse Fenchel conjugate witness**: at `η = ENNReal.ofReal (Real.log 2)`,
`invFenchelConj (centeredCGF (fun b ↦ if b then 1 else -1) uniformBoolMeasure)
(ENNReal.ofReal (Real.log 2)) = 1`. -/
theorem invFenchelConj_rademacher_uniformBoolMeasure_log_two :
    invFenchelConj (centeredCGF (fun b : Bool ↦ if b then (1 : ℝ) else -1) uniformBoolMeasure)
        (ENNReal.ofReal (Real.log 2)) = 1 := by
  have hcgf : centeredCGF (fun b : Bool ↦ if b then (1 : ℝ) else -1) uniformBoolMeasure =
      fun lam ↦ ENNReal.ofReal (Real.log (Real.cosh lam)) :=
    funext centeredCGF_rademacher_uniformBoolMeasure
  rw [hcgf]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    let lam : ℝ := Real.log 2 / ε
    have hlam : 0 < lam := div_pos (Real.log_pos one_lt_two) hε_pos
    have hcosh_le : Real.log (Real.cosh lam) ≤ lam := by
      rw [Real.log_le_iff_le_exp (Real.cosh_pos lam), Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -lam ≤ lam by linarith)]
    have hval : (Real.log 2 + Real.log (Real.cosh lam)) / lam ≤ 1 + (ε : ℝ) := by
      rw [div_le_iff₀ hlam]
      have heq : (1 + (ε : ℝ)) * lam = lam + Real.log 2 := by
        dsimp only [lam]; field_simp [hε_pos.ne']
      linarith
    calc invFenchelConj (fun t ↦ ENNReal.ofReal (Real.log (Real.cosh t)))
          (ENNReal.ofReal (Real.log 2))
        ≤ (ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (Real.log (Real.cosh lam))) /
            ENNReal.ofReal lam := invFenchelConj_le hlam
      _ = ENNReal.ofReal ((Real.log 2 + Real.log (Real.cosh lam)) / lam) := by
          rw [← ENNReal.ofReal_add (Real.log_nonneg one_le_two)
              (Real.log_nonneg (one_le_cosh_real lam)), ENNReal.ofReal_div_of_pos hlam]
      _ ≤ ENNReal.ofReal (1 + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hval
      _ = 1 + ε := by
          rw [ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg ε), ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]
  · refine le_iInf₂ fun lam hlam ↦ ?_
    have hcosh_gt : Real.exp lam / 2 < Real.cosh lam := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-lam)]
    have hlog_ge : lam - Real.log 2 ≤ Real.log (Real.cosh lam) := by
      calc lam - Real.log 2 = Real.log (Real.exp lam) - Real.log 2 := by rw [Real.log_exp]
        _ = Real.log (Real.exp lam / 2) := (Real.log_div (Real.exp_pos lam).ne' two_ne_zero).symm
        _ ≤ Real.log (Real.cosh lam) := Real.log_le_log (by positivity) hcosh_gt.le
    rw [← ENNReal.ofReal_add (Real.log_nonneg one_le_two) (Real.log_nonneg (one_le_cosh_real lam)),
      ← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hlam, one_mul]; linarith

private lemma boolPair_singleton (p : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton,
    show (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ * 2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp,
    show (2⁻¹ * 2⁻¹ : ℝ≥0) = 4⁻¹ by norm_num, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private lemma boolTriple_singleton (t : Bool × Bool × Bool) :
    (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) {t} = (8 : ℝ≥0∞)⁻¹ := by
  rcases t with ⟨a, b, c⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    boolPair_singleton,
    show (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ = ((2⁻¹ * 4⁻¹ : ℝ≥0) : ℝ≥0∞) by simp,
    show (2⁻¹ * 4⁻¹ : ℝ≥0) = 8⁻¹ by norm_num, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private lemma inv_eight_mul_four : (8 : ℝ≥0∞)⁻¹ * 4 = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (8 : ℝ≥0∞)⁻¹ * 4 = ((8⁻¹ * 4 : ℝ≥0) : ℝ≥0∞) by simp,
    show (8⁻¹ * 4 : ℝ≥0) = 2⁻¹ by norm_num, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private lemma inv_eight_mul_two : (8 : ℝ≥0∞)⁻¹ * 2 = (4 : ℝ≥0∞)⁻¹ := by
  rw [show (8 : ℝ≥0∞)⁻¹ * 2 = ((8⁻¹ * 2 : ℝ≥0) : ℝ≥0∞) by simp,
    show (8⁻¹ * 2 : ℝ≥0) = 4⁻¹ by norm_num, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private lemma lintegral_boolPair (h : Bool × Bool → ℝ≥0∞) :
    ∫⁻ p, h p ∂(uniformBoolMeasure.prod uniformBoolMeasure) =
      (h (true, true) + h (true, false) + h (false, true) + h (false, false)) * (4 : ℝ≥0∞)⁻¹ := by
  rw [lintegral_fintype]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolPair_singleton]
  ring

private lemma lintegral_boolTriple (h : Bool × Bool × Bool → ℝ≥0∞) :
    ∫⁻ t, h t ∂(uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) =
      (h (true, true, true) + h (true, true, false) + h (true, false, true) +
        h (true, false, false) + h (false, true, true) + h (false, true, false) +
        h (false, false, true) + h (false, false, false)) * (8 : ℝ≥0∞)⁻¹ := by
  rw [lintegral_fintype]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolTriple_singleton]
  ring

private lemma integral_boolTriple (h : Bool × Bool × Bool → ℝ) :
    ∫ t, h t ∂(uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) =
      (h (true, true, true) + h (true, true, false) + h (true, false, true) +
        h (true, false, false) + h (false, true, true) + h (false, true, false) +
        h (false, false, true) + h (false, false, false)) / 8 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real, boolTriple_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma map_fst_xor_uniformBool_cd :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, u⟩ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) ⁻¹' {(a, u)} = {(a, xor a u)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> cases a <;> cases u <;> simp
  rw [hpre, boolPair_singleton, boolPair_singleton]

private lemma isCondDecoupled_boolTriple (X Y U : Bool × Bool → Bool)
    (hXU : (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p ↦ (X p, U p)) =
      uniformBoolMeasure.prod uniformBoolMeasure)
    (hYU : (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p ↦ (Y p, U p)) =
      uniformBoolMeasure.prod uniformBoolMeasure) :
    IsCondDecoupled X Y U (uniformBoolMeasure.prod uniformBoolMeasure)
      (fun t : Bool × Bool × Bool ↦ t.1) (fun t : Bool × Bool × Bool ↦ t.2.1)
      (fun t : Bool × Bool × Bool ↦ t.2.2)
      (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  let P' := uniformBoolMeasure.prod P
  let X' : Bool × Bool × Bool → Bool := fun t ↦ t.1
  let Y' : Bool × Bool × Bool → Bool := fun t ↦ t.2.1
  let U' : Bool × Bool × Bool → Bool := fun t ↦ t.2.2
  have hP'_XU : P'.map (fun t ↦ (X' t, U' t)) = P := by
    rw [show (fun t : Bool × Bool × Bool ↦ (X' t, U' t)) = Prod.map id Prod.snd from rfl,
      ← Measure.map_prod_map uniformBoolMeasure P measurable_id measurable_snd,
      Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]
  have hP'_YU : P'.map (fun t ↦ (Y' t, U' t)) = P := by
    rw [show (fun t : Bool × Bool × Bool ↦ (Y' t, U' t)) = Prod.snd from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hP'_U : P'.map U' = uniformBoolMeasure := by
    rw [show U' = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hP'_UX : P'.map (fun t ↦ (U' t, X' t)) = P := by
    rw [show (fun t ↦ (U' t, X' t)) = Prod.swap ∘ (fun t ↦ (X' t, U' t)) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hP'_XU, Measure.prod_swap]
  have hP'_UY : P'.map (fun t ↦ (U' t, Y' t)) = P := by
    rw [show (fun t ↦ (U' t, Y' t)) = Prod.swap ∘ (fun t ↦ (Y' t, U' t)) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hP'_YU, Measure.prod_swap]
  have hcdX' : condDistrib X' U' P' =ᵐ[P'.map U'] Kernel.const Bool uniformBoolMeasure :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.snd.aemeasurable
      measurable_fst.aemeasurable (by rw [hP'_U, hP'_UX, Measure.compProd_const])
  have hcdY' : condDistrib Y' U' P' =ᵐ[P'.map U'] Kernel.const Bool uniformBoolMeasure :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.snd.aemeasurable
      measurable_snd.fst.aemeasurable (by rw [hP'_U, hP'_UY, Measure.compProd_const])
  have hP'_triple : P'.map (fun t ↦ (U' t, (X' t, Y' t))) = P' := by
    refine Measure.ext_of_singleton fun ⟨u, x, y⟩ ↦ ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hpre : (fun t : Bool × Bool × Bool ↦ (U' t, (X' t, Y' t))) ⁻¹' {(u, (x, y))} =
        {(x, (y, u))} := by ext ⟨a, b, c⟩; simp [X', Y', U', Prod.ext_iff, and_comm, and_assoc]
    rw [hpre, boolTriple_singleton, boolTriple_singleton]
  have hprod : condDistrib X' U' P' ×ₖ condDistrib Y' U' P' =ᵐ[P'.map U']
      Kernel.const Bool uniformBoolMeasure ×ₖ Kernel.const Bool uniformBoolMeasure := by
    filter_upwards [hcdX', hcdY'] with u hu₁ hu₂
    rw [Kernel.prod_apply, Kernel.prod_apply, hu₁, hu₂]
  rw [isCondDecoupled_def]
  refine ⟨hP'_XU.trans hXU.symm, hP'_YU.trans hYU.symm, ?_⟩
  rw [Measure.compProd_congr hprod, Kernel.prod_const, Measure.compProd_const, hP'_U, hP'_triple]

private lemma condCGF_boolTriple_rademacher {φ : Bool × Bool × Bool → ℝ}
    (hmap_sum : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ t : Bool × Bool × Bool, s.indicator 1 (φ t)
        ∂(uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) =
      ∫⁻ b : Bool, s.indicator 1 (if b then (1 : ℝ) else -1) ∂uniformBoolMeasure)
    (hprod_sum : ∀ s : Set (Bool × ℝ), MeasurableSet s →
      ∫⁻ t : Bool × Bool × Bool, s.indicator 1 (t.2.2, φ t)
        ∂(uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) =
      ∫⁻ p : Bool × Bool, s.indicator 1 (p.1, if p.2 then (1 : ℝ) else -1)
        ∂(uniformBoolMeasure.prod uniformBoolMeasure)) (lam : ℝ) :
    condCGF φ (fun t : Bool × Bool × Bool ↦ t.2.2)
        (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) lam =
      ENNReal.ofReal (Real.log (Real.cosh lam)) := by
  let P' := uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)
  let U' : Bool × Bool × Bool → Bool := fun t ↦ t.2.2
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmapU' : P'.map U' = uniformBoolMeasure := by
    rw [show U' = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hmapφ : P'.map φ = uniformBoolMeasure.map rad := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs,
      ← lintegral_indicator_one (hs.preimage Measurable.of_discrete),
      ← lintegral_indicator_one (hs.preimage Measurable.of_discrete)]
    exact hmap_sum s hs
  have hprod_law : P'.map (fun t ↦ (U' t, φ t)) = (P'.map U').prod (P'.map φ) := by
    rw [hmapU', hmapφ]
    have hpm : uniformBoolMeasure.prod (uniformBoolMeasure.map rad) =
        (uniformBoolMeasure.prod uniformBoolMeasure).map (Prod.map id rad) := by
      rw [← Measure.map_prod_map uniformBoolMeasure uniformBoolMeasure measurable_id
        Measurable.of_discrete, Measure.map_id]
    rw [hpm]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_snd.snd.prodMk Measurable.of_discrete) hs,
      Measure.map_apply (measurable_id.prodMap Measurable.of_discrete) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_snd.snd.prodMk Measurable.of_discrete)),
      ← lintegral_indicator_one (hs.preimage (measurable_id.prodMap Measurable.of_discrete))]
    exact hprod_sum s hs
  have hcd : condDistrib φ U' P' =ᵐ[P'.map U'] Kernel.const Bool (P'.map φ) :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.snd.aemeasurable
      Measurable.of_discrete.aemeasurable (by rw [hprod_law, Measure.compProd_const])
  have hae : ∀ᵐ u ∂(P'.map U'),
      sampleCondCGF φ U' P' lam u = ENNReal.ofReal (Real.log (Real.cosh lam)) := by
    filter_upwards [hcd] with u hu
    rw [sampleCondCGF_def, hu, Kernel.const_apply, hmapφ,
      ← centeredCGF_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable,
      Function.id_comp, centeredCGF_rademacher_uniformBoolMeasure]
  rw [condCGF_def, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

private lemma condCGF_eq_boolTriple_eq_rademacher (lam : ℝ) :
    condCGF (fun t : Bool × Bool × Bool ↦ if t.1 = t.2.1 then (1 : ℝ) else -1)
        (fun t : Bool × Bool × Bool ↦ t.2.2)
        (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) lam =
      ENNReal.ofReal (Real.log (Real.cosh lam)) := by
  refine condCGF_boolTriple_rademacher (fun s _ ↦ ?_) (fun s _ ↦ ?_) lam
  · rw [lintegral_boolTriple, lintegral_fintype, Fintype.sum_bool]
    simp only [uniformBoolMeasure_singleton]
    have hring : (s.indicator 1 (1 : ℝ) + s.indicator 1 1 + s.indicator 1 (-1 : ℝ) +
        s.indicator 1 (-1 : ℝ) + s.indicator 1 (-1 : ℝ) + s.indicator 1 (-1 : ℝ) +
        s.indicator 1 1 + s.indicator 1 1) * (8 : ℝ≥0∞)⁻¹ =
        s.indicator 1 (1 : ℝ) * ((8 : ℝ≥0∞)⁻¹ * 4) +
          s.indicator 1 (-1 : ℝ) * ((8 : ℝ≥0∞)⁻¹ * 4) := by ring
    simp [hring.trans (by rw [inv_eight_mul_four])]
  · rw [lintegral_boolTriple, lintegral_boolPair]
    have hring : (s.indicator 1 (true, (1 : ℝ)) + s.indicator 1 (false, (1 : ℝ)) +
        s.indicator 1 (true, (-1 : ℝ)) + s.indicator 1 (false, (-1 : ℝ)) +
        s.indicator 1 (true, (-1 : ℝ)) + s.indicator 1 (false, (-1 : ℝ)) +
        s.indicator 1 (true, (1 : ℝ)) + s.indicator 1 (false, (1 : ℝ))) * (8 : ℝ≥0∞)⁻¹ =
        (s.indicator 1 (true, (1 : ℝ)) + s.indicator 1 (true, (-1 : ℝ)) +
        s.indicator 1 (false, (1 : ℝ)) + s.indicator 1 (false, (-1 : ℝ))) *
          ((8 : ℝ≥0∞)⁻¹ * 2) := by ring
    simp [hring.trans (by rw [inv_eight_mul_two])]

/-- **Concrete XOR parity conditional decoupling witness**:
comparing `(X, Y, xor X Y)` under two independent fair coins against three independent fair coins
`(X', Y', U')` on `Bool × Bool × Bool` via `conditionalDecoupling_three_pos` yields a strictly
positive expectation gap `1 > 0` for `f(x, y, u) = if xor x y = u then 1 else -1`, exact finite
decoupling bound `1`, and strictly positive finite bound `1` for
`g(x, y) = if x = y then 1 else -1`. -/
theorem exists_conditionalDecoupling_xor_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (P' : Measure (Bool × Bool × Bool)) (_hP' : IsProbabilityMeasure P')
      (X Y U : Bool × Bool → Bool) (X' Y' U' : Bool × Bool × Bool → Bool)
      (f : Bool → Bool → Bool → ℝ) (g : Bool → Bool → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable U ∧
        Measurable X' ∧ Measurable Y' ∧ Measurable U' ∧
        Measurable (fun p : Bool × Bool × Bool ↦ f p.1 p.2.1 p.2.2) ∧
        Measurable (Function.uncurry g) ∧
        IsCondDecoupled X Y U P X' Y' U' P' ∧
        0 < ∫ ω, f (X ω) (Y ω) (U ω) ∂P - ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P' ∧
        ENNReal.ofReal (∫ ω, f (X ω) (Y ω) (U ω) ∂P - ∫ ω', f (X' ω') (Y' ω') (U' ω') ∂P') ≤
          invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
            (condMutualInfoRV X Y U P) ∧
        0 < invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
            (condMutualInfoRV X Y U P) ∧
        invFenchelConj (condCGF (fun ω' ↦ f (X' ω') (Y' ω') (U' ω')) U' P')
            (condMutualInfoRV X Y U P) ≠ ∞ ∧
        0 < invFenchelConj (condCGF (fun ω' ↦ g (X' ω') (Y' ω')) U' P')
            (condMutualInfoRV X Y U P) ∧
        invFenchelConj (condCGF (fun ω' ↦ g (X' ω') (Y' ω')) U' P')
            (condMutualInfoRV X Y U P) ≠ ∞ := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  let P' := uniformBoolMeasure.prod P
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let U : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let X' : Bool × Bool × Bool → Bool := fun t ↦ t.1
  let Y' : Bool × Bool × Bool → Bool := fun t ↦ t.2.1
  let U' : Bool × Bool × Bool → Bool := fun t ↦ t.2.2
  let f : Bool → Bool → Bool → ℝ := fun x y u ↦ if xor x y = u then 1 else -1
  let g : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else -1
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hP_YU : P.map (fun p ↦ (Y p, U p)) = P := by
    have hcomp : (fun p : Bool × Bool ↦ (Y p, U p)) =
        (fun p : Bool × Bool ↦ (X p, U p)) ∘ Prod.swap := by
      funext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Y, U]
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_swap,
      Measure.prod_swap, map_fst_xor_uniformBool_cd]
  have hdec := isCondDecoupled_boolTriple X Y U map_fst_xor_uniformBool_cd hP_YU
  let F : Bool × Bool → ℝ := fun ω ↦ f (X ω) (Y ω) (U ω)
  let F' : Bool × Bool × Bool → ℝ := fun ω' ↦ f (X' ω') (Y' ω') (U' ω')
  let G' : Bool × Bool × Bool → ℝ := fun ω' ↦ g (X' ω') (Y' ω')
  have hEF : ∫ ω, F ω ∂P = 1 := by
    have hF_val : ∀ ω, F ω = 1 := fun ⟨a, b⟩ ↦ by simp [F, f, X, Y, U]
    simp [hF_val]
  have hEF' : ∫ ω', F' ω' ∂P' = 0 := by
    rw [show P' = uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure) from rfl,
      integral_boolTriple]
    norm_num [F', f, X', Y', U']
  have hcgf_F' : ∀ lam : ℝ, condCGF F' U' P' lam = ENNReal.ofReal (Real.log (Real.cosh lam)) := by
    refine condCGF_boolTriple_rademacher (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    · rw [lintegral_boolTriple, lintegral_fintype, Fintype.sum_bool]
      simp only [uniformBoolMeasure_singleton]
      have hring : (s.indicator 1 (-1 : ℝ) + s.indicator 1 1 + s.indicator 1 1 +
          s.indicator 1 (-1 : ℝ) + s.indicator 1 1 + s.indicator 1 (-1 : ℝ) +
          s.indicator 1 (-1 : ℝ) + s.indicator 1 1) * (8 : ℝ≥0∞)⁻¹ =
          s.indicator 1 (1 : ℝ) * ((8 : ℝ≥0∞)⁻¹ * 4) +
            s.indicator 1 (-1 : ℝ) * ((8 : ℝ≥0∞)⁻¹ * 4) := by ring
      simpa [F', f, X', Y', U'] using hring.trans (by rw [inv_eight_mul_four])
    · rw [lintegral_boolTriple, lintegral_boolPair]
      have hring : (s.indicator 1 (true, (-1 : ℝ)) + s.indicator 1 (false, (1 : ℝ)) +
          s.indicator 1 (true, (1 : ℝ)) + s.indicator 1 (false, (-1 : ℝ)) +
          s.indicator 1 (true, (1 : ℝ)) + s.indicator 1 (false, (-1 : ℝ)) +
          s.indicator 1 (true, (-1 : ℝ)) + s.indicator 1 (false, (1 : ℝ))) * (8 : ℝ≥0∞)⁻¹ =
          (s.indicator 1 (true, (1 : ℝ)) + s.indicator 1 (true, (-1 : ℝ)) +
          s.indicator 1 (false, (1 : ℝ)) + s.indicator 1 (false, (-1 : ℝ))) *
            ((8 : ℝ≥0∞)⁻¹ * 2) := by ring
      simpa [F', f, X', Y', U'] using hring.trans (by rw [inv_eight_mul_two])
  have hval_F' : invFenchelConj (condCGF F' U' P') (condMutualInfoRV X Y U P) = 1 := by
    have hfun : condCGF F' U' P' = centeredCGF rad uniformBoolMeasure := by
      funext lam; rw [hcgf_F', centeredCGF_rademacher_uniformBoolMeasure]
    rw [hfun, condMutualInfoRV_xor_bool]; exact invFenchelConj_rademacher_uniformBoolMeasure_log_two
  have hval_G' : invFenchelConj (condCGF G' U' P') (condMutualInfoRV X Y U P) = 1 := by
    have hfun : condCGF G' U' P' = centeredCGF rad uniformBoolMeasure := by
      funext lam
      rw [show G' = fun t : Bool × Bool × Bool ↦ if t.1 = t.2.1 then (1 : ℝ) else -1 from rfl,
        condCGF_eq_boolTriple_eq_rademacher, centeredCGF_rademacher_uniformBoolMeasure]
    rw [hfun, condMutualInfoRV_xor_bool]; exact invFenchelConj_rademacher_uniformBoolMeasure_log_two
  have hcd_three := conditionalDecoupling_three_pos measurable_fst.aemeasurable
    measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
    hdec (f := f) Measurable.of_discrete Integrable.of_finite Integrable.of_finite
  refine ⟨P, inferInstance, P', inferInstance, X, Y, U, X', Y', U', f, g,
    measurable_fst, measurable_snd, Measurable.of_discrete, measurable_fst,
    measurable_fst.comp measurable_snd, measurable_snd.comp measurable_snd,
    Measurable.of_discrete, Measurable.of_discrete, hdec, ?_, hcd_three.1.trans hcd_three.2,
    ?_, ?_, ?_, ?_⟩
  · change 0 < ∫ ω, F ω ∂P - ∫ ω', F' ω' ∂P'; rw [hEF, hEF', sub_zero]; exact zero_lt_one
  · change 0 < invFenchelConj (condCGF F' U' P') (condMutualInfoRV X Y U P)
    rw [hval_F']; exact zero_lt_one
  · change invFenchelConj (condCGF F' U' P') (condMutualInfoRV X Y U P) ≠ ∞
    rw [hval_F']; exact ENNReal.one_ne_top
  · change 0 < invFenchelConj (condCGF G' U' P') (condMutualInfoRV X Y U P)
    rw [hval_G']; exact zero_lt_one
  · change invFenchelConj (condCGF G' U' P') (condMutualInfoRV X Y U P) ≠ ∞
    rw [hval_G']; exact ENNReal.one_ne_top

/-- **Concrete two-variable conditional decoupling witness**: comparing `(X, X, U)` under two fair
coins against `(X', Y', U')` under three independent fair coins via `conditionalDecoupling_pos` and
`conditionalDecoupling_neg` gives a strictly positive gap `1 > 0` for
`g(x, y) = if x = y then 1 else -1` and exact finite conditional decoupling bounds `1`. -/
theorem exists_conditionalDecoupling_two_var_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (P' : Measure (Bool × Bool × Bool)) (_hP' : IsProbabilityMeasure P')
      (X Y U : Bool × Bool → Bool) (X' Y' U' : Bool × Bool × Bool → Bool)
      (g : Bool → Bool → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable U ∧
        Measurable X' ∧ Measurable Y' ∧ Measurable U' ∧
        Measurable (Function.uncurry g) ∧
        IsCondDecoupled X Y U P X' Y' U' P' ∧
        0 < ∫ ω, g (X ω) (Y ω) ∂P - ∫ ω', g (X' ω') (Y' ω') ∂P' ∧
        ENNReal.ofReal (∫ ω, g (X ω) (Y ω) ∂P - ∫ ω', g (X' ω') (Y' ω') ∂P') ≤
          invFenchelConj (condCGF (fun ω' ↦ g (X' ω') (Y' ω')) U' P')
            (condMutualInfoRV X Y U P) ∧
        ENNReal.ofReal (∫ ω', g (X' ω') (Y' ω') ∂P' - ∫ ω, g (X ω) (Y ω) ∂P) ≤
          invFenchelConj (condCGF (fun ω' ↦ -g (X' ω') (Y' ω')) U' P')
            (condMutualInfoRV X Y U P) ∧
        0 < invFenchelConj (condCGF (fun ω' ↦ g (X' ω') (Y' ω')) U' P')
            (condMutualInfoRV X Y U P) ∧
        invFenchelConj (condCGF (fun ω' ↦ g (X' ω') (Y' ω')) U' P')
            (condMutualInfoRV X Y U P) ≠ ∞ := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  let P' := uniformBoolMeasure.prod P
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.fst
  let U : Bool × Bool → Bool := Prod.snd
  let X' : Bool × Bool × Bool → Bool := fun t ↦ t.1
  let Y' : Bool × Bool × Bool → Bool := fun t ↦ t.2.1
  let U' : Bool × Bool × Bool → Bool := fun t ↦ t.2.2
  let g : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else -1
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hdec := isCondDecoupled_boolTriple X Y U Measure.map_id Measure.map_id
  have hcmi : condMutualInfoRV X Y U P = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · simpa [Fintype.card_bool] using condMutualInfoRV_le_log_card X Y U P
    · have hdiag : mutualInfoRV X Y P = ENNReal.ofReal (Real.log 2) := by
        have hmap : P.map (fun p : Bool × Bool ↦ (p.1, p.1)) = diagonalBoolMeasure := by
          rw [diagonalBoolMeasure_def, show (fun p : Bool × Bool ↦ (p.1, p.1)) =
              (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
            ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
            measure_univ, one_smul]
        rw [mutualInfoRV_def, show (fun p : Bool × Bool ↦ (X p, Y p)) = fun p ↦ (p.1, p.1)
            from rfl, hmap, mutualInfo_diagonalBoolMeasure]
      have hdpi := mutualInfoRV_comp_le (P := P) (X := X) (Y := fun ω ↦ (U ω, Y ω))
        measurable_fst.aemeasurable (measurable_snd.prodMk measurable_fst).aemeasurable
        measurable_id measurable_snd
      have hchain := mutualInfoRV_prod_right_eq_add_condMutualInfoRV (P := P) (X := X)
        (Y := Y) (U := U) measurable_fst.aemeasurable measurable_fst.aemeasurable
        measurable_snd.aemeasurable
      have hIU : mutualInfoRV X U P = 0 :=
        (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
          measurable_snd.aemeasurable).mpr (indepFun_prod measurable_id measurable_id)
      rw [show id ∘ X = X from rfl, show Prod.snd ∘ (fun ω : Bool × Bool ↦ (U ω, Y ω)) = Y
          from rfl, hdiag, hchain, hIU, zero_add] at hdpi
      exact hdpi
  let G' : Bool × Bool × Bool → ℝ := fun ω' ↦ g (X' ω') (Y' ω')
  have hval_G' : invFenchelConj (condCGF G' U' P') (condMutualInfoRV X Y U P) = 1 := by
    have hfun : condCGF G' U' P' = centeredCGF rad uniformBoolMeasure := by
      funext lam
      rw [show G' = fun t : Bool × Bool × Bool ↦ if t.1 = t.2.1 then (1 : ℝ) else -1 from rfl,
        condCGF_eq_boolTriple_eq_rademacher, centeredCGF_rademacher_uniformBoolMeasure]
    rw [hfun, hcmi]; exact invFenchelConj_rademacher_uniformBoolMeasure_log_two
  have hEG : ∫ ω, g (X ω) (Y ω) ∂P = 1 := by
    have hval : ∀ ω, g (X ω) (Y ω) = 1 := fun ⟨a, b⟩ ↦ by simp [g, X, Y]
    simp [hval]
  have hcd_pos := conditionalDecoupling_pos measurable_fst.aemeasurable
    measurable_fst.aemeasurable measurable_snd.aemeasurable
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
    hdec (f := g) Measurable.of_discrete Integrable.of_finite Integrable.of_finite
  have hcd_neg := conditionalDecoupling_neg measurable_fst.aemeasurable
    measurable_fst.aemeasurable measurable_snd.aemeasurable
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
    hdec (f := g) Measurable.of_discrete Integrable.of_finite Integrable.of_finite
  refine ⟨P, inferInstance, P', inferInstance, X, Y, U, X', Y', U', g,
    measurable_fst, measurable_fst, measurable_snd, measurable_fst,
    measurable_fst.comp measurable_snd, measurable_snd.comp measurable_snd,
    Measurable.of_discrete, hdec, ?_, hcd_pos.1.trans hcd_pos.2,
    hcd_neg.1.trans hcd_neg.2, ?_, ?_⟩
  · have hEG' : ∫ ω', G' ω' ∂P' = 0 := by
      rw [show P' = uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure) from rfl,
        integral_boolTriple]
      norm_num [G', g, X', Y']
    change 0 < ∫ ω, g (X ω) (Y ω) ∂P - ∫ ω', G' ω' ∂P'
    rw [hEG, hEG', sub_zero]; exact zero_lt_one
  · change 0 < invFenchelConj (condCGF G' U' P') (condMutualInfoRV X Y U P)
    rw [hval_G']; exact zero_lt_one
  · change invFenchelConj (condCGF G' U' P') (condMutualInfoRV X Y U P) ≠ ∞
    rw [hval_G']; exact ENNReal.one_ne_top

end Witnesses

end InformationTheory
