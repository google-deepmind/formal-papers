module

public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Airy Function Boundedness, Improper Integral, and Bilateral Laplace Transform

This module establishes global real-axis boundedness and integral identities for `Real.airyAi`:

1. **Global uniform boundedness and negative-half-line Lyapunov bound**: the energy functional
   $E(s) = \mathrm{Ai}(-s)^2 + \mathrm{Ai}'(-s)^2 / s$ is antitone on $[1, \infty)$, yielding
   uniform boundedness $|\mathrm{Ai}(x)| \le C$ on $\mathbb{R}$ and
   $|\mathrm{Ai}'(-s)| / \sqrt{s} \le C$ on $[1, \infty)$.
2. **Improper full-line integral**:
   $\lim_{(R_1, R_2) \to (\infty, \infty)} \int_{-R_1}^{R_2} \mathrm{Ai}(x)\,\mathrm{d}x = 1$,
   proved via Gaussian Abel regularization and comparison with the complex contour representation
   of $\mathrm{Ai}$, together with uniform boundedness of arbitrary interval integrals
   $|\int_a^b \mathrm{Ai}(x)\,\mathrm{d}x| \le M$.
3. **Bilateral Laplace transform**:
   $\int_{-\infty}^{\infty} e^{s x} \mathrm{Ai}(x)\,\mathrm{d}x = e^{s^3 / 3}$ for all $s > 0$,
   proved by differentiating under the integral sign and integrating by parts to obtain
   $G'(s) = s^2 G(s)$ with $G(0^+) = 1$.

## Main declarations

* `Real.airyAiNegLyapunov`, `Real.antitoneOn_airyAiNegLyapunov`, `Real.abs_airyAi_le_of_nonpos`,
  `Real.exists_abs_airyAi_le`, `Real.exists_abs_deriv_airyAi_div_sqrt_le`: Lyapunov decay and
  global uniform boundedness of `Real.airyAi`.
* `Real.tendsto_intervalIntegral_airyAi_Iic`, `Real.exists_abs_intervalIntegral_airyAi_le`,
  `Real.tendsto_intervalIntegral_airyAi`, `Real.tendsto_symm_intervalIntegral_airyAi`: improper
  convergence and full-line integral `1` of `Real.airyAi`.
* `Real.integrable_exp_mul_airyAi_of_pos`, `Real.integral_exp_mul_airyAi_of_pos`: bilateral
  Laplace transform of `Real.airyAi`.

## References

* Sergey A. Ponomarenko, Morteza Hajati, *Wigner picture of partially coherent accelerating
  beams*, arXiv:2601.11416 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### 1. Negative-Half-Line Lyapunov Functional and Global Boundedness -/

private lemma differentiable_deriv_airyAi' : Differentiable ℝ (deriv airyAi) := by
  simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

/-- Lyapunov energy functional `E(s) = Ai(-s)^2 + Ai'(-s)^2 / s` on the negative half-line. -/
def airyAiNegLyapunov (s : ℝ) : ℝ :=
  airyAi (-s) ^ 2 + deriv airyAi (-s) ^ 2 / s

/-- Definitional unfolding of `Real.airyAiNegLyapunov`. -/
theorem airyAiNegLyapunov_def (s : ℝ) :
    airyAiNegLyapunov s = airyAi (-s) ^ 2 + deriv airyAi (-s) ^ 2 / s := by rfl

private lemma hasDerivAt_airyAiNegLyapunov {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt airyAiNegLyapunov (-(deriv airyAi (-s) ^ 2 / s ^ 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ airyAi (-t)) (-deriv airyAi (-s)) s :=
    ((differentiable_airyAi (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ deriv airyAi (-t)) (s * airyAi (-s)) s := by
    have hd := (differentiable_deriv_airyAi' (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    rw [deriv_deriv_airyAi (-s)] at hd
    exact hd.congr_deriv (by simp [mul_comm])
  have hsq1 := h1.fun_pow 2
  have hsq2 := (h2.fun_pow 2).fun_div (hasDerivAt_id s) hs
  refine (hsq1.fun_add hsq2).congr_deriv ?_
  simp only [id_eq]
  field_simp [hs]
  ring

/-- `Real.airyAiNegLyapunov` is antitone on `[1, ∞)`. -/
theorem antitoneOn_airyAiNegLyapunov : AntitoneOn airyAiNegLyapunov (Set.Ici (1 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ -(deriv airyAi (-s) ^ 2 / s ^ 2))
    (convex_Ici 1) ?_ ?_ ?_
  · rw [show airyAiNegLyapunov =
        fun s : ℝ ↦ airyAi (-s) ^ 2 + deriv airyAi (-s) ^ 2 / s from
      funext airyAiNegLyapunov_def]
    refine ((continuous_airyAi.comp continuous_neg).pow 2).continuousOn.add ?_
    refine ContinuousOn.div
      ((differentiable_deriv_airyAi'.continuous.comp continuous_neg).pow 2).continuousOn
      continuousOn_id fun s hs ↦ by linarith [mem_Ici.mp hs]
  · intro s hs
    rw [interior_Ici] at hs
    exact (hasDerivAt_airyAiNegLyapunov (by linarith [mem_Ioi.mp hs])).hasDerivWithinAt
  · intro s _
    exact neg_nonpos.mpr (by positivity)

/-- Uniform boundedness of `Real.airyAi` on `(-∞, 0]`. -/
theorem abs_airyAi_le_of_nonpos : ∃ C > 0, ∀ x ≤ 0, |airyAi x| ≤ C := by
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 0) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn continuous_airyAi.continuousOn
  set L : ℝ := Real.sqrt (airyAiNegLyapunov 1)
  refine ⟨max (max M L) 1, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x (-1) with hx1 | hx1
  · have hs : (1 : ℝ) ≤ -x := by linarith
    have hE := antitoneOn_airyAiNegLyapunov (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    have hle : airyAi x ^ 2 ≤ airyAiNegLyapunov (-x) := by
      rw [airyAiNegLyapunov_def, neg_neg]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by linarith))
    have hsq : |airyAi x| ^ 2 ≤ L ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by rw [airyAiNegLyapunov_def]; positivity)]
      exact hle.trans hE
    have hL : |airyAi x| ≤ L := by
      nlinarith [abs_nonneg (airyAi x), Real.sqrt_nonneg (airyAiNegLyapunov 1)]
    exact hL.trans ((le_max_right M L).trans (le_max_left _ 1))
  · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 0 := ⟨hx1.le, hx⟩
    have hMx := hM x hxIcc
    rw [Real.norm_eq_abs] at hMx
    exact hMx.trans ((le_max_left M L).trans (le_max_left _ 1))

/-- Global uniform boundedness of `Real.airyAi` on `ℝ`. -/
theorem exists_abs_airyAi_le : ∃ C > 0, ∀ x : ℝ, |airyAi x| ≤ C := by
  obtain ⟨C₁, hC₁, hneg⟩ := abs_airyAi_le_of_nonpos
  obtain ⟨C₂, hC₂, hpos⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · exact (hneg x hx).trans (le_max_left _ _)
  · have h1 := hpos x hx.le
    have hexp : Real.exp (-1 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc |airyAi x| ≤ C₂ * Real.exp (-1 * x) := h1
      _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hexp hC₂.le
      _ = C₂ := mul_one C₂
      _ ≤ max C₁ C₂ := le_max_right _ _

/-- Negative-half-line derivative decay `|Ai'(-s)| / √s ≤ C` on `[1, ∞)`. -/
theorem exists_abs_deriv_airyAi_div_sqrt_le :
    ∃ C > 0, ∀ s ≥ 1, |deriv airyAi (-s)| / Real.sqrt s ≤ C := by
  set L : ℝ := Real.sqrt (airyAiNegLyapunov 1)
  refine ⟨max L 1, by positivity, fun s hs ↦ ?_⟩
  have hE := antitoneOn_airyAiNegLyapunov (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hs0 : 0 < s := by linarith
  have hdiv : (|deriv airyAi (-s)| / Real.sqrt s) ^ 2 ≤ airyAiNegLyapunov s := by
    rw [div_pow, sq_abs, Real.sq_sqrt hs0.le, airyAiNegLyapunov_def]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsq : (|deriv airyAi (-s)| / Real.sqrt s) ^ 2 ≤ L ^ 2 := by
    rw [Real.sq_sqrt (by rw [airyAiNegLyapunov_def]; positivity)]
    exact hdiv.trans hE
  have hL : |deriv airyAi (-s)| / Real.sqrt s ≤ L := by
    nlinarith [div_nonneg (abs_nonneg (deriv airyAi (-s))) (Real.sqrt_nonneg s),
      Real.sqrt_nonneg (airyAiNegLyapunov 1)]
  exact hL.trans (le_max_left L 1)

/-! ### 2. Improper Full-Line Integral and Uniform Interval-Integral Bounds -/

private lemma hasDerivAt_airyAi_neg_antideriv {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ deriv airyAi (-t) / t - airyAi (-t) / t ^ 2)
      (airyAi (-s) + 2 * airyAi (-s) / s ^ 3) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ airyAi (-t)) (-deriv airyAi (-s)) s :=
    ((differentiable_airyAi (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ deriv airyAi (-t)) (s * airyAi (-s)) s := by
    have hd := (differentiable_deriv_airyAi' (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    rw [deriv_deriv_airyAi (-s)] at hd
    exact hd.congr_deriv (by simp [mul_comm])
  have hterm1 := h2.fun_div (hasDerivAt_id s) hs
  have hterm2 := h1.fun_div ((hasDerivAt_id s).fun_pow 2) (pow_ne_zero 2 hs)
  refine (hterm1.fun_sub hterm2).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat]
  field_simp [hs]
  ring

private lemma integrableOn_airyAi_Ioi : IntegrableOn airyAi (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul C).mono'
    continuous_airyAi.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs]
  exact hC x hx.le

/-- Left half-line improper convergence of `Real.airyAi`: there exists `Lneg : ℝ` such that
`∫ x in (-A)..0, Ai(x) → Lneg` as `A → +∞`. -/
theorem tendsto_intervalIntegral_airyAi_Iic :
    ∃ Lneg : ℝ, Tendsto (fun A : ℝ ↦ ∫ x in (-A)..(0 : ℝ), airyAi x) atTop (𝓝 Lneg) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_abs_airyAi_le
  obtain ⟨C₂, _, hC₂⟩ := exists_abs_deriv_airyAi_div_sqrt_le
  let F : ℝ → ℝ := fun s ↦ deriv airyAi (-s) / s - airyAi (-s) / s ^ 2
  have h_int_div : IntegrableOn (fun s : ℝ ↦ 2 * airyAi (-s) / s ^ 3) (Set.Ioi 1) := by
    have hpow : IntegrableOn (fun s : ℝ ↦ (2 * C₁) * s ^ (-3 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (2 * C₁)
    refine hpow.mono' (ContinuousOn.aestronglyMeasurable (by
      refine (continuous_const.mul (continuous_airyAi.comp continuous_neg)).continuousOn.div
        (continuousOn_pow 3) fun s hs ↦ pow_ne_zero 3 (by linarith [mem_Ioi.mp hs]))
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 < s := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos (pow_pos hs0 3),
      Real.rpow_neg hs0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc 2 * |airyAi (-s)| / s ^ 3 ≤ 2 * C₁ / s ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC₁ (-s)) (by norm_num))
            (pow_nonneg hs0.le 3)
      _ = (2 * C₁) * (s ^ 3)⁻¹ := by ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ deriv airyAi (-s) / s) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C₂)).div_atTop Real.tendsto_sqrt_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0,
        show |deriv airyAi (-s)| / s = (|deriv airyAi (-s)| / Real.sqrt s) / Real.sqrt s by
          rw [div_div, Real.mul_self_sqrt hs0.le]]
      exact div_le_div_of_nonneg_right (hC₂ s hs) (Real.sqrt_nonneg s)
    have h2 : Tendsto (fun s : ℝ ↦ airyAi (-s) / s ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C₁)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hs0)]
      exact div_le_div_of_nonneg_right (hC₁ (-s)) (sq_nonneg s)
    simpa [F] using h1.sub h2
  let c₀ : ℝ := ∫ x in (0 : ℝ)..1, airyAi (-x)
  let Idiv : ℝ := ∫ s in Set.Ioi (1 : ℝ), 2 * airyAi (-s) / s ^ 3
  refine ⟨c₀ + (-F 1 - Idiv), ?_⟩
  have h_tail : Tendsto (fun A : ℝ ↦ ∫ s in (1 : ℝ)..A, airyAi (-s)) atTop (𝓝 (-F 1 - Idiv)) := by
    have hid : ∀ A ≥ (1 : ℝ), ∫ s in (1 : ℝ)..A, airyAi (-s) =
        F A - F 1 - ∫ s in (1 : ℝ)..A, 2 * airyAi (-s) / s ^ 3 := fun A hA ↦ by
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ airyAi (-s)) volume 1 A :=
        (continuous_airyAi.comp continuous_neg).intervalIntegrable 1 A
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ 2 * airyAi (-s) / s ^ 3) volume 1 A := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hA]
        exact (continuous_const.mul (continuous_airyAi.comp continuous_neg)).continuousOn.div
          (continuousOn_pow 3) fun s hs ↦ pow_ne_zero 3 (by linarith [hs.1])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_airyAi_neg_antideriv (by
          rw [Set.uIcc_of_le hA] at hs; linarith [hs.1]))
        (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2] at hftc
      change (∫ s in (1 : ℝ)..A, airyAi (-s)) + (∫ s in (1 : ℝ)..A, 2 * airyAi (-s) / s ^ 3) =
        F A - F 1 at hftc
      linarith
    have hlim_rhs : Tendsto (fun A : ℝ ↦ F A - F 1 - ∫ s in (1 : ℝ)..A, 2 * airyAi (-s) / s ^ 3)
        atTop (𝓝 (0 - F 1 - Idiv)) :=
      (hF_top.sub tendsto_const_nhds).sub
        (intervalIntegral_tendsto_integral_Ioi 1 h_int_div tendsto_id)
    rw [zero_sub] at hlim_rhs
    exact hlim_rhs.congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA; exact (hid A hA).symm)
  have hfull : Tendsto (fun A : ℝ ↦ c₀ + ∫ s in (1 : ℝ)..A, airyAi (-s))
      atTop (𝓝 (c₀ + (-F 1 - Idiv))) :=
    tendsto_const_nhds.add h_tail
  refine hfull.congr fun A ↦ ?_
  have h01 : IntervalIntegrable (fun s : ℝ ↦ airyAi (-s)) volume 0 1 :=
    (continuous_airyAi.comp continuous_neg).intervalIntegrable 0 1
  have h1A : IntervalIntegrable (fun s : ℝ ↦ airyAi (-s)) volume 1 A :=
    (continuous_airyAi.comp continuous_neg).intervalIntegrable 1 A
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := A) airyAi
  rw [neg_zero] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_add_adjacent_intervals h01 h1A

private lemma tendsto_intervalIntegral_airyAi_exists :
    ∃ L : ℝ, Tendsto (fun R : ℝ × ℝ ↦ ∫ x in (-R.1)..R.2, airyAi x) (atTop ×ˢ atTop) (𝓝 L) := by
  obtain ⟨Lneg, hLneg⟩ := tendsto_intervalIntegral_airyAi_Iic
  set Lpos : ℝ := ∫ x in Set.Ioi (0 : ℝ), airyAi x
  have hLpos : Tendsto (fun B : ℝ ↦ ∫ x in (0 : ℝ)..B, airyAi x) atTop (𝓝 Lpos) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrableOn_airyAi_Ioi tendsto_id
  refine ⟨Lneg + Lpos, ?_⟩
  exact ((hLneg.comp tendsto_fst).add (hLpos.comp tendsto_snd)).congr fun R ↦
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_airyAi.intervalIntegrable (-R.1) 0) (continuous_airyAi.intervalIntegrable 0 R.2)

/-- **Uniform boundedness of interval integrals of `Real.airyAi`**: there exists `M > 0` such that
`|∫ x in a..b, Ai(x)| ≤ M` for all `a, b : ℝ`. -/
theorem exists_abs_intervalIntegral_airyAi_le :
    ∃ M > 0, ∀ a b : ℝ, |∫ x in a..b, airyAi x| ≤ M := by
  obtain ⟨Lneg, hLneg⟩ := tendsto_intervalIntegral_airyAi_Iic
  set Lpos : ℝ := ∫ x in Set.Ioi (0 : ℝ), airyAi x
  have hLpos : Tendsto (fun B : ℝ ↦ ∫ x in (0 : ℝ)..B, airyAi x) atTop (𝓝 Lpos) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrableOn_airyAi_Ioi tendsto_id
  let G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, airyAi x
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive (fun a b ↦
    continuous_airyAi.intervalIntegrable a b) 0
  have hG_pos : ∃ M₁ > 0, ∀ t ≥ 0, |G t| ≤ M₁ := by
    rw [Metric.tendsto_atTop] at hLpos
    obtain ⟨B, hB⟩ := hLpos 1 zero_lt_one
    set B₀ : ℝ := max B 0
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B₀)).exists_bound_of_continuousOn
      hG_cont.continuousOn
    refine ⟨max (max M₀ (|Lpos| + 1)) 1, by positivity, fun t ht ↦ ?_⟩
    rcases le_or_gt t B₀ with htB | htB
    · have ht0 := hM₀ t ⟨ht, htB⟩
      rw [Real.norm_eq_abs] at ht0
      exact ht0.trans ((le_max_left _ _).trans (le_max_left _ 1))
    · have hdist := (hB t ((le_max_left B 0).trans htB.le)).le
      rw [Real.dist_eq] at hdist
      have htri : |G t| ≤ |Lpos| + 1 := by linarith [abs_sub_abs_le_abs_sub (G t) Lpos]
      exact htri.trans ((le_max_right _ _).trans (le_max_left _ 1))
  have hG_neg : ∃ M₂ > 0, ∀ t ≤ 0, |G t| ≤ M₂ := by
    have hLneg' : Tendsto (fun A : ℝ ↦ G (-A)) atTop (𝓝 (-Lneg)) := by
      refine (hLneg.neg).congr fun A ↦ ?_
      dsimp only [G]
      rw [intervalIntegral.integral_symm, neg_neg]
    rw [Metric.tendsto_atTop] at hLneg'
    obtain ⟨A, hA⟩ := hLneg' 1 zero_lt_one
    set A₀ : ℝ := max A 0
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-A₀)) (b := (0 : ℝ))).exists_bound_of_continuousOn
      hG_cont.continuousOn
    refine ⟨max (max M₀ (|Lneg| + 1)) 1, by positivity, fun t ht ↦ ?_⟩
    rcases le_or_gt (-A₀) t with htA | htA
    · have ht0 := hM₀ t ⟨htA, ht⟩
      rw [Real.norm_eq_abs] at ht0
      exact ht0.trans ((le_max_left _ _).trans (le_max_left _ 1))
    · have hdist := (hA (-t) ((le_max_left A 0).trans (by linarith))).le
      rw [neg_neg, Real.dist_eq, show G t - -Lneg = G t + Lneg by ring] at hdist
      have htri : |G t| ≤ |Lneg| + 1 := by
        calc |G t| = |(G t + Lneg) + (-Lneg)| := by ring_nf
          _ ≤ |G t + Lneg| + |-Lneg| := abs_add_le _ _
          _ ≤ 1 + |Lneg| := by rw [abs_neg]; linarith
          _ = |Lneg| + 1 := add_comm _ _
      exact htri.trans ((le_max_right _ _).trans (le_max_left _ 1))
  obtain ⟨M₁, hM₁, hpos⟩ := hG_pos
  obtain ⟨M₂, hM₂, hneg⟩ := hG_neg
  set M : ℝ := max M₁ M₂
  have hG_bd : ∀ t : ℝ, |G t| ≤ M := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (hpos t ht).trans (le_max_left _ _)
    · exact (hneg t ht).trans (le_max_right _ _)
  refine ⟨2 * M, by positivity [lt_of_lt_of_le hM₁ (le_max_left M₁ M₂)], fun a b ↦ ?_⟩
  have hsub : ∫ x in a..b, airyAi x = G b - G a := by
    dsimp only [G]
    rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
      (continuous_airyAi.intervalIntegrable 0 a) (continuous_airyAi.intervalIntegrable a b)]
  rw [hsub]
  calc |G b - G a| ≤ |G b| + |G a| := abs_sub _ _
    _ ≤ M + M := add_le_add (hG_bd b) (hG_bd a)
    _ = 2 * M := by ring

private lemma tendsto_integral_Iic_mul_airyAi_of_kernel
    (φ φ' : ℝ → ℝ → ℝ)
    (hφ0 : ∀ δ > (0 : ℝ), φ δ 0 = 1)
    (hφ'_deriv : ∀ δ > (0 : ℝ), ∀ t : ℝ, HasDerivAt (φ δ) (φ' δ t) t)
    (hφ'_cont : ∀ δ > (0 : ℝ), Continuous (φ' δ))
    (hφ'_nonpos : ∀ δ > (0 : ℝ), ∀ t ≥ (0 : ℝ), φ' δ t ≤ 0)
    (hφ_int : ∀ δ > (0 : ℝ), IntegrableOn (fun t : ℝ ↦ φ δ t * airyAi (-t)) (Set.Ioi 0))
    (hφ'_int : ∀ δ > (0 : ℝ), IntegrableOn (φ' δ) (Set.Ioi 0))
    (hφ_top : ∀ δ > (0 : ℝ), Tendsto (φ δ) atTop (𝓝 0))
    (hφ_pt : ∀ T ≥ (0 : ℝ), Tendsto (fun δ : ℝ ↦ φ δ T) (𝓝[>] 0) (𝓝 1))
    (Lneg : ℝ)
    (hLneg : Tendsto (fun A : ℝ ↦ ∫ x in (-A)..(0 : ℝ), airyAi x) atTop (𝓝 Lneg)) :
    Tendsto (fun δ : ℝ ↦ ∫ x in Set.Iic (0 : ℝ), φ δ (-x) * airyAi x)
      (𝓝[>] (0 : ℝ)) (𝓝 Lneg) := by
  obtain ⟨M, hM, hbd⟩ := exists_abs_intervalIntegral_airyAi_le
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, airyAi (-t)
  have hcont_neg : Continuous fun t : ℝ ↦ airyAi (-t) := continuous_airyAi.comp continuous_neg
  have hP_cont : Continuous P := intervalIntegral.continuous_primitive (fun a b ↦
    hcont_neg.intervalIntegrable a b) 0
  have hP_lim : Tendsto P atTop (𝓝 Lneg) := by
    refine hLneg.congr fun A ↦ ?_
    dsimp only [P]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := A) airyAi
    rw [neg_zero] at hcomp
    exact hcomp.symm
  have hP_bd : ∀ s : ℝ, |P s| ≤ M := fun s ↦ by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) airyAi
    rw [neg_zero] at hcomp
    change |∫ t in (0 : ℝ)..s, airyAi (-t)| ≤ M
    rw [hcomp]
    exact hbd (-s) 0
  have hid (δ : ℝ) (hδ : 0 < δ) :
      ∫ x in Set.Iic (0 : ℝ), φ δ (-x) * airyAi x = ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * P t := by
    have h_rhs_int : IntegrableOn (fun t : ℝ ↦ (-φ' δ t) * P t) (Set.Ioi 0) := by
      refine ((hφ'_int δ hδ).neg.const_mul M).mono'
        (((hφ'_cont δ hδ).neg.mul hP_cont).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have ht0 : 0 ≤ -φ' δ t := neg_nonneg.mpr (hφ'_nonpos δ hδ t ht.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
      calc (-φ' δ t) * |P t| ≤ (-φ' δ t) * M := mul_le_mul_of_nonneg_left (hP_bd t) ht0
        _ = M * (-φ' δ t) := mul_comm _ _
    have h_lhs_eq : ∫ x in Set.Iic (0 : ℝ), φ δ (-x) * airyAi x =
        ∫ t in Set.Ioi (0 : ℝ), φ δ t * airyAi (-t) := by
      have hc := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ φ δ (-x) * airyAi x)
      rw [neg_zero] at hc
      rw [← hc]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [neg_neg]
    have h_lhs_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, φ δ t * airyAi (-t)) atTop
        (𝓝 (∫ x in Set.Iic (0 : ℝ), φ δ (-x) * airyAi x)) := by
      rw [h_lhs_eq]
      exact intervalIntegral_tendsto_integral_Ioi 0 (hφ_int δ hδ) tendsto_id
    have hidR (R : ℝ) :
        ∫ t in (0 : ℝ)..R, φ δ t * airyAi (-t) =
          φ δ R * P R + ∫ t in (0 : ℝ)..R, (-φ' δ t) * P t := by
      have hv' (t : ℝ) : HasDerivAt P (airyAi (-t)) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont_neg.intervalIntegrable 0 t)
          (hcont_neg.stronglyMeasurableAtFilter _ _)
          hcont_neg.continuousAt
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hφ'_deriv δ hδ t) (fun t _ ↦ hv' t)
        ((hφ'_cont δ hδ).intervalIntegrable 0 R)
        (hcont_neg.intervalIntegrable 0 R)
      rw [show P 0 = 0 by simp [P], mul_zero, sub_zero, sub_eq_add_neg,
        ← intervalIntegral.integral_neg] at hibp
      rw [hibp]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    have hterm1 : Tendsto (fun R : ℝ ↦ φ δ R * P R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using Tendsto.const_mul M (hφ_top δ hδ).abs)
      filter_upwards with R
      rw [Real.norm_eq_abs, abs_mul]
      calc |φ δ R| * |P R| ≤ |φ δ R| * M := mul_le_mul_of_nonneg_left (hP_bd R) (abs_nonneg _)
        _ = M * |φ δ R| := mul_comm _ _
    have h_rhs_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, φ δ t * airyAi (-t)) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * P t)) := by
      simpa using (hterm1.add (intervalIntegral_tendsto_integral_Ioi 0 h_rhs_int tendsto_id)).congr
        fun R ↦ (hidR R).symm
    exact tendsto_nhds_unique h_lhs_lim h_rhs_lim
  have hweight (δ : ℝ) (hδ : 0 < δ) : ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) = 1 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (f := fun t : ℝ ↦ -φ δ t) (f' := fun t : ℝ ↦ -φ' δ t) (m := 0)
      (fun t _ ↦ (hφ'_deriv δ hδ t).neg) (hφ'_int δ hδ).neg (by simpa using (hφ_top δ hδ).neg)
    simpa [hφ0 δ hδ] using hftc
  have hweight_tail (δ : ℝ) (hδ : 0 < δ) {T : ℝ} (hT : 0 ≤ T) :
      ∫ t in Set.Ioi T, (-φ' δ t) = φ δ T := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := T)
      (f := fun t : ℝ ↦ -φ δ t) (f' := fun t : ℝ ↦ -φ' δ t) (m := 0)
      (fun t _ ↦ (hφ'_deriv δ hδ t).neg)
      ((hφ'_int δ hδ).neg.mono_set (Set.Ioi_subset_Ioi hT))
      (by simpa using (hφ_top δ hδ).neg)
    simpa using hftc
  have hweight_head (δ : ℝ) (hδ : 0 < δ) {T : ℝ} (hT : 0 ≤ T) :
      ∫ t in Set.Ioc (0 : ℝ) T, (-φ' δ t) = 1 - φ δ T := by
    rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_neg]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hφ'_deriv δ hδ t).neg) ((hφ'_cont δ hδ).neg.intervalIntegrable 0 T)
    simp only [Pi.neg_apply, hφ0 δ hδ, sub_neg_eq_add] at hftc
    rw [intervalIntegral.integral_neg] at hftc
    linarith [hftc]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := M + |Lneg| + 1
  have hK : 0 < K := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hP_lim (ε / 2) (half_pos hε))
  set T : ℝ := max T₀ 0
  have hT : 0 ≤ T := le_max_right T₀ 0
  have hφ_ev := Metric.tendsto_nhds.mp (hφ_pt T hT) (ε / (2 * K)) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin, hφ_ev] with δ (hδ : 0 < δ) hδ_dist
  rw [hid δ hδ, Real.dist_eq]
  have h_neg_int : IntegrableOn (fun t : ℝ ↦ -φ' δ t) (Set.Ioi 0) := (hφ'_int δ hδ).neg
  have h_wP_int : IntegrableOn (fun t : ℝ ↦ (-φ' δ t) * P t) (Set.Ioi 0) := by
    refine (h_neg_int.const_mul M).mono' (((hφ'_cont δ hδ).neg.mul hP_cont).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht0 : 0 ≤ -φ' δ t := neg_nonneg.mpr (hφ'_nonpos δ hδ t ht.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
    calc (-φ' δ t) * |P t| ≤ (-φ' δ t) * M := mul_le_mul_of_nonneg_left (hP_bd t) ht0
      _ = M * (-φ' δ t) := mul_comm _ _
  have h_wL_int : IntegrableOn (fun t : ℝ ↦ (-φ' δ t) * Lneg) (Set.Ioi 0) :=
    h_neg_int.mul_const Lneg
  have h_diff_int : IntegrableOn (fun t : ℝ ↦ (-φ' δ t) * (P t - Lneg)) (Set.Ioi 0) := by
    refine (h_wP_int.sub h_wL_int).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have h_abs_int : IntegrableOn (fun t : ℝ ↦ (-φ' δ t) * |P t - Lneg|) (Set.Ioi 0) := by
    refine (h_neg_int.const_mul K).mono'
      (((hφ'_cont δ hδ).neg.mul (hP_cont.sub continuous_const).abs).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht0 : 0 ≤ -φ' δ t := neg_nonneg.mpr (hφ'_nonpos δ hδ t ht.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, abs_abs]
    have hbd_pt : |P t - Lneg| ≤ K := by
      calc |P t - Lneg| ≤ |P t| + |Lneg| := abs_sub _ _
        _ ≤ M + |Lneg| := add_le_add (hP_bd t) le_rfl
        _ ≤ K := by dsimp [K]; linarith
    calc (-φ' δ t) * |P t - Lneg| ≤ (-φ' δ t) * K := mul_le_mul_of_nonneg_left hbd_pt ht0
      _ = K * (-φ' δ t) := mul_comm _ _
  have hsub_eq : (∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * P t) - Lneg =
      ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * (P t - Lneg) := by
    calc (∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * P t) - Lneg
        = (∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * P t) -
            ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * Lneg := by
          rw [integral_mul_const, hweight δ hδ, one_mul]
      _ = ∫ t in Set.Ioi (0 : ℝ), ((-φ' δ t) * P t - (-φ' δ t) * Lneg) :=
          (integral_sub h_wP_int h_wL_int).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * (P t - Lneg) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hsub_eq]
  have h_le_abs : |∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * (P t - Lneg)| ≤
      ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * |P t - Lneg| := by
    have hnorm := norm_integral_le_integral_norm
      (f := fun t : ℝ ↦ (-φ' δ t) * (P t - Lneg)) (μ := volume.restrict (Set.Ioi 0))
    refine hnorm.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (neg_nonneg.mpr (hφ'_nonpos δ hδ t ht.le))]
  have h_split : ∫ t in Set.Ioi (0 : ℝ), (-φ' δ t) * |P t - Lneg| =
      (∫ t in Set.Ioc (0 : ℝ) T, (-φ' δ t) * |P t - Lneg|) +
        (∫ t in Set.Ioi T, (-φ' δ t) * |P t - Lneg|) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_abs_int.mono_set Set.Ioc_subset_Ioi_self) (h_abs_int.mono_set (Set.Ioi_subset_Ioi hT))]
  have h_head_le : ∫ t in Set.Ioc (0 : ℝ) T, (-φ' δ t) * |P t - Lneg| ≤ (1 - φ δ T) * K := by
    have h_mono : ∫ t in Set.Ioc (0 : ℝ) T, (-φ' δ t) * |P t - Lneg| ≤
        ∫ t in Set.Ioc (0 : ℝ) T, (-φ' δ t) * K := by
      refine setIntegral_mono_on (h_abs_int.mono_set Set.Ioc_subset_Ioi_self)
        ((h_neg_int.mono_set Set.Ioc_subset_Ioi_self).mul_const K) measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 ≤ -φ' δ t := neg_nonneg.mpr (hφ'_nonpos δ hδ t ht.1.le)
      refine mul_le_mul_of_nonneg_left ?_ ht0
      calc |P t - Lneg| ≤ |P t| + |Lneg| := abs_sub _ _
        _ ≤ M + |Lneg| := add_le_add (hP_bd t) le_rfl
        _ ≤ K := by dsimp [K]; linarith
    refine h_mono.trans_eq ?_
    rw [integral_mul_const, hweight_head δ hδ hT]
  have h_tail_le : ∫ t in Set.Ioi T, (-φ' δ t) * |P t - Lneg| ≤ φ δ T * (ε / 2) := by
    have h_mono : ∫ t in Set.Ioi T, (-φ' δ t) * |P t - Lneg| ≤
        ∫ t in Set.Ioi T, (-φ' δ t) * (ε / 2) := by
      refine setIntegral_mono_on (h_abs_int.mono_set (Set.Ioi_subset_Ioi hT))
        ((h_neg_int.mono_set (Set.Ioi_subset_Ioi hT)).mul_const (ε / 2)) measurableSet_Ioi
        fun t ht ↦ ?_
      have ht0 : 0 ≤ -φ' δ t := neg_nonneg.mpr (hφ'_nonpos δ hδ t (hT.trans ht.le))
      have ht_bd : |P t - Lneg| ≤ ε / 2 := by
        have hdt := (hT₀ t ((le_max_left T₀ 0).trans ht.le)).le
        rwa [Real.dist_eq] at hdt
      exact mul_le_mul_of_nonneg_left ht_bd ht0
    refine h_mono.trans_eq ?_
    rw [integral_mul_const, hweight_tail δ hδ hT]
  have hφ_le_one : φ δ T ≤ 1 := by
    have h0 : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) T, (-φ' δ t) :=
      setIntegral_nonneg measurableSet_Ioc fun t ht ↦ neg_nonneg.mpr (hφ'_nonpos δ hδ t ht.1.le)
    rw [hweight_head δ hδ hT] at h0
    linarith
  have hhead_lt : (1 - φ δ T) * K < ε / 2 := by
    rw [Real.dist_eq] at hδ_dist
    have h1 : 1 - φ δ T < ε / (2 * K) := by
      calc 1 - φ δ T ≤ |φ δ T - 1| := by rw [abs_sub_comm]; exact le_abs_self _
        _ < ε / (2 * K) := hδ_dist
    calc (1 - φ δ T) * K < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right h1 hK
      _ = ε / 2 := by field_simp [hK.ne']
  have htail_le' : φ δ T * (ε / 2) ≤ ε / 2 := by
    calc φ δ T * (ε / 2) ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hφ_le_one (half_pos hε).le
      _ = ε / 2 := one_mul _
  linarith

private lemma abel_integral_exp_neg_sq_mul_airyAi (L : ℝ)
    (hL : Tendsto (fun R : ℝ × ℝ ↦ ∫ x in (-R.1)..R.2, airyAi x) (atTop ×ˢ atTop) (𝓝 L)) :
    Tendsto (fun δ : ℝ ↦ ∫ x : ℝ, Real.exp (-δ * x ^ 2) * airyAi x) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨Lneg, hLneg⟩ := tendsto_intervalIntegral_airyAi_Iic
  set Lpos : ℝ := ∫ x in Set.Ioi (0 : ℝ), airyAi x
  have hLpos : Tendsto (fun B : ℝ ↦ ∫ x in (0 : ℝ)..B, airyAi x) atTop (𝓝 Lpos) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrableOn_airyAi_Ioi tendsto_id
  have hL_eq : L = Lneg + Lpos := by
    have hsum : Tendsto (fun R : ℝ × ℝ ↦
        (∫ x in (-R.1)..(0 : ℝ), airyAi x) + (∫ x in (0 : ℝ)..R.2, airyAi x))
        (atTop ×ˢ atTop) (𝓝 (Lneg + Lpos)) :=
      (hLneg.comp tendsto_fst).add (hLpos.comp tendsto_snd)
    have hsum' := hsum.congr fun R : ℝ × ℝ ↦
      intervalIntegral.integral_add_adjacent_intervals
        (continuous_airyAi.intervalIntegrable (-R.1) 0) (continuous_airyAi.intervalIntegrable 0 R.2)
    exact tendsto_nhds_unique hL hsum'
  obtain ⟨C, _, hC⟩ := exists_abs_airyAi_le
  have hleft :
      Tendsto (fun δ : ℝ ↦ ∫ x in Set.Iic (0 : ℝ), Real.exp (-δ * x ^ 2) * airyAi x)
        (𝓝[>] (0 : ℝ)) (𝓝 Lneg) := by
    have hk := tendsto_integral_Iic_mul_airyAi_of_kernel
      (fun δ t ↦ Real.exp (-δ * t ^ 2)) (fun δ t ↦ -2 * δ * t * Real.exp (-δ * t ^ 2))
      (fun _ _ ↦ by simp)
      (fun δ _ t ↦ (((hasDerivAt_id t).fun_pow 2).const_mul (-δ)).exp.congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat]; ring))
      (fun δ _ ↦ by fun_prop)
      (fun δ hδ t ht ↦ mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le)
      (fun δ hδ ↦ ((integrable_exp_neg_mul_sq hδ).const_mul C).integrableOn.mono'
        (by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-δ * t ^ 2) * airyAi (-t)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-δ * t ^ 2) * |airyAi (-t)| ≤ Real.exp (-δ * t ^ 2) * C :=
                mul_le_mul_of_nonneg_left (hC (-t)) (Real.exp_pos _).le
            _ = C * Real.exp (-δ * t ^ 2) := mul_comm _ _))
      (fun δ hδ ↦ by
        refine ((integrable_rpow_mul_exp_neg_mul_sq hδ (by norm_num : (-1 : ℝ) < 1)).const_mul
          (2 * δ)).integrableOn.mono' (by fun_prop : Continuous fun t : ℝ ↦
            -2 * δ * t * Real.exp (-δ * t ^ 2)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonpos (by linarith : (-2 : ℝ) ≤ 0), abs_of_pos hδ,
          abs_of_pos ht, abs_of_pos (Real.exp_pos _), Real.rpow_one]
        ring_nf; rfl)
      (fun δ hδ ↦ Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))
      (fun T _ ↦ by
        simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
          Real.exp (-δ * T ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds)
      Lneg hLneg
    refine hk.congr fun δ ↦ setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    simp only [neg_sq]
  have hright :
      Tendsto (fun δ : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-δ * x ^ 2) * airyAi x)
        (𝓝[>] (0 : ℝ)) (𝓝 Lpos) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |airyAi x|) ?_ ?_
      integrableOn_airyAi_Ioi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with _ _
      exact (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-_ * x ^ 2) * airyAi x).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
        Real.exp (-δ * x ^ 2) * airyAi x).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hL_eq]
  refine (hleft.add hright).congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-δ * x ^ 2) * airyAi x) :=
    ((integrable_exp_neg_mul_sq hδ).const_mul C).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-δ * x ^ 2) * airyAi x).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-δ * x ^ 2) * |airyAi x| ≤ Real.exp (-δ * x ^ 2) * C :=
              mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le
          _ = C * Real.exp (-δ * x ^ 2) := mul_comm _ _)
  symm
  calc ∫ x : ℝ, Real.exp (-δ * x ^ 2) * airyAi x
      = ∫ x in Set.univ, Real.exp (-δ * x ^ 2) * airyAi x := setIntegral_univ.symm
    _ = ∫ x in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), Real.exp (-δ * x ^ 2) * airyAi x := by
          rw [Set.Iic_union_Ioi]
    _ = (∫ x in Set.Iic (0 : ℝ), Real.exp (-δ * x ^ 2) * airyAi x) +
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-δ * x ^ 2) * airyAi x :=
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
            hint.integrableOn

private lemma re_I_mul_cube_div_three (a b : ℝ) :
    (Complex.I * (((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 / 3)).re = -a ^ 2 * b + b ^ 3 / 3 := by
  have hc : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 / 3 =
      (((a ^ 3 - 3 * a * b ^ 2) / 3 : ℝ) : ℂ) +
        (((3 * a ^ 2 * b - b ^ 3) / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  rw [hc, Complex.I_mul_re, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re]
  ring

private lemma contour_integral_exp_neg_sq_mul_airyAi :
    Tendsto (fun δ : ℝ ↦ ∫ x : ℝ, Real.exp (-δ * x ^ 2) * airyAi x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let g : ℝ → ℝ → ℂ := fun δ v ↦
    Complex.exp (-((v : ℂ) + Complex.I * ((Real.sqrt δ : ℝ) : ℂ) / 2) ^ 2 +
      Complex.I * (((2 * Real.sqrt δ * v : ℝ) : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3)
  have hrewrite {δ : ℝ} (hδ : 0 < δ) :
      ((∫ x : ℝ, Real.exp (-δ * x ^ 2) * airyAi x : ℝ) : ℂ) =
        ((Real.sqrt Real.pi)⁻¹ : ℂ) * ∫ v : ℝ, g δ v := by
    let F : ℝ → ℝ → ℂ := fun x t ↦
      Complex.exp (-((δ : ℂ) * (x : ℂ) ^ 2) +
        Complex.I * ((((t : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3) +
          (x : ℂ) * ((t : ℂ) + Complex.I * (δ : ℂ))))
    have hF_norm (x t : ℝ) :
        ‖F x t‖ = Real.exp (-δ * x ^ 2 - δ * x) * Real.exp (-δ * t ^ 2 + δ ^ 3 / 3) := by
      dsimp only [F]
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre1 := re_I_mul_cube_div_three t δ
      have hre2 : (Complex.I * ((x : ℂ) * ((t : ℂ) + (δ : ℂ) * Complex.I))).re = -δ * x := by
        have hid : Complex.I * ((x : ℂ) * ((t : ℂ) + (δ : ℂ) * Complex.I)) =
            ((-δ * x : ℝ) : ℂ) + ((x * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hid, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
      have hre0 : (-((δ : ℂ) * (x : ℂ) ^ 2)).re = -δ * x ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re, neg_mul]
      have hsub : -((δ : ℂ) * (x : ℂ) ^ 2) + Complex.I * (((t : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3 +
          (x : ℂ) * ((t : ℂ) + Complex.I * (δ : ℂ))) =
          -((δ : ℂ) * (x : ℂ) ^ 2) + Complex.I * (((t : ℂ) + (δ : ℂ) * Complex.I) ^ 3 / 3) +
            Complex.I * ((x : ℂ) * ((t : ℂ) + (δ : ℂ) * Complex.I)) := by ring
      rw [hsub, Complex.add_re, Complex.add_re, hre0, hre1, hre2]
      ring
    have hFx_int : Integrable (fun x : ℝ ↦ Real.exp (-δ * x ^ 2 - δ * x)) := by
      refine (integrable_cexp_quadratic (b := (δ : ℂ)) (by simpa using hδ) (-(δ : ℂ)) 0).norm.congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.norm_exp]
      congr 1
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      ring
    have hFt_int : Integrable (fun t : ℝ ↦ Real.exp (-δ * t ^ 2 + δ ^ 3 / 3)) :=
      ((integrable_exp_neg_mul_sq hδ).const_mul (Real.exp (δ ^ 3 / 3))).congr
        (Eventually.of_forall fun t ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
    have hprod_int : Integrable (Function.uncurry F) (volume.prod volume) :=
      (hFx_int.mul_prod hFt_int).mono'
        ((by dsimp only [Function.uncurry, F]; fun_prop :
          Continuous fun p : ℝ × ℝ ↦ F p.1 p.2).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ (hF_norm p.1 p.2).le)
    trans ∫ x : ℝ, ((Real.exp (-δ * x ^ 2) * airyAi x : ℝ) : ℂ)
    · exact (integral_ofReal (𝕜 := ℂ)).symm
    calc (∫ x : ℝ, ((Real.exp (-δ * x ^ 2) * airyAi x : ℝ) : ℂ))
        = ∫ x : ℝ, ((Real.exp (-δ * x ^ 2) : ℝ) : ℂ) *
            ProbabilityTheory.airyContour δ (x : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [ProbabilityTheory.airyContour_ofReal_eq_airyAi hδ x]; push_cast; rfl
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, ∫ t : ℝ, F x t := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [ProbabilityTheory.airyContour_def, mul_left_comm, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only [F]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ∫ x : ℝ, F x t := by rw [integral_integral_swap hprod_int]
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-(((t : ℂ) + Complex.I * (δ : ℂ)) ^ 2 / (4 * (δ : ℂ))) +
              Complex.I * (((t : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3)) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          have hid_x (x : ℝ) : F x t =
              Complex.exp (Complex.I * (((t : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3)) *
                Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2 +
                  (Complex.I * ((t : ℂ) + Complex.I * (δ : ℂ))) * (x : ℂ) + 0) := by
            dsimp only [F]; rw [← Complex.exp_add]; congr 1; ring
          simp_rw [hid_x]
          rw [integral_const_mul, integral_cexp_quadratic (b := -(δ : ℂ)) (by simpa using hδ),
            neg_neg, zero_sub]
          have hpow : -((Complex.I * ((t : ℂ) + Complex.I * (δ : ℂ))) ^ 2 / (4 * -(δ : ℂ))) =
              -(((t : ℂ) + Complex.I * (δ : ℂ)) ^ 2 / (4 * (δ : ℂ))) := by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
            linear_combination ((t : ℂ) + Complex.I * (δ : ℂ)) ^ 2 * hI2
          rw [hpow, mul_left_comm, ← Complex.exp_add]
          congr 2; ring
      _ = ((Real.sqrt Real.pi)⁻¹ : ℂ) * ∫ v : ℝ, g δ v := by
          rw [integral_const_mul]
          have h2sq : 0 < 2 * Real.sqrt δ := by positivity [Real.sqrt_pos.mpr hδ]
          have hscale := Measure.integral_comp_mul_left
            (fun t : ℝ ↦ Complex.exp (-(((t : ℂ) + Complex.I * (δ : ℂ)) ^ 2 / (4 * (δ : ℂ))) +
              Complex.I * (((t : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3)))
            (2 * Real.sqrt δ)
          rw [abs_of_pos (inv_pos.mpr h2sq), Complex.real_smul, Complex.ofReal_inv] at hscale
          have hI_int :
              (∫ t : ℝ, Complex.exp (-(((t : ℂ) + Complex.I * (δ : ℂ)) ^ 2 / (4 * (δ : ℂ))) +
                Complex.I * (((t : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3))) =
              ((2 * Real.sqrt δ : ℝ) : ℂ) * ∫ v : ℝ, g δ v := by
            have hmul_scale := congrArg (((2 * Real.sqrt δ : ℝ) : ℂ) * ·) hscale
            rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h2sq.ne'), one_mul]
              at hmul_scale
            rw [← hmul_scale]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
            dsimp only [g]
            have hsq : (Real.sqrt δ : ℂ) ^ 2 = (δ : ℂ) := by
              rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.le]
            congr 1
            push_cast
            rw [← hsq]
            field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ).ne']
            ring
          rw [hI_int]
          have hsqrt_pow : ((Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ)) =
              ((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
              ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
          rw [hsqrt_pow, Real.sqrt_div Real.pi_pos.le]
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hsqd : (Real.sqrt δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ).ne'
          have hspi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hspi2 : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
          push_cast; field_simp [hpi, hsqd, hspi]
          rw [hspi2]
  have hlim_g : Tendsto (fun δ : ℝ ↦ ((Real.sqrt Real.pi)⁻¹ : ℂ) * ∫ v : ℝ, g δ v)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) := by
    have hdct : Tendsto (fun δ : ℝ ↦ ∫ v : ℝ, g δ v) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ v : ℝ, Complex.exp (-(v : ℂ) ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v : ℝ ↦ Real.exp 1 * Real.exp (-v ^ 2)) ?_ ?_
        ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp 1) |>.congr
          (Eventually.of_forall fun v ↦ by simp)) ?_
      · filter_upwards [self_mem_nhdsWithin] with δ _
        exact (by dsimp only [g]; fun_prop : Continuous (g δ)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
        refine Eventually.of_forall fun v ↦ ?_
        dsimp only [g]
        rw [Complex.norm_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hre1 : (-((v : ℂ) + Complex.I * ((Real.sqrt δ : ℝ) : ℂ) / 2) ^ 2).re =
            -v ^ 2 + δ / 4 := by
          have hid : -((v : ℂ) + Complex.I * ((Real.sqrt δ : ℝ) : ℂ) / 2) ^ 2 =
              ((-v ^ 2 + δ / 4 : ℝ) : ℂ) + ((-v * Real.sqrt δ : ℝ) : ℂ) * Complex.I := by
            have hsq : ((Real.sqrt δ : ℝ) : ℂ) ^ 2 = (δ : ℂ) := by
              rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.1.le]
            push_cast; ring_nf; rw [Complex.I_sq, hsq]; ring
          rw [hid, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
            neg_zero, add_zero]
        have hre2 := re_I_mul_cube_div_three (2 * Real.sqrt δ * v) δ
        have hre2' :
            (Complex.I * (((2 * Real.sqrt δ * v : ℝ) : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3).re =
            -4 * δ ^ 2 * v ^ 2 + δ ^ 3 / 3 := by
          have hs : (Complex.I * (((2 * Real.sqrt δ * v : ℝ) : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3) =
              Complex.I * ((((2 * Real.sqrt δ * v : ℝ) : ℂ) + (δ : ℂ) * Complex.I) ^ 3 / 3) := by
            ring
          rw [hs, hre2, mul_pow, mul_pow, Real.sq_sqrt hδ.1.le]
          ring
        rw [Complex.add_re, hre1, hre2']
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
        have h4 : 0 ≤ 4 * δ ^ 2 * v ^ 2 := by positivity
        linarith [hδ.2]
      · filter_upwards [Eventually.of_forall fun _ ↦ trivial] with v _
        dsimp only [g]
        have hc : Continuous fun δ : ℝ ↦
            Complex.exp (-((v : ℂ) + Complex.I * ((Real.sqrt δ : ℝ) : ℂ) / 2) ^ 2 +
              Complex.I * (((2 * Real.sqrt δ * v : ℝ) : ℂ) + Complex.I * (δ : ℂ)) ^ 3 / 3) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hgauss : ∫ v : ℝ, Complex.exp (-(v : ℂ) ^ 2) = (Real.sqrt Real.pi : ℂ) := by
      have hg := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) 0 0
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      simpa using hg
    have hmul := hdct.const_mul ((Real.sqrt Real.pi)⁻¹ : ℂ)
    rw [hgauss, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')]
      at hmul
    exact hmul
  have hlim_coe := hlim_g.congr' (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (hrewrite hδ).symm)
  exact ((Complex.continuous_re.tendsto ((1 : ℝ) : ℂ)).comp hlim_coe).congr fun _ ↦ rfl

/-- **Improper full-line integral of `Real.airyAi`**:
`∫ x in (-R.1)..R.2, Ai(x) → 1` as `(R.1, R.2) → (+∞, +∞)`. -/
theorem tendsto_intervalIntegral_airyAi :
    Tendsto (fun R : ℝ × ℝ ↦ ∫ x in (-R.1)..R.2, airyAi x) (atTop ×ˢ atTop) (𝓝 1) := by
  obtain ⟨L, hL⟩ := tendsto_intervalIntegral_airyAi_exists
  have hL1 : L = 1 :=
    tendsto_nhds_unique (abel_integral_exp_neg_sq_mul_airyAi L hL)
      contour_integral_exp_neg_sq_mul_airyAi
  rwa [← hL1]

/-- Symmetric-truncation improper integral of `Real.airyAi`:
`∫ x in (-R)..R, Ai(x) → 1` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_airyAi :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, airyAi x) atTop (𝓝 1) :=
  tendsto_intervalIntegral_airyAi.comp (tendsto_id.prodMk tendsto_id)

/-! ### 3. Bilateral Laplace Transform of `Real.airyAi` -/

private lemma mul_exp_neg_le_div {γ t : ℝ} (hγ : 0 < γ) (_ht : 0 ≤ t) :
    t * Real.exp (-2 * γ * t) ≤ γ⁻¹ * Real.exp (-γ * t) := by
  have h1 : γ * t ≤ Real.exp (γ * t) := by linarith [Real.add_one_le_exp (γ * t)]
  have h2 : t ≤ γ⁻¹ * Real.exp (γ * t) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hγ]; linarith
  calc t * Real.exp (-2 * γ * t) ≤ (γ⁻¹ * Real.exp (γ * t)) * Real.exp (-2 * γ * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = γ⁻¹ * Real.exp (-γ * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Integrability of `x ↦ exp (s * x) * Ai(x)` on `ℝ` for every `s > 0`. -/
theorem integrable_exp_mul_airyAi_of_pos {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ Real.exp (s * x) * airyAi x) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_airyAi_le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_airyAi_le_exp_neg (s + 1) (by positivity)
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (s * x) * airyAi x) (Set.Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hs 0).const_mul C₀).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s * x) * airyAi x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (s * x) * |airyAi x| ≤ Real.exp (s * x) * C₀ :=
          mul_le_mul_of_nonneg_left (hC₀ x) (Real.exp_pos _).le
      _ = C₀ * Real.exp (s * x) := mul_comm _ _
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (s * x) * airyAi x) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul C₁).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s * x) * airyAi x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (s * x) * |airyAi x|
        ≤ Real.exp (s * x) * (C₁ * Real.exp (-(s + 1) * x)) :=
          mul_le_mul_of_nonneg_left (hC₁ x hx.le) (Real.exp_pos _).le
      _ = C₁ * (Real.exp (s * x) * Real.exp (-(s + 1) * x)) := by ring
      _ = C₁ * Real.exp (-1 * x) := by rw [← Real.exp_add]; congr 2; ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integrable_mul_exp_mul_airyAi_of_pos {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x * Real.exp (s * x) * airyAi x) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_airyAi_le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_airyAi_le_exp_neg (s + 1) (by positivity)
  have hneg : IntegrableOn (fun x : ℝ ↦ x * Real.exp (s * x) * airyAi x) (Set.Iic 0) := by
    refine ((integrableOn_exp_mul_Iic (half_pos hs) 0).const_mul (C₀ * (2 * s⁻¹))).mono'
      (by fun_prop : Continuous fun x : ℝ ↦
        x * Real.exp (s * x) * airyAi x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ 0)
    have hm := mul_exp_neg_le_div (half_pos hs) (by linarith : 0 ≤ -x)
    rw [show -2 * (s / 2) * (-x) = s * x by ring, show -(s / 2) * (-x) = (s / 2) * x by ring,
      show (s / 2)⁻¹ = 2 * s⁻¹ by ring] at hm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonpos hx, abs_of_pos (Real.exp_pos _)]
    calc -x * Real.exp (s * x) * |airyAi x|
        ≤ (-x * Real.exp (s * x)) * C₀ :=
          mul_le_mul_of_nonneg_left (hC₀ x) (mul_nonneg (neg_nonneg.mpr hx) (Real.exp_pos _).le)
      _ ≤ (2 * s⁻¹ * Real.exp (s / 2 * x)) * C₀ := mul_le_mul_of_nonneg_right hm hC₀_pos.le
      _ = C₀ * (2 * s⁻¹) * Real.exp (s / 2 * x) := by ring
  have hpos : IntegrableOn (fun x : ℝ ↦ x * Real.exp (s * x) * airyAi x) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul (C₁ * 2)).mono'
      (by fun_prop : Continuous fun x : ℝ ↦
        x * Real.exp (s * x) * airyAi x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hm := mul_exp_neg_le_div (by norm_num : (0 : ℝ) < 1 / 2) hx.le
    rw [show -2 * (1 / 2 : ℝ) * x = -x by ring, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    calc x * Real.exp (s * x) * |airyAi x|
        ≤ (x * Real.exp (s * x)) * (C₁ * Real.exp (-(s + 1) * x)) :=
          mul_le_mul_of_nonneg_left (hC₁ x hx.le) (mul_nonneg hx.le (Real.exp_pos _).le)
      _ = C₁ * (x * (Real.exp (s * x) * Real.exp (-(s + 1) * x))) := by ring
      _ = C₁ * (x * Real.exp (-x)) := by rw [← Real.exp_add]; congr 3; ring
      _ ≤ C₁ * (2 * Real.exp (-(1 / 2 : ℝ) * x)) := mul_le_mul_of_nonneg_left hm hC₁_pos.le
      _ = C₁ * 2 * Real.exp (-(1 / 2 : ℝ) * x) := by ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- **Bilateral Laplace transform of `Real.airyAi`**: for every `s > 0`,
`∫ x : ℝ, exp (s * x) * Ai(x) = exp (s ^ 3 / 3)`. -/
theorem integral_exp_mul_airyAi_of_pos {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, Real.exp (s * x) * airyAi x = Real.exp (s ^ 3 / 3) := by
  let G : ℝ → ℝ := fun u ↦ ∫ x : ℝ, Real.exp (u * x) * airyAi x
  have hG_deriv : ∀ u > (0 : ℝ), HasDerivAt G (u ^ 2 * G u) u := by
    intro u hu
    let a : ℝ := u / 2
    let b : ℝ := u + 1
    have ha : 0 < a := half_pos hu
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_airyAi_le
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_airyAi_le_exp_neg (b + 1) (by positivity)
    let bound : ℝ → ℝ := fun x ↦
      Set.indicator (Set.Iic 0) (fun t ↦ C₀ * (2 * a⁻¹) * Real.exp ((a / 2) * t)) x +
        Set.indicator (Set.Ioi 0) (fun t ↦ C₁ * 2 * Real.exp (-(1 / 2 : ℝ) * t)) x
    have hbd_int : Integrable bound :=
      (IntegrableOn.integrable_indicator
        ((integrableOn_exp_mul_Iic (half_pos ha) 0).const_mul (C₀ * (2 * a⁻¹)))
        measurableSet_Iic).add
        (IntegrableOn.integrable_indicator
          ((integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul (C₁ * 2))
          measurableSet_Ioi)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (s := Set.Ioo a b) (F := fun r x ↦ Real.exp (r * x) * airyAi x)
      (F' := fun r x ↦ x * Real.exp (r * x) * airyAi x)
      (bound := bound) (Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
      (Eventually.of_forall fun r ↦
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (r * x) * airyAi x).aestronglyMeasurable)
      (integrable_exp_mul_airyAi_of_pos hu)
      (by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (u * x) * airyAi x).aestronglyMeasurable
      (Eventually.of_forall fun x r hr ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        dsimp only [bound]
        rcases le_or_gt x 0 with hx | hx
        · have hnot : ¬ (0 < x) := by linarith
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot, add_zero, abs_of_nonpos hx]
          have hexp : Real.exp (r * x) ≤ Real.exp (a * x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hr.1.le hx)
          have hm := mul_exp_neg_le_div (half_pos ha) (by linarith : 0 ≤ -x)
          rw [show -2 * (a / 2) * (-x) = a * x by ring,
            show -(a / 2) * (-x) = (a / 2) * x by ring, show (a / 2)⁻¹ = 2 * a⁻¹ by ring] at hm
          calc -x * Real.exp (r * x) * |airyAi x|
              ≤ (-x * Real.exp (r * x)) * C₀ :=
                mul_le_mul_of_nonneg_left (hC₀ x)
                  (mul_nonneg (neg_nonneg.mpr hx) (Real.exp_pos _).le)
            _ ≤ (-x * Real.exp (a * x)) * C₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (neg_nonneg.mpr hx))
                  hC₀_pos.le
            _ ≤ (2 * a⁻¹ * Real.exp (a / 2 * x)) * C₀ :=
                mul_le_mul_of_nonneg_right hm hC₀_pos.le
            _ = C₀ * (2 * a⁻¹) * Real.exp (a / 2 * x) := by ring
        · have hnot : ¬ (x ≤ 0) := by linarith
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hx, zero_add, abs_of_pos hx]
          have hexp : Real.exp (r * x) ≤ Real.exp (b * x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.2.le hx.le)
          have hm := mul_exp_neg_le_div (by norm_num : (0 : ℝ) < 1 / 2) hx.le
          rw [show -2 * (1 / 2 : ℝ) * x = -x by ring, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hm
          calc x * Real.exp (r * x) * |airyAi x|
              ≤ (x * Real.exp (b * x)) * (C₁ * Real.exp (-(b + 1) * x)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp hx.le) (hC₁ x hx.le)
                  (abs_nonneg _) (mul_nonneg hx.le (Real.exp_pos _).le)
            _ = C₁ * (x * Real.exp (-x)) := by
                rw [mul_left_comm, mul_assoc, ← Real.exp_add]; congr 2; ring_nf
            _ ≤ C₁ * (2 * Real.exp (-(1 / 2 : ℝ) * x)) := mul_le_mul_of_nonneg_left hm hC₁_pos.le
            _ = C₁ * 2 * Real.exp (-(1 / 2 : ℝ) * x) := by ring)
      hbd_int (Eventually.of_forall fun x r _ ↦
        (((hasDerivAt_id r).mul_const x).exp.mul_const (airyAi x)).congr_deriv
          (by simp only [id_eq, one_mul]; ring))).2
    have hibp : ∫ x : ℝ, x * Real.exp (u * x) * airyAi x = u ^ 2 * G u := by
      have hint1 := integrable_mul_exp_mul_airyAi_of_pos hu
      have hint2 := (integrable_exp_mul_airyAi_of_pos hu).const_mul (u ^ 2)
      have hdiff_int : Integrable (fun x : ℝ ↦ x * Real.exp (u * x) * airyAi x -
          u ^ 2 * (Real.exp (u * x) * airyAi x)) := hint1.sub hint2
      have hsub : ∀ R : ℝ,
          ∫ x in (-R)..R, (x * Real.exp (u * x) * airyAi x -
            u ^ 2 * (Real.exp (u * x) * airyAi x)) =
          (Real.exp (u * R) * deriv airyAi R - u * Real.exp (u * R) * airyAi R) -
          (Real.exp (u * (-R)) * deriv airyAi (-R) - u * Real.exp (u * (-R)) * airyAi (-R)) := by
        intro R
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ Real.exp (u * x) * deriv airyAi x - u * Real.exp (u * x) * airyAi x)
          (fun x _ ↦ ?_) hdiff_int.intervalIntegrable
        have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (u * t)) (u * Real.exp (u * x)) x :=
          ((hasDerivAt_id x).const_mul u).exp.congr_deriv (by simp only [id_eq, mul_one]; ring)
        have hAi1 := (differentiable_airyAi x).hasDerivAt
        have hAi2 := (differentiable_deriv_airyAi' x).hasDerivAt
        rw [deriv_deriv_airyAi x] at hAi2
        refine ((he1.mul hAi2).sub ((he1.const_mul u).mul hAi1)).congr_deriv ?_
        ring
      have hb_pos :
          Tendsto (fun R : ℝ ↦ Real.exp (u * R) * deriv airyAi R - u * Real.exp (u * R) * airyAi R)
            atTop (𝓝 0) := by
        obtain ⟨D₁, _, hD₁⟩ := exists_abs_airyAi_le_exp_neg (u + 1) (by positivity)
        obtain ⟨D₂, _, hD₂⟩ := exists_abs_deriv_airyAi_le_exp_neg (u + 1) (by positivity)
        have h1 : Tendsto (fun R : ℝ ↦ Real.exp (u * R) * deriv airyAi R) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            (by simpa using Tendsto.const_mul D₂ Real.tendsto_exp_neg_atTop_nhds_zero)
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (u * R) * |deriv airyAi R|
              ≤ Real.exp (u * R) * (D₂ * Real.exp (-(u + 1) * R)) :=
                mul_le_mul_of_nonneg_left (hD₂ R hR) (Real.exp_pos _).le
            _ = D₂ * (Real.exp (u * R) * Real.exp (-(u + 1) * R)) := by ring
            _ = D₂ * Real.exp (-R) := by rw [← Real.exp_add]; congr 2; ring
        have h2 : Tendsto (fun R : ℝ ↦ u * Real.exp (u * R) * airyAi R) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            (by simpa using Tendsto.const_mul (u * D₁) Real.tendsto_exp_neg_atTop_nhds_zero)
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
          calc u * Real.exp (u * R) * |airyAi R|
              ≤ u * Real.exp (u * R) * (D₁ * Real.exp (-(u + 1) * R)) :=
                mul_le_mul_of_nonneg_left (hD₁ R hR) (by positivity)
            _ = u * D₁ * (Real.exp (u * R) * Real.exp (-(u + 1) * R)) := by ring
            _ = u * D₁ * Real.exp (-R) := by rw [← Real.exp_add]; congr 2; ring
        simpa using h1.sub h2
      have hb_neg :
          Tendsto (fun R : ℝ ↦
            Real.exp (u * (-R)) * deriv airyAi (-R) - u * Real.exp (u * (-R)) * airyAi (-R))
            atTop (𝓝 0) := by
        obtain ⟨D₂, _, hD₂⟩ := exists_abs_deriv_airyAi_div_sqrt_le
        have h1 : Tendsto (fun R : ℝ ↦ Real.exp (u * (-R)) * deriv airyAi (-R)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            (by simpa using Tendsto.const_mul (D₂ * (2 * u⁻¹)) (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hu)))))
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
          have hR0 : 0 ≤ R := by linarith
          have hsq_le : Real.sqrt R ≤ R := by nlinarith [Real.sq_sqrt hR0, Real.sqrt_nonneg R]
          have hm := mul_exp_neg_le_div (half_pos hu) hR0
          rw [show -2 * (u / 2) * R = u * (-R) by ring, show (u / 2)⁻¹ = 2 * u⁻¹ by ring] at hm
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hder : |deriv airyAi (-R)| ≤ D₂ * Real.sqrt R :=
            (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mp (hD₂ R hR)
          calc Real.exp (u * (-R)) * |deriv airyAi (-R)|
              ≤ Real.exp (u * (-R)) * (D₂ * R) :=
                mul_le_mul_of_nonneg_left (hder.trans (mul_le_mul_of_nonneg_left hsq_le
                  (by positivity))) (Real.exp_pos _).le
            _ = D₂ * (R * Real.exp (u * (-R))) := by ring
            _ ≤ D₂ * (2 * u⁻¹ * Real.exp (-(u / 2) * R)) :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ = D₂ * (2 * u⁻¹) * Real.exp (-(u / 2 * R)) := by rw [neg_mul, ← mul_assoc]
        have h2 : Tendsto (fun R : ℝ ↦ u * Real.exp (u * (-R)) * airyAi (-R)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            (by simpa using Tendsto.const_mul (u * C₀) (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu))))
          filter_upwards with R
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
          calc u * Real.exp (u * (-R)) * |airyAi (-R)|
              ≤ u * Real.exp (u * (-R)) * C₀ :=
                mul_le_mul_of_nonneg_left (hC₀ (-R)) (by positivity)
            _ = u * C₀ * Real.exp (-(u * R)) := by rw [mul_neg]; ring
        simpa using h1.sub h2
      have hlim_zero :
          Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
            (x * Real.exp (u * x) * airyAi x - u ^ 2 * (Real.exp (u * x) * airyAi x)))
            atTop (𝓝 0) := by
        simpa using (hb_pos.sub hb_neg).congr fun R ↦ (hsub R).symm
      have hlim_int :=
        intervalIntegral_tendsto_integral hdiff_int tendsto_neg_atTop_atBot tendsto_id
      have h0 : ∫ x : ℝ, (x * Real.exp (u * x) * airyAi x -
          u ^ 2 * (Real.exp (u * x) * airyAi x)) = 0 :=
        tendsto_nhds_unique hlim_int hlim_zero
      rw [integral_sub hint1 hint2, integral_const_mul] at h0
      exact sub_eq_zero.mp h0
    exact hd.congr_deriv hibp
  have hconst_mul : ∃ C : ℝ, ∀ u > (0 : ℝ), G u = C * Real.exp (u ^ 3 / 3) := by
    let H : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 3 / 3)) * G u
    have hH_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt H 0 u := by
      intro u hu
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 3 / 3)))
          (-(u ^ 2) * Real.exp (-(u ^ 3 / 3))) u := by
        have hd := (((hasDerivAt_id u).fun_pow 3).div_const 3).fun_neg
        refine (hd.exp).congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat]; ring
      exact (he.mul (hG_deriv u hu)).congr_deriv (by ring)
    refine ⟨H 1, fun u hu ↦ ?_⟩
    have hHu := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hH_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hH_deriv r hr).deriv) (mem_Ioi.mpr hu) (mem_Ioi.mpr zero_lt_one)
    calc G u = Real.exp (u ^ 3 / 3) * H u := by
          dsimp only [H]
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (u ^ 3 / 3) * H 1 := by rw [hHu]
      _ = H 1 * Real.exp (u ^ 3 / 3) := mul_comm _ _
  obtain ⟨C, hC_eq⟩ := hconst_mul
  obtain ⟨Lneg, hLneg⟩ := tendsto_intervalIntegral_airyAi_Iic
  set Lpos : ℝ := ∫ x in Set.Ioi (0 : ℝ), airyAi x
  have hLpos : Tendsto (fun B : ℝ ↦ ∫ x in (0 : ℝ)..B, airyAi x) atTop (𝓝 Lpos) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrableOn_airyAi_Ioi tendsto_id
  have hL_sum : Lneg + Lpos = 1 := by
    have hsum : Tendsto (fun R : ℝ × ℝ ↦
        (∫ x in (-R.1)..(0 : ℝ), airyAi x) + (∫ x in (0 : ℝ)..R.2, airyAi x))
        (atTop ×ˢ atTop) (𝓝 (Lneg + Lpos)) :=
      (hLneg.comp tendsto_fst).add (hLpos.comp tendsto_snd)
    have hsum' := hsum.congr fun R : ℝ × ℝ ↦
      intervalIntegral.integral_add_adjacent_intervals
        (continuous_airyAi.intervalIntegrable (-R.1) 0) (continuous_airyAi.intervalIntegrable 0 R.2)
    exact tendsto_nhds_unique hsum' tendsto_intervalIntegral_airyAi
  obtain ⟨C₀, _, hC₀⟩ := exists_abs_airyAi_le
  have hleft_lim :
      Tendsto (fun u : ℝ ↦ ∫ x in Set.Iic (0 : ℝ), Real.exp (u * x) * airyAi x)
        (𝓝[>] (0 : ℝ)) (𝓝 Lneg) := by
    have hk := tendsto_integral_Iic_mul_airyAi_of_kernel
      (fun u t ↦ Real.exp (-u * t)) (fun u t ↦ -u * Real.exp (-u * t))
      (fun _ _ ↦ by simp)
      (fun u _ t ↦ ((hasDerivAt_id t).const_mul (-u)).exp.congr_deriv
        (by simp only [id_eq, mul_one]; ring))
      (fun u _ ↦ by fun_prop)
      (fun u hu t _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (Real.exp_pos _).le)
      (fun u hu ↦ ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).const_mul C₀).mono'
        (by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-u * t) * airyAi (-t)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-u * t) * |airyAi (-t)| ≤ Real.exp (-u * t) * C₀ :=
                mul_le_mul_of_nonneg_left (hC₀ (-t)) (Real.exp_pos _).le
            _ = C₀ * Real.exp (-u * t) := mul_comm _ _))
      (fun u hu ↦ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).const_mul (-u))
      (fun u hu ↦ Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu)))
      (fun T _ ↦ by
        simpa using ((by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-u * T)).tendsto 0).mono_left nhdsWithin_le_nhds)
      Lneg hLneg
    refine hk.congr fun u ↦ setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    congr 2; ring
  have hright_lim :
      Tendsto (fun u : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (u * x) * airyAi x)
        (𝓝[>] (0 : ℝ)) (𝓝 Lpos) := by
    obtain ⟨C₂, _, hC₂⟩ := exists_abs_airyAi_le_exp_neg 2 (by norm_num)
    have hdom : IntegrableOn (fun x : ℝ ↦ C₂ * Real.exp (-1 * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul C₂
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ C₂ * Real.exp (-1 * x)) ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with u _
      exact (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (u * x) * airyAi x).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (u * x) ≤ Real.exp (1 * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2.le hx.le)
      calc Real.exp (u * x) * |airyAi x|
          ≤ Real.exp (1 * x) * (C₂ * Real.exp (-2 * x)) :=
            mul_le_mul hexp (hC₂ x hx.le) (abs_nonneg _) (Real.exp_pos _).le
        _ = C₂ * Real.exp (-1 * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      simpa using ((by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (u * x) * airyAi x).tendsto 0).mono_left nhdsWithin_le_nhds
  have hG_lim_1 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← hL_sum]
    refine (hleft_lim.add hright_lim).congr'
      (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    have hint := integrable_exp_mul_airyAi_of_pos hu
    dsimp only [G]
    symm
    calc ∫ x : ℝ, Real.exp (u * x) * airyAi x
        = ∫ x in Set.univ, Real.exp (u * x) * airyAi x := setIntegral_univ.symm
      _ = ∫ x in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), Real.exp (u * x) * airyAi x := by
            rw [Set.Iic_union_Ioi]
      _ = (∫ x in Set.Iic (0 : ℝ), Real.exp (u * x) * airyAi x) +
            ∫ x in Set.Ioi (0 : ℝ), Real.exp (u * x) * airyAi x :=
            setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
              hint.integrableOn
  have hG_lim_C : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have hc : Tendsto (fun u : ℝ ↦ C * Real.exp (u ^ 3 / 3)) (𝓝[>] (0 : ℝ))
        (𝓝 (C * Real.exp ((0 : ℝ) ^ 3 / 3))) :=
      (((by fun_prop : Continuous fun u : ℝ ↦ C * Real.exp (u ^ 3 / 3)).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    simpa using hc.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ (hC_eq u hu).symm)
  have hC1 : C = 1 := tendsto_nhds_unique hG_lim_C hG_lim_1
  change G s = Real.exp (s ^ 3 / 3)
  rw [hC_eq s hs, hC1, one_mul]

end Real
