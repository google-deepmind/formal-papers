module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.MellinInversion

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Convergence Strips, Logarithmic Pullback, and Uniqueness for the Mellin Transform

This module develops the functional-analytic and complex-analytic strip theory of the Mellin
transform `mellin f s = ∫ t in Set.Ioi 0, (t : ℂ) ^ (s - 1) • f t` for functions `f : ℝ → E`
valued in a complex normed space `E`:

1. **Logarithmic pullback, weighted $L^1$ seminorms, and convergence domains**:
   `MeasureTheory.mellinLogPullback σ f u = Real.exp (-σ * u) • f (Real.exp (-u))` identifies
   the multiplicative half-line `(0, ∞)` with additive `ℝ`, equating `MellinConvergent f s` to
   Lebesgue integrability of `mellinLogPullback s.re f`, rewriting `mellin f s` as the Fourier
   transform `𝓕 (mellinLogPullback s.re f) (s.im / (2 * π))`, and bounding `‖mellin f s‖` by
   the real-abscissa seminorm `MeasureTheory.mellinL1Norm f s.re`.
2. **Strip convexity and Hölder log-convexity**:
   `MeasureTheory.mellinDomain f = {s : ℂ | MellinConvergent f s}` depends only on `s.re`, is
   invariant under vertical shifts, and is convex over `ℝ`. Moreover, `mellinL1Norm f` is
   log-convex across every closed interval `[σ₁, σ₂]` of convergence abscissae.
3. **Vertical continuity and Riemann--Lebesgue decay**:
   along any convergent vertical line `σ + i y`, `y ↦ mellin f (σ + y * I)` is continuous and
   vanishes along `Filter.cocompact ℝ` (hence as `y → +∞` and `y → -∞`).
4. **Almost-everywhere Mellin inversion and vertical-line uniqueness**:
   for complete `E`, distributional Fourier inversion on `L¹(ℝ, E) ↪ 𝓢'(ℝ, E)` yields
   `mellinInv σ (mellin f) =ᵐ[volume.restrict (Set.Ioi 0)] f` whenever `MellinConvergent f σ`
   and `Complex.VerticalIntegrable (mellin f) σ`, without assuming continuity of `f`. Moreover,
   agreement of `mellin f` and `mellin g` along a single convergent vertical line forces
   almost-everywhere equality on `(0, ∞)` (and pointwise equality under `ContinuousOn`).
5. **Iterated complex derivatives and analyticity on open vertical strips**:
   under power-law bounds `f =O[atTop] (· ^ (-a))` and `f =O[𝓝[>] 0] (· ^ (-b))`, every iterated
   derivative `iteratedDeriv n (mellin f) s` on `Complex.HadamardThreeLines.verticalStrip b a`
   equals `mellin (fun t ↦ (Real.log t) ^ n • f t) s`, and `mellin f` is `C^ω` (`ContDiffOn ℂ ⊤`)
   and complex analytic (`AnalyticOnNhd ℂ`) on the open strip.

## Main declarations

- `MeasureTheory.mellinLogPullback`: exponential-logarithmic pullback
  `u ↦ Real.exp (-σ * u) • f (Real.exp (-u))` from `(0, ∞)` to `ℝ`.
- `MeasureTheory.mellinL1Norm`: weighted $L^1$ seminorm
  `∫ t in Set.Ioi 0, t ^ (σ - 1) * ‖f t‖` at real abscissa `σ`.
- `MeasureTheory.mellinDomain`: convergence domain `{s : ℂ | MellinConvergent f s}`.
- `MeasureTheory.mellinConvergent_iff_re`,
  `MeasureTheory.mellinConvergent_iff_integrable_mellinLogPullback`,
  `MeasureTheory.mellin_eq_fourier_mellinLogPullback`,
  `MeasureTheory.norm_mellin_le_mellinL1Norm`: logarithmic-pullback Fourier dictionary and
  vertical $L^1$ norm bound.
- `MellinConvergent.mono_strip`, `MeasureTheory.convex_mellinDomain`,
  `MeasureTheory.mellinL1Norm_le_rpow_mul_rpow`,
  `MeasureTheory.norm_mellin_le_rpow_mul_rpow`: strip convexity and Hölder log-convexity.
- `MeasureTheory.continuous_mellin_vertical`,
  `MeasureTheory.tendsto_mellin_vertical_cocompact`,
  `MeasureTheory.tendsto_mellin_vertical_atTop`,
  `MeasureTheory.tendsto_mellin_vertical_atBot`: vertical continuity and Riemann--Lebesgue decay.
- `MeasureTheory.mellinInv_mellin_ae_eq`,
  `MeasureTheory.ae_eq_zero_of_mellin_vertical_eq_zero`,
  `MeasureTheory.ae_eq_of_mellin_vertical_eq`,
  `MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq`: almost-everywhere Mellin inversion and
  vertical-line uniqueness on `(0, ∞)`.
- `MeasureTheory.mellinConvergent_log_pow_smul_of_isBigO_rpow`,
  `MeasureTheory.iteratedDeriv_mellin_of_isBigO_rpow`,
  `MeasureTheory.contDiffOn_mellin_verticalStrip`,
  `MeasureTheory.analyticOnNhd_mellin_verticalStrip`: iterated logarithmic-moment derivatives,
  smoothness, and complex analyticity on open vertical strips.
- `MeasureTheory.exists_mem_mellinDomain_one`,
  `MeasureTheory.exists_notMem_mellinDomain_one`: non-vacuity and non-tautology witnesses for
  `mellinDomain` on `ℝ → ℂ`.

## References

* Duc Trong Dang, Van Ha Hoang, Phuc Hung Thai, *Nonparametric density estimation for stationary
  processes under multiplicative measurement errors*, arXiv:2403.13410 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Asymptotics Set Real Complex SchwartzMap
open scoped Topology FourierTransform ENNReal ContDiff

namespace MeasureTheory

/-! ### Logarithmic pullback, weighted $L^1$ seminorm, and Mellin convergence domain -/

section PullbackDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential-logarithmic pullback of `f : ℝ → E` at real abscissa `σ`, sending `u : ℝ` to
`Real.exp (-σ * u) • f (Real.exp (-u))`. Under `t = Real.exp (-u)`, Haar measure `dt / t` on
`(0, ∞)` pulls back to Lebesgue measure `du` on `ℝ`. -/
noncomputable def mellinLogPullback (σ : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  Real.exp (-σ * u) • f (Real.exp (-u))

/-- Function-level unfolding equation for `MeasureTheory.mellinLogPullback`. -/
theorem mellinLogPullback_def (σ : ℝ) (f : ℝ → E) :
    mellinLogPullback σ f = fun u ↦ Real.exp (-σ * u) • f (Real.exp (-u)) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.mellinLogPullback`. -/
@[simp, grind =]
theorem mellinLogPullback_apply (σ : ℝ) (f : ℝ → E) (u : ℝ) :
    mellinLogPullback σ f u = Real.exp (-σ * u) • f (Real.exp (-u)) := by
  rfl

/-- The logarithmic Mellin pullback of the zero function vanishes identically. -/
@[simp]
theorem mellinLogPullback_zero (σ : ℝ) :
    mellinLogPullback σ (0 : ℝ → E) = 0 := by
  ext u; simp [mellinLogPullback_apply]

/-- Additivity of `MeasureTheory.mellinLogPullback` in the function argument. -/
@[simp]
theorem mellinLogPullback_add (σ : ℝ) (f g : ℝ → E) :
    mellinLogPullback σ (f + g) = mellinLogPullback σ f + mellinLogPullback σ g := by
  ext u; simp [mellinLogPullback_apply, smul_add]

/-- Negation equivariance of `MeasureTheory.mellinLogPullback`. -/
@[simp]
theorem mellinLogPullback_neg (σ : ℝ) (f : ℝ → E) :
    mellinLogPullback σ (-f) = -mellinLogPullback σ f := by
  ext u; simp [mellinLogPullback_apply]

/-- Compatibility of `MeasureTheory.mellinLogPullback` with subtraction. -/
@[simp]
theorem mellinLogPullback_sub (σ : ℝ) (f g : ℝ → E) :
    mellinLogPullback σ (f - g) = mellinLogPullback σ f - mellinLogPullback σ g := by
  ext u; simp [mellinLogPullback_apply, smul_sub]

/-- Scalar multiplication equivariance of `MeasureTheory.mellinLogPullback` for actions commuting
with `ℝ`. -/
@[simp]
theorem mellinLogPullback_smul {𝕜 : Type*} [SMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (σ : ℝ) (c : 𝕜) (f : ℝ → E) :
    mellinLogPullback σ (c • f) = c • mellinLogPullback σ f := by
  ext u; simp [mellinLogPullback_apply, smul_comm]

end PullbackDefs

section L1NormDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Weighted $L^1$ seminorm `∫ t in Set.Ioi 0, t ^ (σ - 1) * ‖f t‖` governing absolute
convergence of the Mellin integral along the vertical line `Re s = σ`. -/
noncomputable def mellinL1Norm (f : ℝ → E) (σ : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, t ^ (σ - 1) * ‖f t‖

/-- Definitional unfolding of `MeasureTheory.mellinL1Norm`. -/
theorem mellinL1Norm_def (f : ℝ → E) (σ : ℝ) :
    mellinL1Norm f σ = ∫ t : ℝ in Ioi 0, t ^ (σ - 1) * ‖f t‖ := by
  rfl

/-- The Mellin $L^1$ seminorm is nonnegative for every function `f` and real abscissa `σ`. -/
theorem mellinL1Norm_nonneg (f : ℝ → E) (σ : ℝ) :
    0 ≤ mellinL1Norm f σ := by
  rw [mellinL1Norm_def]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)

/-- The weighted Mellin $L^1$ seminorm of the zero function is `0`. -/
@[simp]
theorem mellinL1Norm_zero (σ : ℝ) :
    mellinL1Norm (0 : ℝ → E) σ = 0 := by
  simp [mellinL1Norm_def]

/-- The weighted Mellin $L^1$ seminorm is invariant under negation of `f`. -/
@[simp]
theorem mellinL1Norm_neg (f : ℝ → E) (σ : ℝ) :
    mellinL1Norm (-f) σ = mellinL1Norm f σ := by
  simp [mellinL1Norm_def]

/-- Almost-everywhere equal functions on `(0, ∞)` have equal Mellin $L^1$ seminorms. -/
theorem mellinL1Norm_congr_ae {f g : ℝ → E} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (σ : ℝ) :
    mellinL1Norm f σ = mellinL1Norm g σ := by
  rw [mellinL1Norm_def, mellinL1Norm_def]
  exact integral_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Evaluating `‖mellinLogPullback σ f u‖` yields `Real.exp (-σ * u) * ‖f (Real.exp (-u))‖`. -/
theorem norm_mellinLogPullback [NormedSpace ℝ E] (σ : ℝ) (f : ℝ → E) (u : ℝ) :
    ‖mellinLogPullback σ f u‖ = Real.exp (-σ * u) * ‖f (Real.exp (-u))‖ := by
  rw [mellinLogPullback_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Change of variables `t = Real.exp (-u)` identifies the $L^1(ℝ)$ norm of
`mellinLogPullback σ f` with `mellinL1Norm f σ`. -/
theorem integral_norm_mellinLogPullback [NormedSpace ℝ E] (f : ℝ → E) (σ : ℝ) :
    (∫ u : ℝ, ‖mellinLogPullback σ f u‖) = mellinL1Norm f σ := by
  have hsub := integral_comp_exp (fun t : ℝ ↦ t ^ (σ - 1) * ‖f t‖)
  rw [mellinL1Norm_def, ← hsub, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [norm_mellinLogPullback, neg_neg, smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos u),
    Real.log_exp, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end L1NormDefs

/-! ### Logarithmic pullback equivalence and vertical $L^1$ bounds -/

section PullbackEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Mellin convergence domain `{s : ℂ | MellinConvergent f s}` of `f : ℝ → E`. -/
def mellinDomain (f : ℝ → E) : Set ℂ :=
  {s : ℂ | MellinConvergent f s}

/-- Definitional unfolding of `MeasureTheory.mellinDomain`. -/
theorem mellinDomain_def (f : ℝ → E) :
    mellinDomain f = {s : ℂ | MellinConvergent f s} := by
  rfl

/-- Membership characterization for `MeasureTheory.mellinDomain`. -/
@[simp, grind =]
theorem mem_mellinDomain_iff {f : ℝ → E} {s : ℂ} :
    s ∈ mellinDomain f ↔ MellinConvergent f s := by
  rfl

/-- The Mellin convergence domain of the zero function is all of `ℂ`. -/
@[simp]
theorem mellinDomain_zero :
    mellinDomain (0 : ℝ → E) = univ := by
  ext s
  simp [MellinConvergent, IntegrableOn]

private lemma aestronglyMeasurable_of_mellinConvergent {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (1 - s)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  refine (hpow.aestronglyMeasurable measurableSet_Ioi |>.smul hf.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (t : ℂ) ^ (1 - s) • ((t : ℂ) ^ (s - 1) • f t) = f t
  rw [smul_smul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),
    sub_add_sub_cancel', sub_self, Complex.cpow_zero, one_smul]

/-- Convergence of the Mellin integral at `s : ℂ` depends only on the real part `s.re`. -/
theorem mellinConvergent_iff_re {f : ℝ → E} {s : ℂ} :
    MellinConvergent f s ↔ MellinConvergent f (s.re : ℂ) := by
  constructor <;> intro h
  · have hfm := aestronglyMeasurable_of_mellinConvergent h
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm,
      Complex.ofReal_re]
    exact (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 h
  · have hfm := aestronglyMeasurable_of_mellinConvergent h
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm]
    simpa only [Complex.ofReal_re] using
      (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 h

/-- Dot-notation projection from `MellinConvergent f s` to the real abscissa `(s.re : ℂ)`. -/
theorem _root_.MellinConvergent.re {f : ℝ → E} {s : ℂ} (hf : MellinConvergent f s) :
    MellinConvergent f (s.re : ℂ) :=
  mellinConvergent_iff_re.1 hf

/-- Lift `MellinConvergent` from the real abscissa `(s.re : ℂ)` to `s`. -/
theorem _root_.MellinConvergent.of_re {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f (s.re : ℂ)) : MellinConvergent f s :=
  mellinConvergent_iff_re.2 hf

/-- Vertical shift invariance of `MellinConvergent`: adding `(y : ℂ) * I` preserves
convergence. -/
@[simp]
theorem mellinConvergent_add_mul_I_iff {f : ℝ → E} {s : ℂ} (y : ℝ) :
    MellinConvergent f (s + (y : ℂ) * I) ↔ MellinConvergent f s := by
  rw [mellinConvergent_iff_re, mellinConvergent_iff_re (s := s)]
  simp

/-- Vertical shift invariance of `mellinDomain`: adding `(y : ℂ) * I` preserves membership. -/
theorem add_mul_I_mem_mellinDomain_iff {f : ℝ → E} {s : ℂ} (y : ℝ) :
    s + (y : ℂ) * I ∈ mellinDomain f ↔ s ∈ mellinDomain f := by
  simp

/-- At a real abscissa `σ : ℝ`, `MellinConvergent f σ` is equivalent to Lebesgue integrability
of `mellinLogPullback σ f` on `ℝ`. -/
theorem mellinConvergent_ofReal_iff_integrable_mellinLogPullback {f : ℝ → E} {σ : ℝ} :
    MellinConvergent f σ ↔ Integrable (mellinLogPullback σ f) volume := by
  rw [MellinConvergent, ← integrable_comp_exp]
  have hneg : Integrable (fun u : ℝ ↦ Real.exp (-σ * u) • f (Real.exp (-u))) volume ↔
      Integrable (fun u : ℝ ↦ Real.exp (σ * u) • f (Real.exp u)) volume := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [neg_mul, mul_neg, neg_neg] using h.comp_neg
    · simpa only [neg_mul, mul_neg] using h.comp_neg
  rw [mellinLogPullback_def, hneg]
  refine integrable_congr (.of_forall fun u ↦ ?_)
  dsimp only
  have hexp : ((Real.exp u : ℂ) * (Real.exp u : ℂ) ^ ((σ : ℂ) - 1)) =
      (Real.exp (σ * u) : ℂ) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (Real.exp_pos u).le, ← Complex.ofReal_mul]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  rw [← Complex.coe_smul (Real.exp u), smul_smul, hexp, Complex.coe_smul]

/-- For every `s : ℂ`, `MellinConvergent f s` holds if and only if `mellinLogPullback s.re f`
is Lebesgue integrable on `ℝ`. -/
theorem mellinConvergent_iff_integrable_mellinLogPullback {f : ℝ → E} {s : ℂ} :
    MellinConvergent f s ↔ Integrable (mellinLogPullback s.re f) volume :=
  mellinConvergent_iff_re.trans mellinConvergent_ofReal_iff_integrable_mellinLogPullback

/-- The Mellin transform at `s` equals the Fourier transform of `mellinLogPullback s.re f`
evaluated at frequency `s.im / (2 * π)`. -/
theorem mellin_eq_fourier_mellinLogPullback (f : ℝ → E) (s : ℂ) :
    mellin f s = 𝓕 (mellinLogPullback s.re f) (s.im / (2 * π)) :=
  mellin_eq_fourier f

/-- On `(0, ∞)`, the Bochner integral of the norm of the Mellin integrand at `s` equals
`mellinL1Norm f s.re`. -/
theorem integral_norm_cpow_smul_Ioi_eq_mellinL1Norm (f : ℝ → E) (s : ℂ) :
    (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) • f t‖) = mellinL1Norm f s.re := by
  rw [mellinL1Norm_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]

/-- Uniform vertical bound: `‖mellin f s‖ ≤ mellinL1Norm f s.re` for every `f` and `s : ℂ`. -/
theorem norm_mellin_le_mellinL1Norm (f : ℝ → E) (s : ℂ) :
    ‖mellin f s‖ ≤ mellinL1Norm f s.re := by
  rw [mellin, ← integral_norm_cpow_smul_Ioi_eq_mellinL1Norm]
  exact norm_integral_le_integral_norm _

end PullbackEquiv

/-! ### Strip convexity and Hölder log-convexity -/

section StripConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Strip monotonicity / interpolation of Mellin convergence**: if `MellinConvergent f` holds
at `s₁` and `s₂`, then it holds at every `s` with `s₁.re ≤ s.re ≤ s₂.re`. -/
theorem _root_.MellinConvergent.mono_strip {f : ℝ → E} {s₁ s₂ s : ℂ}
    (h₁ : MellinConvergent f s₁) (h₂ : MellinConvergent f s₂)
    (hs₁ : s₁.re ≤ s.re) (hs₂ : s.re ≤ s₂.re) :
    MellinConvergent f s := by
  have hfm := aestronglyMeasurable_of_mellinConvergent h₁
  have hn₁ := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 h₁
  have hn₂ := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 h₂
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm]
  refine (hn₁.add hn₂).mono' ?_ ?_
  · refine ((continuousOn_of_forall_continuousAt fun t ht ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi).mul hfm.norm
    exact continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (norm_nonneg _)), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt 1 t with h1t | h1t
    · exact le_add_of_nonneg_of_le (rpow_nonneg ht0.le _)
        (rpow_le_rpow_of_exponent_le h1t (by linarith))
    · exact le_add_of_le_of_nonneg
        (rpow_le_rpow_of_exponent_ge ht0 h1t.le (by linarith)) (rpow_nonneg ht0.le _)

private lemma convex_combo_bounds {x y a b : ℝ} (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : x ≤ a * x + b * y ∧ a * x + b * y ≤ y := by
  refine ⟨?_, ?_⟩
  · calc x = (a + b) * x := by rw [hab, one_mul]
      _ = a * x + b * x := add_mul a b x
      _ ≤ a * x + b * y := add_le_add_right (mul_le_mul_of_nonneg_left hxy hb) _
  · calc a * x + b * y ≤ a * y + b * y := add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) _
      _ = (a + b) * y := (add_mul a b y).symm
      _ = y := by rw [hab, one_mul]

/-- The Mellin convergence domain `mellinDomain f` is convex over `ℝ`. -/
theorem convex_mellinDomain (f : ℝ → E) :
    Convex ℝ (mellinDomain f) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  rw [mem_mellinDomain_iff] at hs₁ hs₂ ⊢
  have hre : (a • s₁ + b • s₂).re = a * s₁.re + b * s₂.re := by simp
  rcases le_total s₁.re s₂.re with hle | hle
  · obtain ⟨h₁, h₂⟩ := convex_combo_bounds hle ha hb hab
    exact hs₁.mono_strip hs₂ (hre ▸ h₁) (hre ▸ h₂)
  · obtain ⟨h₁, h₂⟩ := convex_combo_bounds hle hb ha (add_comm b a ▸ hab)
    rw [add_comm (b * s₂.re)] at h₁ h₂
    exact hs₂.mono_strip hs₁ (hre ▸ h₁) (hre ▸ h₂)

/-- **Hölder log-convexity of `mellinL1Norm`**: for abscissae `σ₁, σ₂ : ℝ` at which `f` is
Mellin convergent and `θ ∈ [0, 1]`,
`mellinL1Norm f ((1 - θ) * σ₁ + θ * σ₂) ≤ mellinL1Norm f σ₁ ^ (1 - θ) * mellinL1Norm f σ₂ ^ θ`. -/
theorem mellinL1Norm_le_rpow_mul_rpow {f : ℝ → E} {σ₁ σ₂ θ : ℝ}
    (h₁ : MellinConvergent f σ₁) (h₂ : MellinConvergent f σ₂)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    mellinL1Norm f ((1 - θ) * σ₁ + θ * σ₂) ≤
      mellinL1Norm f σ₁ ^ (1 - θ) * mellinL1Norm f σ₂ ^ θ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hf_meas : AEStronglyMeasurable f μ := aestronglyMeasurable_of_mellinConvergent h₁
  have hint₁ : Integrable (fun t : ℝ ↦ t ^ (σ₁ - 1) * ‖f t‖) μ := by
    simpa [IntegrableOn] using
      (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hf_meas (s := σ₁)).1 h₁
  have hint₂ : Integrable (fun t : ℝ ↦ t ^ (σ₂ - 1) * ‖f t‖) μ := by
    simpa [IntegrableOn] using
      (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hf_meas (s := σ₂)).1 h₂
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ₁
  have hsum : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
  set g₁ : ℝ → ℝ := fun t ↦ t ^ (σ₁ - 1) * ‖f t‖
  set g₂ : ℝ → ℝ := fun t ↦ t ^ (σ₂ - 1) * ‖f t‖
  set g : ℝ → ℝ := fun t ↦ t ^ (((1 - θ) * σ₁ + θ * σ₂) - 1) * ‖f t‖
  have hg₁_nn : ∀ᵐ t ∂μ, 0 ≤ g₁ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)
  have hg₂_nn : ∀ᵐ t ∂μ, 0 ≤ g₂ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)
  have hg_nn : ∀ᵐ t ∂μ, 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)
  have hg_eq : ∀ᵐ t ∂μ, g t = g₁ t ^ (1 - θ) * g₂ t ^ θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [g, g₁, g₂]
    have ht0 : 0 < t := ht
    rw [mul_rpow (rpow_nonneg ht0.le _) (norm_nonneg _),
      mul_rpow (rpow_nonneg ht0.le _) (norm_nonneg _),
      ← rpow_mul ht0.le, ← rpow_mul ht0.le,
      mul_mul_mul_comm, ← rpow_add ht0, ← rpow_add_of_nonneg (norm_nonneg _) h1θ hθ₀,
      hsum, rpow_one]
    congr 2
    ring
  have hg_meas : AEStronglyMeasurable g μ := by
    refine ((continuousOn_of_forall_continuousAt fun t ht ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi).mul hf_meas.norm
    exact continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))
  rw [mellinL1Norm_def, mellinL1Norm_def, mellinL1Norm_def]
  change ∫ t, g t ∂μ ≤ (∫ t, g₁ t ∂μ) ^ (1 - θ) * (∫ t, g₂ t ∂μ) ^ θ
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas,
    integral_eq_lintegral_of_nonneg_ae hg₁_nn hint₁.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hg₂_nn hint₂.aestronglyMeasurable,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono ?_ ?_
  · exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg h1θ
        ((ofReal_integral_eq_lintegral_ofReal hint₁ hg₁_nn).symm ▸ ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hθ₀
        ((ofReal_integral_eq_lintegral_ofReal hint₂ hg₂_nn).symm ▸ ENNReal.ofReal_ne_top))
  · calc
      ∫⁻ t, ENNReal.ofReal (g t) ∂μ
        = ∫⁻ t, ENNReal.ofReal (g₁ t) ^ (1 - θ) * ENNReal.ofReal (g₂ t) ^ θ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hg_eq, hg₁_nn, hg₂_nn] with t hteq h1n h2n
          rw [hteq, ENNReal.ofReal_mul (rpow_nonneg h1n _),
            ENNReal.ofReal_rpow_of_nonneg h1n h1θ,
            ENNReal.ofReal_rpow_of_nonneg h2n hθ₀]
      _ ≤ (∫⁻ t, ENNReal.ofReal (g₁ t) ∂μ) ^ (1 - θ) *
            (∫⁻ t, ENNReal.ofReal (g₂ t) ∂μ) ^ θ :=
          ENNReal.lintegral_mul_norm_pow_le
            hint₁.aestronglyMeasurable.aemeasurable.ennreal_ofReal
            hint₂.aestronglyMeasurable.aemeasurable.ennreal_ofReal h1θ hθ₀ hsum

/-- Interpolated vertical $L^1$ bound on `‖mellin f s‖` across a closed strip `[σ₁, σ₂]`:
for any `s : ℂ` with `s.re = (1 - θ) * σ₁ + θ * σ₂` (`0 ≤ θ ≤ 1`),
`‖mellin f s‖ ≤ mellinL1Norm f σ₁ ^ (1 - θ) * mellinL1Norm f σ₂ ^ θ`. -/
theorem norm_mellin_le_rpow_mul_rpow {f : ℝ → E} {σ₁ σ₂ θ : ℝ} {s : ℂ}
    (h₁ : MellinConvergent f σ₁) (h₂ : MellinConvergent f σ₂)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hs : s.re = (1 - θ) * σ₁ + θ * σ₂) :
    ‖mellin f s‖ ≤ mellinL1Norm f σ₁ ^ (1 - θ) * mellinL1Norm f σ₂ ^ θ :=
  (norm_mellin_le_mellinL1Norm f s).trans
    (hs ▸ mellinL1Norm_le_rpow_mul_rpow h₁ h₂ hθ₀ hθ₁)

end StripConvexity

/-! ### Vertical continuity and Riemann--Lebesgue decay -/

section RiemannLebesgue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma mellin_vertical_eq_fourier (f : ℝ → E) (σ y : ℝ) :
    mellin f (σ + y * I) = 𝓕 (mellinLogPullback σ f) (y / (2 * π)) := by
  rw [mellin_eq_fourier_mellinLogPullback]
  simp

/-- Along a convergent vertical line `Re s = σ`, `y ↦ mellin f (σ + y * I)` is continuous. -/
theorem continuous_mellin_vertical {f : ℝ → E} {σ : ℝ} (hf : MellinConvergent f σ) :
    Continuous (fun y : ℝ ↦ mellin f (σ + y * I)) := by
  have hg : Integrable (mellinLogPullback σ f) volume :=
    mellinConvergent_ofReal_iff_integrable_mellinLogPullback.1 hf
  have heq : (fun y : ℝ ↦ mellin f (σ + y * I)) =
      fun y : ℝ ↦ 𝓕 (mellinLogPullback σ f) (y / (2 * π)) :=
    funext (mellin_vertical_eq_fourier f σ)
  rw [heq]
  exact hg.continuous_fourier.comp (continuous_id.div_const (2 * π))

/-- **Riemann--Lebesgue theorem for the Mellin transform**: along every vertical line `σ + i y`,
`mellin f (σ + y * I)` tends to `0` along `Filter.cocompact ℝ`. When `f` is not Mellin
convergent at `σ`, the Bochner integral vanishes identically and the limit still holds. -/
theorem tendsto_mellin_vertical_cocompact (f : ℝ → E) (σ : ℝ) :
    Tendsto (fun y : ℝ ↦ mellin f (σ + y * I)) (cocompact ℝ) (𝓝 0) := by
  have hhomeo : Tendsto (fun y : ℝ ↦ y / (2 * π)) (cocompact ℝ) (cocompact ℝ) := by
    have h2π : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact (Homeomorph.mulRight₀ (2 * π)⁻¹ (inv_ne_zero h2π)).toCocompactMap.cocompact_tendsto'
  have h := (Real.zero_at_infty_fourier (mellinLogPullback σ f)).comp hhomeo
  exact h.congr fun y ↦ (mellin_vertical_eq_fourier f σ y).symm

/-- Along every vertical line `σ + i y`, `mellin f (σ + y * I) → 0` as `y → +∞`. -/
theorem tendsto_mellin_vertical_atTop (f : ℝ → E) (σ : ℝ) :
    Tendsto (fun y : ℝ ↦ mellin f (σ + y * I)) atTop (𝓝 0) :=
  (tendsto_mellin_vertical_cocompact f σ).mono_left atTop_le_cocompact

/-- Along every vertical line `σ + i y`, `mellin f (σ + y * I) → 0` as `y → -∞`. -/
theorem tendsto_mellin_vertical_atBot (f : ℝ → E) (σ : ℝ) :
    Tendsto (fun y : ℝ ↦ mellin f (σ + y * I)) atBot (𝓝 0) :=
  (tendsto_mellin_vertical_cocompact f σ).mono_left atBot_le_cocompact

end RiemannLebesgue

/-! ### Almost-everywhere Mellin inversion and vertical-line uniqueness -/

section InversionAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Almost-everywhere Mellin inversion**: if `f` is Mellin convergent at `σ` and `mellin f` is
integrable along the vertical line `Re s = σ`, then `mellinInv σ (mellin f)` agrees with `f`
almost everywhere on `(0, ∞)` without any continuity hypothesis on `f`. -/
theorem mellinInv_mellin_ae_eq {f : ℝ → E} {σ : ℝ}
    (hf : MellinConvergent f σ) (hFf : Complex.VerticalIntegrable (mellin f) σ) :
    mellinInv σ (mellin f) =ᵐ[volume.restrict (Ioi 0)] f := by
  let g : ℝ → E := mellinLogPullback σ f
  have hg : Integrable g volume :=
    mellinConvergent_ofReal_iff_integrable_mellinLogPullback.1 hf
  have h2π : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hF_eq : (fun y : ℝ ↦ mellin f (σ + 2 * π * y * I)) = 𝓕 g := by
    ext y
    rw [mellin_eq_fourier_mellinLogPullback]
    simp [g, mul_div_cancel_left₀ y h2π]
  have hFg : Integrable (𝓕 g) volume := by
    have hint := hFf.comp_mul_left' h2π
    have hsub : (fun y : ℝ ↦ mellin f (σ + ((2 * π * y : ℝ) : ℂ) * I)) = 𝓕 g := by
      ext y
      simpa [mul_assoc] using congrFun hF_eq y
    exact hsub ▸ hint
  let u : Lp E 1 volume := (memLp_one_iff_integrable.2 hg).toLp g
  let v : Lp E 1 volume := (memLp_one_iff_integrable.2 hFg).toLp (𝓕 g)
  have hu : (u : ℝ → E) =ᵐ[volume] g := (memLp_one_iff_integrable.2 hg).coeFn_toLp
  have hv : (v : ℝ → E) =ᵐ[volume] 𝓕 g := (memLp_one_iff_integrable.2 hFg).coeFn_toLp
  have hFuv : 𝓕 (u : 𝓢'(ℝ, E)) = (v : 𝓢'(ℝ, E)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hg hu φ, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hv.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hae_v : 𝓕⁻ (v : ℝ → E) = 𝓕⁻ (𝓕 g) := by
    ext x
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hv.mono fun y hy ↦ by dsimp only; rw [hy])
  have hae_g : g =ᵐ[volume] 𝓕⁻ (𝓕 g) :=
    hu.symm.trans ((Lp.ae_eq_fourierInv_of_fourier_eq hFuv).trans (ae_of_all _ (congrFun hae_v)))
  have hnull : volume ((Ioi (0 : ℝ)) ∩ {x : ℝ | g (-Real.log x) ≠ 𝓕⁻ (𝓕 g) (-Real.log x)}) = 0 := by
    have himg : (fun u : ℝ ↦ Real.exp (-u)) '' {u : ℝ | g u ≠ 𝓕⁻ (𝓕 g) u} =
        (Ioi (0 : ℝ)) ∩ {x : ℝ | g (-Real.log x) ≠ 𝓕⁻ (𝓕 g) (-Real.log x)} := by
      ext x
      constructor
      · rintro ⟨u, hu_ne, rfl⟩
        exact ⟨Real.exp_pos (-u), by simpa using hu_ne⟩
      · rintro ⟨hx, hx_ne⟩
        exact ⟨-Real.log x, hx_ne, by simp [Real.exp_log hx]⟩
    rw [← himg]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      (Real.differentiable_exp.comp differentiable_neg).differentiableOn hae_g
  have hpoint : ∀ {x : ℝ}, 0 < x →
      (x : ℂ) ^ (-σ : ℂ) • g (-Real.log x) = f x := fun {x} hx ↦ by
    dsimp only [g]
    rw [mellinLogPullback_apply]
    have hmul : -σ * -Real.log x = Real.log x * σ := by ring
    rw [neg_neg, Real.exp_log hx, hmul, ← Real.rpow_def_of_pos hx,
      ← Complex.coe_smul, smul_smul,
      show (-σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hx.le,
      ← Complex.ofReal_mul, Real.rpow_neg hx.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hx σ).ne', Complex.ofReal_one, one_smul]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [mem_ofPred, not_imp] at hx
  refine ⟨hx.1, fun heq ↦ hx.2 ?_⟩
  rw [mellinInv_eq_fourierInv σ (mellin f) hx.1, hF_eq, ← heq, hpoint hx.1]

/-- **Vertical-line zero uniqueness**: if `f` is Mellin convergent at `σ` and `mellin f` vanishes
along the entire vertical line `σ + i y` (`y : ℝ`), then `f = 0` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_zero_of_mellin_vertical_eq_zero {f : ℝ → E} {σ : ℝ}
    (hf : MellinConvergent f σ) (hzero : ∀ y : ℝ, mellin f (σ + y * I) = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hFf : Complex.VerticalIntegrable (mellin f) σ := by
    simp [Complex.VerticalIntegrable, hzero]
  have hae := (mellinInv_mellin_ae_eq hf hFf).symm
  refine hae.trans (ae_of_all _ fun x ↦ ?_)
  simp [mellinInv, hzero]

/-- **Vertical-line uniqueness of the Mellin transform**: if `f` and `g` are Mellin convergent
at `σ` and `mellin f (σ + y * I) = mellin g (σ + y * I)` for all `y : ℝ`, then `f = g` almost
everywhere on `(0, ∞)`. -/
theorem ae_eq_of_mellin_vertical_eq {f g : ℝ → E} {σ : ℝ}
    (hf : MellinConvergent f σ) (hg : MellinConvergent g σ)
    (heq : ∀ y : ℝ, mellin f (σ + y * I) = mellin g (σ + y * I)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hsub_conv : MellinConvergent (f - g) σ := (hasMellin_sub hf hg).1
  have hsub_zero : ∀ y : ℝ, mellin (f - g) (σ + y * I) = 0 := fun y ↦ by
    have hf' : MellinConvergent f (σ + y * I) := MellinConvergent.of_re (by simpa using hf)
    have hg' : MellinConvergent g (σ + y * I) := MellinConvergent.of_re (by simpa using hg)
    change mellin (fun t ↦ f t - g t) (σ + y * I) = 0
    rw [(hasMellin_sub hf' hg').2, heq y, sub_self]
  filter_upwards [ae_eq_zero_of_mellin_vertical_eq_zero hsub_conv hsub_zero] with x hx
  exact sub_eq_zero.1 hx

/-- **Pointwise uniqueness on `(0, ∞)` for continuous functions**: if `f` and `g` are continuous
on `(0, ∞)`, Mellin convergent at `σ`, and have identical Mellin transforms along `σ + i y`,
then `Set.EqOn f g (Set.Ioi 0)`. -/
theorem eqOn_Ioi_of_mellin_vertical_eq {f g : ℝ → E} {σ : ℝ}
    (hf : MellinConvergent f σ) (hg : MellinConvergent g σ)
    (hfc : ContinuousOn f (Ioi 0)) (hgc : ContinuousOn g (Ioi 0))
    (heq : ∀ y : ℝ, mellin f (σ + y * I) = mellin g (σ + y * I)) :
    EqOn f g (Ioi 0) :=
  Measure.eqOn_open_of_ae_eq (ae_eq_of_mellin_vertical_eq hf hg heq) isOpen_Ioi hfc hgc

end InversionAndUniqueness

/-! ### Iterated complex derivatives and analyticity on open vertical strips -/

section IteratedDerivAndAnalyticity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma locallyIntegrableOn_log_smul {f : ℝ → E}
    (hfc : LocallyIntegrableOn f (Ioi 0)) :
    LocallyIntegrableOn (fun t : ℝ ↦ Real.log t • f t) (Ioi 0) :=
  hfc.continuousOn_smul isOpen_Ioi.isLocallyClosed
    (continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi))

/-- If `f` is locally integrable on `(0, ∞)` with `f =O[atTop] (· ^ (-a))` and
`f =O[𝓝[>] 0] (· ^ (-b))`, then every logarithmic moment `t ↦ (Real.log t) ^ n • f t` is Mellin
convergent throughout the open strip `Complex.HadamardThreeLines.verticalStrip b a`. -/
theorem mellinConvergent_log_pow_smul_of_isBigO_rpow {a b : ℝ} {f : ℝ → E}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a))) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (n : ℕ) {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip b a) :
    MellinConvergent (fun t : ℝ ↦ (Real.log t) ^ n • f t) s := by
  induction n generalizing f a b with
  | zero =>
    simpa using mellinConvergent_of_isBigO_rpow hfc hf_top hs.2 hf_bot hs.1
  | succ n ih =>
    obtain ⟨a', hsa', ha'a⟩ := exists_between hs.2
    obtain ⟨b', hbb', hsb'⟩ := exists_between hs.1
    have hstep := ih (locallyIntegrableOn_log_smul hfc)
      (isBigO_rpow_top_log_smul ha'a hf_top) (isBigO_rpow_zero_log_smul hbb' hf_bot)
      ⟨hsb', hsa'⟩
    simpa only [pow_succ, mul_smul] using hstep

/-- **Iterated complex derivatives of the Mellin transform**: under power-law bounds
`f =O[atTop] (· ^ (-a))` and `f =O[𝓝[>] 0] (· ^ (-b))`, for every `n : ℕ` and
`s ∈ Complex.HadamardThreeLines.verticalStrip b a`,
`iteratedDeriv n (mellin f) s = mellin (fun t ↦ (Real.log t) ^ n • f t) s`. -/
theorem iteratedDeriv_mellin_of_isBigO_rpow {a b : ℝ} {f : ℝ → E}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a))) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (n : ℕ) {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip b a) :
    iteratedDeriv n (mellin f) s = mellin (fun t : ℝ ↦ (Real.log t) ^ n • f t) s := by
  induction n generalizing f a b s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    obtain ⟨a', hsa', ha'a⟩ := exists_between hs.2
    obtain ⟨b', hbb', hsb'⟩ := exists_between hs.1
    have hderiv_eq : deriv (mellin f) =ᶠ[𝓝 s] mellin (fun t : ℝ ↦ Real.log t • f t) := by
      filter_upwards [(TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip b a).mem_nhds hs]
        with z hz
      exact (mellin_hasDerivAt_of_isBigO_rpow hfc hf_top hz.2 hf_bot hz.1).2.deriv
    rw [(Filter.EventuallyEq.iteratedDeriv hderiv_eq n).eq_of_nhds]
    have hstep := ih (locallyIntegrableOn_log_smul hfc)
      (isBigO_rpow_top_log_smul ha'a hf_top) (isBigO_rpow_zero_log_smul hbb' hf_bot)
      ⟨hsb', hsa'⟩
    simpa only [pow_succ, mul_smul] using hstep

private lemma differentiableOn_mellin_verticalStrip {a b : ℝ} {f : ℝ → E}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a))) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) :
    DifferentiableOn ℂ (mellin f) (Complex.HadamardThreeLines.verticalStrip b a) :=
  fun _ hs ↦
    (mellin_differentiableAt_of_isBigO_rpow hfc hf_top hs.2 hf_bot hs.1).differentiableWithinAt

/-- On the open strip `Complex.HadamardThreeLines.verticalStrip b a`, `mellin f` is `C^ω`
(`ContDiffOn ℂ ⊤`) whenever `f` is locally integrable on `(0, ∞)` with `f =O[atTop] (· ^ (-a))`
and `f =O[𝓝[>] 0] (· ^ (-b))`. -/
theorem contDiffOn_mellin_verticalStrip {a b : ℝ} {f : ℝ → E}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a))) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) :
    ContDiffOn ℂ ⊤ (mellin f) (Complex.HadamardThreeLines.verticalStrip b a) := by
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip b a
  by_cases hE : CompleteSpace E
  · exact ((differentiableOn_mellin_verticalStrip hfc hf_top hf_bot).analyticOnNhd
      hopen).contDiffOn hopen.uniqueDiffOn
  · have hm : mellin f = 0 := by
      ext s
      exact integral_of_not_completeSpace hE
    rw [hm]
    exact contDiffOn_const

/-- **Complex analyticity of the Mellin transform on open vertical strips**: when `E` is complete
and `f` satisfies `LocallyIntegrableOn f (Set.Ioi 0)`, `f =O[atTop] (· ^ (-a))`, and
`f =O[𝓝[>] 0] (· ^ (-b))`, `mellin f` is analytic on neighborhoods throughout
`Complex.HadamardThreeLines.verticalStrip b a`. -/
theorem analyticOnNhd_mellin_verticalStrip [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a))) (hf_bot : f =O[𝓝[>] 0] (· ^ (-b))) :
    AnalyticOnNhd ℂ (mellin f) (Complex.HadamardThreeLines.verticalStrip b a) :=
  (differentiableOn_mellin_verticalStrip hfc hf_top hf_bot).analyticOnNhd
    (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip b a)

end IteratedDerivAndAnalyticity

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ → ℂ`: the exponentially decaying function
`t ↦ (Real.exp (-t) : ℂ)` belongs to `mellinDomain` at `s = 1`. -/
theorem exists_mem_mellinDomain_one :
    ∃ f : ℝ → ℂ, (1 : ℂ) ∈ mellinDomain f := by
  refine ⟨fun t : ℝ ↦ (Real.exp (-t) : ℂ), ?_⟩
  rw [mem_mellinDomain_iff]
  refine mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one ?_ ?_ ?_
    (by simp : (0 : ℝ) < (1 : ℂ).re)
  · exact ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).locallyIntegrable).locallyIntegrableOn _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with t
    rw [Complex.norm_real, one_mul, neg_one_mul]
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
      Real.norm_of_nonneg zero_le_one, one_mul]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 ht0)

/-- Non-tautology witness on `ℝ → ℂ`: the constant function `1` does not belong to `mellinDomain`
at `s = 1`. -/
theorem exists_notMem_mellinDomain_one :
    ∃ f : ℝ → ℂ, (1 : ℂ) ∉ mellinDomain f := by
  refine ⟨fun _ : ℝ ↦ (1 : ℂ), fun h ↦ ?_⟩
  rw [mem_mellinDomain_iff] at h
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ioi (0 : ℝ)) :=
    h.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  rw [integrableOn_const_iff] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (by simp)
  · exact (Real.volume_Ioi.symm.trans_lt h1).false

end Witnesses

end MeasureTheory
