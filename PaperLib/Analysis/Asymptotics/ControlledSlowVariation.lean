module

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Controlled Slow Variation and Exponential-Series Karamata--Tauberian Equivalences

Building on `PaperLib.Analysis.Asymptotics.KaramataInverse` and
`PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood`, this module develops:

1. **Controlled slow variation at $0^+$ (`IsControlledSlowlyVaryingAtZero`)**: the class
   $\mathrm{CSV}_0(\phi_1, \phi_2)$ of slowly varying functions normalized to $1$ on $[1, \infty)$
   with quantitative ratio bound $|\ell(x t) / \ell(t) - 1| \le \phi_1(x) \phi_2(t)$ for all
   $x > 0$ and $t \in (0, 1]$, together with concrete constant and logarithmic examples,
   uniform/supremum ratio bounds, log-integral divergence of the running supremum of $\phi_2$ for
   genuinely slowly varying functions, and derivative comparison
   $t |\ell'(t)| / \ell(t) = O(\phi_2(t))$.
2. **Discrete exponential-series Hardy--Littlewood--Karamata equivalences**: exact Tonelli
   representation of $\sum_{n=0}^\infty a_n \mathrm{e}^{-s b_n}$ via the cumulative distribution
   function `discreteCdf`, full Abelian--Tauberian equivalence for general nonnegative sequences
   $(a_n)$ and diverging exponents $0 \le b_n \to +\infty$, unit-grid specializations ($b_n = n$),
   the hypothesis-free regular-variation equivalence for $\sum_{n=0}^{\lfloor x \rfloor} a_n$, and
   a monotone-sequence density corollary.

## Main declarations

- `Asymptotics.IsControlledSlowlyVaryingAtZero`,
  `Asymptotics.isControlledSlowlyVaryingAtZero_of_bound`,
  `Asymptotics.isControlledSlowlyVaryingAtZero_const_one`,
  `Asymptotics.isControlledSlowlyVaryingAtZero_one_add_log_inv`: controlled slow variation at $0^+$
  and its constant and logarithmic examples.
- `Asymptotics.IsControlledSlowlyVaryingAtZero.abs_div_le`,
  `Asymptotics.IsControlledSlowlyVaryingAtZero.sSup_abs_div_le`,
  `Asymptotics.IsControlledSlowlyVaryingAtZero.isBigO_div_sub_one`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_div_comp`,
  `Asymptotics.IsControlledSlowlyVaryingAtZero.not_integrableOn_sSup_div_of_not_exists_pos_tendsto`,
  `Asymptotics.IsControlledSlowlyVaryingAtZero.tendsto_integral_sSup_div_atTop`,
  `Asymptotics.IsControlledSlowlyVaryingAtZero.tendsto_integral_div_atTop_of_monotoneOn`,
  `Asymptotics.IsControlledSlowlyVaryingAtZero.isBigO_mul_abs_deriv_div`: supremum ratio bounds,
  log-integral divergence of the running supremum, and derivative comparison.
- `Asymptotics.discreteCdf`,
  `Asymptotics.summable_exp_mul_iff_integrableOn_discreteCdf`,
  `Asymptotics.IsSlowlyVarying.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_discreteCdf`,
  `Asymptotics.IsSlowlyVarying.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_sum_floor`,
  `Asymptotics.IsSlowlyVarying.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_sum_range`,
  `Asymptotics.summable_and_isRegularlyVaryingAtZero_tsum_exp_iff_isRegularlyVarying_discreteCdf`,
  `Asymptotics.summable_and_isRegularlyVaryingAtZero_tsum_exp_iff_isRegularlyVarying_sum_floor`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_of_tsum_exp_of_monotone`:
  discrete exponential-series Hardy--Littlewood--Karamata equivalences and monotone-sequence
  density corollary.

## References

* Jorge González Cázares, David Kramer-Bang, *Rates of convergence for multivariate SDEs driven
  by Lévy processes in the small-time stable domain of attraction*, arXiv:2509.12377 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Controlled Slow Variation at $0^+$ -/

/-- Controlled slow variation at $0^+$: $\ell$ is slowly varying at $0^+$, strictly positive on
$(0, 1]$ and equal to $1$ on $[1, \infty)$, with controlling functions $\phi_1$ slowly varying at
both $0^+$ and $+\infty$, nonnegative and locally integrable on $(0, \infty)$, and
$\phi_2 : (0, \infty) \to [0, 1]$ with $\lim_{t \to 0^+} \phi_2(t) = 0$, such that
$|\ell(x t) / \ell(t) - 1| \le \phi_1(x) \phi_2(t)$ for all $x > 0$ and $t \in (0, 1]$. -/
@[expose]
def IsControlledSlowlyVaryingAtZero (ℓ φ₁ φ₂ : ℝ → ℝ) : Prop :=
  IsSlowlyVaryingAtZero ℓ ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, 0 < ℓ t) ∧
  (∀ t ≥ (1 : ℝ), ℓ t = 1) ∧
  IsSlowlyVaryingAtZero φ₁ ∧
  IsSlowlyVarying φ₁ ∧
  LocallyIntegrableOn φ₁ (Ioi 0) volume ∧
  (∀ x > (0 : ℝ), 0 ≤ φ₁ x) ∧
  (∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1) ∧
  Tendsto φ₂ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
  (∀ x > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, |ℓ (x * t) / ℓ t - 1| ≤ φ₁ x * φ₂ t)

/-- Equivalence characterization of `IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂`. -/
lemma isControlledSlowlyVaryingAtZero_iff {ℓ φ₁ φ₂ : ℝ → ℝ} :
    IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂ ↔
      IsSlowlyVaryingAtZero ℓ ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < ℓ t) ∧
      (∀ t ≥ (1 : ℝ), ℓ t = 1) ∧
      IsSlowlyVaryingAtZero φ₁ ∧
      IsSlowlyVarying φ₁ ∧
      LocallyIntegrableOn φ₁ (Ioi 0) volume ∧
      (∀ x > (0 : ℝ), 0 ≤ φ₁ x) ∧
      (∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1) ∧
      Tendsto φ₂ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ x > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, |ℓ (x * t) / ℓ t - 1| ≤ φ₁ x * φ₂ t) := Iff.rfl

/-- Definitional unfolding of `IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂`. -/
lemma isControlledSlowlyVaryingAtZero_def (ℓ φ₁ φ₂ : ℝ → ℝ) :
    IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂ =
      (IsSlowlyVaryingAtZero ℓ ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, 0 < ℓ t) ∧
        (∀ t ≥ (1 : ℝ), ℓ t = 1) ∧
        IsSlowlyVaryingAtZero φ₁ ∧
        IsSlowlyVarying φ₁ ∧
        LocallyIntegrableOn φ₁ (Ioi 0) volume ∧
        (∀ x > (0 : ℝ), 0 ≤ φ₁ x) ∧
        (∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1) ∧
        Tendsto φ₂ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ x > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, |ℓ (x * t) / ℓ t - 1| ≤ φ₁ x * φ₂ t)) := rfl

/-- Smart constructor for `IsControlledSlowlyVaryingAtZero`: slow variation of $\ell$ at $0^+$
follows automatically from positivity on $(0, 1]$, the controlled ratio bound, and
$\phi_2(t) \to 0$. -/
theorem isControlledSlowlyVaryingAtZero_of_bound {ℓ φ₁ φ₂ : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < ℓ t) (hone : ∀ t ≥ (1 : ℝ), ℓ t = 1)
    (hφ₁z : IsSlowlyVaryingAtZero φ₁) (hφ₁t : IsSlowlyVarying φ₁)
    (hφ₁_loc : LocallyIntegrableOn φ₁ (Ioi 0) volume) (hφ₁_nn : ∀ x > (0 : ℝ), 0 ≤ φ₁ x)
    (hφ₂_Icc : ∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1)
    (hφ₂_lim : Tendsto φ₂ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbd : ∀ x > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, |ℓ (x * t) / ℓ t - 1| ≤ φ₁ x * φ₂ t) :
    IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂ := by
  have hℓ_sv : IsSlowlyVaryingAtZero ℓ := by
    refine ⟨Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hpos t ⟨ht.1, ht.2.le⟩,
      fun c hc ↦ ?_⟩
    have h0 : Tendsto (fun t ↦ ℓ (c * t) / ℓ t - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      squeeze_zero_norm'
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
          change ‖ℓ (c * t) / ℓ t - 1‖ ≤ φ₁ c * φ₂ t
          rw [Real.norm_eq_abs]; exact hbd c hc t ⟨ht.1, ht.2.le⟩)
        (by simpa only [mul_zero] using hφ₂_lim.const_mul (φ₁ c))
    simpa only [zero_add, sub_add_cancel] using h0.add_const (1 : ℝ)
  exact ⟨hℓ_sv, hpos, hone, hφ₁z, hφ₁t, hφ₁_loc, hφ₁_nn, hφ₂_Icc, hφ₂_lim, hbd⟩

lemma IsControlledSlowlyVaryingAtZero.isSlowlyVaryingAtZero {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) : IsSlowlyVaryingAtZero ℓ := h.1

lemma IsControlledSlowlyVaryingAtZero.pos_of_pos {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {t : ℝ} (ht : 0 < t) : 0 < ℓ t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact h.2.1 t ⟨ht, ht1⟩
  · rw [h.2.2.1 t ht1.le]; exact zero_lt_one

lemma IsControlledSlowlyVaryingAtZero.eq_one_of_one_le {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {t : ℝ} (ht : 1 ≤ t) : ℓ t = 1 :=
  h.2.2.1 t ht

lemma IsControlledSlowlyVaryingAtZero.isSlowlyVaryingAtZero_left {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) : IsSlowlyVaryingAtZero φ₁ := h.2.2.2.1

lemma IsControlledSlowlyVaryingAtZero.isSlowlyVarying_left {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) : IsSlowlyVarying φ₁ := h.2.2.2.2.1

lemma IsControlledSlowlyVaryingAtZero.locallyIntegrableOn_left {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) : LocallyIntegrableOn φ₁ (Ioi 0) volume :=
  h.2.2.2.2.2.1

lemma IsControlledSlowlyVaryingAtZero.nonneg_left {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x : ℝ} (hx : 0 < x) : 0 ≤ φ₁ x :=
  h.2.2.2.2.2.2.1 x hx

lemma IsControlledSlowlyVaryingAtZero.mem_Icc_right {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {t : ℝ} (ht : 0 < t) :
    φ₂ t ∈ Icc (0 : ℝ) 1 := h.2.2.2.2.2.2.2.1 t ht

lemma IsControlledSlowlyVaryingAtZero.tendsto_right {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) : Tendsto φ₂ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  h.2.2.2.2.2.2.2.2.1

lemma IsControlledSlowlyVaryingAtZero.abs_div_sub_one_le {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Ioc (0 : ℝ) 1) : |ℓ (x * t) / ℓ t - 1| ≤ φ₁ x * φ₂ t :=
  h.2.2.2.2.2.2.2.2.2 x hx t ht

/-- Monotonicity of controlled slow variation in the controlling functions $(\phi_1, \phi_2)$. -/
theorem IsControlledSlowlyVaryingAtZero.mono {ℓ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂)
    (hψ₁z : IsSlowlyVaryingAtZero ψ₁) (hψ₁t : IsSlowlyVarying ψ₁)
    (hψ₁_loc : LocallyIntegrableOn ψ₁ (Ioi 0) volume)
    (hψ₂_Icc : ∀ t > (0 : ℝ), ψ₂ t ∈ Icc (0 : ℝ) 1)
    (hψ₂_lim : Tendsto ψ₂ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (h₁ : ∀ x > (0 : ℝ), φ₁ x ≤ ψ₁ x) (h₂ : ∀ t ∈ Ioc (0 : ℝ) 1, φ₂ t ≤ ψ₂ t) :
    IsControlledSlowlyVaryingAtZero ℓ ψ₁ ψ₂ :=
  isControlledSlowlyVaryingAtZero_of_bound (fun _ ht ↦ h.pos_of_pos ht.1)
    (fun _ ht ↦ h.eq_one_of_one_le ht) hψ₁z hψ₁t hψ₁_loc
    (fun x hx ↦ (h.nonneg_left hx).trans (h₁ x hx)) hψ₂_Icc hψ₂_lim fun x hx t ht ↦
      (h.abs_div_sub_one_le hx ht).trans
        (mul_le_mul (h₁ x hx) (h₂ t ht) (h.mem_Icc_right ht.1).1
          ((h.nonneg_left hx).trans (h₁ x hx)))

/-- The identically $1$ function is controlled slowly varying at $0^+$. -/
theorem isControlledSlowlyVaryingAtZero_const_one :
    IsControlledSlowlyVaryingAtZero (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      (fun _ : ℝ ↦ (0 : ℝ)) :=
  isControlledSlowlyVaryingAtZero_of_bound (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
    (isSlowlyVaryingAtZero_const zero_lt_one) (isSlowlyVarying_const zero_lt_one)
    (locallyIntegrableOn_const 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    tendsto_const_nhds fun _ _ _ _ ↦ by simp

/-- Genuinely slowly varying logarithmic example: $\ell(t) = 1 + \max(0, \log(t^{-1}))$ belongs to
$\mathrm{CSV}_0(1 + |\log(\cdot)|, \ell(\cdot)^{-1})$. -/
theorem isControlledSlowlyVaryingAtZero_one_add_log_inv :
    IsControlledSlowlyVaryingAtZero
      (fun t : ℝ ↦ 1 + max 0 (Real.log t⁻¹))
      (fun x : ℝ ↦ 1 + |Real.log x|)
      (fun t : ℝ ↦ (1 + max 0 (Real.log t⁻¹))⁻¹) := by
  have hφ₁_top : IsSlowlyVarying (fun x : ℝ ↦ 1 + |Real.log x|) :=
    ((isSlowlyVarying_const zero_lt_one).add isSlowlyVarying_log).congr <|
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ by
        change 1 + Real.log x = 1 + |Real.log x|
        rw [abs_of_nonneg (Real.log_nonneg hx.le)]
  have hφ₁_zero : IsSlowlyVaryingAtZero (fun x : ℝ ↦ 1 + |Real.log x|) :=
    (isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hφ₁_top).congr <|
      Eventually.of_forall fun x ↦ by
        change 1 + |Real.log x⁻¹| = 1 + |Real.log x|
        rw [Real.log_inv, abs_neg]
  have hφ₁_loc : LocallyIntegrableOn (fun x : ℝ ↦ 1 + |Real.log x|) (Ioi 0) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 + |Real.log x|) (Ioi 0) :=
      continuousOn_const.add
        ((Real.continuousOn_log.mono (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
          Set.mem_compl_singleton_iff.mpr hx.ne')).abs)
    exact hcont.locallyIntegrableOn measurableSet_Ioi
  have hφ₂_lim : Tendsto (fun t : ℝ ↦ (1 + max 0 (Real.log t⁻¹))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have hlog : Tendsto (fun t : ℝ ↦ Real.log t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact tendsto_atTop_mono (fun t ↦ by
      linarith [le_max_right (0 : ℝ) (Real.log t⁻¹)]) hlog
  refine isControlledSlowlyVaryingAtZero_of_bound
    (fun t _ ↦ by linarith [le_max_left (0 : ℝ) (Real.log t⁻¹)])
    (fun t ht ↦ by
      rw [max_eq_left (Real.log_nonpos (inv_nonneg.mpr (zero_le_one.trans ht))
        (inv_le_one_of_one_le₀ ht)), add_zero])
    hφ₁_zero hφ₁_top hφ₁_loc (fun _ _ ↦ by positivity)
    (fun t _ ↦ by
      have hge : 1 ≤ 1 + max 0 (Real.log t⁻¹) := by linarith [le_max_left (0 : ℝ) (Real.log t⁻¹)]
      exact ⟨inv_nonneg.mpr (zero_le_one.trans hge), inv_le_one_of_one_le₀ hge⟩)
    hφ₂_lim fun x hx t ht ↦ ?_
  have hlogt : 0 ≤ Real.log t⁻¹ := Real.log_nonneg ((one_le_inv₀ ht.1).mpr ht.2)
  have hden : 0 < 1 + Real.log t⁻¹ := by linarith
  rw [max_eq_right hlogt, div_sub_one hden.ne']
  rcases le_or_gt (x * t) 1 with hxt | hxt
  · have hlogxt : 0 ≤ Real.log (x * t)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ (mul_pos hx ht.1)).mpr hxt)
    rw [max_eq_right hlogxt]
    have hnum : 1 + Real.log (x * t)⁻¹ - (1 + Real.log t⁻¹) = -Real.log x := by
      rw [mul_inv_rev, Real.log_mul (inv_ne_zero ht.1.ne') (inv_ne_zero hx.ne'), Real.log_inv x]
      ring
    rw [hnum, abs_div, abs_neg, abs_of_pos hden, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden.le)
  · have hlogxt : Real.log (x * t)⁻¹ ≤ 0 :=
      Real.log_nonpos (inv_nonneg.mpr (mul_pos hx ht.1).le) (inv_le_one_of_one_le₀ hxt.le)
    rw [max_eq_left hlogxt, add_zero, show 1 - (1 + Real.log t⁻¹) = -Real.log t⁻¹ by ring,
      abs_div, abs_neg, abs_of_nonneg hlogt, abs_of_pos hden, div_eq_mul_inv]
    have hx_gt : t⁻¹ < x := by
      rw [inv_lt_iff_one_lt_mul₀ ht.1]; linarith
    have hlog_le : Real.log t⁻¹ ≤ |Real.log x| :=
      (Real.log_le_log (inv_pos.mpr ht.1) hx_gt.le).trans (le_abs_self _)
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden.le)

/-- Pointwise uniform ratio bound for controlled slow variation: for all $x > 0$ and
$t \in (0, 1]$, $|\ell(x t) / \ell(t)| \le 1 + \phi_1(x)$. -/
theorem IsControlledSlowlyVaryingAtZero.abs_div_le {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Ioc (0 : ℝ) 1) : |ℓ (x * t) / ℓ t| ≤ 1 + φ₁ x := by
  have hstep := (h.abs_div_sub_one_le hx ht).trans <|
    mul_le_of_le_one_right (h.nonneg_left hx) (h.mem_Icc_right ht.1).2
  have htri := abs_sub_abs_le_abs_sub (ℓ (x * t) / ℓ t) 1
  rw [abs_one] at htri
  linarith

/-- Positive ratio bound for controlled slow variation: $\ell(x t) / \ell(t) \le 1 + \phi_1(x)$
for all $x > 0$ and $t \in (0, 1]$. -/
theorem IsControlledSlowlyVaryingAtZero.div_le_one_add {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Ioc (0 : ℝ) 1) : ℓ (x * t) / ℓ t ≤ 1 + φ₁ x :=
  (le_abs_self _).trans (h.abs_div_le hx ht)

/-- Multiplicative ratio bound for controlled slow variation:
$\ell(x t) \le (1 + \phi_1(x)) \ell(t)$ for all $x > 0$ and $t \in (0, 1]$. -/
theorem IsControlledSlowlyVaryingAtZero.le_one_add_mul {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Ioc (0 : ℝ) 1) : ℓ (x * t) ≤ (1 + φ₁ x) * ℓ t :=
  (div_le_iff₀ (h.pos_of_pos ht.1)).mp (h.div_le_one_add hx ht)

/-- Supremum ratio bound for controlled slow variation:
$\sup_{t \in (0, 1]} |\ell(x t) / \ell(t)| \le 1 + \phi_1(x)$ for every $x > 0$. -/
theorem IsControlledSlowlyVaryingAtZero.sSup_abs_div_le {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x : ℝ} (hx : 0 < x) :
    sSup ((fun t ↦ |ℓ (x * t) / ℓ t|) '' Ioc (0 : ℝ) 1) ≤ 1 + φ₁ x :=
  csSup_le (Nonempty.image _ ⟨1, zero_lt_one, le_rfl⟩) <| by
    rintro _ ⟨t, ht, rfl⟩; exact h.abs_div_le hx ht

/-- Asymptotic $O(\phi_2)$ control of the relative increment for fixed scaling factor $x > 0$. -/
theorem IsControlledSlowlyVaryingAtZero.isBigO_div_sub_one {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) {x : ℝ} (hx : 0 < x) :
    (fun t ↦ ℓ (x * t) / ℓ t - 1) =O[𝓝[>] (0 : ℝ)] φ₂ := by
  refine IsBigO.of_bound (φ₁ x) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.mem_Icc_right ht.1).1]
  exact h.abs_div_sub_one_le hx ⟨ht.1, ht.2.le⟩

/-- Composition stability of Borel measurable slowly varying functions at $0^+$: if
$g(t) / t \to c > 0$ as $t \to 0^+$, then $\ell(g(t)) / \ell(t) \to 1$ as $t \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.tendsto_div_comp {ℓ g : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hmeas : Measurable ℓ) {c : ℝ} (hc : 0 < c)
    (hg : Tendsto (fun t ↦ g t / t) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto (fun t ↦ ℓ (g t) / ℓ t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have huct := Metric.tendstoUniformlyOn_iff.mp
    (hℓ.tendstoUniformlyOn_div hmeas (half_pos hc) (b := 2 * c)) ε hε
  filter_upwards [self_mem_nhdsWithin, huct,
    hg.eventually (Icc_mem_nhds (half_lt_self hc) (lt_two_mul_self hc))] with t (ht : 0 < t) hu hgt
  have hstep := hu (g t / t) hgt
  rw [div_mul_cancel₀ _ ht.ne', dist_comm] at hstep
  exact hstep

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1 : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hpos : 0 < 1 + u := by linarith
  have hupper : Real.log (1 + u) ≤ 2 * |u| :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith [le_abs_self u, abs_nonneg u])
  have hlower : -(2 * |u|) ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hbound : (1 + u)⁻¹ - 1 ≤ 2 * |u| := by
      have : (1 + u)⁻¹ - 1 = -u / (1 + u) := by field_simp [hpos.ne']; ring
      rw [this, div_le_iff₀ hpos]
      nlinarith [neg_le_abs u, abs_nonneg u]
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma runningSup_mono {φ₂ : ℝ → ℝ} (hIcc : ∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun t ↦ sSup (φ₂ '' Ioc (0 : ℝ) t)) (Ioi 0) := by
  intro a ha b _ hab
  refine csSup_le_csSup ⟨1, ?_⟩ (Nonempty.image _ ⟨a, ha, le_rfl⟩)
    (Set.image_mono (Ioc_subset_Ioc_right hab))
  rintro _ ⟨s, hs, rfl⟩; exact (hIcc s hs.1).2

private lemma runningSup_mem_Icc {φ₂ : ℝ → ℝ} (hIcc : ∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) : sSup (φ₂ '' Ioc (0 : ℝ) t) ∈ Icc (0 : ℝ) 1 := by
  have hbdd : BddAbove (φ₂ '' Ioc (0 : ℝ) t) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hIcc s hs.1).2⟩
  refine ⟨(hIcc t ht).1.trans (le_csSup hbdd ⟨t, ⟨ht, le_rfl⟩, rfl⟩),
    csSup_le (Nonempty.image _ ⟨t, ht, le_rfl⟩) ?_⟩
  rintro _ ⟨s, hs, rfl⟩; exact (hIcc s hs.1).2

private lemma exists_pos_tendsto_of_summable_dyadic {ℓ φ₁ φ₂ : ℝ → ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) (hmeas : Measurable ℓ)
    (hsumm : Summable (fun n : ℕ ↦ sSup (φ₂ '' Ioc (0 : ℝ) ((2 : ℝ) ^ (-(n : ℤ)))))) :
    ∃ L > 0, Tendsto ℓ (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let ψ : ℝ → ℝ := fun t ↦ sSup (φ₂ '' Ioc (0 : ℝ) t)
  have hbdd : ∀ t > (0 : ℝ), BddAbove (φ₂ '' Ioc (0 : ℝ) t) := fun t _ ↦
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (h.mem_Icc_right hs.1).2⟩
  have h2pow_pos : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := fun _ ↦ zpow_pos two_pos _
  have h2pow_le1 : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := fun n ↦ by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h2pow_zero : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall h2pow_pos)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).congr fun n ↦ by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have hφ₂_small : ∀ᶠ n : ℕ in atTop, φ₁ (1 / 2) * φ₂ ((2 : ℝ) ^ (-(n : ℤ))) ≤ 1 / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ φ₁ (1 / 2) * φ₂ ((2 : ℝ) ^ (-(n : ℤ)))) atTop (𝓝 0) := by
      have h1 := (h.tendsto_right.comp h2pow_zero).const_mul (φ₁ (1 / 2))
      rw [mul_zero] at h1
      exact h1
    exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hφ₂_small
  let a : ℕ → ℝ := fun n ↦ Real.log (ℓ ((2 : ℝ) ^ (-(n : ℤ))))
  have hstep : ∀ n ≥ N₀, ‖a (n + 1) - a n‖ ≤ (2 * φ₁ (1 / 2)) * ψ ((2 : ℝ) ^ (-(n : ℤ))) := by
    intro n hn
    have htn_pos := h2pow_pos n
    have htn1_pos := h2pow_pos (n + 1)
    have hdiv : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
    have hratio : |ℓ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) / ℓ ((2 : ℝ) ^ (-(n : ℤ))) - 1| ≤
        φ₁ (1 / 2) * φ₂ ((2 : ℝ) ^ (-(n : ℤ))) := by
      rw [hdiv]; exact h.abs_div_sub_one_le (by norm_num) ⟨htn_pos, h2pow_le1 n⟩
    have hlog_eq : a (n + 1) - a n =
        Real.log (1 + (ℓ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) / ℓ ((2 : ℝ) ^ (-(n : ℤ))) - 1)) := by
      dsimp only [a]
      rw [add_sub_cancel, Real.log_div (h.pos_of_pos htn1_pos).ne' (h.pos_of_pos htn_pos).ne']
    rw [Real.norm_eq_abs, hlog_eq]
    calc |Real.log (1 + (ℓ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) / ℓ ((2 : ℝ) ^ (-(n : ℤ))) - 1))|
        ≤ 2 * |ℓ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) / ℓ ((2 : ℝ) ^ (-(n : ℤ))) - 1| :=
          abs_log_one_add_le_two_mul (hratio.trans (hN₀ n hn))
      _ ≤ 2 * (φ₁ (1 / 2) * φ₂ ((2 : ℝ) ^ (-(n : ℤ)))) := by linarith
      _ ≤ 2 * (φ₁ (1 / 2) * ψ ((2 : ℝ) ^ (-(n : ℤ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (h.nonneg_left (by norm_num))) two_pos.le
          exact le_csSup (hbdd _ htn_pos) ⟨_, ⟨htn_pos, le_rfl⟩, rfl⟩
      _ = (2 * φ₁ (1 / 2)) * ψ ((2 : ℝ) ^ (-(n : ℤ))) := by ring
  have hcauchy : CauchySeq (fun k : ℕ ↦ a (k + N₀)) :=
    cauchySeq_of_summable_dist <| Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun k ↦ by
        rw [dist_comm, dist_eq_norm]
        change ‖a (k + 1 + N₀) - a (k + N₀)‖ ≤
          (2 * φ₁ (1 / 2)) * ψ ((2 : ℝ) ^ (-((k + N₀ : ℕ) : ℤ)))
        rw [show k + 1 + N₀ = k + N₀ + 1 by omega]
        exact hstep (k + N₀) (Nat.le_add_left N₀ k))
      ((hsumm.comp_injective (add_left_injective N₀)).mul_left (2 * φ₁ (1 / 2)))
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hℓ_dyad : Tendsto (fun n : ℕ ↦ ℓ ((2 : ℝ) ^ (-(n : ℤ)))) atTop (𝓝 (Real.exp L₀)) := by
    have hshift : Tendsto (fun k : ℕ ↦ ℓ ((2 : ℝ) ^ (-((k + N₀ : ℕ) : ℤ)))) atTop
        (𝓝 (Real.exp L₀)) :=
      (Real.continuous_exp.tendsto L₀ |>.comp hL₀).congr fun k ↦ by
        dsimp only [Function.comp_apply, a]; exact Real.exp_log (h.pos_of_pos (h2pow_pos _))
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift
  refine ⟨Real.exp L₀, Real.exp_pos L₀, ?_⟩
  have huct := h.isSlowlyVaryingAtZero.tendstoUniformlyOn_div hmeas (by norm_num : (0 : ℝ) < 1 / 2)
    (b := 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (Real.exp L₀ / 2) (ε / (4 * (Real.exp L₀ + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos (Real.exp_pos L₀)) (by positivity)
  have huct_ev := Metric.tendstoUniformlyOn_iff.mp huct δ hδ_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at huct_ev
  obtain ⟨η, hη_pos, hη⟩ := huct_ev
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hℓ_dyad δ hδ_pos
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_inv_nhdsGT_zero.comp h2pow_zero).eventually_ge_atTop (max 2 (2 * η⁻¹)))
  let N : ℕ := max M K
  filter_upwards [Ioo_mem_nhdsGT (h2pow_pos N)] with t ht
  let n : ℕ := ⌊Real.log t⁻¹ / Real.log 2⌋₊
  have ht_lt1 : t < 1 := ht.2.trans_le (h2pow_le1 N)
  have htinv_gt : (2 : ℝ) ^ N < t⁻¹ := by
    have h2N : ((2 : ℝ) ^ (-(N : ℤ)))⁻¹ = (2 : ℝ) ^ N := by rw [zpow_neg, inv_inv, zpow_natCast]
    rw [← h2N]; exact inv_strictAnti₀ ht.1 ht.2
  have hN_le_n : N ≤ n := Nat.le_floor <| (le_div_iff₀ (Real.log_pos one_lt_two)).mpr <| by
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos two_pos N) htinv_gt.le
  have hn_pos_ratio : 0 ≤ Real.log t⁻¹ / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ ht.1).mpr ht_lt1.le)) (Real.log_pos one_lt_two).le
  have h2n_ge : t ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, le_inv_comm₀ ht.1 (pow_pos two_pos n)]
    have h1 : (n : ℝ) * Real.log 2 ≤ Real.log t⁻¹ :=
      (le_div_iff₀ (Real.log_pos one_lt_two)).mp (Nat.floor_le hn_pos_ratio)
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (pow_pos two_pos n) (inv_pos.mpr ht.1)).mp h1
  have h2n_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ t := by
    have hlt : Real.log t⁻¹ < ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hfl := (div_lt_iff₀ (Real.log_pos one_lt_two)).mp
        (Nat.lt_floor_add_one (Real.log t⁻¹ / Real.log 2))
      push_cast; linarith
    rw [← Real.log_pow] at hlt
    have hpow := (Real.log_lt_log_iff (inv_pos.mpr ht.1) (pow_pos two_pos (n + 1))).mp hlt
    rw [inv_lt_iff_one_lt_mul₀ ht.1, pow_succ'] at hpow
    rw [zpow_neg, zpow_natCast, one_div, ← mul_inv,
      inv_le_iff_one_le_mul₀ (mul_pos two_pos (pow_pos two_pos n))]
    linarith
  have h2n_lt_η : (2 : ℝ) ^ (-(n : ℤ)) < η := by
    have hge : 2 * η⁻¹ ≤ ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ :=
      (le_max_right 2 (2 * η⁻¹)).trans (hK n ((le_max_right M K).trans hN_le_n))
    exact (inv_lt_inv₀ hη_pos (h2pow_pos n)).mp (by linarith [inv_pos.mpr hη_pos])
  have hu := hη (y := (2 : ℝ) ^ (-(n : ℤ))) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (h2pow_pos n)]; exact h2n_lt_η) (h2pow_pos n)
    (t / (2 : ℝ) ^ (-(n : ℤ))) ⟨(le_div_iff₀ (h2pow_pos n)).mpr h2n_le,
      (div_le_iff₀ (h2pow_pos n)).mpr (by linarith)⟩
  rw [div_mul_cancel₀ _ (h2pow_pos n).ne', Real.dist_eq, abs_sub_comm] at hu
  have hdy := hM n ((le_max_left M K).trans hN_le_n)
  rw [Real.dist_eq] at hdy ⊢
  have hℓn_pos : 0 < ℓ ((2 : ℝ) ^ (-(n : ℤ))) := h.pos_of_pos (h2pow_pos n)
  have hdiff1 : |ℓ t - ℓ ((2 : ℝ) ^ (-(n : ℤ)))| < δ * ℓ ((2 : ℝ) ^ (-(n : ℤ))) :=
    (div_lt_iff₀ hℓn_pos).mp (by rwa [div_sub_one hℓn_pos.ne', abs_div, abs_of_pos hℓn_pos] at hu)
  have hδ_le2 : δ ≤ ε / (4 * (Real.exp L₀ + 1)) := min_le_right _ _
  have h1 : Real.exp L₀ + δ ≤ 2 * (Real.exp L₀ + 1) := by
    linarith [Real.exp_pos L₀, min_le_left (Real.exp L₀ / 2) (ε / (4 * (Real.exp L₀ + 1)))]
  have hprod : δ * (Real.exp L₀ + δ) ≤ ε / 2 := by
    calc δ * (Real.exp L₀ + δ)
        ≤ (ε / (4 * (Real.exp L₀ + 1))) * (2 * (Real.exp L₀ + 1)) :=
          mul_le_mul hδ_le2 h1 (by positivity) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : Real.exp L₀ + 1 ≠ 0)]; ring
  have hδ_lt_half : δ < ε / 2 :=
    hδ_le2.trans_lt ((div_lt_div_iff₀ (by positivity) two_pos).mpr (by nlinarith [Real.exp_pos L₀]))
  have hℓn_le : ℓ ((2 : ℝ) ^ (-(n : ℤ))) < Real.exp L₀ + δ := by linarith [(abs_lt.mp hdy).2]
  have hdiff1' : |ℓ t - ℓ ((2 : ℝ) ^ (-(n : ℤ)))| < ε / 2 :=
    hdiff1.trans ((mul_lt_mul_of_pos_left hℓn_le hδ_pos).trans_le hprod)
  linarith [abs_sub_le (ℓ t) (ℓ ((2 : ℝ) ^ (-(n : ℤ)))) (Real.exp L₀)]

private lemma measurable_runningSup {φ₂ : ℝ → ℝ}
    (hIcc : ∀ t > (0 : ℝ), φ₂ t ∈ Icc (0 : ℝ) 1) :
    Measurable (fun t : ℝ ↦ if 0 < t then sSup (φ₂ '' Ioc (0 : ℝ) t) else 0) := by
  refine Monotone.measurable fun a b hab ↦ ?_
  by_cases ha : 0 < a
  · have hb : 0 < b := ha.trans_le hab
    rw [ite_eq_left ha, ite_eq_left hb]
    exact runningSup_mono hIcc ha hb hab
  · rw [ite_eq_right ha]
    by_cases hb : 0 < b
    · rw [ite_eq_left hb]; exact (runningSup_mem_Icc hIcc hb).1
    · rw [ite_eq_right hb]

/-- Contrapositive of log-integral divergence for controlled slow variation: if $\ell$ is Borel
measurable and controlled slowly varying with $\phi_2$ having integrable running supremum
$t \mapsto \sup_{s \in (0, t]} \phi_2(s) / t$ on $(0, 1]$, then $\ell$ has a strictly positive
finite limit as $t \to 0^+$. -/
theorem IsControlledSlowlyVaryingAtZero.exists_pos_tendsto_of_integrableOn_sSup_div
    {ℓ φ₁ φ₂ : ℝ → ℝ} (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) (hmeas : Measurable ℓ)
    (hint : IntegrableOn (fun t : ℝ ↦ sSup (φ₂ '' Ioc (0 : ℝ) t) / t) (Ioc (0 : ℝ) 1) volume) :
    ∃ L > 0, Tendsto ℓ (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let ψ : ℝ → ℝ := fun t ↦ sSup (φ₂ '' Ioc (0 : ℝ) t)
  have hmono : MonotoneOn ψ (Ioi 0) := runningSup_mono fun _ ht ↦ h.mem_Icc_right ht
  have hψ_nn : ∀ t > (0 : ℝ), 0 ≤ ψ t := fun t ht ↦
    (runningSup_mem_Icc (fun _ hs ↦ h.mem_Icc_right hs) ht).1
  have hdyad_le : ∀ n : ℕ, ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) * Real.log 2 ≤
      ∫ t in ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))..((2 : ℝ) ^ (-(n : ℤ))), ψ t / t := fun n ↦ by
    set a : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
    set b : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    have ha : 0 < a := zpow_pos two_pos _
    have hb : 0 < b := zpow_pos two_pos _
    have hab : a ≤ b := zpow_le_zpow_right₀ one_le_two (by omega)
    have hb1 : b ≤ 1 := by
      dsimp only [b]; rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hle := intervalIntegral.integral_mono_on hab
      (((continuousOn_inv₀.mono fun t (ht : t ∈ Icc a b) ↦ (ha.trans_le ht.1).ne')
        |>.intervalIntegrable_of_Icc hab).const_mul (ψ a))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hint.mono_set fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hb1⟩))
      fun t ht ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hmono ha (ha.trans_le ht.1) ht.1)
          (inv_nonneg.mpr (ha.trans_le ht.1).le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb] at hle
    have hba : b / a = 2 := by dsimp only [a, b]; rw [← zpow_sub₀ two_ne_zero]; norm_num
    rwa [hba] at hle
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ≤
      (∫ t in Ioc (0 : ℝ) 1, ψ t / t) / Real.log 2 := fun N ↦ by
    rw [le_div_iff₀ (Real.log_pos one_lt_two), Finset.sum_mul]
    calc ∑ n ∈ Finset.range N, ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) * Real.log 2
        ≤ ∑ n ∈ Finset.range N,
            ∫ t in ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))..((2 : ℝ) ^ (-(n : ℤ))), ψ t / t :=
          Finset.sum_le_sum fun n _ ↦ hdyad_le n
      _ = ∫ t in ((2 : ℝ) ^ (-(N : ℤ)))..(1 : ℝ), ψ t / t := by
          have hrev := intervalIntegral.sum_integral_adjacent_intervals
            (a := fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) (n := N)
            (f := fun t ↦ ψ t / t) fun k _ ↦ by
              have hle : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
                zpow_le_zpow_right₀ one_le_two (by omega)
              refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr <|
                hint.mono_set fun t ht ↦ ⟨(zpow_pos two_pos _).trans ht.1, ht.2.trans ?_⟩).symm
              rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
          rw [Nat.cast_zero, neg_zero, zpow_zero] at hrev
          have hneg : ∑ k ∈ Finset.range N,
              ∫ t in ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))..((2 : ℝ) ^ (-(k : ℤ))), ψ t / t =
              -∑ k ∈ Finset.range N,
                ∫ t in ((2 : ℝ) ^ (-(k : ℤ)))..((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))), ψ t / t := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_symm _ _
          rw [hneg, hrev, intervalIntegral.integral_symm, neg_neg]
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ψ t / t := by
          have h2N_le1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1 := by
            rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
          rw [intervalIntegral.integral_of_le h2N_le1]
          exact setIntegral_mono_set hint
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ div_nonneg (hψ_nn t ht.1) ht.1.le)
            (Eventually.of_forall fun t ht ↦ ⟨(zpow_pos two_pos _).trans ht.1, ht.2⟩)
  have hsumm1 : Summable (fun n : ℕ ↦ ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) :=
    summable_of_sum_range_le (fun n ↦ hψ_nn _ (zpow_pos two_pos _)) hsum_le
  exact exists_pos_tendsto_of_summable_dyadic h hmeas ((summable_nat_add_iff 1).mp hsumm1)

/-- Divergence of the running-supremum log-integral for genuinely slowly varying functions in
$\mathrm{CSV}_0(\phi_1, \phi_2)$: if $\ell$ has no positive finite limit as $t \to 0^+$, then
$t \mapsto \sup_{s \in (0, t]} \phi_2(s) / t$ is not integrable on $(0, 1]$. -/
theorem IsControlledSlowlyVaryingAtZero.not_integrableOn_sSup_div_of_not_exists_pos_tendsto
    {ℓ φ₁ φ₂ : ℝ → ℝ} (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) (hmeas : Measurable ℓ)
    (hgen : ¬ ∃ L > 0, Tendsto ℓ (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ¬ IntegrableOn (fun t : ℝ ↦ sSup (φ₂ '' Ioc (0 : ℝ) t) / t) (Ioc (0 : ℝ) 1) volume :=
  fun hint ↦ hgen (h.exists_pos_tendsto_of_integrableOn_sSup_div hmeas hint)

/-- Explicit interval-integral divergence to $+\infty$ for genuinely slowly varying functions in
$\mathrm{CSV}_0(\phi_1, \phi_2)$:
$\lim_{x \to 0^+} \int_x^1 (\sup_{s \in (0, t]} \phi_2(s))\,t^{-1}\,\mathrm{d}t = +\infty$. -/
theorem IsControlledSlowlyVaryingAtZero.tendsto_integral_sSup_div_atTop
    {ℓ φ₁ φ₂ : ℝ → ℝ} (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) (hmeas : Measurable ℓ)
    (hgen : ¬ ∃ L > 0, Tendsto ℓ (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ ∫ t in x..1, sSup (φ₂ '' Ioc (0 : ℝ) t) / t) (𝓝[>] (0 : ℝ)) atTop := by
  let ψ : ℝ → ℝ := fun t ↦ sSup (φ₂ '' Ioc (0 : ℝ) t)
  have hmono : MonotoneOn ψ (Ioi 0) := runningSup_mono fun _ ht ↦ h.mem_Icc_right ht
  have hψ_Icc : ∀ t > (0 : ℝ), ψ t ∈ Icc (0 : ℝ) 1 :=
    fun t ht ↦ runningSup_mem_Icc (fun _ hs ↦ h.mem_Icc_right hs) ht
  have hψ_meas := measurable_runningSup fun _ ht ↦ h.mem_Icc_right ht
  have hint_sub : ∀ {a b : ℝ}, 0 < a → a ≤ b → IntegrableOn (fun t : ℝ ↦ ψ t / t) (Ioc a b)
      volume := fun {a b} ha _ ↦ by
    have hae : AEStronglyMeasurable (fun t : ℝ ↦ ψ t / t) (volume.restrict (Ioc a b)) :=
      ((hψ_meas.div measurable_id).aestronglyMeasurable).congr <|
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
          change (if 0 < t then sSup (φ₂ '' Ioc (0 : ℝ) t) else 0) / t = ψ t / t
          rw [ite_eq_left (ha.trans ht.1)]
    refine (integrableOn_const (C := a⁻¹) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hψ_Icc t (ha.trans ht.1)).1
      (ha.trans ht.1).le)]
    calc ψ t / t ≤ 1 / t := div_le_div_of_nonneg_right (hψ_Icc t (ha.trans ht.1)).2
            (ha.trans ht.1).le
      _ ≤ 1 / a := one_div_le_one_div_of_le ha ht.1.le
      _ = a⁻¹ := one_div a
  have hdyad_le : ∀ n : ℕ, ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) * Real.log 2 ≤
      ∫ t in ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))..((2 : ℝ) ^ (-(n : ℤ))), ψ t / t := fun n ↦ by
    set a : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
    set b : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    have ha : 0 < a := zpow_pos two_pos _
    have hb : 0 < b := zpow_pos two_pos _
    have hab : a ≤ b := zpow_le_zpow_right₀ one_le_two (by omega)
    have hle := intervalIntegral.integral_mono_on hab
      (((continuousOn_inv₀.mono fun t (ht : t ∈ Icc a b) ↦ (ha.trans_le ht.1).ne')
        |>.intervalIntegrable_of_Icc hab).const_mul (ψ a))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint_sub ha hab))
      fun t ht ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hmono ha (ha.trans_le ht.1) ht.1)
          (inv_nonneg.mpr (ha.trans_le ht.1).le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb] at hle
    have hba : b / a = 2 := by dsimp only [a, b]; rw [← zpow_sub₀ two_ne_zero]; norm_num
    rwa [hba] at hle
  have h_unbdd : ∀ M : ℝ, ∃ N : ℕ, M ≤ ∫ t in ((2 : ℝ) ^ (-(N : ℤ)))..(1 : ℝ), ψ t / t := by
    intro M
    by_contra hnot
    push Not at hnot
    have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ≤
        M / Real.log 2 := fun N ↦ by
      rw [le_div_iff₀ (Real.log_pos one_lt_two), Finset.sum_mul]
      calc ∑ n ∈ Finset.range N, ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) * Real.log 2
          ≤ ∑ n ∈ Finset.range N,
              ∫ t in ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))..((2 : ℝ) ^ (-(n : ℤ))), ψ t / t :=
            Finset.sum_le_sum fun n _ ↦ hdyad_le n
        _ = ∫ t in ((2 : ℝ) ^ (-(N : ℤ)))..(1 : ℝ), ψ t / t := by
            have hrev := intervalIntegral.sum_integral_adjacent_intervals
              (a := fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) (n := N)
              (f := fun t ↦ ψ t / t) fun k _ ↦
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le
                  (zpow_le_zpow_right₀ one_le_two (by omega))).mpr
                  (hint_sub (zpow_pos two_pos _) (zpow_le_zpow_right₀ one_le_two (by omega)))).symm
            rw [Nat.cast_zero, neg_zero, zpow_zero] at hrev
            have hneg : ∑ k ∈ Finset.range N,
                ∫ t in ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))..((2 : ℝ) ^ (-(k : ℤ))), ψ t / t =
                -∑ k ∈ Finset.range N,
                  ∫ t in ((2 : ℝ) ^ (-(k : ℤ)))..((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))), ψ t / t := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_symm _ _
            rw [hneg, hrev, intervalIntegral.integral_symm, neg_neg]
        _ ≤ M := (hnot N).le
    have hsumm1 : Summable (fun n : ℕ ↦ ψ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) :=
      summable_of_sum_range_le (fun n ↦ (hψ_Icc _ (zpow_pos two_pos _)).1) hsum_le
    exact hgen (exists_pos_tendsto_of_summable_dyadic h hmeas ((summable_nat_add_iff 1).mp hsumm1))
  rw [tendsto_atTop]; intro M
  obtain ⟨N, hN⟩ := h_unbdd M
  filter_upwards [Ioo_mem_nhdsGT (zpow_pos two_pos (-(N : ℤ)))] with x hx
  have h2N_le1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).mpr (hint_sub hx.1 hx.2.le))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2N_le1).mpr
      (hint_sub (zpow_pos two_pos _) h2N_le1))
  have hnn : 0 ≤ ∫ t in x..((2 : ℝ) ^ (-(N : ℤ))), ψ t / t :=
    intervalIntegral.integral_nonneg hx.2.le fun t ht ↦
      div_nonneg (hψ_Icc t (hx.1.trans_le ht.1)).1 (hx.1.trans_le ht.1).le
  linarith

/-- Monotone specialization of log-integral divergence: if $\phi_2$ is monotone on $(0, 1]$ and
$\ell \in \mathrm{CSV}_0(\phi_1, \phi_2)$ is Borel measurable with no positive finite limit at
$0^+$, then $\int_x^1 \phi_2(t)\,t^{-1}\,\mathrm{d}t \to +\infty$ as $x \to 0^+$. -/
theorem IsControlledSlowlyVaryingAtZero.tendsto_integral_div_atTop_of_monotoneOn
    {ℓ φ₁ φ₂ : ℝ → ℝ} (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) (hmeas : Measurable ℓ)
    (hgen : ¬ ∃ L > 0, Tendsto ℓ (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hmono : MonotoneOn φ₂ (Ioc (0 : ℝ) 1)) :
    Tendsto (fun x : ℝ ↦ ∫ t in x..1, φ₂ t / t) (𝓝[>] (0 : ℝ)) atTop := by
  have heq : ∀ t ∈ Ioc (0 : ℝ) 1, sSup (φ₂ '' Ioc (0 : ℝ) t) = φ₂ t := fun t ht ↦
    le_antisymm (csSup_le (Nonempty.image _ ⟨t, ht.1, le_rfl⟩) <| by
      rintro _ ⟨s, hs, rfl⟩; exact hmono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
      (le_csSup ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (h.mem_Icc_right hs.1).2⟩
        ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  refine (h.tendsto_integral_sSup_div_atTop hmeas hgen).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx.2.le] at ht
  rw [heq t ⟨hx.1.trans_le ht.1, ht.2⟩]

private lemma measurable_deriv_indicator {ℓ ℓ' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt ℓ (ℓ' t) t) :
    Measurable (fun t : ℝ ↦ if t ∈ Ioo (0 : ℝ) (a / 2) then ℓ' t else 0) := by
  have hb : 0 < a / 2 := half_pos ha
  have hcont : ContinuousOn ℓ (Ioo (0 : ℝ) a) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  let f : ℕ → ℝ → ℝ := fun n t ↦
    (Ioo (0 : ℝ) (a / 2)).piecewise
      (fun u ↦ (ℓ (u + (a / 2) / (n + 1 : ℝ)) - ℓ u) / ((a / 2) / (n + 1 : ℝ))) (fun _ ↦ 0) t
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
    have hstep_pos : 0 < (a / 2) / (n + 1 : ℝ) := by positivity
    have hstep_le : (a / 2) / (n + 1 : ℝ) ≤ a / 2 :=
      div_le_self hb.le (by linarith : (1 : ℝ) ≤ n + 1)
    have hcont_n : ContinuousOn
        (fun u : ℝ ↦ (ℓ (u + (a / 2) / (n + 1 : ℝ)) - ℓ u) / ((a / 2) / (n + 1 : ℝ)))
        (Ioo (0 : ℝ) (a / 2)) := by
      refine ((hcont.comp (continuousOn_id.add continuousOn_const) fun u hu ↦ ?_).sub
        (hcont.mono (Ioo_subset_Ioo_right (half_lt_self ha).le))).div_const _
      change 0 < u + (a / 2) / (n + 1 : ℝ) ∧ u + (a / 2) / (n + 1 : ℝ) < a
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ContinuousOn.measurable_piecewise hcont_n continuousOn_const measurableSet_Ioo
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (0 : ℝ) (a / 2)
  · rw [ite_eq_left ht]
    have hslope := (hderiv t ⟨ht.1, ht.2.trans (half_lt_self ha)⟩).tendsto_slope_zero_right
    have hseq : Tendsto (fun n : ℕ ↦ (a / 2) / (n + 1 : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n : ℕ ↦ show 0 < (a / 2) / (n + 1 : ℝ) by positivity)
      have h1 : Tendsto (fun n : ℕ ↦ (a / 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((a / 2) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ (div_eq_mul_inv (a / 2) ((n : ℝ) + 1)).symm
    exact (hslope.comp hseq).congr fun n ↦ by
      dsimp only [Function.comp_apply, f]
      rw [piecewise_eq_of_mem _ _ _ ht, smul_eq_mul, inv_mul_eq_div]
  · rw [ite_eq_right ht]
    exact tendsto_const_nhds.congr fun n ↦ by
      dsimp only [f]; rw [piecewise_eq_of_notMem _ _ _ ht]

/-- Derivative comparison for controlled slow variation: if
$\ell \in \mathrm{CSV}_0(\phi_1, \phi_2)$ is differentiable on $(0, a)$ with derivative $\ell'$
and $t \mapsto t |\ell'(t)|$ is slowly varying at $0^+$, then
$t |\ell'(t)| / \ell(t) = O(\phi_2(t))$ as $t \to 0^+$. -/
theorem IsControlledSlowlyVaryingAtZero.isBigO_mul_abs_deriv_div {ℓ ℓ' φ₁ φ₂ : ℝ → ℝ} {a : ℝ}
    (h : IsControlledSlowlyVaryingAtZero ℓ φ₁ φ₂) (ha : 0 < a)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt ℓ (ℓ' t) t)
    (hsv' : IsSlowlyVaryingAtZero (fun t ↦ t * |ℓ' t|)) :
    (fun t ↦ t * |ℓ' t| / ℓ t) =O[𝓝[>] (0 : ℝ)] φ₂ := by
  let m : ℝ → ℝ := fun t ↦ t * |if t ∈ Ioo (0 : ℝ) (a / 2) then ℓ' t else 0|
  have hm_meas : Measurable m :=
    measurable_id.mul (continuous_abs.measurable.comp (measurable_deriv_indicator ha hderiv))
  have hm_sv : IsSlowlyVaryingAtZero m := hsv'.congr <|
    Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos ha)) fun t
      (ht : t ∈ Ioo (0 : ℝ) (a / 2)) ↦ by
      change t * |ℓ' t| = t * |if t ∈ Ioo (0 : ℝ) (a / 2) then ℓ' t else 0|
      rw [ite_eq_left ht]
  have huct := Metric.tendstoUniformlyOn_iff.mp
    (hm_sv.tendstoUniformlyOn_div hm_meas zero_lt_one (b := 2)) (1 / 2) (by norm_num)
  refine IsBigO.of_bound (4 * φ₁ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < a / 4)), huct,
    hm_sv.eventually_pos] with t ht hu hmt_pos
  have ht1 : t ≤ 1 := (ht.2.trans_le (min_le_left _ _)).le
  have ht2a : 2 * t < a / 2 := by linarith [ht.2.trans_le (min_le_right _ _)]
  have hcont_t : ContinuousOn ℓ (Icc t (2 * t)) := fun u hu ↦
    (hderiv u ⟨ht.1.trans_le hu.1, hu.2.trans_lt (ht2a.trans (half_lt_self ha))⟩)
      |>.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ℓ ℓ' (lt_two_mul_self ht.1) hcont_t
    fun u hu ↦ hderiv u ⟨ht.1.trans hu.1, hu.2.trans (ht2a.trans (half_lt_self ha))⟩
  have hmc := hu (c / t) ⟨(one_le_div ht.1).mpr hc.1.le, (div_le_iff₀ ht.1).mpr hc.2.le⟩
  rw [div_mul_cancel₀ _ ht.1.ne', Real.dist_eq] at hmc
  have hmc_ge : (1 / 2 : ℝ) * m t ≤ m c :=
    (le_div_iff₀ hmt_pos).mp (by linarith [(abs_lt.mp hmc).2])
  have hmt_eq : m t = t * |ℓ' t| := by
    dsimp only [m]; rw [ite_eq_left (show t ∈ Ioo (0 : ℝ) (a / 2) from ⟨ht.1, by linarith⟩)]
  have hmc_eq : m c = c * |ℓ' c| := by
    dsimp only [m]
    rw [ite_eq_left (show c ∈ Ioo (0 : ℝ) (a / 2) from ⟨ht.1.trans hc.1, hc.2.trans ht2a⟩)]
  rw [hmt_eq, hmc_eq] at hmc_ge
  have hdiff_eq : ℓ (2 * t) - ℓ t = t * ℓ' c := by
    have h2t : 2 * t - t = t := by ring
    rw [h2t, eq_div_iff ht.1.ne'] at hslope; linarith
  have hℓt_pos : 0 < ℓ t := h.pos_of_pos ht.1
  have hbd : |ℓ (2 * t) / ℓ t - 1| ≤ φ₁ 2 * φ₂ t :=
    h.abs_div_sub_one_le two_pos ⟨ht.1, ht1⟩
  have hkey : (1 / 4 : ℝ) * (t * |ℓ' t|) ≤ t * |ℓ' c| := by
    have h1 : (1 / 2 : ℝ) * (t * |ℓ' t|) ≤ (2 * t) * |ℓ' c| :=
      hmc_ge.trans (mul_le_mul_of_nonneg_right hc.2.le (abs_nonneg _))
    linarith
  have hkey2 : (1 / 4 : ℝ) * (t * |ℓ' t| / ℓ t) ≤ |ℓ (2 * t) / ℓ t - 1| := by
    rw [div_sub_one hℓt_pos.ne', hdiff_eq, abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos hℓt_pos]
    calc (1 / 4 : ℝ) * (t * |ℓ' t| / ℓ t)
        = ((1 / 4 : ℝ) * (t * |ℓ' t|)) / ℓ t := by ring
      _ ≤ (t * |ℓ' c|) / ℓ t := div_le_div_of_nonneg_right hkey hℓt_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg ht.1.le (abs_nonneg _)) hℓt_pos.le),
    abs_of_nonneg (h.mem_Icc_right ht.1).1]
  linarith

/-! ### 2. Discrete Exponential-Series Hardy--Littlewood--Karamata Equivalences -/

/-- Cumulative distribution function $u \mapsto \sum_{n : b_n \le u} a_n$ of a discrete measure
$\sum_n a_n \delta_{b_n}$ on $\mathbb{R}$. -/
@[expose]
noncomputable def discreteCdf (a b : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, if b n ≤ u then a n else 0

/-- Definitional unfolding of `discreteCdf a b u`. -/
lemma discreteCdf_def (a b : ℕ → ℝ) (u : ℝ) :
    discreteCdf a b u = ∑' n : ℕ, if b n ≤ u then a n else 0 := rfl

/-- On any finite set containing $\{n : b_n \le u\}$, `discreteCdf` reduces to a finite sum. -/
lemma discreteCdf_eq_sum {a b : ℕ → ℝ} {u : ℝ} {s : Finset ℕ}
    (hs : ∀ n : ℕ, b n ≤ u → n ∈ s) :
    discreteCdf a b u = ∑ n ∈ s, if b n ≤ u then a n else 0 := by
  rw [discreteCdf_def]
  exact tsum_eq_sum fun n hn ↦ ite_eq_right (fun hle ↦ hn (hs n hle))

/-- For the unit grid $b_n = n$ and $u \ge 0$, `discreteCdf` equals the floor partial sum
$\sum_{n = 0}^{\lfloor u \rfloor} a_n$. -/
@[simp, grind =]
lemma discreteCdf_natCast_eq_sum_range {a : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    discreteCdf a (fun n : ℕ ↦ (n : ℝ)) u = ∑ n ∈ Finset.range (⌊u⌋₊ + 1), a n := by
  rw [discreteCdf_eq_sum (s := Finset.range (⌊u⌋₊ + 1)) fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hn))]
  refine Finset.sum_congr rfl fun n hn ↦ ite_eq_left ?_
  exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans (Nat.floor_le hu)

/-- Nonnegativity of `discreteCdf` for nonnegative weights. -/
lemma discreteCdf_nonneg {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (u : ℝ) :
    0 ≤ discreteCdf a b u := by
  rw [discreteCdf_def]
  exact tsum_nonneg fun n ↦ by split_ifs <;> [exact ha0 n; exact le_rfl]

/-- Monotonicity of `discreteCdf` for nonnegative weights when $b_n \to +\infty$. -/
lemma discreteCdf_monotone {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hb_top : Tendsto b atTop atTop) : Monotone (discreteCdf a b) := by
  intro u v huv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_top.eventually_gt_atTop v)
  rw [discreteCdf_eq_sum (s := Finset.range N) fun n hn ↦
      Finset.mem_range.mpr (by by_contra hge; linarith [hN n (not_lt.mp hge)]),
    discreteCdf_eq_sum (s := Finset.range N) fun n hn ↦
      Finset.mem_range.mpr (by by_contra hge; linarith [hN n (not_lt.mp hge)])]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans huv) h2
  · exact ha0 n
  · exact le_rfl

private lemma discreteCdf_locallyIntegrableOn {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hb_top : Tendsto b atTop atTop) :
    LocallyIntegrableOn (discreteCdf a b) (Ici 0) volume := by
  have hmono := discreteCdf_monotone ha0 hb_top
  refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K _ hK ↦ ?_
  obtain ⟨B, hB⟩ := hK.bddAbove
  refine (integrableOn_const (C := discreteCdf a b B) (hs := hK.measure_lt_top.ne)).mono'
    hmono.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (discreteCdf_nonneg ha0 u)]
  exact hmono (hB hu)

private lemma discreteCdf_laplace_lintegral {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hb0 : ∀ n, 0 ≤ b n) (hb_top : Tendsto b atTop atTop) {s : ℝ} (hs : 0 < s) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * u) * discreteCdf a b u) =
      ENNReal.ofReal s⁻¹ * ∑' n : ℕ, ENNReal.ofReal (a n * Real.exp (-s * b n)) := by
  let term : ℕ → ℝ → ENNReal := fun n u ↦
    ENNReal.ofReal (if b n ≤ u then a n * Real.exp (-s * u) else 0)
  have hpt : ∀ u : ℝ, ENNReal.ofReal (Real.exp (-s * u) * discreteCdf a b u) =
      ∑' n : ℕ, term n u := fun u ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_top.eventually_gt_atTop u)
    have hfin : ∀ n : ℕ, b n ≤ u → n ∈ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (by by_contra hge; linarith [hN n (not_lt.mp hge)])
    rw [discreteCdf_eq_sum hfin, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by
        split_ifs <;> [exact mul_nonneg (Real.exp_nonneg _) (ha0 n); exact (mul_zero _).ge],
      tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        dsimp only [term]; rw [ite_eq_right fun hle ↦ hn (hfin n hle), ENNReal.ofReal_zero]]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [term]; split_ifs <;> simp [mul_comm]
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n ↦
    (Measurable.ite (measurableSet_Ici (a := b n))
      (measurable_const.mul ((measurable_const.mul measurable_id).exp))
      measurable_const).ennreal_ofReal
  simp_rw [hpt]
  rw [lintegral_tsum (f := term) fun n ↦ (hterm_meas n).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hterm : ∫⁻ u in Ioi (0 : ℝ), term n u =
      ∫⁻ u in Ioi (b n), ENNReal.ofReal (a n * Real.exp (-s * u)) := by
    have hind : term n =
        (Ici (b n)).indicator (fun u ↦ ENNReal.ofReal (a n * Real.exp (-s * u))) := by
      ext u; dsimp only [term]; by_cases hu : b n ≤ u <;> simp [indicator, hu]
    have hinter : Ici (b n) ∩ Ioi (0 : ℝ) =
        if b n = 0 then Ioi 0 else Ici (b n) := by
      ext u; split_ifs with h0
      · simp [h0, lt_iff_le_and_ne, eq_comm]
      · have hpos : 0 < b n := lt_of_le_of_ne (hb0 n) (Ne.symm h0)
        simp only [mem_inter_iff, mem_Ici, mem_Ioi]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpos.trans_le h⟩⟩
    rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hinter]
    split_ifs with h0
    · rw [h0]
    · rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := b n)).symm]
  rw [hterm, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (b n)).const_mul (a n))
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ mul_nonneg (ha0 n) (Real.exp_nonneg _)),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) (b n),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1; field_simp [hs.ne']

/-- Exact Tonelli summability-integrability equivalence and identity for discrete exponential
series $\sum_{n=0}^\infty a_n \mathrm{e}^{-s b_n}$ with $a_n, b_n \ge 0$ and
$b_n \to +\infty$. -/
theorem summable_exp_mul_iff_integrableOn_discreteCdf {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hb0 : ∀ n, 0 ≤ b n) (hb_top : Tendsto b atTop atTop) {s : ℝ} (hs : 0 < s) :
    (Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n)) ↔
      IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * discreteCdf a b u) (Ioi 0) volume) ∧
    (Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n)) →
      ∑' n : ℕ, a n * Real.exp (-s * b n) =
        s * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * discreteCdf a b u) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-s * u) * discreteCdf a b u)
      (volume.restrict (Ioi 0)) :=
    ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
      (discreteCdf_monotone ha0 hb_top).measurable.aestronglyMeasurable
  have hnn : ∀ u : ℝ, 0 ≤ Real.exp (-s * u) * discreteCdf a b u := fun u ↦
    mul_nonneg (Real.exp_nonneg _) (discreteCdf_nonneg ha0 u)
  have hlint := discreteCdf_laplace_lintegral ha0 hb0 hb_top hs
  have hint_iff : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * discreteCdf a b u) (Ioi 0) volume ↔
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * u) * discreteCdf a b u) < ⊤ := by
    rw [IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmeas, h⟩⟩
  have hsum_iff : Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n)) ↔
      ∑' n : ℕ, ENNReal.ofReal (a n * Real.exp (-s * b n)) < ⊤ := by
    constructor
    · intro hsumm
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (ha0 n) (Real.exp_nonneg _)) hsumm]
      exact ENNReal.ofReal_lt_top
    · intro hlt
      refine summable_of_sum_range_le
        (c := (∑' n : ℕ, ENNReal.ofReal (a n * Real.exp (-s * b n))).toReal)
        (fun n ↦ mul_nonneg (ha0 n) (Real.exp_nonneg _)) fun N ↦ ?_
      have h1 : ENNReal.ofReal (∑ n ∈ Finset.range N, a n * Real.exp (-s * b n)) ≤
          ∑' n : ℕ, ENNReal.ofReal (a n * Real.exp (-s * b n)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (ha0 n) (Real.exp_nonneg _)]
        exact sum_le_tsum (Finset.range N)
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h1
  have hmul_lt : ENNReal.ofReal s⁻¹ * ∑' n : ℕ, ENNReal.ofReal (a n * Real.exp (-s * b n)) < ⊤ ↔
      ∑' n : ℕ, ENNReal.ofReal (a n * Real.exp (-s * b n)) < ⊤ := by
    have hs0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
    constructor
    · intro h
      by_contra htop
      rw [not_lt_top_iff] at htop
      rw [htop, ENNReal.mul_top hs0] at h
      exact lt_irrefl _ h
    · intro h; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  have hiff : Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n)) ↔
      IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * discreteCdf a b u) (Ioi 0) volume := by
    rw [hint_iff, hlint, hmul_lt, ← hsum_iff]
  refine ⟨hiff, fun hsumm ↦ ?_⟩
  have hint := hiff.mp hsumm
  have hEq := congr_arg ENNReal.toReal hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hnn u),
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (ha0 n) (Real.exp_nonneg _)) hsumm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hs.le)
      (tsum_nonneg fun n ↦ mul_nonneg (ha0 n) (Real.exp_nonneg _)))] at hEq
  rw [hEq, mul_inv_cancel_left₀ hs.ne']

/-- General discrete exponential-series Hardy--Littlewood--Karamata equivalence: for nonnegative
weights $(a_n)$ and nonnegative exponents $b_n \to +\infty$, Borel measurable slowly varying $L$,
$\rho \ge 0$, and $C > 0$,
$\sum_{n=0}^\infty a_n \mathrm{e}^{-s b_n} \sim C s^{-\rho} L(s^{-1})$ as $s \to 0^+$ (with
convergence for all $s > 0$) holds if and only if
$\sum_{b_n \le u} a_n \sim \frac{C}{\Gamma(\rho + 1)} u^\rho L(u)$ as $u \to +\infty$. -/
theorem IsSlowlyVarying.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_discreteCdf
    {L : ℝ → ℝ} {a b : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hC : 0 < C) (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (hb_top : Tendsto b atTop atTop) :
    ((∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n))) ∧
      ((fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * b n)) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ C * s ^ (-ρ) * L s⁻¹))) ↔
      (discreteCdf a b ~[atTop] (fun u ↦ (C / Real.Gamma (ρ + 1)) * u ^ ρ * L u)) := by
  have hloc := discreteCdf_locallyIntegrableOn ha0 hb_top
  have hmono := discreteCdf_monotone ha0 hb_top
  have hΓ_pos : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · rintro ⟨hsumm, heq⟩
    have hint : ∀ s > 0, IntegrableOn (fun u ↦ Real.exp (-s * u) * discreteCdf a b u) (Ioi 0)
        volume := fun s hs ↦ (summable_exp_mul_iff_integrableOn_discreteCdf ha0 hb0 hb_top hs).1.mp
      (hsumm s hs)
    have hlap : (fun s : ℝ ↦ ∫ u in Ioi 0, Real.exp (-s * u) * discreteCdf a b u) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ C * s ^ (-(ρ + 1)) * L s⁻¹) := by
      have h1 : (fun s : ℝ ↦ ∫ u in Ioi 0, Real.exp (-s * u) * discreteCdf a b u) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun s ↦ s⁻¹ * ∑' n : ℕ, a n * Real.exp (-s * b n)) :=
        eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
          dsimp only
          rw [(summable_exp_mul_iff_integrableOn_discreteCdf ha0 hb0 hb_top hs).2 (hsumm s hs),
            inv_mul_cancel_left₀ hs.ne']
      have h2 : (fun s : ℝ ↦ s⁻¹ * (C * s ^ (-ρ) * L s⁻¹)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun s ↦ C * s ^ (-(ρ + 1)) * L s⁻¹) :=
        eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
          dsimp only
          rw [show -(ρ + 1) = -1 + -ρ by ring, Real.rpow_add hs, Real.rpow_neg_one]; ring
      exact h1.isEquivalent.trans <| ((IsEquivalent.refl.mul heq).trans h2.isEquivalent)
    have hint_eq := (hL.integrableOn_and_isEquivalent_laplace_iff_isEquivalent_integral hmeas
      (by linarith : 0 ≤ ρ + 1) hC hloc (fun t _ ↦ discreteCdf_nonneg ha0 t)).mp ⟨hint, hlap⟩
    have hmd := hL.isEquivalent_of_integral_isEquivalent_of_monotone
      (div_pos hC (Real.Gamma_pos_of_pos (by linarith))) (by linarith : 0 < ρ + 1)
      (Or.inl (hmono.monotoneOn _)) hloc hint_eq
    refine hmd.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun u ↦ ?_)
    rw [add_sub_cancel_right, Real.Gamma_add_one (by linarith : ρ + 1 ≠ 0)]
    field_simp [hΓ_pos.ne', (by linarith : ρ + 1 ≠ 0)]
  · intro heq
    have hF_bigO : discreteCdf a b =O[atTop] (fun u ↦ u ^ ρ * L u) :=
      heq.isBigO.trans (by simpa only [mul_assoc] using
        (isBigO_refl (fun u : ℝ ↦ u ^ ρ * L u) atTop).const_mul_left (C / Real.Gamma (ρ + 1)))
    have hint : ∀ s > 0, IntegrableOn (fun u ↦ Real.exp (-s * u) * discreteCdf a b u) (Ioi 0)
        volume := fun s hs ↦ hL.integrableOn_exp_neg_mul_of_isBigO hmeas hloc hF_bigO hs
    have hsumm : ∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n)) := fun s hs ↦
      (summable_exp_mul_iff_integrableOn_discreteCdf ha0 hb0 hb_top hs).1.mpr (hint s hs)
    refine ⟨hsumm, ?_⟩
    have hg_ne : ∀ᶠ u : ℝ in atTop, u ^ ρ * L u ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with u hu hLu
      exact mul_ne_zero (Real.rpow_pos_of_pos hu ρ).ne' hLu
    have hlim : Tendsto (fun u : ℝ ↦ discreteCdf a b u / (u ^ ρ * L u)) atTop
        (𝓝 (C / Real.Gamma (ρ + 1))) := by
      have h1 := ((isEquivalent_iff_tendsto_one (hg_ne.mono fun _ hu ↦
        mul_ne_zero (div_pos hC hΓ_pos).ne' hu)).mp
          (heq.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))).const_mul
        (C / Real.Gamma (ρ + 1))
      rw [mul_one] at h1
      exact h1.congr fun u ↦ by dsimp only [Pi.div_apply]; field_simp [(div_pos hC hΓ_pos).ne']
    have hab := hL.tendsto_integral_exp_neg_mul_div hmeas (by linarith : -1 < ρ) hloc hlim
    rw [div_mul_cancel₀ C hΓ_pos.ne'] at hab
    refine isEquivalent_of_tendsto_one ?_
    have h1 := hab.div_const C
    rw [div_self hC.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Pi.div_apply]
    rw [(summable_exp_mul_iff_integrableOn_discreteCdf ha0 hb0 hb_top hs).2 (hsumm s hs),
      show -(ρ + 1) = -1 + -ρ by ring, Real.rpow_add hs, Real.rpow_neg_one]
    field_simp [hs.ne', hC.ne']

/-- Unit-grid ($b_n = n$) floor-sum Hardy--Littlewood--Karamata equivalence for discrete
exponential series. -/
theorem IsSlowlyVarying.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_sum_floor
    {L : ℝ → ℝ} {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hC : 0 < C) (ha0 : ∀ n, 0 ≤ a n) :
    ((∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * (n : ℝ)))) ∧
      ((fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * (n : ℝ))) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ C * s ^ (-ρ) * L s⁻¹))) ↔
      ((fun x : ℝ ↦ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n) ~[atTop]
        (fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * L x)) := by
  have h := hL.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_discreteCdf hmeas hρ hC ha0
    (fun n ↦ Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
  refine h.trans ⟨fun h1 ↦ h1.congr_left ?_, fun h1 ↦ h1.congr_left ?_⟩
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ discreteCdf_natCast_eq_sum_range hx
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (discreteCdf_natCast_eq_sum_range hx).symm

/-- Unit-grid ($b_n = n$) natural-index partial-sum Hardy--Littlewood--Karamata equivalence for
discrete exponential series. -/
theorem IsSlowlyVarying.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_sum_range
    {L : ℝ → ℝ} {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hC : 0 < C) (ha0 : ∀ n, 0 ≤ a n) :
    ((∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * (n : ℝ)))) ∧
      ((fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * (n : ℝ))) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ C * s ^ (-ρ) * L s⁻¹))) ↔
      ((fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) ~[atTop]
        (fun N : ℕ ↦ (C / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ * L N)) := by
  rw [hL.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_sum_floor hmeas hρ hC ha0]
  have hL_ratio : ∀ {g : ℝ → ℝ}, Tendsto (fun x ↦ g x / x) atTop (𝓝 1) →
      (fun x ↦ g x ^ ρ * L (g x)) ~[atTop] (fun x ↦ x ^ ρ * L x) := fun {g} hg ↦ by
    have hL_g : Tendsto (fun x ↦ L (g x) / L x) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        Metric.tendstoUniformlyOn_iff.mp (hL.tendstoUniformlyOn_div hmeas (a := 1 / 2) (b := 2)
          (by norm_num)) ε hε,
        hg.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
        with x hx hu hgx
      have hstep := hu (g x / x) hgx
      rw [div_mul_cancel₀ _ hx.ne', dist_comm] at hstep; exact hstep
    have hpow : Tendsto (fun x ↦ (g x / x) ^ ρ) atTop (𝓝 1) := by
      simpa using hg.rpow_const (p := ρ) (Or.inl one_ne_zero)
    have hmul : Tendsto (fun x ↦ (g x / x) ^ ρ * (L (g x) / L x)) atTop (𝓝 1) := by
      simpa only [mul_one] using hpow.mul hL_g
    refine isEquivalent_of_tendsto_one (hmul.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hg.eventually (Ioi_mem_nhds zero_lt_one)]
      with x hx hgx
    have hgx_pos : 0 < g x := by have := (lt_div_iff₀ hx).mp hgx; linarith
    dsimp only [Pi.div_apply]
    rw [Real.div_rpow hgx_pos.le hx.le]; ring
  constructor
  · intro heq
    have hnat := heq.comp_tendsto (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    have h_eq1 : (fun N : ℕ ↦ ∑ n ∈ Finset.range (⌊((N - 1 : ℕ) : ℝ)⌋₊ + 1), a n) =ᶠ[atTop]
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) :=
      (eventually_ge_atTop 1).mono fun N hN ↦ by
        dsimp only; rw [Nat.floor_natCast, Nat.sub_add_cancel hN]
    have hsub_div : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at h1
      exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by field_simp [hx.ne'])
    have h_eq2 : (fun N : ℕ ↦ (C / Real.Gamma (ρ + 1)) * ((N - 1 : ℕ) : ℝ) ^ ρ *
          L ((N - 1 : ℕ) : ℝ)) ~[atTop]
        (fun N : ℕ ↦ (C / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ * L N) := by
      have hreal := (IsEquivalent.refl (u := fun _ : ℝ ↦ C / Real.Gamma (ρ + 1))).mul
        (hL_ratio hsub_div)
      refine ((hreal.comp_tendsto tendsto_natCast_atTop_atTop).congr_left ?_).congr_right ?_
      · exact (eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Nat.cast_sub hN, Nat.cast_one]; ring
      · exact Eventually.of_forall fun N ↦ by dsimp only [Function.comp_apply, Pi.mul_apply]; ring
    exact h_eq1.symm.isEquivalent.trans (hnat.trans h_eq2)
  · intro heq
    have hfl_top : Tendsto (fun x : ℝ ↦ ⌊x⌋₊ + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro N
      exact ⟨N, fun x hx ↦ (Nat.le_floor hx).trans (Nat.le_succ _)⟩
    have hfl_div : Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by
          have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + x⁻¹) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add tendsto_inv_atTop_zero
          rwa [add_zero] at h1)
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          rw [one_le_div hx]; exact_mod_cast (Nat.lt_floor_add_one x).le)
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          rw [div_le_iff₀ hx, add_mul, one_mul, inv_mul_cancel₀ hx.ne', Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le hx.le])
    have h2 := (IsEquivalent.refl (u := fun _ : ℝ ↦ C / Real.Gamma (ρ + 1))).mul
      (hL_ratio hfl_div)
    exact (heq.comp_tendsto hfl_top).trans <|
      (h2.congr_left (Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply]; ring)).congr_right
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

/-- Pure regular-variation equivalence for general discrete exponential series (zero measurability
assumptions): for $a_n, b_n \ge 0$ with $b_n \to +\infty$ and $\rho \ge 0$, the exponential series
converges on $(0, \infty)$ and is regularly varying of index $-\rho$ at $0^+$ if and only if
`discreteCdf a b` is regularly varying of index $\rho$ at $+\infty$. -/
theorem summable_and_isRegularlyVaryingAtZero_tsum_exp_iff_isRegularlyVarying_discreteCdf
    {a b : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (hb_top : Tendsto b atTop atTop) :
    ((∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * b n))) ∧
      IsRegularlyVaryingAtZero (fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * b n)) (-ρ)) ↔
      IsRegularlyVarying (discreteCdf a b) ρ := by
  have hΓ_pos : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · rintro ⟨hsumm, hrv⟩
    let L : ℝ → ℝ := fun u ↦
      if 0 < u then u ^ (-ρ) * ∑' n : ℕ, a n * Real.exp (-u⁻¹ * b n) else 0
    have hL_sv : IsSlowlyVarying L := by
      have h1 : IsRegularlyVarying (fun u : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-u⁻¹ * b n)) ρ := by
        simpa only [neg_neg] using isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv
      exact (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h1).congr <|
        (eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by dsimp only [L]; rw [ite_eq_left hu]
    have hL_meas : Measurable L := by
      have htsum_meas : Measurable (fun u : ℝ ↦
          if 0 < u then ∑' n : ℕ, a n * Real.exp (-u⁻¹ * b n) else 0) := by
        refine measurable_of_tendsto_metrizable
          (f := fun N u ↦ if 0 < u then ∑ n ∈ Finset.range N, a n * Real.exp (-u⁻¹ * b n) else 0)
          (fun N ↦ Measurable.ite (measurableSet_Ioi (a := (0 : ℝ)))
            (Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
              ((measurable_inv.neg.mul measurable_const).exp)) measurable_const)
          (tendsto_pi_nhds.mpr fun u ↦ ?_)
        by_cases hu : 0 < u
        · simpa only [ite_eq_left hu] using (hsumm u⁻¹ (inv_pos.mpr hu)).hasSum.tendsto_sum_nat
        · simpa only [ite_eq_right hu] using tendsto_const_nhds
      have hprod : Measurable (fun u : ℝ ↦
          u ^ (-ρ) * if 0 < u then ∑' n : ℕ, a n * Real.exp (-u⁻¹ * b n) else 0) :=
        (measurable_id.pow_const (-ρ)).mul htsum_meas
      have heq_fn : L = fun u : ℝ ↦
          u ^ (-ρ) * if 0 < u then ∑' n : ℕ, a n * Real.exp (-u⁻¹ * b n) else 0 := by
        ext u; dsimp only [L]; by_cases hu : 0 < u <;> simp [hu]
      rwa [heq_fn]
    have heq_f : (fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * b n)) ~[𝓝[>] (0 : ℝ)]
        (fun s ↦ 1 * s ^ (-ρ) * L s⁻¹) :=
      EventuallyEq.isEquivalent <| eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
        dsimp only [L]
        rw [ite_eq_left (inv_pos.mpr hs), inv_inv, one_mul, Real.inv_rpow hs.le,
          Real.rpow_neg hs.le, inv_inv, ← mul_assoc,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hs ρ).ne', one_mul]
    have hcdf := (hL_sv.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_discreteCdf hL_meas
      hρ zero_lt_one ha0 hb0 hb_top).mp ⟨hsumm, heq_f⟩
    exact ((hL_sv.const_mul (inv_pos.mpr hΓ_pos)).rpow_mul ρ).of_isEquivalent <|
      hcdf.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun u ↦ by
        rw [one_div]; ring)
  · intro hrv
    let L : ℝ → ℝ := fun u ↦ if 0 < u then u ^ (-ρ) * discreteCdf a b u else 0
    have hL_sv : IsSlowlyVarying L :=
      (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv).congr <|
        (eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by dsimp only [L]; rw [ite_eq_left hu]
    have hL_meas : Measurable L :=
      Measurable.ite (measurableSet_Ioi (a := (0 : ℝ)))
        ((measurable_id.pow_const (-ρ)).mul (discreteCdf_monotone ha0 hb_top).measurable)
        measurable_const
    have heq_cdf : discreteCdf a b ~[atTop]
        (fun u ↦ (Real.Gamma (ρ + 1) / Real.Gamma (ρ + 1)) * u ^ ρ * L u) :=
      EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
        dsimp only [L]
        rw [ite_eq_left hu, div_self hΓ_pos.ne', one_mul, ← mul_assoc, ← Real.rpow_add hu,
          add_neg_cancel, Real.rpow_zero, one_mul]
    obtain ⟨hsumm, heq_f⟩ := (hL_sv.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_discreteCdf
      hL_meas hρ hΓ_pos ha0 hb0 hb_top).mpr heq_cdf
    refine ⟨hsumm, ?_⟩
    have hrv_rhs : IsRegularlyVaryingAtZero (fun s : ℝ ↦ Real.Gamma (ρ + 1) * s ^ (-ρ) * L s⁻¹)
        (-ρ) := by
      refine isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr ?_
      rw [neg_neg]
      exact ((hL_sv.const_mul hΓ_pos).rpow_mul ρ).congr <|
        (eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
          dsimp only
          rw [inv_inv, Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]; ring
    exact hrv_rhs.of_isEquivalent heq_f

/-- Unit-grid ($b_n = n$) pure regular-variation equivalence (zero measurability assumptions):
$\sum_{n=0}^\infty a_n \mathrm{e}^{-s n}$ converges on $(0, \infty)$ and is regularly varying of
index $-\rho$ at $0^+$ if and only if $x \mapsto \sum_{n=0}^{\lfloor x \rfloor} a_n$ is regularly
varying of index $\rho$ at $+\infty$. -/
theorem summable_and_isRegularlyVaryingAtZero_tsum_exp_iff_isRegularlyVarying_sum_floor
    {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (ha0 : ∀ n, 0 ≤ a n) :
    ((∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * (n : ℝ)))) ∧
      IsRegularlyVaryingAtZero (fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * (n : ℝ))) (-ρ)) ↔
      IsRegularlyVarying (fun x : ℝ ↦ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n) ρ := by
  have h := summable_and_isRegularlyVaryingAtZero_tsum_exp_iff_isRegularlyVarying_discreteCdf
    hρ ha0 (fun n ↦ Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
  refine h.trans ⟨fun h1 ↦ h1.congr ?_, fun h1 ↦ h1.congr ?_⟩
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ discreteCdf_natCast_eq_sum_range hx
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (discreteCdf_natCast_eq_sum_range hx).symm

/-- Monotone density corollary for discrete exponential series on $\mathbb{N}$: if $a_n \ge 0$ is
eventually monotone or antitone, $L$ is Borel measurable and slowly varying at $+\infty$,
$\rho > 0$, $C > 0$, and $\sum_{n=0}^\infty a_n \mathrm{e}^{-s n} \sim C s^{-\rho} L(s^{-1})$ as
$s \to 0^+$, then $a_n \sim (C / \Gamma(\rho))\, n^{\rho - 1} L(n)$ as $n \to \infty$. -/
theorem IsSlowlyVarying.isEquivalent_of_tsum_exp_of_monotone {L : ℝ → ℝ} {a : ℕ → ℝ} {ρ C : ℝ}
    {N₀ : ℕ} (hL : IsSlowlyVarying L) (hL_meas : Measurable L) (hρ : 0 < ρ) (hC : 0 < C)
    (ha0 : ∀ n, 0 ≤ a n)
    (hmono : (∀ m n, N₀ ≤ m → m ≤ n → a m ≤ a n) ∨ (∀ m n, N₀ ≤ m → m ≤ n → a n ≤ a m))
    (hsumm : ∀ s > 0, Summable (fun n : ℕ ↦ a n * Real.exp (-s * (n : ℝ))))
    (heq : (fun s : ℝ ↦ ∑' n : ℕ, a n * Real.exp (-s * (n : ℝ))) ~[𝓝[>] (0 : ℝ)]
      (fun s ↦ C * s ^ (-ρ) * L s⁻¹)) :
    a ~[atTop] (fun n : ℕ ↦ (C / Real.Gamma ρ) * (n : ℝ) ^ (ρ - 1) * L (n : ℝ)) := by
  have hΓρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have hΓ : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ.ne'
  have hsum_fl : (fun x : ℝ ↦ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n) ~[atTop]
      (fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * L x) :=
    (hL.summable_and_isEquivalent_tsum_exp_iff_isEquivalent_sum_floor hL_meas hρ.le hC ha0).mp
      ⟨hsumm, heq⟩
  -- Define the step function $u(t) = a_{\lfloor t \rfloor}$ on $[N_0, \infty)$.
  let u : ℝ → ℝ := fun t ↦ a ⌊t⌋₊
  have hu_mono : MonotoneOn u (Ici (N₀ : ℝ)) ∨ AntitoneOn u (Ici (N₀ : ℝ)) := by
    rcases hmono with hm | ha
    · exact Or.inl fun x hx y hy hxy ↦ hm ⌊x⌋₊ ⌊y⌋₊ (Nat.le_floor hx) (Nat.floor_mono hxy)
    · exact Or.inr fun x hx y hy hxy ↦ ha ⌊x⌋₊ ⌊y⌋₊ (Nat.le_floor hx) (Nat.floor_mono hxy)
  have hu_loc : LocallyIntegrableOn u (Ici (N₀ : ℝ)) volume := by
    have hnbhd : ∀ x : ℝ, Icc (N₀ : ℝ) (x + 1) ∈ 𝓝[Ici (N₀ : ℝ)] x := fun x ↦
      mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, lt_add_one x,
        fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
    rcases hu_mono with hm | ha
    · exact fun x _ ↦ ⟨Icc (N₀ : ℝ) (x + 1), hnbhd x,
        (hm.mono fun y (hy : y ∈ Icc (N₀ : ℝ) (x + 1)) ↦ hy.1).integrableOn_isCompact
          isCompact_Icc⟩
    · exact fun x _ ↦ ⟨Icc (N₀ : ℝ) (x + 1), hnbhd x,
        (ha.mono fun y (hy : y ∈ Icc (N₀ : ℝ) (x + 1)) ↦ hy.1).integrableOn_isCompact
          isCompact_Icc⟩
  have hint_unit : ∀ k : ℕ, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), u t = a k := fun k ↦ by
    have hcongr : EqOn u (fun _ ↦ a k) (Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht ↦ by
      dsimp only [u]; congr 1
      exact Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans ht.1) |>.mpr
        ⟨ht.1, by simpa using ht.2⟩
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ico]
    push_cast; simp
  have hint_nat : ∀ m : ℕ, N₀ ≤ m →
      ∫ t in (N₀ : ℝ)..(m : ℝ), u t = (∑ k ∈ Finset.range m, a k) - ∑ k ∈ Finset.range N₀, a k := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hle1 : (N₀ : ℝ) ≤ ((N₀ + d : ℕ) : ℝ) := by norm_cast; omega
      have hle2 : ((N₀ + d : ℕ) : ℝ) ≤ ((N₀ + d + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hi1 : IntervalIntegrable u volume (N₀ : ℝ) ((N₀ + d : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle1).mpr <|
          hu_loc.integrableOn_compact_subset (fun t ht ↦ ht.1) isCompact_Icc
      have hi2 : IntervalIntegrable u volume ((N₀ + d : ℕ) : ℝ) ((N₀ + d + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle2).mpr <|
          hu_loc.integrableOn_compact_subset (fun t ht ↦ hle1.trans ht.1) isCompact_Icc
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hstep : ∫ t in ((N₀ + d : ℕ) : ℝ)..((N₀ + d + 1 : ℕ) : ℝ), u t = a (N₀ + d) :=
        hint_unit (N₀ + d)
      have hcast : ((N₀ + (d + 1) : ℕ) : ℝ) = ((N₀ + d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, ← hadd, ih, hstep]
      have hrg : N₀ + (d + 1) = (N₀ + d) + 1 := by omega
      rw [hrg, Finset.sum_range_succ]; ring
  -- Relate $\int_{N_0}^x u(t)\,\mathrm{d}t$ to $\sum_{n \le \lfloor x \rfloor} a_n$.
  have hΓ1_pos : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsum_fl_sub : (fun x : ℝ ↦ ∑ n ∈ Finset.range ⌊x⌋₊, a n) ~[atTop]
      (fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * L x) := by
    have hshift : (fun x : ℝ ↦ ∑ n ∈ Finset.range (⌊x - 1⌋₊ + 1), a n) ~[atTop]
        (fun x ↦ (C / Real.Gamma (ρ + 1)) * (x - 1) ^ ρ * L (x - 1)) :=
      hsum_fl.comp_tendsto (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have hrhs : (fun x : ℝ ↦ (C / Real.Gamma (ρ + 1)) * (x - 1) ^ ρ * L (x - 1)) ~[atTop]
        (fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * L x) := by
      have h1 : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 1) := by
        have h : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_inv_atTop_zero
        rw [sub_zero] at h
        exact h.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          field_simp [hx.ne']
      have hL_ratio : Tendsto (fun x : ℝ ↦ L (x - 1) / L x) atTop (𝓝 1) := by
        have huct := Metric.tendstoUniformlyOn_iff.mp
          (hL.tendstoUniformlyOn_div hL_meas (by norm_num : (0 : ℝ) < 1 / 2) (b := 2))
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h1_mem : ∀ᶠ x in atTop, (x - 1) / x ∈ Icc (1 / 2 : ℝ) 2 :=
          h1.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [eventually_gt_atTop (0 : ℝ), h1_mem, huct ε hε] with x hx hmem hu
        have h' := hu ((x - 1) / x) hmem
        rwa [div_mul_cancel₀ _ hx.ne', dist_comm] at h'
      have hpow_ratio : Tendsto (fun x : ℝ ↦ (x - 1) ^ ρ / x ^ ρ) atTop (𝓝 1) := by
        have h := (Real.continuousAt_rpow_const (1 : ℝ) ρ (Or.inl one_ne_zero)).tendsto.comp h1
        rw [Function.comp_def, Real.one_rpow] at h
        exact h.congr' <| (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
          Real.div_rpow (sub_nonneg.mpr hx.le) (zero_lt_one.trans hx).le ρ
      have hprod := hpow_ratio.mul hL_ratio
      rw [mul_one] at hprod
      refine isEquivalent_of_tendsto_one <| hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), hL.eventually_pos] with x hx hLx
      dsimp only [Pi.div_apply]
      have hpos : (C / Real.Gamma (ρ + 1)) ≠ 0 := (div_pos hC hΓ1_pos).ne'
      field_simp [hpos, (Real.rpow_pos_of_pos (zero_lt_one.trans hx) ρ).ne', hLx.ne']
    refine IsEquivalent.congr_left (hshift.trans hrhs) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl : ⌊x⌋₊ = ⌊x - 1⌋₊ + 1 := by
      have h := Nat.floor_add_one (sub_nonneg.mpr hx)
      rwa [sub_add_cancel] at h
    rw [hfl]
  have hint_eq : (fun x : ℝ ↦ ∫ t in (N₀ : ℝ)..x, u t) ~[atTop]
      (fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * L x) := by
    have hdiv_tendsto : Tendsto (fun x : ℝ ↦
        (∫ t in (N₀ : ℝ)..x, u t) / ((C / Real.Gamma (ρ + 1)) * x ^ ρ * L x)) atTop (𝓝 1) := by
      set g : ℝ → ℝ := fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * L x
      have hg_pos : ∀ᶠ x in atTop, 0 < g x := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx hLx
        exact mul_pos (mul_pos (div_pos hC hΓ1_pos) (Real.rpow_pos_of_pos hx ρ)) hLx
      have hg_ne : ∀ᶠ x in atTop, g x ≠ 0 := hg_pos.mono fun _ h ↦ h.ne'
      have hconst_zero : Tendsto (fun x : ℝ ↦ (∑ k ∈ Finset.range N₀, a k) / g x) atTop (𝓝 0) := by
        have hg_top : Tendsto g atTop atTop := by
          have h1 := hL.tendsto_rpow_mul_atTop hL_meas hρ
          have h2 : Tendsto (fun x : ℝ ↦ (C / Real.Gamma (ρ + 1)) * (x ^ ρ * L x)) atTop atTop :=
            Tendsto.const_mul_atTop (div_pos hC hΓ1_pos) h1
          exact h2.congr fun x ↦ by dsimp only [g]; ring
        exact tendsto_const_nhds.div_atTop hg_top
      have hlo : Tendsto (fun x : ℝ ↦
          ((∑ k ∈ Finset.range ⌊x⌋₊, a k) - ∑ k ∈ Finset.range N₀, a k) / g x) atTop (𝓝 1) := by
        simpa [sub_div] using (isEquivalent_iff_tendsto_one hg_ne |>.mp hsum_fl_sub).sub hconst_zero
      have hhi : Tendsto (fun x : ℝ ↦
          ((∑ k ∈ Finset.range (⌊x⌋₊ + 1), a k) - ∑ k ∈ Finset.range N₀, a k) / g x)
          atTop (𝓝 1) := by
        simpa [sub_div] using (isEquivalent_iff_tendsto_one hg_ne |>.mp hsum_fl).sub hconst_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop (N₀ : ℝ), hg_pos] with x hx hgx
        have hm : N₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
        have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le ((Nat.cast_nonneg N₀).trans hx)
        have hle1 : (N₀ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hm
        have hi1 : IntervalIntegrable u volume (N₀ : ℝ) (⌊x⌋₊ : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle1).mpr <|
            hu_loc.integrableOn_compact_subset (fun t ht ↦ ht.1) isCompact_Icc
        have hi2 : IntervalIntegrable u volume (⌊x⌋₊ : ℝ) x :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hfl_le).mpr <|
            hu_loc.integrableOn_compact_subset (fun t ht ↦ hle1.trans ht.1) isCompact_Icc
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hnn : 0 ≤ ∫ t in (⌊x⌋₊ : ℝ)..x, u t :=
          intervalIntegral.integral_nonneg hfl_le fun t _ ↦ ha0 ⌊t⌋₊
        refine div_le_div_of_nonneg_right ?_ hgx.le
        rw [← hint_nat ⌊x⌋₊ hm]; linarith
      · filter_upwards [eventually_ge_atTop (N₀ : ℝ), hg_pos] with x hx hgx
        have hm : N₀ ≤ ⌊x⌋₊ + 1 := (Nat.le_floor hx).trans (Nat.le_succ _)
        have hx_le : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one x).le
        have hle1 : (N₀ : ℝ) ≤ x := hx
        have hi1 : IntervalIntegrable u volume (N₀ : ℝ) x :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle1).mpr <|
            hu_loc.integrableOn_compact_subset (fun t ht ↦ ht.1) isCompact_Icc
        have hi2 : IntervalIntegrable u volume x ((⌊x⌋₊ + 1 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hx_le).mpr <|
            hu_loc.integrableOn_compact_subset (fun t ht ↦ hle1.trans ht.1) isCompact_Icc
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hnn : 0 ≤ ∫ t in x..((⌊x⌋₊ + 1 : ℕ) : ℝ), u t :=
          intervalIntegral.integral_nonneg hx_le fun t _ ↦ ha0 ⌊t⌋₊
        refine div_le_div_of_nonneg_right ?_ hgx.le
        rw [← hint_nat (⌊x⌋₊ + 1) hm]; linarith
    exact isEquivalent_of_tendsto_one hdiv_tendsto
  have hu_eq := hL.isEquivalent_of_integral_isEquivalent_of_monotone
    (div_pos hC hΓ1_pos) hρ hu_mono hu_loc hint_eq
  have hcomp := hu_eq.comp_tendsto tendsto_natCast_atTop_atTop
  refine (hcomp.congr_left (Eventually.of_forall fun n : ℕ ↦ by
    dsimp only [Function.comp_apply, u]; rw [Nat.floor_natCast])).congr_right
      (Eventually.of_forall fun n : ℕ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hΓ]; field_simp [hρ.ne', hΓρ.ne']

end Asymptotics
