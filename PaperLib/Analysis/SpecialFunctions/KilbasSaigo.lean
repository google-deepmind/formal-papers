module

public import PaperLib.Analysis.SpecialFunctions.KilbasSaigo.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Kilbas–Saigo Mittag-Leffler Reductions, Complex Entireness, and Fractional ODE Kernels

Extends `PaperLib.Analysis.SpecialFunctions.KilbasSaigo.Basic` with:
- telescoping reductions of `PaperLib.Complex.kilbasSaigo` and `PaperLib.Real.kilbasSaigo` to
  two-parameter Mittag-Leffler functions at $m = 1$;
- entire analyticity of `PaperLib.Complex.kilbasSaigo α m l` on $\mathbb{C}$ for general complex
  parameters $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\alpha m) > 0$;
- exact Riemann–Liouville fractional integral and derivative identities on $(0, \infty)$ for the
  homogeneous and inhomogeneous solution kernels of $\partial_t^\alpha y(t) + \lambda t^\beta y(t) =
  t^\mu f_0$.

## Main declarations

- `Complex.kilbasSaigoCoeff_one`, `Complex.kilbasSaigo_one`, `Real.kilbasSaigoCoeff_one`,
  `Real.kilbasSaigo_one`: telescoping reduction to `Complex.mittagLeffler` and
  `Real.mittagLeffler` when $m = 1$.
- `Real.kilbasSaigo_eq_tsum`: unconditional power-series expansion of `PaperLib.Real.kilbasSaigo`.
- `Complex.summable_norm_kilbasSaigo_pow`, `Complex.summable_norm_kilbasSaigo_term_complex`,
  `Complex.hasSum_kilbasSaigo_complex`, `Complex.analyticOnNhd_kilbasSaigo_complex`,
  `Complex.differentiable_kilbasSaigo_complex`, `Real.summable_norm_kilbasSaigo_pow`:
  absolute convergence and entireness on $\mathbb{C}$ for $\mathrm{Re}(\alpha) > 0$,
  $\mathrm{Re}(\alpha m) > 0$.
- `Real.kilbasSaigoHomKernel`, `Real.kilbasSaigoHomKernel_def`,
  `Real.kilbasSaigoInhomKernel`, `Real.kilbasSaigoInhomKernel_def`,
  `Real.kilbasSaigoCoeff_hom_succ`, `Real.kilbasSaigoCoeff_inhom_succ`,
  `Real.riemannLiouvilleDeriv_kilbasSaigoHomKernel`,
  `Real.tendsto_riemannLiouvilleIntegral_kilbasSaigoHomKernel`,
  `Real.riemannLiouvilleDeriv_kilbasSaigoInhomKernel`,
  `Real.tendsto_riemannLiouvilleIntegral_kilbasSaigoInhomKernel`,
  `Real.differentiableAt_riemannLiouvilleIntegral_kilbasSaigoHomKernel`,
  `Real.differentiableAt_riemannLiouvilleIntegral_kilbasSaigoInhomKernel`: exact
  fractional-derivative identities and initial boundary limits on $(0, \infty)$.

## References

* Ravshan Ashurov, Yusuf Fayziev, Muattar Khudoykulova, *Forward and Inverse Problems for
  Subdiffusion Equation with Time-Dependent Coefficients*, arXiv:2304.00998 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Real Topology

namespace Complex

open PaperLib.Complex

/-! ### Reduction at $m = 1$ for Complex Parameters -/

/-- When $m = 1$ and none of $\alpha(j + l) + 1$ ($j \in \mathbb{N}$) is a nonpositive integer,
the Kilbas–Saigo coefficient telescopes to $\Gamma(\alpha l + 1) / \Gamma(\alpha(k + l) + 1)$. -/
theorem kilbasSaigoCoeff_one {α l : ℂ}
    (hnp : ∀ j : ℕ, ∀ n : ℕ, α * ((j : ℂ) + l) + 1 ≠ -(n : ℂ)) (k : ℕ) :
    kilbasSaigoCoeff α 1 l k =
      Complex.Gamma (α * l + 1) / Complex.Gamma (α * ((k : ℂ) + l) + 1) := by
  induction k with
  | zero =>
    have h0 : Complex.Gamma (α * l + 1) ≠ 0 := by
      simpa using Complex.Gamma_ne_zero (hnp 0)
    simp [kilbasSaigoCoeff_zero, div_self h0]
  | succ k ih =>
    have hk : Complex.Gamma (α * ((k : ℂ) + l) + 1) ≠ 0 := Complex.Gamma_ne_zero (hnp k)
    rw [kilbasSaigoCoeff_succ, ih, mul_one,
      show α * ((k : ℂ) + l + 1) + 1 = α * (((k + 1 : ℕ) : ℂ) + l) + 1 by push_cast; ring,
      div_mul_div_cancel₀ hk]

/-- Reduction at $m = 1$: $E_{\alpha, 1, l}(z) = \Gamma(\alpha l + 1) E_{\alpha, \alpha l + 1}(z)$
whenever $\alpha(j + l) + 1 \notin \mathbb{Z}_{\le 0}$ for all $j \in \mathbb{N}$. -/
theorem kilbasSaigo_one {α l : ℂ}
    (hnp : ∀ j : ℕ, ∀ n : ℕ, α * ((j : ℂ) + l) + 1 ≠ -(n : ℂ)) (z : ℂ) :
    kilbasSaigo α 1 l z = Complex.Gamma (α * l + 1) * mittagLeffler α (α * l + 1) z := by
  rw [kilbasSaigo_def, mittagLeffler_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [kilbasSaigoCoeff_one hnp k,
    show α * ((k : ℂ) + l) + 1 = α * (k : ℂ) + (α * l + 1) by ring]
  ring

end Complex

namespace Real

open PaperLib.Real

/-! ### Power-Series Expansion and Reduction at $m = 1$ for Real Parameters -/

/-- Unconditional series expansion of `PaperLib.Real.kilbasSaigo` for arbitrary real parameters. -/
theorem kilbasSaigo_eq_tsum (α m l x : ℝ) :
    kilbasSaigo α m l x = ∑' k : ℕ, kilbasSaigoCoeff α m l k * x ^ k := by
  rw [kilbasSaigo_def, PaperLib.Complex.kilbasSaigo_def]
  have hcast :
      (fun k : ℕ ↦ PaperLib.Complex.kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) k * (x : ℂ) ^ k) =
        fun k : ℕ ↦ ((kilbasSaigoCoeff α m l k * x ^ k : ℝ) : ℂ) := by
    ext k
    rw [Complex.ofReal_mul, PaperLib.Complex.ofReal_kilbasSaigoCoeff, Complex.ofReal_pow]
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Telescoping reduction at $m = 1$ for real coefficients when $\alpha > 0$ and
$\alpha l + 1 > 0$. -/
theorem kilbasSaigoCoeff_one {α l : ℝ} (hα : 0 < α) (hl : 0 < α * l + 1) (k : ℕ) :
    kilbasSaigoCoeff α 1 l k =
      Real.Gamma (α * l + 1) / Real.Gamma (α * ((k : ℝ) + l) + 1) := by
  induction k with
  | zero =>
    have h0 : Real.Gamma (α * l + 1) ≠ 0 := (Real.Gamma_pos_of_pos hl).ne'
    simp [kilbasSaigoCoeff_zero, div_self h0]
  | succ k ih =>
    have hk_pos : 0 < α * ((k : ℝ) + l) + 1 := by
      have : 0 ≤ α * (k : ℝ) := by positivity
      linarith
    have hk : Real.Gamma (α * ((k : ℝ) + l) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    rw [kilbasSaigoCoeff_succ, ih, mul_one,
      show α * ((k : ℝ) + l + 1) + 1 = α * (((k + 1 : ℕ) : ℝ) + l) + 1 by push_cast; ring,
      div_mul_div_cancel₀ hk]

/-- Real reduction at $m = 1$:
$E_{\alpha, 1, l}(x) = \Gamma(\alpha l + 1) E_{\alpha, \alpha l + 1}(x)$
for $\alpha > 0$ and $\alpha l + 1 > 0$. -/
theorem kilbasSaigo_one {α l : ℝ} (hα : 0 < α) (hl : 0 < α * l + 1) (x : ℝ) :
    kilbasSaigo α 1 l x = Real.Gamma (α * l + 1) * mittagLeffler α (α * l + 1) x := by
  apply Complex.ofReal_injective
  rw [PaperLib.Complex.ofReal_kilbasSaigo, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    Complex.ofReal_mittagLeffler, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one]
  refine Complex.kilbasSaigo_one (fun j n h ↦ ?_) (x : ℂ)
  have hre : ((α : ℂ) * ((j : ℂ) + (l : ℂ)) + 1).re = (-((n : ℕ) : ℂ)).re :=
    congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, sub_zero, Complex.one_re, Complex.neg_re] at hre
  have hj : 0 ≤ α * (j : ℝ) := by positivity
  linarith

end Real

namespace Complex

open PaperLib.Complex

private lemma abs_arg_le_pi_div_two_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    |s.arg| ≤ π - π / 2 := by
  have h1 : |s.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hs.le
  linarith

private lemma abs_arg_sub_arg_le_of_re_pos {s α : ℂ} (hs : 0 < s.re) (hsa : 0 < (s + α).re)
    (hnorm : 2 * ‖α‖ ≤ ‖s‖) :
    |(s + α).arg - s.arg| ≤ π * (‖α‖ / ‖s‖) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hsa0 : s + α ≠ 0 := fun h ↦ by simp [h] at hsa
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have harg_s : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have harg_sa : |(s + α).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsa)
  let w : ℂ := (s + α) / s
  have hw_eq : w = 1 + α / s := by simp [w, add_div, div_self hs0]
  have hw_norm_sub : ‖w - 1‖ = ‖α‖ / ‖s‖ := by
    rw [hw_eq, add_sub_cancel_left, norm_div]
  have hw_re : 1 / 2 ≤ w.re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (w - 1))).1
    have hsub : (w - 1).re = w.re - 1 := by simp
    rw [hw_norm_sub] at h1
    have hratio : ‖α‖ / ‖s‖ ≤ 1 / 2 := by rw [div_le_iff₀ hsn]; linarith
    linarith
  have hw_pos : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hwn : 1 / 2 ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
  have hne_pi : s.arg ≠ π := by
    intro hpi
    rw [hpi, abs_of_pos Real.pi_pos] at harg_s
    linarith [Real.pi_pos]
  have harg_w : w.arg = (s + α).arg - s.arg := by
    rw [show w = (s + α) * s⁻¹ from div_eq_mul_inv _ _,
      Complex.arg_mul hsa0 (inv_ne_zero hs0), Complex.arg_inv, ite_eq_right hne_pi]
    · ring
    · rw [Complex.arg_inv, ite_eq_right hne_pi]
      have h1 := (abs_lt.mp harg_sa).1
      have h2 := (abs_lt.mp harg_sa).2
      have h3 := (abs_lt.mp harg_s).1
      have h4 := (abs_lt.mp harg_s).2
      exact ⟨by linarith, by linarith⟩
  have hsin : |Real.sin w.arg| ≤ 2 * (‖α‖ / ‖s‖) := by
    rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hw0)]
    have him : |w.im| ≤ ‖w - 1‖ := by
      have : w.im = (w - 1).im := by simp
      rw [this]; exact Complex.abs_im_le_norm (w - 1)
    rw [hw_norm_sub] at him
    calc |w.im| / ‖w‖ ≤ (‖α‖ / ‖s‖) / (1 / 2) :=
          div_le_div₀ (by positivity) him (by positivity) hwn
      _ = 2 * (‖α‖ / ‖s‖) := by ring
  have hsin_abs : Real.sin |w.arg| ≤ 2 * (‖α‖ / ‖s‖) := by
    rcases lt_or_ge w.arg 0 with h0 | h0
    · rw [abs_of_neg h0, Real.sin_neg]
      rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le
        (by linarith [(abs_le.mp (Complex.abs_arg_le_pi w)).1]))] at hsin
      exact hsin
    · rw [abs_of_nonneg h0]
      exact (le_abs_self _).trans hsin
  have hw_arg_half : |w.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le
  have hmul_sin := Real.mul_le_sin (abs_nonneg w.arg) hw_arg_half
  have hfin : |w.arg| ≤ π * (‖α‖ / ‖s‖) := by
    have h1 : 2 / π * |w.arg| ≤ 2 * (‖α‖ / ‖s‖) := hmul_sin.trans hsin_abs
    have hpi : 0 < π := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h1
    linarith
  rw [harg_w] at hfin
  exact hfin

private lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have hexp : Real.exp (-(2 * x)) ≤ 1 - x := by
    have hle := Real.add_one_le_exp (2 * x)
    rw [Real.exp_neg]
    calc (Real.exp (2 * x))⁻¹ ≤ (2 * x + 1)⁻¹ := inv_anti₀ (by positivity) hle
      _ ≤ 1 - x := (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by nlinarith)
  exact (Real.le_log_iff_exp_le h1).mpr hexp

private lemma tendsto_norm_gamma_ratio_zero {α m l : ℂ} (hα : 0 < α.re) (hαm : 0 < (α * m).re) :
    Tendsto (fun j : ℕ ↦
      ‖Complex.Gamma (α * ((j : ℂ) * m + l) + 1) /
        Complex.Gamma (α * ((j : ℂ) * m + l + 1) + 1)‖) atTop (𝓝 0) := by
  let s : ℕ → ℂ := fun j ↦ α * ((j : ℂ) * m + l) + 1
  have hs_re : Tendsto (fun j : ℕ ↦ (s j).re) atTop atTop := by
    have heq : (fun j : ℕ ↦ (s j).re) =
        fun j : ℕ ↦ (α * m).re * (j : ℝ) + (α * l + 1).re := by
      ext j
      have : s j = (α * m) * (j : ℂ) + (α * l + 1) := by dsimp [s]; ring
      rw [this]; simp [Complex.mul_re]
    rw [heq]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop' hαm).atTop_add tendsto_const_nhds
  have hs_norm : Tendsto (fun j : ℕ ↦ ‖s j‖) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Complex.re_le_norm (s j)) hs_re
  have hs_log : Tendsto (fun j : ℕ ↦ Real.log ‖s j‖) atTop atTop :=
    Real.tendsto_log_atTop.comp hs_norm
  let C : ℝ := 2 * ‖α‖ + 3 * π * ‖α‖ + 2 * |α.re| + 6
  have hlog_bound : ∀ᶠ j : ℕ in atTop,
      Real.log ‖Complex.Gamma (s j)‖ - Real.log ‖Complex.Gamma (s j + α)‖ ≤
        -(α.re * Real.log ‖s j‖) + C := by
    filter_upwards [hs_re.eventually_ge_atTop 1,
      hs_norm.eventually_ge_atTop (max 2 (2 * ‖α‖))] with j hj_re hj_norm
    have hj_n2 : 2 ≤ ‖s j‖ := (le_max_left _ _).trans hj_norm
    have hj_na : 2 * ‖α‖ ≤ ‖s j‖ := (le_max_right _ _).trans hj_norm
    have hsa_re : 1 ≤ (s j + α).re := by simp; linarith
    have hsn1 : 1 ≤ ‖s j‖ := by linarith
    have hsan1 : 1 ≤ ‖s j + α‖ := hsa_re.trans (Complex.re_le_norm _)
    have hsn_sub : ‖s j‖ * (1 - ‖α‖ / ‖s j‖) ≤ ‖s j + α‖ := by
      have htri := norm_sub_norm_le (s j) (-α)
      simp only [sub_neg_eq_add, norm_neg] at htri
      have heq : ‖s j‖ * (1 - ‖α‖ / ‖s j‖) = ‖s j‖ - ‖α‖ := by
        field_simp [(by positivity : ‖s j‖ ≠ 0)]
      linarith
    have hratio_le : ‖α‖ / ‖s j‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1sub_pos : 0 < 1 - ‖α‖ / ‖s j‖ := by linarith
    have hlog_sa : Real.log ‖s j‖ - 2 * (‖α‖ / ‖s j‖) ≤ Real.log ‖s j + α‖ := by
      have h1 := Real.log_le_log (by positivity) hsn_sub
      rw [Real.log_mul (by positivity) h1sub_pos.ne'] at h1
      have h2 := log_one_sub_ge_neg_two_mul (by positivity) hratio_le
      linarith
    have hsin : 12 * Real.sin (π / 2 / 2) ^ 2 = 6 := by
      rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hs0 : s j ≠ 0 := fun h ↦ by simp [h] at hj_re; linarith
    have hsa0 : s j + α ≠ 0 := fun h ↦ by simp [h] at hsa_re; linarith
    have hst1 := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := s j) (δ := π / 2)
      Real.pi_div_two_pos (abs_arg_le_pi_div_two_of_re_pos (by linarith)) hs0).le
    have hst2 := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := s j + α) (δ := π / 2)
      Real.pi_div_two_pos (abs_arg_le_pi_div_two_of_re_pos (by linarith)) hsa0).le
    rw [hsin] at hst1 hst2
    have hup1 : Real.log ‖Complex.Gamma (s j)‖ ≤
        ((s j).re - 1 / 2) * Real.log ‖s j‖ - (s j).im * (s j).arg - (s j).re +
          Real.log (2 * π) / 2 + 2 := by
      have : 1 / (6 * ‖s j‖) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [(abs_le.mp hst1).2]
    have hlo2 : ((s j + α).re - 1 / 2) * Real.log ‖s j + α‖ - (s j + α).im * (s j + α).arg -
        (s j + α).re + Real.log (2 * π) / 2 - 2 ≤ Real.log ‖Complex.Gamma (s j + α)‖ := by
      have : 1 / (6 * ‖s j + α‖) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [(abs_le.mp hst2).1]
    have harg_diff := abs_arg_sub_arg_le_of_re_pos (by linarith) (by linarith) hj_na
    have him_diff : (s j + α).im * (s j + α).arg - (s j).im * (s j).arg ≤ 3 * π * ‖α‖ := by
      have hsplit : (s j + α).im * (s j + α).arg - (s j).im * (s j).arg =
          (s j).im * ((s j + α).arg - (s j).arg) + α.im * (s j + α).arg := by simp; ring
      rw [hsplit]
      have h1 : (s j).im * ((s j + α).arg - (s j).arg) ≤ π * ‖α‖ := by
        calc (s j).im * ((s j + α).arg - (s j).arg)
            ≤ |(s j).im| * |(s j + α).arg - (s j).arg| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ ‖s j‖ * (π * (‖α‖ / ‖s j‖)) :=
              mul_le_mul (Complex.abs_im_le_norm _) harg_diff (abs_nonneg _) (norm_nonneg _)
          _ = π * ‖α‖ := by field_simp [(by positivity : ‖s j‖ ≠ 0)]
      have h2 : α.im * (s j + α).arg ≤ π * ‖α‖ := by
        calc α.im * (s j + α).arg ≤ |α.im| * |(s j + α).arg| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ ‖α‖ * π := mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_arg_le_pi _)
              (abs_nonneg _) (norm_nonneg _)
          _ = π * ‖α‖ := mul_comm _ _
      have hpi_a : 0 ≤ π * ‖α‖ := by positivity
      linarith
    have hre_eq : (s j + α).re - 1 / 2 = (s j).re + α.re - 1 / 2 := by simp
    have hlog_term : ((s j).re + α.re - 1 / 2) * (Real.log ‖s j‖ - 2 * (‖α‖ / ‖s j‖)) ≤
        ((s j + α).re - 1 / 2) * Real.log ‖s j + α‖ := by
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_left hlog_sa (by linarith)
    have hre_diff : (s j + α).re - (s j).re = α.re := by simp
    have hrem_bound : ((s j).re + α.re - 1 / 2) * (2 * (‖α‖ / ‖s j‖)) ≤ 2 * ‖α‖ + |α.re| := by
      have h1 : (s j).re + α.re - 1 / 2 ≤ ‖s j‖ + |α.re| := by
        linarith [Complex.re_le_norm (s j), le_abs_self α.re]
      have h2 : 2 * (‖α‖ / ‖s j‖) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]; exact hj_na
      have heq : ‖s j‖ * (2 * (‖α‖ / ‖s j‖)) = 2 * ‖α‖ := by
        field_simp [(by positivity : ‖s j‖ ≠ 0)]
      calc ((s j).re + α.re - 1 / 2) * (2 * (‖α‖ / ‖s j‖))
          ≤ (‖s j‖ + |α.re|) * (2 * (‖α‖ / ‖s j‖)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ‖s j‖ * (2 * (‖α‖ / ‖s j‖)) + |α.re| * (2 * (‖α‖ / ‖s j‖)) := add_mul _ _ _
        _ ≤ 2 * ‖α‖ + |α.re| * 1 := by rw [heq]; gcongr
        _ = 2 * ‖α‖ + |α.re| := by ring
    have ha_re_le : α.re ≤ |α.re| := le_abs_self α.re
    dsimp [C]
    have hcomb : Real.log ‖Complex.Gamma (s j)‖ - Real.log ‖Complex.Gamma (s j + α)‖ ≤
        ((s j).re - 1 / 2) * Real.log ‖s j‖ -
        ((s j).re + α.re - 1 / 2) * (Real.log ‖s j‖ - 2 * (‖α‖ / ‖s j‖)) +
        ((s j + α).im * (s j + α).arg - (s j).im * (s j).arg) +
        ((s j + α).re - (s j).re) + 4 := by
      linarith [hup1, hlo2, hlog_term]
    have halg : ((s j).re - 1 / 2) * Real.log ‖s j‖ -
        ((s j).re + α.re - 1 / 2) * (Real.log ‖s j‖ - 2 * (‖α‖ / ‖s j‖)) =
        -(α.re * Real.log ‖s j‖) + ((s j).re + α.re - 1 / 2) * (2 * (‖α‖ / ‖s j‖)) := by ring
    rw [halg, hre_diff] at hcomb
    linarith [hcomb, him_diff, hrem_bound, ha_re_le]
  have hlim_neg : Tendsto (fun j : ℕ ↦ -(α.re * Real.log ‖s j‖) + C) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (hs_log.const_mul_atTop hα)).atBot_add tendsto_const_nhds
  have hlim_exp : Tendsto (fun j : ℕ ↦ Real.exp (-(α.re * Real.log ‖s j‖) + C)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlim_neg
  refine squeeze_zero_norm' ?_ hlim_exp
  filter_upwards [hs_re.eventually_ge_atTop 1, hlog_bound] with j hj_re hlb
  have hsa_re : 1 ≤ (s j + α).re := by simp; linarith
  have hGs : 0 < ‖Complex.Gamma (s j)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hGsa : 0 < ‖Complex.Gamma (s j + α)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have harg_eq : α * ((j : ℂ) * m + l + 1) + 1 = s j + α := by dsimp [s]; ring
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, harg_eq,
    ← Real.exp_log (div_pos hGs hGsa), Real.log_div hGs.ne' hGsa.ne']
  exact Real.exp_le_exp.mpr hlb

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\alpha m) > 0$, and $R \ge 0$, the majorant series
$\sum_{k=0}^\infty \|c_k(\alpha, m, l)\| R^k$ is summable. -/
theorem summable_norm_kilbasSaigo_pow {α m l : ℂ} (hα : 0 < α.re) (hαm : 0 < (α * m).re)
    {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ ‖kilbasSaigoCoeff α m l k‖ * R ^ k := by
  by_cases hR0 : R = 0
  · subst hR0
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [zero_pow (Finset.notMem_singleton.mp hk)]
  have hlim : Tendsto (fun j : ℕ ↦
      ‖Complex.Gamma (α * ((j : ℂ) * m + l) + 1) /
        Complex.Gamma (α * ((j : ℂ) * m + l + 1) + 1)‖ * R) atTop (𝓝 0) := by
    simpa using (tendsto_norm_gamma_ratio_zero (l := l) hα hαm).mul_const R
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hstep : ∀ d : ℕ, ‖kilbasSaigoCoeff α m l (N + d)‖ * R ^ (N + d) ≤
      (‖kilbasSaigoCoeff α m l N‖ * R ^ N) * (1 / 2 : ℝ) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, kilbasSaigoCoeff_succ, norm_mul, pow_succ, pow_succ]
      have hr := (hN (N + d) (Nat.le_add_right N d)).le
      calc ‖kilbasSaigoCoeff α m l (N + d)‖ *
              ‖Complex.Gamma (α * (((N + d : ℕ) : ℂ) * m + l) + 1) /
                Complex.Gamma (α * (((N + d : ℕ) : ℂ) * m + l + 1) + 1)‖ *
              (R ^ (N + d) * R)
          = (‖kilbasSaigoCoeff α m l (N + d)‖ * R ^ (N + d)) *
              (‖Complex.Gamma (α * (((N + d : ℕ) : ℂ) * m + l) + 1) /
                Complex.Gamma (α * (((N + d : ℕ) : ℂ) * m + l + 1) + 1)‖ * R) := by ring
        _ ≤ ((‖kilbasSaigoCoeff α m l N‖ * R ^ N) * (1 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) :=
            mul_le_mul ih hr (by positivity) (by positivity)
        _ = (‖kilbasSaigoCoeff α m l N‖ * R ^ N) * ((1 / 2 : ℝ) ^ d * (1 / 2 : ℝ)) := by ring
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ ?_)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      (‖kilbasSaigoCoeff α m l N‖ * R ^ N))
  rw [Nat.add_comm]
  exact hstep d

/-- When $\mathrm{Re}(\alpha) > 0$ and $\mathrm{Re}(\alpha m) > 0$, the Kilbas–Saigo series
term is norm-summable at every $z \in \mathbb{C}$. -/
theorem summable_norm_kilbasSaigo_term_complex {α m l : ℂ} (hα : 0 < α.re) (hαm : 0 < (α * m).re)
    (z : ℂ) :
    Summable fun k : ℕ ↦ ‖kilbasSaigoCoeff α m l k * z ^ k‖ := by
  simpa only [norm_mul, norm_pow] using
    summable_norm_kilbasSaigo_pow (l := l) hα hαm (norm_nonneg z)

/-- When $\mathrm{Re}(\alpha) > 0$ and $\mathrm{Re}(\alpha m) > 0$, the Kilbas–Saigo power series
sums to `PaperLib.Complex.kilbasSaigo α m l z`. -/
theorem hasSum_kilbasSaigo_complex {α m l : ℂ} (hα : 0 < α.re) (hαm : 0 < (α * m).re) (z : ℂ) :
    HasSum (fun k : ℕ ↦ kilbasSaigoCoeff α m l k * z ^ k) (kilbasSaigo α m l z) :=
  (summable_norm_kilbasSaigo_term_complex (l := l) hα hαm z).of_norm.hasSum

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\alpha m) > 0$, and arbitrary $l \in \mathbb{C}$
(relying on Mathlib's totalized convention `Complex.Gamma (-n) = 0` at nonpositive integers),
`PaperLib.Complex.kilbasSaigo α m l` is entire analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_kilbasSaigo_complex {α m l : ℂ} (hα : 0 < α.re) (hαm : 0 < (α * m).re) :
    AnalyticOnNhd ℂ (kilbasSaigo α m l) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦ kilbasSaigoCoeff α m l k
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_kilbasSaigo_term_complex (l := l) hα hαm
      (Complex.ofReal r.val)).congr fun k ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.val_nonneg]
    rfl
  have hp : HasFPowerSeriesOnBall (kilbasSaigo α m l) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0
    refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum, kilbasSaigo_def]
    congr 1
    ext k
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\alpha m) > 0$, and arbitrary $l \in \mathbb{C}$
(relying on Mathlib's totalized convention `Complex.Gamma (-n) = 0` at nonpositive integers),
`PaperLib.Complex.kilbasSaigo α m l` is entire on $\mathbb{C}$. -/
theorem differentiable_kilbasSaigo_complex {α m l : ℂ} (hα : 0 < α.re) (hαm : 0 < (α * m).re) :
    Differentiable ℂ (kilbasSaigo α m l) :=
  fun z ↦ (analyticOnNhd_kilbasSaigo_complex hα hαm z (mem_univ z)).differentiableAt

end Complex

namespace Real

open PaperLib.Real

/-! ### Real Absolute Convergence -/

/-- For $\alpha > 0$, $m > 0$, and $R \ge 0$, $\sum_{k=0}^\infty |c_k(\alpha, m, l)| R^k$ is
summable. -/
theorem summable_norm_kilbasSaigo_pow {α m l : ℝ} (hα : 0 < α) (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ ‖kilbasSaigoCoeff α m l k‖ * R ^ k := by
  have hα' : 0 < (α : ℂ).re := hα
  have hαm' : 0 < ((α : ℂ) * (m : ℂ)).re := by simp [mul_pos hα hm]
  refine (Complex.summable_norm_kilbasSaigo_pow (l := (l : ℂ)) hα' hαm' hR).congr fun k ↦ ?_
  rw [← PaperLib.Complex.ofReal_kilbasSaigoCoeff, Complex.norm_real]

/-! ### Fractional ODE Kernels, Derivative Identities, and Initial Limits -/

/-- Homogeneous Kilbas–Saigo kernel
$\Phi_{\alpha,\beta,\lambda}(t) = \frac{t^{\alpha - 1}}{\Gamma(\alpha)}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta - 1}{\alpha}}(-\lambda t^{\alpha + \beta})$
for $\partial_t^\alpha y(t) + \lambda t^\beta y(t) = 0$ with $I_{0^+}^{1-\alpha} y(0^+) = 1$. -/
@[expose] noncomputable def kilbasSaigoHomKernel (α β lam t : ℝ) : ℝ :=
  (t ^ (α - 1) / Real.Gamma α) *
    kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * t ^ (α + β))

/-- Definitional unfolding of `Real.kilbasSaigoHomKernel`. -/
@[grind =] theorem kilbasSaigoHomKernel_def (α β lam t : ℝ) :
    kilbasSaigoHomKernel α β lam t =
      (t ^ (α - 1) / Real.Gamma α) *
        kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * t ^ (α + β)) := rfl

/-- Inhomogeneous Kilbas–Saigo kernel
$\Psi_{\alpha,\beta,\mu,\lambda}(t) = \frac{\Gamma(\mu + 1)}{\Gamma(\mu + \alpha + 1)}
t^{\alpha + \mu} E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta + \mu}{\alpha}}
(-\lambda t^{\alpha + \beta})$
for $\partial_t^\alpha y(t) + \lambda t^\beta y(t) = t^\mu$ with $I_{0^+}^{1-\alpha} y(0^+) = 0$. -/
@[expose] noncomputable def kilbasSaigoInhomKernel (α β mu lam t : ℝ) : ℝ :=
  (Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)) * t ^ (α + mu) *
    kilbasSaigo α (1 + β / α) (1 + (β + mu) / α) (-lam * t ^ (α + β))

/-- Definitional unfolding of `Real.kilbasSaigoInhomKernel`. -/
@[grind =] theorem kilbasSaigoInhomKernel_def (α β mu lam t : ℝ) :
    kilbasSaigoInhomKernel α β mu lam t =
      (Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)) * t ^ (α + mu) *
        kilbasSaigo α (1 + β / α) (1 + (β + mu) / α) (-lam * t ^ (α + β)) := rfl

/-- Step ratio of the homogeneous Kilbas–Saigo coefficients: for $\alpha \ne 0$,
$c_{k+1}(\alpha, 1 + \beta/\alpha, 1 + (\beta - 1)/\alpha) =
\frac{\Gamma((k+1)(\alpha + \beta))}{\Gamma((k+1)(\alpha + \beta) + \alpha)}
c_k(\alpha, 1 + \beta/\alpha, 1 + (\beta - 1)/\alpha)$. -/
theorem kilbasSaigoCoeff_hom_succ {α β : ℝ} (hα : α ≠ 0) (k : ℕ) :
    kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) (k + 1) =
      (Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β)) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β) + α)) *
        kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k := by
  rw [kilbasSaigoCoeff_succ, mul_comm (kilbasSaigoCoeff _ _ _ k)]
  congr 2
  · simp only [Nat.cast_add, Nat.cast_one]; field_simp [hα]; congr 1; ring
  · simp only [Nat.cast_add, Nat.cast_one]; field_simp [hα]; congr 1; ring

/-- Step ratio of the inhomogeneous Kilbas–Saigo coefficients: for $\alpha \ne 0$,
$c_{k+1}(\alpha, 1 + \beta/\alpha, 1 + (\beta + \mu)/\alpha) =
\frac{\Gamma((k+1)(\alpha + \beta) + \mu + 1)}{\Gamma((k+1)(\alpha + \beta) + \mu + \alpha + 1)}
c_k(\alpha, 1 + \beta/\alpha, 1 + (\beta + \mu)/\alpha)$. -/
theorem kilbasSaigoCoeff_inhom_succ {α β mu : ℝ} (hα : α ≠ 0) (k : ℕ) :
    kilbasSaigoCoeff α (1 + β / α) (1 + (β + mu) / α) (k + 1) =
      (Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β) + mu + α + 1)) *
        kilbasSaigoCoeff α (1 + β / α) (1 + (β + mu) / α) k := by
  rw [kilbasSaigoCoeff_succ, mul_comm (kilbasSaigoCoeff _ _ _ k)]
  congr 2
  · simp only [Nat.cast_add, Nat.cast_one]; field_simp [hα]; congr 1; ring
  · simp only [Nat.cast_add, Nat.cast_one]; field_simp [hα]; congr 1; ring

private lemma gamma_div_gamma_add_le_of_one_lt {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y < 1)
    (hxy : 1 < x + y) :
    Real.Gamma x / Real.Gamma (x + y) ≤ (x + y - 1) ^ (-y) := by
  have h1 : 0 < x + y - 1 := by linarith
  have h2 : 0 < x + y := by linarith
  have hconv := Real.convexOn_log_Gamma
  have ha : 0 ≤ y := hy0.le
  have hb : 0 ≤ 1 - y := by linarith
  have hab : y + (1 - y) = 1 := by ring
  have hcomb : y * (x + y - 1) + (1 - y) * (x + y) = x := by ring
  have hineq := hconv.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
  have hG1 : Real.Gamma (x + y) = (x + y - 1) * Real.Gamma (x + y - 1) := by
    conv_lhs => rw [show x + y = (x + y - 1) + 1 by ring]
    exact Real.Gamma_add_one h1.ne'
  have hlog : Real.log (Real.Gamma x) ≤
      Real.log (Real.Gamma (x + y)) + (-y) * Real.log (x + y - 1) := by
    rw [hG1, Real.log_mul h1.ne' (Real.Gamma_pos_of_pos h1).ne'] at hineq ⊢
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Real.Gamma_pos_of_pos hx), Real.exp_add,
    Real.exp_log (Real.Gamma_pos_of_pos h2), mul_comm (-y), ← Real.rpow_def_of_pos h1] at hexp
  exact (div_le_iff₀ (Real.Gamma_pos_of_pos h2)).mpr
    (by linarith [mul_comm (Real.Gamma (x + y)) ((x + y - 1) ^ (-y))])

private lemma summable_gamma_ratio_mul {d : ℕ → ℝ}
    (hd : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖d k‖ * R ^ k)
    {α γ ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) :
    ∀ R ≥ 0, Summable fun k : ℕ ↦
      ‖d k * (Real.Gamma ((k : ℝ) * ρ + γ + 1) /
        Real.Gamma ((k : ℝ) * ρ + γ + 2 - α))‖ * R ^ k := by
  intro R hR
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 - (γ + 1 - α)) / ρ)
  have hK_ge : 1 ≤ (K : ℝ) * ρ + γ + 1 - α := by
    have h1 := (div_lt_iff₀ hρ).mp hK
    linarith
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_nat_add_iff K).mpr (hd R hR))
  let k : ℕ := j + K
  have hk_ge : 1 ≤ (k : ℝ) * ρ + γ + 1 - α := by
    have hj : 0 ≤ (j : ℝ) * ρ := by positivity
    have hcast : (k : ℝ) = (j : ℝ) + (K : ℝ) := by simp [k]
    rw [hcast]; linarith
  have hx : 0 < (k : ℝ) * ρ + γ + 1 := by linarith
  have hy0 : 0 < 1 - α := by linarith
  have hy1 : 1 - α < 1 := by linarith
  have hxy : 1 < ((k : ℝ) * ρ + γ + 1) + (1 - α) := by linarith
  have hsum_eq : ((k : ℝ) * ρ + γ + 1) + (1 - α) = (k : ℝ) * ρ + γ + 2 - α := by ring
  have hsub_eq : (k : ℝ) * ρ + γ + 2 - α - 1 = (k : ℝ) * ρ + γ + 1 - α := by ring
  have hbound := gamma_div_gamma_add_le_of_one_lt hx hy0 hy1 hxy
  rw [hsum_eq, hsub_eq] at hbound
  have hG_nn : 0 ≤ Real.Gamma ((k : ℝ) * ρ + γ + 1) / Real.Gamma ((k : ℝ) * ρ + γ + 2 - α) :=
    div_nonneg (Real.Gamma_pos_of_pos hx).le
      (Real.Gamma_pos_of_pos (by linarith : 0 < (k : ℝ) * ρ + γ + 2 - α)).le
  have hrpow_le : ((k : ℝ) * ρ + γ + 1 - α) ^ (-(1 - α)) ≤ 1 := by
    have h1 := Real.rpow_le_rpow_of_nonpos zero_lt_one hk_ge (by linarith : -(1 - α) ≤ 0)
    simpa using h1
  have hratio_le : Real.Gamma ((k : ℝ) * ρ + γ + 1) / Real.Gamma ((k : ℝ) * ρ + γ + 2 - α) ≤ 1 :=
    hbound.trans hrpow_le
  change ‖d k * (Real.Gamma ((k : ℝ) * ρ + γ + 1) /
    Real.Gamma ((k : ℝ) * ρ + γ + 2 - α))‖ * R ^ k ≤ ‖d k‖ * R ^ k
  rw [norm_mul, Real.norm_of_nonneg hG_nn]
  calc ‖d k‖ * (Real.Gamma ((k : ℝ) * ρ + γ + 1) /
          Real.Gamma ((k : ℝ) * ρ + γ + 2 - α)) * R ^ k
      ≤ ‖d k‖ * 1 * R ^ k := by gcongr
    _ = ‖d k‖ * R ^ k := by ring

private lemma integrableOn_rpow_sub_mul_rpow {α γ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : -1 < γ)
    (ht : 0 < t) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Set.Ioo 0 t) := by
  have h1α : 0 < 1 - α := by linarith
  have ht2 : 0 < t / 2 := by linarith
  have h0 : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Set.Ioo 0 (t / 2)) := by
    have hint0 : MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ γ) (Set.Ioo 0 (t / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht2.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hγ)
    refine (hint0.const_mul ((t / 2) ^ (-α) / Real.Gamma (1 - α))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hsub : ContinuousOn (fun s : ℝ ↦ t - s) (Set.Ioo 0 (t / 2)) :=
        continuousOn_const.sub continuousOn_id
      have hpow1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-α)) (Set.Ioo 0 (t / 2)) :=
        hsub.rpow_const fun s hs ↦ Or.inl (by linarith [hs.2])
      have hpow2 : ContinuousOn (fun s : ℝ ↦ s ^ γ) (Set.Ioo 0 (t / 2)) :=
        continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
      exact (hpow1.div_const _).mul hpow2
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : t / 2 ≤ t - s := by linarith [hs.2]
      have hts0 : 0 ≤ t - s := by linarith
      have hs0 : 0 < s := hs.1
      rw [Real.norm_of_nonneg (by positivity)]
      have hrpow : (t - s) ^ (-α) ≤ (t / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos ht2 hts (by linarith)
      gcongr
  have hc : ContinuousOn (fun s : ℝ ↦ s ^ γ) (Set.Icc (t / 2) t) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by linarith [hs.1])
  have h2 : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Set.Ico (t / 2) t) := by
    rw [MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ico.symm]
    have hrl := MeasureTheory.riemannLiouvilleIntegrable_iff.mp
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable h1α hc)
    simpa [smul_eq_mul, show (1 - α) - 1 = -α by ring] using hrl
  have hunion : Set.Ioo 0 t = Set.Ioo 0 (t / 2) ∪ Set.Ico (t / 2) t := by
    ext s; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor
    · intro ⟨h1, h2⟩
      rcases lt_or_ge s (t / 2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]
  exact h0.union h2

private lemma riemannLiouvilleIntegral_rpow_mul_series {d : ℕ → ℝ}
    (hd : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖d k‖ * R ^ k)
    {α γ ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : -1 < γ) (hρ : 0 < ρ)
    (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ s ^ γ * ∑' k, d k * (-lam * s ^ ρ) ^ k) t =
      t ^ (γ + 1 - α) * ∑' k,
        (d k * (Real.Gamma ((k : ℝ) * ρ + γ + 1) /
          Real.Gamma ((k : ℝ) * ρ + γ + 2 - α))) * (-lam * t ^ ρ) ^ k := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hbase : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Set.Ioo 0 t) :=
    integrableOn_rpow_sub_mul_rpow hα0 hα1 hγ ht
  let f : ℕ → ℝ → ℝ := fun k s ↦
    ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (s ^ γ * (d k * (-lam * s ^ ρ) ^ k))
  let g : ℕ → ℝ → ℝ := fun k s ↦
    (‖d k‖ * (|lam| * t ^ ρ) ^ k) * (((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ)
  have hf_meas : ∀ k, MeasureTheory.AEStronglyMeasurable (f k)
      (MeasureTheory.volume.restrict (Set.Ioo 0 t)) := by
    intro k
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hsub : ContinuousOn (fun s : ℝ ↦ t - s) (Set.Ioo 0 t) :=
      continuousOn_const.sub continuousOn_id
    have hpow1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-α)) (Set.Ioo 0 t) :=
      hsub.rpow_const fun s hs ↦ Or.inl (by linarith [hs.2])
    have hpow2 : ContinuousOn (fun s : ℝ ↦ s ^ γ) (Set.Ioo 0 t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
    have hpow3 : ContinuousOn (fun s : ℝ ↦ s ^ ρ) (Set.Ioo 0 t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
    exact (hpow1.div_const _).mul
      (hpow2.mul (continuousOn_const.mul ((continuousOn_const.mul hpow3).pow k)))
  have hfg : ∀ k, ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo 0 t)), ‖f k s‖ ≤ g k s := by
    intro k
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s := hs.1
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_mul, abs_neg,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG1α),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hsp : s ^ ρ ≤ t ^ ρ := Real.rpow_le_rpow hs0.le hs.2.le hρ.le
    calc ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (s ^ γ * (|d k| * (|lam| * s ^ ρ) ^ k))
        ≤ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (s ^ γ * (|d k| * (|lam| * t ^ ρ) ^ k)) := by
          gcongr
      _ = (‖d k‖ * (|lam| * t ^ ρ) ^ k) * (((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) := by
          rw [Real.norm_eq_abs]; ring
  have hg_summ : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo 0 t)),
      Summable fun k ↦ g k s :=
    Eventually.of_forall fun _ ↦ (hd (|lam| * t ^ ρ) (by positivity)).mul_right _
  have hg_tsum_int : MeasureTheory.Integrable (fun s ↦ ∑' k, g k s)
      (MeasureTheory.volume.restrict (Set.Ioo 0 t)) := by
    have heq_g : (fun s ↦ ∑' k, g k s) =
        fun s ↦ (∑' k, ‖d k‖ * (|lam| * t ^ ρ) ^ k) *
          (((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) := by
      ext s; exact tsum_mul_right
    rw [heq_g]
    exact hbase.const_mul _
  have hsum_f : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo 0 t)),
      HasSum (fun k ↦ f k s)
        (((t - s) ^ (-α) / Real.Gamma (1 - α)) * (s ^ γ * ∑' k, d k * (-lam * s ^ ρ) ^ k)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s _
    have hsumm : Summable fun k : ℕ ↦ d k * (-lam * s ^ ρ) ^ k := by
      refine Summable.of_norm ?_
      simpa [norm_mul, norm_pow] using hd ‖-lam * s ^ ρ‖ (norm_nonneg _)
    exact (hsumm.hasSum.mul_left (s ^ γ)).mul_left ((t - s) ^ (-α) / Real.Gamma (1 - α))
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    g hf_meas hfg hg_summ hg_tsum_int hsum_f
  have hterm_eq : ∀ k : ℕ, (∫ s in Set.Ioo 0 t, f k s) =
      t ^ (γ + 1 - α) * ((d k * (Real.Gamma ((k : ℝ) * ρ + γ + 1) /
        Real.Gamma ((k : ℝ) * ρ + γ + 2 - α))) * (-lam * t ^ ρ) ^ k) := by
    intro k
    have hk_exp : -1 < (k : ℝ) * ρ + γ := by
      have : 0 ≤ (k : ℝ) * ρ := by positivity
      linarith
    have hpull : (∫ s in Set.Ioo 0 t, f k s) = (d k * (-lam) ^ k) *
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ s ^ ((k : ℝ) * ρ + γ)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [f]
      rw [show (1 - α) - 1 = -α by ring, smul_eq_mul, mul_pow, ← Real.rpow_natCast (s ^ ρ) k,
        ← Real.rpow_mul hs.1.le, mul_comm ρ (k : ℝ), Real.rpow_add hs.1]
      ring
    rw [hpull]
    have hbeta := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
      (α := 1 - α) (β := (k : ℝ) * ρ + γ) (a := 0) (x := t) h1α hk_exp ht
    simp only [sub_zero] at hbeta
    have hsum1 : (1 - α) + ((k : ℝ) * ρ + γ) + 1 = (k : ℝ) * ρ + γ + 2 - α := by ring
    have hsum2 : (1 - α) + ((k : ℝ) * ρ + γ) = (γ + 1 - α) + (k : ℝ) * ρ := by ring
    rw [hsum1, hsum2, Real.rpow_add ht] at hbeta
    rw [hbeta, mul_pow, ← Real.rpow_natCast (t ^ ρ) k, ← Real.rpow_mul ht.le,
      mul_comm ρ (k : ℝ)]
    ring
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  have hlhs : (∫ s in Set.Ioo 0 t,
      ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • (s ^ γ * ∑' k, d k * (-lam * s ^ ρ) ^ k)) =
      ∫ s in Set.Ioo 0 t,
        ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (s ^ γ * ∑' k, d k * (-lam * s ^ ρ) ^ k) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [show (1 - α) - 1 = -α by ring, smul_eq_mul]
  rw [hlhs, ← hdom.tsum_eq, ← tsum_mul_left]
  exact tsum_congr hterm_eq

private lemma summable_powerSeries_deriv_bound {e : ℕ → ℝ}
    (he : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖e k‖ * R ^ k) {R : ℝ} (hR : 0 < R) :
    Summable fun k : ℕ ↦ ‖e k‖ * (k : ℝ) * R ^ k := by
  have h2 : Summable fun k : ℕ ↦ ‖e k‖ * (2 * R) ^ k := he (2 * R) (by positivity)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h2
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [mul_pow]
  calc ‖e k‖ * (k : ℝ) * R ^ k ≤ ‖e k‖ * (2 : ℝ) ^ k * R ^ k := by gcongr
    _ = ‖e k‖ * ((2 : ℝ) ^ k * R ^ k) := by ring

private lemma summable_powerSeries_shift_deriv {e : ℕ → ℝ}
    (he : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖e k‖ * R ^ k) (z : ℝ) :
    Summable fun k : ℕ ↦ e (k + 1) * ((k + 1 : ℕ) : ℝ) * z ^ k := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have h1 : 1 ≤ R := by linarith [norm_nonneg z]
  refine Summable.of_norm ?_
  have hshift : Summable fun k : ℕ ↦ ‖e (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) := by
    simpa using (summable_nat_add_iff 1).mpr (summable_powerSeries_deriv_bound he hR)
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hshift
  rw [norm_mul, norm_mul, Real.norm_natCast, norm_pow, pow_succ]
  have hzR : ‖z‖ ≤ R := by linarith
  calc ‖e (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k
      ≤ ‖e (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k := by gcongr
    _ = (‖e (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k) * 1 := by ring
    _ ≤ (‖e (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k) * R :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖e (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * (R ^ k * R) := by ring

private lemma hasDerivAt_powerSeries_real {e : ℕ → ℝ}
    (he : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖e k‖ * R ^ k) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ∑' k, e k * z ^ k)
      (∑' k, e (k + 1) * ((k + 1 : ℕ) : ℝ) * x ^ k) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hbound_sum : Summable fun k : ℕ ↦ ‖e k‖ * (k : ℝ) * R ^ k :=
    summable_powerSeries_deriv_bound he hR
  have hnorm_each : ∀ k : ℕ, ∀ z ∈ Metric.ball x 1,
      ‖e k * ((k : ℝ) * z ^ (k - 1))‖ ≤ ‖e k‖ * (k : ℝ) * R ^ k := by
    intro k z hz
    have hz_le : ‖z‖ ≤ R := by
      have hd : dist z x < 1 := Metric.mem_ball.mp hz
      rw [Real.dist_eq] at hd
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub z x]
    rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hpow_le : ‖z‖ ^ (k - 1) ≤ R ^ k :=
        (pow_le_pow_left₀ (norm_nonneg z) hz_le _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg x] : 1 ≤ R) (Nat.sub_le k 1))
      calc ‖e k‖ * ((k : ℝ) * ‖z‖ ^ (k - 1)) ≤ ‖e k‖ * ((k : ℝ) * R ^ k) := by gcongr
        _ = ‖e k‖ * (k : ℝ) * R ^ k := by ring
  have hunif : TendstoUniformlyOn
      (fun n : ℕ ↦ fun z : ℝ ↦ ∑ k ∈ Finset.range n, e k * ((k : ℝ) * z ^ (k - 1)))
      (fun z : ℝ ↦ ∑' k, e k * ((k : ℝ) * z ^ (k - 1))) atTop (Metric.ball x 1) :=
    tendstoUniformlyOn_tsum_nat hbound_sum hnorm_each
  have hderiv_each : ∀ n : ℕ, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range n, e k * y ^ k)
        (∑ k ∈ Finset.range n, e k * ((k : ℝ) * z ^ (k - 1))) z := by
    intro n z _
    have h := HasDerivAt.fun_sum (u := Finset.range n)
      fun k _ ↦ (hasDerivAt_pow k z).const_mul (e k)
    simpa [Finset.sum_apply] using h
  have hpt : ∀ z ∈ Metric.ball x 1,
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, e k * z ^ k) atTop (𝓝 (∑' k, e k * z ^ k)) := by
    intro z _
    have h0 : Summable fun k : ℕ ↦ e k * z ^ k :=
      Summable.of_norm (by simpa [norm_mul, norm_pow] using he ‖z‖ (norm_nonneg z))
    exact h0.hasSum.tendsto_sum_nat
  have hd := hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif
    (Eventually.of_forall hderiv_each) hpt (Metric.mem_ball_self zero_lt_one)
  convert hd using 1
  have hsum0 : Summable fun k : ℕ ↦ e k * ((k : ℝ) * x ^ (k - 1)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hbound_sum
    simpa [Real.norm_eq_abs] using hnorm_each k x (Metric.mem_ball_self zero_lt_one)
  rw [hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  exact tsum_congr fun k ↦ by ring

private lemma hasDerivAt_powerSeries_comp_rpow {e : ℕ → ℝ}
    (he : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖e k‖ * R ^ k) (lam ρ t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∑' k, e k * (-lam * s ^ ρ) ^ k)
      ((∑' k, e (k + 1) * ((k + 1 : ℕ) : ℝ) * (-lam * t ^ ρ) ^ k) *
        (-lam * (ρ * t ^ (ρ - 1)))) t := by
  have hG : HasDerivAt (fun z : ℝ ↦ ∑' k, e k * z ^ k)
      (∑' k, e (k + 1) * ((k + 1 : ℕ) : ℝ) * (-lam * t ^ ρ) ^ k) (-lam * t ^ ρ) :=
    hasDerivAt_powerSeries_real he (-lam * t ^ ρ)
  have harg : HasDerivAt (fun s : ℝ ↦ -lam * s ^ ρ) (-lam * (ρ * t ^ (ρ - 1))) t := by
    simpa using ((hasDerivAt_id' t).rpow_const (p := ρ) (Or.inl ht.ne')).const_mul (-lam)
  exact HasDerivAt.comp (h₂ := fun z : ℝ ↦ ∑' k, e k * z ^ k) t hG harg

private lemma summable_kilbasSaigoHom_coeff {α β : ℝ}
    (hα0 : 0 < α) (hαβ : 0 < α + β) :
    ∀ R ≥ 0, Summable fun k : ℕ ↦
      ‖kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k / Real.Gamma α‖ * R ^ k := by
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]; exact div_pos hαβ hα0
  intro R hR
  simpa [norm_div, div_mul_eq_mul_div] using
    (summable_norm_kilbasSaigo_pow (l := 1 + (β - 1) / α) hα0 hm hR).div_const
      ‖Real.Gamma α‖

private lemma summable_kilbasSaigoInhom_coeff {α β mu : ℝ}
    (hα0 : 0 < α) (hαβ : 0 < α + β) :
    ∀ R ≥ 0, Summable fun k : ℕ ↦
      ‖(Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)) *
        kilbasSaigoCoeff α (1 + β / α) (1 + (β + mu) / α) k‖ * R ^ k := by
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]; exact div_pos hαβ hα0
  intro R hR
  simpa [norm_mul, mul_assoc] using
    (summable_norm_kilbasSaigo_pow (l := 1 + (β + mu) / α) hα0 hm hR).mul_left
      ‖Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)‖

private noncomputable def kilbasSaigoHomIntCoeff (α β : ℝ) (k : ℕ) : ℝ :=
  (kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k / Real.Gamma α) *
    (Real.Gamma ((k : ℝ) * (α + β) + (α - 1) + 1) /
      Real.Gamma ((k : ℝ) * (α + β) + (α - 1) + 2 - α))

private lemma summable_kilbasSaigoHomIntCoeff {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) :
    ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖kilbasSaigoHomIntCoeff α β k‖ * R ^ k :=
  summable_gamma_ratio_mul (summable_kilbasSaigoHom_coeff hα0 hαβ) hα0 hα1 hαβ

private lemma kilbasSaigoHomKernel_eq_tsum (α β lam r : ℝ) :
    kilbasSaigoHomKernel α β lam r =
      r ^ (α - 1) * ∑' k, (kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k / Real.Gamma α) *
        (-lam * r ^ (α + β)) ^ k := by
  calc kilbasSaigoHomKernel α β lam r
      = r ^ (α - 1) * ((∑' k, kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k *
          (-lam * r ^ (α + β)) ^ k) / Real.Gamma α) := by
        simp only [kilbasSaigoHomKernel, kilbasSaigo_eq_tsum]; ring
    _ = r ^ (α - 1) * ∑' k, (kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k / Real.Gamma α) *
          (-lam * r ^ (α + β)) ^ k := by
        rw [← tsum_div_const]; congr 1; exact tsum_congr fun k ↦ by ring

private lemma riemannLiouvilleIntegral_kilbasSaigoHomKernel_eq {α β lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hs : 0 < s) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (kilbasSaigoHomKernel α β lam) s =
      ∑' k, kilbasSaigoHomIntCoeff α β k * (-lam * s ^ (α + β)) ^ k := by
  have hd : ∀ R ≥ 0, Summable fun k : ℕ ↦
      ‖kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k / Real.Gamma α‖ * R ^ k :=
    summable_kilbasSaigoHom_coeff hα0 hαβ
  rw [funext (kilbasSaigoHomKernel_eq_tsum α β lam),
    riemannLiouvilleIntegral_rpow_mul_series hd hα0 hα1 (by linarith) hαβ lam hs,
    show (α - 1) + 1 - α = 0 by ring, Real.rpow_zero, one_mul]
  rfl

private noncomputable def kilbasSaigoInhomIntCoeff (α β mu : ℝ) (k : ℕ) : ℝ :=
  ((Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)) *
    kilbasSaigoCoeff α (1 + β / α) (1 + (β + mu) / α) k) *
    (Real.Gamma ((k : ℝ) * (α + β) + (α + mu) + 1) /
      Real.Gamma ((k : ℝ) * (α + β) + (α + mu) + 2 - α))

private lemma summable_kilbasSaigoInhomIntCoeff {α β mu : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) :
    ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖kilbasSaigoInhomIntCoeff α β mu k‖ * R ^ k :=
  summable_gamma_ratio_mul (summable_kilbasSaigoInhom_coeff hα0 hαβ) hα0 hα1 hαβ

private lemma riemannLiouvilleIntegral_kilbasSaigoInhomKernel_eq {α β mu lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < mu) (hs : 0 < s) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (kilbasSaigoInhomKernel α β mu lam) s =
      s ^ (mu + 1) * ∑' k, kilbasSaigoInhomIntCoeff α β mu k * (-lam * s ^ (α + β)) ^ k := by
  let c0 : ℝ := Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)
  let d : ℕ → ℝ := fun k ↦
    c0 * kilbasSaigoCoeff α (1 + β / α) (1 + (β + mu) / α) k
  have hd : ∀ R ≥ 0, Summable fun k : ℕ ↦ ‖d k‖ * R ^ k :=
    summable_kilbasSaigoInhom_coeff hα0 hαβ
  have hfun : kilbasSaigoInhomKernel α β mu lam =
      fun r ↦ r ^ (α + mu) * ∑' k, d k * (-lam * r ^ (α + β)) ^ k := by
    ext r
    simp only [kilbasSaigoInhomKernel, kilbasSaigo_eq_tsum, d, c0, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [hfun, riemannLiouvilleIntegral_rpow_mul_series hd hα0 hα1 (by linarith) hαβ lam hs,
    show (α + mu) + 1 - α = mu + 1 by ring]
  rfl

/-- Exact Riemann–Liouville fractional derivative of the homogeneous Kilbas–Saigo kernel:
for $0 < \alpha < 1$, $\alpha + \beta > 0$, $\lambda \in \mathbb{R}$, and $t > 0$,
$(D_{0^+}^\alpha \Phi_{\alpha,\beta,\lambda})(t) =
-\lambda t^\beta \Phi_{\alpha,\beta,\lambda}(t)$. -/
theorem riemannLiouvilleDeriv_kilbasSaigoHomKernel {α β lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv α 0 (kilbasSaigoHomKernel α β lam) t =
      -lam * t ^ β * kilbasSaigoHomKernel α β lam t := by
  have he := summable_kilbasSaigoHomIntCoeff hα0 hα1 hαβ
  have hcomp := hasDerivAt_powerSeries_comp_rpow he lam (α + β) t ht
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (kilbasSaigoHomKernel α β lam) =ᶠ[nhds t]
      fun s ↦ ∑' k, kilbasSaigoHomIntCoeff α β k * (-lam * s ^ (α + β)) ^ k := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_kilbasSaigoHomKernel_eq hα0 hα1 hαβ (Set.mem_Ioi.mp hs)
  rw [MeasureTheory.riemannLiouvilleDeriv_def, (hcomp.congr_of_eventuallyEq hev).deriv]
  have hterm_id : ∀ k : ℕ,
      kilbasSaigoHomIntCoeff α β (k + 1) * ((k + 1 : ℕ) : ℝ) * (-lam * t ^ (α + β)) ^ k *
        (-lam * ((α + β) * t ^ (α + β - 1))) =
      -lam * t ^ β * (t ^ (α - 1) *
        ((kilbasSaigoCoeff α (1 + β / α) (1 + (β - 1) / α) k / Real.Gamma α) *
          (-lam * t ^ (α + β)) ^ k)) := by
    intro k
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * (α + β) := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ) * (α + β) + (α - 1) + 1 = ((k + 1 : ℕ) : ℝ) * (α + β) + α := by
      ring
    have h2 : ((k + 1 : ℕ) : ℝ) * (α + β) + (α - 1) + 2 - α =
        ((k + 1 : ℕ) : ℝ) * (α + β) + 1 := by ring
    dsimp only [kilbasSaigoHomIntCoeff]
    rw [h1, h2, kilbasSaigoCoeff_hom_succ hα0.ne' k, Real.Gamma_add_one hk_pos.ne']
    have hG_ne1 : Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β)) ≠ 0 :=
      (Real.Gamma_pos_of_pos hk_pos).ne'
    have hG_ne2 : Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β) + α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have ht_pow : t ^ (α + β - 1) = t ^ β * t ^ (α - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [ht_pow]
    field_simp [hG_ne1, hG_ne2, (Real.Gamma_pos_of_pos hα0).ne']
  rw [← tsum_mul_right]
  simp_rw [hterm_id, tsum_mul_left]
  rw [← kilbasSaigoHomKernel_eq_tsum]

/-- Boundary limit at $t \to 0^+$ of the Riemann–Liouville fractional integral of order $1 - \alpha$
of the homogeneous Kilbas–Saigo kernel:
$\lim_{t \to 0^+} (I_{0^+}^{1 - \alpha} \Phi_{\alpha,\beta,\lambda})(t) = 1$. -/
theorem tendsto_riemannLiouvilleIntegral_kilbasSaigoHomKernel {α β lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) :
    Filter.Tendsto
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (kilbasSaigoHomKernel α β lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have he := summable_kilbasSaigoHomIntCoeff hα0 hα1 hαβ
  let G : ℝ → ℝ := fun z ↦ ∑' k, kilbasSaigoHomIntCoeff α β k * z ^ k
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    exact fun z ↦ (hasDerivAt_powerSeries_real he z).continuousAt
  have hG0 : G 0 = 1 := by
    dsimp only [G]
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
    simp only [pow_zero, mul_one, kilbasSaigoHomIntCoeff, kilbasSaigoCoeff_zero]
    have h1 : ((0 : ℕ) : ℝ) * (α + β) + (α - 1) + 1 = α := by ring
    have h2 : ((0 : ℕ) : ℝ) * (α + β) + (α - 1) + 2 - α = 1 := by ring
    rw [h1, h2, Real.Gamma_one, div_one]
    field_simp [(Real.Gamma_pos_of_pos hα0).ne']
  have hlim : Filter.Tendsto (fun t : ℝ ↦ G (-lam * t ^ (α + β)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    rw [← hG0]
    refine hG_cont.continuousAt.tendsto.comp ?_
    have hrpow : Filter.Tendsto (fun t : ℝ ↦ t ^ (α + β)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (continuousAt_rpow_const 0 (α + β) (Or.inr hαβ.le)).tendsto.mono_left nhdsWithin_le_nhds
        |>.trans (by simp [Real.zero_rpow hαβ.ne'])
    simpa using hrpow.const_mul (-lam)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (riemannLiouvilleIntegral_kilbasSaigoHomKernel_eq hα0 hα1 hαβ ht).symm

/-- Exact Riemann–Liouville fractional derivative of the inhomogeneous Kilbas–Saigo kernel:
for $0 < \alpha < 1$, $\alpha + \beta > 0$, $\mu > -1$, $\lambda \in \mathbb{R}$, and $t > 0$,
$(D_{0^+}^\alpha \Psi_{\alpha,\beta,\mu,\lambda})(t) =
t^\mu - \lambda t^\beta \Psi_{\alpha,\beta,\mu,\lambda}(t)$. -/
theorem riemannLiouvilleDeriv_kilbasSaigoInhomKernel {α β mu lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < mu) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv α 0 (kilbasSaigoInhomKernel α β mu lam) t =
      t ^ mu - lam * t ^ β * kilbasSaigoInhomKernel α β mu lam t := by
  have he := summable_kilbasSaigoInhomIntCoeff (mu := mu) hα0 hα1 hαβ
  let G : ℝ → ℝ := fun z ↦ ∑' k, kilbasSaigoInhomIntCoeff α β mu k * z ^ k
  have hp_deriv : HasDerivAt (fun s : ℝ ↦ s ^ (mu + 1)) ((mu + 1) * t ^ mu) t := by
    simpa [show mu + 1 - 1 = mu by ring] using
      (hasDerivAt_id' t).rpow_const (p := mu + 1) (Or.inl ht.ne')
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (-lam * s ^ (α + β)))
      ((∑' k, kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
        (-lam * t ^ (α + β)) ^ k) * (-lam * ((α + β) * t ^ (α + β - 1)))) t :=
    hasDerivAt_powerSeries_comp_rpow he lam (α + β) t ht
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (kilbasSaigoInhomKernel α β mu lam) =ᶠ[nhds t]
      fun s ↦ s ^ (mu + 1) * G (-lam * s ^ (α + β)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_kilbasSaigoInhomKernel_eq hα0 hα1 hαβ hmu (Set.mem_Ioi.mp hs)
  rw [MeasureTheory.riemannLiouvilleDeriv_def,
    ((hp_deriv.mul hcomp).congr_of_eventuallyEq hev).deriv]
  have hG_split : G (-lam * t ^ (α + β)) =
      kilbasSaigoInhomIntCoeff α β mu 0 +
        ∑' k, kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1) := by
    dsimp only [G]
    have hsum : Summable fun k : ℕ ↦
        kilbasSaigoInhomIntCoeff α β mu k * (-lam * t ^ (α + β)) ^ k := by
      refine Summable.of_norm ?_
      have h0 := he ‖-lam * t ^ (α + β)‖ (norm_nonneg _)
      simpa only [norm_mul, norm_pow] using h0
    simpa using hsum.tsum_eq_zero_add
  have he0_val : (mu + 1) * t ^ mu * kilbasSaigoInhomIntCoeff α β mu 0 = t ^ mu := by
    dsimp only [kilbasSaigoInhomIntCoeff]
    simp only [kilbasSaigoCoeff_zero, mul_one, Nat.cast_zero, zero_mul, zero_add]
    have h1 : α + mu + 1 = mu + α + 1 := by ring
    have h2 : α + mu + 2 - α = (mu + 1) + 1 := by ring
    rw [h1, h2, Real.Gamma_add_one (by linarith : mu + 1 ≠ 0)]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < mu + 1)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < mu + α + 1)).ne']
    exact div_self (by linarith : mu + 1 ≠ 0)
  rw [hG_split, mul_add, he0_val, add_assoc]
  congr 1
  have hshift_sum : (mu + 1) * t ^ mu *
      (∑' k, kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1)) +
      t ^ (mu + 1) * ((∑' k, kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
        (-lam * t ^ (α + β)) ^ k) * (-lam * ((α + β) * t ^ (α + β - 1)))) =
      ∑' k, ((mu + 1) * t ^ mu *
        (kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1)) +
        t ^ (mu + 1) * (kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
          (-lam * t ^ (α + β)) ^ k * (-lam * ((α + β) * t ^ (α + β - 1))))) := by
    have h0_all : Summable fun k : ℕ ↦
        kilbasSaigoInhomIntCoeff α β mu k * (-lam * t ^ (α + β)) ^ k := by
      refine Summable.of_norm ?_
      have h1 := he ‖-lam * t ^ (α + β)‖ (norm_nonneg _)
      simpa only [norm_mul, norm_pow] using h1
    have h0 : Summable fun k : ℕ ↦
        kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr h0_all
    have hs1 : Summable fun k : ℕ ↦
        (mu + 1) * t ^ mu *
          (kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1)) :=
      h0.mul_left ((mu + 1) * t ^ mu)
    have hs2 : Summable fun k : ℕ ↦
        t ^ (mu + 1) * (kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
          (-lam * t ^ (α + β)) ^ k * (-lam * ((α + β) * t ^ (α + β - 1)))) :=
      ((summable_powerSeries_shift_deriv he (-lam * t ^ (α + β))).mul_right
        (-lam * ((α + β) * t ^ (α + β - 1)))).mul_left (t ^ (mu + 1))
    rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left, ← hs1.tsum_add hs2]
  rw [hshift_sum]
  have hterm_id : ∀ k : ℕ,
      (mu + 1) * t ^ mu *
        (kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1)) +
        t ^ (mu + 1) * (kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
          (-lam * t ^ (α + β)) ^ k * (-lam * ((α + β) * t ^ (α + β - 1)))) =
      -lam * t ^ β * (t ^ (α + mu) *
        (((Real.Gamma (mu + 1) / Real.Gamma (mu + α + 1)) *
          kilbasSaigoCoeff α (1 + β / α) (1 + (β + mu) / α) k) *
          (-lam * t ^ (α + β)) ^ k)) := by
    intro k
    have hpow1 : t ^ (mu + 1) * t ^ (α + β - 1) = t ^ mu * t ^ (α + β) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hpow2 : t ^ mu * t ^ (α + β) = t ^ β * t ^ (α + mu) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hcomb :
        (mu + 1) * t ^ mu *
          (kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam * t ^ (α + β)) ^ (k + 1)) +
          t ^ (mu + 1) * (kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
            (-lam * t ^ (α + β)) ^ k * (-lam * ((α + β) * t ^ (α + β - 1)))) =
        kilbasSaigoInhomIntCoeff α β mu (k + 1) * (((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1) *
          (-lam * t ^ β * (t ^ (α + mu) * (-lam * t ^ (α + β)) ^ k)) := by
      rw [pow_succ]
      calc (mu + 1) * t ^ mu *
              (kilbasSaigoInhomIntCoeff α β mu (k + 1) *
                ((-lam * t ^ (α + β)) ^ k * (-lam * t ^ (α + β)))) +
            t ^ (mu + 1) * (kilbasSaigoInhomIntCoeff α β mu (k + 1) * ((k + 1 : ℕ) : ℝ) *
              (-lam * t ^ (α + β)) ^ k * (-lam * ((α + β) * t ^ (α + β - 1))))
          = kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam) * (-lam * t ^ (α + β)) ^ k *
              ((mu + 1) * (t ^ mu * t ^ (α + β)) +
                ((k + 1 : ℕ) : ℝ) * (α + β) * (t ^ (mu + 1) * t ^ (α + β - 1))) := by ring
        _ = kilbasSaigoInhomIntCoeff α β mu (k + 1) * (-lam) * (-lam * t ^ (α + β)) ^ k *
              (((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1) * (t ^ β * t ^ (α + mu)) := by
            rw [hpow1, hpow2]; ring
        _ = kilbasSaigoInhomIntCoeff α β mu (k + 1) * (((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1) *
              (-lam * t ^ β * (t ^ (α + mu) * (-lam * t ^ (α + β)) ^ k)) := by ring
    rw [hcomb]
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1 := by
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (α + β) := by positivity
      linarith
    have h1 : ((k + 1 : ℕ) : ℝ) * (α + β) + (α + mu) + 1 =
        ((k + 1 : ℕ) : ℝ) * (α + β) + mu + α + 1 := by ring
    have h2 : ((k + 1 : ℕ) : ℝ) * (α + β) + (α + mu) + 2 - α =
        (((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1) + 1 := by ring
    dsimp only [kilbasSaigoInhomIntCoeff]
    rw [h1, h2, kilbasSaigoCoeff_inhom_succ hα0.ne' k, Real.Gamma_add_one hk_pos.ne']
    have hG_ne1 : Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β) + mu + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos hk_pos).ne'
    have hG_ne2 : Real.Gamma (((k + 1 : ℕ) : ℝ) * (α + β) + mu + α + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hG_ne1, hG_ne2]
  simp_rw [hterm_id, tsum_mul_left]
  simp only [kilbasSaigoInhomKernel, kilbasSaigo_eq_tsum, ← tsum_mul_left, ← tsum_neg]
  exact tsum_congr fun k ↦ by ring

/-- Boundary limit at $t \to 0^+$ of the Riemann–Liouville fractional integral of order $1 - \alpha$
of the inhomogeneous Kilbas–Saigo kernel:
$\lim_{t \to 0^+} (I_{0^+}^{1 - \alpha} \Psi_{\alpha,\beta,\mu,\lambda})(t) = 0$. -/
theorem tendsto_riemannLiouvilleIntegral_kilbasSaigoInhomKernel {α β mu lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < mu) :
    Filter.Tendsto
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (kilbasSaigoInhomKernel α β mu lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have he := summable_kilbasSaigoInhomIntCoeff (mu := mu) hα0 hα1 hαβ
  let G : ℝ → ℝ := fun z ↦ ∑' k, kilbasSaigoInhomIntCoeff α β mu k * z ^ k
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    exact fun z ↦ (hasDerivAt_powerSeries_real he z).continuousAt
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t ^ (mu + 1) * G (-lam * t ^ (α + β)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hrpow1 : Filter.Tendsto (fun t : ℝ ↦ t ^ (mu + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (continuousAt_rpow_const 0 (mu + 1) (Or.inr (by linarith))).tendsto.mono_left
        nhdsWithin_le_nhds |>.trans (by simp [Real.zero_rpow (by linarith : mu + 1 ≠ 0)])
    have hrpow2 : Filter.Tendsto (fun t : ℝ ↦ t ^ (α + β)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (continuousAt_rpow_const 0 (α + β) (Or.inr hαβ.le)).tendsto.mono_left nhdsWithin_le_nhds
        |>.trans (by simp [Real.zero_rpow hαβ.ne'])
    simpa using hrpow1.mul (hG_cont.continuousAt.tendsto.comp (hrpow2.const_mul (-lam)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (riemannLiouvilleIntegral_kilbasSaigoInhomKernel_eq hα0 hα1 hαβ hmu ht).symm

/-- Differentiability on $(0, \infty)$ of the Riemann–Liouville fractional integral of order
$1 - \alpha$ of the homogeneous Kilbas–Saigo kernel. -/
theorem differentiableAt_riemannLiouvilleIntegral_kilbasSaigoHomKernel {α β lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (ht : 0 < t) :
    DifferentiableAt ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (kilbasSaigoHomKernel α β lam)) t := by
  have hcomp := hasDerivAt_powerSeries_comp_rpow
    (summable_kilbasSaigoHomIntCoeff hα0 hα1 hαβ) lam (α + β) t ht
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (kilbasSaigoHomKernel α β lam) =ᶠ[nhds t]
      fun s ↦ ∑' k, kilbasSaigoHomIntCoeff α β k * (-lam * s ^ (α + β)) ^ k := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_kilbasSaigoHomKernel_eq hα0 hα1 hαβ (Set.mem_Ioi.mp hs)
  exact (hcomp.congr_of_eventuallyEq hev).differentiableAt

/-- Differentiability on $(0, \infty)$ of the Riemann–Liouville fractional integral of order
$1 - \alpha$ of the inhomogeneous Kilbas–Saigo kernel. -/
theorem differentiableAt_riemannLiouvilleIntegral_kilbasSaigoInhomKernel {α β mu lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < mu) (ht : 0 < t) :
    DifferentiableAt ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (kilbasSaigoInhomKernel α β mu lam)) t := by
  have hp_deriv : HasDerivAt (fun s : ℝ ↦ s ^ (mu + 1)) ((mu + 1) * t ^ mu) t := by
    simpa [show mu + 1 - 1 = mu by ring] using
      (hasDerivAt_id' t).rpow_const (p := mu + 1) (Or.inl ht.ne')
  have hcomp := hasDerivAt_powerSeries_comp_rpow
    (summable_kilbasSaigoInhomIntCoeff (mu := mu) hα0 hα1 hαβ) lam (α + β) t ht
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (kilbasSaigoInhomKernel α β mu lam) =ᶠ[nhds t]
      fun s ↦ s ^ (mu + 1) *
        ∑' k, kilbasSaigoInhomIntCoeff α β mu k * (-lam * s ^ (α + β)) ^ k := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_kilbasSaigoInhomKernel_eq hα0 hα1 hαβ hmu (Set.mem_Ioi.mp hs)
  exact ((hp_deriv.mul hcomp).congr_of_eventuallyEq hev).differentiableAt

end Real


