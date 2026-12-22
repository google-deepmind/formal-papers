module

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Grünwald–Letnikov Weights and Weighted Shifted Grünwald Difference Quadrature

Reusable analytical theory for Grünwald–Letnikov fractional difference coefficients, the
second-order weighted and shifted Grünwald difference (WSGD) quadrature of shift $(0, -1)$
(Tian–Zhou–Deng), unit-circle sectoriality of the WSGD generating symbol, first- and second-order
rational-exponential approximation bounds on complex strips, and the second-order Banach-space
Taylor formula with integral remainder.

## Main declarations

- `NumericalAnalysis.grunwaldCoeff`, `NumericalAnalysis.grunwaldCoeffGamma`,
  `NumericalAnalysis.grunwaldCoeff_succ`, `NumericalAnalysis.grunwaldCoeff_neg_of_pos`,
  `NumericalAnalysis.abs_grunwaldCoeff_le_one`,
  `NumericalAnalysis.grunwaldCoeff_eq_grunwaldCoeffGamma`,
  `NumericalAnalysis.grunwaldCoeff_eq_grunwaldCoeffGamma_of_mem_Ioo`,
  `NumericalAnalysis.hasSum_grunwaldCoeff`, `NumericalAnalysis.hasSum_grunwaldCoeff_real`:
  Grünwald fractional difference coefficients $g_j^{(\alpha)} = (-1)^j \binom{\alpha}{j}$, their
  recurrence, sign/magnitude bounds, Gamma-function equivalence, and binomial generating series.
- `NumericalAnalysis.wsgdWeight`, `NumericalAnalysis.wsgdGamma`, `NumericalAnalysis.wsgdSymbol`,
  `NumericalAnalysis.wsgdIntegralWeight`, `NumericalAnalysis.wsgdCorrection`,
  `NumericalAnalysis.wsgdCorrectionExt`, `NumericalAnalysis.wsgdCorrection_eq_wsgdCorrectionExt`,
  `NumericalAnalysis.hasSum_wsgdWeight`, `NumericalAnalysis.wsgdSymbol_cpow_eq`,
  `NumericalAnalysis.wsgdSymbol_cpow_eq_of_pos`,
  `NumericalAnalysis.wsgdSymbol_cpow_eq_wsgdGamma_div`,
  `NumericalAnalysis.wsgdSymbol_cpow_eq_wsgdGamma_div_of_pos`,
  `NumericalAnalysis.hasSum_wsgdIntegralWeight`,
  `NumericalAnalysis.wsgdCorrection_eq_mul_wsgdSymbol`,
  `NumericalAnalysis.wsgdCorrectionExt_eq_mul_wsgdSymbol`,
  `NumericalAnalysis.wsgdSymbol_cpow_mul_eq_cpow_sub_one_mul_wsgdCorrection`:
  WSGD shift-$(0, -1)$ weights, generating symbols, fractional-integral Cauchy-product weights,
  initial correction factor (and its removable-singularity-free analytic extension), and exact
  generating-series and algebraic identities.
- `NumericalAnalysis.wsgdPhaseAngle`, `NumericalAnalysis.hasDerivAt_wsgdPhaseAngle`,
  `NumericalAnalysis.monotone_wsgdPhaseAngle`, `NumericalAnalysis.arg_wsgdSymbol_cpow_exp_I_mul`,
  `NumericalAnalysis.wsgdSymbol_cpow_exp_I_mul_mem_closedSector_diff_zero`,
  `NumericalAnalysis.abs_arg_wsgdSymbol_cpow_exp_I_mul_le`,
  `NumericalAnalysis.wsgdSymbol_cpow_exp_zero_notMem_closedSector_diff_zero`,
  `NumericalAnalysis.wsgdSymbol_cpow_exp_two_pi_notMem_closedSector_diff_zero`,
  `NumericalAnalysis.wsgdSymbol_cpow_exp_pi_mem_closedSector_diff_zero`:
  unit-circle sectoriality $a_\tau(e^{i\theta})^\alpha \in \overline{\Sigma}_{\alpha\pi/2}
  \setminus \{0\}$ for $\theta \in (0, 2\pi)$, nonstrict argument bound on $[0, 2\pi]$, positive
  interior witness at $\theta = \pi$, and endpoint vanishing counterexamples at $\theta \in \{0,
  2\pi\}$.
- `NumericalAnalysis.expFirstOrderDiff`, `NumericalAnalysis.expSecondOrderDiff`,
  `NumericalAnalysis.one_sub_exp_neg_ne_zero`, `NumericalAnalysis.one_sub_exp_neg_two_pi_I`,
  `NumericalAnalysis.exists_norm_expFirstOrderDiff_le`,
  `NumericalAnalysis.exists_norm_tau_mul_exp_div_one_sub_sub_inv_le`,
  `NumericalAnalysis.exists_norm_expSecondOrderDiff_le`,
  `NumericalAnalysis.exists_norm_zpow_neg_two_sub_tau_sq_mul_exp_div_sq_le`:
  dimensionless and scaled first- and second-order rational-exponential approximation bounds on
  bounded strips $|\mathrm{Im}\, w| \le 3\pi/2$ and pole sharpness at $w = 2\pi i$.
- `NumericalAnalysis.taylor_second_order_intervalIntegral`,
  `NumericalAnalysis.taylor_second_order_integral_remainder`:
  second-order Banach-space Taylor expansion with linear-kernel Bochner integral remainder.
-/

public section

open MeasureTheory Polynomial Set
open scoped ENNReal

namespace NumericalAnalysis

/-! ### Private Complex Power, Binomial, and Exponential Helpers -/

section PrivateHelpers

private lemma ring_choose_succ_right (α : ℝ) (j : ℕ) :
    Ring.choose α (j + 1) = (α - j) / (j + 1) * Ring.choose α j := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast,
    pow_one, pow_zero, nsmul_eq_mul, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

private lemma ring_choose_eq_gamma_div {α : ℝ} {j : ℕ}
    (h : ∀ m : ℕ, α - (j : ℝ) + 1 ≠ -(m : ℝ)) :
    Ring.choose α j = Real.Gamma (α + 1) / (Real.Gamma (j + 1) * Real.Gamma (α - j + 1)) := by
  induction j with
  | zero => simp [Real.Gamma_ne_zero (by simpa using h)]
  | succ j ih =>
    have hj : ∀ m : ℕ, α - (j : ℝ) + 1 ≠ -(m : ℝ) := fun m hm ↦
      h (m + 1) (by push_cast; linarith)
    have h0 : α - (j : ℝ) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, add_sub_cancel_right] using h 0
    have hG_step : Real.Gamma (α - (j : ℝ) + 1) =
        (α - (j : ℝ)) * Real.Gamma (α - ((j + 1 : ℕ) : ℝ) + 1) := by
      rw [show α - (j : ℝ) + 1 = (α - ((j + 1 : ℕ) : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by simpa using h 0)]
      congr 1; push_cast; ring
    have hG_nat :
        Real.Gamma (((j + 1 : ℕ) : ℝ) + 1) = ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) := by
      rw [show ((j + 1 : ℕ) : ℝ) + 1 = ((j : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (Nat.cast_add_one_ne_zero j)]
    have hG_succ : Real.Gamma (α - ((j + 1 : ℕ) : ℝ) + 1) ≠ 0 := Real.Gamma_ne_zero h
    have hG_j : Real.Gamma ((j : ℝ) + 1) ≠ 0 := by
      rw [Real.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : (j : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    rw [ring_choose_succ_right, ih hj, hG_step, hG_nat]; field_simp

private lemma mul_ofReal_cpow_nonneg (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    (z * (r : ℂ)) ^ w = z ^ w * (r : ℂ) ^ w := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  rcases eq_or_ne z 0 with rfl | hz; · simp [Complex.zero_cpow hw]
  rcases hr.eq_or_lt with rfl | hr; · simp [Complex.zero_cpow hw]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hr'), Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hr', Complex.log_mul_ofReal r hr z hz, Complex.ofReal_log hr.le,
    ← Complex.exp_add]
  congr 1; ring

private lemma div_ofReal_cpow_nonneg (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    (z / (r : ℂ)) ^ w = z ^ w / (r : ℂ) ^ w := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_ofReal_cpow_nonneg z (inv_nonneg.mpr hr) w,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr w, div_eq_mul_inv]

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp harg).1 (abs_lt.mp harg).2]

private lemma one_le_re_wsgdFactor {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    1 ≤ (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ).re := by
  have hre : (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ).re = 1 + α / 2 * (1 - ζ.re) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_im, Complex.ofReal_im]; ring
  rw [hre]; nlinarith [(Complex.re_le_norm ζ).trans hζ]

private lemma wsgdFactor_ne_zero {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ ≠ 0 := fun h0 ↦ by
  have hre := one_le_re_wsgdFactor hα hζ; rw [h0, Complex.zero_re] at hre; linarith

private lemma abs_arg_one_sub_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : |(1 - ζ).arg| ≤ Real.pi / 2 := by
  rw [Complex.abs_arg_le_pi_div_two_iff, Complex.sub_re, Complex.one_re, sub_nonneg]
  exact (Complex.re_le_norm ζ).trans hζ

private lemma abs_arg_wsgdFactor_le {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    |(1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ).arg| ≤ α / 2 := by
  let w : ℂ := 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ
  have hre : 1 ≤ w.re := one_le_re_wsgdFactor hα hζ
  have hw_pos : 0 < w.re := zero_lt_one.trans_le hre
  have him : |w.im| ≤ α / 2 := by
    have him_eq : w.im = -(α / 2 * ζ.im) := by
      simp only [w, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im,
        Complex.ofReal_im, Complex.mul_im, Complex.div_ofNat_re, Complex.ofReal_re]; ring
    rw [him_eq, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α / 2)]
    nlinarith [(Complex.abs_im_le_norm ζ).trans hζ]
  calc |w.arg| = |Real.arctan (w.im / w.re)| := by rw [arg_eq_arctan_of_re_pos hw_pos]
    _ ≤ |w.im / w.re| := Real.abs_arctan_le_abs
    _ = |w.im| / w.re := by rw [abs_div, abs_of_pos hw_pos]
    _ ≤ |w.im| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hre
    _ ≤ α / 2 := by linarith

private lemma log_wsgdFactor_cpow_inv {α : ℝ} (hα : 0 < α) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    Complex.log ((1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ ((1 / α : ℝ) : ℂ)) =
      Complex.log (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) * ((1 / α : ℝ) : ℂ) := by
  let w : ℂ := 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ
  have him : (Complex.log w * ((1 / α : ℝ) : ℂ)).im = w.arg / α := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
  have habs : |w.arg / α| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hα, div_le_iff₀ hα]; linarith [abs_arg_wsgdFactor_le hα.le hζ]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rw [Complex.cpow_def_of_ne_zero (wsgdFactor_ne_zero hα.le hζ), Complex.log_exp] <;>
    (rw [him]; linarith [(abs_le.mp habs).1, (abs_le.mp habs).2])

private lemma norm_one_sub_exp_neg_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖1 - Complex.exp (-w)‖ ≤ 2 * ‖w‖ := by
  rw [norm_sub_rev]; simpa using Complex.norm_exp_sub_one_le (x := -w) (by simpa using hw)

private lemma norm_one_sub_exp_neg_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖1 - Complex.exp (-w) - w‖ ≤ ‖w‖ ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by simpa using hw)
  rw [show 1 - Complex.exp (-w) - w = -(Complex.exp (-w) - 1 - (-w)) by ring, norm_neg]
  simpa using h

private lemma norm_one_sub_exp_neg_sub_quad_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖1 - Complex.exp (-w) - (w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have h := Complex.exp_bound (x := -w) (by simpa using hw) (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, (-w) ^ m / (m.factorial : ℂ)) = 1 - w + w ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat]; ring
  rw [hsum] at h
  rw [show 1 - Complex.exp (-w) - (w - w ^ 2 / 2) = -(Complex.exp (-w) - (1 - w + w ^ 2 / 2))
    by ring, norm_neg]
  refine h.trans ?_
  rw [norm_neg]; exact mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])

end PrivateHelpers

/-! ### Grünwald Fractional Difference Coefficients -/

section GrunwaldCoefficients

/-- The Grünwald fractional difference coefficient $g_j^{(\alpha)} = (-1)^j \binom{\alpha}{j}$
for real order $\alpha \in \mathbb{R}$ and index $j \in \mathbb{N}$. -/
noncomputable def grunwaldCoeff (α : ℝ) (j : ℕ) : ℝ := (-1) ^ j * Ring.choose α j

lemma grunwaldCoeff_def (α : ℝ) (j : ℕ) :
    grunwaldCoeff α j = (-1) ^ j * Ring.choose α j := by rfl

/-- The Gamma-function representation of the Grünwald coefficient:
$g_j^{(\alpha)} = (-1)^j \frac{\Gamma(\alpha + 1)}{\Gamma(j + 1) \Gamma(\alpha - j + 1)}$. -/
noncomputable def grunwaldCoeffGamma (α : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * (Real.Gamma (α + 1) / (Real.Gamma (j + 1) * Real.Gamma (α - j + 1)))

lemma grunwaldCoeffGamma_def (α : ℝ) (j : ℕ) :
    grunwaldCoeffGamma α j =
      (-1) ^ j * (Real.Gamma (α + 1) / (Real.Gamma (j + 1) * Real.Gamma (α - j + 1))) := by rfl

@[simp, grind =]
lemma grunwaldCoeff_zero (α : ℝ) : grunwaldCoeff α 0 = 1 := by simp [grunwaldCoeff]

@[simp, grind =]
lemma grunwaldCoeff_one (α : ℝ) : grunwaldCoeff α 1 = -α := by simp [grunwaldCoeff]

/-- The second Grünwald coefficient equals $g_2^{(\alpha)} = \frac{\alpha(\alpha - 1)}{2}$. -/
theorem grunwaldCoeff_two (α : ℝ) : grunwaldCoeff α 2 = α * (α - 1) / 2 := by
  have h := ring_choose_succ_right α 1
  simp only [Nat.cast_one, Ring.choose_one_right] at h
  simp only [grunwaldCoeff, h]; ring

private lemma grunwaldCoeff_succ' (α : ℝ) (j : ℕ) :
    grunwaldCoeff α (j + 1) = ((j : ℝ) - α) / (j + 1) * grunwaldCoeff α j := by
  simp only [grunwaldCoeff, pow_succ, ring_choose_succ_right]; ring

/-- Standard recurrence $g_{j+1}^{(\alpha)} = (1 - \frac{\alpha + 1}{j + 1}) g_j^{(\alpha)}$. -/
theorem grunwaldCoeff_succ (α : ℝ) (j : ℕ) :
    grunwaldCoeff α (j + 1) = (1 - (α + 1) / (j + 1)) * grunwaldCoeff α j := by
  have hj1 : (j : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [grunwaldCoeff_succ']; congr 1; field_simp; ring

/-- For $\alpha \in (0, 1)$ and $j \ge 1$, the Grünwald coefficient $g_j^{(\alpha)}$ is strictly
negative. -/
theorem grunwaldCoeff_neg_of_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {j : ℕ} (hj : 0 < j) :
    grunwaldCoeff α j < 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  induction k with
  | zero => simpa [grunwaldCoeff_one] using hα₀
  | succ k ih =>
    rw [grunwaldCoeff_succ']
    have hk : 0 < ((k + 1 : ℕ) : ℝ) - α := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    exact mul_neg_of_pos_of_neg (div_pos hk (by positivity)) (ih (Nat.succ_pos k))

/-- For $\alpha \in [0, 1]$ and any $j \in \mathbb{N}$, $|g_j^{(\alpha)}| \le 1$. -/
theorem abs_grunwaldCoeff_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (j : ℕ) :
    |grunwaldCoeff α j| ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [grunwaldCoeff_succ', abs_mul, abs_div]
    have hden : 0 < (j : ℝ) + 1 := Nat.cast_add_one_pos j
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hdiv : |(j : ℝ) - α| / |(j : ℝ) + 1| ≤ 1 := by
      rw [abs_of_pos hden, div_le_one hden, abs_le]; exact ⟨by linarith, by linarith⟩
    exact (mul_le_mul hdiv ih (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- When $\alpha - j + 1$ is not a non-positive integer, $g_j^{(\alpha)}$ equals its Gamma-function
representation. -/
theorem grunwaldCoeff_eq_grunwaldCoeffGamma {α : ℝ} {j : ℕ}
    (h : ∀ m : ℕ, α - (j : ℝ) + 1 ≠ -(m : ℝ)) :
    grunwaldCoeff α j = grunwaldCoeffGamma α j := by
  rw [grunwaldCoeff_def, grunwaldCoeffGamma_def, ring_choose_eq_gamma_div h]

/-- For every non-integer $\alpha \in \mathbb{R} \setminus \mathbb{Z}$ and every $j \in \mathbb{N}$,
$g_j^{(\alpha)}$ equals its Gamma-function representation. -/
theorem grunwaldCoeff_eq_grunwaldCoeffGamma_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) (j : ℕ) :
    grunwaldCoeff α j = grunwaldCoeffGamma α j :=
  grunwaldCoeff_eq_grunwaldCoeffGamma fun m hm ↦
    hα ((j : ℤ) - (m : ℤ) - 1) (by push_cast; linarith)

/-- For $\alpha \in (0, 1)$ and every $j \in \mathbb{N}$, $g_j^{(\alpha)}$ equals its
Gamma-function representation. -/
theorem grunwaldCoeff_eq_grunwaldCoeffGamma_of_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (j : ℕ) :
    grunwaldCoeff α j = grunwaldCoeffGamma α j :=
  grunwaldCoeff_eq_grunwaldCoeffGamma_of_not_int (fun k hk ↦ by
    rcases le_or_gt k 0 with hle | hgt
    · linarith [hα.1, show (k : ℝ) ≤ 0 by exact_mod_cast hle]
    · linarith [hα.2, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hgt]) j

private lemma binomialSeries_apply_neg_eq_grunwaldCoeff (α : ℝ) (ζ : ℂ) (j : ℕ) :
    (binomialSeries ℂ (α : ℂ) j) (fun _ : Fin j ↦ -ζ) = (grunwaldCoeff α j : ℂ) * ζ ^ j := by
  rw [binomialSeries_apply]
  simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul, ← Complex.ofReal_choose,
    grunwaldCoeff, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [neg_eq_neg_one_mul ζ, mul_pow]; ring

/-- For $\|\zeta\| < 1$, the Grünwald generating series $\sum_{j=0}^\infty g_j^{(\alpha)} \zeta^j$
is absolutely summable. -/
theorem summable_norm_grunwaldCoeff_mul_pow (α : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    Summable (fun j : ℕ ↦ ‖(grunwaldCoeff α j : ℂ) * ζ ^ j‖) := by
  have hmem : -ζ ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (α : ℂ)).radius :=
    Metric.eball_subset_eball binomialSeries_radius_ge_one <| by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa using hζ
  simpa only [binomialSeries_apply_neg_eq_grunwaldCoeff] using
    (binomialSeries ℂ (α : ℂ)).summable_norm_apply hmem

/-- The Grünwald binomial generating series: for $\alpha \in \mathbb{R}$ and $\|\zeta\| < 1$,
$\sum_{j=0}^\infty g_j^{(\alpha)} \zeta^j = (1 - \zeta)^\alpha$. -/
theorem hasSum_grunwaldCoeff (α : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ (grunwaldCoeff α j : ℂ) * ζ ^ j) ((1 - ζ) ^ (α : ℂ)) := by
  have hmem : -ζ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa using hζ
  rw [sub_eq_add_neg]
  simpa only [binomialSeries_apply_neg_eq_grunwaldCoeff, zero_add] using
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum hmem

/-- Real form of the Grünwald binomial generating series: for $\alpha \in \mathbb{R}$ and
$|x| < 1$, $\sum_{j=0}^\infty g_j^{(\alpha)} x^j = (1 - x)^\alpha$. -/
theorem hasSum_grunwaldCoeff_real (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ grunwaldCoeff α j * x ^ j) ((1 - x) ^ α) := by
  have h := hasSum_grunwaldCoeff α (ζ := (x : ℂ)) (by simpa [Real.norm_eq_abs] using hx)
  have h1 : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1] at h
  exact_mod_cast h

end GrunwaldCoefficients

/-! ### WSGD Shift-$(0, -1)$ Weights, Symbols, and Generating Identities -/

section WSGDWeightsAndSymbols

/-- The weighted and shifted Grünwald difference (WSGD) weights $w_j^{(\alpha)}$ for shift
$(0, -1)$, defined by $w_0^{(\alpha)} = \frac{\alpha + 2}{2} g_0^{(\alpha)}$ and
$w_{j+1}^{(\alpha)} = \frac{\alpha + 2}{2} g_{j+1}^{(\alpha)} - \frac{\alpha}{2} g_j^{(\alpha)}$.
-/
noncomputable def wsgdWeight (α : ℝ) : ℕ → ℝ
  | 0 => (α + 2) / 2 * grunwaldCoeff α 0
  | j + 1 => (α + 2) / 2 * grunwaldCoeff α (j + 1) - α / 2 * grunwaldCoeff α j

@[simp, grind =]
lemma wsgdWeight_zero (α : ℝ) : wsgdWeight α 0 = (α + 2) / 2 := by simp [wsgdWeight]

@[simp, grind =]
lemma wsgdWeight_succ (α : ℝ) (j : ℕ) :
    wsgdWeight α (j + 1) = (α + 2) / 2 * grunwaldCoeff α (j + 1) - α / 2 * grunwaldCoeff α j := by
  rfl

/-- For any positive index $j \ge 1$,
$w_j^{(\alpha)} = \frac{\alpha + 2}{2} g_j^{(\alpha)} - \frac{\alpha}{2} g_{j-1}^{(\alpha)}$. -/
theorem wsgdWeight_of_pos (α : ℝ) {j : ℕ} (hj : 0 < j) :
    wsgdWeight α j = (α + 2) / 2 * grunwaldCoeff α j - α / 2 * grunwaldCoeff α (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; rfl

/-- Explicit value of the first WSGD weight: $w_1^{(\alpha)} = -\frac{\alpha(\alpha + 3)}{2}$. -/
theorem wsgdWeight_one (α : ℝ) : wsgdWeight α 1 = -α * (α + 3) / 2 := by
  rw [wsgdWeight_succ α 0, grunwaldCoeff_one, grunwaldCoeff_zero]; ring

/-- The auxiliary WSGD symbol
$\gamma(\zeta) = (1 - \zeta)^\alpha (1 + \frac{\alpha}{2} - \frac{\alpha}{2}\zeta)$. -/
noncomputable def wsgdGamma (α : ℝ) (ζ : ℂ) : ℂ :=
  (1 - ζ) ^ (α : ℂ) * (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ)

lemma wsgdGamma_def (α : ℝ) (ζ : ℂ) :
    wsgdGamma α ζ = (1 - ζ) ^ (α : ℂ) * (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) := by rfl

@[simp, grind =]
lemma wsgdGamma_zero (α : ℝ) : wsgdGamma α 0 = 1 + (α : ℂ) / 2 := by simp [wsgdGamma]

lemma wsgdGamma_one {α : ℝ} (hα : α ≠ 0) : wsgdGamma α 1 = 0 := by
  simp [wsgdGamma, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα)]

/-- The WSGD generating symbol
$a_\tau(\zeta) = \frac{(1 - \zeta)(1 + \frac{\alpha}{2} - \frac{\alpha}{2}\zeta)^{1/\alpha}}{\tau}$.
-/
noncomputable def wsgdSymbol (α τ : ℝ) (ζ : ℂ) : ℂ :=
  (1 - ζ) * (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ ((1 / α : ℝ) : ℂ) / (τ : ℂ)

lemma wsgdSymbol_def (α τ : ℝ) (ζ : ℂ) :
    wsgdSymbol α τ ζ =
      (1 - ζ) * (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ ((1 / α : ℝ) : ℂ) / (τ : ℂ) := by rfl

@[simp, grind =]
lemma wsgdSymbol_zero (α τ : ℝ) :
    wsgdSymbol α τ 0 = (1 + (α : ℂ) / 2) ^ ((1 / α : ℝ) : ℂ) / (τ : ℂ) := by simp [wsgdSymbol]

@[simp, grind =]
lemma wsgdSymbol_one (α τ : ℝ) : wsgdSymbol α τ 1 = 0 := by simp [wsgdSymbol]

/-- The fractional-integral WSGD weights $w_j^{(\alpha - 1)}$, given by the Cauchy product
coefficients of $(1 - \zeta)^{\alpha - 1} (1 + \frac{\alpha}{2} -
\frac{\alpha}{2}\zeta)^{(\alpha - 1)/\alpha}$. -/
noncomputable def wsgdIntegralWeight (α : ℝ) (j : ℕ) : ℝ :=
  (1 + α / 2) ^ ((α - 1) / α) *
    ∑ k ∈ Finset.range (j + 1),
      grunwaldCoeff (α - 1) k * grunwaldCoeff ((α - 1) / α) (j - k) * (α / (α + 2)) ^ (j - k)

lemma wsgdIntegralWeight_def (α : ℝ) (j : ℕ) :
    wsgdIntegralWeight α j =
      (1 + α / 2) ^ ((α - 1) / α) *
        ∑ k ∈ Finset.range (j + 1),
          grunwaldCoeff (α - 1) k * grunwaldCoeff ((α - 1) / α) (j - k) *
            (α / (α + 2)) ^ (j - k) := by rfl

@[simp, grind =]
lemma wsgdIntegralWeight_zero (α : ℝ) :
    wsgdIntegralWeight α 0 = (1 + α / 2) ^ ((α - 1) / α) := by simp [wsgdIntegralWeight]

/-- The WSGD initial correction factor
$\mu(\zeta) = (1 + \frac{\alpha}{2} - \frac{\alpha}{2}\zeta)^{1/\alpha}(1 - \zeta)
(\frac{\zeta}{2} + \frac{\zeta}{1 - \zeta})$. -/
noncomputable def wsgdCorrection (α : ℝ) (ζ : ℂ) : ℂ :=
  (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ ((1 / α : ℝ) : ℂ) * (1 - ζ) * (ζ / 2 + ζ / (1 - ζ))

lemma wsgdCorrection_def (α : ℝ) (ζ : ℂ) :
    wsgdCorrection α ζ =
      (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ ((1 / α : ℝ) : ℂ) * (1 - ζ) *
        (ζ / 2 + ζ / (1 - ζ)) := by rfl

@[simp, grind =]
lemma wsgdCorrection_zero (α : ℝ) : wsgdCorrection α 0 = 0 := by simp [wsgdCorrection]

@[simp, grind =]
lemma wsgdCorrection_one (α : ℝ) : wsgdCorrection α 1 = 0 := by simp [wsgdCorrection]

/-- Generating series of the WSGD weights: for $\alpha \in \mathbb{R}$ and $\|\zeta\| < 1$,
$\sum_{j=0}^\infty w_j^{(\alpha)} \zeta^j = \gamma(\zeta)$. -/
theorem hasSum_wsgdWeight (α : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ (wsgdWeight α j : ℂ) * ζ ^ j) (wsgdGamma α ζ) := by
  have hg := hasSum_grunwaldCoeff α hζ
  let u : ℕ → ℂ := fun j ↦ match j with | 0 => 0 | k + 1 => (grunwaldCoeff α k : ℂ) * ζ ^ (k + 1)
  have hu : HasSum u (ζ * (1 - ζ) ^ (α : ℂ)) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, u, sub_zero]
    convert hg.mul_left ζ using 2 with k; ring
  rw [show wsgdGamma α ζ = (((α : ℂ) + 2) / 2) * (1 - ζ) ^ (α : ℂ) -
      ((α : ℂ) / 2) * (ζ * (1 - ζ) ^ (α : ℂ)) by rw [wsgdGamma_def]; ring]
  refine ((hg.mul_left (((α : ℂ) + 2) / 2)).sub (hu.mul_left ((α : ℂ) / 2))).congr_fun ?_
  rintro (_ | k)
  · simp only [u, wsgdWeight_zero, grunwaldCoeff_zero, pow_zero, mul_one, mul_zero, sub_zero,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one]
  · simp only [u, wsgdWeight_succ, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_ofNat]; ring

/-- Complex power factorization of the WSGD generating symbol on the closed unit disk: for
$\alpha > 0$, $\tau \ge 0$, $\|\zeta\| \le 1$, and any $\sigma \in \mathbb{C}$,
$a_\tau(\zeta)^\sigma =
\frac{(1 - \zeta)^\sigma (1 + \frac{\alpha}{2} - \frac{\alpha}{2}\zeta)^{\sigma/\alpha}}
{\tau^\sigma}$. -/
theorem wsgdSymbol_cpow_eq {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (σ : ℂ) :
    wsgdSymbol α τ ζ ^ σ =
      (1 - ζ) ^ σ * (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ (σ / (α : ℂ)) / (τ : ℂ) ^ σ := by
  rw [wsgdSymbol_def, div_ofReal_cpow_nonneg _ hτ σ]
  congr 1
  rcases eq_or_ne σ 0 with rfl | hσ; · simp
  rcases eq_or_ne ζ 1 with rfl | hζ1; · simp [Complex.zero_cpow hσ]
  let w : ℂ := 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ
  have hw0 : w ≠ 0 := wsgdFactor_ne_zero hα.le hζ
  have hw_pow0 : w ^ ((1 / α : ℝ) : ℂ) ≠ 0 := by simp [hw0]
  have h1ζ0 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hlog_w := log_wsgdFactor_cpow_inv hα hζ
  have harg_w : |(w ^ ((1 / α : ℝ) : ℂ)).arg| ≤ 1 / 2 := by
    rw [← Complex.log_im, hlog_w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.log_im, mul_zero, zero_add, show w.arg * (1 / α) = w.arg / α by ring, abs_div,
      abs_of_pos hα, div_le_iff₀ hα]
    linarith [abs_arg_wsgdFactor_le hα.le hζ]
  have harg_1ζ := abs_arg_one_sub_le hζ
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlog_mul : Complex.log ((1 - ζ) * w ^ ((1 / α : ℝ) : ℂ)) =
      Complex.log (1 - ζ) + Complex.log w * ((1 / α : ℝ) : ℂ) := by
    rw [← hlog_w]
    exact Complex.log_mul h1ζ0 hw_pow0
      ⟨by linarith [(abs_le.mp harg_1ζ).1, (abs_le.mp harg_w).1],
       by linarith [(abs_le.mp harg_1ζ).2, (abs_le.mp harg_w).2]⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h1ζ0 hw_pow0), hlog_mul,
    Complex.cpow_def_of_ne_zero h1ζ0, Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add]
  congr 1; simp only [Complex.ofReal_div, Complex.ofReal_one]; ring

/-- For $\alpha > 0$, $\tau \ge 0$, and $\|\zeta\| \le 1$, the $\alpha$-th power of the WSGD symbol
equals $\gamma(\zeta) / \tau^\alpha$. -/
theorem wsgdSymbol_cpow_eq_wsgdGamma_div {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ 1) :
    wsgdSymbol α τ ζ ^ (α : ℂ) = wsgdGamma α ζ / (τ : ℂ) ^ (α : ℂ) := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [wsgdSymbol_cpow_eq hα hτ hζ (α : ℂ), div_self hα0, Complex.cpow_one, wsgdGamma_def]

private lemma log_wsgdGamma {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hζ1 : ζ ≠ 1) :
    Complex.log (wsgdGamma α ζ) =
      Complex.log (1 - ζ) * (α : ℂ) + Complex.log (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) := by
  let w : ℂ := 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ
  have h1ζ0 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have him_1ζ : (Complex.log (1 - ζ) * (α : ℂ)).im = (1 - ζ).arg * α := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
  have habs_1ζ : |(1 - ζ).arg * α| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hα₀]
    exact (mul_le_mul (abs_arg_one_sub_le hζ) hα₁ hα₀.le (by positivity)).trans_eq (mul_one _)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlog_1ζ : Complex.log ((1 - ζ) ^ (α : ℂ)) = Complex.log (1 - ζ) * (α : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero h1ζ0, Complex.log_exp] <;>
      (rw [him_1ζ]; linarith [(abs_le.mp habs_1ζ).1, (abs_le.mp habs_1ζ).2])
  have harg_pow : |((1 - ζ) ^ (α : ℂ)).arg| ≤ Real.pi / 2 := by
    rw [← Complex.log_im, hlog_1ζ, him_1ζ]; exact habs_1ζ
  have harg_w : |w.arg| ≤ 1 / 2 := (abs_arg_wsgdFactor_le hα₀.le hζ).trans (by linarith)
  rw [wsgdGamma_def, ← hlog_1ζ]
  exact Complex.log_mul (by simp [h1ζ0]) (wsgdFactor_ne_zero hα₀.le hζ)
    ⟨by linarith [(abs_le.mp harg_pow).1, (abs_le.mp harg_w).1],
     by linarith [(abs_le.mp harg_pow).2, (abs_le.mp harg_w).2]⟩

/-- Factorized generating series for the fractional-integral WSGD weights $w_j^{(\alpha - 1)}$:
for $\alpha > 0$ and $\|\zeta\| < 1$,
$\sum_{j=0}^\infty w_j^{(\alpha - 1)} \zeta^j =
(1 - \zeta)^{\alpha - 1} (1 + \frac{\alpha}{2} - \frac{\alpha}{2}\zeta)^{(\alpha - 1)/\alpha}$.
-/
theorem hasSum_wsgdIntegralWeight_factor {α : ℝ} (hα : 0 < α) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ (wsgdIntegralWeight α j : ℂ) * ζ ^ j)
      ((1 - ζ) ^ ((α - 1 : ℝ) : ℂ) *
        (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ (((α - 1) / α : ℝ) : ℂ)) := by
  set β : ℝ := (α - 1) / α
  have hζ' : ‖((α / (α + 2) : ℝ) : ℂ) * ζ‖ < 1 := by
    have hpos : 0 < α / (α + 2) := by positivity
    have hlt : α / (α + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [norm_mul, Complex.norm_of_nonneg hpos.le]
    exact (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg ζ)).trans_lt (by linarith)
  have h1 : 0 ≤ 1 + α / 2 := by positivity
  have hfac : 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ =
      ((1 + α / 2 : ℝ) : ℂ) * (1 - ((α / (α + 2) : ℝ) : ℂ) * ζ) := by
    have hα2 : (α : ℂ) + 2 ≠ 0 := by exact_mod_cast (show α + 2 ≠ 0 by linarith)
    push_cast; field_simp; ring
  have hg_sum : HasSum
      (fun l : ℕ ↦ (((1 + α / 2) ^ β : ℝ) : ℂ) *
        ((grunwaldCoeff β l : ℂ) * (((α / (α + 2) : ℝ) : ℂ) * ζ) ^ l))
      ((1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ (β : ℂ)) := by
    rw [hfac, mul_comm ((1 + α / 2 : ℝ) : ℂ), mul_ofReal_cpow_nonneg _ h1,
      mul_comm _ (((1 + α / 2 : ℝ) : ℂ) ^ (β : ℂ)), ← Complex.ofReal_cpow h1]
    exact (hasSum_grunwaldCoeff β hζ').mul_left (((1 + α / 2) ^ β : ℝ) : ℂ)
  have hg_norm : Summable (fun l : ℕ ↦ ‖(((1 + α / 2) ^ β : ℝ) : ℂ) *
      ((grunwaldCoeff β l : ℂ) * (((α / (α + 2) : ℝ) : ℂ) * ζ) ^ l)‖) := by
    simpa only [← norm_mul] using
      (summable_norm_grunwaldCoeff_mul_pow β hζ').mul_left ‖(((1 + α / 2) ^ β : ℝ) : ℂ)‖
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_grunwaldCoeff_mul_pow (α - 1) hζ) hg_norm
  rw [(hasSum_grunwaldCoeff (α - 1) hζ).tsum_eq, hg_sum.tsum_eq] at hcauchy
  refine hcauchy.congr_fun fun j ↦ ?_
  rw [wsgdIntegralWeight_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : ζ ^ j = ζ ^ k * ζ ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  rw [hkj]; dsimp only [β]; ring

/-- Generating series identity for the fractional-integral WSGD weights in terms of $a_\tau(\zeta)$:
for $\alpha > 0$, $\tau > 0$, and $\|\zeta\| < 1$,
$\sum_{j=0}^\infty w_j^{(\alpha - 1)} \zeta^j = \tau^{\alpha - 1} a_\tau(\zeta)^{\alpha - 1}$. -/
theorem hasSum_wsgdIntegralWeight {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ (wsgdIntegralWeight α j : ℂ) * ζ ^ j)
      ((τ : ℂ) ^ ((α - 1 : ℝ) : ℂ) * wsgdSymbol α τ ζ ^ ((α - 1 : ℝ) : ℂ)) := by
  have hτ_ne : (τ : ℂ) ^ ((α - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hτ.ne'))
  rw [wsgdSymbol_cpow_eq hα hτ.le hζ.le ((α - 1 : ℝ) : ℂ), mul_div_cancel₀ _ hτ_ne,
    ← Complex.ofReal_div]
  exact hasSum_wsgdIntegralWeight_factor hα hζ

/-- Relation between the correction factor $\mu(\zeta)$ and the WSGD symbol $a_\tau(\zeta)$:
for $\tau \ne 0$, $\mu(\zeta) = \tau a_\tau(\zeta) (\frac{\zeta}{1 - \zeta} + \frac{\zeta}{2})$.
-/
theorem wsgdCorrection_eq_mul_wsgdSymbol (α : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (ζ : ℂ) :
    wsgdCorrection α ζ = (τ : ℂ) * wsgdSymbol α τ ζ * (ζ / (1 - ζ) + ζ / 2) := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [wsgdCorrection_def, wsgdSymbol_def]; field_simp; ring

/-- Representation of $\mu(\zeta)$ in terms of $\gamma(\zeta)^{1/\alpha}$: for $\alpha \in (0, 1]$
and $\|\zeta\| \le 1$, $\mu(\zeta) = \gamma(\zeta)^{1/\alpha} (\frac{\zeta}{1 - \zeta} +
\frac{\zeta}{2})$. -/
theorem wsgdCorrection_eq_wsgdGamma_cpow_mul {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ 1) :
    wsgdCorrection α ζ = wsgdGamma α ζ ^ ((1 / α : ℝ) : ℂ) * (ζ / (1 - ζ) + ζ / 2) := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  rcases eq_or_ne ζ 1 with rfl | hζ1
  · simp [wsgdCorrection_one, wsgdGamma_def, Complex.zero_cpow hα0, hα₀.ne']
  have h1ζ0 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hw0 : 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ ≠ 0 := wsgdFactor_ne_zero hα₀.le hζ
  have hgam0 : wsgdGamma α ζ ≠ 0 := mul_ne_zero (by simp [h1ζ0]) hw0
  have hpow : wsgdGamma α ζ ^ ((1 / α : ℝ) : ℂ) =
      (1 - ζ) * (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ) ^ ((1 / α : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hgam0, log_wsgdGamma hα₀ hα₁ hζ hζ1,
      Complex.cpow_def_of_ne_zero hw0, add_mul, mul_assoc,
      show (α : ℂ) * ((1 / α : ℝ) : ℂ) = 1 by
        simp only [Complex.ofReal_div, Complex.ofReal_one]; exact mul_one_div_cancel hα0,
      mul_one, Complex.exp_add, Complex.exp_log h1ζ0]
  rw [wsgdCorrection_def, hpow]; ring

/-- Algebraic identity relating $a_\tau(\zeta)^\alpha$, $a_\tau(\zeta)^{\alpha - 1}$, and
$\mu(\zeta)$: for $\tau \ne 0$ and $a_\tau(\zeta) \ne 0$,
$a_\tau(\zeta)^\alpha (\frac{\zeta}{1 - \zeta} + \frac{\zeta}{2}) =
a_\tau(\zeta)^{\alpha - 1} \mu(\zeta) / \tau$. -/
theorem wsgdSymbol_cpow_mul_eq_cpow_sub_one_mul_wsgdCorrection (α : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {ζ : ℂ} (ha : wsgdSymbol α τ ζ ≠ 0) :
    wsgdSymbol α τ ζ ^ (α : ℂ) * (ζ / (1 - ζ) + ζ / 2) =
      wsgdSymbol α τ ζ ^ ((α - 1 : ℝ) : ℂ) * wsgdCorrection α ζ / (τ : ℂ) := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hpow : wsgdSymbol α τ ζ ^ (α : ℂ) =
      wsgdSymbol α τ ζ ^ ((α - 1 : ℝ) : ℂ) * wsgdSymbol α τ ζ := by
    rw [show (α : ℂ) = ((α - 1 : ℝ) : ℂ) + 1 by push_cast; ring, Complex.cpow_add _ _ ha,
      Complex.cpow_one]
  rw [hpow, wsgdCorrection_eq_mul_wsgdSymbol α hτ ζ]; field_simp

/-- Algebraic cancellation identity for the WSGD correction factor: for $\tau \ne 0$ and
$a_\tau(\zeta) \ne 0$, $a_\tau(\zeta)^{-1} \mu(\zeta) / \tau = \frac{\zeta}{1 - \zeta} +
\frac{\zeta}{2}$. -/
theorem wsgdSymbol_inv_mul_wsgdCorrection_div (α : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {ζ : ℂ} (ha : wsgdSymbol α τ ζ ≠ 0) :
    (wsgdSymbol α τ ζ)⁻¹ * wsgdCorrection α ζ / (τ : ℂ) = ζ / (1 - ζ) + ζ / 2 := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [wsgdCorrection_eq_mul_wsgdSymbol α hτ ζ]; field_simp

end WSGDWeightsAndSymbols

/-! ### Unit-Circle Sectoriality of the WSGD Generating Symbol -/

section UnitCircleSectoriality

/-- The phase angle $\varphi(\alpha, \theta) = \alpha(\frac{\theta}{2} - \frac{\pi}{2}) +
\arctan\left(\frac{-\frac{\alpha}{2}\sin\theta}{1 + \frac{\alpha}{2} -
\frac{\alpha}{2}\cos\theta}\right)$ of $a_\tau(e^{i\theta})^\alpha$ on the unit circle. -/
noncomputable def wsgdPhaseAngle (α θ : ℝ) : ℝ :=
  α * (θ / 2 - Real.pi / 2) +
    Real.arctan (-(α / 2) * Real.sin θ / (1 + α / 2 - α / 2 * Real.cos θ))

lemma wsgdPhaseAngle_def (α θ : ℝ) :
    wsgdPhaseAngle α θ =
      α * (θ / 2 - Real.pi / 2) +
        Real.arctan (-(α / 2) * Real.sin θ / (1 + α / 2 - α / 2 * Real.cos θ)) := by rfl

@[simp, grind =]
lemma wsgdPhaseAngle_zero (α : ℝ) : wsgdPhaseAngle α 0 = -(α * Real.pi / 2) := by
  simp [wsgdPhaseAngle]; ring

@[simp, grind =]
lemma wsgdPhaseAngle_two_pi (α : ℝ) : wsgdPhaseAngle α (2 * Real.pi) = α * Real.pi / 2 := by
  simp [wsgdPhaseAngle]; ring

private lemma wsgdCircleRe_pos {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) :
    0 < 1 + α / 2 - α / 2 * Real.cos θ := by nlinarith [Real.cos_le_one θ]

private lemma wsgdCircleNormSq_pos {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) :
    0 < (1 + α / 2 - α / 2 * Real.cos θ) ^ 2 + (-(α / 2) * Real.sin θ) ^ 2 := by
  have h1 : 0 < (1 + α / 2 - α / 2 * Real.cos θ) ^ 2 := sq_pos_of_pos (wsgdCircleRe_pos hα θ)
  positivity

/-- Derivative of the WSGD unit-circle phase angle $\theta \mapsto \varphi(\alpha, \theta)$ for
$\alpha \ge 0$. -/
theorem hasDerivAt_wsgdPhaseAngle {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) :
    HasDerivAt (wsgdPhaseAngle α)
      ((α / 2 * (1 + α / 2) * (1 + α) * (1 - Real.cos θ)) /
        ((1 + α / 2 - α / 2 * Real.cos θ) ^ 2 + (-(α / 2) * Real.sin θ) ^ 2)) θ := by
  have hden_ne : 1 + α / 2 - α / 2 * Real.cos θ ≠ 0 := (wsgdCircleRe_pos hα θ).ne'
  have h1 : HasDerivAt (fun t ↦ α * (t / 2 - Real.pi / 2)) (α * (1 / 2)) θ :=
    (((hasDerivAt_id' θ).div_const 2).sub_const (Real.pi / 2)).const_mul α
  have hnum : HasDerivAt (fun t ↦ -(α / 2) * Real.sin t) (-(α / 2) * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).const_mul (-(α / 2))
  have hden : HasDerivAt (fun t ↦ 1 + α / 2 - α / 2 * Real.cos t) (α / 2 * Real.sin θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul (α / 2)).const_sub (1 + α / 2) using 1; ring
  refine (h1.add (hnum.div hden hden_ne).arctan).congr_deriv ?_
  dsimp only [Pi.div_apply]
  set v := 1 + α / 2 - α / 2 * Real.cos θ
  set u := -(α / 2) * Real.sin θ
  set num := -(α / 2) * Real.cos θ * v - u * (α / 2 * Real.sin θ)
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  have hsq : v ^ 2 + u ^ 2 ≠ 0 := (wsgdCircleNormSq_pos hα θ).ne'
  have hsimp : 1 / (1 + (u / v) ^ 2) * (num / v ^ 2) = num / (v ^ 2 + u ^ 2) := by
    rw [show 1 + (u / v) ^ 2 = (v ^ 2 + u ^ 2) / v ^ 2 by rw [div_pow, one_add_div hv2],
      one_div_div, mul_comm, div_mul_div_cancel₀ hv2]
  rw [show α * (1 / 2) = α / 2 by ring, hsimp, add_div' _ _ _ hsq, div_left_inj₀ hsq]
  dsimp only [u, v, num]
  linear_combination (α ^ 2 / 4 + α ^ 3 / 8) * Real.cos_sq_add_sin_sq θ

/-- For $\alpha \ge 0$, the unit-circle phase angle $\theta \mapsto \varphi(\alpha, \theta)$ is
monotonically increasing on $\mathbb{R}$. -/
theorem monotone_wsgdPhaseAngle {α : ℝ} (hα : 0 ≤ α) : Monotone (wsgdPhaseAngle α) := by
  refine monotone_of_deriv_nonneg (fun θ ↦ (hasDerivAt_wsgdPhaseAngle hα θ).differentiableAt) ?_
  intro θ
  rw [(hasDerivAt_wsgdPhaseAngle hα θ).deriv]
  have hcos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hden := wsgdCircleNormSq_pos hα θ
  positivity

/-- For $\alpha \ge 0$ and $\theta \in [0, 2\pi]$, $|\varphi(\alpha, \theta)| \le
\frac{\alpha\pi}{2}$. -/
theorem abs_wsgdPhaseAngle_le {α θ : ℝ} (hα : 0 ≤ α) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    |wsgdPhaseAngle α θ| ≤ α * Real.pi / 2 := by
  rw [abs_le]
  exact ⟨(wsgdPhaseAngle_zero α).symm.trans_le (monotone_wsgdPhaseAngle hα hθ.1),
    (monotone_wsgdPhaseAngle hα hθ.2).trans_eq (wsgdPhaseAngle_two_pi α)⟩

private lemma one_sub_exp_I_mul_eq (θ : ℝ) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        (Complex.cos ((θ / 2 - Real.pi / 2 : ℝ) : ℂ) +
          Complex.sin ((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.sin_sq (θ / 2)]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h1 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1; exact h1
  rw [hcos, hsin]; push_cast; ring

private lemma two_mul_sin_half_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < 2 * Real.sin (θ / 2) :=
  mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2]))

private lemma one_sub_exp_I_mul_ne_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  rw [one_sub_exp_I_mul_eq θ, ← Complex.exp_mul_I]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (two_mul_sin_half_pos hθ).ne')
    (Complex.exp_ne_zero _)

private lemma exp_I_mul_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [mul_comm Complex.I]; simp [Complex.exp_two_pi_mul_I]

/-- Exact unit-circle argument formula: for $\alpha \in (0, 1]$, $\tau > 0$, and
$\theta \in (0, 2\pi)$, $\arg(a_\tau(e^{i\theta})^\alpha) = \varphi(\alpha, \theta)$. -/
theorem arg_wsgdSymbol_cpow_exp_I_mul {α τ θ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ : 0 < τ)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    (wsgdSymbol α τ (Complex.exp (Complex.I * (θ : ℂ))) ^ (α : ℂ)).arg =
      wsgdPhaseAngle α θ := by
  let ζ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ ≤ 1 := by simp [ζ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne : ζ ≠ 1 := fun h ↦ one_sub_exp_I_mul_ne_zero hθ (sub_eq_zero.mpr h.symm)
  have h_eq : wsgdSymbol α τ ζ ^ (α : ℂ) = (((τ ^ α)⁻¹ : ℝ) : ℂ) * wsgdGamma α ζ := by
    rw [wsgdSymbol_cpow_eq_wsgdGamma_div hα₀ hτ.le hζ_norm, div_eq_inv_mul,
      ← Complex.ofReal_cpow hτ.le, ← Complex.ofReal_inv]
  rw [h_eq, Complex.arg_ofReal_mul (inv_pos.mpr (Real.rpow_pos_of_pos hτ α))]
  have hlog := congr_arg Complex.im (log_wsgdGamma hα₀ hα₁ hζ_norm hζ_ne)
  simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at hlog
  have harg1 : (1 - ζ).arg = θ / 2 - Real.pi / 2 := by
    rw [show 1 - ζ = _ from one_sub_exp_I_mul_eq θ]
    exact Complex.arg_mul_cos_add_sin_mul_I (two_mul_sin_half_pos hθ)
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have harg2 : (1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ).arg =
      Real.arctan (-(α / 2) * Real.sin θ / (1 + α / 2 - α / 2 * Real.cos θ)) := by
    let w : ℂ := 1 + (α : ℂ) / 2 - (α : ℂ) / 2 * ζ
    have hre : w.re = 1 + α / 2 - α / 2 * Real.cos θ := by
      simp only [w, ζ, mul_comm Complex.I, Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_im,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
    have him : w.im = -(α / 2) * Real.sin θ := by
      simp only [w, ζ, mul_comm Complex.I, Complex.sub_im, Complex.add_im, Complex.one_im,
        Complex.div_ofNat_im, Complex.ofReal_im, Complex.mul_im, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.exp_ofReal_mul_I_im]; ring
    rw [arg_eq_arctan_of_re_pos (hre ▸ wsgdCircleRe_pos hα₀.le θ), hre, him]
  rw [hlog, harg1, harg2, wsgdPhaseAngle_def, mul_comm]

/-- Non-vanishing of $a_\tau(e^{i\theta})^\alpha$ for $\alpha > 0$, $\tau > 0$, and
$\theta \in (0, 2\pi)$. -/
theorem wsgdSymbol_cpow_exp_I_mul_ne_zero {α τ θ : ℝ} (hα₀ : 0 < α) (hτ : 0 < τ)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    wsgdSymbol α τ (Complex.exp (Complex.I * (θ : ℂ))) ^ (α : ℂ) ≠ 0 := by
  let ζ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ ≤ 1 := by simp [ζ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [wsgdSymbol_cpow_eq_wsgdGamma_div hα₀ hτ.le hζ_norm, wsgdGamma_def]
  exact div_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (one_sub_exp_I_mul_ne_zero hθ)))
      (wsgdFactor_ne_zero hα₀.le hζ_norm))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hτ.ne')))

/-- Unit-circle sectoriality of the WSGD symbol (Tian–Zhou–Deng): for $\alpha \in (0, 1]$,
$\tau > 0$, and $\theta \in (0, 2\pi)$,
$a_\tau(e^{i\theta})^\alpha \in \overline{\Sigma}_{\alpha\pi/2} \setminus \{0\}$. -/
theorem wsgdSymbol_cpow_exp_I_mul_mem_closedSector_diff_zero {α τ θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    wsgdSymbol α τ (Complex.exp (Complex.I * (θ : ℂ))) ^ (α : ℂ) ∈
      Complex.closedSector (α * Real.pi / 2) \ {0} := by
  refine ⟨Complex.mem_closedSector_iff.mpr (Or.inr ?_),
    wsgdSymbol_cpow_exp_I_mul_ne_zero hα₀ hτ hθ⟩
  rw [arg_wsgdSymbol_cpow_exp_I_mul hα₀ hα₁ hτ hθ]
  exact abs_wsgdPhaseAngle_le hα₀.le ⟨hθ.1.le, hθ.2.le⟩

/-- Nonstrict unit-circle argument bound: for $\alpha \in (0, 1]$, $\tau > 0$, and all
$\theta \in [0, 2\pi]$, $|\arg(a_\tau(e^{i\theta})^\alpha)| \le \frac{\alpha\pi}{2}$. -/
theorem abs_arg_wsgdSymbol_cpow_exp_I_mul_le {α τ θ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hτ : 0 < τ) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    |(wsgdSymbol α τ (Complex.exp (Complex.I * (θ : ℂ))) ^ (α : ℂ)).arg| ≤
      α * Real.pi / 2 := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
  · rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, wsgdSymbol_one, Complex.zero_cpow hα_ne,
      Complex.arg_zero, abs_zero]; positivity
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ₂
    · rw [exp_I_mul_two_pi, wsgdSymbol_one, Complex.zero_cpow hα_ne, Complex.arg_zero, abs_zero]
      positivity
    · rw [arg_wsgdSymbol_cpow_exp_I_mul hα₀ hα₁ hτ ⟨hθ₀, hθ₂⟩]
      exact abs_wsgdPhaseAngle_le hα₀.le hθ

/-- Endpoint vanishing counterexample at $\theta = 0$: for $\alpha \ne 0$,
$a_\tau(e^{i \cdot 0})^\alpha = 0 \notin \overline{\Sigma}_{\alpha\pi/2} \setminus \{0\}$. -/
theorem wsgdSymbol_cpow_exp_zero_notMem_closedSector_diff_zero {α τ : ℝ} (hα : α ≠ 0) :
    wsgdSymbol α τ (Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ^ (α : ℂ) ∉
      Complex.closedSector (α * Real.pi / 2) \ {0} := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, wsgdSymbol_one, Complex.zero_cpow hα_ne]
  simp

/-- Endpoint vanishing counterexample at $\theta = 2\pi$: for $\alpha \ne 0$,
$a_\tau(e^{i \cdot 2\pi})^\alpha = 0 \notin \overline{\Sigma}_{\alpha\pi/2} \setminus \{0\}$. -/
theorem wsgdSymbol_cpow_exp_two_pi_notMem_closedSector_diff_zero {α τ : ℝ} (hα : α ≠ 0) :
    wsgdSymbol α τ (Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ))) ^ (α : ℂ) ∉
      Complex.closedSector (α * Real.pi / 2) \ {0} := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [exp_I_mul_two_pi, wsgdSymbol_one, Complex.zero_cpow hα_ne]
  simp

/-- Positive interior witness at $\theta = \pi$: for $\alpha \in (0, 1]$ and $\tau > 0$,
$a_\tau(e^{i\pi})^\alpha \in \overline{\Sigma}_{\alpha\pi/2} \setminus \{0\}$. -/
theorem wsgdSymbol_cpow_exp_pi_mem_closedSector_diff_zero {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hτ : 0 < τ) :
    wsgdSymbol α τ (Complex.exp (Complex.I * (Real.pi : ℂ))) ^ (α : ℂ) ∈
      Complex.closedSector (α * Real.pi / 2) \ {0} :=
  wsgdSymbol_cpow_exp_I_mul_mem_closedSector_diff_zero hα₀ hα₁ hτ
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩

end UnitCircleSectoriality

/-! ### First- and Second-Order Rational-Exponential Approximation Bounds -/

section ExponentialRationalBounds

/-- The dimensionless first-order rational-exponential difference
$\frac{e^{-w}}{1 - e^{-w}} - w^{-1}$ for $w \in \mathbb{C}$. -/
noncomputable def expFirstOrderDiff (w : ℂ) : ℂ :=
  Complex.exp (-w) / (1 - Complex.exp (-w)) - w⁻¹

lemma expFirstOrderDiff_def (w : ℂ) :
    expFirstOrderDiff w = Complex.exp (-w) / (1 - Complex.exp (-w)) - w⁻¹ := by rfl

/-- The dimensionless second-order rational-exponential difference
$w^{-2} - \frac{e^{-w}}{(1 - e^{-w})^2}$ for $w \in \mathbb{C}$. -/
noncomputable def expSecondOrderDiff (w : ℂ) : ℂ :=
  w ^ (-2 : ℤ) - Complex.exp (-w) / (1 - Complex.exp (-w)) ^ 2

lemma expSecondOrderDiff_def (w : ℂ) :
    expSecondOrderDiff w = w ^ (-2 : ℤ) - Complex.exp (-w) / (1 - Complex.exp (-w)) ^ 2 := by rfl

/-- Non-vanishing of $1 - e^{-w}$ on the punctured horizontal strip $|\mathrm{Im}\, w| < 2\pi$:
if $w \ne 0$ and $|\mathrm{Im}\, w| < 2\pi$, then $1 - e^{-w} \ne 0$. -/
theorem one_sub_exp_neg_ne_zero {w : ℂ} (hw : w ≠ 0) (him : |w.im| < 2 * Real.pi) :
    1 - Complex.exp (-w) ≠ 0 := by
  intro h
  have hexp : Complex.exp (-w) = 1 := (sub_eq_zero.mp h).symm
  have hw_re : w.re = 0 := by
    have hnorm : Real.exp (-w.re) = 1 := by simpa [Complex.norm_exp] using congr_arg norm hexp
    linarith [Real.exp_injective (hnorm.trans Real.exp_zero.symm)]
  have hcos : Real.cos |w.im| = 1 := by
    have hre := congr_arg Complex.re hexp
    simp only [Complex.exp_re, Complex.neg_re, Complex.neg_im, hw_re, neg_zero, Real.exp_zero,
      one_mul, Real.cos_neg, Complex.one_re] at hre
    rwa [Real.cos_abs]
  have him_pos : 0 < |w.im| := abs_pos.mpr fun him0 ↦ hw (Complex.ext hw_re him0)
  rcases le_or_gt |w.im| Real.pi with hle | hgt
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨him_pos.le, hle⟩ him_pos
    rw [Real.cos_zero] at hlt; linarith
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (show 0 < 2 * Real.pi - |w.im| by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt; linarith

/-- Pole sharpness witness at $w = 2\pi i$: $1 - e^{-2\pi i} = 0$. -/
theorem one_sub_exp_neg_two_pi_I :
    1 - Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 0 := by
  rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, sub_self]

private lemma half_mul_norm_le_norm_one_sub_exp_neg {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    1 / 2 * ‖w‖ ≤ ‖1 - Complex.exp (-w)‖ := by
  have h1 := norm_one_sub_exp_neg_sub_self_le (w := w) (by linarith)
  have h2 : ‖w‖ - ‖1 - Complex.exp (-w)‖ ≤ ‖1 - Complex.exp (-w) - w‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le w (1 - Complex.exp (-w))
  nlinarith [norm_nonneg w]

private lemma exists_bound_on_punctured_strip {f : ℂ → ℂ} (R : ℝ)
    (hsmall : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 / 2 → ‖f w‖ ≤ 6)
    (hcont : ContinuousOn f {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R ∧ |w.im| ≤ 3 * Real.pi / 2}) :
    ∃ C > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ R → |w.im| ≤ 3 * Real.pi / 2 → ‖f w‖ ≤ C := by
  have hcomp : IsCompact {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R ∧ |w.im| ≤ 3 * Real.pi / 2} := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R) ?_
      fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2.1
    exact (isClosed_le continuous_const continuous_norm).inter <|
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max 6 M, lt_max_of_lt_left (by norm_num), fun w hw0 hwR him ↦ ?_⟩
  rcases le_or_gt ‖w‖ (1 / 2) with hs | hl
  · exact (hsmall w hw0 hs).trans (le_max_left _ _)
  · exact (hM w ⟨hl.le, hwR, him⟩).trans (le_max_right _ _)

/-- Uniform first-order rational-exponential bound on bounded strips: for every $R \in \mathbb{R}$,
there exists $C > 0$ such that
$\left\|\frac{e^{-w}}{1 - e^{-w}} - w^{-1}\right\| \le C$
for all $w \ne 0$ with $\|w\| \le R$ and $|\mathrm{Im}\, w| \le 3\pi/2$. -/
theorem exists_norm_expFirstOrderDiff_le (R : ℝ) :
    ∃ C > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ R → |w.im| ≤ 3 * Real.pi / 2 →
      ‖Complex.exp (-w) / (1 - Complex.exp (-w)) - w⁻¹‖ ≤ C := by
  refine exists_bound_on_punctured_strip (f := expFirstOrderDiff) R (fun w hw0 hw ↦ ?_)
    fun w hw ↦ ?_
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hden_ge := half_mul_norm_le_norm_one_sub_exp_neg hw
    have hden_pos : 0 < ‖1 - Complex.exp (-w)‖ := by linarith
    have hden_ne : 1 - Complex.exp (-w) ≠ 0 := norm_pos_iff.mp hden_pos
    have hid : expFirstOrderDiff w =
        (-w * (1 - Complex.exp (-w)) - (1 - Complex.exp (-w) - w)) /
          (w * (1 - Complex.exp (-w))) := by rw [expFirstOrderDiff_def]; field_simp; ring
    have hnum1 : ‖-w * (1 - Complex.exp (-w))‖ ≤ 2 * ‖w‖ ^ 2 := by
      rw [norm_mul, norm_neg]; nlinarith [norm_one_sub_exp_neg_le (w := w) (by linarith)]
    have hnum : ‖-w * (1 - Complex.exp (-w)) - (1 - Complex.exp (-w) - w)‖ ≤ 3 * ‖w‖ ^ 2 :=
      (norm_sub_le _ _).trans
        (by linarith [norm_one_sub_exp_neg_sub_self_le (w := w) (by linarith)])
    rw [hid, norm_div, norm_mul, div_le_iff₀ (mul_pos hw_pos hden_pos)]; nlinarith
  · have hw0 : w ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hw.1)
    have h1 := one_sub_exp_neg_ne_zero hw0 (by linarith [hw.2.2, Real.pi_pos])
    have hexp : ContinuousAt (fun z : ℂ ↦ Complex.exp (-z)) w :=
      (Complex.continuous_exp.comp continuous_neg).continuousAt
    exact ((hexp.div (continuousAt_const.sub hexp) h1).sub
      (continuousAt_id.inv₀ hw0)).continuousWithinAt

/-- Scaled first-order rational-exponential approximation bound: for every $R \in \mathbb{R}$,
there exists $C > 0$ such that for all $\tau > 0$ and $z \ne 0$ with $\|z\tau\| \le R$ and
$|\mathrm{Im}(z\tau)| \le 3\pi/2$,
$\left\|\frac{\tau e^{-z\tau}}{1 - e^{-z\tau}} - z^{-1}\right\| \le C \tau$. -/
theorem exists_norm_tau_mul_exp_div_one_sub_sub_inv_le (R : ℝ) :
    ∃ C > 0, ∀ {τ : ℝ} {z : ℂ}, 0 < τ → z ≠ 0 → ‖z * (τ : ℂ)‖ ≤ R →
      |(z * (τ : ℂ)).im| ≤ 3 * Real.pi / 2 →
      ‖(τ : ℂ) * Complex.exp (-(z * (τ : ℂ))) / (1 - Complex.exp (-(z * (τ : ℂ)))) - z⁻¹‖ ≤
        C * τ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_expFirstOrderDiff_le R
  refine ⟨C, hC, fun {τ z} hτ hz hwR him ↦ ?_⟩
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hscale :
      (τ : ℂ) * Complex.exp (-(z * (τ : ℂ))) / (1 - Complex.exp (-(z * (τ : ℂ)))) - z⁻¹ =
        (τ : ℂ) * (Complex.exp (-(z * (τ : ℂ))) / (1 - Complex.exp (-(z * (τ : ℂ)))) -
          (z * (τ : ℂ))⁻¹) := by
    rw [mul_sub, mul_div_assoc', mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hτ', one_mul]
  rw [hscale, norm_mul, Complex.norm_of_nonneg hτ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound (z * (τ : ℂ)) (mul_ne_zero hz hτ') hwR him) hτ.le

private lemma norm_expSecondOrderDiff_le_of_small {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1 / 2) :
    ‖expSecondOrderDiff w‖ ≤ 6 := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hden_ge := half_mul_norm_le_norm_one_sub_exp_neg hw
  have hden_pos : 0 < ‖1 - Complex.exp (-w)‖ := by linarith
  have hden_ne : 1 - Complex.exp (-w) ≠ 0 := norm_pos_iff.mp hden_pos
  have hid : expSecondOrderDiff w =
      ((1 - Complex.exp (-w)) ^ 2 - w ^ 2 * Complex.exp (-w)) /
        (w ^ 2 * (1 - Complex.exp (-w)) ^ 2) := by
    rw [expSecondOrderDiff_def, show w ^ (-2 : ℤ) = (w ^ 2)⁻¹ by rw [zpow_neg]; norm_cast]
    field_simp
  have h_sub : ‖Complex.exp (w / 2) - Complex.exp (-(w / 2)) - w‖ ≤ 1 / 4 * ‖w‖ ^ 3 := by
    let u := w / 2
    have hu_norm : ‖u‖ = ‖w‖ / 2 := by simp [u]
    have h_pos := norm_one_sub_exp_neg_sub_quad_le (w := u) (by linarith)
    have h_neg := norm_one_sub_exp_neg_sub_quad_le (w := -u) (by rw [norm_neg, hu_norm]; linarith)
    rw [show Complex.exp (w / 2) - Complex.exp (-(w / 2)) - w =
        (1 - Complex.exp (-u) - (u - u ^ 2 / 2)) -
          (1 - Complex.exp (-(-u)) - (-u - (-u) ^ 2 / 2)) by dsimp only [u]; rw [neg_neg]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [hu_norm] at h_pos; rw [norm_neg, hu_norm] at h_neg; nlinarith
  have h_add : ‖(Complex.exp (w / 2) - Complex.exp (-(w / 2))) + w‖ ≤ 3 * ‖w‖ := by
    rw [show (Complex.exp (w / 2) - Complex.exp (-(w / 2))) + w =
      ((Complex.exp (w / 2) - Complex.exp (-(w / 2))) - w) + 2 * w by ring]
    have h2w : ‖2 * w‖ = 2 * ‖w‖ := by simp
    nlinarith [norm_add_le ((Complex.exp (w / 2) - Complex.exp (-(w / 2))) - w) (2 * w),
      sq_nonneg ‖w‖]
  have hexp_le : ‖Complex.exp (-w)‖ ≤ 2 := by
    rw [show Complex.exp (-w) = 1 - (1 - Complex.exp (-w)) by ring]
    have h1 := (norm_sub_le (1 : ℂ) (1 - Complex.exp (-w))).trans
      (add_le_add le_rfl (norm_one_sub_exp_neg_le (by linarith)))
    rw [norm_one] at h1; linarith
  have hfac : (1 - Complex.exp (-w)) ^ 2 - w ^ 2 * Complex.exp (-w) =
      Complex.exp (-w) * ((Complex.exp (w / 2) - Complex.exp (-(w / 2))) - w) *
        ((Complex.exp (w / 2) - Complex.exp (-(w / 2))) + w) := by
    have hEE : Complex.exp (w / 2) * Complex.exp (-(w / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp_w : Complex.exp (-w) = Complex.exp (-(w / 2)) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have h1 : 1 - Complex.exp (-(w / 2)) ^ 2 =
        Complex.exp (-(w / 2)) * (Complex.exp (w / 2) - Complex.exp (-(w / 2))) := by
      rw [mul_sub, mul_comm (Complex.exp (-(w / 2))), hEE, sq]
    rw [hexp_w, h1]; ring
  have hnum : ‖(1 - Complex.exp (-w)) ^ 2 - w ^ 2 * Complex.exp (-w)‖ ≤ 3 / 2 * ‖w‖ ^ 4 := by
    rw [hfac, norm_mul, norm_mul]
    calc _ ≤ 2 * (1 / 4 * ‖w‖ ^ 3) * (3 * ‖w‖) :=
          mul_le_mul (mul_le_mul hexp_le h_sub (norm_nonneg _) (by positivity))
            h_add (norm_nonneg _) (by positivity)
      _ = 3 / 2 * ‖w‖ ^ 4 := by ring
  have hden_sq : 1 / 4 * ‖w‖ ^ 4 ≤ ‖w ^ 2 * (1 - Complex.exp (-w)) ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hden_ge 2, sq_nonneg ‖w‖]
  have hden_mul_pos : 0 < ‖w ^ 2 * (1 - Complex.exp (-w)) ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]; exact mul_pos (pow_pos hw_pos 2) (pow_pos hden_pos 2)
  rw [hid, norm_div, div_le_iff₀ hden_mul_pos]; linarith

/-- Uniform second-order rational-exponential bound on bounded strips: for every $R \in \mathbb{R}$,
there exists $C > 0$ such that
$\left\|w^{-2} - \frac{e^{-w}}{(1 - e^{-w})^2}\right\| \le C$
for all $w \ne 0$ with $\|w\| \le R$ and $|\mathrm{Im}\, w| \le 3\pi/2$. -/
theorem exists_norm_expSecondOrderDiff_le (R : ℝ) :
    ∃ C > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ R → |w.im| ≤ 3 * Real.pi / 2 →
      ‖w ^ (-2 : ℤ) - Complex.exp (-w) / (1 - Complex.exp (-w)) ^ 2‖ ≤ C := by
  refine exists_bound_on_punctured_strip (f := expSecondOrderDiff) R
    (fun w hw0 hw ↦ norm_expSecondOrderDiff_le_of_small hw0 hw) fun w hw ↦ ?_
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hw.1)
  have h1 := pow_ne_zero 2 (one_sub_exp_neg_ne_zero hw0 (by linarith [hw.2.2, Real.pi_pos]))
  have hexp : ContinuousAt (fun z : ℂ ↦ Complex.exp (-z)) w :=
    (Complex.continuous_exp.comp continuous_neg).continuousAt
  have hzpow : ContinuousAt (fun z : ℂ ↦ z ^ (-2 : ℤ)) w := by
    have : (fun z : ℂ ↦ z ^ (-2 : ℤ)) = fun z : ℂ ↦ (z ^ 2)⁻¹ := by
      funext z; rw [zpow_neg]; norm_cast
    rw [this]; exact (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hw0)
  exact (hzpow.sub (hexp.div ((continuousAt_const.sub hexp).pow 2) h1)).continuousWithinAt

/-- Scaled second-order rational-exponential approximation bound: for every $R \in \mathbb{R}$,
there exists $C > 0$ such that for all $\tau > 0$ and $z \ne 0$ with $\|z\tau\| \le R$ and
$|\mathrm{Im}(z\tau)| \le 3\pi/2$,
$\left\|z^{-2} - \frac{\tau^2 e^{-z\tau}}{(1 - e^{-z\tau})^2}\right\| \le C \tau^2$. -/
theorem exists_norm_zpow_neg_two_sub_tau_sq_mul_exp_div_sq_le (R : ℝ) :
    ∃ C > 0, ∀ {τ : ℝ} {z : ℂ}, 0 < τ → z ≠ 0 → ‖z * (τ : ℂ)‖ ≤ R →
      |(z * (τ : ℂ)).im| ≤ 3 * Real.pi / 2 →
      ‖z ^ (-2 : ℤ) - (τ : ℂ) ^ 2 * Complex.exp (-(z * (τ : ℂ))) /
          (1 - Complex.exp (-(z * (τ : ℂ)))) ^ 2‖ ≤ C * τ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_expSecondOrderDiff_le R
  refine ⟨C, hC, fun {τ z} hτ hz hwR him ↦ ?_⟩
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hτ2 : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hτ'
  have hscale :
      z ^ (-2 : ℤ) - (τ : ℂ) ^ 2 * Complex.exp (-(z * (τ : ℂ))) /
          (1 - Complex.exp (-(z * (τ : ℂ)))) ^ 2 =
        (τ : ℂ) ^ 2 * ((z * (τ : ℂ)) ^ (-2 : ℤ) -
          Complex.exp (-(z * (τ : ℂ))) / (1 - Complex.exp (-(z * (τ : ℂ)))) ^ 2) := by
    have hz1 : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    have hz2 : (z * (τ : ℂ)) ^ (-2 : ℤ) = ((z * (τ : ℂ)) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz1, hz2, mul_sub, mul_div_assoc', mul_pow, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hτ2, one_mul]
  rw [hscale, norm_mul, norm_pow, Complex.norm_of_nonneg hτ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound (z * (τ : ℂ)) (mul_ne_zero hz hτ') hwR him)
    (sq_nonneg τ)

end ExponentialRationalBounds

/-! ### Second-Order Banach-Space Taylor Integral Remainder -/

section BanachTaylorRemainder

/-- Interval-integral form of the second-order Banach-space Taylor expansion: for any real Banach
space $H$, any $t \in \mathbb{R}$, and $f, f', f'' \colon \mathbb{R} \to H$ with $f' = df/ds$ and
$f'' = df'/ds$ on $\mathrm{uIcc}(0, t)$ such that $s \mapsto (t - s) \cdot f''(s)$ is
interval-integrable on $[0, t]$,
$f(t) = f(0) + t \cdot f'(0) + \int_0^t (t - s) \cdot f''(s)\,ds$. -/
theorem taylor_second_order_intervalIntegral {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (t : ℝ) {f f' f'' : ℝ → H}
    (hf : ∀ s ∈ Set.uIcc 0 t, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.uIcc 0 t, HasDerivAt f' (f'' s) s)
    (h_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) • f'' s) volume 0 t) :
    f t = f 0 + t • f' 0 + ∫ s in (0 : ℝ)..t, (t - s) • f'' s := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u : ℝ ↦ f u + (t - u) • f' u) ((t - s) • f'' s) s := by
    intro s hs
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1 : ℝ) s := (hasDerivAt_id' s).const_sub t
    convert (hf s hs).add (hsub.smul (hf' s hs)) using 1
    rw [neg_one_smul]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h_int
  simp only [sub_self, zero_smul, add_zero, sub_zero] at hftc
  rw [hftc]; abel

/-- Second-order Banach-space Taylor formula with Bochner integral remainder on $(0, t)$: for a
real (hence also complex) Banach space $H$, $t \ge 0$, and $f, f', f'' \colon \mathbb{R} \to H$
with `HasDerivAt f (f' s) s` and `HasDerivAt f' (f'' s) s` on $[0, t]$ and $f''$ continuous on
$[0, t]$,
$f(t) = f(0) + t \cdot f'(0) + \int_{(0, t)} (t - s) \cdot f''(s)\,ds$. -/
theorem taylor_second_order_integral_remainder {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {t : ℝ} (ht : 0 ≤ t) {f f' f'' : ℝ → H}
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc 0 t, HasDerivAt f' (f'' s) s)
    (hf'' : ContinuousOn f'' (Set.Icc 0 t)) :
    f t = f 0 + t • f' 0 + ∫ s in Set.Ioo 0 t, (t - s) • f'' s := by
  have hu : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have h_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) • f'' s) volume 0 t :=
    (hu.symm ▸ (continuous_const.sub continuous_id).continuousOn.smul hf'').intervalIntegrable
  have h := taylor_second_order_intervalIntegral t (hu ▸ hf) (hu ▸ hf') h_int
  rwa [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h

end BanachTaylorRemainder

end NumericalAnalysis
