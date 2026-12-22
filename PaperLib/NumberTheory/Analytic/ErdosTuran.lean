module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.VaalerApproximation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# One-Dimensional Erdős–Turán Discrepancy and Quadratic Nearest-Integer Fourier Series

This module establishes the quantitative one-dimensional Erdős–Turán discrepancy inequality via
Vaaler's extremal sawtooth approximation (`PaperLib.NumberTheory.Analytic.VaalerApproximation`),
its modular progression and Dirichlet-character argument equidistribution specializations, and the
exact absolutely convergent Fourier series and cyclic Parseval correlation of the squared
nearest-integer distance `Real.distInt t ^ 2`:

- **Nearest-integer chord, cosine, and normalized argument bounds**: exact evaluation of
  `Real.distInt` on `[-1/2, 1/2]` and via `Int.fract (t + 1/2)`, lower bounds
  `CircleMethod.four_mul_distInt_le_norm_one_sub_stdExp` (`4 ‖t‖ ≤ ‖1 - e(t)‖`) and
  `Real.eight_mul_distInt_sq_le_one_sub_cos` (`8 ‖t‖² ≤ 1 - cos(2π t)`), and normalized complex
  argument identities `CircleMethod.stdExp_arg_div_two_pi`, `Complex.distInt_arg_div_two_pi`, and
  `Complex.abs_arg_mul_le`.
- **One-dimensional Erdős–Turán discrepancy inequality**: sharp Vaaler and explicit `C = 3`
  exponential-sum discrepancy bounds for centered arcs `Real.distInt (x i - c) ≤ δ` (and `< δ`),
  subintervals modulo `1` via `Int.fract (x i) ∈ I` (`Set.Ioo a b ⊆ I ⊆ Set.Icc a b`, including
  `Set.Ioo a b` and `Set.Icc a b`), and arcs in `(-1/2, 1/2]`.
- **Modular progression and Dirichlet-character specializations**: additive character orthogonality
  on `{0, ..., d - 1}` and `{1, ..., d}`, discrepancy of `{1 ≤ ℓ ≤ d : ‖ℓ m / d‖ ≤ δ}` with
  least-prime-factor vanishing for `K < d.minFac`, and argument equidistribution of
  `DirichletCharacter ℂ q` modulo coprime residues and prime moduli `q`.
- **Quadratic nearest-integer Fourier series**: absolute convergence (`Summable`), `HasSum`, and
  exact `tsum` formulas for `Real.distInt t ^ 2` over `ℕ` (cosines) and `ℤ` (complex exponentials
  and `CircleMethod.stdExp`), unit-interval mean `1 / 12`, and discrete cyclic correlation modulo
  `d`.

## Main declarations

- `Real.distInt_eq_abs_of_abs_le_half`, `Real.eight_mul_distInt_sq_le_one_sub_cos`,
  `CircleMethod.four_mul_distInt_le_norm_one_sub_stdExp`, `Complex.abs_arg_mul_le`: chord/cosine
  bounds and subadditivity of `|Complex.arg|`.
- `CircleMethod.abs_card_filter_distInt_sub_le_erdos_turan_vaaler`,
  `CircleMethod.abs_card_filter_distInt_sub_le_erdos_turan`,
  `CircleMethod.abs_card_filter_fract_mem_le_erdos_turan`,
  `CircleMethod.abs_card_filter_fract_mem_Ioo_le_erdos_turan`,
  `CircleMethod.abs_card_filter_fract_mem_Icc_le_erdos_turan`: 1D Erdős–Turán discrepancy bounds.
- `CircleMethod.abs_card_Icc_filter_distInt_mul_div_le`,
  `CircleMethod.abs_card_Icc_filter_distInt_mul_div_le_of_lt_minFac`,
  `DirichletCharacter.abs_card_coprime_filter_distInt_arg_le`,
  `DirichletCharacter.abs_card_range_filter_abs_arg_le_of_prime`,
  `DirichletCharacter.abs_card_range_filter_arg_mem_le_of_prime`: modular and Dirichlet-character
  argument equidistribution bounds.
- `Real.summable_norm_distInt_sq_fourier`, `Real.summable_distInt_sq_fourier`,
  `Real.distInt_sq_eq_add_tsum_cos`, `Real.distInt_sq_eq_add_tsum_cexp`,
  `CircleMethod.distInt_sq_eq_add_tsum_stdExp`, `Real.integral_zero_one_distInt_sq`,
  `Real.sum_Icc_distInt_sq_sub_correlation`: exact Fourier series and cyclic correlation of
  `Real.distInt t ^ 2`.
-/

public section

/-! ### 1. Nearest-Integer Chord, Cosine, and Normalized Argument Relations -/

namespace Real

/-- On $[-1/2, 1/2]$, the nearest-integer distance coincides with the absolute value. -/
theorem distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : distInt u = |u| := by
  refine le_antisymm (by simpa using distInt_le_abs_sub_int u 0) ?_
  obtain ⟨m, hm⟩ := exists_int_distInt_eq u
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| ≤ |u - m| + |u| := by
      simpa [abs_sub_comm (m : ℝ) u] using abs_sub_le (m : ℝ) u 0
    linarith

/-- Shifted fractional-part representation $\|t\| = |\{t + 1/2\} - 1/2|$ for all
$t \in \mathbb{R}$. -/
theorem distInt_eq_abs_fract_add_half_sub_half (t : ℝ) :
    distInt t = |Int.fract (t + 1 / 2) - 1 / 2| := by
  let m : ℤ := ⌊t + 1 / 2⌋
  have hsub : t - m = Int.fract (t + 1 / 2) - 1 / 2 := by
    dsimp [m]; linarith [Int.fract_add_floor (t + 1 / 2)]
  have habs : |Int.fract (t + 1 / 2) - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.fract_nonneg (t + 1 / 2)],
      by linarith [Int.fract_lt_one (t + 1 / 2)]⟩
  rw [← distInt_sub_intCast t m, hsub, distInt_eq_abs_of_abs_le_half habs]

/-- Trigonometric identity $1 - \cos(2\pi t) = 2 \sin^2(\pi \|t\|)$ for all $t \in \mathbb{R}$. -/
theorem one_sub_cos_two_pi_mul_eq_two_mul_sin_sq_distInt (t : ℝ) :
    1 - Real.cos (2 * Real.pi * t) = 2 * Real.sin (Real.pi * distInt t) ^ 2 := by
  obtain ⟨m, hm⟩ := exists_int_distInt_eq t
  have hcos : Real.cos (2 * Real.pi * t) = Real.cos (2 * (Real.pi * (t - m))) := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * (t - m)) + m * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi (2 * (Real.pi * (t - m))) m
  have hsin : Real.sin (Real.pi * |t - m|) ^ 2 = Real.sin (Real.pi * (t - m)) ^ 2 := by
    rcases abs_choice (t - m) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  rw [hm, hcos, hsin, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * (t - m))]

/-- Quadratic lower bound $8 \|t\|^2 \le 1 - \cos(2\pi t)$ for all $t \in \mathbb{R}$. -/
theorem eight_mul_distInt_sq_le_one_sub_cos (t : ℝ) :
    8 * distInt t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) := by
  have hsq : (4 * distInt t) ^ 2 ≤ ‖CircleMethod.stdExp t - 1‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (distInt_nonneg t))
      (CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one t) 2
  have hexp : CircleMethod.stdExp t =
      ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    rw [CircleMethod.stdExp_def, show (2 * Real.pi * Complex.I * t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hnorm_sq : ‖CircleMethod.stdExp t - 1‖ ^ 2 = 2 * (1 - Real.cos (2 * Real.pi * t)) := by
    rw [hexp, show (((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I - 1) =
        (((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I]
    linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  linarith

private lemma mem_Ioo_iff_distInt_lt_aux {a b u : ℝ} (hu_lo : b - 1 < u) (hu_hi : u < a + 1) :
    u ∈ Set.Ioo a b ↔ distInt (u - (a + b) / 2) < (b - a) / 2 := by
  rw [Set.mem_Ioo]
  constructor
  · rintro ⟨hau, hub⟩
    refine (distInt_le_abs_sub_int _ 0).trans_lt ?_
    rw [Int.cast_zero, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro hlt
    obtain ⟨m, hm⟩ := exists_int_distInt_eq (u - (a + b) / 2)
    rw [hm, abs_lt] at hlt
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hneg | hpos
      · linarith [show (m : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hneg]
      · linarith [show (1 : ℝ) ≤ m by exact_mod_cast hpos]
    subst hm0
    simp only [Int.cast_zero, sub_zero] at hlt
    exact ⟨by linarith, by linarith⟩

/-- Open-interval fractional-part characterization via centered nearest-integer distance for
$0 \le a$ and $b \le 1$. -/
theorem fract_mem_Ioo_iff_distInt_lt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (x : ℝ) :
    Int.fract x ∈ Set.Ioo a b ↔ distInt (x - (a + b) / 2) < (b - a) / 2 := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨fun ⟨h1, h2⟩ ↦ False.elim (not_lt.mpr hba (h1.trans h2)), fun hlt ↦
      False.elim (by linarith [distInt_nonneg (x - (a + b) / 2)])⟩
  have hshift : distInt (x - (a + b) / 2) = distInt (Int.fract x - (a + b) / 2) := by
    rw [show x - (a + b) / 2 = (Int.fract x - (a + b) / 2) + (⌊x⌋ : ℤ) by
      linarith [Int.fract_add_floor x], distInt_add_intCast]
  rw [hshift]
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · by_cases hx0 : Int.fract x = 0
    · rw [hx0]
      simp only [Set.mem_Ioo, not_lt.mpr ha, false_and, zero_sub, distInt_neg]
      have heq : distInt ((a + 1) / 2) = (1 - a) / 2 := by
        rw [← distInt_sub_one, distInt_eq_abs_of_abs_le_half
          (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
        ring
      rw [heq]
      exact ⟨False.elim, fun h ↦ False.elim (lt_irrefl _ h)⟩
    · have hf_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx0)
      exact mem_Ioo_iff_distInt_lt_aux (by linarith) (by linarith [Int.fract_lt_one x])
  · exact mem_Ioo_iff_distInt_lt_aux (by linarith [Int.fract_nonneg x])
      (by linarith [Int.fract_lt_one x])

/-- Open-interval characterization on $(-1/2, 1/2]$ via centered nearest-integer distance for
$-1/2 \le a$ and $b \le 1/2$. -/
theorem mem_Ioo_iff_distInt_lt_of_mem_Ioc {a b u : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ 1 / 2)
    (hu : u ∈ Set.Ioc (-1 / 2) (1 / 2)) :
    u ∈ Set.Ioo a b ↔ distInt (u - (a + b) / 2) < (b - a) / 2 := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨fun ⟨h1, h2⟩ ↦ False.elim (not_lt.mpr hba (h1.trans h2)), fun hlt ↦
      False.elim (by linarith [distInt_nonneg (u - (a + b) / 2)])⟩
  rw [Set.mem_Ioc] at hu
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · simp only [Set.mem_Ioo, not_lt.mpr hb, and_false]
      have heq : distInt (1 / 2 - (-1 / 2 + b) / 2) = (b - -1 / 2) / 2 := by
        rw [← distInt_sub_one,
          distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
          abs_of_nonpos (by linarith)]
        ring
      rw [heq]
      exact ⟨False.elim, fun h ↦ False.elim (lt_irrefl _ h)⟩
    · exact mem_Ioo_iff_distInt_lt_aux (by linarith) (by linarith)
  · exact mem_Ioo_iff_distInt_lt_aux (by linarith) (by linarith)

end Real

namespace CircleMethod

/-- Real part $\mathrm{Re}(e(t)) = \cos(2\pi t)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem re_stdExp (t : ℝ) : (stdExp t).re = Real.cos (2 * Real.pi * t) := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * t : ℂ) =
    ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part $\mathrm{Im}(e(t)) = \sin(2\pi t)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem im_stdExp (t : ℝ) : (stdExp t).im = Real.sin (2 * Real.pi * t) := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * t : ℂ) =
    ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- Chord lower bound $4 \|t\| \le \|1 - e(t)\|$ for all $t \in \mathbb{R}$. -/
theorem four_mul_distInt_le_norm_one_sub_stdExp (t : ℝ) :
    4 * Real.distInt t ≤ ‖1 - stdExp t‖ := by
  rw [norm_sub_rev]
  exact four_mul_distInt_le_norm_stdExp_sub_one t

/-- Real-part lower bound $8 \|t\|^2 \le 1 - \mathrm{Re}(e(t))$ for all $t \in \mathbb{R}$. -/
theorem eight_mul_distInt_sq_le_one_sub_re_stdExp (t : ℝ) :
    8 * Real.distInt t ^ 2 ≤ 1 - (stdExp t).re := by
  rw [re_stdExp]
  exact Real.eight_mul_distInt_sq_le_one_sub_cos t

/-- Reconstruction $e(\arg(z) / (2\pi)) = z$ for every complex number $z$ of unit modulus. -/
theorem stdExp_arg_div_two_pi {z : ℂ} (hz : ‖z‖ = 1) :
    stdExp (Complex.arg z / (2 * Real.pi)) = z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ)) =
      (Complex.arg z : ℂ) * Complex.I := by push_cast; field_simp [hpi]
  rw [stdExp_def, hexp]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

end CircleMethod

namespace Complex

/-- For every $z \in \mathbb{C}$, $\|\arg(z) / (2\pi)\| = |\arg(z)| / (2\pi)$. -/
theorem distInt_arg_div_two_pi (z : ℂ) :
    Real.distInt (Complex.arg z / (2 * Real.pi)) = |Complex.arg z| / (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have habs_arg : |Complex.arg z| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have habs : |Complex.arg z / (2 * Real.pi)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2pi]
    exact (div_le_div_iff₀ h2pi two_pos).mpr (by linarith)
  rw [Real.distInt_eq_abs_of_abs_le_half habs, abs_div, abs_of_pos h2pi]

/-- Subadditivity $|\arg(z w)| \le |\arg(z)| + |\arg(w)|$ of the principal argument on
$\mathbb{C}$. -/
theorem abs_arg_mul_le (z w : ℂ) : |Complex.arg (z * w)| ≤ |Complex.arg z| + |Complex.arg w| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [abs_nonneg]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [abs_nonneg]
  let uz : ℂ := z / ‖z‖
  let uw : ℂ := w / ‖w‖
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have huz_norm : ‖uz‖ = 1 := by
    dsimp [uz]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnz.le, div_self hnz.ne']
  have huw_norm : ‖uw‖ = 1 := by
    dsimp [uw]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnw.le, div_self hnw.ne']
  have huzw_norm : ‖uz * uw‖ = 1 := by rw [norm_mul, huz_norm, huw_norm, mul_one]
  have harg_z : Complex.arg uz = Complex.arg z := by
    dsimp [uz]; rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact Complex.arg_mul_ofReal z (inv_pos.mpr hnz)
  have harg_w : Complex.arg uw = Complex.arg w := by
    dsimp [uw]; rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact Complex.arg_mul_ofReal w (inv_pos.mpr hnw)
  have harg_zw : Complex.arg (uz * uw) = Complex.arg (z * w) := by
    rw [show uz * uw = (z * w) * (((‖z‖ * ‖w‖)⁻¹ : ℝ) : ℂ) by dsimp [uz, uw]; push_cast; ring]
    exact Complex.arg_mul_ofReal (z * w) (inv_pos.mpr (mul_pos hnz hnw))
  have hexp_eq : CircleMethod.stdExp (Complex.arg (uz * uw) / (2 * Real.pi)) =
      CircleMethod.stdExp (Complex.arg uz / (2 * Real.pi) + Complex.arg uw / (2 * Real.pi)) := by
    rw [CircleMethod.stdExp_add, CircleMethod.stdExp_arg_div_two_pi huzw_norm,
      CircleMethod.stdExp_arg_div_two_pi huz_norm, CircleMethod.stdExp_arg_div_two_pi huw_norm]
  have hdist_eq : Real.distInt (Complex.arg (z * w) / (2 * Real.pi)) =
      Real.distInt (Complex.arg z / (2 * Real.pi) + Complex.arg w / (2 * Real.pi)) := by
    rw [← harg_zw, ← harg_z, ← harg_w]
    have hdiv : CircleMethod.stdExp ((Complex.arg (uz * uw) / (2 * Real.pi)) -
        (Complex.arg uz / (2 * Real.pi) + Complex.arg uw / (2 * Real.pi))) = 1 := by
      rw [CircleMethod.stdExp_sub, hexp_eq, div_self (CircleMethod.stdExp_ne_zero _)]
    rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at hdiv
    obtain ⟨m, hm⟩ := hdiv
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hreal : ((Complex.arg (uz * uw) / (2 * Real.pi) -
        (Complex.arg uz / (2 * Real.pi) + Complex.arg uw / (2 * Real.pi)) : ℝ) : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ h2piI (by linear_combination hm)
    rw [show Complex.arg (uz * uw) / (2 * Real.pi) =
        (Complex.arg uz / (2 * Real.pi) + Complex.arg uw / (2 * Real.pi)) + m by
      linarith [Complex.ofReal_inj.mp hreal], Real.distInt_add_intCast]
  have htri := Real.distInt_add_le (Complex.arg z / (2 * Real.pi)) (Complex.arg w / (2 * Real.pi))
  rw [← hdist_eq, distInt_arg_div_two_pi, distInt_arg_div_two_pi, distInt_arg_div_two_pi,
    ← add_div] at htri
  exact (div_le_div_iff_of_pos_right Real.two_pi_pos).mp htri

end Complex

/-! ### 2. One-Dimensional Erdős–Turán Discrepancy Inequality -/

namespace CircleMethod

private lemma eval_distInt_eq_of_even_intCast {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hper : ∀ x (m : ℤ), f (x + m) = f x) (y : ℝ) : f (Real.distInt y) = f y := by
  rw [Real.distInt_def]
  rcases le_or_gt 0 (y - round y) with h | h
  · rw [abs_of_nonneg h, show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]
  · rw [abs_of_neg h, heven, show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring,
      hper]

private lemma abs_sub_vaaler_of_boundary (J : ℕ) {δ y w : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hlt : Real.distInt y < δ → w = 1)
    (hgt : δ < Real.distInt y → w = 0) :
    |w - (2 * δ - vaalerSawtoothDiff J δ y)| ≤ vaalerErrorSum J δ y := by
  rcases lt_trichotomy (Real.distInt y) δ with hy_lt | hy_eq | hy_gt
  · rw [hlt hy_lt]
    simpa [hy_lt.le] using abs_indicator_distInt_sub_vaaler_le J hδ₀ hδ₁ y
  · rw [← eval_distInt_eq_of_even_intCast (vaalerSawtoothDiff_neg_right J δ)
        (vaalerSawtoothDiff_add_intCast_right J δ) y,
      ← eval_distInt_eq_of_even_intCast (vaalerErrorSum_neg_right J δ)
        (vaalerErrorSum_add_intCast_right J δ) y, hy_eq]
    rcases eq_or_lt_of_le hδ₀ with rfl | hδ_pos
    · rw [vaalerSawtoothDiff_zero_mid, vaalerErrorSum_def]
      simp only [mul_zero, sub_zero, neg_zero, vaalerError_zero_right]
      rw [abs_of_nonneg hw₀]; linarith
    rcases eq_or_lt_of_le hδ₁ with rfl | hδ_lt
    · rw [vaalerSawtoothDiff_def, vaalerErrorSum_def]
      simp only [sub_self, vaalerSawtooth_zero_right, vaalerError_zero_right]
      rw [show (-(1 / 2 : ℝ) - 1 / 2) = ((-1 : ℤ) : ℝ) by norm_num, vaalerSawtooth_intCast,
        vaalerError_intCast, show w - (2 * (1 / 2 : ℝ) - (0 - 0)) = -(1 - w) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith
    have hvaal := abs_vaalerSawtooth_sub_periodicBernoulli_le J (2 * δ)
    rw [Asymptotics.periodicBernoulli_one_eq,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hvaal
    have hdiff : vaalerSawtoothDiff J δ δ = vaalerSawtooth J (2 * δ) := by
      rw [vaalerSawtoothDiff_def, sub_self, vaalerSawtooth_zero_right,
        show -δ - δ = -(2 * δ) by ring, vaalerSawtooth_neg]; ring
    have herr : vaalerErrorSum J δ δ = 1 / 2 + vaalerError J (2 * δ) := by
      rw [vaalerErrorSum_def, sub_self, vaalerError_zero_right,
        show -δ - δ = -(2 * δ) by ring, vaalerError_neg]
    rw [hdiff, herr, show w - (2 * δ - vaalerSawtooth J (2 * δ)) =
      (w - 1 / 2) + (vaalerSawtooth J (2 * δ) - (2 * δ - 1 / 2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hvaal)
  · rw [hgt hy_gt]
    simpa [not_le.mpr hy_gt] using abs_indicator_distInt_sub_vaaler_le J hδ₀ hδ₁ y

private lemma sum_erase_zero_Icc_eq_sum_Icc {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℤ → M) :
    ∑ h ∈ (Finset.Icc (-(K : ℤ)) K).erase 0, g h =
      ∑ k ∈ Finset.Icc 1 K, (g k + g (-(k : ℤ))) := by
  let S_pos : Finset ℤ := (Finset.Icc 1 K).image (fun k : ℕ ↦ (k : ℤ))
  let S_neg : Finset ℤ := (Finset.Icc 1 K).image (fun k : ℕ ↦ -(k : ℤ))
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]; intro h hp hn
    simp only [S_pos, S_neg, Finset.mem_image, Finset.mem_Icc] at hp hn
    rcases hp with ⟨k₁, hk₁, rfl⟩; rcases hn with ⟨k₂, hk₂, heq⟩; omega
  have hunion : (Finset.Icc (-(K : ℤ)) K).erase 0 = S_pos ∪ S_neg := by
    ext h
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, S_pos, S_neg, Finset.mem_image]
    exact ⟨fun ⟨hne, hlo, hhi⟩ ↦ (lt_or_gt_of_ne hne).elim
      (fun _ ↦ Or.inr ⟨(-h).toNat, ⟨by omega, by omega⟩, by omega⟩)
      (fun _ ↦ Or.inl ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩),
      fun h' ↦ by rcases h' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), ← Finset.sum_add_distrib]

private lemma norm_sum_stdExp_sub_center {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ℝ) (h : ℤ) :
    ‖∑ i ∈ s, stdExp ((h : ℝ) * (x i - c))‖ = ‖∑ i ∈ s, stdExp ((h : ℝ) * x i)‖ := by
  have hfac : (∑ i ∈ s, stdExp ((h : ℝ) * (x i - c))) =
      stdExp (-((h : ℝ) * c)) * ∑ i ∈ s, stdExp ((h : ℝ) * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← stdExp_add]; ring_nf
  rw [hfac, norm_mul, norm_stdExp, one_mul]

private lemma norm_sum_stdExp_neg_nat {ι : Type*} (s : Finset ι) (x : ι → ℝ) (k : ℕ) :
    ‖∑ i ∈ s, stdExp (((-(k : ℤ) : ℤ) : ℝ) * x i)‖ = ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
  have hconj : (∑ i ∈ s, stdExp (((-(k : ℤ) : ℤ) : ℝ) * x i)) =
      star (∑ i ∈ s, stdExp ((k : ℝ) * x i)) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [star_stdExp, Int.cast_neg, Int.cast_natCast, neg_mul]
  rw [hconj, norm_star]

private lemma erdos_turan_vaaler_of_pointwise {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (c : ℝ)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (K : ℕ)
    (hw : ∀ i ∈ s, |w i - (2 * δ - vaalerSawtoothDiff K δ (x i - c))| ≤
      vaalerErrorSum K δ (x i - c)) :
    |(∑ i ∈ s, w i) - 2 * δ * s.card| ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (min (2 * δ) (1 / (Real.pi * k)) + 1 / ((K : ℝ) + 1)) *
            ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
  have htri1 : |(∑ i ∈ s, w i) - 2 * δ * s.card| ≤
      (∑ i ∈ s, vaalerErrorSum K δ (x i - c)) +
        |∑ i ∈ s, vaalerSawtoothDiff K δ (x i - c)| := by
    rw [show (∑ i ∈ s, w i) - 2 * δ * s.card =
        (∑ i ∈ s, (w i - (2 * δ - vaalerSawtoothDiff K δ (x i - c)))) -
          ∑ i ∈ s, vaalerSawtoothDiff K δ (x i - c) by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring]
    exact (abs_sub _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hw)) le_rfl)
  have hdiff_bound : |∑ i ∈ s, vaalerSawtoothDiff K δ (x i - c)| ≤
      2 * ∑ k ∈ Finset.Icc 1 K,
        min (2 * δ) (1 / (Real.pi * k)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
    have hc : |∑ i ∈ s, vaalerSawtoothDiff K δ (x i - c)| =
        ‖∑ i ∈ s, (vaalerSawtoothDiff K δ (x i - c) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    have hexp : (∑ i ∈ s, (vaalerSawtoothDiff K δ (x i - c) : ℂ)) =
        ∑ h ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
          vaalerDiffCoeff K δ h * ∑ i ∈ s, stdExp ((h : ℝ) * (x i - c)) := by
      simp_rw [vaalerSawtoothDiff_eq_sum_stdExp, Finset.mul_sum]; exact Finset.sum_comm
    rw [hc, hexp]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_erase_zero_Icc_eq_sum_Icc, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    rw [norm_mul, norm_mul, vaalerDiffCoeff_neg, norm_sum_stdExp_sub_center,
      norm_sum_stdExp_sub_center, norm_sum_stdExp_neg_nat, Int.cast_natCast, ← add_mul,
      ← two_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) zero_le_two
    simpa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
      norm_vaalerDiffCoeff_le K hδ₀ hk_ne
  have herr_bound : ∑ i ∈ s, vaalerErrorSum K δ (x i - c) ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (1 / ((K : ℝ) + 1)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
    have herr_nn : 0 ≤ ∑ i ∈ s, vaalerErrorSum K δ (x i - c) :=
      Finset.sum_nonneg fun i _ ↦ vaalerErrorSum_nonneg K δ (x i - c)
    have hc : ∑ i ∈ s, vaalerErrorSum K δ (x i - c) =
        ‖∑ i ∈ s, (vaalerErrorSum K δ (x i - c) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg herr_nn]
    have hexp : (∑ i ∈ s, (vaalerErrorSum K δ (x i - c) : ℂ)) =
        (s.card : ℂ) / ((K : ℂ) + 1) +
          ∑ h ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
            vaalerErrorSumCoeff K δ h * ∑ i ∈ s, stdExp ((h : ℝ) * (x i - c)) := by
      simp_rw [vaalerErrorSum_eq_inv_add_sum_stdExp, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hlead : ‖(s.card : ℂ) / ((K : ℂ) + 1)‖ = (s.card : ℝ) / ((K : ℝ) + 1) := by
      rw [show ((K : ℂ) + 1) = (((K : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hc, hexp]
    refine (norm_add_le _ _).trans ?_
    rw [hlead]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
    rw [sum_erase_zero_Icc_eq_sum_Icc, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, norm_mul, vaalerErrorSumCoeff_neg, norm_sum_stdExp_sub_center,
      norm_sum_stdExp_sub_center, norm_sum_stdExp_neg_nat, Int.cast_natCast, ← add_mul,
      ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_vaalerErrorSumCoeff_le K δ k) (norm_nonneg _))
      zero_le_two
  have hcomb : (2 * ∑ k ∈ Finset.Icc 1 K,
        (1 / ((K : ℝ) + 1)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) +
      (2 * ∑ k ∈ Finset.Icc 1 K,
        min (2 * δ) (1 / (Real.pi * k)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) =
      2 * ∑ k ∈ Finset.Icc 1 K,
        (min (2 * δ) (1 / (Real.pi * k)) + 1 / ((K : ℝ) + 1)) *
          ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  linarith

private lemma vaaler_rhs_le_three {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ : ℝ) (K : ℕ) :
    (s.card : ℝ) / ((K : ℝ) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (min (2 * δ) (1 / (Real.pi * k)) + 1 / ((K : ℝ) + 1)) *
            ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        3 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
  have hk_le : (k : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (k : ℝ) ≤ K from Nat.cast_le.mpr hk.2]
  have hmin : min (2 * δ) (1 / (Real.pi * k)) ≤ (1 / 2 : ℝ) * (1 / (k : ℝ)) := by
    refine (min_le_right _ _).trans ?_
    rw [one_div_mul_one_div, one_div_le_one_div (mul_pos Real.pi_pos hk_pos) (by positivity)]
    nlinarith [Real.two_le_pi]
  have hK1 : 1 / ((K : ℝ) + 1) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hk_le
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right
    (show 2 * (min (2 * δ) (1 / (Real.pi * k)) + 1 / ((K : ℝ) + 1)) ≤ 3 * (1 / (k : ℝ)) by
      linarith)
    (norm_nonneg _)

/-- **Sharp Vaaler 1D Erdős–Turán inequality for centered nearest-integer arcs**: for any finite
index set `s`, sequence `x : ι → ℝ`, center `c : ℝ`, radius `0 ≤ δ ≤ 1/2`, and degree `K : ℕ`. -/
theorem abs_card_filter_distInt_sub_le_erdos_turan_vaaler {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (c : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |(((s.filter fun i ↦ Real.distInt (x i - c) ≤ δ).card : ℝ) - 2 * δ * s.card)| ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (min (2 * δ) (1 / (Real.pi * k)) + 1 / ((K : ℝ) + 1)) *
            ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
  rw [show ((s.filter fun i ↦ Real.distInt (x i - c) ≤ δ).card : ℝ) =
      ∑ i ∈ s, if Real.distInt (x i - c) ≤ δ then (1 : ℝ) else 0 by simp [Finset.sum_boole]]
  exact erdos_turan_vaaler_of_pointwise s x
    (fun i ↦ if Real.distInt (x i - c) ≤ δ then (1 : ℝ) else 0) c hδ₀ K
    fun i _ ↦ abs_indicator_distInt_sub_vaaler_le K hδ₀ hδ₁ (x i - c)

/-- **1D Erdős–Turán discrepancy inequality for centered nearest-integer arcs**: explicit constant
`3` bound valid for all `0 ≤ δ ≤ 1/2` and all `K : ℕ`. -/
theorem abs_card_filter_distInt_sub_le_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |(((s.filter fun i ↦ Real.distInt (x i - c) ≤ δ).card : ℝ) - 2 * δ * s.card)| ≤
      3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) := by
  have h1 := (abs_card_filter_distInt_sub_le_erdos_turan_vaaler s x c hδ₀ hδ₁ K).trans
    (vaaler_rhs_le_three s x δ K)
  linarith [show (0 : ℝ) ≤ (s.card : ℝ) / ((K : ℝ) + 1) by positivity]

/-- Origin-centered (`c = 0`) 1D Erdős–Turán discrepancy bound for `Real.distInt (x i) ≤ δ`. -/
theorem abs_card_filter_distInt_le_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |(((s.filter fun i ↦ Real.distInt (x i) ≤ δ).card : ℝ) - 2 * δ * s.card)| ≤
      3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) := by
  simpa using abs_card_filter_distInt_sub_le_erdos_turan s x 0 hδ₀ hδ₁ K

/-- Strict-arc (`Real.distInt (x i - c) < δ`) 1D Erdős–Turán discrepancy inequality. -/
theorem abs_card_filter_distInt_lt_sub_le_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (c : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |(((s.filter fun i ↦ Real.distInt (x i - c) < δ).card : ℝ) - 2 * δ * s.card)| ≤
      3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) := by
  have hvaal : |(((s.filter fun i ↦ Real.distInt (x i - c) < δ).card : ℝ) - 2 * δ * s.card)| ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        3 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
    rw [show ((s.filter fun i ↦ Real.distInt (x i - c) < δ).card : ℝ) =
      ∑ i ∈ s, if Real.distInt (x i - c) < δ then (1 : ℝ) else 0 by simp [Finset.sum_boole]]
    refine (erdos_turan_vaaler_of_pointwise s x
      (fun i ↦ if Real.distInt (x i - c) < δ then (1 : ℝ) else 0) c hδ₀ K fun i _ ↦ ?_).trans
      (vaaler_rhs_le_three s x δ K)
    exact abs_sub_vaaler_of_boundary K hδ₀ hδ₁ (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num) (fun h ↦ by simp [h]) (fun h ↦ by simp [not_lt.mpr h.le])
  linarith [show (0 : ℝ) ≤ (s.card : ℝ) / ((K : ℝ) + 1) by positivity]

/-- **Sharp Vaaler 1D Erdős–Turán inequality for subintervals of `[0, 1]`**: valid for every set
`I` sandwiched between `Set.Ioo a b` and `Set.Icc a b` (`0 ≤ a ≤ b ≤ 1`) and every `K : ℕ`. -/
theorem abs_card_filter_fract_mem_le_erdos_turan_vaaler {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (I : Set ℝ) [DecidablePred (· ∈ I)]
    (hIoo : Set.Ioo a b ⊆ I) (hIcc : I ⊆ Set.Icc a b) (K : ℕ) :
    |(((s.filter fun i ↦ Int.fract (x i) ∈ I).card : ℝ) - (b - a) * s.card)| ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (min (b - a) (1 / (Real.pi * k)) + 1 / ((K : ℝ) + 1)) *
            ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖ := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  rw [show ((s.filter fun i ↦ Int.fract (x i) ∈ I).card : ℝ) =
      ∑ i ∈ s, if Int.fract (x i) ∈ I then (1 : ℝ) else 0 by simp [Finset.sum_boole],
    show b - a = 2 * δ by dsimp [δ]; ring]
  refine erdos_turan_vaaler_of_pointwise s x
    (fun i ↦ if Int.fract (x i) ∈ I then (1 : ℝ) else 0) c hδ₀ K fun i _ ↦ ?_
  refine abs_sub_vaaler_of_boundary K hδ₀ hδ₁ (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num) (fun hlt ↦ ?_) (fun hgt ↦ ?_)
  · exact ite_eq_left_iff.mpr fun hn ↦
      False.elim (hn (hIoo ((Real.fract_mem_Ioo_iff_distInt_lt ha hb (x i)).mpr hlt)))
  · refine ite_eq_right_iff.mpr fun hmem ↦ False.elim ?_
    obtain ⟨hlo, hhi⟩ := hIcc hmem
    have hshift : Real.distInt (x i - c) = Real.distInt (Int.fract (x i) - c) := by
      rw [show x i - c = (Int.fract (x i) - c) + (⌊x i⌋ : ℤ) by
        linarith [Int.fract_add_floor (x i)], Real.distInt_add_intCast]
    have hle : Real.distInt (x i - c) ≤ δ := by
      rw [hshift]
      refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_le]
      exact ⟨by dsimp [c, δ]; linarith, by dsimp [c, δ]; linarith⟩
    linarith

/-- **1D Erdős–Turán discrepancy inequality for subintervals of `[0, 1]`**: explicit constant `3`
bound for any `I` with `Set.Ioo a b ⊆ I ⊆ Set.Icc a b` (`0 ≤ a ≤ b ≤ 1`) and any `K : ℕ`. -/
theorem abs_card_filter_fract_mem_le_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (I : Set ℝ) [DecidablePred (· ∈ I)]
    (hIoo : Set.Ioo a b ⊆ I) (hIcc : I ⊆ Set.Icc a b) (K : ℕ) :
    |(((s.filter fun i ↦ Int.fract (x i) ∈ I).card : ℝ) - (b - a) * s.card)| ≤
      3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) := by
  have h1 := abs_card_filter_fract_mem_le_erdos_turan_vaaler s x ha hab hb I hIoo hIcc K
  have h2 := vaaler_rhs_le_three s x ((b - a) / 2) K
  rw [show 2 * ((b - a) / 2) = b - a by ring] at h2
  linarith [show (0 : ℝ) ≤ (s.card : ℝ) / ((K : ℝ) + 1) by positivity]

/-- **1D Erdős–Turán discrepancy inequality for open intervals `Set.Ioo a b ⊆ [0, 1]`**. -/
theorem abs_card_filter_fract_mem_Ioo_le_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (K : ℕ) :
    |(((s.filter fun i ↦ Int.fract (x i) ∈ Set.Ioo a b).card : ℝ) - (b - a) * s.card)| ≤
      3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) :=
  abs_card_filter_fract_mem_le_erdos_turan s x ha hab hb (Set.Ioo a b) Set.Subset.rfl
    Set.Ioo_subset_Icc_self K

/-- **1D Erdős–Turán discrepancy inequality for closed intervals `Set.Icc a b ⊆ [0, 1]`**. -/
theorem abs_card_filter_fract_mem_Icc_le_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (K : ℕ) :
    |(((s.filter fun i ↦ Int.fract (x i) ∈ Set.Icc a b).card : ℝ) - (b - a) * s.card)| ≤
      3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * x i)‖) :=
  abs_card_filter_fract_mem_le_erdos_turan s x ha hab hb (Set.Icc a b) Set.Ioo_subset_Icc_self
    Set.Subset.rfl K

/-- **1D Erdős–Turán discrepancy inequality for sequences valued in `(-1/2, 1/2]`**: valid for any
`I` with `Set.Ioo a b ⊆ I ⊆ Set.Icc a b` (`-1/2 ≤ a ≤ b ≤ 1/2`) and any `K : ℕ`. -/
theorem abs_card_filter_mem_le_erdos_turan_of_mem_Ioc {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, u i ∈ Set.Ioc (-1 / 2) (1 / 2))
    {a b : ℝ} (ha : -1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (I : Set ℝ) [DecidablePred (· ∈ I)] (hIoo : Set.Ioo a b ⊆ I) (hIcc : I ⊆ Set.Icc a b)
    (K : ℕ) :
    |(((s.filter fun i ↦ u i ∈ I).card : ℝ) - (b - a) * s.card)| ≤
      (s.card : ℝ) / ((K : ℝ) + 1) +
        3 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * ‖∑ i ∈ s, stdExp ((k : ℝ) * u i)‖ := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  rw [show ((s.filter fun i ↦ u i ∈ I).card : ℝ) =
      ∑ i ∈ s, if u i ∈ I then (1 : ℝ) else 0 by simp [Finset.sum_boole],
    show b - a = 2 * δ by dsimp [δ]; ring]
  refine (erdos_turan_vaaler_of_pointwise s u (fun i ↦ if u i ∈ I then (1 : ℝ) else 0) c hδ₀ K
    fun i hi ↦ ?_).trans (vaaler_rhs_le_three s u δ K)
  refine abs_sub_vaaler_of_boundary K hδ₀ hδ₁ (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num) (fun hlt ↦ ?_) (fun hgt ↦ ?_)
  · exact ite_eq_left_iff.mpr fun hn ↦
      False.elim (hn (hIoo ((Real.mem_Ioo_iff_distInt_lt_of_mem_Ioc ha hb (hu i hi)).mpr hlt)))
  · refine ite_eq_right_iff.mpr fun hmem ↦ False.elim ?_
    obtain ⟨hlo, hhi⟩ := hIcc hmem
    have hle : Real.distInt (u i - c) ≤ δ := by
      refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_le]
      exact ⟨by dsimp [c, δ]; linarith, by dsimp [c, δ]; linarith⟩
    linarith

/-! ### 3. Modular Progression Discrepancy and Least-Prime-Factor Vanishing -/

/-- Orthogonality of `CircleMethod.stdExp` over `Finset.range d` for all `d : ℕ` and `a : ℤ`. -/
theorem sum_range_stdExp_int_mul_div (d : ℕ) (a : ℤ) :
    ∑ ℓ ∈ Finset.range d, stdExp (((ℓ : ℝ) * (a : ℝ)) / d) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have : NeZero d := ⟨hd⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp_rw [mul_div_assoc, stdExp_nat_mul]
  by_cases hdvd : (d : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have h1 : ∀ x : ℕ, stdExp ((((d : ℤ) * q : ℤ) : ℝ) / d) ^ x = 1 := fun x ↦ by
      rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hd_ne, stdExp_intCast, one_pow]
    simp_rw [h1]
    simp
  · simp only [hdvd, ↓reduceIte]
    have hne1 : stdExp ((a : ℝ) / d) ≠ 1 := by
      rw [stdExp_div_eq_stdAddChar]
      intro h1
      rw [← (ZMod.stdAddChar (N := d)).map_zero_eq_one] at h1
      exact hdvd (ZMod.intCast_zmod_eq_zero_iff_dvd a d |>.mp (ZMod.injective_stdAddChar h1))
    rw [geom_sum_eq hne1, ← stdExp_nat_mul, mul_div_cancel₀ _ hd_ne, stdExp_intCast, sub_self,
      zero_div]

/-- Orthogonality of `CircleMethod.stdExp` over `Finset.Icc 1 d` for all `d : ℕ` and `a : ℤ`. -/
theorem sum_Icc_stdExp_int_mul_div (d : ℕ) (a : ℤ) :
    ∑ ℓ ∈ Finset.Icc 1 d, stdExp (((ℓ : ℝ) * (a : ℝ)) / d) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc : Finset.Icc 1 d = insert d (Finset.Ico 1 d) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [← sum_range_stdExp_int_mul_div, hIcc, hrange,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [mul_div_cancel_left₀ _ hd_ne]

/-- Discrepancy of `{1 ≤ ℓ ≤ d : ‖ℓ m / d - c‖ ≤ δ}` in terms of divisors `d ∣ k m`. -/
theorem abs_card_Icc_filter_distInt_mul_div_le (d : ℕ) (m : ℤ) (c : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |((((Finset.Icc 1 d).filter fun ℓ : ℕ ↦
          Real.distInt (((ℓ : ℝ) * (m : ℝ)) / d - c) ≤ δ).card : ℝ) - 2 * δ * d)| ≤
      (d : ℝ) / ((K : ℝ) + 1) +
        3 * d * ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ (d : ℤ) ∣ (k : ℤ) * m),
          (1 / (k : ℝ)) := by
  have hvaal := (abs_card_filter_distInt_sub_le_erdos_turan_vaaler (Finset.Icc 1 d)
    (fun ℓ : ℕ ↦ ((ℓ : ℝ) * (m : ℝ)) / d) c hδ₀ hδ₁ K).trans
    (vaaler_rhs_le_three (Finset.Icc 1 d) (fun ℓ : ℕ ↦ ((ℓ : ℝ) * (m : ℝ)) / d) δ K)
  rw [show (Finset.Icc 1 d).card = d by simp] at hvaal
  refine hvaal.trans (add_le_add le_rfl ?_)
  have hsum : (∑ k ∈ Finset.Icc 1 K,
        (1 / (k : ℝ)) * ‖∑ ℓ ∈ Finset.Icc 1 d, stdExp ((k : ℝ) * (((ℓ : ℝ) * (m : ℝ)) / d))‖) =
      (d : ℝ) * ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ (d : ℤ) ∣ (k : ℤ) * m),
        (1 / (k : ℝ)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : (∑ ℓ ∈ Finset.Icc 1 d, stdExp ((k : ℝ) * (((ℓ : ℝ) * (m : ℝ)) / d))) =
        ∑ ℓ ∈ Finset.Icc 1 d, stdExp (((ℓ : ℝ) * (((k : ℤ) * m : ℤ) : ℝ)) / d) :=
      Finset.sum_congr rfl fun ℓ _ ↦ by push_cast; ring_nf
    rw [hexp, sum_Icc_stdExp_int_mul_div]
    split_ifs <;> simp [mul_comm]
  rw [hsum]; linarith

/-- Sharp `d / (K + 1)` discrepancy bound for `{1 ≤ ℓ ≤ d : ‖ℓ m / d - c‖ ≤ δ}` whenever no
`1 ≤ k ≤ K` satisfies `d ∣ k m`. -/
theorem abs_card_Icc_filter_distInt_mul_div_le_of_not_dvd (d : ℕ) (m : ℤ) (c : ℝ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ)
    (hndvd : ∀ k ∈ Finset.Icc 1 K, ¬ ((d : ℤ) ∣ (k : ℤ) * m)) :
    |((((Finset.Icc 1 d).filter fun ℓ : ℕ ↦
          Real.distInt (((ℓ : ℝ) * (m : ℝ)) / d - c) ≤ δ).card : ℝ) - 2 * δ * d)| ≤
      (d : ℝ) / ((K : ℝ) + 1) := by
  simpa [Finset.filter_eq_empty_iff.mpr hndvd] using
    abs_card_Icc_filter_distInt_mul_div_le d m c hδ₀ hδ₁ K

/-- Least-prime-factor (`Nat.minFac`) vanishing specialization: for `2 ≤ d`, `¬ (d : ℤ) ∣ m`, and
`K < d.minFac`, the discrepancy of `{1 ≤ ℓ ≤ d : ‖ℓ m / d‖ ≤ δ}` is at most `d / (K + 1)`. -/
theorem abs_card_Icc_filter_distInt_mul_div_le_of_lt_minFac {d : ℕ} (hd : 2 ≤ d) {m : ℤ}
    (hm : ¬ ((d : ℤ) ∣ m)) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) {K : ℕ}
    (hK : K < d.minFac) :
    |((((Finset.Icc 1 d).filter fun ℓ : ℕ ↦
          Real.distInt (((ℓ : ℝ) * (m : ℝ)) / d) ≤ δ).card : ℝ) - 2 * δ * d)| ≤
      (d : ℝ) / ((K : ℝ) + 1) := by
  simpa using abs_card_Icc_filter_distInt_mul_div_le_of_not_dvd d m 0 hδ₀ hδ₁ K fun k hk hdvd ↦ by
    rw [Finset.mem_Icc] at hk
    have hd_ndvd_abs : ¬ d ∣ m.natAbs := fun h ↦ hm (Int.ofNat_dvd_left.mpr h)
    let g : ℕ := Nat.gcd d m.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m.natAbs (by omega)
    let r : ℕ := d / g
    have hr_mul : r * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m.natAbs)
    have hr_ne_one : r ≠ 1 := fun hr1 ↦ by
      rw [hr1, one_mul] at hr_mul
      exact hd_ndvd_abs (hr_mul ▸ Nat.gcd_dvd_right d m.natAbs)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
      rw [hr0, zero_mul] at hr_mul; omega
    have hmin_le_r : d.minFac ≤ r :=
      (Nat.minFac_le_of_dvd (Nat.minFac_prime hr_ne_one).two_le
        ((Nat.minFac_dvd r).trans ⟨g, hr_mul.symm⟩)).trans (Nat.minFac_le hr_pos)
    have hd_dvd_km : d ∣ k * m.natAbs := by
      have h1 : d ∣ (k * m : ℤ).natAbs := Int.ofNat_dvd_left.mp hdvd
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hm_mul : (m.natAbs / g) * g = m.natAbs :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right d m.natAbs)
    have hr_dvd_ks : r ∣ k * (m.natAbs / g) := by
      rcases hd_dvd_km with ⟨q, hq⟩
      refine ⟨q, Nat.eq_of_mul_eq_mul_right hg_pos ?_⟩
      calc k * (m.natAbs / g) * g = k * ((m.natAbs / g) * g) := by ring
        _ = d * q := by rw [hm_mul, hq]
        _ = r * q * g := by rw [← hr_mul]; ring
    have hr_le_k : r ≤ k :=
      Nat.le_of_dvd hk.1 ((Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right hr_dvd_ks)
    exact absurd (hmin_le_r.trans (hr_le_k.trans hk.2)) (not_le.mpr hK)

/-- Non-vacuity witness for `CircleMethod.abs_card_Icc_filter_distInt_mul_div_le_of_lt_minFac` at
`d = 5`, `m = 1`, `δ = 1 / 4`, and `K = 4`. -/
theorem exists_nontrivial_distInt_mul_div_discrepancy :
    ∃ (d K : ℕ) (m : ℤ), 2 ≤ d ∧ ¬ ((d : ℤ) ∣ m) ∧ K < d.minFac ∧
      0 < ((Finset.Icc 1 d).filter
        fun ℓ : ℕ ↦ Real.distInt (((ℓ : ℝ) * (m : ℝ)) / d) ≤ 1 / 4).card ∧
      |((((Finset.Icc 1 d).filter fun ℓ : ℕ ↦
          Real.distInt (((ℓ : ℝ) * (m : ℝ)) / d) ≤ 1 / 4).card : ℝ) -
          2 * (1 / 4 : ℝ) * d)| ≤ (d : ℝ) / ((K : ℝ) + 1) := by
  refine ⟨5, 4, 1, by norm_num, by omega,
    by rw [Nat.Prime.minFac_eq Nat.prime_five]; omega, ?_, ?_⟩
  · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    rw [Nat.cast_one, Int.cast_one, mul_one, Nat.cast_ofNat,
      Real.distInt_eq_abs_of_abs_le_half (by norm_num)]
    norm_num
  · exact abs_card_Icc_filter_distInt_mul_div_le_of_lt_minFac (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by rw [Nat.Prime.minFac_eq Nat.prime_five]; omega)

end CircleMethod

/-! ### 4. Argument Equidistribution of Dirichlet Characters of Given Order -/

namespace DirichletCharacter

private lemma harmonic_sum_le_two_mul_log (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 / (j : ℝ)) ≤ 2 * Real.log (1 + (M : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hM1 : (0 : ℝ) < 1 + (M : ℝ) := by positivity
    have hM2 : (0 : ℝ) < 1 + ((M + 1 : ℕ) : ℝ) := by positivity
    have hlog_inv := Real.log_le_sub_one_of_pos (div_pos hM1 hM2)
    rw [Real.log_div hM1.ne' hM2.ne', show (1 + (M : ℝ)) / (1 + ((M + 1 : ℕ) : ℝ)) - 1 =
      -(1 / (1 + ((M + 1 : ℕ) : ℝ))) by push_cast; field_simp [hM2.ne']; ring] at hlog_inv
    have hle2 : 1 / ((M + 1 : ℕ) : ℝ) ≤ 2 * (1 / (1 + ((M + 1 : ℕ) : ℝ))) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hM2]; push_cast; linarith
    linarith

private lemma sum_dvd_inv_le_two_mul_log_div {d : ℕ} (hd : 0 < d) (K : ℕ) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ d ∣ k), (1 / (k : ℝ)) ≤
      2 * Real.log (1 + ((K / d : ℕ) : ℝ)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbij : ((Finset.Icc 1 K).filter (fun k ↦ d ∣ k)) =
      (Finset.Icc 1 (K / d)).image (fun j ↦ d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkK⟩, ⟨j, rfl⟩⟩
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by rw [hj0, mul_zero] at hk1; omega
      exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le hd).mpr ((mul_comm j d).trans_le hkK)⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
      exact ⟨⟨hj1.trans (Nat.le_mul_of_pos_left j hd),
        (mul_comm d j).trans_le ((Nat.le_div_iff_mul_le hd).mp hjM)⟩, dvd_mul_right d j⟩
  rw [hbij, Finset.sum_image (fun j₁ _ j₂ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h),
    show (∑ j ∈ Finset.Icc 1 (K / d), (1 / ((d * j : ℕ) : ℝ))) =
      (1 / (d : ℝ)) * ∑ j ∈ Finset.Icc 1 (K / d), (1 / (j : ℝ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring,
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (harmonic_sum_le_two_mul_log (K / d)) hd_pos.le

/-- Exact character-power sum over coprime residue classes modulo `q`: equals `φ(q)` when
`orderOf χ ∣ k` and `0` otherwise. -/
theorem sum_coprime_pow_eq_ite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) :
    ∑ n ∈ (Finset.range q).filter q.Coprime, (χ n) ^ k =
      if orderOf χ ∣ k then (Nat.totient q : ℂ) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Nat.totient_eq_card_coprime q]
  have hsub : ∑ n ∈ (Finset.range q).filter q.Coprime, (χ n) ^ k =
      ∑ n ∈ Finset.range q, (χ n) ^ k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hncop ↦ ?_
    simp only [Finset.mem_filter] at hncop
    have hnu : ¬ IsUnit (n : ZMod q) := fun hu ↦
      hncop ⟨hn, ((ZMod.isUnit_iff_coprime n q).mp hu).symm⟩
    rw [MulChar.map_nonunit χ hnu, zero_pow hk]
  have hzmod : ∑ n ∈ Finset.range q, (χ n) ^ k = ∑ x : ZMod q, (χ ^ k) x := by
    simp_rw [← χ.pow_apply' hk]
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have h1 := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  rw [hsub, hzmod]
  by_cases hdvd : orderOf χ ∣ k
  · simp only [hdvd, ↓reduceIte, orderOf_dvd_iff_pow_eq_one.mp hdvd]
    classical
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · simp only [hdvd, ↓reduceIte]
    exact MulChar.sum_eq_zero_of_ne_one fun h1 ↦ hdvd (orderOf_dvd_iff_pow_eq_one.mpr h1)

private lemma norm_sum_coprime_stdExp_arg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) :
    ‖∑ n ∈ (Finset.range q).filter q.Coprime,
        CircleMethod.stdExp ((k : ℝ) * (Complex.arg (χ n) / (2 * Real.pi)))‖ =
      if orderOf χ ∣ k then (Nat.totient q : ℝ) else 0 := by
  have heq : (∑ n ∈ (Finset.range q).filter q.Coprime,
        CircleMethod.stdExp ((k : ℝ) * (Complex.arg (χ n) / (2 * Real.pi)))) =
      ∑ n ∈ (Finset.range q).filter q.Coprime, (χ n) ^ k := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn.2.symm
    have hnorm : ‖χ n‖ = 1 := by
      have hpow : (χ n) ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← map_pow, ← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
          Units.val_one, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
    rw [CircleMethod.stdExp_nat_mul, CircleMethod.stdExp_arg_div_two_pi hnorm]
  rw [heq, sum_coprime_pow_eq_ite]
  split_ifs <;> simp

private lemma coprime_erdos_turan_rhs_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (K : ℕ) :
    (((Finset.range q).filter q.Coprime).card : ℝ) / ((K : ℝ) + 1) +
        3 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
          ‖∑ n ∈ (Finset.range q).filter q.Coprime,
            CircleMethod.stdExp ((k : ℝ) * (Complex.arg (χ n) / (2 * Real.pi)))‖ ≤
      (Nat.totient q : ℝ) *
        (1 / ((K : ℝ) + 1) +
          6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  rw [(Nat.totient_eq_card_coprime q).symm]
  have hsum : (∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
        ‖∑ n ∈ (Finset.range q).filter q.Coprime,
          CircleMethod.stdExp ((k : ℝ) * (Complex.arg (χ n) / (2 * Real.pi)))‖) =
      (Nat.totient q : ℝ) * ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ orderOf χ ∣ k),
        (1 / (k : ℝ)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_sum_coprime_stdExp_arg χ k]
    split_ifs <;> ring
  rw [hsum]
  have hmul := mul_le_mul_of_nonneg_left
    (sum_dvd_inv_le_two_mul_log_div (MulChar.orderOf_pos χ) K)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 3) (Nat.cast_nonneg (Nat.totient q)))
  linarith [show (Nat.totient q : ℝ) / ((K : ℝ) + 1) =
      (Nat.totient q : ℝ) * (1 / ((K : ℝ) + 1)) by ring,
    show 3 * (Nat.totient q : ℝ) *
        (2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) =
      (Nat.totient q : ℝ) *
        (6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) by ring]

/-- Coprime-residue argument equidistribution for any `χ : DirichletCharacter ℂ q` (`[NeZero q]`):
bounds the discrepancy of `{n < q : gcd(q, n) = 1 ∧ ‖arg(χ n)/(2π) - c‖ ≤ δ}`. -/
theorem abs_card_coprime_filter_distInt_arg_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |(((((Finset.range q).filter q.Coprime).filter fun n : ℕ ↦
          Real.distInt (Complex.arg (χ n) / (2 * Real.pi) - c) ≤ δ).card : ℝ) -
        2 * δ * Nat.totient q)| ≤
      (Nat.totient q : ℝ) *
        (1 / ((K : ℝ) + 1) +
          6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  let s := (Finset.range q).filter q.Coprime
  have hcard : s.card = Nat.totient q := (Nat.totient_eq_card_coprime q).symm
  have hvaal := (CircleMethod.abs_card_filter_distInt_sub_le_erdos_turan_vaaler s
    (fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi)) c hδ₀ hδ₁ K).trans
    (CircleMethod.vaaler_rhs_le_three s (fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi)) δ K)
  rw [← hcard]
  exact hvaal.trans (coprime_erdos_turan_rhs_le χ K)

private lemma prime_zero_defect_le {q : ℕ} (hp : q.Prime) (χ : DirichletCharacter ℂ q) (K : ℕ)
    (P : ℕ → Prop) [DecidablePred P] {len : ℝ} (hlen₀ : 0 ≤ len) (hlen₁ : len ≤ 1)
    (hcop : |(((((Finset.range q).filter q.Coprime).filter P).card : ℝ) -
        len * Nat.totient q)| ≤
      (Nat.totient q : ℝ) *
        (1 / ((K : ℝ) + 1) +
          6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ))) :
    |((((Finset.range q).filter P).card : ℝ) - len * q)| ≤
      (q : ℝ) *
        (2 / ((K : ℝ) + 1) +
          8 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  have : NeZero q := ⟨hp.ne_zero⟩
  have hq2 : 2 ≤ q := hp.two_le
  let s : Finset ℕ := (Finset.range q).filter q.Coprime
  have hs_eq : s = Finset.Ico 1 q := by
    ext n; simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    refine ⟨fun ⟨hnq, hc⟩ ↦ ⟨?_, hnq⟩, fun ⟨hn1, hnq⟩ ↦
      ⟨hnq, hp.coprime_iff_not_dvd.mpr fun hdvd ↦ not_le.mpr hnq (Nat.le_of_dvd hn1 hdvd)⟩⟩
    by_contra hn0; have h0 : n = 0 := by omega
    rw [h0, Nat.coprime_zero_right] at hc; omega
  have hrange : Finset.range q = insert 0 s := by
    rw [hs_eq]; ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not_mem : 0 ∉ s := by rw [hs_eq]; simp
  have hcard_split : (((Finset.range q).filter P).card : ℝ) =
      ((s.filter P).card : ℝ) + (if P 0 then (1 : ℝ) else 0) := by
    rw [hrange, Finset.filter_insert]
    split_ifs with hP0
    · rw [Finset.card_insert_of_notMem (by simp [h0_not_mem]), Nat.cast_add, Nat.cast_one]
    · simp
  have htot : (Nat.totient q : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub (by omega)]; simp
  have hdiff : (((Finset.range q).filter P).card : ℝ) - len * q =
      (((s.filter P).card : ℝ) - len * Nat.totient q) +
        ((if P 0 then (1 : ℝ) else 0) - len) := by rw [hcard_split, htot]; ring
  have hdef_le_one : |(if P 0 then (1 : ℝ) else 0) - len| ≤ 1 := by
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_pos : 0 < orderOf χ := MulChar.orderOf_pos χ
  have hd_le_q : orderOf χ ≤ q - 1 := by
    have hdvd : orderOf χ ∣ Fintype.card (ZMod q)ˣ :=
      orderOf_dvd_of_pow_eq_one (MulChar.pow_card_eq_one χ)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd
    exact Nat.le_of_dvd (by omega) hdvd
  have h1_le_arg : (1 : ℝ) ≤ 1 + ((K / orderOf χ : ℕ) : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((K / orderOf χ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) := Real.log_nonneg h1_le_arg
  have hone_le : 1 ≤ (q : ℝ) * (1 / ((K : ℝ) + 1) +
      2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
    by_cases hKd : K < orderOf χ
    · have h1 : 1 ≤ (q : ℝ) * (1 / ((K : ℝ) + 1)) := by
        rw [mul_one_div]
        exact (one_le_div (by positivity)).mpr (by exact_mod_cast (show K + 1 ≤ q by omega))
      have h2 : 0 ≤ (q : ℝ) *
          (2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by positivity
      linarith
    · have h1_div : 1 ≤ K / orderOf χ :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [not_lt.mp hKd])
      have hlog2 : (1 : ℝ) ≤ 2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) := by
        have h1 := harmonic_sum_le_two_mul_log 1
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 1 + K / orderOf χ)))
          zero_le_two)
      have hqd : (1 : ℝ) ≤ (q : ℝ) / (orderOf χ : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hd_pos)).mpr (by exact_mod_cast (by omega : orderOf χ ≤ q))
      have h2 : 1 ≤ (q : ℝ) *
          (2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
        rw [show (q : ℝ) * (2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) =
          ((q : ℝ) / (orderOf χ : ℝ)) * (2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ))) by ring]
        nlinarith
      linarith [show (0 : ℝ) ≤ (q : ℝ) * (1 / ((K : ℝ) + 1)) by positivity]
  have htot_le_q : (Nat.totient q : ℝ) *
        (1 / ((K : ℝ) + 1) +
          6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) ≤
      (q : ℝ) *
        (1 / ((K : ℝ) + 1) +
          6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith [htot]) (by positivity)
  have hrhs_add : (q : ℝ) *
        (1 / ((K : ℝ) + 1) + 6 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) +
      (q : ℝ) *
        (1 / ((K : ℝ) + 1) + 2 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) =
      (q : ℝ) *
        (2 / ((K : ℝ) + 1) + 8 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
    ring
  rw [hdiff]
  exact (abs_add_le _ _).trans (by linarith [hcop.trans htot_le_q, hdef_le_one.trans hone_le])

/-- **Prime-modulus symmetric argument equidistribution**: for prime `q`, any
`χ : DirichletCharacter ℂ q`, any `0 ≤ δ ≤ 1/2`, and any `K : ℕ`, bounds the discrepancy of
`{n < q : |Complex.arg (χ n)| ≤ 2 * π * δ}` against `2 * δ * q`. -/
theorem abs_card_range_filter_abs_arg_le_of_prime {q : ℕ} (hp : q.Prime)
    (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (K : ℕ) :
    |((((Finset.range q).filter fun n : ℕ ↦ |Complex.arg (χ n)| ≤ 2 * Real.pi * δ).card : ℝ) -
        2 * δ * q)| ≤
      (q : ℝ) *
        (2 / ((K : ℝ) + 1) +
          8 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  have : NeZero q := ⟨hp.ne_zero⟩
  have hfilt : ((Finset.range q).filter fun n : ℕ ↦ |Complex.arg (χ n)| ≤ 2 * Real.pi * δ) =
      (Finset.range q).filter
        fun n : ℕ ↦ Real.distInt (Complex.arg (χ n) / (2 * Real.pi) - 0) ≤ δ :=
    Finset.filter_congr fun n _ ↦ by
      rw [sub_zero, Complex.distInt_arg_div_two_pi, div_le_iff₀ Real.two_pi_pos, mul_comm δ]
  rw [hfilt]
  exact prime_zero_defect_le hp χ K
    (fun n : ℕ ↦ Real.distInt (Complex.arg (χ n) / (2 * Real.pi) - 0) ≤ δ)
    (by linarith) (by linarith) (abs_card_coprime_filter_distInt_arg_le χ 0 hδ₀ hδ₁ K)

/-- **Prime-modulus normalized-argument arc equidistribution on `[-1/2, 1/2]`**: for prime `q`,
any `χ : DirichletCharacter ℂ q`, any interval `I` with `Set.Ioo a b ⊆ I ⊆ Set.Icc a b`
(`-1/2 ≤ a ≤ b ≤ 1/2`), and any `K : ℕ`. -/
theorem abs_card_range_filter_arg_mem_le_of_prime {q : ℕ} (hp : q.Prime)
    (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : -1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (I : Set ℝ) [DecidablePred (· ∈ I)] (hIoo : Set.Ioo a b ⊆ I) (hIcc : I ⊆ Set.Icc a b)
    (K : ℕ) :
    |((((Finset.range q).filter fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi) ∈ I).card : ℝ) -
        (b - a) * q)| ≤
      (q : ℝ) *
        (2 / ((K : ℝ) + 1) +
          8 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  have : NeZero q := ⟨hp.ne_zero⟩
  let s := (Finset.range q).filter q.Coprime
  have hu : ∀ n ∈ s, Complex.arg (χ n) / (2 * Real.pi) ∈ Set.Ioc (-1 / 2) (1 / 2) := fun n _ ↦
    ⟨(lt_div_iff₀ Real.two_pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg (χ n)]),
      (div_le_iff₀ Real.two_pi_pos).mpr (by linarith [Complex.arg_le_pi (χ n)])⟩
  have hcard : s.card = Nat.totient q := (Nat.totient_eq_card_coprime q).symm
  have hcop := (CircleMethod.abs_card_filter_mem_le_erdos_turan_of_mem_Ioc s
    (fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi)) hu ha hab hb I hIoo hIcc K).trans
    (coprime_erdos_turan_rhs_le χ K)
  rw [hcard] at hcop
  exact prime_zero_defect_le hp χ K (fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi) ∈ I)
    (by linarith) (by linarith) hcop

/-- **Prime-modulus fractional-argument interval equidistribution on `[0, 1]`**: for prime `q`,
any `χ : DirichletCharacter ℂ q`, any interval `I` with `Set.Ioo a b ⊆ I ⊆ Set.Icc a b`
(`0 ≤ a ≤ b ≤ 1`), and any `K : ℕ`. -/
theorem abs_card_range_filter_fract_arg_mem_le_of_prime {q : ℕ} (hp : q.Prime)
    (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (I : Set ℝ) [DecidablePred (· ∈ I)] (hIoo : Set.Ioo a b ⊆ I) (hIcc : I ⊆ Set.Icc a b)
    (K : ℕ) :
    |((((Finset.range q).filter
          fun n : ℕ ↦ Int.fract (Complex.arg (χ n) / (2 * Real.pi)) ∈ I).card : ℝ) -
        (b - a) * q)| ≤
      (q : ℝ) *
        (2 / ((K : ℝ) + 1) +
          8 * Real.log (1 + ((K / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  have : NeZero q := ⟨hp.ne_zero⟩
  let s := (Finset.range q).filter q.Coprime
  have hcard : s.card = Nat.totient q := (Nat.totient_eq_card_coprime q).symm
  have h2 := CircleMethod.vaaler_rhs_le_three s
    (fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi)) ((b - a) / 2) K
  rw [show 2 * ((b - a) / 2) = b - a by ring] at h2
  have hcop := ((CircleMethod.abs_card_filter_fract_mem_le_erdos_turan_vaaler s
    (fun n : ℕ ↦ Complex.arg (χ n) / (2 * Real.pi)) ha hab hb I hIoo hIcc K).trans h2).trans
    (coprime_erdos_turan_rhs_le χ K)
  rw [hcard] at hcop
  exact prime_zero_defect_le hp χ K
    (fun n : ℕ ↦ Int.fract (Complex.arg (χ n) / (2 * Real.pi)) ∈ I)
    (by linarith) (by linarith) hcop

/-- Non-vacuity witness: modulo the prime `3`, there exists a nontrivial character
`χ : DirichletCharacter ℂ 3` of order `2` satisfying the prime argument-equidistribution bound. -/
theorem exists_nontrivial_prime_char_arg_equidist :
    ∃ χ : DirichletCharacter ℂ 3, orderOf χ = 2 ∧
      |((((Finset.range 3).filter fun n : ℕ ↦
            |Complex.arg (χ n)| ≤ 2 * Real.pi * (1 / 4)).card : ℝ) -
          2 * (1 / 4 : ℝ) * 3)| ≤
        (3 : ℝ) * (2 / ((1 : ℝ) + 1) +
          8 * Real.log (1 + ((1 / orderOf χ : ℕ) : ℝ)) / (orderOf χ : ℝ)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Fintype.card (ZMod 3)ˣ = 2 := by rw [ZMod.card_units_eq_totient]; decide
  have hprim : IsPrimitiveRoot (-1 : ℂ) (Fintype.card (ZMod 3)ˣ) := by
    rw [hcard]; exact IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf_eq_card_units (F := ZMod 3) hprim
  rw [hcard] at hχ
  refine ⟨χ, hχ, ?_⟩
  simpa using abs_card_range_filter_abs_arg_le_of_prime Nat.prime_three χ
    (δ := 1 / 4) (by norm_num) (by norm_num) 1

end DirichletCharacter

/-! ### 5. Exact Fourier Series and Cyclic Correlation of `Real.distInt t ^ 2` -/

namespace Real

private lemma norm_distInt_sq_fourier_term_eq (t : ℝ) (r : ℤ) :
    ‖if r = 0 then (0 : ℂ)
      else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ))‖ =
      1 / (r : ℝ) ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp only [hr, ↓reduceIte, norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow,
      norm_pow, Complex.norm_intCast, sq_abs]
    have hexp : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ)) =
        ((2 * Real.pi * r * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, mul_one]

/-- Absolute convergence (`Summable` of norms) of the complex Fourier series of
`Real.distInt t ^ 2`. -/
theorem summable_norm_distInt_sq_fourier (t : ℝ) :
    Summable (fun r : ℤ ↦
      ‖if r = 0 then (0 : ℂ)
        else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ))‖) := by
  simp_rw [norm_distInt_sq_fourier_term_eq t]
  exact Real.summable_one_div_int_pow.mpr one_lt_two

/-- Summability of the complex Fourier series of `Real.distInt t ^ 2` over `ℤ`. -/
theorem summable_distInt_sq_fourier (t : ℝ) :
    Summable (fun r : ℤ ↦
      if r = 0 then (0 : ℂ)
      else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ))) :=
  .of_norm (summable_norm_distInt_sq_fourier t)

/-- Exact `HasSum` evaluation of the real cosine series of `Real.distInt t ^ 2`. -/
theorem hasSum_distInt_sq_cos_series (t : ℝ) :
    HasSum
      (fun r : ℕ ↦
        if r = 0 then (0 : ℝ)
        else ((-1 : ℝ) ^ r / (r : ℝ) ^ 2) * Real.cos (2 * Real.pi * (r : ℝ) * t))
      (Real.pi ^ 2 * (distInt t ^ 2 - 1 / 12)) := by
  let x : ℝ := Int.fract (t + 1 / 2)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hzeta := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hval : ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / (2 * 1 : ℕ).factorial *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x) =
      Real.pi ^ 2 * (distInt t ^ 2 - 1 / 12) := by
    change ((-1 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 / 2 / (2 : ℕ).factorial * bernoulliFun 2 x) =
      Real.pi ^ 2 * (distInt t ^ 2 - 1 / 12)
    have hdist_sq : distInt t ^ 2 = (x - 1 / 2) ^ 2 := by
      rw [distInt_eq_abs_fract_add_half_sub_half t, sq_abs]
    rw [bernoulliFun_two, hdist_sq]
    norm_num [Nat.factorial]
    ring
  rw [hval] at hzeta
  refine hzeta.congr_fun fun r ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp only [hr, ↓reduceIte, Nat.mul_one]
    let m : ℤ := ⌊t + 1 / 2⌋
    have hx_eq : x = t + 1 / 2 - m := rfl
    have hcos : Real.cos (2 * Real.pi * (r : ℝ) * x) =
        (-1 : ℝ) ^ r * Real.cos (2 * Real.pi * (r : ℝ) * t) := by
      rw [hx_eq, show 2 * Real.pi * (r : ℝ) * (t + 1 / 2 - (m : ℝ)) =
        (2 * Real.pi * (r : ℝ) * t + (r : ℝ) * Real.pi) +
          ((-(r : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_add_nat_mul_pi]
    rw [hcos]; ring

/-- Summability of the real cosine series of `Real.distInt t ^ 2` over `ℕ`. -/
theorem summable_distInt_sq_cos_series (t : ℝ) :
    Summable (fun r : ℕ ↦
      if r = 0 then (0 : ℝ)
      else ((-1 : ℝ) ^ r / (r : ℝ) ^ 2) * Real.cos (2 * Real.pi * (r : ℝ) * t)) :=
  (hasSum_distInt_sq_cos_series t).summable

/-- **Real cosine Fourier series of `Real.distInt t ^ 2`**:
$\|t\|^2 = \frac{1}{12} + \frac{1}{\pi^2} \sum_{r = 1}^{\infty} \frac{(-1)^r}{r^2} \cos(2\pi r t)$
for every $t \in \mathbb{R}$. -/
theorem distInt_sq_eq_add_tsum_cos (t : ℝ) :
    distInt t ^ 2 = 1 / 12 + (1 / Real.pi ^ 2) *
      ∑' r : ℕ, if r = 0 then 0
        else ((-1 : ℝ) ^ r / (r : ℝ) ^ 2) * Real.cos (2 * Real.pi * (r : ℝ) * t) := by
  rw [(hasSum_distInt_sq_cos_series t).tsum_eq]
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi2]; ring

/-- Exact `HasSum` evaluation of the `ℤ`-indexed complex exponential Fourier series of
`Real.distInt t ^ 2`. -/
theorem hasSum_distInt_sq_fourier (t : ℝ) :
    HasSum
      (fun r : ℤ ↦
        if r = 0 then (0 : ℂ)
        else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ)))
      (2 * (Real.pi : ℂ) ^ 2 * (((distInt t ^ 2 : ℝ) : ℂ) - 1 / 12)) := by
  let f : ℤ → ℂ := fun r ↦
    if r = 0 then (0 : ℂ)
    else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ))
  have hf_sum : Summable f := summable_distInt_sq_fourier t
  have hpair : ∀ n : ℕ, f (n : ℤ) + f (-(n : ℤ)) =
      2 * (((if n = 0 then (0 : ℝ)
        else ((-1 : ℝ) ^ n / (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * t)) : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hnegZ : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr hnZ
      have hzpow_neg : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      have hexp_sum : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) +
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ) * (t : ℂ)) =
          2 * ((Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]
        push_cast
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) =
            (2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ)) * Complex.I by ring,
          show 2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ) * (t : ℂ) =
            -(2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ)) * Complex.I by ring]
        ring
      dsimp [f]
      simp only [hnZ, hnegZ, hn, ↓reduceIte]
      rw [zpow_natCast, hzpow_neg, Int.cast_neg, Int.cast_natCast, neg_sq, ← mul_add, hexp_sum]
      push_cast; ring
  have htsum_eq : ∑' r : ℤ, f r =
      2 * (Real.pi : ℂ) ^ 2 * (((distInt t ^ 2 : ℝ) : ℂ) - 1 / 12) := by
    have hnat := tsum_nat_add_neg hf_sum
    rw [show f 0 = 0 by simp [f], add_zero] at hnat
    rw [← hnat]
    simp_rw [hpair]
    rw [tsum_mul_left, ← Complex.ofReal_tsum, (hasSum_distInt_sq_cos_series t).tsum_eq]
    push_cast; ring
  rw [← htsum_eq]
  exact hf_sum.hasSum

/-- **Complex exponential Fourier series of `Real.distInt t ^ 2`**:
$\|t\|^2 = \frac{1}{12} + \frac{1}{2\pi^2} \sum_{r \in \mathbb{Z} \setminus \{0\}}
\frac{(-1)^r}{r^2} e^{2\pi i r t}$ for every $t \in \mathbb{R}$. -/
theorem distInt_sq_eq_add_tsum_cexp (t : ℝ) :
    ((distInt t ^ 2 : ℝ) : ℂ) = 1 / 12 + (1 / (2 * (Real.pi : ℂ) ^ 2)) *
      ∑' r : ℤ, if r = 0 then (0 : ℂ)
        else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (t : ℂ)) := by
  rw [(hasSum_distInt_sq_fourier t).tsum_eq]
  have hpi : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]; ring

/-- Unit-interval mean $\int_0^1 \|t\|^2\,dt = 1 / 12$ of the squared nearest-integer distance. -/
theorem integral_zero_one_distInt_sq : ∫ t in (0 : ℝ)..1, distInt t ^ 2 = 1 / 12 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ distInt t ^ 2) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_distInt.pow 2).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), distInt t ^ 2 = ∫ t in (0 : ℝ)..(1 / 2), t ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.mem_Icc] at ht
    rw [distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩), sq_abs]
  have h2 : ∫ t in (1 / 2 : ℝ)..1, distInt t ^ 2 = ∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.mem_Icc] at ht
    rw [← distInt_sub_one t,
      distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩), sq_abs]; ring
  have hd1 : ∫ t in (0 : ℝ)..(1 / 2), t ^ 2 = 1 / 24 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by simpa using (hasDerivAt_pow 3 x).div_const (3 : ℝ) :
        ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x)
      ((continuous_pow 2).intervalIntegrable _ _)]
    norm_num
  have hd2 : ∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 2 = 1 / 24 := by
    have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 3 / 3)) ((1 - x) ^ 2) x := fun x _ ↦
      (((hasDerivAt_pow 3 (1 - x)).comp x ((hasDerivAt_id x).const_sub (1 : ℝ))).div_const
        (3 : ℝ)).neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, hd1, hd2]; norm_num

end Real

namespace CircleMethod

/-- **Complex Fourier series of `Real.distInt t ^ 2` in terms of `CircleMethod.stdExp`**. -/
theorem distInt_sq_eq_add_tsum_stdExp (t : ℝ) :
    ((Real.distInt t ^ 2 : ℝ) : ℂ) = 1 / 12 + (1 / (2 * (Real.pi : ℂ) ^ 2)) *
      ∑' r : ℤ, if r = 0 then (0 : ℂ)
        else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) * stdExp ((r : ℝ) * t) := by
  rw [Real.distInt_sq_eq_add_tsum_cexp t]
  congr 2
  refine tsum_congr fun r ↦ ?_
  split_ifs
  · rfl
  · rw [stdExp_def]; push_cast; ring_nf

end CircleMethod

namespace Real

/-- **Discrete cyclic Parseval correlation of `Real.distInt t ^ 2 - 1 / 12` modulo `d`**: for every
positive modulus `d : ℕ` (`[NeZero d]`) and integers `j₁, j₂ : ℤ`,
$\frac{1}{d} \sum_{\ell = 1}^{d} (\|\ell j_1 / d\|^2 - 1/12)(\|\ell j_2 / d\|^2 - 1/12)
= \frac{1}{4\pi^4} \sum_{r_1, r_2 \ne 0,\, j_1 r_1 \equiv j_2 r_2 \pmod d}
\frac{(-1)^{r_1} (-1)^{r_2}}{r_1^2 r_2^2}$. -/
theorem sum_Icc_distInt_sq_sub_correlation {d : ℕ} [NeZero d] (j₁ j₂ : ℤ) :
    (1 / (d : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 d,
        (distInt (((ℓ : ℝ) * (j₁ : ℝ)) / d) ^ 2 - 1 / 12) *
          (distInt (((ℓ : ℝ) * (j₂ : ℝ)) / d) ^ 2 - 1 / 12) =
      (1 / (4 * Real.pi ^ 4)) * ∑' r₁ : ℤ, ∑' r₂ : ℤ,
        if r₁ = 0 ∨ r₂ = 0 ∨ ¬ ((d : ℤ) ∣ j₁ * r₁ - j₂ * r₂) then (0 : ℝ)
        else ((-1 : ℝ) ^ r₁ * (-1 : ℝ) ^ r₂) / ((r₁ : ℝ) ^ 2 * (r₂ : ℝ) ^ 2) := by
  let g : ℤ → ℝ := fun r ↦ if r = 0 then 0 else (-1 : ℝ) ^ r / (r : ℝ) ^ 2
  have hg_abs : ∀ r : ℤ, |g r| = 1 / (r : ℝ) ^ 2 := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [g]
    · simp only [g, hr, ↓reduceIte, abs_div, abs_zpow, abs_neg, abs_one, one_zpow]
      rw [abs_of_nonneg (sq_nonneg (r : ℝ))]
  have hzC : ∀ r : ℤ, (-1 : ℂ) ^ (-r) = (-1 : ℂ) ^ r := fun r ↦ by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  let F₁ : ℕ → ℤ → ℂ := fun ℓ r ↦
    (g r : ℂ) * CircleMethod.stdExp ((r : ℝ) * (((ℓ : ℝ) * (j₁ : ℝ)) / d))
  let F₂ : ℕ → ℤ → ℂ := fun ℓ r ↦
    (g r : ℂ) * CircleMethod.stdExp (-(r : ℝ) * (((ℓ : ℝ) * (j₂ : ℝ)) / d))
  have hF₁_sum : ∀ ℓ : ℕ, Summable (F₁ ℓ) := fun ℓ ↦
    .of_norm <| (Real.summable_one_div_int_pow.mpr one_lt_two).congr fun r ↦ by
      rw [show ‖F₁ ℓ r‖ = |g r| by
        dsimp [F₁]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_eq_abs], hg_abs]
  have hF₂_sum : ∀ ℓ : ℕ, Summable (F₂ ℓ) := fun ℓ ↦
    .of_norm <| (Real.summable_one_div_int_pow.mpr one_lt_two).congr fun r ↦ by
      rw [show ‖F₂ ℓ r‖ = |g r| by
        dsimp [F₂]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_eq_abs], hg_abs]
  have hterm₁ : ∀ ℓ : ℕ,
      (((distInt (((ℓ : ℝ) * (j₁ : ℝ)) / d) : ℂ) ^ 2 - 1 / 12)) =
        (1 / (2 * (Real.pi : ℂ) ^ 2)) * ∑' r : ℤ, F₁ ℓ r := fun ℓ ↦ by
    have hsq := CircleMethod.distInt_sq_eq_add_tsum_stdExp (((ℓ : ℝ) * (j₁ : ℝ)) / d)
    rw [Complex.ofReal_pow] at hsq
    rw [hsq]
    have hcongr : (∑' r : ℤ, if r = 0 then (0 : ℂ)
          else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
            CircleMethod.stdExp ((r : ℝ) * (((ℓ : ℝ) * (j₁ : ℝ)) / d))) =
        ∑' r : ℤ, F₁ ℓ r := tsum_congr fun r ↦ by
      rcases eq_or_ne r 0 with rfl | hr
      · simp [F₁, g]
      · simp [F₁, g, hr]
    rw [hcongr]; ring
  have hterm₂ : ∀ ℓ : ℕ,
      (((distInt (((ℓ : ℝ) * (j₂ : ℝ)) / d) : ℂ) ^ 2 - 1 / 12)) =
        (1 / (2 * (Real.pi : ℂ) ^ 2)) * ∑' r : ℤ, F₂ ℓ r := fun ℓ ↦ by
    have hsq := CircleMethod.distInt_sq_eq_add_tsum_stdExp (((ℓ : ℝ) * (j₂ : ℝ)) / d)
    rw [Complex.ofReal_pow] at hsq
    rw [hsq]
    have hneg_bij : (∑' r : ℤ, F₂ ℓ (-r)) = ∑' r : ℤ, F₂ ℓ r := (Equiv.neg ℤ).tsum_eq (F₂ ℓ)
    have hcongr : (∑' r : ℤ, if r = 0 then (0 : ℂ)
          else ((-1 : ℂ) ^ r / (r : ℂ) ^ 2) *
            CircleMethod.stdExp ((r : ℝ) * (((ℓ : ℝ) * (j₂ : ℝ)) / d))) =
        ∑' r : ℤ, F₂ ℓ (-r) := tsum_congr fun r ↦ by
      rcases eq_or_ne r 0 with rfl | hr
      · simp [F₂, g]
      · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
        dsimp [F₂, g]
        simp only [hr, hnr, ↓reduceIte]
        push_cast
        rw [hzC r, neg_sq, neg_neg]
    rw [hcongr, hneg_bij]; ring
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← Complex.ofReal_inj]
  push_cast
  have hlhs : (1 / (d : ℂ)) * (∑ ℓ ∈ Finset.Icc 1 d,
        ((distInt (((ℓ : ℝ) * (j₁ : ℝ)) / d) : ℂ) ^ 2 - 1 / 12) *
          ((distInt (((ℓ : ℝ) * (j₂ : ℝ)) / d) : ℂ) ^ 2 - 1 / 12)) =
      (1 / (4 * (Real.pi : ℂ) ^ 4)) *
        ((1 / (d : ℂ)) * ∑ ℓ ∈ Finset.Icc 1 d, (∑' r₁ : ℤ, F₁ ℓ r₁) * (∑' r₂ : ℤ, F₂ ℓ r₂)) := by
    have hcongr : (∑ ℓ ∈ Finset.Icc 1 d,
          ((distInt (((ℓ : ℝ) * (j₁ : ℝ)) / d) : ℂ) ^ 2 - 1 / 12) *
            ((distInt (((ℓ : ℝ) * (j₂ : ℝ)) / d) : ℂ) ^ 2 - 1 / 12)) =
        ∑ ℓ ∈ Finset.Icc 1 d,
          (1 / (4 * (Real.pi : ℂ) ^ 4)) * ((∑' r₁ : ℤ, F₁ ℓ r₁) * (∑' r₂ : ℤ, F₂ ℓ r₂)) :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [hterm₁ ℓ, hterm₂ ℓ]; ring
    rw [hcongr, ← Finset.mul_sum]; ring
  rw [hlhs]
  congr 1
  have hprod : ∀ ℓ : ℕ, (∑' r₁ : ℤ, F₁ ℓ r₁) * (∑' r₂ : ℤ, F₂ ℓ r₂) =
      ∑' r₁ : ℤ, ∑' r₂ : ℤ, F₁ ℓ r₁ * F₂ ℓ r₂ := fun ℓ ↦ by
    rw [← tsum_mul_right]
    exact tsum_congr fun r₁ ↦ tsum_mul_left.symm
  simp_rw [hprod]
  have hinner_sum : ∀ ℓ : ℕ, ∀ r₁ : ℤ, Summable (fun r₂ : ℤ ↦ F₁ ℓ r₁ * F₂ ℓ r₂) :=
    fun ℓ r₁ ↦ (hF₂_sum ℓ).mul_left (F₁ ℓ r₁)
  have houter_sum : ∀ ℓ : ℕ, Summable (fun r₁ : ℤ ↦ ∑' r₂ : ℤ, F₁ ℓ r₁ * F₂ ℓ r₂) := fun ℓ ↦ by
    simp_rw [tsum_mul_left]; exact (hF₁_sum ℓ).mul_right _
  rw [← Summable.tsum_finsetSum (fun ℓ _ ↦ houter_sum ℓ), ← tsum_mul_left]
  refine tsum_congr fun r₁ ↦ ?_
  rw [← Summable.tsum_finsetSum (fun ℓ _ ↦ hinner_sum ℓ r₁), ← tsum_mul_left]
  refine tsum_congr fun r₂ ↦ ?_
  have hcombine : (1 / (d : ℂ)) * (∑ ℓ ∈ Finset.Icc 1 d, F₁ ℓ r₁ * F₂ ℓ r₂) =
      (g r₁ : ℂ) * (g r₂ : ℂ) *
        ((1 / (d : ℂ)) * ∑ ℓ ∈ Finset.Icc 1 d,
          CircleMethod.stdExp (((ℓ : ℝ) * (((j₁ * r₁ - j₂ * r₂ : ℤ) : ℝ))) / d)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp [F₁, F₂]
    have hexp : CircleMethod.stdExp ((r₁ : ℝ) * (((ℓ : ℝ) * (j₁ : ℝ)) / d)) *
        CircleMethod.stdExp (-(r₂ : ℝ) * (((ℓ : ℝ) * (j₂ : ℝ)) / d)) =
        CircleMethod.stdExp (((ℓ : ℝ) * (((j₁ * r₁ - j₂ * r₂ : ℤ) : ℝ))) / d) := by
      rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    linear_combination (g r₁ : ℂ) * (g r₂ : ℂ) * (1 / (d : ℂ)) * hexp
  rw [hcombine, CircleMethod.sum_Icc_stdExp_int_mul_div]
  rcases eq_or_ne r₁ 0 with rfl | hr₁
  · simp [g]
  rcases eq_or_ne r₂ 0 with rfl | hr₂
  · simp [g]
  by_cases hdvd : (d : ℤ) ∣ j₁ * r₁ - j₂ * r₂
  · simp only [hr₁, hr₂, hdvd, not_true_eq_false, or_self, ↓reduceIte, one_div_mul_cancel hd_ne,
      mul_one, g]
    push_cast; ring
  · simp [hr₁, hr₂, hdvd]

end Real
