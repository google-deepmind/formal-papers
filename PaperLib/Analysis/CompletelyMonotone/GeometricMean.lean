module

public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import PaperLib.Analysis.CompletelyMonotone.StieltjesClosure
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Bernstein
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick

/-!
# Geometric Means and Power Rescalings of Complete Bernstein Functions

This module establishes closure properties of complete Bernstein functions under shifted fractional
powers, weighted geometric means, and fractional power rescalings: if $f, g : \mathbb{R} \to
\mathbb{R}$ are complete Bernstein functions, $c \ge 0$, $\gamma, \theta \in [0, 1]$, and
$\varepsilon \in (0, 1]$, then $s \mapsto (s + c)^\gamma$, $s \mapsto f(s)^\theta g(s)^{1-\theta}$,
and $s \mapsto f(s^\varepsilon)^{1/\varepsilon}$ are complete Bernstein functions.

## Main declarations

* `CompletelyMonotone.isCompleteBernsteinFunction_add_const_rpow`: $s \mapsto (s + c)^\gamma$ is
  a complete Bernstein function for $0 \le c$ and $0 \le \gamma \le 1$.
* `TauCeti.IsCompleteBernsteinFunction.rpow_mul_rpow`: the weighted geometric mean
  $s \mapsto f(s)^\theta g(s)^{1-\theta}$ of two complete Bernstein functions with
  $0 \le \theta \le 1$ is a complete Bernstein function.
* `TauCeti.IsCompleteBernsteinFunction.comp_rpow_rpow_inv`: the power-rescaled composition
  $s \mapsto f(s^\varepsilon)^{1/\varepsilon}$ of a complete Bernstein function with
  $0 < \varepsilon \le 1$ is a complete Bernstein function.
* `CompletelyMonotone.exists_nonconst_rpow_mul_rpow`,
  `CompletelyMonotone.not_isCompleteBernsteinFunction_sq`: non-trivial witness and exponent-range
  sharpness.

## References

* Luca Angelani, Alessandro De Gregorio, Roberto Garra, *Generalized time-fractional
  kinetic-type equations with multiple parameters*, arXiv:2410.10608 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped NNReal

namespace CompletelyMonotone

/-! ### 1. Complex Power and Pick Cone Helpers -/

private lemma cpow_ofReal_eq_exp_polar {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    z ^ (p : ℂ) = ((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp ((p * z.arg : ℝ) * I) := by
  rw [cpow_def_of_ne_zero hz, ← re_add_im (log z), log_re, log_im]
  have h1 : ((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * I) * (p : ℂ) =
      ((Real.log ‖z‖ * p : ℝ) : ℂ) + ((p * z.arg : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma cpow_ofReal_im_eq {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    (z ^ (p : ℂ)).im = ‖z‖ ^ p * Real.sin (p * z.arg) := by
  rw [cpow_ofReal_eq_exp_polar hz p, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    exp_ofReal_mul_I_im]

private lemma cpow_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : z ^ (p : ℂ) ∈ slitPlane := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [mem_slitPlane_iff]
  have harg_le : |z.arg| < Real.pi := by
    rw [abs_lt]
    exact ⟨neg_pi_lt_arg z, arg_lt_pi_iff.mpr ((mem_slitPlane_iff.mp hz).imp_left le_of_lt)⟩
  have hparg_lt : |p * z.arg| < Real.pi := by
    rw [abs_mul, abs_of_pos hp0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hp1) harg_le
  by_cases harg0 : z.arg = 0
  · left
    rw [cpow_ofReal_eq_exp_polar hz0 p, harg0, mul_zero, ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, ofReal_re]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) p
  · right
    rw [cpow_ofReal_im_eq hz0 p]
    have hnorm : 0 < ‖z‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) p
    have hsin : Real.sin (p * z.arg) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have h2 : Real.pi ≤ |p * z.arg| := by
          rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        linarith
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact harg0 ((mul_eq_zero.mp hk.symm).resolve_left hp0.ne')
    exact mul_ne_zero hnorm.ne' hsin

private lemma cpow_ofReal_im_nonneg {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ (z ^ (p : ℂ)).im := by
  have hzim : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzim
  rw [cpow_ofReal_im_eq hz0 p]
  have harg0 : 0 ≤ z.arg := arg_nonneg_iff.mpr hzim.le
  have harg_le : p * z.arg ≤ Real.pi :=
    (mul_le_of_le_one_left harg0 hp1).trans (arg_le_pi z)
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) p)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp0 harg0) harg_le)

private def pickExtension (μ : Measure ℝ≥0) (a b : ℝ≥0) (z : ℂ) : ℂ :=
  z * stieltjesExtension μ a b z

private lemma analyticOnNhd_pickExtension (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    AnalyticOnNhd ℂ (pickExtension μ a b) slitPlane :=
  analyticOnNhd_id.mul analyticOnNhd_stieltjesExtension

private lemma pickExtension_ofReal {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : RepresentsCompleteBernstein μ a b f) {t : ℝ} (ht : 0 < t) :
    pickExtension μ a b t = f t :=
  h.ofReal_mul_stieltjesExtension ht

private lemma pickExtension_ne_zero {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hμ : Integrable stieltjesWeight μ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ μ ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    pickExtension μ a b z ≠ 0 := by
  rw [pickExtension, mul_ne_zero_iff]
  refine ⟨slitPlane_ne_zero hz, ?_⟩
  intro hst0
  rw [stieltjesExtension_eq_zero_iff hμ hz] at hst0
  rcases hne with ha | hb | hμ0
  · exact ha hst0.1
  · exact hb hst0.2.1
  · exact hμ0 hst0.2.2

private lemma pickExtension_mem_slitPlane {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (hrep : RepresentsCompleteBernstein μ a b f)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ μ ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    pickExtension μ a b z ∈ slitPlane := by
  have hμ := hrep.integrable_weight
  rw [mem_slitPlane_iff]
  by_cases him0 : (pickExtension μ a b z).im = 0
  · left
    have hne0 : pickExtension μ a b z ≠ 0 := pickExtension_ne_zero hμ hne hz
    by_cases hzim : z.im = 0
    · have hzre : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr hzim)
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
      have hre_nonneg : 0 ≤ (pickExtension μ a b z).re := by
        rw [hz_eq, pickExtension_ofReal hrep hzre, ofReal_re]
        exact hrep.isBernsteinFunction.nonneg hzre.le
      refine lt_of_le_of_ne hre_nonneg ?_
      intro hre0
      exact hne0 (Complex.ext hre0.symm him0)
    · have hzw_im : z.re * (stieltjesExtension μ a b z).im +
          z.im * (stieltjesExtension μ a b z).re = 0 := by
        simpa [pickExtension, mul_im] using him0
      have h_nonpos : z.im * (stieltjesExtension μ a b z).im ≤ 0 :=
        im_mul_im_stieltjesExtension_nonpos μ a b z
      have hre_nonneg : 0 ≤ (pickExtension μ a b z).re := by
        have hre_eq : (pickExtension μ a b z).re =
            z.re * (stieltjesExtension μ a b z).re - z.im * (stieltjesExtension μ a b z).im := by
          simp [pickExtension, mul_re]
        rw [hre_eq]
        have hsq : z.im ^ 2 *
            (z.re * (stieltjesExtension μ a b z).re - z.im * (stieltjesExtension μ a b z).im) =
            -(z.re ^ 2 + z.im ^ 2) * (z.im * (stieltjesExtension μ a b z).im) := by
          have h_im_re : z.im * (stieltjesExtension μ a b z).re =
              -z.re * (stieltjesExtension μ a b z).im := by linarith
          calc z.im ^ 2 *
                (z.re * (stieltjesExtension μ a b z).re - z.im * (stieltjesExtension μ a b z).im)
              = z.re * z.im * (z.im * (stieltjesExtension μ a b z).re) -
                  z.im ^ 3 * (stieltjesExtension μ a b z).im := by ring
            _ = z.re * z.im * (-z.re * (stieltjesExtension μ a b z).im) -
                  z.im ^ 3 * (stieltjesExtension μ a b z).im := by rw [h_im_re]
            _ = -(z.re ^ 2 + z.im ^ 2) * (z.im * (stieltjesExtension μ a b z).im) := by ring
        have h_rhs_nonneg : 0 ≤ -(z.re ^ 2 + z.im ^ 2) * (z.im * (stieltjesExtension μ a b z).im) :=
          mul_nonneg_of_nonpos_of_nonpos
            (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) h_nonpos
        exact nonneg_of_mul_nonneg_right (hsq ▸ h_rhs_nonneg) (sq_pos_of_ne_zero hzim)
      refine lt_of_le_of_ne hre_nonneg ?_
      intro hre0
      exact hne0 (Complex.ext hre0.symm him0)
  · exact Or.inr him0

private lemma pickExtension_upperHalfPlane {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (hrep : RepresentsCompleteBernstein μ a b f)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ μ ≠ 0) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 ≤ (pickExtension μ a b z).arg ∧ (pickExtension μ a b z).arg ≤ z.arg := by
  have hzim : 0 < z.im := hz
  have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hzim.ne')
  have hp_slit : pickExtension μ a b z ∈ slitPlane := pickExtension_mem_slitPlane hrep hne hz_slit
  have hp_ne : pickExtension μ a b z ≠ 0 := slitPlane_ne_zero hp_slit
  have hp_im : 0 ≤ (pickExtension μ a b z).im :=
    nonneg_of_mul_nonneg_right (im_mul_im_mul_stieltjesExtension_nonneg μ a b z) hzim
  refine ⟨arg_nonneg_iff.mpr hp_im, ?_⟩
  by_cases hp_im0 : (pickExtension μ a b z).im = 0
  · have hp_re : 0 < (pickExtension μ a b z).re :=
      (mem_slitPlane_iff.mp hp_slit).resolve_right (not_not.mpr hp_im0)
    have harg0 : (pickExtension μ a b z).arg = 0 :=
      arg_eq_zero_iff.mpr ⟨hp_re.le, hp_im0⟩
    rw [harg0]
    exact arg_nonneg_iff.mpr hzim.le
  · have hp_im_pos : 0 < (pickExtension μ a b z).im := lt_of_le_of_ne hp_im (Ne.symm hp_im0)
    have hcos_le : Real.cos z.arg ≤ Real.cos (pickExtension μ a b z).arg := by
      rw [cos_arg hp_ne, cos_arg (fun h ↦ by simp [h] at hzim)]
      set p := pickExtension μ a b z
      have h_cross : p.im * z.re ≤ p.re * z.im := by
        have h_nonpos : z.im * (stieltjesExtension μ a b z).im ≤ 0 :=
          im_mul_im_stieltjesExtension_nonpos μ a b z
        have hp_re : p.re =
            z.re * (stieltjesExtension μ a b z).re - z.im * (stieltjesExtension μ a b z).im := by
          simp [p, pickExtension, mul_re]
        have hp_im' : p.im =
            z.re * (stieltjesExtension μ a b z).im + z.im * (stieltjesExtension μ a b z).re := by
          simp [p, pickExtension, mul_im]
        have h_id : z.im * (p.re * z.im - p.im * z.re) =
            -(z.re ^ 2 + z.im ^ 2) * (z.im * (stieltjesExtension μ a b z).im) := by
          rw [hp_re, hp_im']; ring
        have h_nn : 0 ≤ -(z.re ^ 2 + z.im ^ 2) * (z.im * (stieltjesExtension μ a b z).im) :=
          mul_nonneg_of_nonpos_of_nonpos
            (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) h_nonpos
        have hdiff : 0 ≤ p.re * z.im - p.im * z.re :=
          nonneg_of_mul_nonneg_right (h_id ▸ h_nn) hzim
        linarith
      have hnorm_z : 0 < ‖z‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hzim)
      have hnorm_p : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      rw [div_le_div_iff₀ hnorm_z hnorm_p]
      have hid : (p.re * ‖z‖) ^ 2 - (z.re * ‖p‖) ^ 2 =
          (p.re * z.im - p.im * z.re) * (p.re * z.im + p.im * z.re) := by
        have hnz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hnp2 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        calc (p.re * ‖z‖) ^ 2 - (z.re * ‖p‖) ^ 2
            = p.re ^ 2 * ‖z‖ ^ 2 - z.re ^ 2 * ‖p‖ ^ 2 := by ring
          _ = p.re ^ 2 * (z.re ^ 2 + z.im ^ 2) - z.re ^ 2 * (p.re ^ 2 + p.im ^ 2) := by
              rw [hnz2, hnp2]
          _ = (p.re * z.im - p.im * z.re) * (p.re * z.im + p.im * z.re) := by ring
      rcases lt_trichotomy p.re 0 with hpre_neg | hpre0 | hpre_pos
      · have hzre_neg : z.re < 0 := by
          by_contra hzre_nn
          push Not at hzre_nn
          have h1 : p.re * z.im < 0 := mul_neg_of_neg_of_pos hpre_neg hzim
          have h2 : 0 ≤ p.im * z.re := mul_nonneg hp_im_pos.le hzre_nn
          linarith
        have hsum_neg : p.re * z.im + p.im * z.re < 0 :=
          add_neg (mul_neg_of_neg_of_pos hpre_neg hzim) (mul_neg_of_pos_of_neg hp_im_pos hzre_neg)
        have hsq_le : (p.re * ‖z‖) ^ 2 ≤ (z.re * ‖p‖) ^ 2 := by
          have : (p.re * z.im - p.im * z.re) * (p.re * z.im + p.im * z.re) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hsum_neg.le
          linarith
        by_contra hlt
        push Not at hlt
        have h1 : 0 < (-p.re * ‖z‖) - (-z.re * ‖p‖) := by linarith
        have h2 : 0 < (-p.re * ‖z‖) + (-z.re * ‖p‖) := by
          have h2a : 0 < -z.re * ‖p‖ := mul_pos (neg_pos.mpr hzre_neg) hnorm_p
          have h2b : 0 < -p.re * ‖z‖ := mul_pos (neg_pos.mpr hpre_neg) hnorm_z
          linarith
        have h3 : (p.re * ‖z‖) ^ 2 - (z.re * ‖p‖) ^ 2 =
            ((-p.re * ‖z‖) - (-z.re * ‖p‖)) * ((-p.re * ‖z‖) + (-z.re * ‖p‖)) := by ring
        linarith [mul_pos h1 h2]
      · have hzre_nonpos : z.re ≤ 0 := by
          have : p.im * z.re ≤ 0 := by linarith [show p.re * z.im = 0 by simp [hpre0]]
          exact nonpos_of_mul_nonpos_right this hp_im_pos
        rw [hpre0, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hzre_nonpos hnorm_p.le
      · rcases le_or_gt z.re 0 with hzre_np | hzre_pos
        · exact (mul_nonpos_of_nonpos_of_nonneg hzre_np hnorm_p.le).trans
            (mul_nonneg hpre_pos.le hnorm_z.le)
        · have hsum_pos : 0 < p.re * z.im + p.im * z.re :=
            add_pos (mul_pos hpre_pos hzim) (mul_pos hp_im_pos hzre_pos)
          have hsq_ge : (z.re * ‖p‖) ^ 2 ≤ (p.re * ‖z‖) ^ 2 := by
            have : 0 ≤ (p.re * z.im - p.im * z.re) * (p.re * z.im + p.im * z.re) :=
              mul_nonneg (by linarith) hsum_pos.le
            linarith
          by_contra hlt
          push Not at hlt
          have h1 : 0 < z.re * ‖p‖ - p.re * ‖z‖ := by linarith
          have h2 : 0 < z.re * ‖p‖ + p.re * ‖z‖ :=
            add_pos (mul_pos hzre_pos hnorm_p) (mul_pos hpre_pos hnorm_z)
          have h3 : (z.re * ‖p‖) ^ 2 - (p.re * ‖z‖) ^ 2 =
              (z.re * ‖p‖ - p.re * ‖z‖) * (z.re * ‖p‖ + p.re * ‖z‖) := by ring
          linarith [mul_pos h1 h2]
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨arg_nonneg_iff.mpr hzim.le, arg_le_pi z⟩
      ⟨arg_nonneg_iff.mpr hp_im, arg_le_pi _⟩).mp hcos_le

/-! ### 2. Shifted Fractional Power Complete Bernstein Function -/

/-- For every $c \ge 0$ and $\gamma \in [0, 1]$, the shifted power function
$t \mapsto (t + c)^\gamma$ is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_add_const_rpow {c γ : ℝ} (hc : 0 ≤ c) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : IsCompleteBernsteinFunction (fun t : ℝ ↦ (t + c) ^ γ) := by
  rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  refine ⟨((continuous_id.add continuous_const).rpow_const (fun _ ↦ Or.inr hγ0)).continuousWithinAt,
    fun t ht ↦ Real.rpow_nonneg (by linarith) γ,
    fun z : ℂ ↦ (z + (c : ℂ)) ^ (γ : ℂ),
    ?_,
    fun t ht ↦ ?_,
    fun z hz ↦ ?_⟩
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
    have hzc : z + (c : ℂ) ∈ slitPlane := by
      rw [add_comm]; exact ofReal_add_mem_slitPlane hz hc
    exact ((differentiableAt_id.add (differentiableAt_const (c : ℂ))).cpow_const
      hzc).differentiableWithinAt
  · have htc : 0 ≤ t + c := by linarith
    dsimp only
    have hcast : ((t : ℂ) + (c : ℂ)) = ((t + c : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow htc γ]
  · have hzc_uhp : z + (c : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (z + (c : ℂ)).im
      simpa using hz
    exact cpow_ofReal_im_nonneg hzc_uhp hγ0 hγ1

end CompletelyMonotone

namespace TauCeti.IsCompleteBernsteinFunction

open CompletelyMonotone

/-! ### 3. Weighted Geometric Means and Power Rescalings (Schilling–Song–Vondraček Ch. 7) -/

/-- **Weighted geometric mean of complete Bernstein functions** (Schilling–Song–Vondraček,
Proposition 7.13): if $f, g : \mathbb{R} \to \mathbb{R}$ are complete Bernstein functions and
$\theta \in [0, 1]$, then $t \mapsto f(t)^\theta g(t)^{1-\theta}$ is a complete Bernstein
function. -/
theorem rpow_mul_rpow {f g : ℝ → ℝ} (hf : IsCompleteBernsteinFunction f)
    (hg : IsCompleteBernsteinFunction g) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsCompleteBernsteinFunction (fun t : ℝ ↦ f t ^ θ * g t ^ (1 - θ)) := by
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · exact hg.congr fun t _ ↦ by simp
  rcases hθ1.eq_or_lt with rfl | hθ_lt
  · exact hf.congr fun t _ ↦ by simp
  obtain ⟨a₁, b₁, μ₁, hrep₁⟩ := isCompleteBernsteinFunction_iff.mp hf
  obtain ⟨a₂, b₂, μ₂, hrep₂⟩ := isCompleteBernsteinFunction_iff.mp hg
  by_cases hne₁ : a₁ = 0 ∧ b₁ = 0 ∧ μ₁ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hne₁
    refine (isCompleteBernsteinFunction_const le_rfl).congr fun t ht ↦ ?_
    have hft : f t = 0 := by
      rw [hrep₁.eq_stieltjesBernsteinTransform ht, stieltjesBernsteinTransform_apply]
      simp
    simp [hft, Real.zero_rpow hθ_pos.ne']
  by_cases hne₂ : a₂ = 0 ∧ b₂ = 0 ∧ μ₂ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hne₂
    refine (isCompleteBernsteinFunction_const le_rfl).congr fun t ht ↦ ?_
    have hgt : g t = 0 := by
      rw [hrep₂.eq_stieltjesBernsteinTransform ht, stieltjesBernsteinTransform_apply]
      simp
    simp [hgt, Real.zero_rpow (sub_pos.mpr hθ_lt).ne']
  push Not at hne₁ hne₂
  have hne₁' : a₁ ≠ 0 ∨ b₁ ≠ 0 ∨ μ₁ ≠ 0 := by tauto
  have hne₂' : a₂ ≠ 0 ∨ b₂ ≠ 0 ∨ μ₂ ≠ 0 := by tauto
  let F₁ := pickExtension μ₁ a₁ b₁
  let F₂ := pickExtension μ₂ a₂ b₂
  rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  refine ⟨((hf.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)).rpow_const
      (Or.inr hθ0)).mul
      ((hg.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)).rpow_const
      (Or.inr (sub_nonneg.mpr hθ1))),
    fun t ht ↦ mul_nonneg (Real.rpow_nonneg (hf.isBernsteinFunction.nonneg ht.le) θ)
      (Real.rpow_nonneg (hg.isBernsteinFunction.nonneg ht.le) (1 - θ)),
    fun z : ℂ ↦ F₁ z ^ (θ : ℂ) * F₂ z ^ ((1 - θ : ℝ) : ℂ),
    ?_,
    fun t ht ↦ ?_,
    fun z hz ↦ ?_⟩
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
    have h1 : F₁ z ∈ slitPlane := pickExtension_mem_slitPlane hrep₁ hne₁' hz
    have h2 : F₂ z ∈ slitPlane := pickExtension_mem_slitPlane hrep₂ hne₂' hz
    exact ((analyticOnNhd_pickExtension μ₁ a₁ b₁ z hz).differentiableAt.cpow_const
      h1).mul
      ((analyticOnNhd_pickExtension μ₂ a₂ b₂ z hz).differentiableAt.cpow_const
        h2) |>.differentiableWithinAt
  · dsimp only
    have hft : 0 ≤ f t := hf.isBernsteinFunction.nonneg ht.le
    have hgt : 0 ≤ g t := hg.isBernsteinFunction.nonneg ht.le
    change pickExtension μ₁ a₁ b₁ t ^ (θ : ℂ) * pickExtension μ₂ a₂ b₂ t ^ ((1 - θ : ℝ) : ℂ) =
      ((f t ^ θ * g t ^ (1 - θ) : ℝ) : ℂ)
    rw [pickExtension_ofReal hrep₁ ht, pickExtension_ofReal hrep₂ ht,
      ← Complex.ofReal_cpow hft θ, ← Complex.ofReal_cpow hgt (1 - θ), ofReal_mul]
  · have hzim : 0 < z.im := hz
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hzim.ne')
    have h1_ne : F₁ z ≠ 0 := pickExtension_ne_zero hrep₁.integrable_weight hne₁' hz_slit
    have h2_ne : F₂ z ≠ 0 := pickExtension_ne_zero hrep₂.integrable_weight hne₂' hz_slit
    obtain ⟨h1_arg0, h1_arg⟩ := pickExtension_upperHalfPlane hrep₁ hne₁' hz
    obtain ⟨h2_arg0, h2_arg⟩ := pickExtension_upperHalfPlane hrep₂ hne₂' hz
    dsimp only
    rw [cpow_ofReal_eq_exp_polar h1_ne θ, cpow_ofReal_eq_exp_polar h2_ne (1 - θ)]
    have hprod : ((‖F₁ z‖ ^ θ : ℝ) : ℂ) * Complex.exp ((θ * (F₁ z).arg : ℝ) * I) *
        (((‖F₂ z‖ ^ (1 - θ) : ℝ) : ℂ) * Complex.exp (((1 - θ) * (F₂ z).arg : ℝ) * I)) =
        ((‖F₁ z‖ ^ θ * ‖F₂ z‖ ^ (1 - θ) : ℝ) : ℂ) *
          Complex.exp (((θ * (F₁ z).arg + (1 - θ) * (F₂ z).arg : ℝ) : ℂ) * I) := by
      have hre : ((‖F₁ z‖ ^ θ * ‖F₂ z‖ ^ (1 - θ) : ℝ) : ℂ) =
          ((‖F₁ z‖ ^ θ : ℝ) : ℂ) * ((‖F₂ z‖ ^ (1 - θ) : ℝ) : ℂ) := by push_cast; rfl
      have hexp : Complex.exp ((θ * (F₁ z).arg : ℝ) * I) *
          Complex.exp (((1 - θ) * (F₂ z).arg : ℝ) * I) =
          Complex.exp (((θ * (F₁ z).arg + (1 - θ) * (F₂ z).arg : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast; ring
      rw [hre, ← hexp]; ring
    rw [hprod, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im]
    have hangle0 : 0 ≤ θ * (F₁ z).arg + (1 - θ) * (F₂ z).arg :=
      add_nonneg (mul_nonneg hθ0 h1_arg0) (mul_nonneg (sub_nonneg.mpr hθ1) h2_arg0)
    have hangle_pi : θ * (F₁ z).arg + (1 - θ) * (F₂ z).arg ≤ Real.pi := by
      have hz_pi : z.arg ≤ Real.pi := arg_le_pi z
      nlinarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) θ)
      (Real.rpow_nonneg (norm_nonneg _) (1 - θ)))
      (Real.sin_nonneg_of_nonneg_of_le_pi hangle0 hangle_pi)

/-- **Power-rescaled composition of a complete Bernstein function** (Schilling–Song–Vondraček,
Corollary 7.15): if $h : \mathbb{R} \to \mathbb{R}$ is a complete Bernstein function and
$\varepsilon \in (0, 1]$, then $t \mapsto (h(t^\varepsilon))^{1/\varepsilon}$ is a complete
Bernstein function. -/
theorem comp_rpow_rpow_inv {h : ℝ → ℝ} (hh : IsCompleteBernsteinFunction h) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsCompleteBernsteinFunction (fun t : ℝ ↦ (h (t ^ ε)) ^ ε⁻¹) := by
  rcases hε1.eq_or_lt with rfl | hε_lt
  · exact hh.congr fun t _ ↦ by simp [Real.rpow_one]
  obtain ⟨a, b, μ, hrep⟩ := isCompleteBernsteinFunction_iff.mp hh
  by_cases hne : a = 0 ∧ b = 0 ∧ μ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hne
    refine (isCompleteBernsteinFunction_const le_rfl).congr fun t ht ↦ ?_
    have hht : h (t ^ ε) = 0 := by
      rw [hrep.eq_stieltjesBernsteinTransform (Real.rpow_nonneg ht ε),
        stieltjesBernsteinTransform_apply]
      simp
    simp [hht, Real.zero_rpow (inv_ne_zero hε0.ne')]
  push Not at hne
  have hne' : a ≠ 0 ∨ b ≠ 0 ∨ μ ≠ 0 := by tauto
  let H := pickExtension μ a b
  rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  refine ⟨((hh.isBernsteinFunction.continuousOn.comp
      (Real.continuous_rpow_const hε0.le).continuousOn
      fun t ht ↦ Real.rpow_nonneg ht ε).continuousWithinAt (mem_Ici.mpr le_rfl)).rpow_const
      (Or.inr (inv_nonneg.mpr hε0.le)),
    fun t ht ↦ Real.rpow_nonneg (hh.isBernsteinFunction.nonneg (Real.rpow_nonneg ht.le ε)) ε⁻¹,
    fun z : ℂ ↦ (H (z ^ (ε : ℂ))) ^ ((ε⁻¹ : ℝ) : ℂ),
    ?_,
    fun t ht ↦ ?_,
    fun z hz ↦ ?_⟩
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
    have hzε : z ^ (ε : ℂ) ∈ slitPlane := cpow_ofReal_mem_slitPlane hz hε0 hε1
    have hH : H (z ^ (ε : ℂ)) ∈ slitPlane :=
      pickExtension_mem_slitPlane hrep hne' hzε
    have h1 : DifferentiableAt ℂ (H ∘ fun w : ℂ ↦ w ^ (ε : ℂ)) z :=
      (analyticOnNhd_pickExtension μ a b _ hzε).differentiableAt.comp z
        (differentiableAt_id.cpow_const hz)
    exact (h1.cpow_const hH).differentiableWithinAt
  · dsimp only
    have htε : 0 < t ^ ε := Real.rpow_pos_of_pos ht ε
    have hht : 0 ≤ h (t ^ ε) := hh.isBernsteinFunction.nonneg htε.le
    have hcast : (t : ℂ) ^ (ε : ℂ) = ((t ^ ε : ℝ) : ℂ) := by
      simp [Complex.ofReal_cpow ht.le ε]
    change (pickExtension μ a b ((t : ℂ) ^ (ε : ℂ))) ^ ((ε⁻¹ : ℝ) : ℂ) =
      (((h (t ^ ε)) ^ ε⁻¹ : ℝ) : ℂ)
    rw [hcast, pickExtension_ofReal hrep htε, ← Complex.ofReal_cpow hht ε⁻¹]
  · have hzim : 0 < z.im := hz
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hzim.ne')
    have hz_arg_pos : 0 < z.arg := by
      refine lt_of_le_of_ne (arg_nonneg_iff.mpr hzim.le) fun h0 ↦ ?_
      have := (arg_eq_zero_iff.mp h0.symm).2
      linarith
    have hzε_uhp : z ^ (ε : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (z ^ (ε : ℂ)).im
      rw [cpow_ofReal_im_eq (slitPlane_ne_zero hz_slit) ε]
      refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (slitPlane_ne_zero hz_slit)) ε) ?_
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hε0 hz_arg_pos) ?_
      nlinarith [arg_le_pi z, Real.pi_pos]
    have hzε_slit : z ^ (ε : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hzε_uhp.ne')
    have hH_ne : H (z ^ (ε : ℂ)) ≠ 0 :=
      pickExtension_ne_zero hrep.integrable_weight hne' hzε_slit
    obtain ⟨hH_arg0, hH_arg⟩ :=
      pickExtension_upperHalfPlane hrep hne' hzε_uhp
    have hzε_arg : (z ^ (ε : ℂ)).arg = ε * z.arg := by
      rw [cpow_ofReal_eq_exp_polar (slitPlane_ne_zero hz_slit) ε]
      have hpos_norm : 0 < ‖z‖ ^ ε :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (slitPlane_ne_zero hz_slit)) ε
      rw [exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
        arg_mul_cos_add_sin_mul_I hpos_norm]
      refine ⟨?_, ?_⟩
      · have : -Real.pi < 0 := neg_lt_zero.mpr Real.pi_pos
        nlinarith [arg_nonneg_iff.mpr hzim.le]
      · nlinarith [arg_le_pi z, Real.pi_pos]
    dsimp only
    rw [cpow_ofReal_im_eq hH_ne ε⁻¹]
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) ε⁻¹)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (inv_nonneg.mpr hε0.le) hH_arg0) ?_)
    have h1 : ε⁻¹ * (H (z ^ (ε : ℂ))).arg ≤ ε⁻¹ * (ε * z.arg) :=
      mul_le_mul_of_nonneg_left (hH_arg.trans_eq hzε_arg) (inv_nonneg.mpr hε0.le)
    rw [inv_mul_cancel_left₀ hε0.ne'] at h1
    exact h1.trans (arg_le_pi z)

end TauCeti.IsCompleteBernsteinFunction

namespace CompletelyMonotone

/-! ### 4. Non-Degenerate Witness and Sharpness -/

/-- Non-trivial domain witness: $s \mapsto \sqrt{s^{3/2}(s^{1/4} + 1)}$ is a complete Bernstein
function with exponent sum $3/2 + 1/4 = 7/4 > 1$, strictly outside the $[0, 1]^2$ product square. -/
theorem exists_nonconst_rpow_mul_rpow :
    ∃ f : ℝ → ℝ, IsCompleteBernsteinFunction f ∧
      (∀ s ≥ 0, f s = Real.sqrt (s ^ ((3 : ℝ) / 2) * (s ^ ((1 : ℝ) / 4) + 1))) ∧
      f 0 = 0 ∧ f 1 = Real.sqrt 2 := by
  let ξ : ℝ := (7 : ℝ) / 4
  let f₁ : ℝ → ℝ := fun s ↦ s ^ (((3 : ℝ) / 2) / ξ)
  let h : ℝ → ℝ := fun s ↦ (s + 1) ^ (((1 : ℝ) / 4) / (2 - ξ))
  let g₁ : ℝ → ℝ := fun s ↦ (h (s ^ ((1 : ℝ) / 4))) ^ (((1 : ℝ) / 4)⁻¹)
  let f : ℝ → ℝ := fun s ↦ f₁ s ^ (ξ / 2) * g₁ s ^ (1 - ξ / 2)
  have hf₁ : IsCompleteBernsteinFunction f₁ :=
    isCompleteBernsteinFunction_rpow (by norm_num [ξ]) (by norm_num [ξ])
  have hh : IsCompleteBernsteinFunction h :=
    isCompleteBernsteinFunction_add_const_rpow zero_le_one (by norm_num [ξ]) (by norm_num [ξ])
  have hg₁ : IsCompleteBernsteinFunction g₁ :=
    hh.comp_rpow_rpow_inv (by norm_num) (by norm_num)
  have hf : IsCompleteBernsteinFunction f :=
    hf₁.rpow_mul_rpow hg₁ (by norm_num [ξ]) (by norm_num [ξ])
  refine ⟨f, hf, fun s hs ↦ ?_, ?_, ?_⟩
  · change f₁ s ^ (ξ / 2) * g₁ s ^ (1 - ξ / 2) =
        Real.sqrt (s ^ ((3 : ℝ) / 2) * (s ^ ((1 : ℝ) / 4) + 1))
    have hpos : 0 ≤ s ^ ((1 : ℝ) / 4) + 1 := by positivity
    simp only [f₁, g₁, h, ξ, Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg hs _) hpos,
      ← Real.rpow_mul hs, ← Real.rpow_mul hpos]
    norm_num
  · simp [f, f₁, ξ, Real.zero_rpow]
  · change f₁ 1 ^ (ξ / 2) * g₁ 1 ^ (1 - ξ / 2) = Real.sqrt 2
    have hpos : (0 : ℝ) ≤ (1 : ℝ) + 1 := by norm_num
    simp only [f₁, g₁, h, ξ, Real.sqrt_eq_rpow, Real.one_rpow]
    rw [one_mul, ← Real.rpow_mul hpos, ← Real.rpow_mul hpos]
    norm_num

/-- Sharpness of the exponent upper bound: $s \mapsto s^2$ is not a complete Bernstein function
(its second derivative $2 > 0$ violates concavity of Bernstein functions on $[0, \infty)$). -/
theorem not_isCompleteBernsteinFunction_sq :
    ¬ IsCompleteBernsteinFunction (fun s : ℝ ↦ s ^ 2) := by
  intro hsq
  have hconc := hsq.isBernsteinFunction.concaveOn
  have h1 := hconc.2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h1

end CompletelyMonotone
