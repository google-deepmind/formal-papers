module

public import PaperLib.Analysis.SpecialFunctions.BesselCardinal.Interpolation

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Bernstein
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cardinal Bessel Series and Half-Line Plancherel Sampling Identities

This module combines the Grozev–Rahman Hermite cardinal interpolation theorem at the nonnegative
zeros `Real.besselJNatZero 1 r` ($j_{1,0} = 0 < j_{1,1} < j_{1,2} < \cdots$) of $J_1$ with the
Hankel–Plancherel half-line integral identities
$$\int_0^\infty A_r(u)\,u\,\mathrm{d}u = \frac{2}{J_0(j_{1,r})^2}, \qquad
  \int_0^\infty B_r(u)\,u\,\mathrm{d}u = 0,$$
to establish exact cardinal Bessel series representations for weighted half-line integrals of even
entire functions of finite exponential type, together with their specialization at scale $R = 3$ to
sextic three-Bessel products $J_k(t)^2 J_m(t)^2 J_n(t)^2$.

## Main declarations

* `Real.integral_Ioi_mul_eq_tsum_besselJNatZero_one`: **Grozev–Rahman Bessel cardinal sampling
  identity** on $(0, \infty)$ for even entire functions of exponential type at most $2 R$ with
  cubic real-axis decay.
* `Real.summable_besselJ_sextic_besselJNatZero_one`: summability of the cardinal Bessel series at
  scale $R = 3$ for the sextic three-Bessel product $J_k^2 J_m^2 J_n^2$.
* `Real.integral_Ioi_besselJ_sextic_eq_tsum_besselJNatZero_one`: exact identity expressing
  $\int_0^\infty J_k(t)^2 J_m(t)^2 J_n(t)^2\,t\,\mathrm{d}t$ as $\frac{2}{9}$ times the cardinal
  Bessel series over the zeros $j_{1,r}$ of $J_1$.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Real

/-! ### 1. Rescaled Grozev–Rahman Cardinal Bessel Series on `(0, ∞)` -/

/-- **Grozev–Rahman Bessel Cardinal Sampling Identity**: for every `R > 0` and every even entire
function `F : ℂ → ℂ` of exponential type at most `2 * R` satisfying `‖F t‖ ≤ C * |t| ^ (-3 : ℤ)`
for `1 ≤ |t|`, the cardinal Bessel series is summable, `t ↦ (F t).re * t` is integrable on
`(0, ∞)`, and `∫ t in Ioi (0 : ℝ), (F t).re * t` equals
`(2 / R ^ 2) * ∑' r : ℕ, (F (j_{1,r} / R)).re / J_0(j_{1,r}) ^ 2`. -/
theorem integral_Ioi_mul_eq_tsum_besselJNatZero_one {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF_diff : Differentiable ℂ F) (hF_even : ∀ z, F (-z) = F z)
    (hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * R * |z.im|))
    (hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ)) :
    Summable (fun r : ℕ ↦ (2 / R ^ 2) * (F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re /
        besselJ 0 (besselJNatZero 1 r) ^ 2) ∧
      IntegrableOn (fun t : ℝ ↦ (F (t : ℂ)).re * t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (F (t : ℂ)).re * t =
        (2 / R ^ 2) * ∑' r : ℕ, (F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re /
          besselJ 0 (besselJNatZero 1 r) ^ 2 := by
  let F₁ : ℂ → ℂ := fun z ↦ F (z / (R : ℂ))
  have hF₁_diff : Differentiable ℂ F₁ := hF_diff.comp (differentiable_id.div_const (R : ℂ))
  have hF₁_even : ∀ z, F₁ (-z) = F₁ z := fun z ↦ by dsimp only [F₁]; rw [neg_div, hF_even]
  have hF₁_exp : ∃ C, ∀ z : ℂ, ‖F₁ z‖ ≤ C * Real.exp (2 * |z.im|) := by
    obtain ⟨C₁, hC₁⟩ := hF_exp
    refine ⟨C₁, fun z ↦ ?_⟩
    have him : (z / (R : ℂ)).im = z.im * R⁻¹ := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]; simp
    have hexp_eq : 2 * R * |(z / (R : ℂ)).im| = 2 * |z.im| := by
      rw [him, abs_mul, abs_of_pos (inv_pos.mpr hR)]; field_simp [hR.ne']
    have h1 := hC₁ (z / (R : ℂ))
    dsimp only [F₁]; rwa [hexp_eq] at h1
  obtain ⟨C₂, hC₂⟩ := hF_decay
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hF_diff.continuous.comp Complex.continuous_ofReal).continuousOn)
  set K₀ : ℝ := max (max C₂ 0) (max B 0)
  have hK₀ : 0 ≤ K₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hF₁_decay_bd : ∀ u : ℝ, 1 ≤ |u| → ‖F₁ (u : ℂ)‖ ≤ (K₀ * R ^ 3) * |u| ^ (-3 : ℤ) := by
    intro u hu
    have hu_pos : 0 < |u| := by linarith
    have harg : (u : ℂ) / (R : ℂ) = ((u / R : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [F₁]; rw [harg]
    by_cases h1 : 1 ≤ |u / R|
    · have hle1 : C₂ ≤ K₀ := (le_max_left C₂ 0).trans (le_max_left _ _)
      calc ‖F ((u / R : ℝ) : ℂ)‖ ≤ K₀ * |u / R| ^ (-3 : ℤ) :=
            (hC₂ (u / R) h1).trans (mul_le_mul_of_nonneg_right hle1 (by positivity))
        _ = (K₀ * R ^ 3) * |u| ^ (-3 : ℤ) := by
            rw [abs_div, abs_of_pos hR, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, div_pow]
            field_simp [hu_pos.ne', hR.ne']
    · push Not at h1
      have hle_B : ‖F ((u / R : ℝ) : ℂ)‖ ≤ K₀ :=
        (hB (u / R) (abs_le.mp h1.le)).trans ((le_max_left B 0).trans (le_max_right _ _))
      have hu_lt_R : |u| < R := (div_lt_one hR).mp (by rwa [abs_div, abs_of_pos hR] at h1)
      have hpow : |u| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_lt_R.le 3
      calc ‖F ((u / R : ℝ) : ℂ)‖ ≤ K₀ := hle_B
        _ = (K₀ * |u| ^ 3) * |u| ^ (-3 : ℤ) := by
            rw [zpow_neg, zpow_ofNat]; field_simp [hu_pos.ne']
        _ ≤ (K₀ * R ^ 3) * |u| ^ (-3 : ℤ) := by gcongr
  have hF₁_decay : ∃ C, ∀ u : ℝ, 1 ≤ |u| → ‖F₁ (u : ℂ)‖ ≤ C * |u| ^ (-3 : ℤ) :=
    ⟨K₀ * R ^ 3, hF₁_decay_bd⟩
  let term₁ : ℕ → ℂ → ℂ := fun r z ↦
    F₁ (besselJNatZero 1 r : ℂ) * Complex.besselHermiteA r z +
      deriv F₁ (besselJNatZero 1 r : ℂ) * Complex.besselHermiteB r z
  obtain ⟨hint_term, hsum_int_norm⟩ :=
    Complex.summable_integral_norm_besselHermite_term_mul hF₁_diff hF₁_exp hF₁_decay
  have hhas_c := MeasureTheory.hasSum_integral_of_summable_integral_norm hint_term hsum_int_norm
  have htsum_pt : (fun u : ℝ ↦ ∑' r : ℕ, term₁ r (u : ℂ) * (u : ℂ)) =
      fun u : ℝ ↦ F₁ (u : ℂ) * (u : ℂ) := funext fun u ↦ by
    rw [tsum_mul_right, ← Complex.eq_tsum_besselHermite_of_expType_two
      hF₁_diff hF₁_even hF₁_exp hF₁_decay (u : ℂ)]
  rw [htsum_pt] at hhas_c
  have hF₁_int : IntegrableOn (fun u : ℝ ↦ F₁ (u : ℂ) * (u : ℂ)) (Ioi 0) := by
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
    refine ⟨((hF₁_diff.continuous.comp Complex.continuous_ofReal).mul
      Complex.continuous_ofReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      (K₀ * R ^ 3)).mono'
      (((hF₁_diff.continuous.comp Complex.continuous_ofReal).mul
        Complex.continuous_ofReal).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu_pos : 0 < u := by linarith
    have hu_abs : 1 ≤ |u| := by rw [abs_of_pos hu_pos]; exact hu.le
    have hFu := hF₁_decay_bd u hu_abs
    rw [abs_of_pos hu_pos] at hFu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
    calc ‖F₁ (u : ℂ)‖ * u ≤ ((K₀ * R ^ 3) * u ^ (-3 : ℤ)) * u :=
          mul_le_mul_of_nonneg_right hFu hu_pos.le
      _ = (K₀ * R ^ 3) * u ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
            zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          field_simp [hu_pos.ne']
  have hterm_int_eq : ∀ r : ℕ, ∫ u in Ioi (0 : ℝ), term₁ r (u : ℂ) * (u : ℂ) =
      F₁ (besselJNatZero 1 r : ℂ) * ((2 / besselJ 0 (besselJNatZero 1 r) ^ 2 : ℝ) : ℂ) := by
    intro r
    have hA_eq : (fun u : ℝ ↦ Complex.besselHermiteA r (u : ℂ) * (u : ℂ)) =
        fun u : ℝ ↦ (((Complex.besselHermiteA r (u : ℂ)).re * u : ℝ) : ℂ) := funext fun u ↦ by
      have hre : Complex.besselHermiteA r (u : ℂ) = ((Complex.besselHermiteA r (u : ℂ)).re : ℂ) :=
        Complex.ext rfl (by simp [Complex.besselHermiteA_ofReal_im])
      rw [Complex.ofReal_mul, ← hre]
    have hB_eq : (fun u : ℝ ↦ Complex.besselHermiteB r (u : ℂ) * (u : ℂ)) =
        fun u : ℝ ↦ (((Complex.besselHermiteB r (u : ℂ)).re * u : ℝ) : ℂ) := funext fun u ↦ by
      have hre : Complex.besselHermiteB r (u : ℂ) = ((Complex.besselHermiteB r (u : ℂ)).re : ℂ) :=
        Complex.ext rfl (by simp [Complex.besselHermiteB_ofReal_im])
      rw [Complex.ofReal_mul, ← hre]
    have hintA_c := Complex.ofRealCLM.integrable_comp (Complex.integrableOn_besselHermiteA_re_mul r)
    have hintB_c := Complex.ofRealCLM.integrable_comp (Complex.integrableOn_besselHermiteB_re_mul r)
    have hintA : IntegrableOn (fun u : ℝ ↦
        F₁ (besselJNatZero 1 r : ℂ) * (Complex.besselHermiteA r (u : ℂ) * (u : ℂ))) (Ioi 0) := by
      rw [show (fun u : ℝ ↦ F₁ (besselJNatZero 1 r : ℂ) *
          (Complex.besselHermiteA r (u : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ F₁ (besselJNatZero 1 r : ℂ) *
          (((Complex.besselHermiteA r (u : ℂ)).re * u : ℝ) : ℂ)
        from funext fun u ↦ by rw [← funext_iff.mp hA_eq u]]
      exact hintA_c.const_mul _
    have hintB : IntegrableOn (fun u : ℝ ↦
        deriv F₁ (besselJNatZero 1 r : ℂ) *
          (Complex.besselHermiteB r (u : ℂ) * (u : ℂ))) (Ioi 0) := by
      rw [show (fun u : ℝ ↦ deriv F₁ (besselJNatZero 1 r : ℂ) *
          (Complex.besselHermiteB r (u : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ deriv F₁ (besselJNatZero 1 r : ℂ) *
          (((Complex.besselHermiteB r (u : ℂ)).re * u : ℝ) : ℂ)
        from funext fun u ↦ by rw [← funext_iff.mp hB_eq u]]
      exact hintB_c.const_mul _
    have hA_int_eq : ∫ u in Ioi (0 : ℝ), (((Complex.besselHermiteA r (u : ℂ)).re * u : ℝ) : ℂ) =
        ((2 / besselJ 0 (besselJNatZero 1 r) ^ 2 : ℝ) : ℂ) := by
      have hc := Complex.ofRealCLM.integral_comp_comm (Complex.integrableOn_besselHermiteA_re_mul r)
      simpa [Complex.integral_Ioi_besselHermiteA_re_mul] using hc
    have hB_int_eq : ∫ u in Ioi (0 : ℝ), (((Complex.besselHermiteB r (u : ℂ)).re * u : ℝ) : ℂ) =
        0 := by
      have hc := Complex.ofRealCLM.integral_comp_comm (Complex.integrableOn_besselHermiteB_re_mul r)
      simpa [Complex.integral_Ioi_besselHermiteB_re_mul] using hc
    have hexpand : (fun u : ℝ ↦ term₁ r (u : ℂ) * (u : ℂ)) =
        fun u : ℝ ↦ F₁ (besselJNatZero 1 r : ℂ) * (Complex.besselHermiteA r (u : ℂ) * (u : ℂ)) +
          deriv F₁ (besselJNatZero 1 r : ℂ) * (Complex.besselHermiteB r (u : ℂ) * (u : ℂ)) :=
      funext fun _ ↦ by dsimp only [term₁]; ring
    rw [hexpand, integral_add hintA hintB, integral_const_mul, integral_const_mul,
      hA_eq, hB_eq, hA_int_eq, hB_int_eq, mul_zero, add_zero]
  have hhas_re := Complex.hasSum_re hhas_c
  have hF₁_re_eq : ∀ u : ℝ, (F₁ (u : ℂ) * (u : ℂ)).re = (F₁ (u : ℂ)).re * u := fun u ↦ by
    simp [Complex.mul_re]
  have hint_re_eq : (∫ u in Ioi (0 : ℝ), F₁ (u : ℂ) * (u : ℂ)).re =
      ∫ u in Ioi (0 : ℝ), (F₁ (u : ℂ)).re * u := by
    have h := integral_re hF₁_int
    simpa [RCLike.re, hF₁_re_eq] using h.symm
  have hsummand_re : (fun r : ℕ ↦ (∫ u in Ioi (0 : ℝ), term₁ r (u : ℂ) * (u : ℂ)).re) =
      fun r : ℕ ↦ (F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re *
        (2 / besselJ 0 (besselJNatZero 1 r) ^ 2) := funext fun r ↦ by
    rw [hterm_int_eq r]
    have harg : (besselJNatZero 1 r : ℂ) / (R : ℂ) =
        ((besselJNatZero 1 r / R : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [F₁]; rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  rw [hsummand_re, hint_re_eq] at hhas_re
  let g : ℝ → ℝ := fun u ↦ (F₁ (u : ℂ)).re * u
  have hg_int : IntegrableOn g (Ioi 0) :=
    (Complex.reCLM.integrable_comp hF₁_int).congr
      (Eventually.of_forall fun u ↦ by simp [g, Complex.mul_re])
  have hg_comp_int : IntegrableOn (fun t : ℝ ↦ g (R * t)) (Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 hR).mpr (by simpa using hg_int)
  have hg_scale : ∀ t : ℝ, g (R * t) = R * ((F (t : ℂ)).re * t) := fun t ↦ by
    dsimp only [g, F₁]
    have harg : ((R * t : ℝ) : ℂ) / (R : ℂ) = (t : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    rw [harg]; ring
  have hF_re_int : IntegrableOn (fun t : ℝ ↦ (F (t : ℂ)).re * t) (Ioi 0) := by
    refine (hg_comp_int.const_mul R⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hg_scale t, inv_mul_cancel_left₀ hR.ne']
  have hint_scale : ∫ t in Ioi (0 : ℝ), (F (t : ℂ)).re * t =
      (1 / R ^ 2) * ∫ u in Ioi (0 : ℝ), g u := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 hR
    rw [mul_zero, smul_eq_mul, funext hg_scale, integral_const_mul] at hcomp
    field_simp [hR.ne'] at hcomp ⊢
    linarith
  have hhas_scaled := hhas_re.mul_left (1 / R ^ 2)
  have hterm_scaled : (fun r : ℕ ↦ (1 / R ^ 2) *
        ((F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re *
          (2 / besselJ 0 (besselJNatZero 1 r) ^ 2))) =
      fun r : ℕ ↦ (2 / R ^ 2) * (F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re /
        besselJ 0 (besselJNatZero 1 r) ^ 2 := funext fun _ ↦ by ring
  rw [hterm_scaled, ← hint_scale] at hhas_scaled
  refine ⟨hhas_scaled.summable, hF_re_int, ?_⟩
  have hpull : ∑' r : ℕ, (2 / R ^ 2) * (F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re /
        besselJ 0 (besselJNatZero 1 r) ^ 2 =
      (2 / R ^ 2) * ∑' r : ℕ, (F ((besselJNatZero 1 r / R : ℝ) : ℂ)).re /
        besselJ 0 (besselJNatZero 1 r) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext r; ring
  rw [← hhas_scaled.tsum_eq, hpull]

/-! ### 2. Specialization to Sextic Three-Bessel Half-Line Integrals -/

private lemma besselJ_sextic_sampling_aux (k m n : ℕ) :
    Summable (fun r : ℕ ↦
      besselJ (k : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
        besselJ (m : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
        besselJ (n : ℝ) (besselJNatZero 1 r / 3) ^ 2 /
        besselJ 0 (besselJNatZero 1 r) ^ 2) ∧
      ∫ t in Ioi (0 : ℝ),
        besselJ (k : ℝ) t ^ 2 * besselJ (m : ℝ) t ^ 2 * besselJ (n : ℝ) t ^ 2 * t =
        (2 / 9 : ℝ) * ∑' r : ℕ,
          besselJ (k : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
            besselJ (m : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
            besselJ (n : ℝ) (besselJNatZero 1 r / 3) ^ 2 /
            besselJ 0 (besselJNatZero 1 r) ^ 2 := by
  let F : ℂ → ℂ := fun z ↦
    Complex.besselJ (k : ℂ) z ^ 2 * Complex.besselJ (m : ℂ) z ^ 2 * Complex.besselJ (n : ℂ) z ^ 2
  have hdiff_nat : ∀ p : ℕ, Differentiable ℂ (Complex.besselJ (p : ℂ)) := fun p z ↦ by
    simpa using (Complex.analyticAt_besselJ_int (p : ℤ) z).differentiableAt
  have hsq_even : ∀ (p : ℕ) (z : ℂ),
      Complex.besselJ (p : ℂ) (-z) ^ 2 = Complex.besselJ (p : ℂ) z ^ 2 := fun p z ↦ by
    have hneg := Complex.besselJ_int_neg (p : ℤ) z
    simp only [Int.cast_natCast, zpow_natCast] at hneg
    rw [hneg, mul_pow, ← pow_mul, mul_comm p 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hF_diff : Differentiable ℂ F :=
    (((hdiff_nat k).pow 2).mul ((hdiff_nat m).pow 2)).mul ((hdiff_nat n).pow 2)
  have hF_even : ∀ z : ℂ, F (-z) = F z := fun z ↦ by
    simp only [F, hsq_even]
  have hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * (3 : ℝ) * |z.im|) := by
    refine ⟨1, fun z ↦ ?_⟩
    dsimp only [F]
    rw [one_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hk := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_besselJ_natCast_le_exp_abs_im k z) 2
    have hm := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_besselJ_natCast_le_exp_abs_im m z) 2
    have hn := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_besselJ_natCast_le_exp_abs_im n z) 2
    calc ‖Complex.besselJ (k : ℂ) z‖ ^ 2 * ‖Complex.besselJ (m : ℂ) z‖ ^ 2 *
          ‖Complex.besselJ (n : ℂ) z‖ ^ 2
        ≤ Real.exp |z.im| ^ 2 * Real.exp |z.im| ^ 2 * Real.exp |z.im| ^ 2 :=
          mul_le_mul (mul_le_mul hk hm (by positivity) (by positivity)) hn
            (by positivity) (by positivity)
      _ = Real.exp |z.im| ^ (6 : ℕ) := by ring
      _ = Real.exp (2 * (3 : ℝ) * |z.im|) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hF_ofReal : ∀ t : ℝ, F (t : ℂ) =
      ((besselJ (k : ℝ) t ^ 2 * besselJ (m : ℝ) t ^ 2 * besselJ (n : ℝ) t ^ 2 : ℝ) : ℂ) := by
    intro t
    have hcast : ∀ p : ℕ, Complex.besselJ (p : ℂ) (t : ℂ) = ((besselJ (p : ℝ) t : ℝ) : ℂ) :=
      fun p ↦ by simpa using (ofReal_besselJ_intCast (p : ℤ) t).symm
    dsimp only [F]; rw [hcast k, hcast m, hcast n]; push_cast; rfl
  have hsq_decay : ∀ p : ℕ, ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → besselJ (p : ℝ) x ^ 2 ≤ C / x := fun p ↦ by
    obtain ⟨K, hK, hbd⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (p : ℝ)
    refine ⟨K ^ 2, sq_nonneg K, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
    rwa [sq_abs, mul_pow, ← Real.rpow_natCast (x ^ _), Nat.cast_ofNat,
      ← Real.rpow_mul hx_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one, ← div_eq_mul_inv] at hsq
  obtain ⟨Ck, hCk_nn, hCk⟩ := hsq_decay k
  obtain ⟨Cm, hCm_nn, hCm⟩ := hsq_decay m
  obtain ⟨Cn, hCn_nn, hCn⟩ := hsq_decay n
  have hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ) := by
    refine ⟨Ck * Cm * Cn, fun t ht ↦ ?_⟩
    have ht_pos : 0 < |t| := by linarith
    have hF_abs : ‖F (t : ℂ)‖ = ‖F ((|t| : ℝ) : ℂ)‖ := by
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, Complex.ofReal_neg, hF_even]
    rw [hF_abs, hF_ofReal |t|, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    calc besselJ (k : ℝ) |t| ^ 2 * besselJ (m : ℝ) |t| ^ 2 * besselJ (n : ℝ) |t| ^ 2
        ≤ (Ck / |t|) * (Cm / |t|) * (Cn / |t|) :=
          mul_le_mul (mul_le_mul (hCk |t| ht) (hCm |t| ht) (sq_nonneg _) (by positivity))
            (hCn |t| ht) (sq_nonneg _) (by positivity)
      _ = (Ck * Cm * Cn) * |t| ^ (-3 : ℤ) := by
          rw [zpow_neg, zpow_ofNat]; field_simp [ht_pos.ne']
  obtain ⟨hsum_raw, _, hint_eq⟩ :=
    integral_Ioi_mul_eq_tsum_besselJNatZero_one (by norm_num : (0 : ℝ) < 3)
      hF_diff hF_even hF_exp hF_decay
  have hre_eq : ∀ x : ℝ, (F (x : ℂ)).re =
      besselJ (k : ℝ) x ^ 2 * besselJ (m : ℝ) x ^ 2 * besselJ (n : ℝ) x ^ 2 := fun x ↦ by
    rw [hF_ofReal x, Complex.ofReal_re]
  simp only [hre_eq, show (2 : ℝ) / 3 ^ 2 = 2 / 9 by norm_num] at hsum_raw hint_eq
  refine ⟨?_, hint_eq⟩
  exact (hsum_raw.mul_left (9 / 2 : ℝ)).congr fun r ↦ by ring

/-- Summability of the cardinal Bessel series at scale `R = 3` for the sextic three-Bessel
product `besselJ k t ^ 2 * besselJ m t ^ 2 * besselJ n t ^ 2`. -/
theorem summable_besselJ_sextic_besselJNatZero_one (k m n : ℕ) :
    Summable (fun r : ℕ ↦
      besselJ (k : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
        besselJ (m : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
        besselJ (n : ℝ) (besselJNatZero 1 r / 3) ^ 2 /
        besselJ 0 (besselJNatZero 1 r) ^ 2) :=
  (besselJ_sextic_sampling_aux k m n).1

/-- **Grozev–Rahman Cardinal Bessel Series for the Sextic Three-Bessel Integral**:
for all `k m n : ℕ`, the weighted half-line integral
`∫ t in Ioi (0 : ℝ), besselJ k t ^ 2 * besselJ m t ^ 2 * besselJ n t ^ 2 * t` equals `(2 / 9)`
times `∑' r, besselJ k (j_{1,r}/3)^2 * besselJ m (j_{1,r}/3)^2 * besselJ n (j_{1,r}/3)^2 /
J_0(j_{1,r})^2`. -/
theorem integral_Ioi_besselJ_sextic_eq_tsum_besselJNatZero_one (k m n : ℕ) :
    ∫ t in Ioi (0 : ℝ),
        besselJ (k : ℝ) t ^ 2 * besselJ (m : ℝ) t ^ 2 * besselJ (n : ℝ) t ^ 2 * t =
      (2 / 9 : ℝ) * ∑' r : ℕ,
        besselJ (k : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
          besselJ (m : ℝ) (besselJNatZero 1 r / 3) ^ 2 *
          besselJ (n : ℝ) (besselJNatZero 1 r / 3) ^ 2 /
          besselJ 0 (besselJNatZero 1 r) ^ 2 :=
  (besselJ_sextic_sampling_aux k m n).2

end Real

end
