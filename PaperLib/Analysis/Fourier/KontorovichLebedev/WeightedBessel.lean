module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted Bessel Suprema, Szegő's Theorem, and Canonical Landau–Airy Constants

Reusable real-analytic infrastructure for uniform weighted bounds on Bessel functions of the first
kind `Real.besselJ` and Airy functions `Real.airyAi`:

1. **Weighted Bessel supremum and Szegő's theorem**: `PaperLib.Real.besselJWeightedSup ν` ($c_\nu =
   \sup_{x \ge 0} \sqrt{x}\,|J_\nu(x)|$), boundedness for $\nu \ge -1/2$, and Szegő's exact value
   $c_\nu = \sqrt{2/\pi}$ across $|\nu| \le 1/2$ via monotonicity of the Liouville–Sonin energy
   functional $E(x) = u(x)^2 + u'(x)^2 / q(x)$ on $u(x) = \sqrt{x}\,J_\nu(x)$.
2. **Canonical Landau–Airy constants and Olenko's bound**: `PaperLib.Real.landauConstant`
   ($b = 2^{1/3}\sup_{t \in \mathbb{R}} |\mathrm{Ai}(t)| > 0.67$), `PaperLib.Real.airyZeroScale`
   ($\alpha = 2^{-1/3}\inf\{t > 0 : \mathrm{Ai}(-t) = 0\} > 3/2$), and `PaperLib.Real.olenkoBound`,
   with `1 < PaperLib.Real.olenkoBound ν` for all $\nu > 0$.

## Main declarations

* `PaperLib.Real.besselJWeightedSup`, `PaperLib.Real.bddAbove_sqrt_mul_abs_besselJ`,
  `PaperLib.Real.sqrt_mul_abs_besselJ_le_besselJWeightedSup`,
  `PaperLib.Real.besselJWeightedSup_nonneg`, `PaperLib.Real.besselJWeightedSup_eq_sqrt_two_div_pi`.
* `PaperLib.Real.landauConstant`, `PaperLib.Real.airyZeroScale`, `PaperLib.Real.olenkoBound`,
  `PaperLib.Real.bddAbove_range_abs_airyAi`, `PaperLib.Real.lt_landauConstant`,
  `PaperLib.Real.nonempty_pos_airyAi_neg_eq_zero`, `PaperLib.Real.airyAi_neg_pos_of_mem_Ioc`,
  `PaperLib.Real.three_div_two_lt_airyZeroScale`, `PaperLib.Real.one_lt_olenkoBound`.

## References

* S. Yakubovich, *Upper bounds and asymptotic expansion for Macdonald's function and the
  summability of the Kontorovich-Lebedev integrals*, arXiv:2211.03435 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Weighted Bessel supremum and Szegő's theorem -/

/-- Weighted supremum $c_\nu = \sup_{x \ge 0} \sqrt{x}\,|J_\nu(x)|$ of the Bessel function of the
first kind on $[0, \infty)$. -/
def besselJWeightedSup (ν : ℝ) : ℝ :=
  sSup (Set.image (fun x : ℝ ↦ Real.sqrt x * |Real.besselJ ν x|) (Set.Ici 0))

/-- Unfolding formula for `PaperLib.Real.besselJWeightedSup`. -/
theorem besselJWeightedSup_def (ν : ℝ) :
    besselJWeightedSup ν =
      sSup (Set.image (fun x : ℝ ↦ Real.sqrt x * |Real.besselJ ν x|) (Set.Ici 0)) := by rfl

/-- For every order $\nu \ge -1/2$, the weighted Bessel profile $x \mapsto \sqrt{x}\,|J_\nu(x)|$
is bounded above on $[0, \infty)$. -/
theorem bddAbove_sqrt_mul_abs_besselJ {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    BddAbove (Set.image (fun x : ℝ ↦ Real.sqrt x * |Real.besselJ ν x|) (Set.Ici 0)) := by
  obtain ⟨C₁, hC₁, htail⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all ν
  let g : ℝ → ℝ := fun x ↦
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re
  have hg_cont : Continuous g := Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (f := fun x : ℝ ↦ (ν + 1, -((x / 2) ^ 2))) (by fun_prop)
  obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hg_cont.abs.continuousOn
  refine ⟨max ((2 : ℝ) ^ (-ν) * |g xm|) C₁, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  rcases hx.eq_or_lt with rfl | hx0
  · simp [le_max_of_le_right hC₁.le]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hpow : sqrt x * |(x / 2) ^ ν| ≤ (2 : ℝ) ^ (-ν) := by
        rw [abs_of_pos (rpow_pos_of_pos (half_pos hx0) ν), div_eq_mul_inv,
          mul_rpow hx0.le (by positivity), inv_rpow zero_le_two, ← rpow_neg zero_le_two,
          sqrt_eq_rpow, ← mul_assoc, ← rpow_add hx0]
        exact (mul_le_mul_of_nonneg_right (rpow_le_one hx0.le hx1 (by linarith))
          (by positivity)).trans_eq (one_mul _)
      rw [besselJ_eq_rpow_mul, abs_mul, ← mul_assoc]
      exact (mul_le_mul hpow (hxm ⟨hx0.le, hx1⟩) (abs_nonneg _) (by positivity)).trans
        (le_max_left _ _)
    · have hcancel : sqrt x * (C₁ * x ^ (-(1 / 2 : ℝ))) = C₁ := by
        rw [mul_left_comm, sqrt_eq_rpow, ← rpow_add hx0, add_neg_cancel, rpow_zero, mul_one]
      exact ((mul_le_mul_of_nonneg_left (htail x hx1.le) (sqrt_nonneg x)).trans_eq hcancel).trans
        (le_max_right _ _)

/-- Pointwise upper bound $\sqrt{x}\,|J_\nu(x)| \le c_\nu$ for $\nu \ge -1/2$ and $x \ge 0$. -/
theorem sqrt_mul_abs_besselJ_le_besselJWeightedSup {ν x : ℝ} (hν : -1 / 2 ≤ ν) (hx : 0 ≤ x) :
    Real.sqrt x * |Real.besselJ ν x| ≤ besselJWeightedSup ν :=
  le_csSup (bddAbove_sqrt_mul_abs_besselJ hν) (mem_image_of_mem _ hx)

/-- `PaperLib.Real.besselJWeightedSup ν` is nonnegative for every real order `ν`. -/
theorem besselJWeightedSup_nonneg (ν : ℝ) : 0 ≤ besselJWeightedSup ν := by
  rw [besselJWeightedSup_def]
  by_cases h : BddAbove (Set.image (fun x : ℝ ↦ Real.sqrt x * |Real.besselJ ν x|) (Set.Ici 0))
  · exact le_csSup h ⟨0, mem_Ici.mpr le_rfl, by simp⟩
  · rw [Real.sSup_of_not_bddAbove h]

private lemma tendsto_sqrt_mul_besselJ_sub_cos_atTop {μ : ℝ} (hμ : -1 / 2 < μ) :
    Tendsto (fun x : ℝ ↦ sqrt x * besselJ μ x - sqrt (2 / π) * cos (hankelPhase μ x))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le hμ 1
  set K : ℝ := C + sqrt (2 / π) * |hankelCoeff μ 1|
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop one_pos).const_mul K)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have happrox : sqrt x * hankelCosApprox μ 1 x = sqrt (2 / π) * cos (hankelPhase μ x) -
      sqrt (2 / π) * sin (hankelPhase μ x) * hankelCoeff μ 1 * x⁻¹ := by
    rw [hankelCosApprox_def, hankelEvenPoly_succ, hankelEvenPoly_zero, hankelOddPoly_succ,
      hankelOddPoly_zero, hankelCoeff_zero]
    simp only [zero_add, pow_zero, mul_zero, inv_one, mul_one, pow_one, one_mul]
    have hsq : sqrt x * sqrt (2 / (π * x)) = sqrt (2 / π) := by
      rw [← sqrt_mul hx0.le]; congr 1; field_simp [hx0.ne', pi_ne_zero]
    linear_combination (cos (hankelPhase μ x) -
      sin (hankelPhase μ x) * (hankelCoeff μ 1 * x⁻¹)) * hsq
  have h1 : |sqrt x * besselJ μ x - sqrt x * hankelCosApprox μ 1 x| ≤ C * x ^ (-1 : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (sqrt_pos.mpr hx0)]
    calc sqrt x * |besselJ μ x - hankelCosApprox μ 1 x|
        ≤ sqrt x * (C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (hbd x hx) (sqrt_nonneg x)
      _ = C * x ^ (-2 : ℝ) := by
          rw [mul_left_comm, sqrt_eq_rpow, ← rpow_add hx0]; congr 2; norm_num
      _ ≤ C * x ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx (by norm_num)) hC
  have h2 : |sqrt (2 / π) * sin (hankelPhase μ x) * hankelCoeff μ 1 * x⁻¹| ≤
      sqrt (2 / π) * |hankelCoeff μ 1| * x ^ (-1 : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sqrt_pos.mpr (by positivity)), abs_inv,
      abs_of_pos hx0, ← rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)) (abs_nonneg _))
      (rpow_nonneg hx0.le _)
  rw [norm_eq_abs, show sqrt x * besselJ μ x - sqrt (2 / π) * cos (hankelPhase μ x) =
      (sqrt x * besselJ μ x - sqrt x * hankelCosApprox μ 1 x) -
        sqrt (2 / π) * sin (hankelPhase μ x) * hankelCoeff μ 1 * x⁻¹ by linarith [happrox]]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [K]; ring))

private lemma liouville_ode_sqrt_mul_besselJ_aux (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    let u : ℝ → ℝ := fun y ↦ sqrt y * besselJ ν y
    let u' : ℝ → ℝ := fun y ↦ 1 / (2 * sqrt y) * besselJ ν y + sqrt y * deriv (besselJ ν) y
    HasDerivAt u (u' x) x ∧ HasDerivAt u' (-(1 + (1 / 4 - ν ^ 2) / x ^ 2) * u x) x := by
  intro u u'; have hs : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hd2 : HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x := by
    have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
      filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
    have hd := (((hasDerivAt_besselJ_div (ν - 1) hx).sub
      (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq hev
    simpa only [hd.deriv] using hd
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * sqrt y)) (-(1 / (4 * x * sqrt x))) x := by
    refine ((((hasDerivAt_sqrt hx.ne').const_mul 2).inv
      (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ one_div (2 * sqrt y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  refine ⟨(hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt, ?_⟩
  refine ((hd_inv.mul (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt).add
    ((hasDerivAt_sqrt hx.ne').mul hd2)).congr_deriv ?_
  have hode := sq_mul_deriv_deriv_besselJ_add ν hx
  dsimp only [u]; field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; linear_combination 8 * x * hode

/-- **Szegő's theorem for the weighted Bessel supremum**: for every real order $\nu$ with
$|\nu| \le 1/2$, $\sup_{x \ge 0} \sqrt{x}\,|J_\nu(x)| = \sqrt{2 / \pi}$. -/
theorem besselJWeightedSup_eq_sqrt_two_div_pi {ν : ℝ} (hν : |ν| ≤ 1 / 2) :
    besselJWeightedSup ν = Real.sqrt (2 / Real.pi) := by
  have hν_lo : -1 / 2 ≤ ν := by linarith [(abs_le.mp hν).1]
  have hν_hi : ν ≤ 1 / 2 := (abs_le.mp hν).2
  rcases eq_or_lt_of_le hν_lo with h_eq | hν_gt
  · subst h_eq
    refine le_antisymm (by
      rw [besselJWeightedSup_def]
      refine csSup_le (Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩) ?_
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      rcases hx.eq_or_lt with rfl | hx0
      · simp only [sqrt_zero, zero_mul]; exact sqrt_nonneg _
      · rw [besselJ_neg_one_half hx0, abs_mul, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc,
          ← sqrt_mul hx0.le, show x * (2 / (π * x)) = 2 / π by field_simp [hx0.ne']]
        exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one x)) ?_
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hval : sqrt (2 * π) * |besselJ (-1 / 2) (2 * π)| = sqrt (2 / π) := by
      rw [besselJ_neg_one_half h2pi, cos_two_pi, mul_one, abs_of_nonneg (sqrt_nonneg _),
        ← sqrt_mul h2pi.le]; congr 1; field_simp [pi_ne_zero]
    exact hval ▸ sqrt_mul_abs_besselJ_le_besselJWeightedSup le_rfl h2pi.le
  · set c : ℝ := 1 / 4 - ν ^ 2
    have hc : 0 ≤ c := by dsimp [c]; nlinarith
    let u : ℝ → ℝ := fun x ↦ sqrt x * besselJ ν x
    let u' : ℝ → ℝ := fun x ↦ 1 / (2 * sqrt x) * besselJ ν x + sqrt x * deriv (besselJ ν) x
    let q : ℝ → ℝ := fun x ↦ 1 + c / x ^ 2
    let E : ℝ → ℝ := fun x ↦ (u x) ^ 2 + (u' x) ^ 2 / q x
    have hq_ge : ∀ {x : ℝ}, 0 < x → 1 ≤ q x := fun {x} hx ↦ by
      dsimp [q]; linarith [show 0 ≤ c / x ^ 2 by positivity]
    have hE_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt E ((u' x) ^ 2 * (2 * c / x ^ 3) / (q x) ^ 2) x := fun x hx ↦ by
      have hqx : 0 < q x := zero_lt_one.trans_le (hq_ge hx)
      have hode := liouville_ode_sqrt_mul_besselJ_aux ν hx
      have hq_d : HasDerivAt q (-(2 * c / x ^ 3)) x := by
        refine ((((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).const_mul c).const_add 1
          |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [q]; rw [div_eq_mul_inv])
          ).congr_deriv ?_
        field_simp [hx.ne']; ring
      have hd_u : HasDerivAt (fun y ↦ (u y) ^ 2) (2 * u x * u' x) x :=
        (hode.1.pow 2).congr_deriv (by ring)
      have hd_u' : HasDerivAt (fun y ↦ (u' y) ^ 2) (2 * u' x * (-q x * u x)) x :=
        (hode.2.pow 2).congr_deriv (by dsimp only [q, c, u']; ring)
      refine (hd_u.add (hd_u'.div hq_d hqx.ne')).congr_deriv ?_
      field_simp [hqx.ne']; ring
    have hE_mono : MonotoneOn E (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx ↦ (hE_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx; exact (hE_deriv x hx).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Ioi] at hx; rw [(hE_deriv x hx).deriv]
          have : 0 < x := hx; have : 0 < q x := zero_lt_one.trans_le (hq_ge hx); positivity
    have hu_asymp := tendsto_sqrt_mul_besselJ_sub_cos_atTop hν_gt
    have hu'_asymp : Tendsto (fun x : ℝ ↦ u' x + sqrt (2 / π) * sin (hankelPhase ν x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (ν + 1 / 2) * x⁻¹ * u x) atTop (𝓝 0) := by
        set M : ℝ := sqrt (2 / π) + 1
        refine squeeze_zero_norm' ?_
          (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul (|ν + 1 / 2| * M)))
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hu_asymp.eventually (Metric.ball_mem_nhds 0 one_pos)] with x hx0 hx
        rw [dist_zero_right, norm_eq_abs] at hx
        have hMx : |u x| ≤ M := by
          have hcos : |sqrt (2 / π) * cos (hankelPhase ν x)| ≤ sqrt (2 / π) := by
            rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
            exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
          dsimp [M]; linarith [abs_sub_abs_le_abs_sub (u x) (sqrt (2 / π) * cos (hankelPhase ν x))]
        rw [norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hx0]
        exact (mul_le_mul_of_nonneg_left hMx (by positivity)).trans_eq (by ring)
      have hsub := h1.sub (tendsto_sqrt_mul_besselJ_sub_cos_atTop (μ := ν + 1) (by linarith))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hs : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
      have hph : cos (hankelPhase (ν + 1) x) = sin (hankelPhase ν x) := by
        rw [hankelPhase_def, hankelPhase_def,
          show x - (ν + 1) * π / 2 - π / 4 = (x - ν * π / 2 - π / 4) - π / 2 by ring,
          cos_sub_pi_div_two]
      have hx_inv : x⁻¹ * sqrt x = 1 / sqrt x := by
        rw [eq_div_iff hs, mul_assoc, mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']
      dsimp only [u', u]; rw [deriv_besselJ ν hx, hph, mul_sub,
        show sqrt x * (ν / x * besselJ ν x) = ν * (x⁻¹ * sqrt x) * besselJ ν x by ring,
        show (ν + 1 / 2) * x⁻¹ * (sqrt x * besselJ ν x) =
          (ν + 1 / 2) * (x⁻¹ * sqrt x) * besselJ ν x by ring, hx_inv]; ring
    have hsq_diff : ∀ {f g : ℝ → ℝ}, (∀ x, |g x| ≤ sqrt (2 / π)) →
        Tendsto (fun x ↦ f x - g x) atTop (𝓝 0) →
        Tendsto (fun x ↦ (f x) ^ 2 - (g x) ^ 2) atTop (𝓝 0) := fun {f g} hg hf ↦ by
      set K : ℝ := 2 * sqrt (2 / π) + 1
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, norm_zero] using hf.norm.const_mul K)
      filter_upwards [hf.eventually (Metric.ball_mem_nhds 0 one_pos)] with x hx
      rw [dist_zero_right, norm_eq_abs] at hx
      have hsum : |f x + g x| ≤ K := by
        have hfg : |f x + g x| ≤ |f x - g x| + (|g x| + |g x|) := by
          rw [show f x + g x = (f x - g x) + (g x + g x) by ring]
          exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        dsimp [K]; linarith [hg x]
      rw [norm_eq_abs, show (f x) ^ 2 - (g x) ^ 2 = (f x + g x) * (f x - g x) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have hu2_lim := hsq_diff (g := fun x ↦ sqrt (2 / π) * cos (hankelPhase ν x))
      (fun x ↦ by rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]; exact
        mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)) hu_asymp
    have hu'2_lim := hsq_diff (g := fun x ↦ -(sqrt (2 / π) * sin (hankelPhase ν x)))
      (fun x ↦ by rw [abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]; exact
        mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _))
      (by simpa [sub_neg_eq_add] using hu'_asymp)
    have hq_lim : Tendsto q atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ c * (x ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul c
      simpa [q, div_eq_mul_inv] using tendsto_const_nhds.add h0
    have hE_lim : Tendsto E atTop (𝓝 (2 / π)) := by
      let ψ2 : ℝ → ℝ := fun x ↦ (-(sqrt (2 / π) * sin (hankelPhase ν x))) ^ 2
      have hdiv1 : Tendsto (fun x ↦ ((u' x) ^ 2 - ψ2 x) / q x) atTop (𝓝 0) := by
        simpa only [zero_div, Pi.div_def] using hu'2_lim.div hq_lim one_ne_zero
      have hdiv2 : Tendsto (fun x ↦ ψ2 x * ((q x)⁻¹ - 1)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun x ↦ (q x)⁻¹ - 1) atTop (𝓝 0) := by
          simpa using (hq_lim.inv₀ one_ne_zero).sub_const 1
        refine squeeze_zero_norm' ?_
          (by simpa only [mul_zero, norm_zero] using hinv.norm.const_mul (2 / π))
        filter_upwards with x; rw [norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        dsimp [ψ2]; rw [neg_sq, mul_pow, sq_sqrt (by positivity), abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (sin_sq_le_one _)
      have hsum := (hu2_lim.add (hdiv1.add hdiv2)).add_const (2 / π)
      rw [zero_add, zero_add, zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hqx : q x ≠ 0 := (zero_lt_one.trans_le (hq_ge hx)).ne'
      have htrig : (sqrt (2 / π) * cos (hankelPhase ν x)) ^ 2 + ψ2 x = 2 / π := by
        dsimp [ψ2]; rw [neg_sq, mul_pow, mul_pow, sq_sqrt (by positivity), ← mul_add,
          cos_sq_add_sin_sq, mul_one]
      have halg : (u' x ^ 2 - ψ2 x) / q x + ψ2 x * ((q x)⁻¹ - 1) = u' x ^ 2 / q x - ψ2 x := by
        field_simp [hqx]; ring
      dsimp only [E, u]; linarith [htrig, halg]
    refine le_antisymm ?_ ?_
    · rw [besselJWeightedSup_def]
      refine csSup_le (Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩) ?_
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      rcases hx.eq_or_lt with rfl | hx0
      · simp only [sqrt_zero, zero_mul]; exact sqrt_nonneg _
      · have hEx : E x ≤ 2 / π := ge_of_tendsto hE_lim (eventually_ge_atTop x |>.mono fun y hy ↦
          hE_mono hx0 (hx0.trans_le hy) hy)
        have hu2 : (u x) ^ 2 ≤ (sqrt (2 / π)) ^ 2 := by
          rw [sq_sqrt (by positivity)]
          exact (le_add_of_nonneg_right
            (div_nonneg (sq_nonneg _) (zero_lt_one.trans_le (hq_ge hx0)).le)).trans hEx
        simpa [u, abs_mul, abs_of_nonneg (sqrt_nonneg x)] using
          abs_le.mpr (abs_le_of_sq_le_sq' hu2 (sqrt_nonneg _))
    · let xseq : ℕ → ℝ := fun k ↦ 2 * π * ((k + 1 : ℕ) : ℝ) + ν * π / 2 + π / 4
      have hxseq_pos : ∀ k : ℕ, 0 < xseq k := fun k ↦ by
        dsimp [xseq]; have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith [pi_pos]
      have hxseq_top : Tendsto xseq atTop atTop :=
        (tendsto_atTop_add_const_right atTop _ (tendsto_atTop_add_const_right atTop _
          (((tendsto_add_atTop_nat 1).comp tendsto_id |> tendsto_natCast_atTop_atTop.comp)
            |>.const_mul_atTop (by positivity))))
      have hcomp := (hu_asymp.comp hxseq_top).add_const (sqrt (2 / π))
      rw [zero_add] at hcomp
      have hcomp' : Tendsto (fun k : ℕ ↦ u (xseq k)) atTop (𝓝 (sqrt (2 / π))) := by
        refine hcomp.congr fun k ↦ ?_
        have hcos : cos (hankelPhase ν (xseq k)) = 1 := by
          rw [hankelPhase_def]; dsimp [xseq]
          rw [show 2 * π * ((k + 1 : ℕ) : ℝ) + ν * π / 2 + π / 4 - ν * π / 2 - π / 4 =
              ((k + 1 : ℕ) : ℝ) * (2 * π) by ring, cos_nat_mul_two_pi]
        dsimp [Function.comp_apply, u]; rw [hcos, mul_one, sub_add_cancel]
      have habs := hcomp'.abs; rw [abs_of_nonneg (sqrt_nonneg _)] at habs
      exact le_of_tendsto (habs.congr fun k ↦ by simp [u, abs_mul, abs_of_nonneg (sqrt_nonneg _)])
        (Eventually.of_forall fun k ↦
          sqrt_mul_abs_besselJ_le_besselJWeightedSup hν_lo (hxseq_pos k).le)

@[simp, grind =]
theorem besselJWeightedSup_zero : besselJWeightedSup 0 = sqrt (2 / π) :=
  besselJWeightedSup_eq_sqrt_two_div_pi (by norm_num)

@[simp, grind =]
theorem besselJWeightedSup_one_half : besselJWeightedSup 2⁻¹ = sqrt (2 / π) :=
  besselJWeightedSup_eq_sqrt_two_div_pi (by norm_num)

@[simp, grind =]
theorem besselJWeightedSup_neg_one_half : besselJWeightedSup (-1 / 2) = sqrt (2 / π) :=
  besselJWeightedSup_eq_sqrt_two_div_pi (by norm_num)

/-! ### 2. Canonical Landau–Airy constants and Olenko's bound -/

/-- Landau's constant $b = 2^{1/3}\sup_{t \in \mathbb{R}} |\mathrm{Ai}(t)| \approx 0.674885\dots$
appearing in uniform Airy and Bessel upper bounds. -/
def landauConstant : ℝ :=
  (2 : ℝ) ^ (1 / 3 : ℝ) * sSup (Set.range fun t : ℝ ↦ |Real.airyAi t|)

/-- Unfolding formula for `PaperLib.Real.landauConstant`. -/
theorem landauConstant_def :
    landauConstant = (2 : ℝ) ^ (1 / 3 : ℝ) * sSup (Set.range fun t : ℝ ↦ |Real.airyAi t|) := by
  rfl

/-- Scaled first negative Airy zero constant
$\alpha = 2^{-1/3}\inf\{t > 0 : \mathrm{Ai}(-t) = 0\} \approx 1.855757\dots$. -/
def airyZeroScale : ℝ :=
  (2 : ℝ) ^ (-(1 / 3 : ℝ)) * sInf {t : ℝ | 0 < t ∧ Real.airyAi (-t) = 0}

/-- Unfolding formula for `PaperLib.Real.airyZeroScale`. -/
theorem airyZeroScale_def :
    airyZeroScale = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * sInf {t : ℝ | 0 < t ∧ Real.airyAi (-t) = 0} := by
  rfl

/-- Olenko's uniform upper bound function
$b\bigl(\nu^{1/3} + \alpha / \nu^{1/3} + 3\alpha^2 / (10\nu)\bigr)^{1/2}$ for $c_\nu$
($\nu > 0$). -/
def olenkoBound (ν : ℝ) : ℝ :=
  landauConstant *
    (ν ^ (1 / 3 : ℝ) + airyZeroScale / ν ^ (1 / 3 : ℝ) +
      3 * airyZeroScale ^ 2 / (10 * ν)) ^ (1 / 2 : ℝ)

/-- Unfolding formula for `PaperLib.Real.olenkoBound`. -/
theorem olenkoBound_def (ν : ℝ) :
    olenkoBound ν = landauConstant *
      (ν ^ (1 / 3 : ℝ) + airyZeroScale / ν ^ (1 / 3 : ℝ) +
        3 * airyZeroScale ^ 2 / (10 * ν)) ^ (1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem olenkoBound_zero : olenkoBound 0 = 0 := by rw [olenkoBound_def]; simp

/-- `|Real.airyAi|` is bounded above on all of `ℝ`. -/
theorem bddAbove_range_abs_airyAi : BddAbove (Set.range fun t : ℝ ↦ |Real.airyAi t|) := by
  have hd_ai' : Differentiable ℝ (deriv airyAi) := by
    simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
  let g : ℝ → ℝ := fun s ↦ airyAi (-s)
  let g' : ℝ → ℝ := fun s ↦ -deriv airyAi (-s)
  let F : ℝ → ℝ := fun s ↦ (g s) ^ 2 + (g' s) ^ 2 / s
  have hF_deriv : ∀ s : ℝ, 0 < s → HasDerivAt F (-((g' s) ^ 2 / s ^ 2)) s := fun s hs ↦ by
    have hg1 : HasDerivAt g (g' s) s :=
      ((differentiable_airyAi (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv
        (by dsimp [g']; ring)
    have hg2 : HasDerivAt g' (-s * g s) s :=
      (((hd_ai' (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).neg).congr_deriv
        (by rw [deriv_deriv_airyAi]; dsimp [g]; ring)
    refine ((hg1.pow 2).add ((hg2.pow 2).div (hasDerivAt_id' s) hs.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; field_simp [hs.ne']; ring
  have hF_anti : AntitoneOn F (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun s hs ↦ (hF_deriv s (zero_lt_one.trans_le hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hF_deriv s (zero_lt_one.trans hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hF_deriv s (zero_lt_one.trans hs)).deriv]
        linarith [show 0 ≤ (g' s) ^ 2 / s ^ 2 by positivity]
  obtain ⟨tm, -, htm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨-1, left_mem_Icc.mpr (by norm_num)⟩ : (Icc (-1 : ℝ) 0).Nonempty)
    continuous_airyAi.abs.continuousOn
  refine ⟨max (max (airyAi 0) |airyAi tm|) (sqrt (F 1)), ?_⟩
  rintro _ ⟨t, rfl⟩; dsimp only
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_pos (airyAi_pos_of_nonneg ht0)]
    exact (strictAntiOn_airyAi_Ici.antitoneOn (mem_Ici.mpr le_rfl) ht0 ht0).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rcases le_or_gt (-1) t with ht1 | ht1
    · exact (htm ⟨ht1, ht0.le⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hs1 : 1 ≤ -t := by linarith
      have hs0 : 0 < -t := by linarith
      have hsq : (airyAi t) ^ 2 ≤ (sqrt (F 1)) ^ 2 := by
        rw [sq_sqrt (by dsimp [F]; positivity : 0 ≤ F 1), show airyAi t = g (-t) by simp [g]]
        exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hs0.le)).trans
          (hF_anti (mem_Ici.mpr le_rfl) hs1 hs1)
      exact (abs_le.mpr (abs_le_of_sq_le_sq' hsq (sqrt_nonneg _))).trans (le_max_right _ _)

private lemma sum_even_le_hasSum_alternating {a : ℕ → ℝ} {S : ℝ}
    (hs : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) S)
    (K : ℕ) (hdec : ∀ k : ℕ, K ≤ k → a (2 * k + 1) ≤ a (2 * k)) :
    (∑ n ∈ Finset.range (2 * K), (-1 : ℝ) ^ n * a n) ≤ S := by
  let s : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (2 * k), (-1 : ℝ) ^ n * a n
  have hmono : ∀ m : ℕ, s K ≤ s (K + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : s (K + (m + 1)) = s (K + m) + (a (2 * (K + m)) - a (2 * (K + m) + 1)) := by
        dsimp [s]; rw [show 2 * (K + (m + 1)) = 2 * (K + m) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]; ring
      linarith [hdec (K + m) (Nat.le_add_right K m)]
  have h2 : StrictMono (fun m : ℕ ↦ 2 * (K + m)) := fun _ _ hij ↦ by dsimp; omega
  exact ge_of_tendsto (hs.tendsto_sum_nat.comp h2.tendsto_atTop) (Eventually.of_forall hmono)

private lemma airyAi_neg_hasSum_alternating (t : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n *
      ((3 : ℝ) ^ (-2 / 3 : ℝ) * ((t ^ 3 / 9) ^ n / (n ! * Gamma (2 / 3 + n))) +
        (3 : ℝ) ^ (-4 / 3 : ℝ) * t * ((t ^ 3 / 9) ^ n / (n ! * Gamma (4 / 3 + n)))))
      (airyAi (-t)) := by
  refine (hasSum_airyAi_gamma (-t)).congr_fun fun n ↦ ?_
  rw [show ((-t) ^ 3 / 9) ^ n = (-1 : ℝ) ^ n * (t ^ 3 / 9) ^ n by
    rw [show (-t) ^ 3 / 9 = (-1 : ℝ) * (t ^ 3 / 9) by ring, mul_pow]]; ring

private lemma airy_term_step_le {t b : ℝ} (ht0 : 0 ≤ t) (hb : 0 < b) (k : ℕ)
    (hstep : t ^ 3 / 9 ≤ ((2 * k + 1 : ℕ) : ℝ) * (b + (2 * k : ℕ))) :
    (t ^ 3 / 9) ^ (2 * k + 1) / ((2 * k + 1)! * Gamma (b + (2 * k + 1 : ℕ))) ≤
      (t ^ 3 / 9) ^ (2 * k) / ((2 * k)! * Gamma (b + (2 * k : ℕ))) := by
  have hb_k : 0 < b + (2 * k : ℕ) := by positivity
  rw [pow_succ, Nat.factorial_succ,
    show b + ((2 * k + 1 : ℕ) : ℝ) = (b + (2 * k : ℕ)) + 1 by push_cast; ring,
    Gamma_add_one hb_k.ne']
  have hd1 : 0 < ((2 * k)! : ℝ) * Gamma (b + (2 * k : ℕ)) :=
    mul_pos (by positivity) (Gamma_pos_of_pos hb_k)
  rw [show (((2 * k + 1) * (2 * k)! : ℕ) : ℝ) * ((b + (2 * k : ℕ)) * Gamma (b + (2 * k : ℕ))) =
      (((2 * k)! : ℝ) * Gamma (b + (2 * k : ℕ))) * (((2 * k + 1 : ℕ) : ℝ) * (b + (2 * k : ℕ))) by
        push_cast; ring, ← div_mul_div_comm]
  exact mul_le_of_le_one_right (div_nonneg (by positivity) hd1.le)
    ((div_le_one (by positivity)).mpr hstep)

private lemma gamma_third_mul_gamma_two_thirds :
    Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / sqrt 3 := by
  have href := Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3 : ℝ) = π / 3 by ring,
    sin_pi_div_three] at href
  rw [href]; field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

private lemma three_rpow_neg_four_thirds :
    (3 : ℝ) ^ (-4 / 3 : ℝ) = (1 / 3) * (3 : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [show (-4 / 3 : ℝ) = -1 + (-1 / 3) by norm_num, rpow_add (by norm_num), rpow_neg_one]; norm_num

/-- Strict lower bound $0.67 < b$ on `PaperLib.Real.landauConstant`, obtained by evaluating the
alternating Gamma power series of $\mathrm{Ai}(-1)$. -/
theorem lt_landauConstant : (0.67 : ℝ) < landauConstant := by
  let a : ℕ → ℝ := fun n ↦
    (3 : ℝ) ^ (-2 / 3 : ℝ) * ((1 / 9 : ℝ) ^ n / (n ! * Gamma (2 / 3 + n))) +
      (3 : ℝ) ^ (-4 / 3 : ℝ) * ((1 / 9 : ℝ) ^ n / (n ! * Gamma (4 / 3 + n)))
  have hs : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) (airyAi (-1)) := by
    simpa [a, one_pow] using airyAi_neg_hasSum_alternating 1
  have hdec : ∀ k : ℕ, 2 ≤ k → a (2 * k + 1) ≤ a (2 * k) := fun k _ ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := k.cast_nonneg
    have h1 := airy_term_step_le (t := 1) (b := 2 / 3) zero_le_one (by norm_num) k
      (by push_cast; nlinarith)
    have h2 := airy_term_step_le (t := 1) (b := 4 / 3) zero_le_one (by norm_num) k
      (by push_cast; nlinarith)
    simp only [one_pow] at h1 h2
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 := sum_even_le_hasSum_alternating hs 2 hdec
  set G1 : ℝ := Gamma (1 / 3); set G2 : ℝ := Gamma (2 / 3)
  have hG43 : Gamma (4 / 3) = (1 / 3) * G1 := by
    dsimp [G1]; rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Gamma_add_one (by norm_num)]
  set r₁ : ℝ := 10871 / 12960; set r₂ : ℝ := 41669 / 45360
  set U : ℝ := r₁ * (3 : ℝ) ^ (-2 / 3 : ℝ) / G2; set V : ℝ := r₂ * (3 : ℝ) ^ (-1 / 3 : ℝ) / G1
  have hsum4 : ∑ n ∈ Finset.range (2 * 2), (-1 : ℝ) ^ n * a n = U + V := by
    simp only [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [a, U, V, r₁, r₂]
    have h3f : ((3 : ℕ)! : ℝ) = 6 := by norm_num
    rw [h3f]; simp only [Nat.cast_zero, Nat.cast_one, add_zero, pow_zero, pow_one, one_mul]
    rw [show Gamma (2 / 3 + 3) = (2 / 3 + 2) * Gamma (2 / 3 + 2) from
          by rw [show (2 / 3 : ℝ) + 3 = (2 / 3 + 2) + 1 by norm_num, Gamma_add_one (by norm_num)],
        show Gamma (2 / 3 + 2) = (2 / 3 + 1) * Gamma (2 / 3 + 1) from
          by rw [show (2 / 3 : ℝ) + 2 = (2 / 3 + 1) + 1 by norm_num, Gamma_add_one (by norm_num)],
        Gamma_add_one (by norm_num : (2 / 3 : ℝ) ≠ 0),
        show Gamma (4 / 3 + 3) = (4 / 3 + 2) * Gamma (4 / 3 + 2) from
          by rw [show (4 / 3 : ℝ) + 3 = (4 / 3 + 2) + 1 by norm_num, Gamma_add_one (by norm_num)],
        show Gamma (4 / 3 + 2) = (4 / 3 + 1) * Gamma (4 / 3 + 1) from
          by rw [show (4 / 3 : ℝ) + 2 = (4 / 3 + 1) + 1 by norm_num, Gamma_add_one (by norm_num)],
        Gamma_add_one (by norm_num : (4 / 3 : ℝ) ≠ 0),
        show Gamma (2 / 3) = G2 from rfl, hG43, three_rpow_neg_four_thirds]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hU_pos : 0 < U := div_pos (by dsimp [r₁]; positivity) (Gamma_pos_of_pos (by norm_num))
  have hV_pos : 0 < V := div_pos (by dsimp [r₂]; positivity) (Gamma_pos_of_pos (by norm_num))
  have hamgm : 2 * sqrt (U * V) ≤ U + V := by
    have hsq : 0 ≤ (sqrt U - sqrt V) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_sqrt hU_pos.le, sq_sqrt hV_pos.le, mul_assoc 2, ← sqrt_mul hU_pos.le] at hsq
    linarith
  have hUV : U * V = r₁ * r₂ / (2 * sqrt 3 * π) := by
    dsimp [U, V]
    have hp3 : (3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 3 : ℝ) = 1 / 3 := by
      rw [← rpow_add (by norm_num : (0 : ℝ) < 3), show (-2 / 3 : ℝ) + (-1 / 3) = -1 by norm_num,
        rpow_neg_one]; norm_num
    have hsq3 : sqrt 3 ≠ 0 := by positivity
    calc (r₁ * (3 : ℝ) ^ (-2 / 3 : ℝ) / G2) * (r₂ * (3 : ℝ) ^ (-1 / 3 : ℝ) / G1)
        = r₁ * r₂ * ((3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 3 : ℝ)) / (G1 * G2) := by ring
      _ = r₁ * r₂ * (1 / 3) / (2 * π / sqrt 3) := by rw [hp3, gamma_third_mul_gamma_two_thirds]
      _ = r₁ * r₂ / (2 * sqrt 3 * π) := by
          field_simp [hsq3, pi_ne_zero]; rw [sq_sqrt (by norm_num)]
  have h6 : (0.67 : ℝ) ^ 6 < ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 * sqrt (U * V))) ^ 6 := by
    have hpow2 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 4 := by
      rw [← rpow_natCast _ 6, ← rpow_mul zero_le_two]; norm_num
    have hpow_sq : (sqrt (U * V)) ^ 6 = (U * V) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_sqrt (mul_pos hU_pos hV_pos).le]
    have hsq3_3 : (sqrt 3) ^ 3 = 3 * sqrt 3 := by rw [pow_succ, sq_sqrt (by norm_num)]
    rw [mul_pow, mul_pow, hpow2, hpow_sq, hUV, div_pow, mul_pow (2 * sqrt 3) π 3,
      mul_pow 2 (sqrt 3) 3, hsq3_3,
      show 4 * (2 ^ 6 * ((r₁ * r₂) ^ 3 / ((2 ^ 3 * (3 * sqrt 3)) * π ^ 3))) =
        32 * (r₁ * r₂) ^ 3 / (3 * sqrt 3 * π ^ 3) by ring, lt_div_iff₀ (by positivity)]
    have hsq3_lt : sqrt 3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have hden : 3 * sqrt 3 * π ^ 3 < 3 * 1.7321 * (3.1416 : ℝ) ^ 3 :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left hsq3_lt (by norm_num))
        (pow_lt_pow_left₀ pi_lt_d4 pi_pos.le (by norm_num)) (by positivity) (by positivity)
    have hr12 : (7697 / 10000 : ℝ) < r₁ * r₂ := by dsimp [r₁, r₂]; norm_num
    calc (0.67 : ℝ) ^ 6 * (3 * sqrt 3 * π ^ 3)
        < (0.67 : ℝ) ^ 6 * (3 * 1.7321 * (3.1416 : ℝ) ^ 3) :=
          mul_lt_mul_of_pos_left hden (by positivity)
      _ < 32 * (7697 / 10000 : ℝ) ^ 3 := by norm_num
      _ < 32 * (r₁ * r₂) ^ 3 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr12 (by norm_num) (by norm_num)) (by norm_num)
  have hai_le : airyAi (-1) ≤ sSup (Set.range fun t : ℝ ↦ |airyAi t|) :=
    (le_abs_self _).trans (le_csSup bddAbove_range_abs_airyAi ⟨-1, rfl⟩)
  rw [landauConstant_def]
  calc (0.67 : ℝ)
      < (2 : ℝ) ^ (1 / 3 : ℝ) * (2 * sqrt (U * V)) := lt_of_pow_lt_pow_left₀ 6 (by positivity) h6
    _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * (U + V) := mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * airyAi (-1) := by
          rw [← hsum4]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * sSup (Set.range fun t : ℝ ↦ |airyAi t|) :=
          mul_le_mul_of_nonneg_left hai_le (by positivity)

/-- `Real.airyAi` has at least one strictly negative zero (`{t > 0 | Ai(-t) = 0}` is nonempty). -/
theorem nonempty_pos_airyAi_neg_eq_zero :
    {t : ℝ | 0 < t ∧ Real.airyAi (-t) = 0}.Nonempty :=
  ⟨airyAiNegZero 1, airyAiNegZero_pos le_rfl, airyAi_neg_airyAiNegZero le_rfl⟩

/-- On $(0, 2]$, $\mathrm{Ai}(-t) > 0$: the first negative zero of `Real.airyAi` lies strictly to
the left of $-2$. -/
theorem airyAi_neg_pos_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 2) :
    0 < Real.airyAi (-t) := by
  obtain ⟨ht0, ht2⟩ := ht
  have ht3 : t ^ 3 ≤ 8 := (pow_le_pow_left₀ ht0.le ht2 3).trans_eq (by norm_num)
  let a : ℕ → ℝ := fun n ↦
    (3 : ℝ) ^ (-2 / 3 : ℝ) * ((t ^ 3 / 9) ^ n / (n ! * Gamma (2 / 3 + n))) +
      (3 : ℝ) ^ (-4 / 3 : ℝ) * t * ((t ^ 3 / 9) ^ n / (n ! * Gamma (4 / 3 + n)))
  have hdec : ∀ k : ℕ, 1 ≤ k → a (2 * k + 1) ≤ a (2 * k) := fun k hk ↦ by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 := airy_term_step_le (t := t) (b := 2 / 3) ht0.le (by norm_num) k
      (by push_cast; nlinarith)
    have h2 := airy_term_step_le (t := t) (b := 4 / 3) ht0.le (by norm_num) k
      (by push_cast; nlinarith)
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h2_le := sum_even_le_hasSum_alternating (airyAi_neg_hasSum_alternating t) 1 hdec
  set G1 : ℝ := Gamma (1 / 3); set G2 : ℝ := Gamma (2 / 3)
  have hG1_pos : 0 < G1 := Gamma_pos_of_pos (by norm_num)
  have hG2_pos : 0 < G2 := Gamma_pos_of_pos (by norm_num)
  have hG43 : Gamma (4 / 3) = (1 / 3) * G1 := by
    dsimp [G1]; rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Gamma_add_one (by norm_num)]
  have hsum2 : ∑ n ∈ Finset.range (2 * 1), (-1 : ℝ) ^ n * a n =
      (1 - t ^ 3 / 6) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / G2) +
        t * (1 - t ^ 3 / 12) * ((3 : ℝ) ^ (-1 / 3 : ℝ) / G1) := by
    simp only [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [a]; simp only [Nat.cast_zero, Nat.cast_one, add_zero, pow_zero, pow_one, one_mul]
    rw [Gamma_add_one (by norm_num : (2 / 3 : ℝ) ≠ 0),
        Gamma_add_one (by norm_num : (4 / 3 : ℝ) ≠ 0), show Gamma (2 / 3) = G2 from rfl,
        hG43, three_rpow_neg_four_thirds]
    simp only [div_eq_mul_inv, mul_inv]; ring
  refine lt_of_lt_of_le ?_ h2_le; rw [hsum2]
  rcases le_or_gt t (9 / 5) with ht_small | ht_large
  · have ht3_small : t ^ 3 < 6 := (pow_le_pow_left₀ ht0.le ht_small 3).trans_lt (by norm_num)
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity))
      (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by positivity))
  · have hG43_le : Gamma (4 / 3) ≤ 1 := by
      have hconv := convexOn_Gamma.2 (mem_Ioi.mpr one_pos) (mem_Ioi.mpr two_pos)
        (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      simp only [Gamma_one, Gamma_two, smul_eq_mul] at hconv; linarith
    have hG1_le : G1 ≤ 3 := by linarith
    have hG2_ge : 2 * π / (3 * sqrt 3) ≤ G2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : G2 * G1 ≤ G2 * 3 := mul_le_mul_of_nonneg_left hG1_le hG2_pos.le
      have h2 : 2 * π = G1 * G2 * sqrt 3 := by
        rw [gamma_third_mul_gamma_two_thirds, div_mul_cancel₀ _ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h1 (sqrt_nonneg 3)]
    have hratio : (1 / 3) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / G2) <
        (3 / 5) * ((3 : ℝ) ^ (-1 / 3 : ℝ) / G1) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hG2_pos hG1_pos]
      have h6 : (3 * (1 / 3 * (3 : ℝ) ^ (-2 / 3 : ℝ))) ^ 6 <
          (3 / 5 * (3 : ℝ) ^ (-1 / 3 : ℝ) * (2 * π / (3 * sqrt 3))) ^ 6 := by
        have hpL : ((3 : ℝ) ^ (-2 / 3 : ℝ)) ^ 6 = (3 : ℝ) ^ (-4 : ℝ) := by
          rw [← rpow_natCast _ 6, ← rpow_mul (by norm_num)]; norm_num
        have hpR : ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ 6 = (3 : ℝ) ^ (-2 : ℝ) := by
          rw [← rpow_natCast _ 6, ← rpow_mul (by norm_num)]; norm_num
        have hsq6 : (sqrt 3) ^ 6 = 27 := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_sqrt (by norm_num)]; norm_num
        have hL_eq : (3 * (1 / 3 * (3 : ℝ) ^ (-2 / 3 : ℝ))) ^ 6 = 1 / 81 := by
          rw [show (3 : ℝ) * (1 / 3 * (3 : ℝ) ^ (-2 / 3 : ℝ)) = (3 : ℝ) ^ (-2 / 3 : ℝ) by ring,
            hpL, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
          norm_num
        have hR_eq : (3 / 5 * (3 : ℝ) ^ (-1 / 3 : ℝ) * (2 * π / (3 * sqrt 3))) ^ 6 =
            (2 * π / 5) ^ 6 / (9 * 27) := by
          rw [show (3 / 5 : ℝ) * (3 : ℝ) ^ (-1 / 3 : ℝ) * (2 * π / (3 * sqrt 3)) =
              (2 * π / 5) * (3 : ℝ) ^ (-1 / 3 : ℝ) / sqrt 3 by field_simp,
            div_pow, mul_pow, hpR, hsq6,
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
          norm_num; ring
        rw [hL_eq, hR_eq, lt_div_iff₀ (by norm_num)]
        calc (1 / 81 : ℝ) * (9 * 27) < (2 * 3.14 / 5 : ℝ) ^ 6 := by norm_num
          _ < (2 * π / 5) ^ 6 := pow_lt_pow_left₀ (by linarith [pi_gt_d2]) (by positivity)
              (by norm_num)
      calc 1 / 3 * (3 : ℝ) ^ (-2 / 3 : ℝ) * G1
          ≤ 3 * (1 / 3 * (3 : ℝ) ^ (-2 / 3 : ℝ)) := by
            nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (-2 / 3 : ℝ) by positivity]
        _ < 3 / 5 * (3 : ℝ) ^ (-1 / 3 : ℝ) * (2 * π / (3 * sqrt 3)) :=
            lt_of_pow_lt_pow_left₀ 6 (by positivity) h6
        _ ≤ 3 / 5 * (3 : ℝ) ^ (-1 / 3 : ℝ) * G2 :=
            mul_le_mul_of_nonneg_left hG2_ge (by positivity)
    have hA : -(1 / 3) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / G2) ≤
        (1 - t ^ 3 / 6) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / G2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : (3 / 5) * ((3 : ℝ) ^ (-1 / 3 : ℝ) / G1) ≤
        t * (1 - t ^ 3 / 12) * ((3 : ℝ) ^ (-1 / 3 : ℝ) / G1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith

/-- Strict lower bound $3 / 2 < \alpha$ on `PaperLib.Real.airyZeroScale`. -/
theorem three_div_two_lt_airyZeroScale : (3 / 2 : ℝ) < airyZeroScale := by
  have heq : sInf {t : ℝ | 0 < t ∧ airyAi (-t) = 0} = airyAiNegZero 1 := by
    rw [airyAiNegZero_succ 0, airyAiNegZero_zero]
  have hgt2 : 2 < airyAiNegZero 1 := by
    by_contra! hle
    exact (airyAi_neg_pos_of_mem_Ioc ⟨airyAiNegZero_pos le_rfl, hle⟩).ne'
      (airyAi_neg_airyAiNegZero (m := 1) le_rfl)
  rw [airyZeroScale_def, heq]
  have hcube : (3 / 2 : ℝ) ^ 3 < ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2) ^ 3 := by
    have hp : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      nth_rw 2 [← rpow_one (2 : ℝ)]; rw [← rpow_add two_pos]; norm_num
    rw [hp, ← rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← rpow_mul zero_le_two]; norm_num
  exact (lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube).trans
    (mul_lt_mul_of_pos_left hgt2 (by positivity))

/-- For every $\nu > 0$, Olenko's bound satisfies $1 < \mathrm{olenkoBound}(\nu)$. -/
theorem one_lt_olenkoBound {ν : ℝ} (hν : 0 < ν) : 1 < olenkoBound ν := by
  rw [olenkoBound_def]
  have hb : (0.67 : ℝ) < landauConstant := lt_landauConstant
  have hα : (3 / 2 : ℝ) < airyZeroScale := three_div_two_lt_airyZeroScale
  have hα_pos : 0 < airyZeroScale := by linarith
  set t : ℝ := ν ^ (1 / 3 : ℝ); have ht : 0 < t := rpow_pos_of_pos hν _
  have hamgm : 2 * sqrt airyZeroScale ≤ t + airyZeroScale / t := by
    have hsq : 0 ≤ (t - sqrt airyZeroScale) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have hexp : (t - sqrt airyZeroScale) ^ 2 / t =
        t + airyZeroScale / t - 2 * sqrt airyZeroScale := by
      rw [sub_sq, sq_sqrt hα_pos.le]; field_simp [ht.ne']; ring
    linarith
  have h2sq : (12 / 5 : ℝ) < 2 * sqrt airyZeroScale :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, sq_sqrt hα_pos.le]; nlinarith)
  set S : ℝ := t + airyZeroScale / t + 3 * airyZeroScale ^ 2 / (10 * ν)
  have hS_gt : (12 / 5 : ℝ) < S := by
    dsimp [S]; linarith [show 0 < 3 * airyZeroScale ^ 2 / (10 * ν) by positivity]
  have hsq_gt : 1 < (landauConstant * S ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, ← sqrt_eq_rpow, sq_sqrt (by linarith)]
    exact (by norm_num : (1 : ℝ) < 0.67 ^ 2 * (12 / 5)).trans
      (mul_lt_mul'' (pow_lt_pow_left₀ hb (by norm_num) (by norm_num)) hS_gt
        (by norm_num) (by norm_num))
  nlinarith [show 0 < landauConstant * S ^ (1 / 2 : ℝ) by positivity]

end PaperLib.Real

end
