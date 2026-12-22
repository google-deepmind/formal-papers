module

public import PaperLib.Analysis.Fourier.KontorovichLebedev.WeightedBessel
public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Nemes's Explicit Hankel Asymptotic Expansion and Olenko's Order-One Bound

Explicit large-argument Hankel asymptotic expansion for the Bessel function of the first kind
`Real.besselJ` with integral remainders involving Macdonald's modified Bessel function
`Real.besselK`, together with Olenko's weighted supremum bound at order $\nu = 1$:

1. **Nemes's explicit large-argument Hankel expansion**: `PaperLib.Real.nemesCoeff` ($a_n(\nu)$)
   and `PaperLib.Real.nemesRemainder` ($R_N(z, \nu)$), proved for all $z > 0$, $|\nu| < 2N - 1/2$,
   and $|\nu| < 2M + 1/2$ via Mellin uniqueness on vertical strips and complex-order analytic
   continuation (both unconditionally via `Real.hankelCoeff` and in Gamma-product
   `PaperLib.Real.nemesCoeff` form away from half-integer Gamma poles $\cos(\pi\nu) = 0$).
2. **Olenko's weighted Bessel bound at order $\nu = 1$**:
   `PaperLib.Real.besselJWeightedSup_one_le_olenkoBound_one` ($c_1 \le \mathrm{olenkoBound}(1)$),
   combining alternating Bessel series estimates on $(0, 2]$ with Nemes's $(N, M) = (1, 1)$
   integral-remainder expansion on $(2, \infty)$.

## Main declarations

* `PaperLib.Real.nemesCoeff`, `PaperLib.Real.nemesCoeff_def`, `PaperLib.Real.nemesCoeff_neg`,
  `PaperLib.Real.nemesRemainder`, `PaperLib.Real.nemesRemainder_def`,
  `PaperLib.Real.nemesRemainder_neg_right`.
* `PaperLib.Real.nemesCoeff_eq_hankelCoeff`, `PaperLib.Real.besselJ_eq_hankelCoeff_nemesRemainder`,
  `PaperLib.Real.besselJ_eq_nemes_expansion`.
* `PaperLib.Real.besselJWeightedSup_one_le_olenkoBound_one`.

## References

* S. Yakubovich, *Upper bounds and asymptotic expansion for Macdonald's function and the
  summability of the Kontorovich-Lebedev integrals*, arXiv:2211.03435 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real ContDiff

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Nemes's explicit large-argument Hankel asymptotic expansion -/

/-- Nemes's explicit Hankel asymptotic coefficient
$a_n(\nu) = (-1)^n \frac{\cos(\pi\nu)}{2^n n!\,\pi} \Gamma(n + 1/2 + \nu)\Gamma(n + 1/2 - \nu)$. -/
def nemesCoeff (n : ℕ) (ν : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * Real.cos (Real.pi * ν) / ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.pi) *
    Real.Gamma ((n : ℝ) + 1 / 2 + ν) * Real.Gamma ((n : ℝ) + 1 / 2 - ν)

/-- Unfolding formula for `PaperLib.Real.nemesCoeff`. -/
theorem nemesCoeff_def (n : ℕ) (ν : ℝ) :
    nemesCoeff n ν =
      (-1 : ℝ) ^ n * Real.cos (Real.pi * ν) / ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.pi) *
        Real.Gamma ((n : ℝ) + 1 / 2 + ν) * Real.Gamma ((n : ℝ) + 1 / 2 - ν) := by rfl

@[simp, grind =]
theorem nemesCoeff_neg (n : ℕ) (ν : ℝ) : nemesCoeff n (-ν) = nemesCoeff n ν := by
  rw [nemesCoeff_def, nemesCoeff_def, mul_neg, cos_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Nemes's integral remainder $R_N(z, \nu)$ in the large-argument Hankel asymptotic expansion of
$J_\nu(z)$. -/
def nemesRemainder (N : ℕ) (z ν : ℝ) : ℝ :=
  (-1 : ℝ) ^ (N / 2) * Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * ν) / (z ^ N * Real.pi) *
    ∫ t in Set.Ioi (0 : ℝ),
      t ^ ((N : ℝ) - 1 / 2) * Real.exp (-t) / (1 + (t / z) ^ 2) * Real.besselK ν t

/-- Unfolding formula for `PaperLib.Real.nemesRemainder`. -/
theorem nemesRemainder_def (N : ℕ) (z ν : ℝ) :
    nemesRemainder N z ν =
      (-1 : ℝ) ^ (N / 2) * Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * ν) / (z ^ N * Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ ((N : ℝ) - 1 / 2) * Real.exp (-t) / (1 + (t / z) ^ 2) * Real.besselK ν t := by rfl

@[simp, grind =]
theorem nemesRemainder_neg_right (N : ℕ) (z ν : ℝ) :
    nemesRemainder N z (-ν) = nemesRemainder N z ν := by
  simp only [nemesRemainder_def, mul_neg, cos_neg, besselK_neg_left]

/-- Away from half-integer Gamma poles ($\cos(\pi\nu) \ne 0$), `PaperLib.Real.nemesCoeff n ν`
coincides with the pole-free recursive Hankel polynomial `Real.hankelCoeff ν n`. -/
theorem nemesCoeff_eq_hankelCoeff {ν : ℝ} (hcos : Real.cos (Real.pi * ν) ≠ 0) (n : ℕ) :
    nemesCoeff n ν = Real.hankelCoeff ν n := by
  have hnopole : ∀ m : ℕ, ν - (n : ℝ) + 1 / 2 ≠ -(m : ℝ) := fun m hm ↦ hcos <| by
    rw [show ν = (n : ℝ) - (m : ℝ) - 1 / 2 by linarith,
      show π * ((n : ℝ) - (m : ℝ) - 1 / 2) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * π - π / 2 by
        push_cast; ring, cos_sub_pi_div_two, sin_int_mul_pi]
  rw [hankelCoeff_eq_gamma_div hnopole, nemesCoeff_def,
    show ν + (n : ℝ) + 1 / 2 = (n : ℝ) + 1 / 2 + ν by ring]
  have href := Gamma_mul_Gamma_one_sub ((n : ℝ) + 1 / 2 - ν)
  rw [show 1 - ((n : ℝ) + 1 / 2 - ν) = ν - (n : ℝ) + 1 / 2 by ring,
    show π * ((n : ℝ) + 1 / 2 - ν) = (π / 2 - π * ν) + (n : ℝ) * π by ring,
    sin_add_nat_mul_pi, sin_pi_div_two_sub] at href
  set G1 : ℝ := Gamma ((n : ℝ) + 1 / 2 + ν)
  set G2 : ℝ := Gamma ((n : ℝ) + 1 / 2 - ν)
  set G3 : ℝ := Gamma (ν - (n : ℝ) + 1 / 2)
  have hG3 : G3 ≠ 0 := Gamma_ne_zero hnopole
  have hprod : G2 * G3 * ((-1 : ℝ) ^ n * cos (π * ν)) = π := by
    rw [href, div_mul_cancel₀ _ (mul_ne_zero (by positivity) hcos)]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h2n hnf) pi_ne_zero) hG3)
  have hL : (-1 : ℝ) ^ n * cos (π * ν) / ((2 : ℝ) ^ n * (n.factorial : ℝ) * π) * G1 * G2 *
      ((2 : ℝ) ^ n * (n.factorial : ℝ) * π * G3) =
      G1 * (G2 * G3 * ((-1 : ℝ) ^ n * cos (π * ν))) := by field_simp [pi_ne_zero, h2n, hnf]
  have hR : G1 / ((n.factorial : ℝ) * 2 ^ n * G3) *
      ((2 : ℝ) ^ n * (n.factorial : ℝ) * π * G3) = G1 * π := by field_simp [hG3, h2n, hnf]
  rw [hL, hprod, hR]

private lemma integrableOn_exp_neg_mul_besselK_mul_rpow {ν s : ℝ} (hs : |ν| < s) :
    IntegrableOn (fun t : ℝ ↦ exp (-t) * besselK ν t * t ^ (s - 1)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ exp (-t) * besselK ν t * t ^ (s - 1)) (Ioi 0) :=
    ((continuous_exp.comp continuous_neg).continuousOn.mul (contDiffOn_besselK_Ioi ν).continuousOn
      ).mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
  refine (integrableOn_rpow_mul_besselK hs).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_eq_abs, abs_of_pos (mul_pos (mul_pos (exp_pos _) (besselK_pos ν ht))
    (rpow_pos_of_pos ht _))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_one_iff.mpr (by linarith)) (besselK_pos ν ht).le) (rpow_nonneg ht.le _)).trans_eq
    (by ring)

private lemma integral_exp_neg_mul_besselK_mul_rpow {ν s : ℝ} (hs : |ν| < s) :
    ∫ t in Ioi (0 : ℝ), exp (-t) * besselK ν t * t ^ (s - 1) =
      sqrt π * (2 : ℝ) ^ (-s) * Gamma (s + ν) * Gamma (s - ν) / Gamma (s + 1 / 2) := by
  have hs_pos : 0 < s := (abs_nonneg ν).trans_lt hs
  have hexp_img : exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ, range_exp]
  have hcosh_eq_id : ∀ μ u : ℝ, |exp u| • ((2 : ℝ) ^ (2 * s) * ((exp u) ^ (s + μ - 1) *
      (1 + exp u) ^ (-((s + μ) + (s - μ))))) = (cosh (u / 2)) ^ (-(2 * s)) * exp (μ * u) :=
    fun μ u ↦ by
      have hc : cosh (u / 2) = 2⁻¹ * (exp (u / 2))⁻¹ * (1 + exp u) := by
        have h2e : exp u = exp (u / 2) * exp (u / 2) := by rw [← exp_add, add_halves]
        rw [cosh_eq, h2e, exp_neg]; field_simp [(exp_pos (u / 2)).ne']; ring
      have h1 : (cosh (u / 2)) ^ (-(2 * s)) =
          (2 : ℝ) ^ (2 * s) * exp (s * u) * (1 + exp u) ^ (-(2 * s)) := by
        rw [hc, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
          inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg, inv_rpow (exp_pos _).le,
          ← rpow_neg (exp_pos _).le, neg_neg, ← exp_mul, show u / 2 * (2 * s) = s * u by ring]
      have hexp : exp u * (exp u) ^ (s + μ - 1) = exp (s * u) * exp (μ * u) := by
        rw [← exp_mul, ← exp_add, ← exp_add]; congr 1; ring
      rw [smul_eq_mul, abs_of_pos (exp_pos u), show (s + μ) + (s - μ) = 2 * s by ring, h1]
      linear_combination (2 : ℝ) ^ (2 * s) * (1 + exp u) ^ (-(2 * s)) * hexp
  have hint_exp : ∀ {μ : ℝ}, |μ| < s →
      Integrable (fun u : ℝ ↦ (cosh (u / 2)) ^ (-(2 * s)) * exp (μ * u)) ∧
      (∫ u : ℝ, (cosh (u / 2)) ^ (-(2 * s)) * exp (μ * u)) =
        (2 : ℝ) ^ (2 * s) * ProbabilityTheory.beta (s + μ) (s - μ) := fun {μ} hμ ↦ by
    have hb1 : 0 < s + μ := by linarith [(abs_lt.mp hμ).1]
    have hb2 : 0 < s - μ := by linarith [(abs_lt.mp hμ).2]
    have hbi : IntegrableOn (fun w : ℝ ↦ (2 : ℝ) ^ (2 * s) *
        (w ^ (s + μ - 1) * (1 + w) ^ (-((s + μ) + (s - μ))))) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_one_add_rpow hb1 hb2).const_mul _
    rw [← hexp_img, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn] at hbi
    have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn
      (fun w : ℝ ↦ (2 : ℝ) ^ (2 * s) * (w ^ (s + μ - 1) * (1 + w) ^ (-((s + μ) + (s - μ)))))
    rw [hexp_img, integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow hb1 hb2,
      setIntegral_congr_fun MeasurableSet.univ (fun u _ ↦ hcosh_eq_id μ u),
      setIntegral_univ] at hsub
    exact ⟨integrableOn_univ.mp (IntegrableOn.congr_fun hbi
      (fun u _ ↦ hcosh_eq_id μ u) MeasurableSet.univ), hsub.symm⟩
  have hcosh_int : IntegrableOn (fun u : ℝ ↦ (cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u))
      (Ioi 0) := IntegrableOn.congr_fun
    ((((hint_exp hs).1.add (hint_exp (by rwa [abs_neg])).1).div_const 2).integrableOn)
    (fun u _ ↦ by dsimp only [Pi.add_apply]; rw [cosh_eq (ν * u)]; ring_nf) measurableSet_Ioi
  have hcosh_val : ∫ u in Ioi (0 : ℝ), (cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u) =
      (2 : ℝ) ^ (2 * s - 1) * ProbabilityTheory.beta (s + ν) (s - ν) := by
    have habs := integral_comp_abs (f := fun u : ℝ ↦ (cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u))
    have hcongr : (fun u : ℝ ↦ (cosh (|u| / 2)) ^ (-(2 * s)) * cosh (ν * |u|)) =
        fun u : ℝ ↦ (cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u) := funext fun u ↦ by
      rcases le_or_gt 0 u with hu | hu <;>
        [rw [abs_of_nonneg hu]; rw [abs_of_neg hu, neg_div, cosh_neg, mul_neg, cosh_neg]]
    have hsum : (∫ u : ℝ, (cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u)) =
        ((∫ u : ℝ, (cosh (u / 2)) ^ (-(2 * s)) * exp (ν * u)) +
          ∫ u : ℝ, (cosh (u / 2)) ^ (-(2 * s)) * exp (-ν * u)) / 2 := by
      rw [← integral_add (hint_exp hs).1 (hint_exp (by rwa [abs_neg])).1, ← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by
        dsimp only [Pi.add_apply]; rw [cosh_eq (ν * u)]; ring_nf)
    have h2s : (2 : ℝ) ^ (2 * s) = 2 * (2 : ℝ) ^ (2 * s - 1) := by
      conv_lhs => rw [show 2 * s = 1 + (2 * s - 1) by ring, rpow_add two_pos, rpow_one]
    rw [hcongr, hsum, (hint_exp hs).2, (hint_exp (by rwa [abs_neg])).2,
      show s + -ν = s - ν by ring, show s - -ν = s + ν by ring,
      ProbabilityTheory.beta_comm (s - ν) (s + ν), h2s] at habs; linarith
  have ht_eval : ∀ u : ℝ,
      ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (exp (-(1 + cosh u) * t) * cosh (ν * u)) =
        Gamma s * (2 : ℝ) ^ (-s) * ((cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u)) := fun u ↦ by
    have hpos : 0 < 1 + cosh u := by linarith [cosh_pos u]
    have h1cosh : 1 + cosh u = 2 * (cosh (u / 2)) ^ 2 := by
      have h1 : exp (u / 2) * exp (u / 2) = exp u := by rw [← exp_add, add_halves]
      have h2 : exp (-(u / 2)) * exp (-(u / 2)) = exp (-u) := by rw [← exp_add]; congr 1; ring
      have h3 : exp (u / 2) * exp (-(u / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      rw [cosh_eq, cosh_eq]; linear_combination -h1 / 2 - h2 / 2 - h3
    have hpow : (1 / (1 + cosh u)) ^ s = (2 : ℝ) ^ (-s) * (cosh (u / 2)) ^ (-(2 * s)) := by
      rw [one_div, inv_rpow hpos.le, ← rpow_neg hpos.le, h1cosh, mul_rpow zero_le_two (sq_nonneg _),
        ← rpow_two, ← rpow_mul (cosh_pos _).le, show 2 * -s = -(2 * s) by ring]
    have hg := integral_rpow_mul_exp_neg_mul_Ioi hs_pos hpos
    rw [hpow] at hg
    have hc : (∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (exp (-(1 + cosh u) * t) * cosh (ν * u))) =
        (∫ t in Ioi (0 : ℝ), t ^ (s - 1) * exp (-((1 + cosh u) * t))) * cosh (ν * u) := by
      rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
    rw [hc, hg]; ring
  have hprod_int : Integrable
      (Function.uncurry fun t u : ℝ ↦ t ^ (s - 1) * (exp (-(1 + cosh u) * t) * cosh (ν * u)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1)
        (b := 1 + cosh u) (by linarith) one_pos (by linarith [cosh_pos u])).mul_const
          (cosh (ν * u))) (fun t _ ↦ by dsimp; rw [rpow_one]; ring_nf) measurableSet_Ioi
    · refine IntegrableOn.congr_fun (hcosh_int.const_mul (Gamma s * (2 : ℝ) ^ (-s)))
        (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair]; rw [← ht_eval u]
      exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        (norm_of_nonneg (by positivity)).symm
  have hswap := integral_integral_swap hprod_int
  have hlhs : (∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
      t ^ (s - 1) * (exp (-(1 + cosh u) * t) * cosh (ν * u))) =
      ∫ t in Ioi (0 : ℝ), exp (-t) * besselK ν t * t ^ (s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have heq : (fun u : ℝ ↦ t ^ (s - 1) * (exp (-(1 + cosh u) * t) * cosh (ν * u))) =
        fun u ↦ (exp (-t) * t ^ (s - 1)) * (exp (-t * cosh u) * cosh (ν * u)) := by
      ext u; rw [show -(1 + cosh u) * t = -t + (-t * cosh u) by ring, exp_add]; ring
    rw [heq, integral_const_mul, ← besselK_def]; ring
  have hrhs : (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      t ^ (s - 1) * (exp (-(1 + cosh u) * t) * cosh (ν * u))) =
      Gamma s * (2 : ℝ) ^ (-s) *
        ∫ u in Ioi (0 : ℝ), (cosh (u / 2)) ^ (-(2 * s)) * cosh (ν * u) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ht_eval u
  rw [hlhs, hrhs, hcosh_val, ProbabilityTheory.beta, show s + ν + (s - ν) = 2 * s by ring] at hswap
  have hdup := Gamma_mul_Gamma_add_half s
  have hG2s : Gamma (2 * s) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGs2 : Gamma (s + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h2pow : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ (1 - 2 * s) = (2 : ℝ) ^ (-s) := by
    rw [← rpow_add two_pos, ← rpow_add two_pos]; congr 1; ring
  rw [hswap, eq_div_iff hGs2]
  have hL : Gamma s * 2 ^ (-s) *
        (2 ^ (2 * s - 1) * (Gamma (s + ν) * Gamma (s - ν) / Gamma (2 * s))) *
        Gamma (s + 1 / 2) =
      (Gamma s * Gamma (s + 1 / 2)) * (2 ^ (-s) * 2 ^ (2 * s - 1)) *
        (Gamma (s + ν) * Gamma (s - ν)) / Gamma (2 * s) := by ring
  rw [hL, hdup]
  calc Gamma (2 * s) * 2 ^ (1 - 2 * s) * sqrt π * (2 ^ (-s) * 2 ^ (2 * s - 1)) *
        (Gamma (s + ν) * Gamma (s - ν)) / Gamma (2 * s)
      = (Gamma (2 * s) / Gamma (2 * s)) *
          (sqrt π * (2 ^ (-s) * 2 ^ (2 * s - 1) * 2 ^ (1 - 2 * s)) *
            Gamma (s + ν) * Gamma (s - ν)) := by ring
    _ = sqrt π * 2 ^ (-s) * Gamma (s + ν) * Gamma (s - ν) := by rw [div_self hG2s, one_mul, h2pow]

private lemma frequently_ofReal_nhdsNE {f g : ℂ → ℂ} {x₀ r : ℝ} (hr : 0 < r)
    (heq : ∀ x ∈ Ioo x₀ (x₀ + r), f (x : ℂ) = g (x : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = g z := by
  rw [Filter.frequently_iff]; intro V hV; rw [mem_nhdsWithin] at hV
  obtain ⟨O, hO_open, hx₀O, hOV⟩ := hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀O
  set x : ℝ := x₀ + min (ε / 2) (r / 2)
  have hmin : 0 < min (ε / 2) (r / 2) := lt_min (half_pos hε) (half_pos hr)
  refine ⟨(x : ℂ), hOV ⟨hball ?_, fun h ↦ by linarith [Complex.ofReal_injective h]⟩,
    heq x ⟨by dsimp [x]; linarith, by dsimp [x]; linarith [min_le_right (ε / 2) (r / 2)]⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs,
    show x - x₀ = min (ε / 2) (r / 2) by dsimp [x]; ring, abs_of_pos hmin]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

private lemma mem_slitPlane_and_norm_ge_half {w : ℂ} (hw : 0 < w.re + w.im) {y : ℝ} (hy : 0 ≤ y) :
    1 + w * (y : ℂ) ∈ Complex.slitPlane ∧ (1 / 2 : ℝ) ≤ ‖1 + w * (y : ℂ)‖ := by
  have hsum : 1 ≤ (1 + w * (y : ℂ)).re + (1 + w * (y : ℂ)).im := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]; nlinarith
  refine ⟨Complex.mem_slitPlane_iff.mpr (by by_contra! h; linarith [h.1, h.2]),
    by linarith [Complex.re_le_norm (1 + w * (y : ℂ)), Complex.im_le_norm (1 + w * (y : ℂ))]⟩

private lemma stieltjes_rpow_kernel_props {k : ℝ → ℝ} {β δ : ℝ}
    (hβ : β < 0) (hδ0 : 0 < δ) (hδβ : δ ≤ -β)
    (hk_cont : ContinuousOn k (Ioi 0)) (hk_nn : ∀ y > 0, 0 ≤ k y)
    (hk0 : IntegrableOn k (Ioi 0)) (hk1 : IntegrableOn (fun y ↦ y * k y) (Ioi 0))
    (hkδ : IntegrableOn (fun y ↦ y ^ (-δ) * k y) (Ioi 0)) :
    let Φ : ℂ → ℂ := fun w ↦ ∫ y in Ioi (0 : ℝ), (k y : ℂ) * (1 + w * (y : ℂ)) ^ (β : ℂ)
    let g : ℝ → ℂ := fun x ↦ ((∫ y in Ioi (0 : ℝ), k y * (1 + x * y) ^ β : ℝ) : ℂ)
    DifferentiableOn ℂ Φ {w : ℂ | 0 < w.re + w.im} ∧
    (∀ {x : ℝ}, 0 < x → Φ (x : ℂ) = g x) ∧ ContinuousOn g (Ioi 0) ∧
    (g =O[𝓝[>] 0] (· ^ (-(0 : ℝ)))) ∧ (g =O[atTop] (· ^ (-δ))) ∧
    (∀ s ∈ Ioo (0 : ℝ) δ, mellin g (s : ℂ) =
      ((ProbabilityTheory.beta s (-β - s) * ∫ y in Ioi (0 : ℝ), y ^ (-s) * k y : ℝ) : ℂ)) := by
  intro Φ g; let H : Set ℂ := {w : ℂ | 0 < w.re + w.im}
  have hH_open : IsOpen H :=
    isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)
  have hcpow_le : ∀ {w : ℂ} {y γ : ℝ}, w ∈ H → 0 ≤ y → γ ≤ 0 →
      ‖(1 + w * (y : ℂ)) ^ (γ : ℂ)‖ ≤ (1 / 2 : ℝ) ^ γ := fun {w y γ} hw hy hγ ↦ by
    obtain ⟨hslit, hnorm⟩ := mem_slitPlane_and_norm_ge_half hw hy
    rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero hslit), Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, exp_zero, div_one]
    exact rpow_le_rpow_of_nonpos (by norm_num) hnorm hγ
  have hcpow_cont : ∀ w ∈ H, ∀ γ : ℝ,
      ContinuousOn (fun y : ℝ ↦ (1 + w * (y : ℂ)) ^ (γ : ℂ)) (Ioi 0) := fun w hw γ ↦
    ContinuousOn.cpow_const (by fun_prop) fun y (hy : 0 < y) ↦
      (mem_slitPlane_and_norm_ge_half hw hy.le).1
  have hΦ_int : ∀ w ∈ H, IntegrableOn
      (fun y : ℝ ↦ (k y : ℂ) * (1 + w * (y : ℂ)) ^ (β : ℂ)) (Ioi 0) := fun w hw ↦ by
    refine (hk0.const_mul ((1 / 2 : ℝ) ^ β)).mono'
      (((Complex.continuous_ofReal.continuousOn.comp hk_cont (mapsTo_univ _ _)).mul
        (hcpow_cont w hw β)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (hk_nn y hy), mul_comm]
    exact mul_le_mul_of_nonneg_right (hcpow_le hw hy.le hβ.le) (hk_nn y hy)
  have hΦ_diff : DifferentiableOn ℂ Φ H := fun w₀ hw₀ ↦ by
    let G' : ℂ → ℝ → ℂ := fun w y ↦
      (k y : ℂ) * ((β : ℂ) * (1 + w * (y : ℂ)) ^ (((β - 1 : ℝ) : ℂ)) * (y : ℂ))
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (s := H) (F := fun w y ↦ (k y : ℂ) * (1 + w * (y : ℂ)) ^ (β : ℂ)) (F' := G')
      (bound := fun y ↦ (|β| * (1 / 2 : ℝ) ^ (β - 1)) * (y * k y)) (hH_open.mem_nhds hw₀)
      (by filter_upwards [hH_open.mem_nhds hw₀] with w hw; exact (hΦ_int w hw).aestronglyMeasurable)
      (hΦ_int w₀ hw₀)
      (((Complex.continuous_ofReal.continuousOn.comp hk_cont (mapsTo_univ _ _)).mul
        ((continuousOn_const.mul (hcpow_cont w₀ hw₀ (β - 1))).mul (by fun_prop))
        ).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) w hw
          dsimp only [G']
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_eq_abs,
            abs_of_nonneg (hk_nn y hy), Complex.norm_real, norm_eq_abs, Complex.norm_real,
            norm_eq_abs, abs_of_pos hy]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcpow_le hw hy.le (by linarith)) (abs_nonneg _)) hy.le)
            (hk_nn y hy)).trans_eq (by ring))
      (hk1.const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) w hw
          have hslit := (mem_slitPlane_and_norm_ge_half hw hy.le).1
          have hlin : HasDerivAt (fun z : ℂ ↦ 1 + z * (y : ℂ)) (y : ℂ) w := by
            simpa using ((hasDerivAt_id w).mul_const (y : ℂ)).const_add (1 : ℂ)
          exact ((hlin.cpow_const hslit).const_mul (k y : ℂ)).congr_deriv
            (by dsimp [G']; push_cast; ring))).2
    exact hd.differentiableAt.differentiableWithinAt
  have hΦ_real : ∀ {x : ℝ}, 0 < x → Φ (x : ℂ) = g x := fun {x} hx ↦ by
    dsimp only [Φ, g]; rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [show 1 + (x : ℂ) * (y : ℂ) = ((1 + x * y : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Complex.ofReal_mul]
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (hΦ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (show MapsTo Complex.ofReal (Ioi (0 : ℝ)) H from
        fun x (hx : 0 < x) ↦ by change 0 < x + 0; linarith)).congr
      fun x hx ↦ (hΦ_real hx).symm
  have hreal_int : ∀ {x : ℝ}, 0 < x →
      IntegrableOn (fun y : ℝ ↦ k y * (1 + x * y) ^ β) (Ioi 0) := fun {x} hx ↦ by
    have hc : ContinuousOn (fun y : ℝ ↦ k y * (1 + x * y) ^ β) (Ioi 0) :=
      hk_cont.mul (ContinuousOn.rpow_const (by fun_prop)
        fun _ (hy : 0 < _) ↦ Or.inl (by positivity))
    refine hk0.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (hk_nn y hy) (by positivity))]
    exact mul_le_of_le_one_right (hk_nn y hy)
      (rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos hx hy]) hβ.le)
  have hg_bot : g =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine IsBigO.of_bound (∫ y in Ioi (0 : ℝ), k y) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp [g]; rw [neg_zero, rpow_zero, Complex.norm_real, norm_eq_abs, abs_one, mul_one,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
        fun y (hy : 0 < y) ↦ mul_nonneg (hk_nn y hy) (by positivity))]
    exact setIntegral_mono_on (hreal_int hx) hk0 measurableSet_Ioi fun y (hy : 0 < y) ↦
      mul_le_of_le_one_right (hk_nn y hy)
        (rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos hx hy]) hβ.le)
  have hg_top : g =O[atTop] (· ^ (-δ)) := by
    refine IsBigO.of_bound (∫ y in Ioi (0 : ℝ), y ^ (-δ) * k y) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [g]; rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (rpow_nonneg hx.le _),
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
        fun y (hy : 0 < y) ↦ mul_nonneg (hk_nn y hy) (by positivity))]
    have hle : ∫ y in Ioi (0 : ℝ), k y * (1 + x * y) ^ β ≤
        ∫ y in Ioi (0 : ℝ), x ^ (-δ) * (y ^ (-δ) * k y) :=
      setIntegral_mono_on (hreal_int hx) (hkδ.const_mul _) measurableSet_Ioi fun y (hy : 0 < y) ↦ by
        have hr : (1 + x * y) ^ β ≤ (x * y) ^ (-δ) :=
          (rpow_le_rpow_of_exponent_le (by linarith [mul_pos hx hy]) (by linarith)).trans
            (rpow_le_rpow_of_nonpos (mul_pos hx hy) (by linarith) (by linarith))
        rw [mul_rpow hx.le hy.le] at hr
        exact (mul_le_mul_of_nonneg_left hr (hk_nn y hy)).trans_eq (by ring)
    rwa [integral_const_mul, mul_comm] at hle
  refine ⟨hΦ_diff, hΦ_real, hg_cont, hg_bot, hg_top, fun s ⟨hs0, hsδ⟩ ↦ ?_⟩
  have hsβ : 0 < -β - s := by linarith
  have hx_beta : ∀ y : ℝ, 0 < y →
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (1 + x * y) ^ β =
        y ^ (-s) * ProbabilityTheory.beta s (-β - s) := fun y hy ↦ by
    have hsub := integral_comp_mul_right_Ioi
      (fun v : ℝ ↦ v ^ (s - 1) * (1 + v) ^ (-(s + (-β - s)))) 0 hy
    rw [zero_mul, smul_eq_mul, TauCeti.integral_rpow_mul_one_add_rpow hs0 hsβ] at hsub
    have hcongr : (∫ x in Ioi (0 : ℝ), (x * y) ^ (s - 1) * (1 + x * y) ^ (-(s + (-β - s)))) =
        y ^ (s - 1) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (1 + x * y) ^ β := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [mul_rpow hx.le hy.le, show -(s + (-β - s)) = β by ring]; ring
    rw [hcongr] at hsub
    have hp : (y ^ (s - 1))⁻¹ * y⁻¹ = y ^ (-s) := by
      have h1 : y ^ (s - 1) * y = y ^ s := by
        conv_rhs => rw [show s = (s - 1) + 1 by ring, rpow_add hy, rpow_one]
      rw [← mul_inv, h1, ← rpow_neg hy.le]
    have h := congrArg (fun r ↦ (y ^ (s - 1))⁻¹ * r) hsub
    rwa [inv_mul_cancel_left₀ (rpow_pos_of_pos hy _).ne', ← mul_assoc, hp] at h
  have hks : IntegrableOn (fun y : ℝ ↦ y ^ (-s) * k y) (Ioi 0) := by
    have hc : ContinuousOn (fun y : ℝ ↦ y ^ (-s) * k y) (Ioi 0) :=
      (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul hk_cont
    refine (hk0.add hkδ).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hk_nn y hy)), Pi.add_apply]
    rcases le_or_gt 1 y with hy1 | hy1
    · exact (mul_le_of_le_one_left (hk_nn y hy)
        (rpow_le_one_of_one_le_of_nonpos hy1 (by linarith))).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (hk_nn y hy)))
    · exact (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_ge hy hy1.le (by linarith)) (hk_nn y hy)).trans
        (le_add_of_nonneg_left (hk_nn y hy))
  have hprod : Integrable (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (k y * (1 + x * y) ^ β))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hcont_prod : ContinuousOn
        (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (k y * (1 + x * y) ^ β))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦
        Or.inl (ne_of_gt hp.1)).mul ((hk_cont.comp continuousOn_snd
          fun _ (hp : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ hp.2).mul (ContinuousOn.rpow_const
            (continuousOn_const.add (continuousOn_fst.mul continuousOn_snd))
            fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ Or.inl (by linarith [mul_pos hp.1 hp.2])))
    have haesm : AEStronglyMeasurable
        (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (k y * (1 + x * y) ^ β))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      exact hcont_prod.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    rw [integrable_prod_iff' haesm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have hcomp : IntegrableOn (fun x : ℝ ↦ (x * y) ^ (s - 1) *
          (1 + x * y) ^ (-(s + (-β - s)))) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_right_iff
          (f := fun v : ℝ ↦ v ^ (s - 1) * (1 + v) ^ (-(s + (-β - s)))) 0 hy).mpr
          (by simpa [zero_mul] using TauCeti.integrableOn_rpow_mul_one_add_rpow hs0 hsβ)
      exact IntegrableOn.congr_fun ((hcomp.const_mul (y ^ (1 - s))).const_mul (k y))
        (fun x (hx : 0 < x) ↦ by
          dsimp only [Function.uncurry_apply_pair]
          rw [mul_rpow hx.le hy.le, show -(s + (-β - s)) = β by ring]
          have hp : y ^ (1 - s) * y ^ (s - 1) = 1 := by
            rw [← rpow_add hy, show 1 - s + (s - 1) = 0 by ring, rpow_zero]
          linear_combination x ^ (s - 1) * k y * (1 + x * y) ^ β * hp) measurableSet_Ioi
    · refine IntegrableOn.congr_fun (hks.const_mul (ProbabilityTheory.beta s (-β - s)))
        (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair]
      rw [show ProbabilityTheory.beta s (-β - s) * (y ^ (-s) * k y) =
          k y * (y ^ (-s) * ProbabilityTheory.beta s (-β - s)) by ring,
        ← hx_beta y hy, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hk_nn y hy) (by positivity)))]
        ring
  have hm_eq : mellin g (s : ℂ) = ((∫ x in Ioi (0 : ℝ),
      ∫ y in Ioi (0 : ℝ), x ^ (s - 1) * (k y * (1 + x * y) ^ β) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    dsimp only [g]; rw [smul_eq_mul, show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, ← integral_const_mul]
  rw [hm_eq, integral_integral_swap hprod]; congr 1
  have hrhs : ∀ y ∈ Ioi (0 : ℝ), (∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (k y * (1 + x * y) ^ β)) =
      ProbabilityTheory.beta s (-β - s) * (y ^ (-s) * k y) := fun y (hy : 0 < y) ↦ by
    have heq : (fun x : ℝ ↦ x ^ (s - 1) * (k y * (1 + x * y) ^ β)) =
        fun x ↦ k y * (x ^ (s - 1) * (1 + x * y) ^ β) := by ext x; ring
    rw [heq, integral_const_mul, hx_beta y hy]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrhs, integral_const_mul]

private lemma hankelAmplitude_eq_nemes_stieltjes {ν z : ℝ} (hν : |ν| < 1 / 2) (hz : 0 < z) :
    Complex.hankelAmplitude ν z =
      ((sqrt (2 / π) * cos (π * ν) / π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          ((t ^ (-(1 / 2 : ℝ)) * exp (-t) * besselK ν t : ℝ) : ℂ) *
            (1 + Complex.I / (z : ℂ) * (t : ℂ))⁻¹ := by
  have hν_lo : -1 / 2 < ν := by linarith [(abs_lt.mp hν).1]
  have hν_hi : ν < 1 / 2 := (abs_lt.mp hν).2
  set δ : ℝ := (1 / 2 - |ν|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ_le1 : δ ≤ -(ν - 1 / 2) := by dsimp [δ]; linarith [le_abs_self ν]
  have hδ_pos1 : 0 < ν + 1 / 2 - δ := by dsimp [δ]; linarith [neg_abs_le ν]
  let H : Set ℂ := {w : ℂ | 0 < w.re + w.im}
  have hH_open : IsOpen H :=
    isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)
  have hH_conn : IsPreconnected H := ((convex_Ioi (0 : ℝ)).linear_preimage
    (Complex.reCLM + Complex.imCLM).toLinearMap).isPreconnected
  let k₁ : ℝ → ℝ := fun y ↦ exp (-(2 * y)) * y ^ (ν - 1 / 2)
  let k₂ : ℝ → ℝ := fun y ↦ y ^ (-(1 / 2 : ℝ)) * exp (-y) * besselK ν y
  have hk₁_int : ∀ {q : ℝ}, 0 < q →
      IntegrableOn (fun y : ℝ ↦ y ^ (q - 1) * exp (-(2 * y))) (Ioi 0) := fun {q} hq ↦
    IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1) (b := 2)
      (by linarith) one_pos two_pos) (fun y _ ↦ by
        show y ^ (q - 1) * exp (-(2 : ℝ) * y ^ (1 : ℝ)) = y ^ (q - 1) * exp (-(2 * y))
        rw [rpow_one]; ring_nf) measurableSet_Ioi
  have hp₁ := stieltjes_rpow_kernel_props (k := k₁) (β := ν - 1 / 2) (δ := δ)
    (by linarith) hδ hδ_le1
    ((continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))).continuousOn
      |>.mul (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne'))
    (fun y (hy : 0 < y) ↦ by dsimp [k₁]; positivity)
    (IntegrableOn.congr_fun (hk₁_int (q := ν + 1 / 2) (by linarith))
      (fun y _ ↦ by dsimp [k₁]; rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring, mul_comm])
      measurableSet_Ioi)
    (IntegrableOn.congr_fun (hk₁_int (q := ν + 3 / 2) (by linarith))
      (fun y (hy : 0 < y) ↦ by
        dsimp [k₁]; have : y * y ^ (ν - 1 / 2) = y ^ (ν + 3 / 2 - 1) := by
          nth_rw 1 [← rpow_one y]; rw [← rpow_add hy]; congr 1; ring
        linear_combination exp (-(2 * y)) * this.symm) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hk₁_int (q := ν + 1 / 2 - δ) hδ_pos1) (fun y (hy : 0 < y) ↦ by
      dsimp [k₁]; have : y ^ (-δ) * y ^ (ν - 1 / 2) = y ^ (ν + 1 / 2 - δ - 1) := by
        rw [← rpow_add hy]; congr 1; ring
      linear_combination exp (-(2 * y)) * this.symm) measurableSet_Ioi)
  have hp₂ := stieltjes_rpow_kernel_props (k := k₂) (β := -1) (δ := δ)
    (by norm_num) hδ (by dsimp [δ]; linarith [abs_nonneg ν])
    (((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul
      (continuous_exp.comp continuous_neg).continuousOn).mul
        (contDiffOn_besselK_Ioi ν).continuousOn)
    (fun y (hy : 0 < y) ↦ mul_nonneg (mul_nonneg (rpow_nonneg hy.le _) (exp_pos _).le)
      (besselK_pos ν hy).le)
    (IntegrableOn.congr_fun (integrableOn_exp_neg_mul_besselK_mul_rpow (ν := ν) (s := 1 / 2) hν)
      (fun y _ ↦ by dsimp [k₂]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]; ring)
      measurableSet_Ioi)
    (IntegrableOn.congr_fun (integrableOn_exp_neg_mul_besselK_mul_rpow (ν := ν) (s := 3 / 2)
      (by linarith)) (fun y (hy : 0 < y) ↦ by
        dsimp [k₂]; have : y * y ^ (-(1 / 2 : ℝ)) = y ^ ((3 / 2 : ℝ) - 1) := by
          nth_rw 1 [← rpow_one y]; rw [← rpow_add hy]; congr 1; norm_num
        linear_combination exp (-y) * besselK ν y * this.symm) measurableSet_Ioi)
    (IntegrableOn.congr_fun (integrableOn_exp_neg_mul_besselK_mul_rpow (ν := ν) (s := 1 / 2 - δ)
      (by dsimp [δ]; linarith)) (fun y (hy : 0 < y) ↦ by
        dsimp [k₂]; have : y ^ (-δ) * y ^ (-(1 / 2 : ℝ)) = y ^ (1 / 2 - δ - 1) := by
          rw [← rpow_add hy]; congr 1; ring
        linear_combination exp (-y) * besselK ν y * this.symm) measurableSet_Ioi)
  obtain ⟨hΦ₁_diff, hΦ₁_real, hg₁_cont, hg₁_bot, hg₁_top, hm₁⟩ := hp₁
  obtain ⟨hΦ₂_diff, hΦ₂_real, hg₂_cont, hg₂_bot, hg₂_top, hm₂⟩ := hp₂
  set c₁ : ℝ := (Gamma (ν + 1 / 2))⁻¹ * (2 : ℝ) ^ (ν + 1 / 2)
  set c₂ : ℝ := sqrt (2 / π) * cos (π * ν) / π
  let G₁ : ℝ → ℂ := fun x ↦ (c₁ : ℂ) *
    ((∫ y in Ioi (0 : ℝ), k₁ y * (1 + x * y) ^ (ν - 1 / 2) : ℝ) : ℂ)
  let G₂ : ℝ → ℂ := fun x ↦ (c₂ : ℂ) *
    ((∫ y in Ioi (0 : ℝ), k₂ y * (1 + x * y) ^ (-1 : ℝ) : ℝ) : ℂ)
  have hm_eq : ∀ s ∈ Ioo (0 : ℝ) δ, mellin G₁ (s : ℂ) = mellin G₂ (s : ℂ) := by
    intro s hs; obtain ⟨hs0, hsδ⟩ := hs
    have hs1 : s < 1 / 2 - ν := by dsimp [δ] at hsδ; linarith [le_abs_self ν]
    have hs2 : s < 1 / 2 + ν := by dsimp [δ] at hsδ; linarith [neg_abs_le ν]
    have hνs : |ν| < 1 / 2 - s := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hmG₁ : mellin G₁ (s : ℂ) = (c₁ : ℂ) * mellin _ (s : ℂ) := mellin_const_smul _ _ (c₁ : ℂ)
    have hmG₂ : mellin G₂ (s : ℂ) = (c₂ : ℂ) * mellin _ (s : ℂ) := mellin_const_smul _ _ (c₂ : ℂ)
    rw [hmG₁, hm₁ s ⟨hs0, hsδ⟩, hmG₂, hm₂ s ⟨hs0, hsδ⟩, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hI₁ : ∫ y in Ioi (0 : ℝ), y ^ (-s) * k₁ y =
        Gamma (1 / 2 + ν - s) * (2 : ℝ) ^ (s - ν - 1 / 2) := by
      have hg := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2 + ν - s) (by linarith) two_pos
      rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two] at hg
      have hhg : ∫ t in Ioi (0 : ℝ), t ^ (1 / 2 + ν - s - 1) * exp (-(2 * t)) =
          Gamma (1 / 2 + ν - s) * (2 : ℝ) ^ (s - ν - 1 / 2) := by
        simpa only [one_div, show -(2⁻¹ + ν - s) = s - ν - 2⁻¹ by ring, mul_comm] using hg
      refine (setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_).trans hhg
      dsimp [k₁]; have hp : y ^ (-s) * y ^ (ν - 1 / 2) = y ^ (1 / 2 + ν - s - 1) := by
        rw [← rpow_add hy]; congr 1; ring
      linear_combination exp (-(2 * y)) * hp
    have hI₂ : ∫ y in Ioi (0 : ℝ), y ^ (-s) * k₂ y =
        sqrt π * (2 : ℝ) ^ (s - 1 / 2) * Gamma (1 / 2 - s + ν) * Gamma (1 / 2 - s - ν) /
          Gamma (1 - s) := by
      have hk_val := integral_exp_neg_mul_besselK_mul_rpow hνs
      rw [show -(1 / 2 - s) = s - 1 / 2 by ring, show 1 / 2 - s + 1 / 2 = 1 - s by ring] at hk_val
      rw [← hk_val]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      dsimp [k₂]; have hp : y ^ (-s) * y ^ (-(1 / 2 : ℝ)) = y ^ (1 / 2 - s - 1) := by
        rw [← rpow_add hy]; congr 1; ring
      linear_combination exp (-y) * besselK ν y * hp
    have href := Gamma_mul_Gamma_one_sub (1 / 2 + ν)
    rw [show 1 - (1 / 2 + ν) = 1 / 2 - ν by ring,
      show π * (1 / 2 + ν) = π * ν + π / 2 by ring, sin_add_pi_div_two] at href
    have hG1s : Gamma (1 - s) ≠ 0 :=
      (Gamma_pos_of_pos (by dsimp [δ] at hsδ; linarith [abs_nonneg ν])).ne'
    have h2_1 : (2 : ℝ) ^ (ν + 1 / 2) * (2 : ℝ) ^ (s - ν - 1 / 2) = (2 : ℝ) ^ s := by
      rw [← rpow_add two_pos]; congr 1; ring
    have h2_2 : sqrt (2 / π) * sqrt π * (2 : ℝ) ^ (s - 1 / 2) = (2 : ℝ) ^ s := by
      rw [sqrt_div zero_le_two, div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne', sqrt_eq_rpow,
        ← rpow_add two_pos]; congr 1; ring
    have hinv_prod : (Gamma (ν + 1 / 2))⁻¹ * (Gamma (1 / 2 - ν))⁻¹ = cos (π * ν) / π := by
      rw [show ν + 1 / 2 = 1 / 2 + ν by ring, ← mul_inv, href, inv_div]
    rw [hI₁, hI₂, ProbabilityTheory.beta, ProbabilityTheory.beta,
      show -(ν - 1 / 2) - s = 1 / 2 - ν - s by ring, show s + (1 / 2 - ν - s) = 1 / 2 - ν by ring,
      show -(-1 : ℝ) - s = 1 - s by ring, show s + (1 - s) = 1 by ring, Gamma_one, div_one]
    dsimp [c₁, c₂]
    calc (Gamma (ν + 1 / 2))⁻¹ * 2 ^ (ν + 1 / 2) *
            (Gamma s * Gamma (1 / 2 - ν - s) / Gamma (1 / 2 - ν) *
              (Gamma (1 / 2 + ν - s) * 2 ^ (s - ν - 1 / 2)))
        = ((Gamma (ν + 1 / 2))⁻¹ * (Gamma (1 / 2 - ν))⁻¹) *
            (2 ^ (ν + 1 / 2) * 2 ^ (s - ν - 1 / 2)) *
            Gamma s * Gamma (1 / 2 + ν - s) * Gamma (1 / 2 - ν - s) := by ring
      _ = cos (π * ν) / π * 2 ^ s * Gamma s * Gamma (1 / 2 + ν - s) * Gamma (1 / 2 - ν - s) := by
          rw [hinv_prod, h2_1]
      _ = sqrt (2 / π) * cos (π * ν) / π * (Gamma s * Gamma (1 - s) *
            (sqrt π * 2 ^ (s - 1 / 2) * Gamma (1 / 2 - s + ν) * Gamma (1 / 2 - s - ν) /
              Gamma (1 - s))) := by
          rw [mul_assoc (Gamma s), mul_div_cancel₀ _ hG1s,
            show 1 / 2 - s + ν = 1 / 2 + ν - s by ring,
            show 1 / 2 - s - ν = 1 / 2 - ν - s by ring]
          linear_combination -(cos (π * ν) / π * Gamma s * Gamma (1 / 2 + ν - s) *
            Gamma (1 / 2 - ν - s)) * h2_2
  let U : Set ℂ := Complex.HadamardThreeLines.verticalStrip 0 δ
  have hU_conn : IsPreconnected U :=
    ((convex_Ioo (0 : ℝ) δ).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hG₁_cont : ContinuousOn G₁ (Ioi 0) := continuousOn_const.mul hg₁_cont
  have hG₂_cont : ContinuousOn G₂ (Ioi 0) := continuousOn_const.mul hg₂_cont
  set σ : ℝ := δ / 2
  have hm_vert : ∀ y : ℝ, mellin G₁ ((σ : ℂ) + (y : ℂ) * Complex.I) =
      mellin G₂ ((σ : ℂ) + (y : ℂ) * Complex.I) := fun y ↦
    (analyticOnNhd_mellin_verticalStrip (hG₁_cont.locallyIntegrableOn measurableSet_Ioi)
      (hg₁_top.const_mul_left _) (hg₁_bot.const_mul_left _)).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_mellin_verticalStrip (hG₂_cont.locallyIntegrableOn measurableSet_Ioi)
        (hg₂_top.const_mul_left _) (hg₂_bot.const_mul_left _)) hU_conn
      (z₀ := (σ : ℂ)) (by simp [Complex.HadamardThreeLines.verticalStrip, σ, hδ])
      (frequently_ofReal_nhdsNE (x₀ := σ) (r := δ / 2) (by positivity) fun x hx ↦
        hm_eq x ⟨by dsimp [σ] at hx; linarith [hx.1], by dsimp [σ] at hx; linarith [hx.2]⟩)
      (by simp [Complex.HadamardThreeLines.verticalStrip, σ, hδ])
  have heq_Ioi := eqOn_Ioi_of_mellin_vertical_eq
    (mellinConvergent_of_isBigO_rpow (hG₁_cont.locallyIntegrableOn measurableSet_Ioi)
      (hg₁_top.const_mul_left _) (by simp [σ, hδ]) (hg₁_bot.const_mul_left _) (by simp [σ, hδ]))
    (mellinConvergent_of_isBigO_rpow (hG₂_cont.locallyIntegrableOn measurableSet_Ioi)
      (hg₂_top.const_mul_left _) (by simp [σ, hδ]) (hg₂_bot.const_mul_left _) (by simp [σ, hδ]))
    hG₁_cont hG₂_cont hm_vert
  let Ψ₁ : ℂ → ℂ := fun w ↦
    (c₁ : ℂ) * ∫ y in Ioi (0 : ℝ), (k₁ y : ℂ) * (1 + w * (y : ℂ)) ^ (((ν - 1 / 2 : ℝ) : ℂ))
  let Ψ₂ : ℂ → ℂ := fun w ↦
    (c₂ : ℂ) * ∫ y in Ioi (0 : ℝ), (k₂ y : ℂ) * (1 + w * (y : ℂ)) ^ ((-1 : ℝ) : ℂ)
  have hwz_H : Complex.I / (z : ℂ) ∈ H := by
    change 0 < (Complex.I / (z : ℂ)).re + (Complex.I / (z : ℂ)).im
    rw [show Complex.I / (z : ℂ) = ((z⁻¹ : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_inv]; ring]
    simp [hz]
  have hΨ_eq := ((hΦ₁_diff.const_mul _).analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
    ((hΦ₂_diff.const_mul _).analyticOnNhd hH_open) hH_conn
    (z₀ := (1 : ℂ)) (by change 0 < (1 : ℝ) + 0; norm_num)
    (frequently_ofReal_nhdsNE (x₀ := 1) (r := 1) one_pos fun x hx ↦ by
      have hx0 : 0 < x := by linarith [hx.1]
      have h1 := hΦ₁_real hx0; have h2 := hΦ₂_real hx0
      dsimp only at h1 h2; change (c₁ : ℂ) * _ = (c₂ : ℂ) * _
      rw [h1, h2]; exact heq_Ioi hx0) hwz_H
  have hΨ₁_id : Ψ₁ (Complex.I / (z : ℂ)) = Complex.hankelAmplitude ν z := by
    rw [Complex.hankelAmplitude_def]
    have hsub := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (exp (-u) : ℂ) *
      ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        (1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))) ^ ((ν : ℂ) - 1 / 2)) 0 two_pos
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hsub
    have hsub2 : (∫ u in Ioi (0 : ℝ), (exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        (1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))) ^ ((ν : ℂ) - 1 / 2)) =
        2 * ∫ y in Ioi (0 : ℝ), (exp (-(2 * y)) : ℂ) * (((2 * y : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          (1 + Complex.I * ((2 * y : ℝ) : ℂ) / (2 * (z : ℂ))) ^ ((ν : ℂ) - 1 / 2) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have hcongr : (∫ y in Ioi (0 : ℝ), (exp (-(2 * y)) : ℂ) *
        (((2 * y : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          (1 + Complex.I * ((2 * y : ℝ) : ℂ) / (2 * (z : ℂ))) ^ ((ν : ℂ) - 1 / 2)) =
        (((2 : ℝ) ^ (ν - 1 / 2) : ℝ) : ℂ) * ∫ y in Ioi (0 : ℝ), (k₁ y : ℂ) *
          (1 + Complex.I / (z : ℂ) * (y : ℂ)) ^ (((ν - 1 / 2 : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      dsimp [k₁]; rw [show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * y), mul_rpow zero_le_two hy.le,
        show 1 + Complex.I * ((2 * y : ℝ) : ℂ) / (2 * (z : ℂ)) =
          1 + Complex.I / (z : ℂ) * (y : ℂ) by
            push_cast; field_simp [(Complex.ofReal_ne_zero.mpr hz.ne')],
        Complex.ofReal_mul, Complex.ofReal_mul]; ring
    dsimp [Ψ₁, c₁]; rw [hsub2, hcongr,
      show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      ← Complex.ofReal_inv, show (2 : ℝ) ^ (ν + 1 / 2) = 2 * (2 : ℝ) ^ (ν - 1 / 2) by
        rw [show ν + 1 / 2 = 1 + (ν - 1 / 2) by ring, rpow_add two_pos, rpow_one]]
    push_cast; ring
  have hΨ₂_id : Ψ₂ (Complex.I / (z : ℂ)) = ((sqrt (2 / π) * cos (π * ν) / π : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2 : ℝ)) * exp (-t) * besselK ν t : ℝ) : ℂ) *
        (1 + Complex.I / (z : ℂ) * (t : ℂ))⁻¹ := by
    dsimp [Ψ₂, c₂, k₂]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Complex.ofReal_neg, Complex.ofReal_one, Complex.cpow_neg_one]
  exact hΨ₁_id.symm.trans (hΨ_eq.trans hΨ₂_id)

private lemma nemes_moment_eq_hankelCoeff {ν : ℝ} (hcos : cos (π * ν) ≠ 0) {k : ℕ}
    (hk : |ν| < (k : ℝ) + 1 / 2) :
    sqrt (2 / π) * cos (π * ν) / π *
      (∫ t in Ioi (0 : ℝ), exp (-t) * besselK ν t * t ^ (((k : ℝ) + 1 / 2) - 1)) =
      (-1 : ℝ) ^ k * hankelCoeff ν k := by
  rw [integral_exp_neg_mul_besselK_mul_rpow hk, ← nemesCoeff_eq_hankelCoeff hcos k, nemesCoeff_def,
    show (k : ℝ) + 1 / 2 + 1 / 2 = (k : ℝ) + 1 by ring, Gamma_nat_eq_factorial,
    sqrt_div zero_le_two, show -((k : ℝ) + 1 / 2) = -(k : ℝ) - 1 / 2 by ring,
    rpow_sub two_pos, rpow_neg zero_le_two, rpow_natCast, ← sqrt_eq_rpow]
  set Ga : ℝ := Gamma ((k : ℝ) + 1 / 2 + ν); set Gb : ℝ := Gamma ((k : ℝ) + 1 / 2 - ν)
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc sqrt 2 / sqrt π * cos (π * ν) / π *
          (sqrt π * ((2 ^ k)⁻¹ / sqrt 2) * Ga * Gb / k.factorial)
      = cos (π * ν) * Ga * Gb / (2 ^ k * k.factorial * π) := by
          field_simp [(by positivity : sqrt 2 ≠ 0), (by positivity : sqrt π ≠ 0), pi_ne_zero,
            (by positivity : (k.factorial : ℝ) ≠ 0), (by positivity : (2 : ℝ) ^ k ≠ 0)]
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * cos (π * ν) * Ga * Gb / (2 ^ k * k.factorial * π) := by
          rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * cos (π * ν) / (2 ^ k * k.factorial * π) * Ga * Gb) := by
          ring

private lemma inv_one_add_sq_eq_sum (u : ℝ) (N : ℕ) :
    (1 + u ^ 2)⁻¹ = (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * u ^ (2 * n)) +
      (-1 : ℝ) ^ N * u ^ (2 * N) / (1 + u ^ 2) := by
  induction N with
  | zero => simp [div_eq_mul_inv]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (-1 : ℝ) N,
      show 2 * (N + 1) = 2 * N + 2 by omega, pow_add u (2 * N) 2]
    field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]; ring

private lemma integrableOn_nemesRem_integrand {z ν : ℝ} {K : ℕ} (hK : |ν| < (K : ℝ) + 1 / 2) :
    IntegrableOn (fun t : ℝ ↦ t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t)
      (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ ↦
      t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t) (Ioi 0) :=
    (((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
      (continuous_exp.comp continuous_neg).continuousOn).div (by fun_prop)
        fun _ _ ↦ by positivity).mul (contDiffOn_besselK_Ioi ν).continuousOn
  refine (integrableOn_exp_neg_mul_besselK_mul_rpow hK).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hpos : 0 < t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t :=
    mul_pos (div_pos (mul_pos (rpow_pos_of_pos ht _) (exp_pos _)) (by positivity))
      (besselK_pos ν ht)
  rw [norm_eq_abs, abs_of_pos hpos, div_mul_eq_mul_div]
  exact (div_le_self (mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
    (besselK_pos ν ht).le) (by linarith [sq_nonneg (t / z)])).trans_eq
    (by rw [show (K : ℝ) + 1 / 2 - 1 = (K : ℝ) - 1 / 2 by ring]; ring)

private lemma nemesRemainder_expand {z ν : ℝ} (hz : 0 < z) (hν : |ν| < 1 / 2)
    (p L : ℕ) (hp : p ≤ 1) :
    nemesRemainder p z ν = (-1 : ℝ) ^ p *
      (∑ n ∈ Finset.range L, (-1 : ℝ) ^ n * hankelCoeff ν (2 * n + p) / z ^ (2 * n + p)) +
      nemesRemainder (2 * L + p) z ν := by
  have hν_lo := (abs_lt.mp hν).1; have hν_hi := (abs_lt.mp hν).2
  have hcos_ne : cos (π * ν) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).ne'
  rw [nemesRemainder_def p, nemesRemainder_def (2 * L + p), show p / 2 = 0 by omega,
    show (2 * L + p) / 2 = L by omega, pow_zero, one_mul]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      t ^ ((p : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t =
      (∑ n ∈ Finset.range L, (-1 : ℝ) ^ n * (z ^ (2 * n))⁻¹ *
        (exp (-t) * besselK ν t * t ^ (((2 * n + p : ℕ) : ℝ) + 1 / 2 - 1))) +
      (-1 : ℝ) ^ L * (z ^ (2 * L))⁻¹ *
        (t ^ (((2 * L + p : ℕ) : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t) :=
    fun t (ht : 0 < t) ↦ by
      have hgeom := congrArg (fun r ↦ t ^ ((p : ℝ) - 1 / 2) * exp (-t) * besselK ν t * r)
        (inv_one_add_sq_eq_sum (t / z) L)
      rw [div_eq_mul_inv, mul_right_comm _ _ (besselK ν t), hgeom, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [div_pow, ← rpow_natCast t (2 * n)]
        have htp : t ^ ((p : ℝ) - 1 / 2) * t ^ ((2 * n : ℕ) : ℝ) =
            t ^ (((2 * n + p : ℕ) : ℝ) + 1 / 2 - 1) := by
          rw [← rpow_add ht]; congr 1; push_cast; ring
        linear_combination (-1 : ℝ) ^ n * (z ^ (2 * n))⁻¹ * exp (-t) * besselK ν t * htp
      · rw [div_pow, ← rpow_natCast t (2 * L)]
        have htp : t ^ ((p : ℝ) - 1 / 2) * t ^ ((2 * L : ℕ) : ℝ) =
            t ^ (((2 * L + p : ℕ) : ℝ) - 1 / 2) := by
          rw [← rpow_add ht]; congr 1; push_cast; ring
        calc t ^ ((p : ℝ) - 1 / 2) * exp (-t) * besselK ν t *
              ((-1 : ℝ) ^ L * (t ^ ((2 * L : ℕ) : ℝ) / z ^ (2 * L)) / (1 + (t / z) ^ 2))
            = (-1 : ℝ) ^ L * (z ^ (2 * L))⁻¹ *
                ((t ^ ((p : ℝ) - 1 / 2) * t ^ ((2 * L : ℕ) : ℝ)) *
                  exp (-t) / (1 + (t / z) ^ 2) * besselK ν t) := by ring
          _ = (-1 : ℝ) ^ L * (z ^ (2 * L))⁻¹ *
                (t ^ (((2 * L + p : ℕ) : ℝ) - 1 / 2) * exp (-t) /
                  (1 + (t / z) ^ 2) * besselK ν t) := by rw [htp]
  have hint_sum : ∀ n ∈ Finset.range L, IntegrableOn (fun t : ℝ ↦ (-1 : ℝ) ^ n * (z ^ (2 * n))⁻¹ *
      (exp (-t) * besselK ν t * t ^ (((2 * n + p : ℕ) : ℝ) + 1 / 2 - 1))) (Ioi 0) := fun n _ ↦
    (integrableOn_exp_neg_mul_besselK_mul_rpow
      (by linarith [(2 * n + p).cast_nonneg (α := ℝ)])).const_mul _
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (-1 : ℝ) ^ L * (z ^ (2 * L))⁻¹ *
      (t ^ (((2 * L + p : ℕ) : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t))
      (Ioi 0) :=
    (integrableOn_nemesRem_integrand (by linarith [(2 * L + p).cast_nonneg (α := ℝ)])).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add (integrable_finsetSum _ hint_sum) hint_tail,
    integral_finsetSum _ hint_sum, integral_const_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, pow_add z (2 * n) p]
    have hm := nemes_moment_eq_hankelCoeff hcos_ne (k := 2 * n + p)
      (by linarith [(2 * n + p).cast_nonneg (α := ℝ)])
    rw [pow_add (-1 : ℝ) (2 * n) p, pow_mul (-1 : ℝ) 2 n, neg_one_sq, one_pow, one_mul] at hm
    calc sqrt (2 / π) * cos (π * ν) / (z ^ p * π) *
            ((-1 : ℝ) ^ n * (z ^ (2 * n))⁻¹ *
              ∫ t in Ioi (0 : ℝ),
                exp (-t) * besselK ν t * t ^ (((2 * n + p : ℕ) : ℝ) + 1 / 2 - 1))
        = (-1 : ℝ) ^ n / (z ^ (2 * n) * z ^ p) *
            (sqrt (2 / π) * cos (π * ν) / π *
              ∫ t in Ioi (0 : ℝ),
                exp (-t) * besselK ν t * t ^ (((2 * n + p : ℕ) : ℝ) + 1 / 2 - 1)) := by
            field_simp [pow_ne_zero p hz.ne', pow_ne_zero (2 * n) hz.ne', pi_ne_zero]
      _ = (-1 : ℝ) ^ p *
            ((-1 : ℝ) ^ n * hankelCoeff ν (2 * n + p) / (z ^ (2 * n) * z ^ p)) := by rw [hm]; ring
  · rw [pow_add z (2 * L) p]
    set I : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (((2 * L + p : ℕ) : ℝ) - 1 / 2) * exp (-t) /
      (1 + (t / z) ^ 2) * besselK ν t
    field_simp [pow_ne_zero p hz.ne', pow_ne_zero (2 * L) hz.ne', pi_ne_zero]

private lemma besselJ_eq_hankelCoeff_nemesRemainder_of_abs_lt_half {N M : ℕ} {z ν : ℝ}
    (hz : 0 < z) (hν : |ν| < 1 / 2) :
    besselJ ν z = sqrt (2 / (π * z)) *
      (cos (z - π / 2 * ν - π / 4) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * hankelCoeff ν (2 * n) / z ^ (2 * n) +
          nemesRemainder (2 * N) z ν) -
      sin (z - π / 2 * ν - π / 4) *
        (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * hankelCoeff ν (2 * n + 1) / z ^ (2 * n + 1) -
          nemesRemainder (2 * M + 1) z ν)) := by
  have hν_lo : -1 / 2 < ν := by linarith [(abs_lt.mp hν).1]
  have hker : ∀ t : ℝ, (1 + Complex.I / (z : ℂ) * (t : ℂ))⁻¹ =
      ((1 / (1 + (t / z) ^ 2) : ℝ) : ℂ) -
        Complex.I * (((t / z) / (1 + (t / z) ^ 2) : ℝ) : ℂ) := fun t ↦ by
    set u : ℝ := t / z
    have hdenC : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + u ^ 2 ≠ 0)
    rw [show Complex.I / (z : ℂ) * (t : ℂ) = Complex.I * (u : ℂ) by dsimp [u]; push_cast; ring]
    refine inv_eq_of_mul_eq_one_right ?_
    push_cast; field_simp [hdenC]; linear_combination -(u : ℂ) ^ 2 * Complex.I_sq
  have hsplit_A : Complex.hankelAmplitude ν z =
      (nemesRemainder 0 z ν : ℂ) - Complex.I * (nemesRemainder 1 z ν : ℂ) := by
    rw [hankelAmplitude_eq_nemes_stieltjes hν hz]
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        ((t ^ (-(1 / 2 : ℝ)) * exp (-t) * besselK ν t : ℝ) : ℂ) *
          (1 + Complex.I / (z : ℂ) * (t : ℂ))⁻¹ =
        ((t ^ ((0 : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t : ℝ) : ℂ) -
          Complex.I * ((z⁻¹ : ℝ) : ℂ) *
            ((t ^ ((1 : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t : ℝ) : ℂ) :=
      fun t (ht : 0 < t) ↦ by
        rw [hker t, mul_sub, ← Complex.ofReal_mul, mul_left_comm _ Complex.I, ← Complex.ofReal_mul]
        have ht1 : t ^ (-(1 / 2 : ℝ)) * t = t ^ ((1 : ℝ) - 1 / 2) := by
          nth_rw 2 [← rpow_one t]; rw [← rpow_add ht]; congr 1; norm_num
        have hre : t ^ (-(1 / 2 : ℝ)) * exp (-t) * besselK ν t * (1 / (1 + (t / z) ^ 2)) =
            t ^ ((0 : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t := by
          rw [zero_sub]; ring
        have him : t ^ (-(1 / 2 : ℝ)) * exp (-t) * besselK ν t * ((t / z) / (1 + (t / z) ^ 2)) =
            z⁻¹ * (t ^ ((1 : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t) := by
          linear_combination exp (-t) * besselK ν t * z⁻¹ / (1 + (t / z) ^ 2) * ht1
        rw [hre, him, mul_assoc Complex.I, ← Complex.ofReal_mul]
    have hi0 : IntegrableOn (fun t : ℝ ↦ ((t ^ (((0 : ℕ) : ℝ) - 1 / 2) * exp (-t) /
        (1 + (t / z) ^ 2) * besselK ν t : ℝ) : ℂ)) (Ioi 0) :=
      (integrableOn_nemesRem_integrand (K := 0) (by simpa using hν)).ofReal (𝕜 := ℂ)
    have hi1 : IntegrableOn (fun t : ℝ ↦ Complex.I * ((z⁻¹ : ℝ) : ℂ) *
        ((t ^ (((1 : ℕ) : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t : ℝ) : ℂ))
        (Ioi 0) :=
      ((integrableOn_nemesRem_integrand (K := 1) (by linarith)).ofReal (𝕜 := ℂ)).const_mul _
    simp only [Nat.cast_zero, Nat.cast_one] at hi0 hi1
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hi0 hi1,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      nemesRemainder_def 0, nemesRemainder_def 1]
    simp only [pow_zero, one_mul, Nat.cast_zero, show (1 : ℕ) / 2 = 0 by rfl, pow_one, Nat.cast_one]
    push_cast; ring
  have hR0 := nemesRemainder_expand hz hν 0 N (by omega)
  have hR1 := nemesRemainder_expand hz hν 1 M (by omega)
  simp only [pow_zero, one_mul, add_zero, pow_one, neg_one_mul] at hR0 hR1
  rw [besselJ_eq_sqrt_mul_re_hankelAmplitude hν_lo hz, hsplit_A, hankelPhase_def,
    show z - ν * π / 2 - π / 4 = z - π / 2 * ν - π / 4 by ring]
  set θ : ℝ := z - π / 2 * ν - π / 4
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) *
      ((nemesRemainder 0 z ν : ℂ) - Complex.I * (nemesRemainder 1 z ν : ℂ))).re =
      cos θ * nemesRemainder 0 z ν + sin θ * nemesRemainder 1 z ν := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
  rw [hre, hR0, hR1]; ring

private def hankelCoeffC (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => hankelCoeffC w k * (4 * w ^ 2 - (2 * (k : ℂ) + 1) ^ 2) / (8 * ((k : ℂ) + 1))

private lemma hankelCoeffC_ofReal (ν : ℝ) (k : ℕ) :
    hankelCoeffC (ν : ℂ) k = (hankelCoeff ν k : ℂ) := by
  induction k with
  | zero => simp [hankelCoeffC]
  | succ k ih => simp [hankelCoeffC, hankelCoeff_succ, ih]

private lemma differentiable_hankelCoeffC (k : ℕ) :
    Differentiable ℂ (fun w ↦ hankelCoeffC w k) := by
  induction k with
  | zero => exact differentiable_const 1
  | succ k ih =>
    simp only [hankelCoeffC]
    exact ((ih.mul (((differentiable_id.pow 2).const_mul 4).sub
      (differentiable_const _))).div_const _)

private lemma norm_complex_cosh_and_sinh_le (w : ℂ) (u : ℝ) :
    ‖Complex.cosh (w * (u : ℂ))‖ ≤ cosh (|w.re| * u) ∧
      ‖Complex.sinh (w * (u : ℂ))‖ ≤ cosh (|w.re| * u) := by
  have h1 : ‖Complex.exp (w * (u : ℂ))‖ = exp (w.re * u) := by simp [Complex.norm_exp]
  have h2 : ‖Complex.exp (-(w * (u : ℂ)))‖ = exp (-(w.re * u)) := by simp [Complex.norm_exp]
  have hcosh_eq : (exp (w.re * u) + exp (-(w.re * u))) / 2 = cosh (|w.re| * u) := by
    rw [← cosh_eq]; rcases le_or_gt 0 w.re with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, cosh_neg]
  refine ⟨?_, ?_⟩
  · rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two).trans_eq
      (by rw [h1, h2, hcosh_eq])
  · rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two).trans_eq
      (by rw [h1, h2, hcosh_eq])

private lemma cosh_mul_le_cosh_mul {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) :
    cosh (a * u) ≤ cosh (b * u) := by
  rw [cosh_eq, cosh_eq]
  have he1 : exp (b * u) * exp (-((b + a) * u)) = exp (-(a * u)) := by rw [← exp_add]; congr 1; ring
  have he2 : exp (a * u) * exp (-((b + a) * u)) = exp (-(b * u)) := by rw [← exp_add]; congr 1; ring
  have hdiff : (exp (b * u) + exp (-(b * u))) - (exp (a * u) + exp (-(a * u))) =
      (exp (b * u) - exp (a * u)) * (1 - exp (-((b + a) * u))) := by linear_combination he1 - he2
  have h1 : 0 ≤ exp (b * u) - exp (a * u) :=
    sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hu))
  have h2 : 0 ≤ 1 - exp (-((b + a) * u)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  linarith [mul_nonneg h1 h2]

private lemma integrable_nemes_prod (K : ℕ) {z R : ℝ} (hR : |R| < (K : ℝ) + 1 / 2) :
    Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
        (exp (-p.1 * cosh p.2) * cosh (R * p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦
      p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
        (exp (-p.1 * cosh p.2) * cosh (R * p.2))) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (((continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦
      Or.inl (ne_of_gt hp.1)).mul (by fun_prop)).div (by fun_prop)
        fun _ _ ↦ by positivity).mul (by fun_prop)
  have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
        (exp (-p.1 * cosh p.2) * cosh (R * p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [integrable_prod_iff haesm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (integrableOn_exp_neg_mul_cosh_mul_cosh R ht).const_mul _
  · refine IntegrableOn.congr_fun (integrableOn_nemesRem_integrand (z := z) hR)
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [besselK_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      (norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
        (by positivity)) (mul_nonneg (exp_pos _).le (cosh_pos _).le))).symm

private lemma differentiableOn_nemesIntC (K : ℕ) {z : ℝ} :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ p : ℝ × ℝ,
      ((p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
        exp (-p.1 * cosh p.2) : ℝ) : ℂ) * Complex.cosh (w * (p.2 : ℂ))
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))
      {w : ℂ | |w.re| < (K : ℝ) + 1 / 2} := by
  intro w₀ hw₀; change |w₀.re| < (K : ℝ) + 1 / 2 at hw₀
  set R : ℝ := (|w₀.re| + ((K : ℝ) + 1 / 2)) / 2
  set R' : ℝ := (R + ((K : ℝ) + 1 / 2)) / 2
  set δ : ℝ := R' - R
  have hR0 : 0 < R := by dsimp [R]; linarith [abs_nonneg w₀.re, K.cast_nonneg (α := ℝ)]
  have hδ : 0 < δ := by dsimp [δ, R', R]; linarith
  have hR_lt : |R| < (K : ℝ) + 1 / 2 := by rw [abs_of_pos hR0]; dsimp [R]; linarith
  have hR'_lt : |R'| < (K : ℝ) + 1 / 2 := by
    rw [abs_of_pos (by dsimp [R']; linarith)]; dsimp [R', R]; linarith
  let Ω : Set ℂ := {w : ℂ | |w.re| < R}
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  have hΩ_open : IsOpen Ω := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hw₀Ω : w₀ ∈ Ω := by change |w₀.re| < R; dsimp [R]; linarith
  let wt : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
    exp (-p.1 * cosh p.2)
  have hwt_cont : ContinuousOn wt (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (((continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦
      Or.inl (ne_of_gt hp.1)).mul (by fun_prop)).div (by fun_prop)
        fun _ _ ↦ by positivity).mul (by fun_prop)
  have hae_pos : ∀ᵐ p ∂μ, 0 < p.1 ∧ 0 < p.2 := by
    rw [show μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
      Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hmeas_c : ∀ f : ℝ × ℝ → ℂ, Continuous f →
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (wt p : ℂ) * f p) μ := fun f hf ↦ by
    rw [show μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
      Measure.prod_restrict _ _]
    exact ((Complex.continuous_ofReal.continuousOn.comp hwt_cont (mapsTo_univ _ _)).mul
      hf.continuousOn).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ (wt p : ℂ) * Complex.cosh (w₀ * (p.2 : ℂ))) μ := by
    refine (integrable_nemes_prod K (z := z) hR_lt).mono' (hmeas_c _ (by fun_prop)) ?_
    filter_upwards [hae_pos] with p ⟨hp1, hp2⟩
    have hwt0 : 0 ≤ wt p := mul_nonneg (div_nonneg (mul_nonneg (rpow_nonneg hp1.le _)
      (exp_pos _).le) (by positivity)) (exp_pos _).le
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hwt0]
    exact (mul_le_mul_of_nonneg_left ((norm_complex_cosh_and_sinh_le w₀ p.2).1.trans
      (cosh_mul_le_cosh_mul (abs_nonneg _) (le_of_lt hw₀Ω) hp2.le)) hwt0).trans_eq
      (by dsimp [wt]; ring)
  have hB_int : Integrable (fun p : ℝ × ℝ ↦ (2 / δ) * (wt p * cosh (R' * p.2))) μ :=
    ((integrable_nemes_prod K (z := z) hR'_lt).const_mul (2 / δ)).congr
      (Eventually.of_forall fun p ↦ by dsimp [wt]; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Ω)
    (F := fun w p ↦ (wt p : ℂ) * Complex.cosh (w * (p.2 : ℂ)))
    (F' := fun w p ↦ (wt p : ℂ) * ((p.2 : ℂ) * Complex.sinh (w * (p.2 : ℂ))))
    (bound := fun p ↦ (2 / δ) * (wt p * cosh (R' * p.2))) (hΩ_open.mem_nhds hw₀Ω)
    (Eventually.of_forall fun w ↦ hmeas_c _ (by fun_prop)) hF_int (hmeas_c _ (by fun_prop))
    (by filter_upwards [hae_pos] with p ⟨hp1, hp2⟩ w hw
        have hwt0 : 0 ≤ wt p := mul_nonneg (div_nonneg (mul_nonneg (rpow_nonneg hp1.le _)
          (exp_pos _).le) (by positivity)) (exp_pos _).le
        have hu_dom : p.2 * cosh (|w.re| * p.2) ≤ (2 / δ) * cosh (R' * p.2) := by
          have hu_exp : p.2 ≤ δ⁻¹ * exp (δ * p.2) :=
            (le_div_iff₀' hδ).mpr (by linarith [add_one_le_exp (δ * p.2)]) |>.trans_eq
              (div_eq_inv_mul _ _)
          have hc1 : cosh (|w.re| * p.2) ≤ exp (R * p.2) := by
            rw [cosh_eq]
            have h1 : exp (|w.re| * p.2) ≤ exp (R * p.2) :=
              exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hw) hp2.le)
            have h2 : exp (-(|w.re| * p.2)) ≤ exp (R * p.2) :=
              exp_le_exp.mpr (by nlinarith [abs_nonneg w.re])
            linarith
          have hc2 : exp (R' * p.2) ≤ 2 * cosh (R' * p.2) := by
            rw [cosh_eq]; linarith [exp_pos (-(R' * p.2))]
          calc p.2 * cosh (|w.re| * p.2) ≤ (δ⁻¹ * exp (δ * p.2)) * exp (R * p.2) :=
                mul_le_mul hu_exp hc1 (cosh_pos _).le (by positivity)
            _ = δ⁻¹ * exp (R' * p.2) := by rw [mul_assoc, ← exp_add]; congr 2; dsimp [δ]; ring
            _ ≤ (2 / δ) * cosh (R' * p.2) := by
                have h2d : δ⁻¹ * (2 * cosh (R' * p.2)) = 2 / δ * cosh (R' * p.2) := by ring
                nlinarith [inv_nonneg.mpr hδ.le]
        rw [norm_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hwt0,
          Complex.norm_real, norm_eq_abs, abs_of_pos hp2]
        exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (norm_complex_cosh_and_sinh_le w p.2).2 hp2.le).trans hu_dom) hwt0).trans_eq (by ring))
    hB_int
    (by filter_upwards [hae_pos] with p _ w _
        exact (((hasDerivAt_id' w).mul_const (p.2 : ℂ)).ccosh.const_mul (wt p : ℂ)).congr_deriv
          (by ring))).2
  exact hd.differentiableAt.differentiableWithinAt

/-- **Nemes's large-argument Hankel expansion (pole-free `Real.hankelCoeff` form)**: for all
$N, M \in \mathbb{N}$, $z > 0$, and real orders $\nu$ with $|\nu| < 2N - 1/2$ and
$|\nu| < 2M + 1/2$ (including half-integers), $J_\nu(z)$ admits the exact trigonometric Hankel
expansion with integral remainders `PaperLib.Real.nemesRemainder (2 * N) z ν` and
`PaperLib.Real.nemesRemainder (2 * M + 1) z ν`. -/
theorem besselJ_eq_hankelCoeff_nemesRemainder {N M : ℕ} {z ν : ℝ} (hz : 0 < z)
    (hN : |ν| < 2 * (N : ℝ) - 1 / 2) (hM : |ν| < 2 * (M : ℝ) + 1 / 2) :
    Real.besselJ ν z = Real.sqrt (2 / (Real.pi * z)) *
      (Real.cos (z - Real.pi / 2 * ν - Real.pi / 4) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.hankelCoeff ν (2 * n) / z ^ (2 * n) +
          nemesRemainder (2 * N) z ν) -
      Real.sin (z - Real.pi / 2 * ν - Real.pi / 4) *
        (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * Real.hankelCoeff ν (2 * n + 1) / z ^ (2 * n + 1) -
          nemesRemainder (2 * M + 1) z ν)) := by
  have hN1 : 1 ≤ N := by
    by_contra! h0; interval_cases N
    linarith [abs_nonneg ν, show 2 * ((0 : ℕ) : ℝ) - 1 / 2 = -1 / 2 by norm_num]
  set B : ℝ := min (2 * (N : ℝ) - 1 / 2) (2 * (M : ℝ) + 1 / 2)
  have hB_half : 1 / 2 ≤ B := le_min
    (by have h : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith)
    (by linarith [M.cast_nonneg (α := ℝ)])
  let S : Set ℂ := {w : ℂ | |w.re| < B}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hS_conn : IsPreconnected S := by
    have hS_eq : S = Complex.reCLM.toLinearMap ⁻¹' Ioo (-B) B := by ext w; simp [S, abs_lt]
    rw [hS_eq]; exact ((convex_Ioo (-B) B).linear_preimage _).isPreconnected
  let remC : ℕ → ℂ → ℂ := fun K w ↦
    ((-1 : ℂ) ^ (K / 2) * ((sqrt (2 / π) : ℝ) : ℂ) * Complex.cos ((π : ℂ) * w) /
      ((z : ℂ) ^ K * (π : ℂ))) *
      ∫ p : ℝ × ℝ, ((p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
        exp (-p.1 * cosh p.2) : ℝ) : ℂ) * Complex.cosh (w * (p.2 : ℂ))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
  let LHS : ℂ → ℂ := fun w ↦ Complex.besselJ w (z : ℂ)
  let RHS : ℂ → ℂ := fun w ↦ ((sqrt (2 / (π * z)) : ℝ) : ℂ) *
    (Complex.cos ((z : ℂ) - (π : ℂ) / 2 * w - (π : ℂ) / 4) *
      ((∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * hankelCoeffC w (2 * n) / (z : ℂ) ^ (2 * n)) +
        remC (2 * N) w) -
    Complex.sin ((z : ℂ) - (π : ℂ) / 2 * w - (π : ℂ) / 4) *
      ((∑ n ∈ Finset.range M, (-1 : ℂ) ^ n * hankelCoeffC w (2 * n + 1) / (z : ℂ) ^ (2 * n + 1)) -
        remC (2 * M + 1) w))
  have hLHS_an : AnalyticOnNhd ℂ LHS S :=
    (Complex.differentiable_besselJ_order (Complex.ofReal_ne_zero.mpr hz.ne')).differentiableOn
      |>.analyticOnNhd hS_open
  have hremC_diff : ∀ K : ℕ, B < (K : ℝ) + 1 / 2 → DifferentiableOn ℂ (remC K) S := fun K hBK ↦
    ((((differentiable_const _).mul (Complex.differentiable_cos.comp
      (differentiable_id.const_mul _))).div_const _).differentiableOn).mul
      ((differentiableOn_nemesIntC K (z := z)).mono fun w (hw : |w.re| < B) ↦ hw.trans hBK)
  have hB_N : B < ((2 * N : ℕ) : ℝ) + 1 / 2 := by
    have : B ≤ 2 * (N : ℝ) - 1 / 2 := min_le_left _ _; push_cast; linarith
  have hB_M : B < ((2 * M + 1 : ℕ) : ℝ) + 1 / 2 := by
    have : B ≤ 2 * (M : ℝ) + 1 / 2 := min_le_right _ _; push_cast; linarith
  have hRHS_an : AnalyticOnNhd ℂ RHS S := by
    refine (DifferentiableOn.const_mul (DifferentiableOn.sub (DifferentiableOn.mul ?_ ?_)
      (DifferentiableOn.mul ?_ ?_)) _).analyticOnNhd hS_open
    · exact (Complex.differentiable_cos.comp (((differentiable_const _).sub
        (differentiable_id.const_mul _)).sub (differentiable_const _))).differentiableOn
    · exact (Differentiable.differentiableOn (Differentiable.fun_sum fun n _ ↦
        ((differentiable_hankelCoeffC (2 * n)).const_mul _).div_const _)).add
        (hremC_diff (2 * N) hB_N)
    · exact (Complex.differentiable_sin.comp (((differentiable_const _).sub
        (differentiable_id.const_mul _)).sub (differentiable_const _))).differentiableOn
    · exact (Differentiable.differentiableOn (Differentiable.fun_sum fun n _ ↦
        ((differentiable_hankelCoeffC (2 * n + 1)).const_mul _).div_const _)).sub
        (hremC_diff (2 * M + 1) hB_M)
  have hremC_real : ∀ {K : ℕ} {μ : ℝ}, |μ| < (K : ℝ) + 1 / 2 →
      remC K (μ : ℂ) = (nemesRemainder K z μ : ℂ) := fun {K μ} hμK ↦ by
    dsimp [remC]; rw [nemesRemainder_def]
    have hprod_eq : (∫ p : ℝ × ℝ, ((p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
          exp (-p.1 * cosh p.2) : ℝ) : ℂ) * Complex.cosh ((μ : ℂ) * (p.2 : ℂ))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) =
        ((∫ t in Ioi (0 : ℝ), t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) *
          besselK μ t : ℝ) : ℂ) := by
      have hc : (fun p : ℝ × ℝ ↦ ((p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
          exp (-p.1 * cosh p.2) : ℝ) : ℂ) * Complex.cosh ((μ : ℂ) * (p.2 : ℂ))) =
          fun p ↦ ((p.1 ^ ((K : ℝ) - 1 / 2) * exp (-p.1) / (1 + (p.1 / z) ^ 2) *
            (exp (-p.1 * cosh p.2) * cosh (μ * p.2)) : ℝ) : ℂ) := by
        ext p; rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_mul]
        congr 1; ring
      rw [hc, integral_complex_ofReal, integral_prod _ (integrable_nemes_prod K (z := z) hμK)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only; rw [integral_const_mul, ← besselK_def]
    rw [hprod_eq, show (π : ℂ) * (μ : ℂ) = ((π * μ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos]; push_cast; rfl
  have hRHS_real : ∀ {μ : ℝ}, |μ| < B → RHS (μ : ℂ) = ((sqrt (2 / (π * z)) *
      (cos (z - π / 2 * μ - π / 4) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * hankelCoeff μ (2 * n) / z ^ (2 * n) +
          nemesRemainder (2 * N) z μ) -
      sin (z - π / 2 * μ - π / 4) *
        (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * hankelCoeff μ (2 * n + 1) / z ^ (2 * n + 1) -
          nemesRemainder (2 * M + 1) z μ)) : ℝ) : ℂ) := fun {μ} hμB ↦ by
    dsimp [RHS]; rw [hremC_real (hμB.trans hB_N), hremC_real (hμB.trans hB_M),
      show (z : ℂ) - (π : ℂ) / 2 * (μ : ℂ) - (π : ℂ) / 4 =
        ((z - π / 2 * μ - π / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [hankelCoeffC_ofReal]; push_cast; rfl
  have heq_ν := hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hS_conn
    (by simp [S]; linarith : (0 : ℂ) ∈ S)
    (frequently_ofReal_nhdsNE (by norm_num : (0 : ℝ) < 1 / 2) fun μ hμ ↦ by
      have hμ_abs : |μ| < 1 / 2 := by rw [abs_of_pos hμ.1]; linarith [hμ.2]
      dsimp [LHS]; rw [← ofReal_besselJ_of_pos μ hz, hRHS_real (hμ_abs.trans_le hB_half)]
      exact congrArg Complex.ofReal
        (besselJ_eq_hankelCoeff_nemesRemainder_of_abs_lt_half hz hμ_abs))
    (by change |((ν : ℂ).re)| < B; rw [Complex.ofReal_re]; exact lt_min hN hM)
  dsimp [LHS] at heq_ν
  rw [← ofReal_besselJ_of_pos ν hz, hRHS_real (lt_min hN hM)] at heq_ν
  exact Complex.ofReal_injective heq_ν

/-- **Nemes's explicit large-argument Hankel asymptotic expansion**: for $z > 0$,
$|\nu| < 2N - 1/2$, $|\nu| < 2M + 1/2$, and $\cos(\pi\nu) \ne 0$, $J_\nu(z)$ equals the truncated
Hankel trigonometric series with coefficients `PaperLib.Real.nemesCoeff` and explicit remainders
`PaperLib.Real.nemesRemainder`. -/
theorem besselJ_eq_nemes_expansion {N M : ℕ} {z ν : ℝ} (hz : 0 < z)
    (hN : |ν| < 2 * (N : ℝ) - 1 / 2) (hM : |ν| < 2 * (M : ℝ) + 1 / 2)
    (hcos : Real.cos (Real.pi * ν) ≠ 0) :
    Real.besselJ ν z = Real.sqrt (2 / (Real.pi * z)) *
      (Real.cos (z - Real.pi / 2 * ν - Real.pi / 4) *
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * nemesCoeff (2 * n) ν / z ^ (2 * n) +
          nemesRemainder (2 * N) z ν) -
      Real.sin (z - Real.pi / 2 * ν - Real.pi / 4) *
        (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * nemesCoeff (2 * n + 1) ν / z ^ (2 * n + 1) -
          nemesRemainder (2 * M + 1) z ν)) := by
  simp_rw [nemesCoeff_eq_hankelCoeff hcos]
  exact besselJ_eq_hankelCoeff_nemesRemainder hz hN hM

/-! ### 2. Olenko's bound at order `ν = 1` -/

private lemma sum_even_le_hasSum_alt {d : ℕ → ℝ} {S : ℝ}
    (hs : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * d n) S) (hstep : ∀ m : ℕ, d (m + 1) ≤ d m) :
    d 0 - d 1 ≤ S := by
  let s2 : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (2 * k), (-1 : ℝ) ^ n * d n
  have hmono : ∀ m : ℕ, s2 1 ≤ s2 (1 + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : s2 (1 + (m + 1)) = s2 (1 + m) + (d (2 * (1 + m)) - d (2 * (1 + m) + 1)) := by
        dsimp [s2]; rw [show 2 * (1 + (m + 1)) = 2 * (1 + m) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]; ring
      linarith [hstep (2 * (1 + m))]
  have h2 : StrictMono (fun m : ℕ ↦ 2 * (1 + m)) := fun _ _ hij ↦ by dsimp; omega
  have hlo := ge_of_tendsto (hs.tendsto_sum_nat.comp h2.tendsto_atTop) (Eventually.of_forall hmono)
  dsimp [s2] at hlo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    neg_one_mul] at hlo
  linarith

private lemma hasSum_alt_le_sum_odd {d : ℕ → ℝ} {S : ℝ}
    (hs : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * d n) S) (hstep : ∀ m : ℕ, d (m + 1) ≤ d m) :
    S ≤ d 0 - d 1 + d 2 := by
  let s3 : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ n * d n
  have hanti : ∀ m : ℕ, s3 (1 + m) ≤ s3 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : s3 (1 + (m + 1)) = s3 (1 + m) - (d (2 * (1 + m) + 1) - d (2 * (1 + m) + 2)) := by
        dsimp [s3]; rw [show 2 * (1 + (m + 1)) + 1 = (2 * (1 + m) + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ,
          show 2 * (1 + m) + 1 + 1 = 2 * (1 + m + 1) by omega,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul,
          pow_mul, neg_one_sq, one_pow, one_mul]; ring
      linarith [hstep (2 * (1 + m) + 1)]
  have h2 : StrictMono (fun m : ℕ ↦ 2 * (1 + m) + 1) := fun _ _ hij ↦ by dsimp; omega
  have hhi := le_of_tendsto (hs.tendsto_sum_nat.comp h2.tendsto_atTop) (Eventually.of_forall hanti)
  dsimp [s3] at hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hhi
  norm_num at hhi
  linarith

private lemma abs_nemesRemainder_le_abs_hankelCoeff_div {z ν : ℝ} (hz : 0 < z)
    (hcos : cos (π * ν) ≠ 0) {K : ℕ} (hK : |ν| < (K : ℝ) + 1 / 2) :
    |nemesRemainder K z ν| ≤ |hankelCoeff ν K| / z ^ K := by
  rw [nemesRemainder_def]
  have hint_pos : 0 ≤ ∫ t in Ioi (0 : ℝ),
      t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (div_nonneg (by positivity) (by positivity)) (besselK_pos ν ht).le
  have hint_le : ∫ t in Ioi (0 : ℝ),
      t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t ≤
      ∫ t in Ioi (0 : ℝ), exp (-t) * besselK ν t * t ^ (((K : ℝ) + 1 / 2) - 1) :=
    setIntegral_mono_on (integrableOn_nemesRem_integrand hK)
      (integrableOn_exp_neg_mul_besselK_mul_rpow hK) measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [div_mul_eq_mul_div]
        exact (div_le_self (mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
          (besselK_pos ν ht).le) (by linarith [sq_nonneg (t / z)])).trans_eq
          (by rw [show (K : ℝ) + 1 / 2 - 1 = (K : ℝ) - 1 / 2 by ring]; ring)
  have hmom := congrArg abs (nemes_moment_eq_hankelCoeff hcos hK)
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos pi_pos,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (mul_nonneg (exp_pos _).le (besselK_pos ν ht).le) (rpow_nonneg ht.le _)),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hmom
  have hden_pos : 0 < z ^ K * π := mul_pos (pow_pos hz K) pi_pos
  rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sqrt_nonneg _), abs_of_pos hden_pos, abs_of_nonneg hint_pos]
  calc sqrt (2 / π) * |cos (π * ν)| / (z ^ K * π) *
          ∫ t in Ioi (0 : ℝ), t ^ ((K : ℝ) - 1 / 2) * exp (-t) / (1 + (t / z) ^ 2) * besselK ν t
      ≤ sqrt (2 / π) * |cos (π * ν)| / (z ^ K * π) *
          ∫ t in Ioi (0 : ℝ), exp (-t) * besselK ν t * t ^ (((K : ℝ) + 1 / 2) - 1) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (sqrt (2 / π) * |cos (π * ν)| / π *
          ∫ t in Ioi (0 : ℝ), exp (-t) * besselK ν t * t ^ (((K : ℝ) + 1 / 2) - 1)) / z ^ K := by
        ring
    _ = |hankelCoeff ν K| / z ^ K := by rw [hmom]

/-- Weighted Bessel supremum bound at order $\nu = 1$: $c_1 \le \mathrm{olenkoBound}(1)$. -/
theorem besselJWeightedSup_one_le_olenkoBound_one :
    besselJWeightedSup 1 ≤ olenkoBound 1 := by
  refine le_trans ?_ (one_lt_olenkoBound one_pos).le
  rw [besselJWeightedSup_def]
  refine csSup_le (Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · rcases le_or_gt x 2 with hx2 | hx2
    · set u : ℝ := x / 2; have hu0 : 0 < u := half_pos hx0
      have hu1 : u ≤ 1 := by dsimp [u]; linarith
      let d : ℕ → ℝ := fun j ↦ u ^ (2 * j + 1) / (j ! * (j + 1)!)
      have hs : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * d j) (besselJ 1 x) := by
        simpa only [Nat.cast_one] using
          (hasSum_besselJ_natCast 1 x).congr_fun fun j ↦ by dsimp [d, u]; rw [mul_div_assoc]
      have hstep_d : ∀ m : ℕ, d (m + 1) ≤ d m := fun m ↦ by
        dsimp [d]
        have hu2 : u ^ (2 * (m + 1) + 1) ≤ u ^ (2 * m + 1) :=
          pow_le_pow_of_le_one hu0.le hu1 (by omega)
        have hfac : ((m ! * (m + 1)! : ℕ) : ℝ) ≤ (((m + 1)! * (m + 2)! : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.factorial_le (by omega))
        simpa only [Nat.cast_mul] using div_le_div₀ (by positivity) hu2 (by positivity) hfac
      have hJ_nonneg : 0 ≤ besselJ 1 x := by
        have hlo := sum_even_le_hasSum_alt hs hstep_d
        have h0 : 0 ≤ d 0 - d 1 := by dsimp [d]; norm_num [Nat.factorial]; nlinarith [sq_nonneg u]
        linarith
      have hJ_hi : besselJ 1 x ≤ u * (1 - 5 / 12 * u ^ 2) := by
        have hhi := hasSum_alt_le_sum_odd hs hstep_d
        have hu5 : u ^ 5 ≤ u ^ 3 :=
          (mul_le_mul_of_nonneg_left (by nlinarith : u ^ 2 ≤ 1) (by positivity : 0 ≤ u ^ 3)
            ).trans_eq (mul_one _) |> fun _ ↦ by linarith [show u ^ 5 = u ^ 3 * u ^ 2 by ring]
        have h3 : d 0 - d 1 + d 2 ≤ u * (1 - 5 / 12 * u ^ 2) := by
          dsimp [d]; norm_num [Nat.factorial]; linarith
        exact hhi.trans h3
      rw [abs_of_nonneg hJ_nonneg]
      have hsq : (sqrt x * besselJ 1 x) ^ 2 ≤ 1 := by
        have hprod_le := mul_le_mul_of_nonneg_left hJ_hi (sqrt_nonneg x)
        calc (sqrt x * besselJ 1 x) ^ 2
            ≤ (sqrt x * (u * (1 - 5 / 12 * u ^ 2))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hprod_le 2
          _ = 2 * u ^ 3 * (1 - 5 / 12 * u ^ 2) ^ 2 := by
              rw [mul_pow, sq_sqrt hx0.le, show x = 2 * u by dsimp [u]; ring]; ring
          _ ≤ 2 * u ^ 2 * (1 - 5 / 12 * u ^ 2) ^ 2 := by
              have hu32 : u ^ 3 ≤ u ^ 2 := (mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)).trans_eq
                (mul_one _) |> fun _ ↦ by linarith [show u ^ 3 = u ^ 2 * u by ring]
              nlinarith [sq_nonneg (1 - 5 / 12 * u ^ 2)]
          _ ≤ 1 := by
              set s : ℝ := u ^ 2
              have hid : 1 - 2 * s * (1 - 5 / 12 * s) ^ 2 =
                  (1 - s) ^ 2 + s ^ 2 * (48 / 72 - 25 / 72 * s) := by ring
              nlinarith [sq_nonneg (1 - s), sq_nonneg s, show 0 ≤ s from sq_nonneg u,
                show s ≤ 1 by dsimp [s]; nlinarith]
      nlinarith [sqrt_nonneg x]
    · have hcos1 : cos (π * 1) ≠ 0 := by rw [mul_one, cos_pi]; norm_num
      have hexp := besselJ_eq_hankelCoeff_nemesRemainder (N := 1) (M := 1) (z := x) (ν := 1) hx0
        (by norm_num) (by norm_num)
      simp only [Finset.sum_range_one, pow_zero, one_mul, div_one, pow_one, mul_zero, zero_add,
        hankelCoeff_zero, hankelCoeff_one, show (4 * (1 : ℝ) ^ 2 - 1) / 8 = 3 / 8 by norm_num]
        at hexp
      have hR2 : |nemesRemainder 2 x 1| ≤ 15 / 512 :=
        (abs_nemesRemainder_le_abs_hankelCoeff_div hx0 hcos1 (by norm_num)).trans (by
          have ha2 : |hankelCoeff 1 2| = 15 / 128 := by
            simp only [hankelCoeff_succ, hankelCoeff_zero]; norm_num
          rw [ha2, div_le_iff₀ (by positivity)]; nlinarith)
      have hR3 : |nemesRemainder 3 x 1| ≤ 105 / 8192 :=
        (abs_nemesRemainder_le_abs_hankelCoeff_div hx0 hcos1 (by norm_num)).trans (by
          have ha3 : |hankelCoeff 1 3| = 105 / 1024 := by
            simp only [hankelCoeff_succ, hankelCoeff_zero]; norm_num
          have hx3 : (8 : ℝ) ≤ x ^ 3 := (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le
            (pow_le_pow_left₀ zero_le_two hx2.le 3)
          rw [ha3, div_le_iff₀ (by positivity)]; linarith)
      rw [hexp, abs_mul, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc, ← sqrt_mul hx0.le,
        show x * (2 / (π * x)) = 2 / π by field_simp [hx0.ne']]
      set θ : ℝ := x - π / 2 * 1 - π / 4
      have h38x : (3 / 8 : ℝ) / x ≤ 3 / 16 := by rw [div_le_iff₀ hx0]; linarith
      have htrig_bd : |cos θ * (1 + nemesRemainder 2 x 1) -
          sin θ * (3 / 8 / x - nemesRemainder 3 x 1)| ≤ 10073 / 8192 := by
        have h1 : |cos θ * (1 + nemesRemainder 2 x 1)| ≤ 1 + |nemesRemainder 2 x 1| := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)).trans
            ((abs_add_le _ _).trans (by simp))
        have h2 : |sin θ * (3 / 8 / x - nemesRemainder 3 x 1)| ≤
            3 / 8 / x + |nemesRemainder 3 x 1| := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans
            ((abs_sub _ _).trans (by rw [abs_of_pos (by positivity : (0 : ℝ) < 3 / 8 / x)]))
        linarith [abs_sub (cos θ * (1 + nemesRemainder 2 x 1))
          (sin θ * (3 / 8 / x - nemesRemainder 3 x 1))]
      have hsq_lt : (sqrt (2 / π) * (10073 / 8192)) ^ 2 < 1 := by
        rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
        linarith [pi_gt_d2, show (2 : ℝ) * (10073 / 8192) ^ 2 < 3.14 by norm_num]
      calc sqrt (2 / π) * |cos θ * (1 + nemesRemainder 2 x 1) -
              sin θ * (3 / 8 / x - nemesRemainder 3 x 1)|
          ≤ sqrt (2 / π) * (10073 / 8192) := mul_le_mul_of_nonneg_left htrig_bd (sqrt_nonneg _)
        _ ≤ 1 := by nlinarith [sqrt_nonneg (2 / π)]

end PaperLib.Real

end
