module

public import PaperLib.Analysis.Approximation.LegendreProjection

import PaperLib.Analysis.MvPolynomial.GegenbauerBounds
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein
import PaperLib.Analysis.OrthogonalPolynomials.LegendreMehler
import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Szegő Asymptotics and Weighted Derivative Bounds for Legendre Polynomials

Establishes the Szegő–Darboux–Laplace interior asymptotic formula for classical Legendre polynomials
`Polynomial.legendre k` on `[θ₀, π - θ₀]` with explicit `O(k ^ (-3 / 2))` remainder via Mehler's
first integral representation, Fresnel tail integrals, and twofold integration by parts; deduces the
corresponding `O((k + 1)⁻¹)` asymptotic formula for `Polynomial.shiftedLegendreOrthonormal`; and
proves weighted `L∞` iterated-derivative bounds for `Polynomial.legendre` on `[-1, 1]` and
`Polynomial.shiftedLegendreOrthonormal` on `[0, 1]` via Chow–Gatteschi–Wong / Bernstein bounds
and Gegenbauer derivative shifts.

## Main declarations

* `Polynomial.legendre_cos_asymptotic`: Szegő interior asymptotic formula on `[θ₀, π - θ₀]`.
* `Polynomial.shiftedLegendreOrthonormal_asymptotic`: interior asymptotic corollary on `[δ, 1 - δ]`.
* `Polynomial.one_sub_sq_rpow_mul_abs_iterate_derivative_legendre_le`: weighted `L∞` bound on
  iterated derivatives of `Polynomial.legendre` on `[-1, 1]`.
* `Polynomial.q_mul_one_sub_rpow_mul_abs_iterate_derivative_shiftedLegendreOrthonormal_le`:
  weighted `L∞` bound on `iteratedDeriv ℓ (shiftedLegendreOrthonormal k)` on `[0, 1]`.
* `Polynomial.legendre_cos_asymptotic_witness_pi_div_two`,
  `Polynomial.shiftedLegendreOrthonormal_asymptotic_witness`,
  `Polynomial.derivative_legendre_bound_witness`: concrete non-vacuity witnesses.
* References: JungHo Lee, Edward H. Kennedy, *Minimax Rates for Learning Smooth Populations of
  Parameters*, arXiv:2610.04135 (2026) (CC BY 4.0). -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Nat Real Topology

namespace Polynomial

/-! ### Section 1: Parametric Integral Differentiation and Mehler Kernel Regularity -/

section MehlerKernel
private lemma hasDerivAt_integral_zero_one {g g' : ℝ → ℝ → ℝ} {u₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 u₀) (hg_cont : ∀ u ∈ s, ContinuousOn (g u) (Set.Icc (0 : ℝ) 1))
    (hg'_cont : ContinuousOn (g' u₀) (Set.Icc (0 : ℝ) 1))
    (hbd : ∃ M : ℝ, ∀ u ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' u t| ≤ M)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ s, HasDerivAt (fun x ↦ g x t) (g' u t) u) :
    HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..1, g u t) (∫ t in (0 : ℝ)..1, g' u₀ t) u₀ := by
  obtain ⟨M, hM⟩ := hbd; let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hs
    (Filter.eventually_of_mem hs fun u hu ↦
      ((hg_cont u hu).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hg_cont u₀ (mem_of_mem_nhds hs)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((hg'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht u hu ↦ by
      simpa [Real.norm_eq_abs] using hM u hu t (Set.Ioc_subset_Icc_self ht))
    (integrableOn_const measure_Ioc_lt_top.ne)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht u hu ↦
      hdiff t (Set.Ioc_subset_Icc_self ht) u hu)).2
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hres

private lemma abs_integral_zero_one_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M) :
    |∫ s in (0 : ℝ)..1, f s| ≤ M :=
  (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one
      ((hf.abs).intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hM).trans_eq
      (by simp)

private lemma abs_pow_mul_div_sin_le {θ s f : ℝ} (hsin : 0 < Real.sin θ) (k : ℕ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hf : |f| ≤ 1) : |(s ^ k * f) / Real.sin θ| ≤ 1 / Real.sin θ := by
  rw [abs_div, abs_of_pos hsin, abs_mul, abs_pow, abs_of_nonneg hs.1]
  exact div_le_div_of_nonneg_right ((mul_le_mul (pow_le_one₀ hs.1 hs.2) hf
    (abs_nonneg _) zero_le_one).trans_eq (mul_one _)) hsin.le

private def mehlerPhi (θ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.sin (θ - s * u) / Real.sin θ

private def mehlerPhi1 (θ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (-s * Real.cos (θ - s * u)) / Real.sin θ

private def mehlerPhi2 (θ u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (-s ^ 2 * Real.sin (θ - s * u)) / Real.sin θ

private def mehlerPhi3 (θ u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (s ^ 3 * Real.cos (θ - s * u)) / Real.sin θ

private lemma mehlerPhi_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) : mehlerPhi θ 0 = 1 := by
  simp [mehlerPhi, div_self hsin]

private lemma mehlerPhi_mul_eq (θ u : ℝ) (hsin : Real.sin θ ≠ 0) :
    u * Real.sin θ * mehlerPhi θ u = Real.cos (θ - u) - Real.cos θ := by
  rw [mehlerPhi, ← intervalIntegral.integral_const_mul]
  have hcon : ∫ s in (0 : ℝ)..1, u * Real.sin θ * (Real.sin (θ - s * u) / Real.sin θ) =
      ∫ s in (0 : ℝ)..1, u * Real.sin (θ - s * u) :=
    intervalIntegral.integral_congr fun s _ ↦ by field_simp [hsin]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.cos (θ - t * u)) (u * Real.sin (θ - s * u)) s := fun s _ ↦
    ((((hasDerivAt_id' s).mul_const u).const_sub θ).cos).congr_deriv (by ring)
  rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ u * Real.sin (θ - s * u)).intervalIntegrable 0 1)]; simp

private lemma abs_mehlerPhi_sub_le {θ : ℝ} (hsin : 0 < Real.sin θ) (u v : ℝ) :
    |mehlerPhi θ u - mehlerPhi θ v| ≤ |u - v| / Real.sin θ := by
  have hc (x : ℝ) : IntervalIntegrable (fun s : ℝ ↦ Real.sin (θ - s * x) / Real.sin θ)
      volume 0 1 := (by fun_prop : Continuous fun s : ℝ ↦ _).intervalIntegrable 0 1
  rw [mehlerPhi, mehlerPhi, ← intervalIntegral.integral_sub (hc u) (hc v)]
  refine abs_integral_zero_one_le (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn
    fun s hs ↦ ?_
  rw [← sub_div, abs_div, abs_of_pos hsin, Real.sin_sub_sin, abs_mul, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num]
  refine div_le_div_of_nonneg_right ?_ hsin.le
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_abs (x := (θ - s * u - (θ - s * v)) / 2)) zero_le_two)
    (Real.abs_cos_le_one ((θ - s * u + (θ - s * v)) / 2)) (abs_nonneg _) (by positivity)
  have h2 : 2 * |(θ - s * u - (θ - s * v)) / 2| * 1 = s * |u - v| := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      show θ - s * u - (θ - s * v) = s * (v - u) by ring, abs_mul, abs_of_nonneg hs.1,
      abs_sub_comm]; ring
  exact (h1.trans_eq h2).trans (mul_le_of_le_one_left (abs_nonneg _) hs.2)

private lemma one_div_pi_le_mehlerPhi {θ u : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hu0 : 0 ≤ u) (huθ : u ≤ θ) : 1 / Real.pi ≤ mehlerPhi θ u := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθpi.trans_lt (half_lt_self Real.pi_pos))
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [mehlerPhi_zero hsin_pos.ne']
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) Real.pi_pos.le
  · have hcos : Real.cos (θ - u) - Real.cos θ = 2 * Real.sin (θ - u / 2) * Real.sin (u / 2) := by
      rw [Real.cos_sub_cos, show (θ - u + θ) / 2 = θ - u / 2 by ring,
        show (θ - u - θ) / 2 = -(u / 2) by ring, Real.sin_neg]; ring
    have hs1 : u / Real.pi ≤ Real.sin (u / 2) :=
      (show u / Real.pi = 2 / Real.pi * (u / 2) by ring).symm ▸
        Real.mul_le_sin (by linarith) (by linarith)
    have hs2 : Real.sin (θ / 2) ≤ Real.sin (θ - u / 2) := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
    have hsin_half : Real.sin θ / 2 ≤ Real.sin (θ / 2) := by
      have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
      have hsn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      nlinarith [Real.cos_le_one (θ / 2)]
    have hprod : (u * Real.sin θ) * (1 / Real.pi) ≤ 2 * Real.sin (θ - u / 2) * Real.sin (u / 2) :=
      (show (u * Real.sin θ) * (1 / Real.pi) = 2 * (Real.sin θ / 2) * (u / Real.pi) by ring) ▸
        mul_le_mul (mul_le_mul_of_nonneg_left (hsin_half.trans hs2) zero_le_two) hs1
          (div_nonneg hu_pos.le Real.pi_pos.le) (mul_nonneg zero_le_two
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))
    rw [← hcos, ← mehlerPhi_mul_eq θ u hsin_pos.ne'] at hprod
    exact le_of_mul_le_mul_left hprod (mul_pos hu_pos hsin_pos)

private lemma one_div_two_pi_lt_mehlerPhi {θ u : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hu : u ∈ Set.Ioo (-(Real.sin θ / (4 * Real.pi))) (θ + Real.sin θ / (4 * Real.pi))) :
    1 / (2 * Real.pi) < mehlerPhi θ u := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθpi.trans_lt (half_lt_self Real.pi_pos))
  by_cases hu0 : u ≤ 0
  · have hdiff := abs_mehlerPhi_sub_le hsin_pos 0 u
    rw [mehlerPhi_zero hsin_pos.ne', zero_sub, abs_neg, abs_of_nonpos hu0] at hdiff
    have hlt : 1 - mehlerPhi θ u < 1 / (4 * Real.pi) := (le_abs_self _).trans_lt <|
      hdiff.trans_lt <| (div_lt_iff₀ hsin_pos).mpr (by
        linarith [hu.1, show 1 / (4 * Real.pi) * Real.sin θ = Real.sin θ / (4 * Real.pi) by ring])
    have h4 := div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 4)
      (by linarith [Real.two_le_pi] : 4 ≤ 4 * Real.pi)
    have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 4)
      (by linarith [Real.two_le_pi] : 4 ≤ 2 * Real.pi)
    linarith
  · push Not at hu0
    by_cases huθ : u ≤ θ
    · exact (div_lt_div_of_pos_left zero_lt_one Real.pi_pos (by linarith [Real.pi_pos])).trans_le
        (one_div_pi_le_mehlerPhi hθ0 hθpi hu0.le huθ)
    · push Not at huθ; have hdiff := abs_mehlerPhi_sub_le hsin_pos u θ
      rw [abs_of_pos (sub_pos.mpr huθ), abs_sub_comm] at hdiff
      have hlt : mehlerPhi θ θ - mehlerPhi θ u < 1 / (4 * Real.pi) := (le_abs_self _).trans_lt <|
        hdiff.trans_lt <| (div_lt_iff₀ hsin_pos).mpr (by
          linarith [hu.2, show 1 / (4 * Real.pi) * Real.sin θ = Real.sin θ / (4 * Real.pi) by ring])
      have hpi : 1 / (2 * Real.pi) + 1 / (4 * Real.pi) ≤ 1 / Real.pi := by
        rw [show 1 / (2 * Real.pi) + 1 / (4 * Real.pi) = (3 / 4 : ℝ) * (1 / Real.pi) by ring]
        linarith [div_pos one_pos Real.pi_pos]
      linarith [one_div_pi_le_mehlerPhi hθ0 hθpi hθ0.le le_rfl]

private lemma abs_mehlerPhi_deriv_le {θ : ℝ} (hsin : 0 < Real.sin θ) (u : ℝ) :
    |mehlerPhi1 θ u| ≤ 1 / Real.sin θ ∧ |mehlerPhi2 θ u| ≤ 1 / Real.sin θ ∧
      |mehlerPhi3 θ u| ≤ 1 / Real.sin θ :=
  ⟨abs_integral_zero_one_le (by fun_prop : Continuous fun s ↦ _).continuousOn fun s hs ↦ by
      rw [show (-s * Real.cos (θ - s * u)) / Real.sin θ =
          -((s ^ 1 * Real.cos (θ - s * u)) / Real.sin θ) by ring, abs_neg]
      exact abs_pow_mul_div_sin_le hsin 1 hs (Real.abs_cos_le_one _),
    abs_integral_zero_one_le (by fun_prop : Continuous fun s ↦ _).continuousOn fun s hs ↦ by
      rw [show (-s ^ 2 * Real.sin (θ - s * u)) / Real.sin θ =
          -((s ^ 2 * Real.sin (θ - s * u)) / Real.sin θ) by ring, abs_neg]
      exact abs_pow_mul_div_sin_le hsin 2 hs (Real.abs_sin_le_one _),
    abs_integral_zero_one_le (by fun_prop : Continuous fun s ↦ _).continuousOn fun s hs ↦
      abs_pow_mul_div_sin_le hsin 3 hs (Real.abs_cos_le_one _)⟩

private lemma hasDerivAt_mehlerPhi {θ : ℝ} (hsin : 0 < Real.sin θ) (u : ℝ) :
    HasDerivAt (mehlerPhi θ) (mehlerPhi1 θ u) u ∧ HasDerivAt (mehlerPhi1 θ) (mehlerPhi2 θ u) u ∧
      HasDerivAt (mehlerPhi2 θ) (mehlerPhi3 θ u) u :=
  ⟨hasDerivAt_integral_zero_one (g := fun x s ↦ Real.sin (θ - s * x) / Real.sin θ)
      (g' := fun x s ↦ (-s * Real.cos (θ - s * x)) / Real.sin θ) Filter.univ_mem
      (fun _ _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn)
      (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn ⟨1 / Real.sin θ, fun v _ s hs ↦ by
        rw [show (-s * Real.cos (θ - s * v)) / Real.sin θ =
            -((s ^ 1 * Real.cos (θ - s * v)) / Real.sin θ) by ring, abs_neg]
        exact abs_pow_mul_div_sin_le hsin 1 hs (Real.abs_cos_le_one _)⟩
      (fun s _ v _ ↦ (((((hasDerivAt_id' v).const_mul s).const_sub θ).sin).div_const
        _).congr_deriv (by ring)),
    hasDerivAt_integral_zero_one (g := fun x s ↦ (-s * Real.cos (θ - s * x)) / Real.sin θ)
      (g' := fun x s ↦ (-s ^ 2 * Real.sin (θ - s * x)) / Real.sin θ) Filter.univ_mem
      (fun _ _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn)
      (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn ⟨1 / Real.sin θ, fun v _ s hs ↦ by
        rw [show (-s ^ 2 * Real.sin (θ - s * v)) / Real.sin θ =
            -((s ^ 2 * Real.sin (θ - s * v)) / Real.sin θ) by ring, abs_neg]
        exact abs_pow_mul_div_sin_le hsin 2 hs (Real.abs_sin_le_one _)⟩
      (fun s _ v _ ↦ ((((((hasDerivAt_id' v).const_mul s).const_sub θ).cos).const_mul
        (-s)).div_const _).congr_deriv (by ring)),
    hasDerivAt_integral_zero_one (g := fun x s ↦ (-s ^ 2 * Real.sin (θ - s * x)) / Real.sin θ)
      (g' := fun x s ↦ (s ^ 3 * Real.cos (θ - s * x)) / Real.sin θ) Filter.univ_mem
      (fun _ _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn)
      (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn ⟨1 / Real.sin θ, fun _ _ s hs ↦
        abs_pow_mul_div_sin_le hsin 3 hs (Real.abs_cos_le_one _)⟩
      (fun s _ v _ ↦ ((((((hasDerivAt_id' v).const_mul s).const_sub θ).sin).const_mul
        (-s ^ 2)).div_const _).congr_deriv (by ring))⟩

private def mehlerPhiSafe (θ u : ℝ) : ℝ := max (1 / (2 * Real.pi)) (mehlerPhi θ u)

private def mehlerPsi (θ u : ℝ) : ℝ := (mehlerPhiSafe θ u) ^ (-(1 / 2 : ℝ))

private def mehlerPsi1 (θ u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (mehlerPhiSafe θ u) ^ (-(3 / 2 : ℝ)) * mehlerPhi1 θ u

private def mehlerPsi2 (θ u : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (mehlerPhiSafe θ u) ^ (-(5 / 2 : ℝ)) * (mehlerPhi1 θ u) ^ 2 -
    (1 / 2 : ℝ) * (mehlerPhiSafe θ u) ^ (-(3 / 2 : ℝ)) * mehlerPhi2 θ u

private def mehlerPsi3 (θ u : ℝ) : ℝ :=
  -(15 / 8 : ℝ) * (mehlerPhiSafe θ u) ^ (-(7 / 2 : ℝ)) * (mehlerPhi1 θ u) ^ 3 +
    (9 / 4 : ℝ) * (mehlerPhiSafe θ u) ^ (-(5 / 2 : ℝ)) * mehlerPhi1 θ u * mehlerPhi2 θ u -
    (1 / 2 : ℝ) * (mehlerPhiSafe θ u) ^ (-(3 / 2 : ℝ)) * mehlerPhi3 θ u

private lemma continuous_mehlerPsi_all (θ : ℝ) :
    Continuous (mehlerPsi θ) ∧ Continuous (mehlerPsi1 θ) ∧
      Continuous (mehlerPsi2 θ) ∧ Continuous (mehlerPsi3 θ) := by
  have hc0 : Continuous (mehlerPhi θ) := by
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..1, Real.sin (θ - s * u) / Real.sin θ; fun_prop
  have hc1 : Continuous (mehlerPhi1 θ) := by
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..1, (-s * Real.cos (θ - s * u)) / Real.sin θ
    fun_prop
  have hc2 : Continuous (mehlerPhi2 θ) := by
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..1, (-s ^ 2 * Real.sin (θ - s * u)) / Real.sin θ
    fun_prop
  have hc3 : Continuous (mehlerPhi3 θ) := by
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..1, (s ^ 3 * Real.cos (θ - s * u)) / Real.sin θ
    fun_prop
  have hφ : Continuous (mehlerPhiSafe θ) := continuous_const.max hc0
  have hne : ∀ u, mehlerPhiSafe θ u ≠ 0 := fun u ↦
    ((by positivity : (0 : ℝ) < 1 / (2 * Real.pi)).trans_le (le_max_left _ _)).ne'
  have hr (p : ℝ) : Continuous fun u ↦ (mehlerPhiSafe θ u) ^ p :=
    hφ.rpow continuous_const fun u ↦ Or.inl (hne u)
  exact ⟨hr _, (continuous_const.mul (hr _)).mul hc1,
    ((continuous_const.mul (hr _)).mul (hc1.pow 2)).sub ((continuous_const.mul (hr _)).mul hc2),
    (((continuous_const.mul (hr _)).mul (hc1.pow 3)).add
      (((continuous_const.mul (hr _)).mul hc1).mul hc2)).sub
      ((continuous_const.mul (hr _)).mul hc3)⟩

private lemma hasDerivAt_mehlerPsi {θ u : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hu : u ∈ Set.Ioo (-(Real.sin θ / (4 * Real.pi))) (θ + Real.sin θ / (4 * Real.pi))) :
    HasDerivAt (mehlerPsi θ) (mehlerPsi1 θ u) u ∧
      HasDerivAt (mehlerPsi1 θ) (mehlerPsi2 θ u) u ∧
      HasDerivAt (mehlerPsi2 θ) (mehlerPsi3 θ u) u := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθpi.trans_lt (half_lt_self Real.pi_pos))
  have hc0 : Continuous (mehlerPhi θ) := by
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..1, Real.sin (θ - s * u) / Real.sin θ; fun_prop
  have hev : mehlerPhiSafe θ =ᶠ[𝓝 u] mehlerPhi θ := Filter.eventually_of_mem
    ((isOpen_lt continuous_const hc0).mem_nhds (one_div_two_pi_lt_mehlerPhi hθ0 hθpi hu))
    fun x hx ↦ max_eq_right (hx : 1 / (2 * Real.pi) < mehlerPhi θ x).le
  have hpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))
    (one_div_two_pi_lt_mehlerPhi hθ0 hθpi hu).le
  have hd0 := hasDerivAt_mehlerPhi hsin u
  have hr (p : ℝ) : HasDerivAt (fun x ↦ (mehlerPhiSafe θ x) ^ p)
      (p * (mehlerPhiSafe θ u) ^ (p - 1) * mehlerPhi1 θ u) u :=
    (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (hev.eq_of_nhds ▸ hpos).ne')).comp u
      (hd0.1.congr_of_eventuallyEq hev))).congr_deriv (by ring)
  have hr1 := hr (-(1 / 2 : ℝ)); rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at hr1
  have hr3 := hr (-(3 / 2 : ℝ)); rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num] at hr3
  have hr5 := hr (-(5 / 2 : ℝ)); rw [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by norm_num] at hr5
  refine ⟨hr1,
    ((hr3.const_mul (-(1 / 2 : ℝ))).mul hd0.2.1).congr_deriv (by dsimp [mehlerPsi2]; ring),
    (((hr5.const_mul (3 / 4 : ℝ)).mul (hd0.2.1.fun_pow 2)).sub
      ((hr3.const_mul (1 / 2 : ℝ)).mul hd0.2.2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mehlerPsi3]; ring)⟩

private lemma mehlerPsi_bounds {θ u a S : ℝ} (hsin : 0 < Real.sin θ)
    (ha : 0 < a) (hax : a ≤ mehlerPhiSafe θ u) (hS : 1 / Real.sin θ ≤ S) :
    |mehlerPsi1 θ u| ≤ (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S ∧
      |mehlerPsi2 θ u| ≤
        (3 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * S ^ 2 + (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S ∧
      |mehlerPsi3 θ u| ≤ (15 / 8 : ℝ) * a ^ (-(7 / 2 : ℝ)) * S ^ 3 +
        (9 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * S ^ 2 + (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S := by
  obtain ⟨hb1, hb2, hb3⟩ := abs_mehlerPhi_deriv_le hsin u
  have h1 := hb1.trans hS; have h2 := hb2.trans hS; have h3 := hb3.trans hS
  have hS_nn : 0 ≤ S := (abs_nonneg _).trans h1; have hΦ_pos := ha.trans_le hax
  have hp3 := Real.rpow_le_rpow_of_nonpos ha hax (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have hp5 := Real.rpow_le_rpow_of_nonpos ha hax (by norm_num : -(5 / 2 : ℝ) ≤ 0)
  have hp7 := Real.rpow_le_rpow_of_nonpos ha hax (by norm_num : -(7 / 2 : ℝ) ≤ 0)
  have ha3 : |mehlerPhiSafe θ u ^ (-(3 / 2 : ℝ))| = mehlerPhiSafe θ u ^ (-(3 / 2 : ℝ)) :=
    abs_of_pos (Real.rpow_pos_of_pos hΦ_pos _)
  have ha5 : |mehlerPhiSafe θ u ^ (-(5 / 2 : ℝ))| = mehlerPhiSafe θ u ^ (-(5 / 2 : ℝ)) :=
    abs_of_pos (Real.rpow_pos_of_pos hΦ_pos _)
  have ha7 : |mehlerPhiSafe θ u ^ (-(7 / 2 : ℝ))| = mehlerPhiSafe θ u ^ (-(7 / 2 : ℝ)) :=
    abs_of_pos (Real.rpow_pos_of_pos hΦ_pos _)
  refine ⟨?_, ?_, ?_⟩
  · rw [mehlerPsi1, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ha3]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) h1 (abs_nonneg _) (by positivity)
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), ha5, abs_pow,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ha3]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hp5 (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) h2 (abs_nonneg _) (by positivity))
  · refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8), ha7, abs_pow,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4), ha5,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ha3]
    refine add_le_add (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hp7 (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by positivity) (by positivity)) ?_)
      (mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) h3 (abs_nonneg _) (by positivity))
    rw [sq, ← mul_assoc _ S S]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp5 (by norm_num)) h1
      (abs_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity)

private def mehlerRemKernel (θ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, mehlerPsi1 θ (s * u)

private def mehlerRemKernel1 (θ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s * mehlerPsi2 θ (s * u)

private def mehlerRemKernel2 (θ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ 2 * mehlerPsi3 θ (s * u)

private lemma mul_mehlerRemKernel_eq {θ u : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hu : u ∈ Set.Icc (0 : ℝ) θ) :
    u * mehlerRemKernel θ u = (mehlerPhi θ u) ^ (-(1 / 2 : ℝ)) - 1 := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθpi.trans_lt (half_lt_self Real.pi_pos))
  have hδ : 0 < Real.sin θ / (4 * Real.pi) := by positivity
  rw [mehlerRemKernel, ← intervalIntegral.integral_const_mul]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ mehlerPsi θ (t * u)) (u * mehlerPsi1 θ (s * u)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact ((hasDerivAt_mehlerPsi hθ0 hθpi ⟨by linarith [mul_nonneg hs.1 hu.1],
      by linarith [(mul_le_of_le_one_left hu.1 hs.2).trans hu.2]⟩).1.comp s
      (((hasDerivAt_id' s).mul_const u).congr_deriv (one_mul u))).congr_deriv (mul_comm _ _)
  have hc : IntervalIntegrable (fun s ↦ u * mehlerPsi1 θ (s * u)) volume 0 1 :=
    (continuous_const.mul ((continuous_mehlerPsi_all θ).2.1.comp
      (continuous_id.mul_const u))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc, one_mul, zero_mul]
  have hsafe_u : mehlerPhiSafe θ u = mehlerPhi θ u := max_eq_right
    ((div_le_div_of_nonneg_left zero_le_one Real.pi_pos (by linarith [Real.pi_pos])).trans
      (one_div_pi_le_mehlerPhi hθ0 hθpi hu.1 hu.2))
  have hsafe_0 : mehlerPhiSafe θ 0 = 1 := by
    rw [mehlerPhiSafe, mehlerPhi_zero hsin_pos.ne']
    exact max_eq_right (div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity))
  simp [mehlerPsi, hsafe_u, hsafe_0]

private lemma mehlerRemKernel_regularity {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (∀ u ∈ Set.Icc (0 : ℝ) θ,
      HasDerivAt (mehlerRemKernel θ) (mehlerRemKernel1 θ u) u ∧
        HasDerivAt (mehlerRemKernel1 θ) (mehlerRemKernel2 θ u) u) ∧
      Continuous (mehlerRemKernel θ) ∧ Continuous (mehlerRemKernel1 θ) ∧
        Continuous (mehlerRemKernel2 θ) := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθpi.trans_lt (half_lt_self Real.pi_pos))
  obtain ⟨_, hψ₁, hψ₂, hψ₃⟩ := continuous_mehlerPsi_all θ
  let δ : ℝ := Real.sin θ / (4 * Real.pi); have hδ : 0 < δ := by positivity
  let J : Set ℝ := Set.Ioo (-δ) (θ + δ)
  have hsu_mem : ∀ v ∈ J, ∀ s ∈ Set.Icc (0 : ℝ) 1, s * v ∈ J := fun v hv s hs ↦ by
    rcases le_total v 0 with hv0 | hv0
    · exact ⟨lt_of_lt_of_le hv.1 (by nlinarith [hs.2, hv0]),
        lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hs.1 hv0) (by linarith)⟩
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) (mul_nonneg hs.1 hv0),
        lt_of_le_of_lt (mul_le_of_le_one_left hv0 hs.2) hv.2⟩
  let a : ℝ := 1 / (2 * Real.pi); let S : ℝ := 1 / Real.sin θ
  let B2 : ℝ := (3 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * S ^ 2 + (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S
  let B3 : ℝ := (15 / 8 : ℝ) * a ^ (-(7 / 2 : ℝ)) * S ^ 3 +
    (9 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * S ^ 2 + (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S
  refine ⟨fun u hu ↦ ?_,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u s ↦ mehlerPsi1 θ (s * u)) (by change Continuous fun p : ℝ × ℝ ↦ _; fun_prop) 0 1,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u s ↦ s * mehlerPsi2 θ (s * u))
      (by change Continuous fun p : ℝ × ℝ ↦ _; fun_prop) 0 1,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u s ↦ s ^ 2 * mehlerPsi3 θ (s * u))
      (by change Continuous fun p : ℝ × ℝ ↦ _; fun_prop) 0 1⟩
  have hJ_nhds : J ∈ 𝓝 u := isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨hasDerivAt_integral_zero_one (g := fun v s ↦ mehlerPsi1 θ (s * v))
      (g' := fun v s ↦ s * mehlerPsi2 θ (s * v)) hJ_nhds
      (fun v _ ↦ (hψ₁.comp (continuous_id.mul_const v)).continuousOn)
      (continuous_id.mul (hψ₂.comp (continuous_id.mul_const u))).continuousOn
      ⟨B2, fun v _ s hs ↦ by
        rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans
          (mehlerPsi_bounds hsin_pos (by positivity) (le_max_left a _) le_rfl).2.1⟩
      (fun s hs v hv ↦ ((hasDerivAt_mehlerPsi hθ0 hθpi (hsu_mem v hv s hs)).2.1.comp v
        (((hasDerivAt_id' v).const_mul s).congr_deriv (mul_one s))).congr_deriv (mul_comm _ _)),
    hasDerivAt_integral_zero_one (g := fun v s ↦ s * mehlerPsi2 θ (s * v))
      (g' := fun v s ↦ s ^ 2 * mehlerPsi3 θ (s * v)) hJ_nhds
      (fun v _ ↦ (continuous_id.mul (hψ₂.comp (continuous_id.mul_const v))).continuousOn)
      ((continuous_id.pow 2).mul (hψ₃.comp (continuous_id.mul_const u))).continuousOn
      ⟨B3, fun v _ s hs ↦ by
        rw [abs_mul, abs_pow, abs_of_nonneg hs.1]; exact (mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ hs.1 hs.2)).trans
          (mehlerPsi_bounds hsin_pos (by positivity) (le_max_left a _) le_rfl).2.2⟩
      (fun s hs v hv ↦ (((hasDerivAt_mehlerPsi hθ0 hθpi (hsu_mem v hv s hs)).2.2.comp v
        (((hasDerivAt_id' v).const_mul s).congr_deriv (mul_one s))).const_mul s).congr_deriv
        (by ring))⟩

private lemma mehlerRemKernel_uniform_bounds {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀)
    (hθ₀_le : θ₀ ≤ Real.pi / 2) :
    ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ θ ∈ Set.Icc θ₀ (Real.pi / 2), ∀ u ∈ Set.Icc (0 : ℝ) θ,
        |mehlerRemKernel θ u| ≤ M₁ ∧ |mehlerRemKernel1 θ u| ≤ M₂ ∧
          |mehlerRemKernel2 θ u| ≤ M₃ := by
  have hsin₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (hθ₀_le.trans_lt (half_lt_self Real.pi_pos))
  let S₀ : ℝ := 1 / Real.sin θ₀; let a : ℝ := 1 / Real.pi
  let M₁ : ℝ := (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S₀
  let M₂ : ℝ := (3 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * S₀ ^ 2 + (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S₀
  let M₃ : ℝ := (15 / 8 : ℝ) * a ^ (-(7 / 2 : ℝ)) * S₀ ^ 3 +
    (9 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * S₀ ^ 2 + (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) * S₀
  refine ⟨M₁, M₂, M₃, by positivity, by positivity, by positivity, fun θ hθ u hu ↦ ?_⟩
  have hθ0 := lt_of_lt_of_le hθ₀_pos hθ.1
  have hsin_ge := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθ₀_le⟩
    ⟨by linarith [Real.pi_pos], hθ.2⟩ hθ.1
  have hsin_pos := lt_of_lt_of_le hsin₀ hsin_ge; have ha_pos : 0 < a := by positivity
  have hS := div_le_div_of_nonneg_left zero_le_one hsin₀ hsin_ge
  have hpos_su : ∀ s ∈ Set.Icc (0 : ℝ) 1, a ≤ mehlerPhiSafe θ (s * u) := fun s hs ↦
    (one_div_pi_le_mehlerPhi hθ0 hθ.2 (mul_nonneg hs.1 hu.1)
      ((mul_le_of_le_one_left hu.1 hs.2).trans hu.2)).trans (le_max_right _ _)
  obtain ⟨_, hψ₁, hψ₂, hψ₃⟩ := continuous_mehlerPsi_all θ
  refine ⟨abs_integral_zero_one_le (hψ₁.comp (continuous_id.mul_const u)).continuousOn
      fun s hs ↦ (mehlerPsi_bounds hsin_pos ha_pos (hpos_su s hs) hS).1,
    abs_integral_zero_one_le (continuous_id.mul (hψ₂.comp (continuous_id.mul_const u))).continuousOn
      (fun s hs ↦ by rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_of_le_one_left
        (abs_nonneg _) hs.2).trans (mehlerPsi_bounds hsin_pos ha_pos (hpos_su s hs) hS).2.1),
    abs_integral_zero_one_le ((continuous_id.pow 2).mul
      (hψ₃.comp (continuous_id.mul_const u))).continuousOn (fun s hs ↦ by
        rw [abs_mul, abs_pow, abs_of_nonneg hs.1]; exact (mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ hs.1 hs.2)).trans (mehlerPsi_bounds hsin_pos ha_pos (hpos_su s hs) hS).2.2)⟩

end MehlerKernel

/-! ### Section 2: Main Fresnel Integral, Remainder Integration by Parts, and Szegő Asymptotics -/

section SzegoLegendreAsymptotic

private lemma integral_cos_div_sqrt_eq {θ N : ℝ} (hθ0 : 0 < θ) (hsin : 0 < Real.sin θ)
    (hN : 0 < N) :
    (2 / (Real.pi * Real.sqrt (2 * Real.sin θ))) *
        ∫ u in (0 : ℝ)..θ, Real.cos (N * (θ - u)) / Real.sqrt u =
      Real.sqrt (2 / (Real.pi * N * Real.sin θ)) * Real.cos (N * θ - Real.pi / 4) -
        (4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ))) *
          (Real.cos (N * θ) * Real.fresnelCosTail (Real.sqrt (N * θ)) +
            Real.sin (N * θ) * Real.fresnelSinTail (Real.sqrt (N * θ))) := by
  let a : ℝ := Real.sqrt (N * θ); have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hN hθ0)
  have ha2 : a ^ 2 / N = θ := by
    dsimp only [a]; rw [Real.sq_sqrt (by positivity)]; field_simp [hN.ne']
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := a) (f := fun y ↦ y ^ 2 / N) (f' := fun y ↦ 2 * y / N)
    (g := fun u ↦ Real.cos (N * (θ - u)) / Real.sqrt u)
    (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 / N).continuousOn
    (fun y _ ↦ ((hasDerivAt_pow 2 y).div_const N).congr_deriv (by norm_num))
    (fun y hy ↦ by rw [min_eq_left ha.le] at hy; have := hy.1; positivity)
  rw [show (0 : ℝ) ^ 2 / N = 0 by simp, ha2] at hsub
  have hcon : ∫ y in (0 : ℝ)..a,
        ((fun u ↦ Real.cos (N * (θ - u)) / Real.sqrt u) ∘ fun y ↦ y ^ 2 / N) y * (2 * y / N) =
      (2 / Real.sqrt N) * ∫ y in (0 : ℝ)..a, Real.cos (N * θ - y ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ y ∂volume, y ≠ (0 : ℝ) by rw [ae_iff]; simp] with y _ hy
    rw [Set.uIoc_of_le ha.le] at hy; have hy_pos := hy.1; have hsN := Real.sqrt_pos.mpr hN
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy_pos.le,
      show N * (θ - y ^ 2 / N) = N * θ - y ^ 2 by field_simp [hN.ne']]
    have hsqrt_inv : Real.sqrt N / N = 1 / Real.sqrt N := by
      rw [eq_div_iff hsN.ne']; field_simp [hN.ne']; rw [Real.sq_sqrt hN.le]
    calc Real.cos (N * θ - y ^ 2) / (y / Real.sqrt N) * (2 * y / N)
        = (2 * (Real.sqrt N / N)) * Real.cos (N * θ - y ^ 2) := by
          field_simp [hy_pos.ne', hN.ne', hsN.ne']
      _ = (2 / Real.sqrt N) * Real.cos (N * θ - y ^ 2) := by rw [hsqrt_inv]; ring
  have hc_int : IntervalIntegrable (fun y ↦ Real.cos (N * θ) * Real.cos (y ^ 2)) volume 0 a :=
    (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 a
  have hs_int : IntervalIntegrable (fun y ↦ Real.sin (N * θ) * Real.sin (y ^ 2)) volume 0 a :=
    (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 a
  have hc_ev : ∫ y in (0 : ℝ)..a, Real.cos (y ^ 2) =
      Real.sqrt (Real.pi / 2) / 2 - Real.fresnelCosTail a := by
    rw [Real.intervalIntegral_cos_sq_eq, zero_mul, Real.fresnelC_zero, sub_zero,
      Real.fresnelCosTail_def]; ring
  have hs_ev : ∫ y in (0 : ℝ)..a, Real.sin (y ^ 2) =
      Real.sqrt (Real.pi / 2) / 2 - Real.fresnelSinTail a := by
    rw [Real.intervalIntegral_sin_sq_eq, zero_mul, Real.fresnelS_zero, sub_zero,
      Real.fresnelSinTail_def]; ring
  rw [← hsub, hcon, show (fun y ↦ Real.cos (N * θ - y ^ 2)) = fun y ↦ Real.cos (N * θ) *
      Real.cos (y ^ 2) + Real.sin (N * θ) * Real.sin (y ^ 2) by ext y; rw [Real.cos_sub],
    intervalIntegral.integral_add hc_int hs_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hc_ev, hs_ev]
  have hpref : (2 / (Real.pi * Real.sqrt (2 * Real.sin θ))) * (2 / Real.sqrt N) =
      4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ)) := by
    rw [div_mul_div_comm, mul_assoc Real.pi, show Real.sqrt (2 * Real.sin θ) * Real.sqrt N =
      Real.sqrt (2 * N * Real.sin θ) by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring]; ring
  have hcos_sum : Real.cos (N * θ) + Real.sin (N * θ) =
      Real.sqrt 2 * Real.cos (N * θ - Real.pi / 4) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination -(Real.cos (N * θ) + Real.sin (N * θ)) * (Real.mul_self_sqrt zero_le_two / 2)
  have hlead : (4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ))) * (Real.sqrt (Real.pi / 2) / 2) *
        (Real.cos (N * θ) + Real.sin (N * θ)) =
      Real.sqrt (2 / (Real.pi * N * Real.sin θ)) * Real.cos (N * θ - Real.pi / 4) := by
    rw [hcos_sum, ← mul_assoc]; congr 1
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ)) *
        (Real.sqrt (Real.pi / 2) / 2) * Real.sqrt 2),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 / (Real.pi * N * Real.sin θ)))]; congr 1
    simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * N * Real.sin θ),
      Real.sq_sqrt (by positivity : 0 ≤ 2 / (Real.pi * N * Real.sin θ))]
    field_simp [Real.pi_pos.ne', hN.ne', hsin.ne']; ring
  rw [← mul_assoc, hpref]; linear_combination hlead

private lemma abs_fresnel_tail_combo_le {a : ℝ} (ha : 0 < a) :
    |Real.cos (a ^ 2) * Real.fresnelCosTail a + Real.sin (a ^ 2) * Real.fresnelSinTail a| ≤
      1 / (2 * a ^ 3) := by
  let z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
  let w : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
  let e : ℂ := Complex.exp (-Complex.I * (a : ℂ) ^ 2)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [show -Complex.I * (a : ℂ) ^ 2 = ((-a ^ 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have he_eq : e = (Real.cos (a ^ 2) : ℂ) - Complex.I * (Real.sin (a ^ 2) : ℂ) := by
    dsimp only [e]; rw [show -Complex.I * (a : ℂ) ^ 2 = ((-a ^ 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hre_ez : (e * z).re =
      Real.cos (a ^ 2) * Real.fresnelCosTail a + Real.sin (a ^ 2) * Real.fresnelSinTail a := by
    rw [he_eq]; dsimp only [z]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hre_ew : (e * w).re = 0 := by
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hden : 2 * Complex.I * (a : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ha_ne
    have hew : e * w = Complex.I * ((1 / (2 * a) : ℝ) : ℂ) := mul_right_cancel₀ hden <| by
      calc e * w * (2 * Complex.I * (a : ℂ))
          = -(Complex.exp (-Complex.I * (a : ℂ) ^ 2) * Complex.exp (Complex.I * (a : ℂ) ^ 2)) := by
              dsimp only [e, w]; rw [mul_assoc, div_mul_cancel₀ _ hden]; ring
        _ = -1 := by rw [← Complex.exp_add,
            show -Complex.I * (a : ℂ) ^ 2 + Complex.I * (a : ℂ) ^ 2 = 0 by ring, Complex.exp_zero]
        _ = (Complex.I * Complex.I) * ((2 * (a : ℂ)) / (2 * (a : ℂ))) := by
            rw [Complex.I_mul_I, div_self (mul_ne_zero (by norm_num) ha_ne)]; ring
        _ = Complex.I * ((1 / (2 * a) : ℝ) : ℂ) * (2 * Complex.I * (a : ℂ)) := by push_cast; ring
    rw [hew]; simp
  rw [← sub_zero (Real.cos (a ^ 2) * _ + _), ← hre_ez, ← hre_ew, ← Complex.sub_re, ← mul_sub]
  exact (Complex.abs_re_le_norm _).trans ((by rw [norm_mul, he_norm, one_mul] :
    ‖e * (z - w)‖ = ‖z - w‖).trans_le (Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha))

private lemma abs_inv_sqrt_add_half_sub_inv_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    |(Real.sqrt ((k : ℝ) + 1 / 2))⁻¹ - (Real.sqrt (k : ℝ))⁻¹| ≤
      (1 / 4 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsk_pos := Real.sqrt_pos.mpr hk_pos
  have hsn_pos := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < k + 1 / 2)
  have hsk_lt := Real.sqrt_lt_sqrt hk_pos.le (by linarith : (k : ℝ) < k + 1 / 2)
  rw [abs_of_nonpos (sub_nonpos.mpr ((inv_le_inv₀ hsn_pos hsk_pos).mpr hsk_lt.le)), neg_sub]
  have hid : (Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((k : ℝ) + 1 / 2))⁻¹ =
      (1 / 2 : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2) *
        (Real.sqrt ((k : ℝ) + 1 / 2) + Real.sqrt (k : ℝ))) := by
    have hdiff_s : (Real.sqrt ((k : ℝ) + 1 / 2) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k : ℝ) + 1 / 2) + Real.sqrt (k : ℝ)) = 1 / 2 := by
      rw [show (Real.sqrt ((k : ℝ) + 1 / 2) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1 / 2) + Real.sqrt (k : ℝ)) =
          Real.sqrt ((k : ℝ) + 1 / 2) ^ 2 - Real.sqrt (k : ℝ) ^ 2 by ring,
        Real.sq_sqrt (by linarith), Real.sq_sqrt hk_pos.le]; ring
    rw [inv_sub_inv hsk_pos.ne' hsn_pos.ne', ← mul_div_mul_right _ _
      (by positivity : Real.sqrt ((k : ℝ) + 1 / 2) + Real.sqrt (k : ℝ) ≠ 0), hdiff_s]
  have hden : 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) *
      Real.sqrt ((k : ℝ) + 1 / 2) * (Real.sqrt ((k : ℝ) + 1 / 2) + Real.sqrt (k : ℝ)) :=
    (show 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) =
      (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) by
        rw [Real.mul_self_sqrt hk_pos.le]; ring) ▸ mul_le_mul
      (mul_le_mul_of_nonneg_left hsk_lt.le hsk_pos.le) (by linarith) (by positivity) (by positivity)
  rw [hid, show (k : ℝ) ^ (-(3 / 2 : ℝ)) = ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
      ← Real.rpow_neg hk_pos.le]; norm_num]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq (by ring)

private lemma integral_rpow_Icc_bounds {θ N : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hN : 1 ≤ N) (hshort : 1 / N < θ) :
    ∫ u in (1 / N)..θ, u ^ (-(3 / 2 : ℝ)) ≤ 2 * Real.sqrt N ∧
      ∫ u in (1 / N)..θ, u ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (Real.pi / 2) ∧
      ∫ u in (1 / N)..θ, u ^ (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) * (Real.pi / 2) ^ (3 / 2 : ℝ) := by
  have hN_pos : 0 < N := by positivity
  have h0_not : (0 : ℝ) ∉ Set.uIcc (1 / N) θ := fun h ↦ by
    rw [Set.uIcc_of_le hshort.le] at h; linarith [h.1, (by positivity : (0 : ℝ) < 1 / N)]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_rpow (Or.inr ⟨by norm_num, h0_not⟩),
      show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      show (1 / N) ^ (-(1 / 2 : ℝ)) = Real.sqrt N by rw [one_div, Real.inv_rpow hN_pos.le,
        Real.rpow_neg hN_pos.le, inv_inv, Real.sqrt_eq_rpow, one_div]]
    linarith [Real.rpow_nonneg hθ.1 (-(1 / 2 : ℝ))]
  · rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
      show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num]
    have hθ_le : θ ^ (1 / 2 : ℝ) ≤ Real.sqrt (Real.pi / 2) :=
      Real.sqrt_eq_rpow θ ▸ Real.sqrt_le_sqrt hθ.2
    linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / N) (1 / 2 : ℝ)]
  · rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
      show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by norm_num]
    linarith [Real.rpow_le_rpow hθ.1 hθ.2 (by norm_num : (0 : ℝ) ≤ 3 / 2),
      Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / N) (3 / 2 : ℝ)]

private lemma abs_integral_f2_mul_w_le {θ N M₁ M₂ M₃ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hN : 1 ≤ N) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hshort : 1 / N < θ)
    (hf₂_cont : ContinuousOn (fun u ↦ -(1 / (4 * u * Real.sqrt u)) * mehlerRemKernel θ u +
      (1 / Real.sqrt u) * mehlerRemKernel1 θ u + Real.sqrt u * mehlerRemKernel2 θ u)
      (Set.Icc (1 / N) θ))
    (hbd : ∀ u ∈ Set.Icc (0 : ℝ) θ,
      |mehlerRemKernel θ u| ≤ M₁ ∧ |mehlerRemKernel1 θ u| ≤ M₂ ∧ |mehlerRemKernel2 θ u| ≤ M₃) :
    |∫ u in (1 / N)..θ, (-(1 / (4 * u * Real.sqrt u)) * mehlerRemKernel θ u +
        (1 / Real.sqrt u) * mehlerRemKernel1 θ u + Real.sqrt u * mehlerRemKernel2 θ u) *
        (Real.cos (N * (θ - u)) / N)| / N ≤
      (M₁ / 2 + M₂ * (2 * Real.sqrt (Real.pi / 2)) +
        M₃ * (2 / 3 * (Real.pi / 2) ^ (3 / 2 : ℝ))) * N ^ (-(3 / 2 : ℝ)) := by
  have hN_pos : 0 < N := by positivity
  let c : ℝ := 1 / N; have hc_pos : 0 < c := by positivity
  let f₂ : ℝ → ℝ := fun u ↦ -(1 / (4 * u * Real.sqrt u)) * mehlerRemKernel θ u +
    (1 / Real.sqrt u) * mehlerRemKernel1 θ u + Real.sqrt u * mehlerRemKernel2 θ u
  let w : ℝ → ℝ := fun u ↦ Real.cos (N * (θ - u)) / N
  let maj : ℝ → ℝ := fun u ↦
    (M₁ / 4) * u ^ (-(3 / 2 : ℝ)) + M₂ * u ^ (-(1 / 2 : ℝ)) + M₃ * u ^ (1 / 2 : ℝ)
  have hu_sub : Set.uIcc c θ = Set.Icc c θ := Set.uIcc_of_le hshort.le
  have hbd_pt : ∀ u ∈ Set.Icc c θ, |f₂ u * w u| ≤ maj u / N := fun u hu ↦ by
    have hu_pos := hc_pos.trans_le hu.1; have hu_bd := hbd u ⟨hc_pos.le.trans hu.1, hu.2⟩
    have hf2_bd : |f₂ u| ≤ maj u := by
      dsimp only [f₂, maj]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * u * Real.sqrt u)),
          show u ^ (-(3 / 2 : ℝ)) = (u * Real.sqrt u)⁻¹ by rw [Real.sqrt_eq_rpow,
            ← Real.rpow_one_add' hu_pos.le (by norm_num), ← Real.rpow_neg hu_pos.le]; norm_num]
        exact (mul_le_mul_of_nonneg_left hu_bd.1 (by positivity)).trans_eq (by ring)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt u),
          show u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹ by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg hu_pos.le]]
        exact (mul_le_mul_of_nonneg_left hu_bd.2.1 (by positivity)).trans_eq (by ring)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg u), Real.sqrt_eq_rpow]
        exact (mul_le_mul_of_nonneg_left hu_bd.2.2 (by positivity)).trans_eq (by ring)
    have hw_bd : |w u| ≤ 1 / N := by
      dsimp only [w]; rw [abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hN_pos.le
    rw [abs_mul, div_eq_mul_inv, ← one_div]
    exact mul_le_mul hf2_bd hw_bd (abs_nonneg _) (by dsimp only [maj]; positivity)
  have i1 : IntervalIntegrable (fun u : ℝ ↦ (M₁ / 4) * u ^ (-(3 / 2 : ℝ))) volume c θ :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h ↦ by
      rw [hu_sub] at h; linarith [h.1])).const_mul _
  have i2 : IntervalIntegrable (fun u : ℝ ↦ M₂ * u ^ (-(1 / 2 : ℝ))) volume c θ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  have i3 : IntervalIntegrable (fun u : ℝ ↦ M₃ * u ^ (1 / 2 : ℝ)) volume c θ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 2)).const_mul _
  obtain ⟨hI1, hI2, hI3⟩ := integral_rpow_Icc_bounds hθ hN hshort
  have hmono : ∫ u in c..θ, |f₂ u * w u| ≤ (∫ u in c..θ, maj u) / N := by
    rw [← intervalIntegral.integral_div]
    have hw_c : ContinuousOn w (Set.Icc c θ) := (by dsimp [w]; fun_prop : Continuous w).continuousOn
    exact intervalIntegral.integral_mono_on hshort.le
      ((hf₂_cont.mul hw_c).abs.intervalIntegrable_of_Icc hshort.le)
      ((i1.add i2).add i3 |>.div_const N) hbd_pt
  have hN_neg2 : 1 / N ^ 2 ≤ N ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast N 2, one_div, ← Real.rpow_neg hN_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hN32 : Real.sqrt N / N ^ 2 = N ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 2, ← Real.rpow_sub hN_pos]; norm_num
  have htail_pos : 0 ≤ M₂ * (2 * Real.sqrt (Real.pi / 2)) +
      M₃ * ((2 / 3 : ℝ) * (Real.pi / 2) ^ (3 / 2 : ℝ)) := by positivity
  have hm_le : ∫ u in c..θ, maj u ≤ (M₁ / 4) * (2 * Real.sqrt N) +
      M₂ * (2 * Real.sqrt (Real.pi / 2)) + M₃ * ((2 / 3 : ℝ) * (Real.pi / 2) ^ (3 / 2 : ℝ)) := by
    dsimp only [maj]; rw [intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; gcongr
  calc |∫ u in c..θ, f₂ u * w u| / N
      ≤ (∫ u in c..θ, |f₂ u * w u|) / N := div_le_div_of_nonneg_right
        (intervalIntegral.abs_integral_le_integral_abs hshort.le) hN_pos.le
    _ ≤ (∫ u in c..θ, maj u) / N ^ 2 :=
        (div_le_div_of_nonneg_right hmono hN_pos.le).trans_eq (by ring)
    _ ≤ ((M₁ / 4) * (2 * Real.sqrt N) + M₂ * (2 * Real.sqrt (Real.pi / 2)) +
          M₃ * ((2 / 3 : ℝ) * (Real.pi / 2) ^ (3 / 2 : ℝ))) / N ^ 2 :=
        div_le_div_of_nonneg_right hm_le (by positivity)
    _ = (M₁ / 2) * (Real.sqrt N / N ^ 2) + (M₂ * (2 * Real.sqrt (Real.pi / 2)) +
          M₃ * ((2 / 3 : ℝ) * (Real.pi / 2) ^ (3 / 2 : ℝ))) * (1 / N ^ 2) := by ring
    _ ≤ (M₁ / 2) * N ^ (-(3 / 2 : ℝ)) + (M₂ * (2 * Real.sqrt (Real.pi / 2)) +
          M₃ * ((2 / 3 : ℝ) * (Real.pi / 2) ^ (3 / 2 : ℝ))) * N ^ (-(3 / 2 : ℝ)) := by
        rw [hN32]; gcongr
    _ = _ := by ring

private lemma abs_integral_sqrt_mul_remKernel_ibp_le {θ₀ θ N M₁ M₂ M₃ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ : θ ∈ Set.Icc θ₀ (Real.pi / 2)) (hN : 1 ≤ N)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hshort : 1 / N < θ)
    (hbd : ∀ u ∈ Set.Icc (0 : ℝ) θ,
      |mehlerRemKernel θ u| ≤ M₁ ∧ |mehlerRemKernel1 θ u| ≤ M₂ ∧ |mehlerRemKernel2 θ u| ≤ M₃) :
    |∫ u in (1 / N)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| ≤
      (M₁ + (M₁ / (2 * Real.sqrt θ₀) + Real.sqrt (Real.pi / 2) * M₂) + (M₁ / 2 + M₂) +
        (M₁ / 2 + M₂ * (2 * Real.sqrt (Real.pi / 2)) +
          M₃ * (2 / 3 * (Real.pi / 2) ^ (3 / 2 : ℝ)))) * N ^ (-(3 / 2 : ℝ)) := by
  have hθ0 := lt_of_lt_of_le hθ₀_pos hθ.1; have hN_pos : 0 < N := by positivity
  obtain ⟨hderiv_K, hcont_K0, hcont_K1, hcont_K2⟩ := mehlerRemKernel_regularity hθ0 hθ.2
  let c : ℝ := 1 / N; have hc_pos : 0 < c := by positivity
  have hc_lt : c < θ := hshort
  let f : ℝ → ℝ := fun u ↦ Real.sqrt u * mehlerRemKernel θ u
  let f₁ : ℝ → ℝ := fun u ↦
    (1 / (2 * Real.sqrt u)) * mehlerRemKernel θ u + Real.sqrt u * mehlerRemKernel1 θ u
  let f₂ : ℝ → ℝ := fun u ↦ -(1 / (4 * u * Real.sqrt u)) * mehlerRemKernel θ u +
    (1 / Real.sqrt u) * mehlerRemKernel1 θ u + Real.sqrt u * mehlerRemKernel2 θ u
  have hu_sub : Set.uIcc c θ = Set.Icc c θ := Set.uIcc_of_le hc_lt.le
  have hIcc_sub : Set.Icc c θ ⊆ Set.Icc (0 : ℝ) θ := fun u hu ↦ ⟨hc_pos.le.trans hu.1, hu.2⟩
  have hf_deriv : ∀ u ∈ Set.uIcc c θ, HasDerivAt f (f₁ u) u := fun u hu ↦ by
    rw [hu_sub] at hu
    exact (Real.hasDerivAt_sqrt (hc_pos.trans_le hu.1).ne').mul (hderiv_K u (hIcc_sub hu)).1
  have hf₁_deriv : ∀ u ∈ Set.uIcc c θ, HasDerivAt f₁ (f₂ u) u := fun u hu ↦ by
    rw [hu_sub] at hu; have hu_pos := hc_pos.trans_le hu.1; have hs_pos := Real.sqrt_pos.mpr hu_pos
    have hd_inv : HasDerivAt (fun t ↦ 1 / (2 * Real.sqrt t)) (-(1 / (4 * u * Real.sqrt u))) u := by
      refine ((hasDerivAt_const u (1 : ℝ)).div ((Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2)
        (mul_pos two_pos hs_pos).ne').congr_deriv ?_
      field_simp [hu_pos.ne', hs_pos.ne']
      rw [show Real.sqrt u ^ 2 = Real.sqrt u * Real.sqrt u by ring, Real.mul_self_sqrt hu_pos.le]
      ring
    refine ((hd_inv.mul (hderiv_K u (hIcc_sub hu)).1).add
      ((Real.hasDerivAt_sqrt hu_pos.ne').mul (hderiv_K u (hIcc_sub hu)).2)).congr_deriv ?_
    dsimp only [f₂]; field_simp [hu_pos.ne', hs_pos.ne']; ring
  have hf₁_cont : ContinuousOn f₁ (Set.Icc c θ) := fun u hu ↦
    (hf₁_deriv u (hu_sub.symm ▸ hu)).continuousAt.continuousWithinAt
  have hinv1 : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt u) (Set.Icc c θ) :=
    continuousOn_const.div continuousOn_id.sqrt fun u hu ↦
      (Real.sqrt_pos.mpr (hc_pos.trans_le hu.1)).ne'
  have hinv3 : ContinuousOn (fun u : ℝ ↦ -(1 / (4 * u * Real.sqrt u))) (Set.Icc c θ) :=
    ContinuousOn.neg <| continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_id.sqrt) fun u hu ↦
      mul_ne_zero (mul_ne_zero (by norm_num) (hc_pos.trans_le hu.1).ne')
        (Real.sqrt_pos.mpr (hc_pos.trans_le hu.1)).ne'
  have hf₂_cont : ContinuousOn f₂ (Set.Icc c θ) :=
    ((hinv3.mul hcont_K0.continuousOn).add (hinv1.mul hcont_K1.continuousOn)).add
      (continuousOn_id.sqrt.mul hcont_K2.continuousOn)
  let v : ℝ → ℝ := fun u ↦ -Real.sin (N * (θ - u)) / N
  let w : ℝ → ℝ := fun u ↦ Real.cos (N * (θ - u)) / N
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (v := v) hf_deriv
    (fun u _ ↦ (((((hasDerivAt_id' u).const_sub θ).const_mul N).sin).neg.div_const N).congr_deriv
      (by field_simp [hN_pos.ne'])) (hf₁_cont.intervalIntegrable_of_Icc hc_lt.le)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos (N * (θ - u))).intervalIntegrable c θ)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (v := w) hf₁_deriv
    (fun u _ ↦ (((((hasDerivAt_id' u).const_sub θ).const_mul N).cos).div_const N).congr_deriv
      (by field_simp [hN_pos.ne'])) (hf₂_cont.intervalIntegrable_of_Icc hc_lt.le)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.sin (N * (θ - u))).intervalIntegrable c θ)
  have hibp_comb : ∫ u in c..θ, f u * Real.cos (N * (θ - u)) =
      -f c * v c + (1 / N) * (f₁ θ * w θ - f₁ c * w c - ∫ u in c..θ, f₂ u * w u) := by
    have hvθ : v θ = 0 := by simp [v]
    have hcon : ∫ u in c..θ, f₁ u * v u =
        -(1 / N) * ∫ u in c..θ, f₁ u * Real.sin (N * (θ - u)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [v]; ring
    rw [hibp1, hvθ, mul_zero, zero_sub, hcon, hibp2]; ring
  have hN_neg2 : 1 / N ^ 2 ≤ N ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast N 2, one_div, ← Real.rpow_neg hN_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hN32 : Real.sqrt N / N ^ 2 = N ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 2, ← Real.rpow_sub hN_pos]; norm_num
  have hw_bd (x : ℝ) : |w x| ≤ 1 / N := by
    dsimp only [w]; rw [abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hN_pos.le
  have hf1θ_N2 : |f₁ θ * w θ| / N ≤
      (M₁ / (2 * Real.sqrt θ₀) + Real.sqrt (Real.pi / 2) * M₂) * N ^ (-(3 / 2 : ℝ)) := by
    have hθ_bd := hbd θ ⟨hθ0.le, le_rfl⟩
    have hf1θ : |f₁ θ| ≤ M₁ / (2 * Real.sqrt θ₀) + Real.sqrt (Real.pi / 2) * M₂ := by
      dsimp only [f₁]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt θ))]
        have hsqrt_le : 1 / (2 * Real.sqrt θ) ≤ 1 / (2 * Real.sqrt θ₀) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθ.1) zero_le_two)
        exact (mul_le_mul hsqrt_le hθ_bd.1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg θ)]
        exact mul_le_mul (Real.sqrt_le_sqrt hθ.2) hθ_bd.2.1 (abs_nonneg _) (by positivity)
    rw [abs_mul]
    exact ((div_le_div_of_nonneg_right (mul_le_mul hf1θ (hw_bd θ) (abs_nonneg _)
        (by positivity)) hN_pos.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hN_neg2 (by positivity))
  have hf1c_N2 : |f₁ c * w c| / N ≤ (M₁ / 2 + M₂) * N ^ (-(3 / 2 : ℝ)) := by
    have hc_bd := hbd c ⟨hc_pos.le, hc_lt.le⟩
    have hsc : Real.sqrt c = (Real.sqrt N)⁻¹ := by dsimp only [c]; rw [one_div, Real.sqrt_inv]
    have hf1c : |f₁ c| ≤ (M₁ / 2) * Real.sqrt N + M₂ / Real.sqrt N := by
      dsimp only [f₁]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt c)), hsc]
        exact (mul_le_mul_of_nonneg_left hc_bd.1 (by positivity)).trans_eq
          (by field_simp [(Real.sqrt_pos.mpr hN_pos).ne'])
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c), hsc]
        exact (mul_le_mul_of_nonneg_left hc_bd.2.1 (by positivity)).trans_eq (by ring)
    have hsN1 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN
    have hN52 : (Real.sqrt N)⁻¹ / N ^ 2 ≤ N ^ (-(3 / 2 : ℝ)) := by
      rw [← hN32]; exact div_le_div_of_nonneg_right ((inv_le_one_of_one_le₀ hsN1).trans hsN1)
        (by positivity)
    rw [abs_mul]
    have hstep1 : |f₁ c| * |w c| / N ≤ (M₁ / 2) * (Real.sqrt N / N ^ 2) +
        M₂ * ((Real.sqrt N)⁻¹ / N ^ 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul hf1c (hw_bd c) (abs_nonneg _) (by positivity))
        hN_pos.le).trans_eq (by ring)
    exact hstep1.trans ((add_le_add (mul_le_mul_of_nonneg_left hN32.le (by positivity))
      (mul_le_mul_of_nonneg_left hN52 hM₂)).trans_eq (by ring))
  have hf₂_int := abs_integral_f2_mul_w_le ⟨hθ0.le, hθ.2⟩ hN hM₁ hM₂ hM₃ hshort hf₂_cont hbd
  have hfc_vc : |-f c * v c| ≤ M₁ * N ^ (-(3 / 2 : ℝ)) := by
    have hvc : |v c| ≤ 1 / N := by
      dsimp only [v]; rw [abs_div, abs_neg, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hN_pos.le
    have hfc : |f c| ≤ M₁ * Real.sqrt c := by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c), mul_comm M₁]
      exact mul_le_mul_of_nonneg_left (hbd c ⟨hc_pos.le, hc_lt.le⟩).1 (Real.sqrt_nonneg c)
    have hsc_div : Real.sqrt c / N = N ^ (-(3 / 2 : ℝ)) := by
      dsimp only [c]; rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; norm_num
    rw [abs_mul, abs_neg]
    exact (mul_le_mul hfc hvc (abs_nonneg _) (by positivity)).trans_eq (by rw [← hsc_div]; ring)
  rw [hibp_comb]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1 / N), abs_of_pos (by positivity : 0 < 1 / N), one_div_mul_eq_div]
  have htri : |f₁ θ * w θ - f₁ c * w c - ∫ u in c..θ, f₂ u * w u| / N ≤
      |f₁ θ * w θ| / N + |f₁ c * w c| / N + |∫ u in c..θ, f₂ u * w u| / N := by
    have hsub1 : |f₁ θ * w θ - f₁ c * w c - ∫ u in c..θ, f₂ u * w u| ≤
        |f₁ θ * w θ| + |f₁ c * w c| + |∫ u in c..θ, f₂ u * w u| :=
      (abs_sub (f₁ θ * w θ - f₁ c * w c) _).trans
        (add_le_add (abs_sub (f₁ θ * w θ) (f₁ c * w c)) le_rfl)
    exact (div_le_div_of_nonneg_right hsub1 hN_pos.le).trans_eq (by ring)
  calc |-f c * v c| + |f₁ θ * w θ - f₁ c * w c - ∫ u in c..θ, f₂ u * w u| / N
      ≤ |-f c * v c| + (|f₁ θ * w θ| / N + |f₁ c * w c| / N + |∫ u in c..θ, f₂ u * w u| / N) :=
        add_le_add le_rfl htri
    _ ≤ _ := (add_le_add hfc_vc (add_le_add (add_le_add hf1θ_N2 hf1c_N2) hf₂_int)).trans_eq
        (by ring)

private lemma abs_integral_sqrt_mul_remKernel_le {θ₀ θ N M₁ M₂ M₃ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ : θ ∈ Set.Icc θ₀ (Real.pi / 2)) (hN : 1 ≤ N)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hbd : ∀ u ∈ Set.Icc (0 : ℝ) θ,
      |mehlerRemKernel θ u| ≤ M₁ ∧ |mehlerRemKernel1 θ u| ≤ M₂ ∧ |mehlerRemKernel2 θ u| ≤ M₃) :
    |∫ u in (0 : ℝ)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| ≤
      (3 * M₁ + M₂ + (M₁ / (2 * Real.sqrt θ₀) + Real.sqrt (Real.pi / 2) * M₂) +
        (M₁ / 2 + M₂ * (2 * Real.sqrt (Real.pi / 2)) +
          M₃ * (2 / 3 * (Real.pi / 2) ^ (3 / 2 : ℝ)))) * N ^ (-(3 / 2 : ℝ)) := by
  have hθ0 := lt_of_lt_of_le hθ₀_pos hθ.1; have hN_pos : 0 < N := by positivity
  obtain ⟨_, hcont_K0, _, _⟩ := mehlerRemKernel_regularity hθ0 hθ.2
  have hint_short (b : ℝ) (hb0 : 0 ≤ b) (hbθ : b ≤ θ) :
      |∫ u in (0 : ℝ)..b, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| ≤
        (2 / 3 : ℝ) * M₁ * b ^ (3 / 2 : ℝ) := by
    have hc : Continuous (fun u ↦ Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))) :=
      (continuous_id.sqrt.mul hcont_K0).mul (by fun_prop)
    calc _ ≤ ∫ u in (0 : ℝ)..b, |Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| :=
          intervalIntegral.abs_integral_le_integral_abs hb0
      _ ≤ ∫ u in (0 : ℝ)..b, M₁ * u ^ (1 / 2 : ℝ) := intervalIntegral.integral_mono_on hb0
          (hc.abs.intervalIntegrable 0 b) ((intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < 1 / 2)).const_mul M₁) fun u hu ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u), Real.sqrt_eq_rpow]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbd u ⟨hu.1, hu.2.trans hbθ⟩).1
            (Real.rpow_nonneg hu.1 _)) (Real.abs_cos_le_one _) (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hu.1 _) hM₁)).trans_eq (by ring)
      _ = (2 / 3 : ℝ) * M₁ * b ^ (3 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
            Real.zero_rpow (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0)]; norm_num; ring
  by_cases hshort : θ ≤ 1 / N
  · refine (hint_short θ hθ0.le le_rfl).trans ?_
    have hp : θ ^ (3 / 2 : ℝ) ≤ N ^ (-(3 / 2 : ℝ)) := (Real.rpow_le_rpow hθ0.le hshort
      (by norm_num)).trans_eq (by rw [one_div, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le])
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hp_nn : 0 ≤ (Real.pi / 2) ^ (3 / 2 : ℝ) := by positivity
    have hd_nn : 0 ≤ M₁ / (2 * Real.sqrt θ₀) := by positivity
    nlinarith [Real.sqrt_nonneg (Real.pi / 2), hp_nn, hd_nn]
  · push Not at hshort; have hc_pos : 0 < 1 / N := by positivity
    have ha_int : IntervalIntegrable
        (fun u ↦ Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))) volume 0 θ :=
      ((continuous_id.sqrt.mul hcont_K0).mul (by fun_prop)).intervalIntegrable 0 θ
    have hc_mem : 1 / N ∈ Set.uIcc 0 θ := Set.uIcc_of_le hθ0.le ▸ ⟨hc_pos.le, hshort.le⟩
    have hsplit : ∫ u in (0 : ℝ)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u)) =
        (∫ u in (0 : ℝ)..(1 / N), Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))) +
          ∫ u in (1 / N)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ha_int.mono_set (Set.uIcc_subset_uIcc_left hc_mem))
        (ha_int.mono_set (Set.uIcc_subset_uIcc_right hc_mem))).symm
    have hb_short : |∫ u in (0 : ℝ)..(1 / N),
          Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| ≤
        (2 / 3 : ℝ) * M₁ * N ^ (-(3 / 2 : ℝ)) := (hint_short (1 / N) hc_pos.le hshort.le).trans_eq
      (by rw [one_div, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le])
    calc _ ≤ |∫ u in (0 : ℝ)..(1 / N), Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| +
            |∫ u in (1 / N)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ (2 / 3) * M₁ * N ^ (-(3 / 2 : ℝ)) + _ := add_le_add hb_short
          (abs_integral_sqrt_mul_remKernel_ibp_le hθ₀_pos hθ hN hM₁ hM₂ hM₃ hshort hbd)
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma legendre_cos_mehler_decomp {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (k : ℕ) : (legendre k).eval (Real.cos θ) = (2 / (Real.pi * Real.sqrt (2 * Real.sin θ))) *
      (∫ u in (0 : ℝ)..θ, Real.cos (((k : ℝ) + 1 / 2) * (θ - u)) / Real.sqrt u) +
      (2 / (Real.pi * Real.sqrt (2 * Real.sin θ))) * (∫ u in (0 : ℝ)..θ,
        Real.sqrt u * mehlerRemKernel θ u * Real.cos (((k : ℝ) + 1 / 2) * (θ - u))) := by
  have hθlt : θ < Real.pi := hθpi.trans_lt (half_lt_self Real.pi_pos)
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0 hθlt; let N : ℝ := (k : ℝ) + 1 / 2
  have hsub : ∫ t in (0 : ℝ)..θ, Real.cos (N * t) / Real.sqrt (2 * (Real.cos t - Real.cos θ)) =
      ∫ u in (0 : ℝ)..θ,
        Real.cos (N * (θ - u)) / Real.sqrt (2 * (Real.cos (θ - u) - Real.cos θ)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t ↦ Real.cos (N * t) / Real.sqrt (2 * (Real.cos t - Real.cos θ))) θ (a := 0) (b := θ)
    rw [sub_self, sub_zero] at h; exact h.symm
  have hae_eq : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 θ →
      Real.cos (N * (θ - u)) / Real.sqrt (2 * (Real.cos (θ - u) - Real.cos θ)) =
      (1 / Real.sqrt (2 * Real.sin θ)) * (Real.cos (N * (θ - u)) / Real.sqrt u +
        Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))) := by
    filter_upwards [show ∀ᵐ u ∂volume, u ≠ (0 : ℝ) by rw [ae_iff]; simp] with u _ hu
    rw [Set.uIoc_of_le hθ0.le] at hu; have hu_pos := hu.1
    have hφ_pos := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Real.pi)
      (one_div_pi_le_mehlerPhi hθ0 hθpi hu_pos.le hu.2)
    have hsqrt_rad : Real.sqrt (2 * (Real.cos (θ - u) - Real.cos θ)) =
        Real.sqrt (2 * Real.sin θ) * Real.sqrt u * (mehlerPhi θ u) ^ (1 / 2 : ℝ) := by
      rw [show 2 * (Real.cos (θ - u) - Real.cos θ) = (2 * Real.sin θ) * u * mehlerPhi θ u by
          rw [← mehlerPhi_mul_eq θ u hsin_pos.ne']; ring,
        Real.sqrt_mul (mul_nonneg (mul_nonneg zero_le_two hsin_pos.le) hu_pos.le),
        Real.sqrt_mul (mul_nonneg zero_le_two hsin_pos.le),
        show Real.sqrt (mehlerPhi θ u) = (mehlerPhi θ u) ^ (1 / 2 : ℝ) by
          rw [Real.sqrt_eq_rpow, one_div]]
    have hψ_inv : ((mehlerPhi θ u) ^ (1 / 2 : ℝ))⁻¹ = (mehlerPhi θ u) ^ (-(1 / 2 : ℝ)) :=
      (Real.rpow_neg hφ_pos.le (1 / 2 : ℝ)).symm
    have hu_sqrt : u / Real.sqrt u = Real.sqrt u := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hu_pos).ne', Real.mul_self_sqrt hu_pos.le]
    rw [hsqrt_rad, div_eq_mul_inv, mul_inv, mul_inv, hψ_inv,
      show (mehlerPhi θ u) ^ (-(1 / 2 : ℝ)) = 1 + u * mehlerRemKernel θ u by
        linarith [mul_mehlerRemKernel_eq hθ0 hθpi ⟨hu_pos.le, hu.2⟩]]
    calc Real.cos (N * (θ - u)) *
          (((Real.sqrt (2 * Real.sin θ))⁻¹ * (Real.sqrt u)⁻¹) * (1 + u * mehlerRemKernel θ u))
        = (1 / Real.sqrt (2 * Real.sin θ)) * (Real.cos (N * (θ - u)) / Real.sqrt u +
            (u / Real.sqrt u) * mehlerRemKernel θ u * Real.cos (N * (θ - u))) := by ring
      _ = _ := by rw [hu_sqrt]
  have hint1 : IntervalIntegrable (fun u ↦ Real.cos (N * (θ - u)) / Real.sqrt u) volume 0 θ := by
    refine ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).continuousOn_mul (by fun_prop : Continuous fun u ↦
      Real.cos (N * (θ - u))).continuousOn).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hθ0.le] at hu
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.1.le, one_div]; ring
  have hint2 : IntervalIntegrable
      (fun u ↦ Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))) volume 0 θ :=
    ((continuous_id.sqrt.mul (mehlerRemKernel_regularity hθ0 hθpi).2.1).mul
      (by fun_prop)).intervalIntegrable 0 θ
  rw [legendre_cos_eq_integral_first k hθ0 hθlt, hsub,
    intervalIntegral.integral_congr_ae hae_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint1 hint2]; ring

private lemma legendre_cos_asymptotic_Icc_half {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀)
    (hθ₀_le : θ₀ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ θ ∈ Set.Icc θ₀ (Real.pi / 2),
      |(legendre k).eval (Real.cos θ) -
        Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) *
          Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| ≤ C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, hbd⟩ := mehlerRemKernel_uniform_bounds hθ₀_pos hθ₀_le
  have hsin₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (hθ₀_le.trans_lt (half_lt_self Real.pi_pos))
  let C_rem : ℝ := 3 * M₁ + M₂ + (M₁ / (2 * Real.sqrt θ₀) + Real.sqrt (Real.pi / 2) * M₂) +
    (M₁ / 2 + M₂ * (2 * Real.sqrt (Real.pi / 2)) + M₃ * (2 / 3 * (Real.pi / 2) ^ (3 / 2 : ℝ)))
  let C_tail : ℝ := 4 / (Real.pi * Real.sqrt (2 * Real.sin θ₀)) * (1 / (2 * θ₀ ^ (3 / 2 : ℝ)))
  let C_idx : ℝ := Real.sqrt (2 / (Real.pi * Real.sin θ₀)) * (1 / 4)
  let C_int : ℝ := (2 / (Real.pi * Real.sqrt (2 * Real.sin θ₀))) * C_rem
  let C : ℝ := C_tail + C_idx + C_int + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ C_rem ∧ 0 ≤ C_tail ∧ 0 ≤ C_idx ∧ 0 ≤ C_int := by
      dsimp [C_rem, C_tail, C_idx, C_int]; refine ⟨by positivity, by positivity, by positivity, ?_⟩
      exact mul_nonneg (by positivity) (by positivity)
    linarith
  refine ⟨C, hC_pos, fun k hk θ hθ ↦ ?_⟩
  have hθ0 := lt_of_lt_of_le hθ₀_pos hθ.1
  have hsin_ge := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθ₀_le⟩
    ⟨by linarith [Real.pi_pos], hθ.2⟩ hθ.1
  have hsin_pos := lt_of_lt_of_le hsin₀ hsin_ge; let N : ℝ := (k : ℝ) + 1 / 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hN_ge1 : 1 ≤ N := by dsimp [N]; linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  have hN_pos : 0 < N := by positivity
  have hN_pow : N ^ (-(3 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk_pos (by dsimp [N]; linarith) (by norm_num)
  have hdecomp := legendre_cos_mehler_decomp hθ0 hθ.2 k
  have hsplit_err : (legendre k).eval (Real.cos θ) -
        Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) *
          Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4) =
      (Real.sqrt (2 / (Real.pi * N * Real.sin θ)) -
          Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ))) * Real.cos (N * θ - Real.pi / 4) -
        4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ)) *
          (Real.cos (N * θ) * Real.fresnelCosTail (Real.sqrt (N * θ)) +
            Real.sin (N * θ) * Real.fresnelSinTail (Real.sqrt (N * θ))) +
        2 / (Real.pi * Real.sqrt (2 * Real.sin θ)) *
          ∫ u in (0 : ℝ)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u)) := by
    rw [hdecomp, integral_cos_div_sqrt_eq hθ0 hsin_pos hN_pos]; dsimp only [N]; ring
  rw [hsplit_err]
  have h1_err : |(Real.sqrt (2 / (Real.pi * N * Real.sin θ)) -
        Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ))) * Real.cos (N * θ - Real.pi / 4)| ≤
      C_idx * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hfac_eq : Real.sqrt (2 / (Real.pi * N * Real.sin θ)) -
          Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) =
        Real.sqrt (2 / (Real.pi * Real.sin θ)) * ((Real.sqrt N)⁻¹ - (Real.sqrt (k : ℝ))⁻¹) := by
      rw [show 2 / (Real.pi * N * Real.sin θ) = (2 / (Real.pi * Real.sin θ)) / N by field_simp,
        show 2 / (Real.pi * (k : ℝ) * Real.sin θ) = (2 / (Real.pi * Real.sin θ)) / (k : ℝ) by
          field_simp,
        Real.sqrt_div (by positivity : 0 ≤ 2 / (Real.pi * Real.sin θ)) N,
        Real.sqrt_div (by positivity : 0 ≤ 2 / (Real.pi * Real.sin θ)) (k : ℝ)]; ring
    have hs_le := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two
      (by positivity : 0 < Real.pi * Real.sin θ₀)
      (mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le))
    rw [abs_mul, hfac_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul (mul_le_mul hs_le (abs_inv_sqrt_add_half_sub_inv_sqrt_le hk)
      (abs_nonneg _) (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _)
      (by positivity)).trans_eq (by dsimp only [C_idx]; ring)
  have h2_err : |4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ)) *
        (Real.cos (N * θ) * Real.fresnelCosTail (Real.sqrt (N * θ)) +
          Real.sin (N * θ) * Real.fresnelSinTail (Real.sqrt (N * θ)))| ≤
      C_tail * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    let a : ℝ := Real.sqrt (N * θ)
    have hcombo := abs_fresnel_tail_combo_le (Real.sqrt_pos.mpr (mul_pos hN_pos hθ0))
    rw [show a ^ 2 = N * θ by dsimp only [a]; exact Real.sq_sqrt (by positivity)] at hcombo
    have ha3 : N ^ (3 / 2 : ℝ) * θ₀ ^ (3 / 2 : ℝ) ≤ a ^ 3 := by
      rw [← Real.mul_rpow hN_pos.le hθ₀_pos.le, show a ^ 3 = (N * θ) ^ (3 / 2 : ℝ) by
        dsimp only [a]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by positivity)]; norm_num]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hθ.1 hN_pos.le) (by norm_num)
    have htail_le : 1 / (2 * a ^ 3) ≤ (1 / (2 * θ₀ ^ (3 / 2 : ℝ))) * N ^ (-(3 / 2 : ℝ)) :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * (N ^ (3 / 2 : ℝ) *
        θ₀ ^ (3 / 2 : ℝ))) (by linarith)).trans_eq (by rw [Real.rpow_neg hN_pos.le]; ring)
    have hpref_le : 4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ)) ≤
        4 / (Real.pi * Real.sqrt (2 * Real.sin θ₀)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hsin_pos])) Real.pi_pos.le)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / (Real.pi * Real.sqrt (2 * N * Real.sin θ)))]
    exact (mul_le_mul hpref_le (hcombo.trans htail_le) (abs_nonneg _) (by positivity)).trans
      (by dsimp only [C_tail]; rw [mul_assoc]; gcongr)
  have h3_err : |2 / (Real.pi * Real.sqrt (2 * Real.sin θ)) *
        ∫ u in (0 : ℝ)..θ, Real.sqrt u * mehlerRemKernel θ u * Real.cos (N * (θ - u))| ≤
      C_int * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpref_le : 2 / (Real.pi * Real.sqrt (2 * Real.sin θ)) ≤
        2 / (Real.pi * Real.sqrt (2 * Real.sin θ₀)) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) Real.pi_pos.le)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (Real.pi * Real.sqrt (2 * Real.sin θ)))]
    exact (mul_le_mul hpref_le (abs_integral_sqrt_mul_remKernel_le hθ₀_pos hθ hN_ge1 hM₁ hM₂ hM₃
      (hbd θ hθ)) (abs_nonneg _) (by positivity)).trans
      (by dsimp only [C_int]; rw [mul_assoc]; gcongr)
  refine (((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (add_le_add (add_le_add h1_err h2_err) h3_err)).trans ?_
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  dsimp only [C]; nlinarith

/-- **Szegő–Darboux–Laplace Asymptotic Formula for Legendre Polynomials**: for every `θ₀` with
`0 < θ₀` and `θ₀ ≤ π / 2`, there exists `C > 0` such that for all `k ≥ 1` and all
`θ ∈ [θ₀, π - θ₀]`,
`|(legendre k).eval (cos θ) - √(2 / (π * k * sin θ)) * cos ((k + 1 / 2) * θ - π / 4)| ≤`
`C * k ^ (-3 / 2)`. -/
theorem legendre_cos_asymptotic {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ θ ∈ Set.Icc θ₀ (Real.pi - θ₀),
      |(legendre k).eval (Real.cos θ) - Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) *
        Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| ≤ C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := legendre_cos_asymptotic_Icc_half hθ₀_pos hθ₀_le
  refine ⟨C, hC_pos, fun k hk θ hθ ↦ ?_⟩
  by_cases hhalf : θ ≤ Real.pi / 2
  · exact hC k hk θ ⟨hθ.1, hhalf⟩
  · push Not at hhalf; let θ' : ℝ := Real.pi - θ
    have hcos_arg : Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4) =
        (-1 : ℝ) ^ k * Real.cos (((k : ℝ) + 1 / 2) * θ' - Real.pi / 4) := by
      rw [show ((k : ℝ) + 1 / 2) * θ - Real.pi / 4 =
          (k : ℝ) * Real.pi - (((k : ℝ) + 1 / 2) * θ' - Real.pi / 4) by dsimp only [θ']; ring,
        Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
    rw [show Real.cos θ = -Real.cos θ' by simp [θ', Real.cos_pi_sub],
      show Real.sin θ = Real.sin θ' by simp [θ', Real.sin_pi_sub], legendre_eval_neg, hcos_arg,
      show (-1 : ℝ) ^ k * (legendre k).eval (Real.cos θ') -
          Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ')) *
            ((-1 : ℝ) ^ k * Real.cos (((k : ℝ) + 1 / 2) * θ' - Real.pi / 4)) =
        (-1 : ℝ) ^ k * ((legendre k).eval (Real.cos θ') -
          Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ')) *
            Real.cos (((k : ℝ) + 1 / 2) * θ' - Real.pi / 4)) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hC k hk θ' ⟨by linarith [hθ.2], by linarith⟩

end SzegoLegendreAsymptotic

/-! ### Section 3: Asymptotic Corollary for `shiftedLegendreOrthonormal` -/

section ShiftedLegendreAsymptotic

/-- **Interior Asymptotic Formula for Orthonormal Shifted Legendre Polynomials**: for every
`δ ∈ (0, 1 / 2)`, there exists `C > 0` such that for all `k : ℕ` and all `u ∈ [δ, 1 - δ]`,
`|shiftedLegendreOrthonormal k u - 2 / √(π * sin (arccos (2 * u - 1))) *`
`cos ((k + 1 / 2) * arccos (2 * u - 1) - π / 4)| ≤ C / (k + 1)`. -/
theorem shiftedLegendreOrthonormal_asymptotic {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C > 0, ∀ (k : ℕ), ∀ u ∈ Set.Icc δ (1 - δ),
      |shiftedLegendreOrthonormal k u -
        2 / Real.sqrt (Real.pi * Real.sin (Real.arccos (2 * u - 1))) *
          Real.cos (((k : ℝ) + 1 / 2) * Real.arccos (2 * u - 1) - Real.pi / 4)| ≤
        C / ((k : ℝ) + 1) := by
  let x₀ : ℝ := 1 - 2 * δ
  have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [x₀]; exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  let θ₀ : ℝ := Real.arccos x₀; have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hx₀.2
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hx₀.1
  have hsin₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (hθ₀_lt.trans (half_lt_self Real.pi_pos))
  obtain ⟨C₁, _, hC₁⟩ := legendre_cos_asymptotic hθ₀_pos hθ₀_lt.le
  let C : ℝ := max (1 + 2 / Real.sqrt (Real.pi * Real.sin θ₀))
    (2 * Real.sqrt 3 * C₁ + 1 / Real.sqrt (Real.pi * Real.sin θ₀))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun k u hu ↦ ?_⟩
  let x : ℝ := 2 * u - 1
  have hx : x ∈ Set.Icc (-x₀) x₀ := by dsimp [x, x₀]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hx_bd : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hx₀.2], by linarith [hx.2, hx₀.2]⟩
  let θ : ℝ := Real.arccos x
  have hθ_mem : θ ∈ Set.Icc θ₀ (Real.pi - θ₀) :=
    ⟨Real.arccos_le_arccos hx.2, by rw [← Real.arccos_neg x₀]; exact Real.arccos_le_arccos hx.1⟩
  have hsin_ge : Real.sin θ₀ ≤ Real.sin θ := by
    rcases le_total θ (Real.pi / 2) with hle | hgt
    · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθ₀_lt.le⟩
        ⟨by linarith [Real.pi_pos, hθ₀_pos, hθ_mem.1], hle⟩ hθ_mem.1
    · rw [← Real.sin_pi_sub θ]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθ₀_lt.le⟩
        ⟨by linarith [Real.pi_pos, hθ₀_pos, hθ_mem.2], by linarith⟩ (by linarith [hθ_mem.2])
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsin₀ hsin_ge
  have hs_ge := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [shiftedLegendreOrthonormal_zero, Nat.cast_zero, zero_add, div_one]
    have h2 : |2 / Real.sqrt (Real.pi * Real.sin θ) *
          Real.cos ((0 + 1 / 2) * θ - Real.pi / 4)| ≤ 2 / Real.sqrt (Real.pi * Real.sin θ₀) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt (Real.pi * Real.sin θ))]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hs_ge)
    exact ((abs_sub _ _).trans (by rw [abs_one]; linarith [h2])).trans (le_max_left _ _)
  · have hcos_eq : Real.cos θ = 2 * u - 1 := Real.cos_arccos hx_bd.1 hx_bd.2
    have hleg := hC₁ k hk θ hθ_mem; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k1 : Real.sqrt (2 * (k : ℝ) + 1) ≤ Real.sqrt 3 * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have hrem1 : Real.sqrt (2 * (k : ℝ) + 1) * (C₁ * (k : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * Real.sqrt 3 * C₁ / ((k : ℝ) + 1) := by
      have hk_rel : Real.sqrt (k : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (k : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk_pos,
          show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      have hk_div : 1 / (k : ℝ) ≤ 2 / ((k : ℝ) + 1) :=
        (div_le_div_iff₀ hk_pos (by positivity)).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_right h2k1 (by positivity)).trans
        ((by rw [mul_assoc, mul_left_comm _ C₁, hk_rel]; ring : _ =
          Real.sqrt 3 * C₁ * (1 / (k : ℝ))).trans_le
          ((mul_le_mul_of_nonneg_left hk_div (by positivity)).trans_eq (by ring)))
    have hamp_err :
        |(Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) -
            2 / Real.sqrt (Real.pi * Real.sin θ)) *
          Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| ≤
        1 / Real.sqrt (Real.pi * Real.sin θ₀) / ((k : ℝ) + 1) := by
      have hprod : Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) =
          Real.sqrt (4 + 2 / (k : ℝ)) / Real.sqrt (Real.pi * Real.sin θ) := by
        rw [show 2 / (Real.pi * (k : ℝ) * Real.sin θ) = (2 / (k : ℝ)) / (Real.pi * Real.sin θ) by
            field_simp [hk_pos.ne', Real.pi_pos.ne', hsin_pos.ne'],
          Real.sqrt_div (by positivity), ← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
        congr 2; field_simp [hk_pos.ne']; ring
      have hdiff_le : |Real.sqrt (4 + 2 / (k : ℝ)) - 2| ≤ 1 / (2 * (k : ℝ)) := by
        have hge2 : 2 ≤ Real.sqrt (4 + 2 / (k : ℝ)) := by
          rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num; positivity)
        have hid : Real.sqrt (4 + 2 / (k : ℝ)) - 2 =
            (2 / (k : ℝ)) / (Real.sqrt (4 + 2 / (k : ℝ)) + 2) := by
          have hsq := Real.sq_sqrt (by positivity : 0 ≤ 4 + 2 / (k : ℝ))
          rw [eq_div_iff (by linarith), show (Real.sqrt (4 + 2 / (k : ℝ)) - 2) *
              (Real.sqrt (4 + 2 / (k : ℝ)) + 2) = Real.sqrt (4 + 2 / (k : ℝ)) ^ 2 - 4 by ring,
            hsq]; ring
        rw [abs_of_nonneg (sub_nonneg.mpr hge2), hid]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 4)
          (by linarith)).trans_eq (by ring)
      have hk_div2 : 1 / (2 * (k : ℝ)) ≤ 1 / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      rw [hprod, ← sub_div, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        ((div_le_div₀ (by positivity) hdiff_le (by positivity) hs_ge).trans
          ((div_le_div_of_nonneg_right hk_div2 (by positivity)).trans_eq (by ring)))
    change |shiftedLegendreOrthonormal k u - 2 / Real.sqrt (Real.pi * Real.sin θ) *
        Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| ≤ C / ((k : ℝ) + 1)
    rw [shiftedLegendreOrthonormal_apply, ← hcos_eq]
    have htri : |Real.sqrt (2 * (k : ℝ) + 1) * (legendre k).eval (Real.cos θ) -
          2 / Real.sqrt (Real.pi * Real.sin θ) *
            Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| ≤
        Real.sqrt (2 * (k : ℝ) + 1) * |(legendre k).eval (Real.cos θ) -
            Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) *
              Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| +
          |(Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) -
              2 / Real.sqrt (Real.pi * Real.sin θ)) *
            Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)| := by
      rw [show Real.sqrt (2 * (k : ℝ) + 1) * (legendre k).eval (Real.cos θ) -
            2 / Real.sqrt (Real.pi * Real.sin θ) * Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4) =
          Real.sqrt (2 * (k : ℝ) + 1) * ((legendre k).eval (Real.cos θ) -
            Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) *
              Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) +
            (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 / (Real.pi * (k : ℝ) * Real.sin θ)) -
              2 / Real.sqrt (Real.pi * Real.sin θ)) *
            Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4) by ring]
      refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (htri.trans (add_le_add
      ((mul_le_mul_of_nonneg_left hleg (Real.sqrt_nonneg _)).trans hrem1) hamp_err)).trans
      ((by ring : _ = (2 * Real.sqrt 3 * C₁ + 1 / Real.sqrt (Real.pi * Real.sin θ₀)) /
        ((k : ℝ) + 1)).trans_le (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end ShiftedLegendreAsymptotic

/-! ### Section 4: Weighted Iterated Derivative Bounds -/

section WeightedDerivativeBounds

private lemma legendre_eq_jacobiPoly (k : ℕ) : legendre k = jacobiPoly ℝ 0 0 k := by
  have hode : (1 - X ^ 2) * (legendre k).derivative.derivative +
      (C (0 - 0 : ℝ) - C (0 + 0 + 2 : ℝ) * X) * (legendre k).derivative +
      C ((k : ℝ) * ((k : ℝ) + 0 + 0 + 1)) * legendre k = 0 := by
    have hL := legendre_ode k; rw [Function.iterate_succ_apply', Function.iterate_one] at hL
    simp only [sub_self, map_zero, zero_sub, zero_add, add_zero]; linear_combination hL
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 k (fun d _ ↦ by positivity)
    (natDegree_legendre k).le hode
  have hev := congrArg (eval (1 : ℝ)) huniq
  simp only [eval_mul, eval_C, legendre_eval_one, eval_one_jacobiPoly, zero_add,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hev
  rw [huniq, ← hev, map_one, one_mul]

private lemma legendre_eq_gegenbauerPoly (k : ℕ) : legendre k = gegenbauerPoly ℝ (1 / 2) k := by
  have hgeg := gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 1 / 2) k
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    show (k : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (k : ℝ) by ring,
    show (k : ℝ) + (1 / 2 : ℝ) - 1 / 2 = (k : ℝ) by ring,
    div_self (by rw [Ring.choose_natCast, Nat.choose_self]; norm_num), map_one, one_mul] at hgeg
  exact (legendre_eq_jacobiPoly k).trans hgeg.symm

private lemma ascPochhammer_eval_half_pos : ∀ ℓ : ℕ, 0 < (ascPochhammer ℝ ℓ).eval (1 / 2 : ℝ)
  | 0 => by simp
  | ℓ + 1 => by
      rw [ascPochhammer_succ_eval]; exact mul_pos (ascPochhammer_eval_half_pos ℓ) (by positivity)

private lemma nat_choose_le_pow (a m : ℕ) : a.choose m ≤ a ^ m := by
  have h1 := (Nat.descFactorial_eq_factorial_mul_choose a m).symm
  have h2 := Nat.descFactorial_le_pow a m
  have h3 := Nat.mul_le_mul_right (a.choose m) (Nat.factorial_pos m)
  linarith

/-- **Szegő Weighted Iterated-Derivative Bound for Legendre Polynomials**: for every `ℓ : ℕ`,
there exists `C > 0` such that for all `k ≥ 1` and all `x ∈ [-1, 1]`,
`(1 - x ^ 2) ^ (ℓ / 2 + 1 / 4) * |(Polynomial.derivative^[ℓ] (legendre k)).eval x| ≤`
`C * k ^ (ℓ - 1 / 2)`. -/
theorem one_sub_sq_rpow_mul_abs_iterate_derivative_legendre_le (ℓ : ℕ) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 - x ^ 2) ^ ((ℓ : ℝ) / 2 + 1 / 4) *
          |(Polynomial.derivative^[ℓ] (legendre k)).eval x| ≤
        C * (k : ℝ) ^ ((ℓ : ℝ) - 1 / 2) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · refine ⟨Real.sqrt (2 / Real.pi), by positivity, fun k hk x hx ↦ ?_⟩
    have hwt : (1 - x ^ 2) ^ (((0 : ℕ) : ℝ) / 2 + 1 / 4) =
        Real.sin (Real.arccos x) ^ (1 / 2 : ℝ) := by
      rw [Real.sin_arccos, Real.sqrt_eq_rpow, ← Real.rpow_mul (by nlinarith [hx.1, hx.2])]; norm_num
    have hbern := sin_rpow_half_mul_abs_legendre_le_bernstein hk
      ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
    rw [Real.cos_arccos hx.1 hx.2, ← legendre_eq_jacobiPoly] at hbern
    rw [hwt, Function.iterate_zero_apply, Nat.cast_zero, zero_sub]
    exact hbern.trans_eq (by norm_num)
  · let c_p : ℝ := (2 : ℝ) ^ ℓ * (ascPochhammer ℝ ℓ).eval (1 / 2 : ℝ)
    have hc_p : 0 < c_p := mul_pos (by positivity) (ascPochhammer_eval_half_pos ℓ)
    let C : ℝ := c_p * (2 : ℝ) ^ (2 * ℓ) * MvPolynomial.sphericalLegendreDecayConst (2 * ℓ + 3)
    have hC_pos : 0 < C := mul_pos (mul_pos hc_p (by positivity))
      (MvPolynomial.sphericalLegendreDecayConst_pos (by omega))
    refine ⟨C, hC_pos, fun k hk x hx ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    by_cases hlk : k < ℓ
    · have hzero : Polynomial.derivative^[ℓ] (legendre k) = 0 :=
        iterate_derivative_eq_zero (by rw [natDegree_legendre]; exact hlk)
      rw [hzero, eval_zero, abs_zero, mul_zero]; positivity
    · push Not at hlk; by_cases hIoo : x ∈ Set.Ioo (-1 : ℝ) 1
      · let θ : ℝ := Real.arccos x
        have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨Real.arccos_pos.mpr hIoo.2, Real.arccos_lt_pi.mpr hIoo.1⟩
        have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hIoo.1, hIoo.2]
        have hlam : (((2 * ℓ + 3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 + (ℓ : ℝ) := by push_cast; ring
        have hge1_pos : 0 < (gegenbauerPoly ℝ ((((2 * ℓ + 3 : ℕ) : ℝ) - 2) / 2) (k - ℓ)).eval 1 :=
          eval_one_gegenbauerPoly_pos (by rw [hlam]; positivity) (k - ℓ)
        rw [legendre_eq_gegenbauerPoly, iterate_derivative_gegenbauerPoly (1 / 2 : ℝ) hlk,
          eval_mul, eval_C, ← hcos, ← hlam,
          show (gegenbauerPoly ℝ ((((2 * ℓ + 3 : ℕ) : ℝ) - 2) / 2) (k - ℓ)).eval (Real.cos θ) =
            (gegenbauerPoly ℝ ((((2 * ℓ + 3 : ℕ) : ℝ) - 2) / 2) (k - ℓ)).eval 1 *
              (MvPolynomial.sphericalLegendrePoly (2 * ℓ + 3) (k - ℓ)).eval (Real.cos θ) by
            rw [MvPolynomial.eval_sphericalLegendrePoly_eq_div, mul_div_cancel₀ _ hge1_pos.ne']]
        have heval1_le : (gegenbauerPoly ℝ ((((2 * ℓ + 3 : ℕ) : ℝ) - 2) / 2) (k - ℓ)).eval 1 ≤
            (2 : ℝ) ^ (2 * ℓ) * (k : ℝ) ^ (2 * (ℓ : ℝ)) := by
          rw [hlam, eval_one_gegenbauerPoly,
            show ((k - ℓ : ℕ) : ℝ) + 2 * (1 / 2 + (ℓ : ℝ)) - 1 = ((k + ℓ : ℕ) : ℝ) by
              rw [Nat.cast_sub hlk]; push_cast; ring, Ring.choose_natCast,
            show k - ℓ = (k + ℓ) - (2 * ℓ) by omega, Nat.choose_symm (by omega : 2 * ℓ ≤ k + ℓ)]
          have hch_le : ((k + ℓ).choose (2 * ℓ) : ℝ) ≤ (2 * (k : ℝ)) ^ (2 * ℓ) :=
            (show ((k + ℓ).choose (2 * ℓ) : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) ^ (2 * ℓ) by
              exact_mod_cast nat_choose_le_pow (k + ℓ) (2 * ℓ)).trans (pow_le_pow_left₀
                (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k + ℓ ≤ 2 * k)) _)
          exact hch_le.trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast (k : ℝ) (2 * ℓ), Nat.cast_mul, Nat.cast_ofNat])
        have hsphere := MvPolynomial.abs_eval_sphericalLegendrePoly_cos_le
          (n := 2 * ℓ + 3) (j := k - ℓ) (by omega) hθ
        rw [hlam, show ((k - ℓ : ℕ) : ℝ) + (1 / 2 + (ℓ : ℝ)) = (k : ℝ) + 1 / 2 by
          rw [Nat.cast_sub hlk]; ring] at hsphere
        have hsin_pow : Real.sin θ ^ (-((1 / 2 : ℝ) + ℓ)) ≤
            (1 - x ^ 2) ^ (-((ℓ : ℝ) / 2 + 1 / 4)) := by
          rw [Real.sin_arccos, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x_pos.le]
          exact le_of_eq (congrArg _ (by ring))
        have hdec_nn := (MvPolynomial.sphericalLegendreDecayConst_pos (n := 2 * ℓ + 3)
          (by omega)).le
        have hsphere' :
            |(MvPolynomial.sphericalLegendrePoly (2 * ℓ + 3) (k - ℓ)).eval (Real.cos θ)| ≤
            MvPolynomial.sphericalLegendreDecayConst (2 * ℓ + 3) *
              (k : ℝ) ^ (-((1 / 2 : ℝ) + ℓ)) * (1 - x ^ 2) ^ (-((ℓ : ℝ) / 2 + 1 / 4)) := by
          refine hsphere.trans ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hdec_nn
          refine (Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hsin_pos)
            (mul_le_mul_of_nonneg_right (by linarith) hsin_pos.le) (by linarith)).trans ?_
          rw [Real.mul_rpow hk_pos.le hsin_pos.le]
          exact mul_le_mul_of_nonneg_left hsin_pow (by positivity)
        have hwt_cancel : (1 - x ^ 2) ^ ((ℓ : ℝ) / 2 + 1 / 4) *
            (1 - x ^ 2) ^ (-((ℓ : ℝ) / 2 + 1 / 4)) = 1 := by
          rw [← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero]
        have hk_comb : (k : ℝ) ^ (2 * (ℓ : ℝ)) * (k : ℝ) ^ (-((1 / 2 : ℝ) + ℓ)) =
            (k : ℝ) ^ ((ℓ : ℝ) - 1 / 2) := by rw [← Real.rpow_add hk_pos]; congr 1; ring
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ ℓ),
          abs_of_pos (ascPochhammer_eval_half_pos ℓ), abs_of_pos hge1_pos,
          show 1 - Real.cos θ ^ 2 = 1 - x ^ 2 by rw [hcos]]
        have hprod_le := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul heval1_le hsphere' (abs_nonneg _) (by positivity))
            (by positivity : 0 ≤ (2 : ℝ) ^ ℓ * (ascPochhammer ℝ ℓ).eval (1 / 2)))
          (Real.rpow_nonneg h1x_pos.le ((ℓ : ℝ) / 2 + 1 / 4))
        refine hprod_le.trans_eq ?_
        calc _ = C * ((k : ℝ) ^ (2 * (ℓ : ℝ)) * (k : ℝ) ^ (-((1 / 2 : ℝ) + ℓ))) *
              ((1 - x ^ 2) ^ ((ℓ : ℝ) / 2 + 1 / 4) *
                (1 - x ^ 2) ^ (-((ℓ : ℝ) / 2 + 1 / 4))) := by dsimp only [C, c_p]; ring
          _ = C * (k : ℝ) ^ ((ℓ : ℝ) - 1 / 2) := by rw [hk_comb, hwt_cancel, mul_one]
      · have h1x0 : 1 - x ^ 2 = 0 := by
          rcases eq_or_lt_of_le hx.1 with rfl | hgt
          · norm_num
          · exact (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; norm_num)
              (fun hlt ↦ absurd ⟨hgt, hlt⟩ hIoo)
        rw [h1x0, Real.zero_rpow (by positivity), zero_mul]; positivity

private lemma iteratedDeriv_poly_eval (ℓ : ℕ) (p : ℝ[X]) :
    iteratedDeriv ℓ (fun x ↦ p.eval x) = fun x ↦ (Polynomial.derivative^[ℓ] p).eval x := by
  induction ℓ generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ ℓ ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun x ↦ p.eval x) = fun x ↦ p.derivative.eval x := by ext x; simp
      rw [hd, ih p.derivative]; funext x
      rw [← Function.iterate_succ_apply Polynomial.derivative ℓ p]

private lemma contDiff_poly_eval (ℓ : ℕ) (p : ℝ[X]) : ContDiff ℝ ℓ fun x : ℝ ↦ p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
      have h : ContDiff ℝ ℓ fun x : ℝ ↦ a * x ^ n :=
        (contDiff_const (𝕜 := ℝ)).mul ((contDiff_id (𝕜 := ℝ)).pow n)
      simpa only [eval_monomial, mul_comm] using h

private lemma iteratedDeriv_shiftedLegendreOrthonormal (ℓ k : ℕ) (q : ℝ) :
    iteratedDeriv ℓ (shiftedLegendreOrthonormal k) q =
      Real.sqrt (2 * (k : ℝ) + 1) * (2 : ℝ) ^ ℓ *
        (Polynomial.derivative^[ℓ] (legendre k)).eval (2 * q - 1) := by
  rw [shiftedLegendreOrthonormal_def, iteratedDeriv_const_mul_field]
  have hcd : ContDiff ℝ ℓ fun y : ℝ ↦ (legendre k).eval (y - 1) :=
    (contDiff_poly_eval ℓ (legendre k)).comp (contDiff_id.sub contDiff_const)
  have hc2 := congrFun (iteratedDeriv_comp_const_mul hcd 2) q
  have hsub := congrFun (iteratedDeriv_comp_sub_const ℓ (fun z : ℝ ↦ (legendre k).eval z) 1) (2 * q)
  change Real.sqrt (2 * (k : ℝ) + 1) *
      iteratedDeriv ℓ (fun x : ℝ ↦ (legendre k).eval (2 * x - 1)) q = _
  rw [hc2, hsub, iteratedDeriv_poly_eval]; ring

/-- **Weighted Iterated-Derivative Bound for Orthonormal Shifted Legendre Polynomials**: for every
`ℓ : ℕ`, there exists `C > 0` such that for all `k ≥ 1` and all `q ∈ [0, 1]`,
`(q * (1 - q)) ^ (ℓ / 2 + 1 / 4) * |iteratedDeriv ℓ (shiftedLegendreOrthonormal k) q| ≤`
`C * k ^ ℓ`. -/
theorem q_mul_one_sub_rpow_mul_abs_iterate_derivative_shiftedLegendreOrthonormal_le (ℓ : ℕ) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ q ∈ Set.Icc (0 : ℝ) 1,
      (q * (1 - q)) ^ ((ℓ : ℝ) / 2 + 1 / 4) *
          |iteratedDeriv ℓ (shiftedLegendreOrthonormal k) q| ≤
        C * (k : ℝ) ^ (ℓ : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := one_sub_sq_rpow_mul_abs_iterate_derivative_legendre_le ℓ
  let p : ℝ := (ℓ : ℝ) / 2 + 1 / 4; have hp : 0 < p := by dsimp [p]; positivity
  let C : ℝ := (2 : ℝ) ^ ℓ * Real.sqrt 3 * C₀ / (4 : ℝ) ^ p
  refine ⟨C, by dsimp [C]; positivity, fun k hk q hq ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hq_mem : 2 * q - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hwt : (1 - (2 * q - 1) ^ 2) ^ p = (4 : ℝ) ^ p * (q * (1 - q)) ^ p := by
    rw [show 1 - (2 * q - 1) ^ 2 = 4 * (q * (1 - q)) by ring, Real.mul_rpow (by norm_num) hq_nn]
  have hbd := hC₀ k hk (2 * q - 1) hq_mem; rw [show ((ℓ : ℝ) / 2 + 1 / 4) = p from rfl, hwt] at hbd
  have hsqrt : Real.sqrt (2 * (k : ℝ) + 1) ≤ Real.sqrt 3 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
  have hk_pow : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ ((ℓ : ℝ) - 1 / 2) = (k : ℝ) ^ (ℓ : ℝ) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  rw [iteratedDeriv_shiftedLegendreOrthonormal, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)]
  have h4p : (0 : ℝ) < (4 : ℝ) ^ p := by positivity
  have h1 : (q * (1 - q)) ^ p * (Real.sqrt (2 * (k : ℝ) + 1) * (2 : ℝ) ^ ℓ *
      |(Polynomial.derivative^[ℓ] (legendre k)).eval (2 * q - 1)|) =
      ((2 : ℝ) ^ ℓ * Real.sqrt (2 * (k : ℝ) + 1) / (4 : ℝ) ^ p) *
        ((4 : ℝ) ^ p * (q * (1 - q)) ^ p *
          |(Polynomial.derivative^[ℓ] (legendre k)).eval (2 * q - 1)|) := by field_simp [h4p.ne']
  rw [h1]
  refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ)) h4p.le) hbd
    (by positivity) (by positivity)).trans_eq ?_
  calc _ = C * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ ((ℓ : ℝ) - 1 / 2)) := by dsimp only [C]; ring
    _ = C * (k : ℝ) ^ (ℓ : ℝ) := by rw [hk_pow]
end WeightedDerivativeBounds
/-! ### Section 5: Concrete Non-Vacuity Witnesses -/
section Witnesses
private lemma sqrt_pi_bounds : (17 / 10 : ℝ) < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < 2 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)).symm ▸
      Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]),
    (Real.sqrt_sq zero_le_two).symm ▸
      Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])⟩

/-- Concrete non-vacuity witness for `legendre_cos_asymptotic` at `k = 2` and `θ = π / 2`,
recording the exact value, asymptotic approximation `-(1 / √π)`, and error `< 2 ^ (-3 / 2)`. -/
theorem legendre_cos_asymptotic_witness_pi_div_two :
    (legendre 2).eval (Real.cos (Real.pi / 2)) = -(1 / 2 : ℝ) ∧
      Real.sqrt (2 / (Real.pi * (2 : ℝ) * Real.sin (Real.pi / 2))) *
          Real.cos (((2 : ℝ) + 1 / 2) * (Real.pi / 2) - Real.pi / 4) =
        -(1 / Real.sqrt Real.pi) ∧
      |(legendre 2).eval (Real.cos (Real.pi / 2)) -
        Real.sqrt (2 / (Real.pi * (2 : ℝ) * Real.sin (Real.pi / 2))) *
          Real.cos (((2 : ℝ) + 1 / 2) * (Real.pi / 2) - Real.pi / 4)| <
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h1 : (legendre 2).eval (Real.cos (Real.pi / 2)) = -(1 / 2 : ℝ) := by
    rw [Real.cos_pi_div_two, legendre_two]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  have h2 : Real.sqrt (2 / (Real.pi * (2 : ℝ) * Real.sin (Real.pi / 2))) *
        Real.cos (((2 : ℝ) + 1 / 2) * (Real.pi / 2) - Real.pi / 4) = -(1 / Real.sqrt Real.pi) := by
    rw [Real.sin_pi_div_two, mul_one, show 2 / (Real.pi * (2 : ℝ)) = 1 / Real.pi by field_simp,
      show ((2 : ℝ) + 1 / 2) * (Real.pi / 2) - Real.pi / 4 = Real.pi by ring, Real.cos_pi,
      Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  refine ⟨h1, h2, ?_⟩; rw [h1, h2]; obtain ⟨hs3, hs4⟩ := sqrt_pi_bounds
  have hinv_lo := div_lt_div_of_pos_left zero_lt_one (Real.sqrt_pos.mpr Real.pi_pos) hs4
  have hinv_hi : 1 / Real.sqrt Real.pi < 10 / 17 :=
    (div_lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)).mpr (by linarith)
  have hdiff : |-(1 / 2 : ℝ) - -(1 / Real.sqrt Real.pi)| < 3 / 34 := by
    rw [show -(1 / 2 : ℝ) - -(1 / Real.sqrt Real.pi) = 1 / Real.sqrt Real.pi - 1 / 2 by ring,
      abs_of_pos (by linarith)]; linarith
  have hsq2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)).symm ▸
    Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hp : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      Real.sqrt_eq_rpow, one_div]
  refine hdiff.trans ?_
  rw [Real.rpow_neg zero_le_two, hp, ← one_div, lt_div_iff₀ (by positivity)]; nlinarith

/-- Concrete non-vacuity witness for `shiftedLegendreOrthonormal_asymptotic` at `k = 2` and
midpoint `u = 1 / 2`. -/
theorem shiftedLegendreOrthonormal_asymptotic_witness :
    shiftedLegendreOrthonormal 2 (1 / 2 : ℝ) = -(Real.sqrt 5 / 2) ∧
      |shiftedLegendreOrthonormal 2 (1 / 2 : ℝ) -
        2 / Real.sqrt (Real.pi * Real.sin (Real.arccos (2 * (1 / 2 : ℝ) - 1))) *
          Real.cos (((2 : ℝ) + 1 / 2) * Real.arccos (2 * (1 / 2 : ℝ) - 1) - Real.pi / 4)| <
        1 / ((2 : ℝ) + 1) := by
  have hval : shiftedLegendreOrthonormal 2 (1 / 2 : ℝ) = -(Real.sqrt 5 / 2) := by
    rw [shiftedLegendreOrthonormal_apply, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, legendre_two]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num; ring
  refine ⟨hval, ?_⟩
  rw [hval, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Real.arccos_zero, Real.sin_pi_div_two, mul_one,
    show ((2 : ℝ) + 1 / 2) * (Real.pi / 2) - Real.pi / 4 = Real.pi by ring, Real.cos_pi,
    mul_neg_one]
  obtain ⟨hs3, hs4⟩ := sqrt_pi_bounds
  have h2pi_lo : (1 : ℝ) < 2 / Real.sqrt Real.pi := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]; linarith
  have h2pi_hi : 2 / Real.sqrt Real.pi < 20 / 17 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)]; linarith
  have hs5_lo : (11 / 10 : ℝ) < Real.sqrt 5 / 2 := by
    rw [lt_div_iff₀ two_pos, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10 * 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 / 2 < 23 / 20 := by
    rw [div_lt_iff₀ two_pos, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 20 * 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [show -(Real.sqrt 5 / 2) - -(2 / Real.sqrt Real.pi) =
      2 / Real.sqrt Real.pi - Real.sqrt 5 / 2 by ring, abs_lt]; constructor <;> linarith

/-- Concrete non-vacuity witness for the weighted derivative bounds at `ℓ = 1`, `k = 2`. -/
theorem derivative_legendre_bound_witness :
    (1 - (1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2 + 1 / 4) *
        |(Polynomial.derivative^[1] (legendre 2)).eval (1 / 2)| =
      (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 2) ∧
    ((3 / 4 : ℝ) * (1 - 3 / 4)) ^ ((1 : ℝ) / 2 + 1 / 4) *
        |iteratedDeriv 1 (shiftedLegendreOrthonormal 2) (3 / 4)| =
      (3 / 16 : ℝ) ^ (3 / 4 : ℝ) * (3 * Real.sqrt 5) := by
  have hd1 : (Polynomial.derivative^[1] (legendre 2)) = C (3 : ℝ) * X := by
    rw [Function.iterate_one, legendre_two, derivative_sub, derivative_C_mul, derivative_X_pow,
      Polynomial.derivative_C, sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← mul_assoc, ← C_mul]
    norm_num
  exact ⟨by rw [hd1, eval_mul, eval_C, eval_X, show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num,
      show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num]; norm_num,
    by rw [iteratedDeriv_shiftedLegendreOrthonormal, hd1, eval_mul, eval_C, eval_X]; norm_num
       rw [abs_of_pos (by positivity)]; ring⟩
end Witnesses
end Polynomial
