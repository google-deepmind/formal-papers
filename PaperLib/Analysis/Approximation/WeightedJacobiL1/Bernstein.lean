module

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.RegTrigWeight
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Modulus
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.Summability.Kernels
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Weighted $L^1$ Bernstein-Type Inequalities for Jacobi Weights

Proves the weighted $L^1([-1, 1])$ Bernstein-type polynomial inequality for general Jacobi weights
`jacobiWeight α β` (`-1 < α`, `-1 < β`) and $\varphi(t) = \sqrt{1 - t^2}$
(`Polynomial.jacobiPhi`):
$$
  \int_{-1}^1 |P'(t)|\,\varphi(t)\,w^{\alpha,\beta}(t)\,dt
    \le C(\alpha,\beta)\,n \int_{-1}^1 |P(t)|\,w^{\alpha,\beta}(t)\,dt
$$
for every `n : ℕ` and every real polynomial `P : ℝ[X]` of degree `≤ n`, together with the
`(n + 1)` variant, iterated higher-derivative bounds for $P^{(r)}$ against
$\varphi^r w^{\alpha,\beta}$, weighted Sobolev bounds in `Polynomial.weightedSobolevNorm`, and
concrete non-vacuity witnesses.

Passing to trigonometric coordinates $x = \cos\theta$ via
`PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight`, the proof establishes a weighted
$L^1([-\pi, \pi])$ Bernstein inequality for the Fejér-smoothed trigonometric polynomial majorant
`Polynomial.jacobiRegTrigPoly`, proves two-sided $L^1$ norm equivalence between
`Polynomial.jacobiRegTrigPoly` and `Polynomial.jacobiTrigWeight` across all `-1 < A`, `-1 < B`
using local fundamental-theorem endpoint absorption on dyadic caps `[-\delta, \delta]`, and
transfers the resulting trigonometric weighted $L^1$ Bernstein inequality back to algebraic
polynomials and their iterated derivatives.

## Main declarations

* `Polynomial.weighted_L1_bernstein_jacobiRegTrigPoly`,
  `Polynomial.weighted_L1_bernstein_jacobiTrigWeight`: weighted $L^1([-\pi, \pi])$ Bernstein
  inequalities for trigonometric polynomials on `AddCircle (2 * π)`.
* `Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_le`,
  `Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_le_add_one`,
  `Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_le_of_degree_le`,
  `Polynomial.weightedL1Norm_jacobiPhi_mul_deriv_le`: first-derivative weighted $L^1$ Bernstein
  inequalities against `jacobiPhi * jacobiWeight α β`.
* `Polynomial.weightedL1Norm_jacobiPhi_pow_mul_iterate_derivative_le`,
  `Polynomial.weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le`,
  `Polynomial.weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le_add_one`: iterated $r$-th
  derivative weighted $L^1$ Bernstein inequalities against `jacobiPhi ^ r * jacobiWeight α β`.
* `Polynomial.weightedSobolevNorm_poly_le`: polynomial weighted Sobolev $W_r^1(w^{\alpha,\beta})$
  bound in terms of the weighted $L^1(w^{\alpha,\beta})$ norm.
* `Polynomial.weightedL1Norm_jacobiWeight_one_pos`,
  `Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_X_pos`: non-vacuity witnesses.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* V. Totik, *Weighted Approximation with Varying Weight*, Lecture Notes in Math. 1569, Springer,
  1994.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Weighted $L^1$ Bernstein inequality for `jacobiRegTrigPoly` -/

section SmoothedBernstein

/-- Weighted $L^1([-\pi, \pi])$ Bernstein inequality for trigonometric polynomials with weight
`jacobiRegTrigPoly A B n s`, with constant `C_pi > 0` independent of `n ≥ 1` and `V`. -/
theorem weighted_L1_bernstein_jacobiRegTrigPoly (A B : ℝ) {s : ℕ}
    (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) :
    ∃ C_pi > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {V : C(AddCircle (2 * Real.pi), ℂ)},
      V ∈ AddCircle.trigPolySubspace (2 * Real.pi) n →
      ∫ θ in (-Real.pi)..Real.pi,
          ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ‖ *
            jacobiRegTrigPoly A B n s θ ≤
        C_pi * (n : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
  set c_der : ℝ := (2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (2 * (s : ℝ) * 4 ^ s * (2 * Real.pi)) /
    ((4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) * 2 * (4 / Real.pi ^ 2) ^ s)
  refine ⟨(s : ℝ) + 1 + c_der, by positivity, fun {n} hn {V} hV ↦ ?_⟩
  obtain ⟨PiCirc, hPiCirc, hPi_eval⟩ := jacobiRegTrigPoly_mem_trigPolySubspace A B (s := s) hn
  let W : C(AddCircle (2 * Real.pi), ℂ) := V * PiCirc
  have hW_mem : W ∈ AddCircle.trigPolySubspace (2 * Real.pi) ((s + 1) * n) :=
    AddCircle.trigPolySubspace_mono (by linarith [Nat.mul_le_mul_left s (Nat.sub_le n 1)])
      (AddCircle.mul_mem_trigPolySubspace hV hPiCirc)
  have hPi_nn : ∀ θ : ℝ, 0 ≤ jacobiRegTrigPoly A B n s θ := fun θ ↦
    le_trans (mul_nonneg (by positivity) (jacobiRegTrigWeight_pos A B hn θ).le)
      (jacobiRegTrigPoly_bounds A B hn hs θ).1
  have hW_deriv : ∀ θ : ℝ, deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) θ =
      deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ * (jacobiRegTrigPoly A B n s θ : ℂ) +
        V (θ : AddCircle (2 * Real.pi)) * ((deriv (jacobiRegTrigPoly A B n s) θ : ℝ) : ℂ) :=
    fun θ ↦ by
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have hVd := (AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi) ⟨V, hV⟩ θ).congr_deriv
        (AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨V, hV⟩ θ).symm
      have hPiC := AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi) ⟨PiCirc, hPiCirc⟩ θ
      have hPi_eq_re : jacobiRegTrigPoly A B n s =
          fun t : ℝ ↦ (PiCirc (t : AddCircle (2 * Real.pi))).re :=
        _root_.funext fun t ↦ by rw [hPi_eval t, Complex.ofReal_re]
      have hPi_diff : DifferentiableAt ℝ (jacobiRegTrigPoly A B n s) θ := by
        rw [hPi_eq_re]; exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hPiC).differentiableAt
      have hPid := hPi_diff.hasDerivAt.ofReal_comp
      rw [show (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) =
          fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi)) * (jacobiRegTrigPoly A B n s t : ℂ) from
        _root_.funext fun t ↦ by simp [W, hPi_eval t]]
      exact (hVd.mul hPid).deriv
  have hpt : ∀ θ : ℝ,
      ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ‖ * jacobiRegTrigPoly A B n s θ ≤
        ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) θ‖ +
          c_der * (n : ℝ) *
            (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) := fun θ ↦ by
    have heq1 := eq_sub_of_add_eq (hW_deriv θ).symm
    conv_lhs => rw [← Real.norm_of_nonneg (hPi_nn θ), ← Complex.norm_real, ← norm_mul, heq1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := jacobiRegTrigPoly_abs_deriv_le A B hn hs θ
    calc ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) θ‖ +
          ‖V (θ : AddCircle (2 * Real.pi))‖ * |deriv (jacobiRegTrigPoly A B n s) θ|
        ≤ ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) θ‖ +
            ‖V (θ : AddCircle (2 * Real.pi))‖ *
              (c_der * (n : ℝ) * jacobiRegTrigPoly A B n s θ) := by gcongr
      _ = _ := by ring
  have hcont_Pi := continuous_jacobiRegTrigPoly A B (s := s) hn
  have hcont_V : Continuous (fun θ : ℝ ↦ ‖V (θ : AddCircle (2 * Real.pi))‖) :=
    (V.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).norm
  have hint_lhs := ((continuous_deriv_trigPoly n hV).norm.mul hcont_Pi).intervalIntegrable
    (μ := volume) (-Real.pi) Real.pi
  have hint_W' := (continuous_deriv_trigPoly ((s + 1) * n) hW_mem).norm.intervalIntegrable
    (μ := volume) (-Real.pi) Real.pi
  have hint_VPi := (hcont_V.mul hcont_Pi).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  have hmono : ∫ θ in (-Real.pi)..Real.pi,
        ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ‖ * jacobiRegTrigPoly A B n s θ ≤
      (∫ θ in (-Real.pi)..Real.pi, ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) θ‖) +
        c_der * (n : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      hint_lhs (hint_W'.add (hint_VPi.const_mul (c_der * (n : ℝ)))) fun θ _ ↦ hpt θ
    rwa [intervalIntegral.integral_add hint_W' (hint_VPi.const_mul (c_der * (n : ℝ))),
      intervalIntegral.integral_const_mul] at hm
  have hunw := intervalIntegral_norm_deriv_trigPoly_le ((s + 1) * n) hW_mem
  rw [show (fun θ : ℝ ↦ ‖W (θ : AddCircle (2 * Real.pi))‖) =
      fun θ : ℝ ↦ ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ from
    _root_.funext fun θ ↦ by
      rw [mul_apply, hPi_eval θ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hPi_nn θ)],
    show (((s + 1) * n : ℕ) : ℝ) = ((s : ℝ) + 1) * (n : ℝ) by push_cast; ring] at hunw
  rw [add_mul, add_mul]; linarith

end SmoothedBernstein

/-! ### Section 2: Half-circle weight equivalence via local cap absorption -/

section WeightEquivalence

private lemma split_interval_three' {f : ℝ → ℝ} {a b c d : ℝ}
    (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c)
    (h3 : IntervalIntegrable f volume c d) :
    ∫ x in a..d, f x = (∫ x in a..b, f x) + (∫ x in b..c, f x) + (∫ x in c..d, f x) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma rpow_le_rpow_mul_of_le_mul_of_one_le' {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 1 ≤ K) (h1 : a ≤ b * K) (h2 : b ≤ a * K) (p : ℝ) :
    a ^ p ≤ K ^ |p| * b ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, mul_comm (K ^ p)]
    exact (Real.rpow_le_rpow ha.le h1 hp).trans_eq (Real.mul_rpow hb.le (by linarith))
  · rw [abs_of_neg hp]
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hb (by linarith))
      ((div_le_iff₀ (by linarith)).mpr h2) hp.le).trans_eq ?_
    rw [Real.div_rpow hb.le (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith), mul_comm]

private lemma abs_sin_abs_eq (x : ℝ) : |Real.sin x| = |Real.sin (|x|)| := by
  rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg, abs_of_neg, Real.sin_neg, *]

private lemma intervalIntegral_le_of_nonneg_split {f : ℝ → ℝ} {a b c d : ℝ}
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d)
    (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c)
    (h3 : IntervalIntegrable f volume c d) (hf_nn : ∀ x ∈ Icc a d, 0 ≤ f x) :
    ∫ x in b..c, f x ≤ ∫ x in a..d, f x := by
  have hsp := split_interval_three' h1 h2 h3
  have hn1 : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg ha fun x hx ↦ hf_nn x ⟨hx.1, hx.2.trans (hb.trans hc)⟩
  have hn2 : 0 ≤ ∫ x in c..d, f x :=
    intervalIntegral.integral_nonneg hc fun x hx ↦ hf_nn x ⟨(ha.trans hb).trans hx.1, hx.2⟩
  linarith

private lemma pointwise_cap_bound_of_hasDerivAt {F F' : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ t : ℝ, HasDerivAt F (F' t) t) (hF'_cont : Continuous F')
    {θ : ℝ} (hθ : θ ∈ Icc (-δ) δ) :
    ‖F θ‖ ≤ (δ⁻¹ * ∫ t in δ..(2 * δ), ‖F t‖) + ∫ τ in (-2 * δ)..(2 * δ), ‖F' τ‖ := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hpt : ∀ t ∈ Icc δ (2 * δ),
      ‖F θ‖ ≤ ‖F t‖ + ∫ τ in (-2 * δ)..(2 * δ), ‖F' τ‖ := fun t ht ↦ by
    have hθt : θ ≤ t := by linarith [hθ.2, ht.1]
    have hftc : F t - F θ = ∫ τ in θ..t, F' τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
        (hF'_cont.intervalIntegrable θ t)).symm
    have hint1 : ‖F t - F θ‖ ≤ ∫ τ in θ..t, ‖F' τ‖ := by
      rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm hθt
    have hsp := split_interval_three'
      (hF'_cont.norm.intervalIntegrable (-2 * δ) θ)
      (hF'_cont.norm.intervalIntegrable θ t)
      (hF'_cont.norm.intervalIntegrable t (2 * δ))
    have hnn1 : 0 ≤ ∫ τ in (-2 * δ)..θ, ‖F' τ‖ :=
      intervalIntegral.integral_nonneg (by linarith [hθ.1]) fun _ _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ ∫ τ in t..(2 * δ), ‖F' τ‖ :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
    have hnorm : ‖F θ‖ ≤ ‖F t‖ + ‖F t - F θ‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (F t) (F t - F θ)
    linarith
  have hcont_sum : Continuous (fun t : ℝ ↦ ‖F t‖ + ∫ τ in (-2 * δ)..(2 * δ), ‖F' τ‖) :=
    hF_cont.norm.add continuous_const
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ ‖F θ‖) volume δ (2 * δ))
    (hcont_sum.intervalIntegrable δ (2 * δ) (μ := volume)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * δ - δ = δ by ring,
    intervalIntegral.integral_add (hF_cont.norm.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show 2 * δ - δ = δ by ring] at hm
  have hdiv := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hδ.le)
  rw [inv_mul_cancel_left₀ hδ.ne', mul_add, inv_mul_cancel_left₀ hδ.ne'] at hdiv
  exact hdiv

private lemma integral_abs_sin_half_rpow_le {A δ : ℝ} (hA1 : -1 < A) (hA0 : A < 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∫ θ in (-δ)..δ, |Real.sin (θ / 2)| ^ A ≤ (2 * Real.pi ^ (-A) / (A + 1)) * δ ^ (A + 1) := by
  have heven : ∀ θ : ℝ, |Real.sin ((-θ) / 2)| ^ A = |Real.sin (θ / 2)| ^ A := fun θ ↦ by
    rw [neg_div, Real.sin_neg, abs_neg]
  have hsin_int : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin (θ / 2)| ^ A) volume 0 δ :=
    (intervalIntegrable_jacobiTrigWeight hA1 (by norm_num : -1 < (0 : ℝ)) 0 δ).congr
      fun θ _ ↦ by simp only [jacobiTrigWeight_apply, Real.rpow_zero, mul_one]
  have hleft_int : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin (θ / 2)| ^ A) volume (-δ) 0 := by
    simpa only [neg_zero, _root_.funext heven] using
      ((IntervalIntegrable.iff_comp_neg).mp hsin_int).symm
  have hleft : ∫ θ in (-δ)..0, |Real.sin (θ / 2)| ^ A =
      ∫ θ in (0 : ℝ)..δ, |Real.sin (θ / 2)| ^ A := by
    simpa only [neg_zero, heven] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ)
      (fun θ ↦ |Real.sin (θ / 2)| ^ A)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hsin_int, hleft, ← two_mul]
  have hcont_rpow := intervalIntegral.intervalIntegrable_rpow' hA1 (a := 0) (b := δ)
  have hpi_le : δ ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hmono : ∫ θ in (0 : ℝ)..δ, |Real.sin (θ / 2)| ^ A ≤
      ∫ θ in (0 : ℝ)..δ, Real.pi ^ (-A) * θ ^ A := by
    refine intervalIntegral.integral_mono_on (μ := volume) hδ0.le hsin_int
      (hcont_rpow.const_mul _) fun θ hθ ↦ ?_
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp [Real.zero_rpow (by linarith : A ≠ 0)]
    · have hsp : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, hpi_le])
      have hjor : θ / Real.pi ≤ Real.sin (θ / 2) := by
        have hj := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith [hθ.2, hpi_le])
        rwa [show 2 / Real.pi * (θ / 2) = θ / Real.pi by field_simp [Real.pi_ne_zero]] at hj
      rw [abs_of_pos hsp]
      have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hθ_pos Real.pi_pos) hjor hA0.le
      calc Real.sin (θ / 2) ^ A ≤ (θ / Real.pi) ^ A := h1
        _ = θ ^ A / Real.pi ^ A := Real.div_rpow hθ_pos.le Real.pi_pos.le A
        _ = Real.pi ^ (-A) * θ ^ A := by
            rw [Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv, mul_comm]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hA1),
    Real.zero_rpow (by linarith), sub_zero] at hmono
  calc 2 * ∫ θ in (0 : ℝ)..δ, |Real.sin (θ / 2)| ^ A
      ≤ 2 * (Real.pi ^ (-A) * (δ ^ (A + 1) / (A + 1))) := by gcongr
    _ = (2 * Real.pi ^ (-A) / (A + 1)) * δ ^ (A + 1) := by ring

private lemma cos_half_gWeight_ratio (B : ℝ) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    let mB : ℝ := min ((1 / Real.sqrt 2) ^ B) (2 ^ B)
    let MB : ℝ := max ((1 / Real.sqrt 2) ^ B) (2 ^ B)
    0 < mB ∧ mB ≤ |Real.cos (θ / 2)| ^ B ∧ |Real.cos (θ / 2)| ^ B ≤ MB ∧
      mB ≤ (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B ∧
      (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B ≤ MB := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h1s_pos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos hsqrt2_pos
  have hcos_ge : 1 / Real.sqrt 2 ≤ |Real.cos (θ / 2)| := by
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hsq2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff hsqrt2_pos.ne' two_ne_zero]; nlinarith [Real.sq_sqrt two_pos.le]
    rw [abs_of_pos hcos_pos, hsq2, ← Real.cos_pi_div_four]
    have hle : |θ / 2| ≤ Real.pi / 4 := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    rcases le_or_gt 0 (θ / 2) with ht | ht
    · rw [abs_of_nonneg ht] at hle
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]) hle
    · rw [abs_of_neg ht] at hle; rw [← Real.cos_neg (θ / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hle
  have hcos_le : |Real.cos (θ / 2)| ≤ 2 := (Real.abs_cos_le_one _).trans (by norm_num)
  have h1n := div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn_pos.le
  have hrpow : ∀ x : ℝ, 1 / Real.sqrt 2 ≤ x → x ≤ 2 →
      min ((1 / Real.sqrt 2) ^ B) (2 ^ B) ≤ x ^ B ∧
        x ^ B ≤ max ((1 / Real.sqrt 2) ^ B) (2 ^ B) := fun x hx1 hx2 ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le h1s_pos hx1
    rcases le_or_gt 0 B with hB | hB
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow h1s_pos.le hx1 hB),
        (Real.rpow_le_rpow hx_pos.le hx2 hB).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx_pos hx2 hB.le),
        (Real.rpow_le_rpow_of_nonpos h1s_pos hx1 hB.le).trans (le_max_left _ _)⟩
  have hm_pos : 0 < min ((1 / Real.sqrt 2) ^ B) (2 ^ B) :=
    lt_min (Real.rpow_pos_of_pos h1s_pos _) (Real.rpow_pos_of_pos two_pos _)
  exact ⟨hm_pos, (hrpow _ hcos_ge hcos_le).1, (hrpow _ hcos_ge hcos_le).2,
    (hrpow _ (by linarith [div_nonneg zero_le_one hn_pos.le])
      (by linarith [Real.abs_cos_le_one (θ / 2)])).1,
    (hrpow _ (by linarith [div_nonneg zero_le_one hn_pos.le])
      (by linarith [Real.abs_cos_le_one (θ / 2)])).2⟩

private lemma abs_sin_half_ge_of_away {n : ℕ} {ε θ : ℝ}
    (hθ_half : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hθ_away : ε / (n : ℝ) ≤ |θ|) :
    ε / (Real.pi * (n : ℝ)) ≤ |Real.sin (θ / 2)| := by
  have habs : |θ| ≤ Real.pi / 2 := abs_le.mpr hθ_half
  have hle : |θ| / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hj := Real.mul_le_sin (x := |θ| / 2) (by positivity) hle
  rw [show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by field_simp [Real.pi_ne_zero]] at hj
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := |θ| / 2) (by positivity)
    (by linarith [Real.pi_pos])
  rw [abs_sin_abs_eq (θ / 2), show |θ / 2| = |θ| / 2 by rw [abs_div, abs_two], abs_of_nonneg hsn]
  calc ε / (Real.pi * (n : ℝ)) = (ε / (n : ℝ)) / Real.pi := by ring
    _ ≤ |θ| / Real.pi := div_le_div_of_nonneg_right hθ_away Real.pi_pos.le
    _ ≤ Real.sin (|θ| / 2) := hj

private lemma gWeight_away_equiv (A B : ℝ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    {θ : ℝ} (hθ_half : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_away : ε / (n : ℝ) ≤ |θ|) :
    let mB := min ((1 / Real.sqrt 2) ^ B) (2 ^ B)
    let MB := max ((1 / Real.sqrt 2) ^ B) (2 ^ B)
    let C := (1 + Real.pi / ε) ^ |A| * (MB / mB)
    jacobiRegTrigWeight A B n θ ≤ C * jacobiTrigWeight A B θ ∧
      jacobiTrigWeight A B θ ≤ C * jacobiRegTrigWeight A B n θ := by
  intro mB MB C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hmB_pos, hm1, hm2, hm3, hm4⟩ := cos_half_gWeight_ratio B hn hθ_half
  have hcos_r1 : (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B ≤ (MB / mB) * |Real.cos (θ / 2)| ^ B := by
    calc (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B ≤ MB := hm4
      _ = (MB / mB) * mB := (div_mul_cancel₀ MB hmB_pos.ne').symm
      _ ≤ (MB / mB) * |Real.cos (θ / 2)| ^ B := by gcongr
  have hcos_r2 : |Real.cos (θ / 2)| ^ B ≤ (MB / mB) * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B := by
    calc |Real.cos (θ / 2)| ^ B ≤ MB := hm2
      _ = (MB / mB) * mB := (div_mul_cancel₀ MB hmB_pos.ne').symm
      _ ≤ (MB / mB) * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B := by gcongr
  have hsin_ge := abs_sin_half_ge_of_away hθ_half hθ_away
  have hsin_pos : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (by positivity) hsin_ge
  have hK_ge : 1 ≤ 1 + Real.pi / ε := le_add_of_nonneg_right (by positivity)
  have hle1 : |Real.sin (θ / 2)| + 1 / (n : ℝ) ≤ |Real.sin (θ / 2)| * (1 + Real.pi / ε) := by
    have h1n : 1 / (n : ℝ) ≤ (Real.pi / ε) * |Real.sin (θ / 2)| := by
      calc 1 / (n : ℝ) = (Real.pi / ε) * (ε / (Real.pi * (n : ℝ))) := by
            field_simp [hε0.ne', Real.pi_ne_zero, hn_pos.ne']
        _ ≤ (Real.pi / ε) * |Real.sin (θ / 2)| := by gcongr
    nlinarith
  have hle2 : |Real.sin (θ / 2)| ≤ |Real.sin (θ / 2)| + 1 / (n : ℝ) := by
    linarith [div_nonneg zero_le_one hn_pos.le]
  have hs := rpow_le_rpow_mul_of_le_mul_of_one_le' (by positivity) hsin_pos hK_ge hle1
    (hle2.trans (le_mul_of_one_le_right (by positivity) hK_ge)) A
  have hs' := rpow_le_rpow_mul_of_le_mul_of_one_le' hsin_pos (by positivity) hK_ge
    (hle2.trans (le_mul_of_one_le_right (by positivity) hK_ge)) hle1 A
  refine ⟨?_, ?_⟩
  · rw [jacobiRegTrigWeight_apply, jacobiTrigWeight_apply]
    calc (|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B
        ≤ ((1 + Real.pi / ε) ^ |A| * |Real.sin (θ / 2)| ^ A) *
            ((MB / mB) * |Real.cos (θ / 2)| ^ B) :=
          mul_le_mul hs hcos_r1 (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = C * (|Real.sin (θ / 2)| ^ A * |Real.cos (θ / 2)| ^ B) := by dsimp [C]; ring
  · rw [jacobiTrigWeight_apply, jacobiRegTrigWeight_apply]
    calc |Real.sin (θ / 2)| ^ A * |Real.cos (θ / 2)| ^ B
        ≤ ((1 + Real.pi / ε) ^ |A| * (|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A) *
            ((MB / mB) * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B) :=
          mul_le_mul hs' hcos_r2 (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = C * ((|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A *
            (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B) := by dsimp [C]; ring

private lemma half_circle_upper_jacobiRegTrigPoly_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (V : C(AddCircle (2 * Real.pi), ℂ)),
      V ∈ AddCircle.trigPolySubspace (2 * Real.pi) n →
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
        (C * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) +
          (1 / 4 : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
  set ε : ℝ := min (1 / 4 : ℝ) (1 / (8 * ((s : ℝ) + 1)))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hεs : 2 * ε * ((s : ℝ) + 1) ≤ 1 / 4 := by
    have h1 := min_le_right (1 / 4 : ℝ) (1 / (8 * ((s : ℝ) + 1)))
    have h2 : ε * ((s : ℝ) + 1) ≤ 1 / 8 :=
      (le_div_iff₀ (by positivity)).mp (by simpa only [div_div] using h1)
    linarith
  set c_hi : ℝ := (2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 4 ^ s * (2 * Real.pi)
  set mB : ℝ := min ((1 / Real.sqrt 2) ^ B) (2 ^ B)
  set MB : ℝ := max ((1 / Real.sqrt 2) ^ B) (2 ^ B)
  have h1s_pos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr two_pos)
  have hmB_pos : 0 < mB := lt_min (Real.rpow_pos_of_pos h1s_pos _)
    (Real.rpow_pos_of_pos two_pos _)
  have hMB_pos : 0 < MB := lt_of_lt_of_le hmB_pos ((min_le_left _ _).trans (le_max_left _ _))
  set C_away : ℝ := (1 + Real.pi / ε) ^ |A| * (MB / mB)
  set C_cap : ℝ := c_hi * (MB / mB)
  refine ⟨c_hi * C_away + max (2 * c_hi * C_away) C_cap, by positivity, fun {n} hn V hV ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set δ : ℝ := ε / (n : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have h2δ_le : 2 * δ ≤ Real.pi / 2 := by
    have : δ ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr
      (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    linarith [Real.pi_gt_three]
  have hδ_le : δ ≤ Real.pi / 2 := by linarith
  have hint_l := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
    (-(Real.pi / 2)) (-δ)
  have hint_m := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V (-δ) δ
  have hint_r := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V δ
    (Real.pi / 2)
  rw [split_interval_three' hint_l hint_m hint_r]
  have hJw_l := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V
    (-(Real.pi / 2)) (-δ)
  have hJw_m := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V (-δ) δ
  have hJw_r := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V δ (Real.pi / 2)
  have hPi_nn : ∀ θ : ℝ, 0 ≤ jacobiRegTrigPoly A B n s θ := fun θ ↦
    le_trans (mul_nonneg (by positivity) (jacobiRegTrigWeight_pos A B hn θ).le)
      (jacobiRegTrigPoly_bounds A B hn hs θ).1
  have haway_pt : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), δ ≤ |θ| →
      ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
        c_hi * C_away * (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) :=
    fun θ hθ hθ_away ↦ by
      have hg := (gWeight_away_equiv A B hn hε0 hθ hθ_away).1
      have hpi := (jacobiRegTrigPoly_bounds A B hn hs θ).2
      calc ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ
          ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ * (c_hi * jacobiRegTrigWeight A B n θ) := by gcongr
        _ ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ * (c_hi * (C_away * jacobiTrigWeight A B θ)) := by
            gcongr
        _ = c_hi * C_away * (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) := by
            ring
  have hl_bound : ∫ θ in (-(Real.pi / 2))..(-δ),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
      c_hi * C_away * ∫ θ in (-(Real.pi / 2))..(-δ),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) hint_l (hJw_l.const_mul _)
      fun θ hθ ↦ ?_
    refine haway_pt θ ⟨hθ.1, by linarith [hθ.2]⟩ ?_
    rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
  have hr_bound : ∫ θ in δ..(Real.pi / 2),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
      c_hi * C_away * ∫ θ in δ..(Real.pi / 2),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hδ_le hint_r (hJw_r.const_mul _) fun θ hθ ↦ ?_
    refine haway_pt θ ⟨by linarith [hθ.1], hθ.2⟩ ?_
    rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1
  have hmid_bound : ∫ θ in (-δ)..δ,
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
      (max (2 * c_hi * C_away) C_cap *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) +
        (1 / 4 : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
    by_cases hA0 : A ≤ 0
    · have hae : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioc (-δ) δ)),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
            C_cap * (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) := by
        have hnz : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioc (-δ) δ)), θ ≠ 0 :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
        rw [ae_restrict_iff' measurableSet_Ioc] at hnz ⊢
        filter_upwards [hnz] with θ hθ_imp hθ_ioc
        have hθ0 : θ ≠ 0 := hθ_imp hθ_ioc
        have hθ_mem : θ ∈ Icc (-δ) δ := Ioc_subset_Icc_self hθ_ioc
        have hθ_half : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ_mem.1, hδ_le], by linarith [hθ_mem.2, hδ_le]⟩
        obtain ⟨_, hm1, _, _, hm4⟩ := cos_half_gWeight_ratio B hn hθ_half
        have hcos_rpow : (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B ≤
            (MB / mB) * |Real.cos (θ / 2)| ^ B := by
          calc (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B ≤ MB := hm4
            _ = (MB / mB) * mB := (div_mul_cancel₀ MB hmB_pos.ne').symm
            _ ≤ (MB / mB) * |Real.cos (θ / 2)| ^ B := by gcongr
        have hsin_ne : Real.sin (θ / 2) ≠ 0 := fun hs0 ↦ by
          have hsp := Real.sin_pos_of_pos_of_lt_pi (x := |θ| / 2)
            (div_pos (abs_pos.mpr hθ0) two_pos)
            (by have := abs_le.mpr hθ_mem; linarith [Real.pi_gt_three])
          have h1 : |Real.sin (|θ| / 2)| = 0 := by
            rw [← show |θ / 2| = |θ| / 2 by rw [abs_div, abs_two],
              ← abs_sin_abs_eq, hs0, abs_zero]
          linarith [abs_of_pos hsp]
        have hsin_rpow : (|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A ≤ |Real.sin (θ / 2)| ^ A :=
          Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hsin_ne)
            (by linarith [div_nonneg zero_le_one hn_pos.le]) hA0
        have hg_le : jacobiRegTrigWeight A B n θ ≤ (MB / mB) * jacobiTrigWeight A B θ := by
          rw [jacobiRegTrigWeight_apply, jacobiTrigWeight_apply]
          calc (|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B
              ≤ |Real.sin (θ / 2)| ^ A * ((MB / mB) * |Real.cos (θ / 2)| ^ B) :=
                mul_le_mul hsin_rpow hcos_rpow (Real.rpow_nonneg (by positivity) _)
                  (Real.rpow_nonneg (abs_nonneg _) _)
            _ = _ := by ring
        calc ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ
            ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ * (c_hi * jacobiRegTrigWeight A B n θ) := by
              gcongr; exact (jacobiRegTrigPoly_bounds A B hn hs θ).2
          _ ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ *
                (c_hi * ((MB / mB) * jacobiTrigWeight A B θ)) := by gcongr
          _ = C_cap * (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) := by
              dsimp [C_cap]; ring
      have hm_ae : ∫ θ in (-δ)..δ,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
          C_cap * ∫ θ in (-δ)..δ, ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_m)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
            (hJw_m.const_mul C_cap)) hae
      have hsub_half : ∫ θ in (-δ)..δ,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
        intervalIntegral_le_of_nonneg_split (by linarith [hδ_le]) (by linarith) hδ_le
          hJw_l hJw_m hJw_r fun _ _ ↦ mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg A B _)
      have hnn_half : 0 ≤ ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg A B _)
      have hnn_pi : 0 ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (hPi_nn _)
      calc ∫ θ in (-δ)..δ, ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ
          ≤ C_cap * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
              ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
            hm_ae.trans (mul_le_mul_of_nonneg_left hsub_half (by positivity))
        _ ≤ (max (2 * c_hi * C_away) C_cap * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
              ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) +
            (1 / 4 : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
              ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
            have h1 := mul_le_mul_of_nonneg_right
              (le_max_right (2 * c_hi * C_away) C_cap) hnn_half
            linarith
    · obtain ⟨PiCirc, hPiCirc, hPi_eval⟩ := jacobiRegTrigPoly_mem_trigPolySubspace A B (s := s) hn
      let W : C(AddCircle (2 * Real.pi), ℂ) := V * PiCirc
      have hW_mem : W ∈ AddCircle.trigPolySubspace (2 * Real.pi) ((s + 1) * n) :=
        AddCircle.trigPolySubspace_mono (by linarith [Nat.mul_le_mul_left s (Nat.sub_le n 1)])
          (AddCircle.mul_mem_trigPolySubspace hV hPiCirc)
      have hW_eq : ∀ θ : ℝ, ‖W (θ : AddCircle (2 * Real.pi))‖ =
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := fun θ ↦ by
        rw [mul_apply, hPi_eval θ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hPi_nn θ)]
      have hW_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi)))
          (deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) θ) θ := fun θ ↦ by
        have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
        exact (AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi) ⟨W, hW_mem⟩ θ).congr_deriv
          (AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨W, hW_mem⟩ θ).symm
      have hW'_cont := continuous_deriv_trigPoly ((s + 1) * n) hW_mem
      have hW_cont : Continuous (fun θ : ℝ ↦ ‖W (θ : AddCircle (2 * Real.pi))‖) :=
        (W.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).norm
      set capRHS : ℝ := (δ⁻¹ * ∫ t in δ..(2 * δ), ‖W (t : AddCircle (2 * Real.pi))‖) +
        ∫ τ in (-2 * δ)..(2 * δ), ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) τ‖
      have hm_int := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (hW_cont.intervalIntegrable (-δ) δ (μ := volume))
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ capRHS) volume (-δ) δ)
        fun θ hθ ↦ pointwise_cap_bound_of_hasDerivAt hδ_pos hW_deriv hW'_cont hθ
      rw [intervalIntegral.integral_const, smul_eq_mul, show δ - -δ = 2 * δ by ring] at hm_int
      have hhm_expand : 2 * δ * capRHS =
          (2 * ∫ t in δ..(2 * δ), ‖W (t : AddCircle (2 * Real.pi))‖) +
          2 * δ * ∫ τ in (-2 * δ)..(2 * δ),
            ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) τ‖ := by
        dsimp [capRHS]
        rw [mul_add, ← mul_assoc (2 * δ) δ⁻¹, mul_assoc 2 δ δ⁻¹,
          mul_inv_cancel₀ hδ_pos.ne', mul_one]
      rw [hhm_expand] at hm_int
      have hderiv_sub : ∫ τ in (-2 * δ)..(2 * δ),
            ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) τ‖ ≤
          ∫ τ in (-Real.pi)..Real.pi,
            ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) τ‖ :=
        intervalIntegral_le_of_nonneg_split (by linarith [h2δ_le, Real.pi_pos]) (by linarith)
          (by linarith [h2δ_le, Real.pi_pos])
          (hW'_cont.norm.intervalIntegrable (-Real.pi) (-2 * δ) (μ := volume))
          (hW'_cont.norm.intervalIntegrable (-2 * δ) (2 * δ) (μ := volume))
          (hW'_cont.norm.intervalIntegrable (2 * δ) Real.pi (μ := volume))
          fun _ _ ↦ norm_nonneg _
      have hterm2 : 2 * δ * ∫ τ in (-2 * δ)..(2 * δ),
            ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) τ‖ ≤
          (1 / 4 : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
        have hunw := intervalIntegral_norm_deriv_trigPoly_le ((s + 1) * n) hW_mem
        have h2 : 2 * δ * ((((s + 1) * n : ℕ) : ℝ)) = 2 * ε * ((s : ℝ) + 1) := by
          dsimp [δ]; push_cast; field_simp [hn_pos.ne']
        calc 2 * δ * ∫ τ in (-2 * δ)..(2 * δ),
              ‖deriv (fun t : ℝ ↦ W (t : AddCircle (2 * Real.pi))) τ‖
            ≤ 2 * δ * ((((s + 1) * n : ℕ) : ℝ) *
                ∫ θ in (-Real.pi)..Real.pi, ‖W (θ : AddCircle (2 * Real.pi))‖) :=
              mul_le_mul_of_nonneg_left (hderiv_sub.trans hunw) (by positivity)
          _ = (2 * ε * ((s : ℝ) + 1)) *
                ∫ θ in (-Real.pi)..Real.pi, ‖W (θ : AddCircle (2 * Real.pi))‖ := by
              rw [← mul_assoc, h2]
          _ ≤ (1 / 4 : ℝ) * ∫ θ in (-Real.pi)..Real.pi, ‖W (θ : AddCircle (2 * Real.pi))‖ :=
              mul_le_mul_of_nonneg_right hεs (intervalIntegral.integral_nonneg
                (by linarith [Real.pi_pos]) fun _ _ ↦ norm_nonneg _)
          _ = (1 / 4 : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
                ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
              simp_rw [hW_eq]
      have hshell_sub : ∫ t in δ..(2 * δ), ‖W (t : AddCircle (2 * Real.pi))‖ ≤
          c_hi * C_away * ∫ t in δ..(2 * δ),
            ‖V (t : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
          (hW_cont.intervalIntegrable δ (2 * δ) (μ := volume))
          ((intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V δ (2 * δ)).const_mul _)
          fun t ht ↦ ?_
        rw [hW_eq t]
        exact haway_pt t ⟨by linarith [ht.1], ht.2.trans h2δ_le⟩
          (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
      have hshell_to_half : ∫ t in δ..(2 * δ),
            ‖V (t : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B t ≤
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
        intervalIntegral_le_of_nonneg_split (by linarith [hδ_le]) (by linarith) h2δ_le
          (intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V (-(Real.pi / 2)) δ)
          (intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V δ (2 * δ))
          (intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V (2 * δ) (Real.pi / 2))
          fun _ _ ↦ mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg A B _)
      simp_rw [hW_eq] at hm_int hshell_sub
      have hnn_half : 0 ≤ ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg A B _)
      have hterm1 : 2 * ∫ t in δ..(2 * δ),
            ‖V (t : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s t ≤
          max (2 * c_hi * C_away) C_cap * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by
        have h1 := mul_le_mul_of_nonneg_left
          (hshell_sub.trans (mul_le_mul_of_nonneg_left hshell_to_half (by positivity)))
          zero_le_two
        exact (h1.trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn_half)
      exact hm_int.trans (add_le_add hterm1 hterm2)
  have hsum_away : (∫ θ in (-(Real.pi / 2))..(-δ),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) +
      ∫ θ in δ..(Real.pi / 2),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by
    have hsp := split_interval_three' hJw_l hJw_m hJw_r
    have hnn : 0 ≤ ∫ θ in (-δ)..δ, ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
        mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg A B _)
    linarith
  have hl_r : (∫ θ in (-(Real.pi / 2))..(-δ),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) +
      ∫ θ in δ..(Real.pi / 2),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
      c_hi * C_away * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
    (add_le_add hl_bound hr_bound).trans (by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum_away (by positivity))
  linarith

private lemma half_circle_lower_jacobiTrigWeight_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (V : C(AddCircle (2 * Real.pi), ℂ)),
      V ∈ AddCircle.trigPolySubspace (2 * Real.pi) n →
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
        C * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
  set c_lo : ℝ :=
    (4 ^ s * (2 * Real.pi))⁻¹ * (3 / 2 : ℝ) ^ (-(|A| + |B|)) * 2 * (4 / Real.pi ^ 2) ^ s
  have hc_lo_pos : 0 < c_lo := by positivity
  set mB : ℝ := min ((1 / Real.sqrt 2) ^ B) (2 ^ B)
  set MB : ℝ := max ((1 / Real.sqrt 2) ^ B) (2 ^ B)
  have h1s_pos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr two_pos)
  have hmB_pos : 0 < mB := lt_min (Real.rpow_pos_of_pos h1s_pos _)
    (Real.rpow_pos_of_pos two_pos _)
  have hMB_pos : 0 < MB := lt_of_lt_of_le hmB_pos ((min_le_left _ _).trans (le_max_left _ _))
  by_cases hA0 : 0 ≤ A
  · refine ⟨(MB / mB) * c_lo⁻¹, by positivity, fun {n} hn V _ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hJw := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V
      (-(Real.pi / 2)) (Real.pi / 2)
    have hPi := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
      (-(Real.pi / 2)) (Real.pi / 2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      hJw (hPi.const_mul ((MB / mB) * c_lo⁻¹)) fun θ hθ ↦ by
        obtain ⟨_, _, hm2, hm3, _⟩ := cos_half_gWeight_ratio B hn hθ
        have hcos : |Real.cos (θ / 2)| ^ B ≤
            (MB / mB) * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B := by
          calc |Real.cos (θ / 2)| ^ B ≤ MB := hm2
            _ = (MB / mB) * mB := (div_mul_cancel₀ MB hmB_pos.ne').symm
            _ ≤ (MB / mB) * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B := by gcongr
        have hsin : |Real.sin (θ / 2)| ^ A ≤ (|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A :=
          Real.rpow_le_rpow (abs_nonneg _) (by linarith [div_nonneg zero_le_one hn_pos.le]) hA0
        have hg : jacobiTrigWeight A B θ ≤ (MB / mB) * jacobiRegTrigWeight A B n θ := by
          rw [jacobiTrigWeight_apply, jacobiRegTrigWeight_apply]
          calc |Real.sin (θ / 2)| ^ A * |Real.cos (θ / 2)| ^ B
              ≤ (|Real.sin (θ / 2)| + 1 / (n : ℝ)) ^ A *
                  ((MB / mB) * (|Real.cos (θ / 2)| + 1 / (n : ℝ)) ^ B) :=
                mul_le_mul hsin hcos (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
            _ = _ := by ring
        have hg_pi : jacobiRegTrigWeight A B n θ ≤ c_lo⁻¹ * jacobiRegTrigPoly A B n s θ := by
          rw [inv_mul_eq_div, le_div_iff₀ hc_lo_pos, mul_comm]
          exact (jacobiRegTrigPoly_bounds A B hn hs θ).1
        calc ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ
            ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ * ((MB / mB) * jacobiRegTrigWeight A B n θ) := by
              gcongr
          _ ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ *
                ((MB / mB) * (c_lo⁻¹ * jacobiRegTrigPoly A B n s θ)) := by gcongr
          _ = (MB / mB) * c_lo⁻¹ *
                (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) := by ring
    rw [intervalIntegral.integral_const_mul] at hm
    have hPi_nn : ∀ θ : ℝ, 0 ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ :=
      fun θ ↦ mul_nonneg (norm_nonneg _)
        (le_trans (mul_nonneg hc_lo_pos.le (jacobiRegTrigWeight_pos A B hn θ).le)
          (jacobiRegTrigPoly_bounds A B hn hs θ).1)
    have hsub : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
        ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ :=
      intervalIntegral_le_of_nonneg_split (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
        (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
          (-Real.pi) (-(Real.pi / 2))) hPi
        (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
          (Real.pi / 2) Real.pi) fun θ _ ↦ hPi_nn θ
    exact hm.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  · push Not at hA0
    obtain ⟨C_pi, hC_pi_pos, h_bern⟩ := weighted_L1_bernstein_jacobiRegTrigPoly A B hs
    set ε : ℝ := 1 / 4; have hε0 : 0 < ε := by positivity
    set C_away : ℝ := (1 + Real.pi / ε) ^ |A| * (MB / mB)
    set C_A : ℝ := 2 * Real.pi ^ (-A) / (A + 1)
    have hCA_pos : 0 < C_A := div_pos (by positivity) (by linarith)
    set K5 : ℝ := (5 : ℝ) ^ (-A); set C_cap1 : ℝ := MB * C_A * K5 * mB⁻¹ * c_lo⁻¹
    set C_cap2 : ℝ := (MB * C_A * K5 / 4 * mB⁻¹ * c_lo⁻¹) * C_pi
    refine ⟨C_away * c_lo⁻¹ + C_cap1 + C_cap2, by positivity, fun {n} hn V hV ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    set δ : ℝ := ε / (n : ℝ); have hδ_pos : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr
      (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have h2δ_le : 2 * δ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hδ_le : δ ≤ Real.pi / 2 := by linarith
    have hJw_l := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V
      (-(Real.pi / 2)) (-δ)
    have hJw_m := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V (-δ) δ
    have hJw_r := intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V δ (Real.pi / 2)
    rw [split_interval_three' hJw_l hJw_m hJw_r]
    have hPi_nn : ∀ θ : ℝ, 0 ≤ jacobiRegTrigPoly A B n s θ := fun θ ↦
      le_trans (mul_nonneg hc_lo_pos.le (jacobiRegTrigWeight_pos A B hn θ).le)
        (jacobiRegTrigPoly_bounds A B hn hs θ).1
    have haway_pt : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), δ ≤ |θ| →
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
          C_away * c_lo⁻¹ * (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) :=
      fun θ hθ hθ_away ↦ by
        have hg := (gWeight_away_equiv A B hn hε0 hθ hθ_away).2
        have hpi : jacobiRegTrigWeight A B n θ ≤ c_lo⁻¹ * jacobiRegTrigPoly A B n s θ := by
          rw [inv_mul_eq_div, le_div_iff₀ hc_lo_pos, mul_comm]
          exact (jacobiRegTrigPoly_bounds A B hn hs θ).1
        calc ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ
            ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ * (C_away * jacobiRegTrigWeight A B n θ) := by
              gcongr
          _ ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ *
                (C_away * (c_lo⁻¹ * jacobiRegTrigPoly A B n s θ)) := by gcongr
          _ = C_away * c_lo⁻¹ *
                (‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) := by ring
    have hPi_l := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
      (-(Real.pi / 2)) (-δ)
    have hPi_m := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V (-δ) δ
    have hPi_r := intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V δ
      (Real.pi / 2)
    have hl_bd : ∫ θ in (-(Real.pi / 2))..(-δ),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
        C_away * c_lo⁻¹ * ∫ θ in (-(Real.pi / 2))..(-δ),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) hJw_l (hPi_l.const_mul _)
        fun θ hθ ↦ ?_
      exact haway_pt θ ⟨hθ.1, by linarith [hθ.2]⟩
        (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
    have hr_bd : ∫ θ in δ..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
        C_away * c_lo⁻¹ * ∫ θ in δ..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hδ_le hJw_r (hPi_r.const_mul _) fun θ hθ ↦ ?_
      exact haway_pt θ ⟨by linarith [hθ.1], hθ.2⟩
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1)
    have haway_total : (∫ θ in (-(Real.pi / 2))..(-δ),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) +
        ∫ θ in δ..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
        C_away * c_lo⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
      have hPi_full_nn : ∀ θ : ℝ, 0 ≤ ‖V (θ : AddCircle (2 * Real.pi))‖ *
          jacobiRegTrigPoly A B n s θ := fun θ ↦ mul_nonneg (norm_nonneg _) (hPi_nn θ)
      have hsub_half := intervalIntegral_le_of_nonneg_split (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
          (-Real.pi) (-(Real.pi / 2)))
        (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
          (-(Real.pi / 2)) (Real.pi / 2))
        (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
          (Real.pi / 2) Real.pi) fun θ _ ↦ hPi_full_nn θ
      have hsp2 := split_interval_three' hPi_l hPi_m hPi_r
      have hn3 : 0 ≤ ∫ θ in (-δ)..δ,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ hPi_full_nn _
      have hsub : (∫ θ in (-(Real.pi / 2))..(-δ),
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) +
          ∫ θ in δ..(Real.pi / 2),
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
          ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by linarith
      exact (add_le_add hl_bd hr_bd).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsub (by positivity))
    have hV_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi)))
        (deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ) θ := fun θ ↦ by
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      exact (AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi) ⟨V, hV⟩ θ).congr_deriv
        (AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨V, hV⟩ θ).symm
    have hV'_cont := continuous_deriv_trigPoly n hV
    set Mcap : ℝ := (δ⁻¹ * ∫ t in δ..(2 * δ), ‖V (t : AddCircle (2 * Real.pi))‖) +
      ∫ τ in (-2 * δ)..(2 * δ), ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖
    have hMcap_nn : 0 ≤ Mcap := add_nonneg
      (mul_nonneg (inv_nonneg.mpr hδ_pos.le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    have hw_cap_int : ∫ θ in (-δ)..δ, jacobiTrigWeight A B θ ≤ MB * C_A * δ ^ (A + 1) := by
      have hJw0 := intervalIntegrable_jacobiTrigWeight hA hB (-δ) δ
      have hsin_int : IntervalIntegrable (fun θ : ℝ ↦ MB * |Real.sin (θ / 2)| ^ A)
          volume (-δ) δ :=
        (intervalIntegrable_jacobiTrigWeight hA (by norm_num : -1 < (0 : ℝ)) (-δ) δ).congr
          (fun θ _ ↦ by
            simp only [jacobiTrigWeight_apply, Real.rpow_zero, mul_one]) |>.const_mul MB
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith) hJw0 hsin_int
        fun θ hθ ↦ by
          obtain ⟨_, _, hm2, _, _⟩ := cos_half_gWeight_ratio B hn (θ := θ)
            ⟨by linarith [hθ.1, hδ_le], by linarith [hθ.2, hδ_le]⟩
          rw [jacobiTrigWeight_apply, mul_comm MB]
          exact mul_le_mul_of_nonneg_left hm2 (Real.rpow_nonneg (abs_nonneg _) _)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact (hmono.trans (mul_le_mul_of_nonneg_left
        (integral_abs_sin_half_rpow_le hA hA0 hδ_pos hδ1) hMB_pos.le)).trans_eq
        (by dsimp [C_A]; ring)
    have hmid_split : ∫ θ in (-δ)..δ, ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
        (MB * C_A * δ ^ (A + 1)) * Mcap := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith) hJw_m
        ((intervalIntegrable_jacobiTrigWeight hA hB (-δ) δ).const_mul Mcap) fun θ hθ ↦
          mul_le_mul_of_nonneg_right
            (pointwise_cap_bound_of_hasDerivAt hδ_pos hV_deriv hV'_cont (θ := θ) hθ)
            (jacobiTrigWeight_nonneg A B θ)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left hw_cap_int hMcap_nn).trans_eq (mul_comm _ _))
    have hcap_pt : ∀ τ ∈ Icc (-2 * δ) (2 * δ),
        δ ^ A ≤ K5 * mB⁻¹ * c_lo⁻¹ * jacobiRegTrigPoly A B n s τ := fun τ hτ ↦ by
      have hτ_half : τ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hτ.1, h2δ_le], by linarith [hτ.2, h2δ_le]⟩
      obtain ⟨_, _, _, hm3, _⟩ := cos_half_gWeight_ratio B hn hτ_half
      have hsin_le : |Real.sin (τ / 2)| ≤ δ := by
        have h1 : |Real.sin (τ / 2)| ≤ |τ / 2| := Real.abs_sin_le_abs
        rw [abs_div, abs_two] at h1
        have := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩; linarith
      have h1n_eq : 1 / (n : ℝ) = 4 * δ := by dsimp [δ, ε]; field_simp [hn_pos.ne']
      have hsum_le : |Real.sin (τ / 2)| + 1 / (n : ℝ) ≤ 5 * δ := by linarith
      have hrp : (5 * δ) ^ A ≤ (|Real.sin (τ / 2)| + 1 / (n : ℝ)) ^ A :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsum_le hA0.le
      have h5d : δ ^ A = K5 * (5 * δ) ^ A := by
        dsimp [K5]
        rw [Real.mul_rpow (by norm_num) hδ_pos.le, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]; simp
      have hg_ge : δ ^ A * mB ≤ K5 * jacobiRegTrigWeight A B n τ := by
        rw [jacobiRegTrigWeight_apply, h5d]
        calc K5 * (5 * δ) ^ A * mB
            ≤ K5 * (|Real.sin (τ / 2)| + 1 / (n : ℝ)) ^ A *
                (|Real.cos (τ / 2)| + 1 / (n : ℝ)) ^ B :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hm3 hmB_pos.le
                (by positivity)
          _ = K5 * _ := by ring
      have hg_pi : jacobiRegTrigWeight A B n τ ≤ c_lo⁻¹ * jacobiRegTrigPoly A B n s τ := by
        rw [inv_mul_eq_div, le_div_iff₀ hc_lo_pos, mul_comm]
        exact (jacobiRegTrigPoly_bounds A B hn hs τ).1
      calc δ ^ A = (δ ^ A * mB) * mB⁻¹ := (mul_inv_cancel_right₀ hmB_pos.ne' (δ ^ A)).symm
        _ ≤ (K5 * jacobiRegTrigWeight A B n τ) * mB⁻¹ := by gcongr
        _ ≤ (K5 * (c_lo⁻¹ * jacobiRegTrigPoly A B n s τ)) * mB⁻¹ := by gcongr
        _ = K5 * mB⁻¹ * c_lo⁻¹ * jacobiRegTrigPoly A B n s τ := by ring
    have hterm1_bd : (MB * C_A * δ ^ (A + 1)) * (δ⁻¹ * ∫ t in δ..(2 * δ),
          ‖V (t : AddCircle (2 * Real.pi))‖) ≤
        C_cap1 * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
      have hpow : δ ^ (A + 1) * δ⁻¹ = δ ^ A := by
        rw [Real.rpow_add hδ_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hδ_pos.ne', mul_one]
      have hcoe : (MB * C_A * δ ^ (A + 1)) *
            (δ⁻¹ * ∫ t in δ..(2 * δ), ‖V (t : AddCircle (2 * Real.pi))‖) =
          (MB * C_A) * ∫ t in δ..(2 * δ), δ ^ A * ‖V (t : AddCircle (2 * Real.pi))‖ := by
        rw [intervalIntegral.integral_const_mul]; linear_combination
          (∫ t in δ..(2 * δ), ‖V (t : AddCircle (2 * Real.pi))‖) * (MB * C_A * hpow)
      rw [hcoe]
      have hV_cont : Continuous (fun t : ℝ ↦ ‖V (t : AddCircle (2 * Real.pi))‖) :=
        (V.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).norm
      have hint_lhs1 := (hV_cont.const_mul (δ ^ A)).intervalIntegrable (μ := volume) δ (2 * δ)
      have hint_rhs1 := (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly
        A B (s := s) hn V δ (2 * δ)).const_mul (K5 * mB⁻¹ * c_lo⁻¹)
      have hmono1 : ∫ t in δ..(2 * δ), δ ^ A * ‖V (t : AddCircle (2 * Real.pi))‖ ≤
          K5 * mB⁻¹ * c_lo⁻¹ * ∫ t in δ..(2 * δ),
            ‖V (t : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (μ := volume) (by linarith) hint_lhs1 hint_rhs1
          fun t ht ↦ ?_
        have hcp := hcap_pt t ⟨by linarith [ht.1], ht.2⟩
        calc δ ^ A * ‖V (t : AddCircle (2 * Real.pi))‖
            ≤ (K5 * mB⁻¹ * c_lo⁻¹ * jacobiRegTrigPoly A B n s t) *
                ‖V (t : AddCircle (2 * Real.pi))‖ := by gcongr
          _ = K5 * mB⁻¹ * c_lo⁻¹ *
                (‖V (t : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s t) := by ring
      have hsub : ∫ t in δ..(2 * δ),
            ‖V (t : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s t ≤
          ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ :=
        intervalIntegral_le_of_nonneg_split (by linarith [h2δ_le, Real.pi_pos]) (by linarith)
          (by linarith [h2δ_le, Real.pi_pos])
          (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V (-Real.pi) δ)
          (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V δ (2 * δ))
          (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly
            A B (s := s) hn V (2 * δ) Real.pi)
          fun θ _ ↦ mul_nonneg (norm_nonneg _) (hPi_nn θ)
      exact (mul_le_mul_of_nonneg_left
        (hmono1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))) (by positivity)).trans_eq
        (by dsimp [C_cap1]; ring)
    have hterm2_bd : (MB * C_A * δ ^ (A + 1)) * ∫ τ in (-2 * δ)..(2 * δ),
          ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ ≤
        C_cap2 * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
      have hpow : δ ^ (A + 1) = δ * δ ^ A := by rw [Real.rpow_add hδ_pos, Real.rpow_one]; ring
      have hδn : δ = 1 / 4 * (n : ℝ)⁻¹ := by dsimp [δ, ε]; ring
      have hcont_Pi := continuous_jacobiRegTrigPoly A B (s := s) hn
      have hint_lhs2 := (hV'_cont.norm.const_mul (δ ^ A)).intervalIntegrable
        (μ := volume) (-2 * δ) (2 * δ)
      have hint_V'Pi := (hV'_cont.norm.mul hcont_Pi).intervalIntegrable
        (μ := volume) (-2 * δ) (2 * δ)
      have hmono2 : ∫ τ in (-2 * δ)..(2 * δ),
            δ ^ A * ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ ≤
          K5 * mB⁻¹ * c_lo⁻¹ * ∫ τ in (-2 * δ)..(2 * δ),
            ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ *
              jacobiRegTrigPoly A B n s τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (μ := volume) (by linarith) hint_lhs2
          (hint_V'Pi.const_mul _) fun τ hτ ↦ ?_
        have hcp := hcap_pt τ hτ
        calc δ ^ A * ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖
            ≤ (K5 * mB⁻¹ * c_lo⁻¹ * jacobiRegTrigPoly A B n s τ) *
                ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ := by gcongr
          _ = K5 * mB⁻¹ * c_lo⁻¹ *
                (‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ *
                  jacobiRegTrigPoly A B n s τ) := by ring
      have hsub : ∫ τ in (-2 * δ)..(2 * δ),
            ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ *
              jacobiRegTrigPoly A B n s τ ≤
          ∫ τ in (-Real.pi)..Real.pi,
            ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ *
              jacobiRegTrigPoly A B n s τ :=
        intervalIntegral_le_of_nonneg_split (by linarith [h2δ_le, Real.pi_pos]) (by linarith)
          (by linarith [h2δ_le, Real.pi_pos])
          ((hV'_cont.norm.mul hcont_Pi).intervalIntegrable (-Real.pi) (-2 * δ))
          hint_V'Pi ((hV'_cont.norm.mul hcont_Pi).intervalIntegrable (2 * δ) Real.pi)
          fun τ _ ↦ mul_nonneg (norm_nonneg _) (hPi_nn τ)
      have hbern := h_bern hn hV
      calc (MB * C_A * δ ^ (A + 1)) * ∫ τ in (-2 * δ)..(2 * δ),
            ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖
          = (MB * C_A * δ) * ∫ τ in (-2 * δ)..(2 * δ),
              δ ^ A * ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ := by
            rw [intervalIntegral.integral_const_mul, hpow]; ring
        _ ≤ (MB * C_A * δ) * (K5 * mB⁻¹ * c_lo⁻¹ * (C_pi * (n : ℝ) *
              ∫ θ in (-Real.pi)..Real.pi,
                ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ)) := by
            gcongr
            exact hmono2.trans (mul_le_mul_of_nonneg_left (hsub.trans hbern) (by positivity))
        _ = C_cap2 * ∫ θ in (-Real.pi)..Real.pi,
              ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
            rw [hδn]; dsimp [C_cap2]; field_simp [hn_pos.ne']
    have hmul : (MB * C_A * δ ^ (A + 1)) * Mcap =
        (MB * C_A * δ ^ (A + 1)) * (δ⁻¹ * ∫ t in δ..(2 * δ), ‖V (t : AddCircle (2 * Real.pi))‖) +
        (MB * C_A * δ ^ (A + 1)) * ∫ τ in (-2 * δ)..(2 * δ),
          ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) τ‖ := by dsimp [Mcap]; ring
    linarith

end WeightEquivalence

/-! ### Section 3: Full-circle equivalence and trigonometric weighted $L^1$ Bernstein -/

section TrigBernstein

private lemma periodic_coe_addCircle' {T : ℝ} (f : AddCircle T → ℝ) :
    Function.Periodic (fun θ : ℝ ↦ f (θ : AddCircle T)) T := fun θ ↦ by
  simp

private lemma periodic_integral_add_right' {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, f (u + c) = ∫ u in (-Real.pi)..Real.pi, f u := by
  rw [intervalIntegral.integral_comp_add_right f c]
  have hpeq := hf.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  rwa [show -Real.pi + c + 2 * Real.pi = Real.pi + c by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpeq

private lemma periodic_split_half_circle' {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (h1 : IntervalIntegrable f volume (-(Real.pi / 2)) (Real.pi / 2))
    (h2 : IntervalIntegrable f volume (Real.pi / 2) (3 * Real.pi / 2)) :
    ∫ θ in (-Real.pi)..Real.pi, f θ =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ) +
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f (θ + Real.pi) := by
  have hper := hf.intervalIntegral_add_eq (-(Real.pi / 2)) (-Real.pi)
  rw [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  rw [← hper, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_comp_add_right f Real.pi,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring]

private lemma trig_weight_piPoly_equiv {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 2 ≤ 2 * (s : ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (V : C(AddCircle (2 * Real.pi), ℂ)),
      V ∈ AddCircle.trigPolySubspace (2 * Real.pi) n →
      ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ ≤
        C₁ * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ∧
      ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ ≤
        C₂ * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := by
  have hs_swap : |B| + |A| + 2 ≤ 2 * (s : ℝ) := by linarith
  obtain ⟨Cu1, _, hu1⟩ := half_circle_upper_jacobiRegTrigPoly_le hA hB hs
  obtain ⟨Cu2, _, hu2⟩ := half_circle_upper_jacobiRegTrigPoly_le hB hA hs_swap
  obtain ⟨Cl1, _, hl1⟩ := half_circle_lower_jacobiTrigWeight_le hA hB hs
  obtain ⟨Cl2, _, hl2⟩ := half_circle_lower_jacobiTrigWeight_le hB hA hs_swap
  refine ⟨2 * max Cu1 Cu2, by positivity, Cl1 + Cl2, by positivity, fun {n} hn V hV ↦ ?_⟩
  obtain ⟨Vshift, hVshift_mem, hVshift_eval⟩ := trigPolySubspace_comp_add n Real.pi hV
  have hPi_per : Function.Periodic (fun θ : ℝ ↦
      ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) (2 * Real.pi) :=
    (periodic_coe_addCircle' (fun x ↦ ‖V x‖)).mul (jacobiRegTrigPoly_periodic A B n s)
  have hw_per : Function.Periodic (fun θ : ℝ ↦
      ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) (2 * Real.pi) :=
    (periodic_coe_addCircle' (fun x ↦ ‖V x‖)).mul (jacobiTrigWeight_periodic A B)
  have hPi_shift_int : ∫ θ in (-Real.pi)..Real.pi,
        ‖Vshift (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly B A n s θ =
      ∫ θ in (-Real.pi)..Real.pi,
        ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ :=
    (intervalIntegral.integral_congr fun θ _ ↦ by
      rw [hVshift_eval θ, jacobiRegTrigPoly_add_pi]).trans
      (periodic_integral_add_right' hPi_per _)
  have hPi_half_eq : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ‖V ((θ + Real.pi : ℝ) :
        AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s (θ + Real.pi) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        ‖Vshift (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly B A n s θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hVshift_eval θ, jacobiRegTrigPoly_add_pi]
  have hw_half_eq : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ‖V ((θ + Real.pi : ℝ) :
        AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B (θ + Real.pi) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        ‖Vshift (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight B A θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hVshift_eval θ, jacobiTrigWeight_add_pi]
  have hPi_sum := (periodic_split_half_circle' hPi_per
    (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
      (-(Real.pi / 2)) (Real.pi / 2))
    (intervalIntegrable_norm_trigPoly_mul_jacobiRegTrigPoly A B (s := s) hn V
      (Real.pi / 2) (3 * Real.pi / 2))).trans (congrArg _ hPi_half_eq)
  have hw_sum := (periodic_split_half_circle' hw_per
    (intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V (-(Real.pi / 2)) (Real.pi / 2))
    (intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight hA hB V
      (Real.pi / 2) (3 * Real.pi / 2))).trans (congrArg _ hw_half_eq)
  have hnn_w1 : 0 ≤ ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
      mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg A B _)
  have hnn_w2 : 0 ≤ ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ‖Vshift (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight B A θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
      mul_nonneg (norm_nonneg _) (jacobiTrigWeight_nonneg B A _)
  have hup1 := hu1 hn V hV; have hup2 := hu2 hn Vshift hVshift_mem; rw [hPi_shift_int] at hup2
  have hlo1 := hl1 hn V hV; have hlo2 := hl2 hn Vshift hVshift_mem; rw [hPi_shift_int] at hlo2
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (le_max_left Cu1 Cu2) hnn_w1
    have h2 := mul_le_mul_of_nonneg_right (le_max_right Cu1 Cu2) hnn_w2
    have hmul : max Cu1 Cu2 * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ =
        max Cu1 Cu2 * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ) +
        max Cu1 Cu2 * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          ‖Vshift (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight B A θ) := by
      rw [hw_sum, mul_add]
    linarith
  · rw [hw_sum]; linarith

/-- **Weighted $L^1([-\pi, \pi])$ trigonometric Bernstein inequality** for `jacobiTrigWeight A B`
with `-1 < A` and `-1 < B`, uniform over all degrees `n : ℕ` and trigonometric polynomials
`V ∈ AddCircle.trigPolySubspace (2 * π) n`. -/
theorem weighted_L1_bernstein_jacobiTrigWeight {A B : ℝ} (hA : -1 < A) (hB : -1 < B) :
    ∃ C > 0, ∀ (n : ℕ) {V : C(AddCircle (2 * Real.pi), ℂ)},
      V ∈ AddCircle.trigPolySubspace (2 * Real.pi) n →
      ∫ θ in (-Real.pi)..Real.pi,
          ‖deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ‖ * jacobiTrigWeight A B θ ≤
        C * (n : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
          ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, |A| + |B| + 2 ≤ 2 * (s : ℝ) :=
    ⟨Nat.ceil ((|A| + |B| + 2) / 2), by linarith [Nat.le_ceil ((|A| + |B| + 2) / 2)]⟩
  obtain ⟨C_pi, hC_pi, h_bern⟩ := weighted_L1_bernstein_jacobiRegTrigPoly A B hs
  obtain ⟨C₁, hC₁, C₂, hC₂, h_eq⟩ := trig_weight_piPoly_equiv hA hB hs
  refine ⟨C₂ * C_pi * C₁, by positivity, fun n {V} hV ↦ ?_⟩
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ θ : ℝ, deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ = 0 :=
      fun θ ↦ by
        rw [AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨V, hV⟩ θ,
          AddCircle.trigPolyDeriv_zero]; simp
    simp only [hzero, norm_zero, zero_mul, intervalIntegral.integral_zero, Nat.cast_zero,
      mul_zero, le_refl]
  · let dV := AddCircle.trigPolyDeriv (T := 2 * Real.pi) n ⟨V, hV⟩
    have hdV_eval : ∀ θ : ℝ, deriv (fun t : ℝ ↦ V (t : AddCircle (2 * Real.pi))) θ =
        (dV : C(AddCircle (2 * Real.pi), ℂ)) (θ : AddCircle (2 * Real.pi)) :=
      fun θ ↦ AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨V, hV⟩ θ
    have hlo_dV := (h_eq hn (dV : C(AddCircle (2 * Real.pi), ℂ)) dV.property).2
    have hup_V := (h_eq hn V hV).1
    have hbern_V := h_bern hn hV
    simp_rw [hdV_eval] at hbern_V ⊢
    calc ∫ θ in (-Real.pi)..Real.pi, ‖(dV : C(AddCircle (2 * Real.pi), ℂ))
            (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ
        ≤ C₂ * ∫ θ in (-Real.pi)..Real.pi, ‖(dV : C(AddCircle (2 * Real.pi), ℂ))
            (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ := hlo_dV
      _ ≤ C₂ * (C_pi * (n : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiRegTrigPoly A B n s θ) := by gcongr
      _ ≤ C₂ * (C_pi * (n : ℝ) * (C₁ * ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ)) := by gcongr
      _ = C₂ * C_pi * C₁ * (n : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
            ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ := by ring

end TrigBernstein

/-! ### Section 4: Algebraic polynomial weighted $L^1$ Bernstein and witnesses -/

section AlgebraicBernstein

/-- **Weighted $L^1([-1, 1])$ Bernstein inequality** for Jacobi weights: for `-1 < α` and
`-1 < β`, there exists `C > 0` depending only on `α, β` such that every real polynomial
`P` of `natDegree ≤ n` satisfies
`weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ P.derivative.eval t) ≤
C * n * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t)`. -/
theorem weightedL1Norm_jacobiPhi_mul_derivative_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ P.derivative.eval t) ≤
        C * (n : ℝ) * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  have hA : -1 < 2 * α + 1 := by linarith
  have hB : -1 < 2 * β + 1 := by linarith
  obtain ⟨C, hC_pos, h_trig⟩ := weighted_L1_bernstein_jacobiTrigWeight hA hB
  refine ⟨C, hC_pos, fun n P hdeg ↦ ?_⟩
  obtain ⟨Q, hQ_mem, hQ_eval⟩ := eval_cos_mem_trigPolySubspace P
  have hQ_n := AddCircle.trigPolySubspace_mono hdeg hQ_mem
  have hderiv_eq : ∀ θ : ℝ, ‖deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ‖ =
      |P.derivative.eval (Real.cos θ) * (-Real.sin θ)| := fun θ ↦ by
    have h1 := (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi)))
        (((P.derivative.eval (Real.cos θ) * (-Real.sin θ) : ℝ) : ℂ)) θ := by
      rw [show (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) =
          fun t : ℝ ↦ ((P.eval (Real.cos t) : ℝ) : ℂ) from _root_.funext hQ_eval]
      exact h1.ofReal_comp
    rw [h2.deriv, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_eq : ∀ θ : ℝ, ‖Q (θ : AddCircle (2 * Real.pi))‖ = |P.eval (Real.cos θ)| :=
    fun θ ↦ by rw [hQ_eval θ, Complex.norm_real, Real.norm_eq_abs]
  have h_ineq := h_trig n hQ_n
  simp_rw [hderiv_eq, hnorm_eq] at h_ineq
  rw [weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig hα hβ P,
    weightedL1Norm_jacobiWeight_eq_integral_trig hα hβ P]
  have h2pos : (0 : ℝ) < 2 ^ (α + β) := Real.rpow_pos_of_pos two_pos _
  calc 2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi, |P.derivative.eval (Real.cos θ) *
          (-Real.sin θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ
      ≤ 2 ^ (α + β) * (C * (n : ℝ) * ∫ θ in (-Real.pi)..Real.pi,
          |P.eval (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ) := by gcongr
    _ = C * (n : ℝ) * (2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi,
          |P.eval (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ) := by ring

/-- `(n + 1)` variant of `Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_le`. -/
theorem weightedL1Norm_jacobiPhi_mul_derivative_le_add_one {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ P.derivative.eval t) ≤
        C * ((n : ℝ) + 1) * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  obtain ⟨C, hC_pos, h_le⟩ := weightedL1Norm_jacobiPhi_mul_derivative_le hα hβ
  refine ⟨C, hC_pos, fun n P hdeg ↦ ?_⟩
  have hnn := weightedL1Norm_nonneg (jacobiWeight α β) (fun t ↦ P.eval t)
  exact (h_le n P hdeg).trans (by gcongr; linarith)

/-- `Polynomial.degree ≤ (n : WithBot ℕ)` variant of
`Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_le`. -/
theorem weightedL1Norm_jacobiPhi_mul_derivative_le_of_degree_le {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.degree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ P.derivative.eval t) ≤
        C * (n : ℝ) * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  obtain ⟨C, hC_pos, h_le⟩ := weightedL1Norm_jacobiPhi_mul_derivative_le hα hβ
  exact ⟨C, hC_pos, fun n P hdeg ↦ h_le n P (Polynomial.natDegree_le_of_degree_le hdeg)⟩

/-- Calculus `_root_.deriv` variant of `Polynomial.weightedL1Norm_jacobiPhi_mul_derivative_le`. -/
theorem weightedL1Norm_jacobiPhi_mul_deriv_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
          (_root_.deriv (fun t ↦ P.eval t)) ≤
        C * (n : ℝ) * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  obtain ⟨C, hC_pos, h_le⟩ := weightedL1Norm_jacobiPhi_mul_derivative_le hα hβ
  refine ⟨C, hC_pos, fun n P hdeg ↦ ?_⟩
  rw [show _root_.deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t from
    _root_.funext fun t ↦ (P.hasDerivAt t).deriv]
  exact h_le n P hdeg

private lemma weightedL1Norm_congr_weight_ae_local {w₁ w₂ : ℝ → ℝ} {f : ℝ → ℝ}
    (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    weightedL1Norm w₁ f = weightedL1Norm w₂ f := by
  rw [weightedL1Norm_def, weightedL1Norm_def, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num)]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioc] at hw
  filter_upwards [hw] with t ht hmem; rw [ht hmem]

/-- Iterated $r$-th polynomial derivative weighted $L^1$ Bernstein inequality against
`jacobiPhi ^ r * jacobiWeight α β` for `-1 < α` and `-1 < β`. -/
theorem weightedL1Norm_jacobiPhi_pow_mul_iterate_derivative_le {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (r : ℕ) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
          (fun t ↦ (Polynomial.derivative^[r] P).eval t) ≤
        C * (n : ℝ) ^ r * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  induction r generalizing α β with
  | zero =>
    refine ⟨1, one_pos, fun n P _ ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]; exact le_rfl
  | succ r ih =>
    obtain ⟨C₀, hC₀, h0⟩ := weightedL1Norm_jacobiPhi_mul_derivative_le hα hβ
    obtain ⟨C₁, hC₁, h1⟩ := ih (by linarith : -1 < α + 1 / 2) (by linarith : -1 < β + 1 / 2)
    refine ⟨C₁ * C₀, mul_pos hC₁ hC₀, fun n P hdeg ↦ ?_⟩
    have hw_step : (fun t ↦ jacobiPhi t ^ (r + 1) * jacobiWeight α β t) =ᵐ[
        volume.restrict (Ioc (-1 : ℝ) 1)]
        fun t ↦ jacobiPhi t ^ r * jacobiWeight (α + 1 / 2) (β + 1 / 2) t := by
      filter_upwards [ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1] with t ht
      simp only [pow_one, Nat.cast_one] at ht; rw [pow_succ, mul_assoc, ht]
    have hw_base : (fun t ↦ jacobiPhi t * jacobiWeight α β t) =ᵐ[
        volume.restrict (Ioc (-1 : ℝ) 1)] jacobiWeight (α + 1 / 2) (β + 1 / 2) := by
      simpa only [pow_one, Nat.cast_one] using ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1
    rw [weightedL1Norm_congr_weight_ae_local hw_step, Function.iterate_succ_apply]
    have hdeg_d : P.derivative.natDegree ≤ n :=
      (Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ 1).trans hdeg)
    have hstep := h1 n P.derivative hdeg_d
    rw [← weightedL1Norm_congr_weight_ae_local hw_base] at hstep
    have hbase := h0 n P hdeg
    exact (hstep.trans (mul_le_mul_of_nonneg_left hbase (by positivity))).trans_eq
      (by rw [pow_succ]; ring)

private lemma iteratedDeriv_polynomial_eval (P : ℝ[X]) :
    ∀ r : ℕ, iteratedDeriv r (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ (Polynomial.derivative^[r] P).eval t
  | 0 => rfl
  | r + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_polynomial_eval P r, Function.iterate_succ_apply']
    exact _root_.funext fun t ↦ ((Polynomial.derivative^[r] P).hasDerivAt t).deriv

/-- Iterated `iteratedDeriv r` weighted $L^1$ Bernstein inequality against
`jacobiPhi ^ r * jacobiWeight α β` for `-1 < α` and `-1 < β`. -/
theorem weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (r : ℕ) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
          (iteratedDeriv r (fun t ↦ P.eval t)) ≤
        C * (n : ℝ) ^ r * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  obtain ⟨C, hC_pos, h_le⟩ := weightedL1Norm_jacobiPhi_pow_mul_iterate_derivative_le hα hβ r
  exact ⟨C, hC_pos, fun n P hdeg ↦ by rw [iteratedDeriv_polynomial_eval P r]; exact h_le n P hdeg⟩

/-- `((n : ℝ) + 1) ^ r` variant of
`Polynomial.weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le`. -/
theorem weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le_add_one {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (r : ℕ) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
          (iteratedDeriv r (fun t ↦ P.eval t)) ≤
        C * ((n : ℝ) + 1) ^ r * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  obtain ⟨C, hC_pos, h_le⟩ := weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le hα hβ r
  refine ⟨C, hC_pos, fun n P hdeg ↦ ?_⟩
  have hnn := weightedL1Norm_nonneg (jacobiWeight α β) (fun t ↦ P.eval t)
  have hpow : (n : ℝ) ^ r ≤ ((n : ℝ) + 1) ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) r
  exact (h_le n P hdeg).trans (by gcongr)

/-- Weighted Sobolev $W_r^1(w^{\alpha,\beta})$ Bernstein bound for polynomials: for `-1 < α`,
`-1 < β`, and `r : ℕ`, there exists `C > 0` such that
`weightedSobolevNorm (jacobiWeight α β) 1 r (fun t ↦ P.eval t) ≤
C * ((n : ℝ) ^ r + 1) * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t)`. -/
theorem weightedSobolevNorm_poly_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (r : ℕ) :
    ∃ C > 0, ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n →
      weightedSobolevNorm (jacobiWeight α β) 1 r (fun t ↦ P.eval t) ≤
        C * ((n : ℝ) ^ r + 1) * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) := by
  obtain ⟨C, hC_pos, h_le⟩ := weightedL1Norm_jacobiPhi_pow_mul_iteratedDeriv_le hα hβ r
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n P hdeg ↦ ?_⟩
  rw [weightedSobolevNorm_def, weightedLpNorm_one, weightedLpNorm_one]
  have hnn := weightedL1Norm_nonneg (jacobiWeight α β) (fun t ↦ P.eval t)
  have h2 : weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
        (iteratedDeriv r (fun t ↦ P.eval t)) ≤
      max C 1 * (n : ℝ) ^ r * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) :=
    (h_le n P hdeg).trans (by gcongr; exact le_max_left _ _)
  have h3 : weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) ≤
      max C 1 * weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) :=
    le_mul_of_one_le_left hnn (le_max_right _ _)
  rw [mul_add, mul_one]; linarith

private lemma integral_pos_of_continuousOn_subinterval {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-1) 1) (hf_nn : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ f t)
    {c : ℝ} (hc : 0 < c) (hsub : ∀ t ∈ Icc (0 : ℝ) (1 / 2), c ≤ f t) :
    0 < ∫ t in (-1 : ℝ)..1, f t := by
  have mono : ∀ {x y : ℝ}, x ≤ y → (-1 : ℝ) ≤ x → y ≤ 1 → IntervalIntegrable f volume x y :=
    fun hxy hx hy ↦ hf_int.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hx hy)
  have hi2 := mono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num)
  have hle := intervalIntegral_le_of_nonneg_split (by norm_num : (-1 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (mono (by norm_num) le_rfl (by norm_num)) hi2 (mono (by norm_num) (by norm_num) le_rfl) hf_nn
  have hmid := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    intervalIntegrable_const hi2 hsub
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  linarith

private lemma jacobiWeight_ge_on_half (α β : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    min ((1 / 2 : ℝ) ^ α) (1 ^ α) * min (1 ^ β) ((3 / 2 : ℝ) ^ β) ≤ jacobiWeight α β t := by
  rw [jacobiWeight_def]
  have h1 : min ((1 / 2 : ℝ) ^ α) (1 ^ α) ≤ (1 - t) ^ α := by
    rcases le_or_gt 0 α with hα0 | hα0
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) (by linarith [ht.2]) hα0)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) (by linarith [ht.1]) hα0.le)
  have h2 : min (1 ^ β) ((3 / 2 : ℝ) ^ β) ≤ (1 + t) ^ β := by
    rcases le_or_gt 0 β with hβ0 | hβ0
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow one_pos.le (by linarith [ht.1]) hβ0)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]) hβ0.le)
  exact mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (by linarith [ht.2]) _)

private lemma jacobiWeight_ge_on_half_pos (α β : ℝ) :
    0 < min ((1 / 2 : ℝ) ^ α) (1 ^ α) * min (1 ^ β) ((3 / 2 : ℝ) ^ β) :=
  mul_pos (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos one_pos _))
    (lt_min (Real.rpow_pos_of_pos one_pos _) (Real.rpow_pos_of_pos (by norm_num) _))

/-- Non-vacuity witness: the constant polynomial `1` has strictly positive `jacobiWeight α β`
weighted $L^1$ norm for all `-1 < α` and `-1 < β`. -/
theorem weightedL1Norm_jacobiWeight_one_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < weightedL1Norm (jacobiWeight α β) (fun t ↦ (1 : ℝ[X]).eval t) := by
  rw [weightedL1Norm_def]
  have hint := (weightedL1Norm_poly_mem hα hβ 1).intervalIntegrable_abs
  refine integral_pos_of_continuousOn_subinterval hint (fun _ _ ↦ abs_nonneg _)
    (jacobiWeight_ge_on_half_pos α β) fun t ht ↦ ?_
  have ht11 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [Polynomial.eval_one, one_mul, abs_of_nonneg (jacobiWeight_nonneg α β ht11)]
  exact jacobiWeight_ge_on_half α β ht

/-- Non-vacuity witness: the linear polynomial `Polynomial.X` has strictly positive
`jacobiPhi * jacobiWeight α β`-weighted $L^1$ derivative norm for all `-1 < α` and `-1 < β`. -/
theorem weightedL1Norm_jacobiPhi_mul_derivative_X_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
      (fun t ↦ (Polynomial.X : ℝ[X]).derivative.eval t) := by
  rw [weightedL1Norm_def]
  have hint := ((weightedL1Norm_poly_mem hα hβ 1).mul_jacobiPhi_pow 1).intervalIntegrable_abs
  have hint' : IntervalIntegrable
      (fun t ↦ |(Polynomial.X : ℝ[X]).derivative.eval t * (jacobiPhi t * jacobiWeight α β t)|)
      volume (-1) 1 := hint.congr fun t _ ↦ by simp [Polynomial.derivative_X, Polynomial.eval_one]
  have hc : 0 < Real.sqrt (3 / 4 : ℝ) *
      (min ((1 / 2 : ℝ) ^ α) (1 ^ α) * min (1 ^ β) ((3 / 2 : ℝ) ^ β)) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (jacobiWeight_ge_on_half_pos α β)
  refine integral_pos_of_continuousOn_subinterval hint' (fun _ _ ↦ abs_nonneg _) hc fun t ht ↦ ?_
  have ht11 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [Polynomial.derivative_X, Polynomial.eval_one, one_mul,
    abs_of_nonneg (mul_nonneg (jacobiPhi_nonneg t) (jacobiWeight_nonneg α β ht11)), jacobiPhi_def]
  exact mul_le_mul (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2]))
    (jacobiWeight_ge_on_half α β ht) (jacobiWeight_ge_on_half_pos α β).le (Real.sqrt_nonneg _)

end AlgebraicBernstein
end Polynomial
end
