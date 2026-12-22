module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Modified Struve Functions and Bessel–Struve Integrals

Complex and real analytic theory of Nicholson's modified Struve function `L_ν` (NIST DLMF §11.2,
§11.4, §11.5): power series via the entire regularized `₁F̃₂` core, holomorphy on
`Complex.slitPlane` and entireness at integer orders `n ≥ -1`, real compatibility, origin values
and parity of `L_0` and `L_{-1}`, reduction `L_{-n - 1/2} = I_{n + 1/2}` on `[0, ∞)`, positivity
and sharpness, Poisson hyperbolic integrals, differentiation ladders, contiguous recurrence, the
inhomogeneous modified Struve ODE, and the Bessel–Struve primitive and tail integral of `K_0`.

## Main declarations

* `Complex.modStruveLCore`, `Complex.modStruveLCore_def`, `Complex.hasSum_modStruveLCore`,
  `Complex.modStruveLCore_eq_tsum`, `Complex.analyticAt_modStruveLCore`,
  `Complex.analyticOnNhd_modStruveLCore`, `Complex.differentiable_modStruveLCore`,
  `Complex.hasSum_deriv_modStruveLCore`, `Complex.modStruveLCore_lowering`,
  `Complex.modStruveLCore_raising`, `Complex.mul_modStruveLCore`: entire regularized `₁F̃₂` core
  `Φ_ν`, its power series and termwise derivative series, and its complex differential and
  contiguous identities.
* `Complex.modStruveL`, `Complex.modStruveL_def`, `Complex.hasSum_modStruveL`,
  `Complex.modStruveL_eq_cpow_mul_core`, `Complex.modStruveL_int_eq_pow_mul_core`,
  `Complex.modStruveL_zero_eq_mul_core`, `Complex.modStruveL_neg_one_eq_core`,
  `Complex.analyticAt_modStruveL`, `Complex.analyticOnNhd_modStruveL`,
  `Complex.analyticAt_modStruveL_int_of_ge_neg_one`: complex modified Struve series, core
  factorizations, slit-plane holomorphy, and entireness at integer orders `n ≥ -1`.
* `Real.modStruveL`, `Real.modStruveL_def`, `Complex.modStruveL_ofReal_re`,
  `Real.ofReal_modStruveL_of_nonneg`, `Real.ofReal_modStruveL_int_of_ge_neg_one`,
  `Real.ofReal_modStruveL_zero`, `Real.ofReal_modStruveL_neg_one`,
  `Complex.modStruveL_zero_ofReal_im`, `Complex.modStruveL_neg_one_ofReal_im`,
  `Real.hasSum_modStruveL`, `Real.hasSum_modStruveL_zero`, `Real.hasSum_modStruveL_neg_one`,
  `Real.modStruveL_zero_of_gt_neg_one`, `Real.modStruveL_zero_zero`,
  `Real.modStruveL_neg_one_zero`, `Real.modStruveL_zero_neg`, `Real.odd_modStruveL_zero`,
  `Real.modStruveL_neg_one_neg`, `Real.even_modStruveL_neg_one`: real series on `[0, ∞)` and `ℝ`,
  real-complex compatibility, origin evaluations, and parity.
* `Real.integrableOn_cos_pow_odd_mul_sin_rpow`, `Real.integral_cos_pow_odd_mul_sin_rpow`,
  `Real.integrableOn_sinh_mul_cos_mul_sin_rpow`, `Real.modStruveL_eq_integral`,
  `Real.modStruveL_zero_eq_integral`, `Real.modStruveL_zero_eq_intervalIntegral`,
  `Real.modStruveL_neg_one_eq_integral`, `Real.modStruveL_neg_one_eq_intervalIntegral`:
  trigonometric Beta moments and Poisson hyperbolic integral representations.
* `Real.two_div_pi_le_modStruveL_neg_one`, `Real.modStruveL_neg_one_pos`, `Real.modStruveL_pos`,
  `Real.modStruveL_neg_nat_sub_half`, `Real.modStruveL_neg_one_half`,
  `Real.modStruveL_neg_three_halves_zero`, `Real.tendsto_rpow_neg_mul_modStruveL_nhdsGT_zero`,
  `Real.Gamma_add_three_halves_neg`, `Real.inv_Gamma_three_halves_mul_neg`,
  `Real.exists_modStruveL_neg`, `Real.tendsto_mul_modStruveL_neg_two_nhdsGT_zero`,
  `Real.exists_modStruveL_neg_two_neg`: positivity, `besselI` reduction, small-argument limit, and
  sharpness on `(-5 / 2, -3 / 2)`.
* `Real.contDiff_modStruveL_zero`, `Real.contDiff_modStruveL_neg_one`,
  `Real.contDiffOn_modStruveL_Ioi`, `Real.hasDerivAt_modStruveL_zero`,
  `Real.strictMono_modStruveL_zero`, `Real.two_div_pi_mul_le_modStruveL_zero`,
  `Real.hasDerivAt_mul_modStruveL_neg_one`, `Real.modStruveL_sub_modStruveL`,
  `Real.hasDerivAt_modStruveL`, `Real.hasDerivAt_rpow_mul_modStruveL`,
  `Real.hasDerivAt_rpow_neg_mul_modStruveL`, `Real.sq_mul_deriv_deriv_modStruveL_sub`: smoothness,
  ladders, contiguous recurrence, and inhomogeneous modified Struve ODE.
* `Real.hasDerivAt_mul_besselK_modStruveL_sum`,
  `Real.tendsto_mul_besselK_modStruveL_sum_nhdsGT_zero`, `Real.integrableOn_besselK_zero_Ioi`,
  `Real.integrableOn_besselK_zero_Ioc`, `Real.integral_Ioc_besselK_zero`,
  `Real.integral_Ioi_besselK_zero`, `Real.integral_Ioi_besselK_zero_eq_pi_div_two_sub`:
  Bessel–Struve primitive and tail integral of `K_0`.

## References

* Anthony A. Ruffa, Bourama Toni, *A Finitely Generated Module Representation of the
  Bickley-Naylor Functions*, arXiv:2606.26415 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

/-! ### Complex modified Struve function `Complex.modStruveL` and entire core -/

namespace Complex

/-- The entire regularized `₁F̃₂(1; 3 / 2, ν + 3 / 2; w)` core `Φ_ν(w)` of the modified Struve
function `L_ν`. -/
@[pp_nodot]
def modStruveLCore (ν w : ℂ) : ℂ := regularizedHGFun {1} {3 / 2, ν + 3 / 2} w

/-- Unfolds `Complex.modStruveLCore` to `Complex.regularizedHGFun {1} {3 / 2, ν + 3 / 2} w`. -/
theorem modStruveLCore_def (ν w : ℂ) :
    modStruveLCore ν w = regularizedHGFun {1} {3 / 2, ν + 3 / 2} w := by rfl

/-- The complex modified Struve function `L_ν(z)` (NIST DLMF 11.2.2). -/
@[pp_nodot]
def modStruveL (ν z : ℂ) : ℂ :=
  ∑' m : ℕ, (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
    (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))

/-- Unfolds `Complex.modStruveL` to its defining power series. -/
theorem modStruveL_def (ν z : ℂ) :
    modStruveL ν z = ∑' m : ℕ, (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) := by rfl

private lemma regularizedHGFunCoeff_modStruveLCore (ν : ℂ) (m : ℕ) :
    regularizedHGFunCoeff {1} {3 / 2, ν + 3 / 2} m =
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))⁻¹ := by
  have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simpa [regularizedHGFunCoeff, show (3 / 2 : ℂ) + (m : ℂ) = (m : ℂ) + 3 / 2 by ring,
    show ν + 3 / 2 + (m : ℂ) = (m : ℂ) + ν + 3 / 2 by ring] using
    div_mul_cancel_left₀ hfac (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))

/-- Everywhere-convergent power series of the entire core `Complex.modStruveLCore ν w`. -/
theorem hasSum_modStruveLCore (ν w : ℂ) :
    HasSum (fun m : ℕ ↦ w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      (modStruveLCore ν w) :=
  (hasSum_regularizedHGFun (by simp) w).congr_fun fun m ↦ by
    rw [regularizedHGFunCoeff_modStruveLCore, div_eq_inv_mul]

/-- Series evaluation of `Complex.modStruveLCore ν w` as a `tsum` over `ℕ`. -/
theorem modStruveLCore_eq_tsum (ν w : ℂ) :
    modStruveLCore ν w =
      ∑' m : ℕ, w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) :=
  (hasSum_modStruveLCore ν w).tsum_eq.symm

/-- `Complex.modStruveLCore ν` is complex-analytic at every `w : ℂ`. -/
@[fun_prop]
theorem analyticAt_modStruveLCore (ν w : ℂ) : AnalyticAt ℂ (modStruveLCore ν) w :=
  analyticAt_regularizedHGFun_of_card_le (by simp) w

/-- `Complex.modStruveLCore ν` is entire (`AnalyticOnNhd ℂ _ univ`). -/
@[fun_prop]
theorem analyticOnNhd_modStruveLCore (ν : ℂ) : AnalyticOnNhd ℂ (modStruveLCore ν) univ :=
  analyticOnNhd_regularizedHGFun_of_card_le (by simp)

/-- `Complex.modStruveLCore ν` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_modStruveLCore (ν : ℂ) : Differentiable ℂ (modStruveLCore ν) :=
  fun w ↦ (analyticAt_modStruveLCore ν w).differentiableAt

/-- Termwise power-series expansion of `deriv (Complex.modStruveLCore ν) w` for all `ν, w : ℂ`. -/
theorem hasSum_deriv_modStruveLCore (ν w : ℂ) :
    HasSum (fun m : ℕ ↦ ((m : ℂ) + 1) * w ^ m /
      (Gamma ((m : ℂ) + 5 / 2) * Gamma ((m : ℂ) + ν + 5 / 2)))
      (deriv (modStruveLCore ν) w) :=
  (hasSum_deriv_regularizedHGFun (a := {1}) (b := {3 / 2, ν + 3 / 2}) (by simp) w).congr_fun
    fun m ↦ by
      rw [regularizedHGFunCoeff_modStruveLCore,
        show ((m + 1 : ℕ) : ℂ) + 3 / 2 = (m : ℂ) + 5 / 2 by push_cast; ring,
        show ((m + 1 : ℕ) : ℂ) + ν + 3 / 2 = (m : ℂ) + ν + 5 / 2 by push_cast; ring,
        div_eq_mul_inv]
      ring

private lemma hasSum_mul_deriv_modStruveLCore (ν w : ℂ) :
    HasSum (fun m : ℕ ↦ (m : ℂ) * w ^ m /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      (w * deriv (modStruveLCore ν) w) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  refine ((hasSum_deriv_modStruveLCore ν w).mul_left w).congr_fun fun k ↦ ?_
  rw [pow_succ, show ((k + 1 : ℕ) : ℂ) + 3 / 2 = (k : ℂ) + 5 / 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℂ) + ν + 3 / 2 = (k : ℂ) + ν + 5 / 2 by push_cast; ring]
  push_cast; ring

private lemma self_div_Gamma_add_one (s : ℂ) : s / Gamma (s + 1) = (Gamma s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_div, Gamma_zero, inv_zero]
  · rw [Gamma_add_one s hs, div_mul_cancel_left₀ hs]

/-- Order-lowering differential identity `(ν + 1 / 2) Φ_ν(w) + w Φ_ν'(w) = Φ_{ν - 1}(w)` for the
complex entire core `Complex.modStruveLCore` (`ν, w : ℂ`). -/
theorem modStruveLCore_lowering (ν w : ℂ) :
    (ν + 1 / 2) * modStruveLCore ν w + w * deriv (modStruveLCore ν) w =
      modStruveLCore (ν - 1) w := by
  refine (((hasSum_modStruveLCore ν w).mul_left (ν + 1 / 2)).add
    (hasSum_mul_deriv_modStruveLCore ν w)).unique
    ((hasSum_modStruveLCore (ν - 1) w).congr_fun fun m ↦ ?_)
  have hs : ((m : ℂ) + ν + 1 / 2) / Gamma ((m : ℂ) + ν + 3 / 2) =
      (Gamma ((m : ℂ) + (ν - 1) + 3 / 2))⁻¹ := by
    rw [show (m : ℂ) + ν + 3 / 2 = ((m : ℂ) + ν + 1 / 2) + 1 by ring, self_div_Gamma_add_one,
      show (m : ℂ) + (ν - 1) + 3 / 2 = (m : ℂ) + ν + 1 / 2 by ring]
  calc (ν + 1 / 2) * (w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) +
        (m : ℂ) * w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))
      = w ^ m / Gamma ((m : ℂ) + 3 / 2) *
          (((m : ℂ) + ν + 1 / 2) / Gamma ((m : ℂ) + ν + 3 / 2)) := by ring
    _ = w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + (ν - 1) + 3 / 2)) := by
        rw [hs, div_mul_eq_div_div, ← div_eq_mul_inv]

/-- Order-raising differential identity
`(1 / 2) Φ_ν(w) + w Φ_ν'(w) = (√π * Γ(ν + 3 / 2))⁻¹ + w Φ_{ν + 1}(w)` for the complex entire core
`Complex.modStruveLCore` (`ν, w : ℂ`). -/
theorem modStruveLCore_raising (ν w : ℂ) :
    (1 / 2 : ℂ) * modStruveLCore ν w + w * deriv (modStruveLCore ν) w =
      ((√π : ℂ) * Gamma (ν + 3 / 2))⁻¹ + w * modStruveLCore (ν + 1) w := by
  have hsimp : HasSum (fun m : ℕ ↦ w ^ m /
      (Gamma ((m : ℂ) + 1 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      ((1 / 2 : ℂ) * modStruveLCore ν w + w * deriv (modStruveLCore ν) w) := by
    refine (((hasSum_modStruveLCore ν w).mul_left (1 / 2 : ℂ)).add
      (hasSum_mul_deriv_modStruveLCore ν w)).congr_fun fun m ↦ ?_
    have hs : ((m : ℂ) + 1 / 2) / Gamma ((m : ℂ) + 3 / 2) = (Gamma ((m : ℂ) + 1 / 2))⁻¹ := by
      rw [show (m : ℂ) + 3 / 2 = ((m : ℂ) + 1 / 2) + 1 by ring, self_div_Gamma_add_one]
    exact (calc (1 / 2 : ℂ) * (w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) +
          (m : ℂ) * w ^ m / (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))
        = w ^ m / Gamma ((m : ℂ) + ν + 3 / 2) *
            (((m : ℂ) + 1 / 2) / Gamma ((m : ℂ) + 3 / 2)) := by ring
      _ = w ^ m / (Gamma ((m : ℂ) + 1 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) := by
          rw [hs, ← div_eq_mul_inv, div_mul_eq_div_div, div_right_comm]).symm
  have hshift := (hasSum_nat_add_iff' 1).mpr hsimp
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_add, one_div] at hshift
  have hg12 : Gamma (1 / 2 : ℂ) = (√π : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Gamma_ofReal,
      Real.Gamma_one_half_eq]
  rw [show (2⁻¹ : ℂ) = 1 / 2 by norm_num, hg12] at hshift
  have htail : HasSum (fun k : ℕ ↦ w ^ (k + 1) /
      (Gamma (((k + 1 : ℕ) : ℂ) + 1 / 2) * Gamma (((k + 1 : ℕ) : ℂ) + ν + 3 / 2)))
      (w * modStruveLCore (ν + 1) w) :=
    ((hasSum_modStruveLCore (ν + 1) w).mul_left w).congr_fun fun k ↦ by
      rw [pow_succ, show ((k + 1 : ℕ) : ℂ) + 1 / 2 = (k : ℂ) + 3 / 2 by push_cast; ring,
        show ((k + 1 : ℕ) : ℂ) + ν + 3 / 2 = (k : ℂ) + (ν + 1) + 3 / 2 by push_cast; ring]
      ring
  linear_combination hshift.unique htail

/-- Contiguous identity
`ν Φ_ν(w) = Φ_{ν - 1}(w) - w Φ_{ν + 1}(w) - (√π * Γ(ν + 3 / 2))⁻¹` for the complex entire core
`Complex.modStruveLCore` (`ν, w : ℂ`). -/
theorem mul_modStruveLCore (ν w : ℂ) :
    ν * modStruveLCore ν w =
      modStruveLCore (ν - 1) w - w * modStruveLCore (ν + 1) w -
        ((√π : ℂ) * Gamma (ν + 3 / 2))⁻¹ := by
  linear_combination modStruveLCore_lowering ν w - modStruveLCore_raising ν w

private lemma hasSum_modStruveL_of_ne_zero (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun m : ℕ ↦ (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      ((z / 2) ^ (ν + 1) * modStruveLCore ν ((z / 2) ^ 2)) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  refine ((hasSum_modStruveLCore ν ((z / 2) ^ 2)).mul_left ((z / 2) ^ (ν + 1))).congr_fun fun m ↦ ?_
  rw [show 2 * (m : ℂ) + ν + 1 = (ν + 1) + ((2 * m : ℕ) : ℂ) by push_cast; ring,
    cpow_add (ν + 1) ((2 * m : ℕ) : ℂ) hz2, cpow_natCast, pow_mul]; ring

/-- Unconditional convergence of the power series defining `Complex.modStruveL ν z`. -/
theorem hasSum_modStruveL (ν z : ℂ) :
    HasSum (fun m : ℕ ↦ (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) (modStruveL ν z) := by
  rw [modStruveL_def]; refine Summable.hasSum ?_
  rcases eq_or_ne z 0 with rfl | hz
  · let s : Set ℕ := {m : ℕ | (0 / 2 : ℂ) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) ≠ 0}
    have hsub : s.Subsingleton := fun m₁ hm₁ m₂ hm₂ ↦ by
      have he (m : ℕ) (hm : m ∈ s) : 2 * (m : ℂ) + ν + 1 = 0 := by
        by_contra hne; exact hm (by simp [zero_div, zero_cpow hne])
      exact Nat.cast_injective (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
        (by linear_combination he m₁ hm₁ - he m₂ hm₂))
    exact summable_of_ne_finset_zero (s := hsub.finite.toFinset) fun m hm ↦ by
      by_contra hne; exact hm (hsub.finite.mem_toFinset.mpr hne)
  · exact (hasSum_modStruveL_of_ne_zero ν hz).summable

/-- Factorization `L_ν(z) = (z / 2)^(ν + 1) * Φ_ν((z / 2)^2)` for `z ≠ 0`. -/
theorem modStruveL_eq_cpow_mul_core (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modStruveL ν z = (z / 2) ^ (ν + 1) * modStruveLCore ν ((z / 2) ^ 2) :=
  (hasSum_modStruveL ν z).unique (hasSum_modStruveL_of_ne_zero ν hz)

/-- Global factorization `L_n(z) = (z / 2)^(n + 1) * Φ_n((z / 2)^2)` for integer orders `n ≥ -1`
and all `z : ℂ` (including `z = 0`). -/
theorem modStruveL_int_eq_pow_mul_core {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    modStruveL (n : ℂ) z = (z / 2) ^ (n + 1).toNat * modStruveLCore (n : ℂ) ((z / 2) ^ 2) := by
  set k : ℕ := (n + 1).toNat
  have hk : ((k : ℤ) : ℂ) = (n : ℂ) + 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  refine (hasSum_modStruveL (n : ℂ) z).unique
    (((hasSum_modStruveLCore (n : ℂ) ((z / 2) ^ 2)).mul_left ((z / 2) ^ k)).congr_fun fun m ↦ ?_)
  rw [show 2 * (m : ℂ) + (n : ℂ) + 1 = ((2 * m + k : ℕ) : ℂ) by push_cast; linear_combination -hk,
    cpow_natCast, pow_add, pow_mul]; ring

/-- Global factorization `L_0(z) = (z / 2) * Φ_0((z / 2)^2)` on `ℂ`. -/
theorem modStruveL_zero_eq_mul_core (z : ℂ) :
    modStruveL 0 z = (z / 2) * modStruveLCore 0 ((z / 2) ^ 2) := by
  simpa using modStruveL_int_eq_pow_mul_core (n := 0) (by omega) z

/-- Global factorization `L_{-1}(z) = Φ_{-1}((z / 2)^2)` on `ℂ`. -/
theorem modStruveL_neg_one_eq_core (z : ℂ) :
    modStruveL (-1) z = modStruveLCore (-1) ((z / 2) ^ 2) := by
  simpa using modStruveL_int_eq_pow_mul_core (n := -1) le_rfl z

/-- `Complex.modStruveL ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem analyticAt_modStruveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (modStruveL ν) z := by
  have h1 : AnalyticAt ℂ (fun w ↦ (w / 2) ^ (ν + 1)) z :=
    (analyticAt_id.div analyticAt_const two_ne_zero).cpow analyticAt_const
      (by simpa [slitPlane] using hz)
  have h2 : AnalyticAt ℂ (fun w ↦ modStruveLCore ν ((w / 2) ^ 2)) z :=
    (analyticAt_modStruveLCore ν _).comp
      ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2)
  refine (h1.mul h2).congr ?_
  filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hz)] with w hw
  exact (modStruveL_eq_cpow_mul_core ν hw).symm

/-- `Complex.modStruveL ν` is complex-analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_modStruveL (ν : ℂ) : AnalyticOnNhd ℂ (modStruveL ν) slitPlane :=
  fun _ hz ↦ analyticAt_modStruveL ν hz

/-- For every integer `n ≥ -1`, `Complex.modStruveL n` is entire on `ℂ`. -/
theorem analyticAt_modStruveL_int_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    AnalyticAt ℂ (modStruveL n) z := by
  rw [funext (modStruveL_int_eq_pow_mul_core hn)]
  exact ((analyticAt_id.div analyticAt_const two_ne_zero).pow _).mul
    ((analyticAt_modStruveLCore (n : ℂ) _).comp
      ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2))

end Complex

/-! ### Real modified Struve function `Real.modStruveL`, series, origin values, and parity -/

namespace Real

/-- The real modified Struve function `L_ν(x) = (Complex.modStruveL ν x).re`. -/
@[pp_nodot]
def modStruveL (ν x : ℝ) : ℝ := (Complex.modStruveL (ν : ℂ) (x : ℂ)).re

/-- Unfolds `Real.modStruveL` to `(Complex.modStruveL (ν : ℂ) (x : ℂ)).re`. -/
theorem modStruveL_def (ν x : ℝ) :
    modStruveL ν x = (Complex.modStruveL (ν : ℂ) (x : ℂ)).re := by rfl

/-- Along the real axis, `(Complex.modStruveL ν x).re` coincides with `Real.modStruveL ν x`. -/
@[simp, grind =]
theorem _root_.Complex.modStruveL_ofReal_re (ν x : ℝ) :
    (Complex.modStruveL (ν : ℂ) (x : ℂ)).re = modStruveL ν x := by rfl

private def realModStruveLCore (ν u : ℝ) : ℝ := (Complex.modStruveLCore (ν : ℂ) (u : ℂ)).re

private lemma hasSum_ofReal_modStruveLCore (ν u : ℝ) :
    HasSum (fun m : ℕ ↦ ((u ^ m /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)) : ℝ) : ℂ))
      (Complex.modStruveLCore (ν : ℂ) (u : ℂ)) :=
  (Complex.hasSum_modStruveLCore (ν : ℂ) (u : ℂ)).congr_fun fun _ ↦ by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal]; push_cast; rfl

private lemma ofReal_realModStruveLCore (ν u : ℝ) :
    (realModStruveLCore ν u : ℂ) = Complex.modStruveLCore (ν : ℂ) (u : ℂ) :=
  Complex.ext rfl ((Complex.hasSum_im (hasSum_ofReal_modStruveLCore ν u)).unique
    (by simpa only [Complex.ofReal_im] using hasSum_zero)).symm

private lemma hasSum_realModStruveLCore (ν u : ℝ) :
    HasSum (fun m : ℕ ↦ u ^ m / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)))
      (realModStruveLCore ν u) := by
  simpa only [realModStruveLCore, Complex.ofReal_re] using
    Complex.hasSum_re (hasSum_ofReal_modStruveLCore ν u)

private lemma realModStruveLCore_zero (ν : ℝ) :
    realModStruveLCore ν 0 = (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ := by
  refine (hasSum_realModStruveLCore ν 0).unique ?_
  convert hasSum_ite_eq 0 (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ using 1
  ext m; rcases Nat.eq_zero_or_pos m with rfl | hm <;>
    [simp [one_div]; simp [hm.ne', zero_pow hm.ne']]

private lemma contDiff_realModStruveLCore (ν : ℝ) : ContDiff ℝ ∞ (realModStruveLCore ν) :=
  Complex.reCLM.contDiff.comp (((Complex.analyticOnNhd_regularizedHGFun_of_card_le
    (a := {1}) (b := {3 / 2, (ν : ℂ) + 3 / 2}) (by simp)).contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

private lemma ofReal_modStruveL_int_eq {n : ℤ} (hn : -1 ≤ n) (x : ℝ) :
    Complex.modStruveL (n : ℂ) (x : ℂ) =
      (((x / 2) ^ (n + 1).toNat * realModStruveLCore n ((x / 2) ^ 2) : ℝ) : ℂ) := by
  rw [Complex.modStruveL_int_eq_pow_mul_core hn, Complex.ofReal_mul, ofReal_realModStruveLCore]
  push_cast; rfl

private lemma modStruveL_zero_eq_mul_realCore (x : ℝ) :
    modStruveL 0 x = (x / 2) * realModStruveLCore 0 ((x / 2) ^ 2) := by
  simpa [modStruveL_def] using congrArg Complex.re (ofReal_modStruveL_int_eq (n := 0) (by omega) x)

private lemma modStruveL_neg_one_eq_realCore (x : ℝ) :
    modStruveL (-1) x = realModStruveLCore (-1) ((x / 2) ^ 2) := by
  simpa [modStruveL_def] using congrArg Complex.re (ofReal_modStruveL_int_eq (n := -1) le_rfl x)

/-- Global real-axis compatibility at integer orders `n ≥ -1`: for every `x : ℝ`,
`(Real.modStruveL n x : ℂ) = Complex.modStruveL n x`. -/
theorem ofReal_modStruveL_int_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) (x : ℝ) :
    (modStruveL n x : ℂ) = Complex.modStruveL n x := by
  rw [modStruveL_def, Complex.ofReal_intCast, ofReal_modStruveL_int_eq hn x, Complex.ofReal_re]

/-- Global real-axis compatibility `(Real.modStruveL 0 x : ℂ) = Complex.modStruveL 0 x` on `ℝ`. -/
theorem ofReal_modStruveL_zero (x : ℝ) :
    (modStruveL 0 x : ℂ) = Complex.modStruveL 0 x := by
  simpa using ofReal_modStruveL_int_of_ge_neg_one (n := 0) (by omega) x

/-- Global real-axis compatibility `(Real.modStruveL (-1) x : ℂ) = Complex.modStruveL (-1) x` on
`ℝ`. -/
theorem ofReal_modStruveL_neg_one (x : ℝ) :
    (modStruveL (-1) x : ℂ) = Complex.modStruveL (-1) x := by
  simpa using ofReal_modStruveL_int_of_ge_neg_one (n := -1) le_rfl x

/-- Global vanishing of `(Complex.modStruveL 0 x).im` for every `x : ℝ`. -/
@[simp, grind =]
theorem _root_.Complex.modStruveL_zero_ofReal_im (x : ℝ) :
    (Complex.modStruveL 0 (x : ℂ)).im = 0 := by
  rw [← ofReal_modStruveL_zero, Complex.ofReal_im]

/-- Global vanishing of `(Complex.modStruveL (-1) x).im` for every `x : ℝ`. -/
@[simp, grind =]
theorem _root_.Complex.modStruveL_neg_one_ofReal_im (x : ℝ) :
    (Complex.modStruveL (-1) (x : ℂ)).im = 0 := by
  rw [← ofReal_modStruveL_neg_one, Complex.ofReal_im]

private lemma hasSum_ofReal_modStruveL_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun m : ℕ ↦ (((x / 2) ^ (2 * (m : ℝ) + ν + 1) /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)) : ℝ) : ℂ))
      (Complex.modStruveL (ν : ℂ) (x : ℂ)) :=
  (Complex.hasSum_modStruveL (ν : ℂ) (x : ℂ)).congr_fun fun _ ↦ by
    rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity : 0 ≤ x / 2), Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]; push_cast; rfl

/-- Real-axis compatibility: for `0 ≤ x`, `(Real.modStruveL ν x : ℂ) = Complex.modStruveL ν x`. -/
theorem ofReal_modStruveL_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (modStruveL ν x : ℂ) = Complex.modStruveL ν x :=
  Complex.ext (by simp) ((Complex.hasSum_im (hasSum_ofReal_modStruveL_of_nonneg ν hx)).unique
    (by simpa only [Complex.ofReal_im] using hasSum_zero)).symm

/-- Power-series expansion of `Real.modStruveL ν x` on `[0, ∞)`. -/
theorem hasSum_modStruveL (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun m : ℕ ↦ (x / 2) ^ (2 * (m : ℝ) + ν + 1) /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2))) (modStruveL ν x) := by
  simpa only [Complex.ofReal_re, Complex.modStruveL_ofReal_re] using
    Complex.hasSum_re (hasSum_ofReal_modStruveL_of_nonneg ν hx)

/-- Globally convergent Maclaurin series of `Real.modStruveL 0 x` for all `x : ℝ`. -/
theorem hasSum_modStruveL_zero (x : ℝ) :
    HasSum (fun m : ℕ ↦ (x / 2) ^ (2 * m + 1) / Gamma ((m : ℝ) + 3 / 2) ^ 2) (modStruveL 0 x) := by
  rw [modStruveL_zero_eq_mul_realCore]
  exact ((hasSum_realModStruveLCore 0 ((x / 2) ^ 2)).mul_left (x / 2)).congr_fun fun m ↦ by
    rw [add_zero, ← sq, pow_succ, pow_mul]; ring

/-- Globally convergent Maclaurin series of `Real.modStruveL (-1) x` for all `x : ℝ`. -/
theorem hasSum_modStruveL_neg_one (x : ℝ) :
    HasSum (fun m : ℕ ↦ (x / 2) ^ (2 * m) / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + 1 / 2)))
      (modStruveL (-1) x) := by
  rw [modStruveL_neg_one_eq_realCore]
  exact (hasSum_realModStruveLCore (-1) ((x / 2) ^ 2)).congr_fun fun m ↦ by
    rw [show (m : ℝ) + -1 + 3 / 2 = (m : ℝ) + 1 / 2 by ring, pow_mul]

/-- Origin vanishing `L_ν(0) = 0` for every real order `ν > -1`. -/
theorem modStruveL_zero_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) : modStruveL ν 0 = 0 :=
  (hasSum_modStruveL ν le_rfl).unique (hasSum_zero.congr_fun fun m ↦ by
    rw [zero_div, zero_rpow (by linarith [m.cast_nonneg (α := ℝ)] : 2 * (m : ℝ) + ν + 1 ≠ 0),
      zero_div])

/-- Origin evaluation `L_0(0) = 0`. -/
@[simp, grind =]
theorem modStruveL_zero_zero : modStruveL 0 0 = 0 := modStruveL_zero_of_gt_neg_one (by norm_num)

private lemma Gamma_three_halves_mul_Gamma_one_half :
    Gamma (3 / 2 : ℝ) * Gamma (1 / 2 : ℝ) = π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  calc 1 / 2 * √π * √π = (√π) ^ 2 / 2 := by ring
    _ = π / 2 := by rw [sq_sqrt pi_pos.le]

/-- Origin evaluation `L_{-1}(0) = 2 / π`. -/
@[simp, grind =]
theorem modStruveL_neg_one_zero : modStruveL (-1) 0 = 2 / π := by
  rw [modStruveL_neg_one_eq_realCore, zero_div, sq, mul_zero, realModStruveLCore_zero,
    show (-1 : ℝ) + 3 / 2 = 1 / 2 by ring, Gamma_three_halves_mul_Gamma_one_half, inv_div]

/-- Oddness `L_0(-x) = -L_0(x)` of `Real.modStruveL 0`. -/
@[simp, grind =]
theorem modStruveL_zero_neg (x : ℝ) : modStruveL 0 (-x) = -modStruveL 0 x := by
  rw [modStruveL_zero_eq_mul_realCore, modStruveL_zero_eq_mul_realCore,
    show (-x / 2) ^ 2 = (x / 2) ^ 2 by ring]; ring

/-- `Real.modStruveL 0` is an odd function on `ℝ`. -/
theorem odd_modStruveL_zero : Function.Odd (modStruveL 0) := modStruveL_zero_neg

/-- Evenness `L_{-1}(-x) = L_{-1}(x)` of `Real.modStruveL (-1)`. -/
@[simp, grind =]
theorem modStruveL_neg_one_neg (x : ℝ) : modStruveL (-1) (-x) = modStruveL (-1) x := by
  rw [modStruveL_neg_one_eq_realCore, modStruveL_neg_one_eq_realCore,
    show (-x / 2) ^ 2 = (x / 2) ^ 2 by ring]

/-- `Real.modStruveL (-1)` is an even function on `ℝ`. -/
theorem even_modStruveL_neg_one : Function.Even (modStruveL (-1)) := modStruveL_neg_one_neg

/-! ### Poisson-type hyperbolic integral representations (DLMF 11.5.2) -/

private lemma image_sin_sq_Ioo : (fun θ : ℝ ↦ sin θ ^ 2) '' Ioo 0 (π / 2) = Ioo 0 1 := by
  ext u; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨θ, ⟨h0, hpi⟩, hθu⟩ ↦ ?_, fun ⟨hu0, hu1⟩ ↦ ?_⟩
  · have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hs1 : sin θ < 1 := sin_pi_div_two ▸
      strictMonoOn_sin ⟨by linarith, hpi.le⟩ ⟨by linarith, le_rfl⟩ hpi
    exact hθu ▸ ⟨by positivity, by nlinarith⟩
  · have hlt : √u < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hu0.le hu1
    exact ⟨arcsin √u, ⟨arcsin_pos.mpr (sqrt_pos.mpr hu0), arcsin_lt_pi_div_two.mpr hlt⟩,
      by rw [sin_arcsin (by linarith [sqrt_nonneg u]) hlt.le, sq_sqrt hu0.le]⟩

private lemma injOn_sin_sq_Ioo : InjOn (fun θ : ℝ ↦ sin θ ^ 2) (Ioo 0 (π / 2)) := fun θ₁ h₁ θ₂ h₂ ↦
  let hs1 := sin_pos_of_pos_of_lt_pi h₁.1 (by linarith [h₁.2, pi_pos])
  let hs2 := sin_pos_of_pos_of_lt_pi h₂.1 (by linarith [h₂.2, pi_pos])
  fun _ ↦ strictMonoOn_sin.injOn ⟨by linarith [h₁.1, pi_pos], h₁.2.le⟩
    ⟨by linarith [h₂.1, pi_pos], h₂.2.le⟩ (by nlinarith [sq_nonneg (sin θ₁ - sin θ₂)])

private lemma abs_deriv_sin_sq_smul_beta (m : ℕ) (ν : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    |2 * sin θ * cos θ| •
        ((sin θ ^ 2) ^ (ν + 1 / 2 - 1) * (1 - sin θ ^ 2) ^ ((m : ℝ) + 1 - 1)) =
      2 * (cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hpow : sin θ * (sin θ ^ 2) ^ (ν + 1 / 2 - 1) = sin θ ^ (2 * ν) := by
    rw [← rpow_two, ← rpow_mul hs.le]; nth_rw 1 [← rpow_one (sin θ)]
    rw [← rpow_add hs, show 1 + 2 * (ν + 1 / 2 - 1) = 2 * ν by ring]
  have hcos : (1 - sin θ ^ 2) ^ ((m : ℝ) + 1 - 1) = cos θ ^ (2 * m) := by
    rw [add_sub_cancel_right, rpow_natCast,
      show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ], ← pow_mul]
  rw [smul_eq_mul, abs_of_pos (by positivity), hcos]
  calc 2 * sin θ * cos θ * ((sin θ ^ 2) ^ (ν + 1 / 2 - 1) * cos θ ^ (2 * m))
      = 2 * (cos θ ^ (2 * m) * cos θ) * (sin θ * (sin θ ^ 2) ^ (ν + 1 / 2 - 1)) := by ring
    _ = 2 * (cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)) := by rw [← pow_succ, hpow, mul_assoc]

private lemma hasDerivWithinAt_sin_sq_Ioo (θ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ sin t ^ 2) (2 * sin θ * cos θ) (Ioo 0 (π / 2)) θ :=
  (((hasDerivAt_sin θ).pow 2).congr_deriv (by ring)).hasDerivWithinAt

/-- Lebesgue integrability of the trigonometric Beta moment
`θ ↦ (cos θ)^(2 * m + 1) * (sin θ)^(2 * ν)` on `(0, π / 2)` for `m : ℕ` and `-1 / 2 < ν`. -/
theorem integrableOn_cos_pow_odd_mul_sin_rpow (m : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun θ : ℝ ↦ cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)) (Ioo 0 (π / 2)) := by
  have hbeta : IntegrableOn
      (fun u : ℝ ↦ u ^ (ν + 1 / 2 - 1) * (1 - u) ^ ((m : ℝ) + 1 - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by positivity⟩
  rw [← image_sin_sq_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_sin_sq_Ioo θ) injOn_sin_sq_Ioo] at hbeta
  have h2 : IntegrableOn
      (fun θ : ℝ ↦ 2⁻¹ * (2 * (cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)))) (Ioo 0 (π / 2)) :=
    (hbeta.congr_fun (fun θ hθ ↦ abs_deriv_sin_sq_smul_beta m ν hθ)
      measurableSet_Ioo).const_mul (2⁻¹ : ℝ)
  exact h2.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo

/-- Exact evaluation of the trigonometric Beta moment
`∫ θ in Ioo 0 (π / 2), (cos θ)^(2 * m + 1) * (sin θ)^(2 * ν)` for `m : ℕ` and `-1 / 2 < ν`. -/
theorem integral_cos_pow_odd_mul_sin_rpow (m : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ θ in Ioo 0 (π / 2), cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν) =
      (m ! : ℝ) * Gamma (ν + 1 / 2) / (2 * Gamma ((m : ℝ) + ν + 3 / 2)) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_sin_sq_Ioo θ) injOn_sin_sq_Ioo
    (fun u : ℝ ↦ u ^ (ν + 1 / 2 - 1) * (1 - u) ^ ((m : ℝ) + 1 - 1))
  rw [image_sin_sq_Ioo, setIntegral_congr_fun measurableSet_Ioo
    (fun θ hθ ↦ abs_deriv_sin_sq_smul_beta m ν hθ), integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by positivity),
    ProbabilityTheory.beta, Gamma_nat_eq_factorial,
    show ν + 1 / 2 + ((m : ℝ) + 1) = (m : ℝ) + ν + 3 / 2 by ring] at hsub
  calc ∫ θ in Ioo 0 (π / 2), cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)
      = (2 * ∫ θ in Ioo 0 (π / 2), cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)) / 2 := by ring
    _ = Gamma (ν + 1 / 2) * (m ! : ℝ) / Gamma ((m : ℝ) + ν + 3 / 2) / 2 := by rw [← hsub]
    _ = (m ! : ℝ) * Gamma (ν + 1 / 2) / (2 * Gamma ((m : ℝ) + ν + 3 / 2)) := by ring

private lemma factorial_div_two_mul_add_one_factorial (m : ℕ) :
    (m ! : ℝ) / ((2 * m + 1)! : ℝ) = √π / ((2 : ℝ) ^ (2 * m + 1) * Gamma ((m : ℝ) + 3 / 2)) := by
  have h := Gamma_nat_add_half_eq_factorial (m + 1)
  rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ m, pow_succ 4 m,
    show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num] at h
  set g : ℝ := Gamma ((m : ℝ) + 3 / 2)
  have hg : g ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  push_cast at h; rw [eq_div_iff (by positivity)] at h
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) hg), pow_succ (2 : ℝ) (2 * m)]
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (by positivity : (m : ℝ) + 1 ≠ 0))
    (by linear_combination h)

private lemma factorial_div_two_mul_factorial (m : ℕ) :
    (m ! : ℝ) / ((2 * m)! : ℝ) = √π / ((2 : ℝ) ^ (2 * m) * Gamma ((m : ℝ) + 1 / 2)) := by
  have h := Gamma_nat_add_half_eq_factorial m
  set g : ℝ := Gamma ((m : ℝ) + 1 / 2)
  have hg : g ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num,
    eq_div_iff (by positivity)] at h
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) hg)]; linarith

/-- Integrability of the Poisson integrand `θ ↦ sinh (x * cos θ) * (sin θ) ^ (2 * ν)` on
`(0, π / 2)` for `-1 / 2 < ν` and all `x : ℝ`. -/
theorem integrableOn_sinh_mul_cos_mul_sin_rpow {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ sinh (x * cos θ) * (sin θ) ^ (2 * ν)) (Ioo 0 (π / 2)) := by
  have hw := integrableOn_cos_pow_odd_mul_sin_rpow 0 hν
  simp only [mul_zero, zero_add, pow_one] at hw
  refine (hw.const_mul (sinh |x|)).mono'
    (((by fun_prop : Continuous fun θ : ℝ ↦ sinh (x * cos θ)).aestronglyMeasurable).mul
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsinh : |sinh (x * cos θ)| ≤ sinh |x| * cos θ := by
    rw [abs_sinh, abs_mul, abs_of_pos hc, sinh_eq_tsum, sinh_eq_tsum, ← tsum_mul_right]
    refine (hasSum_sinh (|x| * cos θ)).summable.tsum_le_tsum (fun m ↦ ?_)
      ((hasSum_sinh |x|).summable.mul_right _)
    rw [mul_pow, pow_succ, mul_div_right_comm]
    gcongr; exact mul_le_of_le_one_left hc.le (pow_le_one₀ hc.le (cos_le_one θ))
  rw [norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hs _)]
  exact (mul_le_mul_of_nonneg_right hsinh (rpow_pos_of_pos hs _).le).trans_eq (mul_assoc _ _ _)

private lemma hasSum_setIntegral_Ioo_of_le {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℕ → ℝ} {w : ℝ → ℝ}
    (hsum : Summable c) (hw : IntegrableOn w (Ioo 0 (π / 2)))
    (hmeas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Ioo 0 (π / 2))))
    (hle : ∀ m, ∀ θ ∈ Ioo 0 (π / 2), ‖F m θ‖ ≤ c m * w θ)
    (hlim : ∀ θ ∈ Ioo 0 (π / 2), HasSum (fun m ↦ F m θ) (g θ)) :
    HasSum (fun m ↦ ∫ θ in Ioo 0 (π / 2), F m θ) (∫ θ in Ioo 0 (π / 2), g θ) := by
  have hb : Integrable (fun θ ↦ ∑' m, c m * w θ) (volume.restrict (Ioo 0 (π / 2))) := by
    rw [show (fun θ ↦ ∑' m, c m * w θ) = fun θ ↦ (∑' m, c m) * w θ from funext fun _ ↦
      tsum_mul_right]
    exact hw.const_mul _
  exact hasSum_integral_of_dominated_convergence (fun m θ ↦ c m * w θ) hmeas
    (fun m ↦ eventually_of_mem (self_mem_ae_restrict measurableSet_Ioo) (hle m))
    (Eventually.of_forall fun _ ↦ hsum.mul_right _) hb
    (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioo) hlim)

/-- **Poisson hyperbolic integral representation** of `Real.modStruveL` (NIST DLMF 11.5.2). -/
theorem modStruveL_eq_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 ≤ x) :
    modStruveL ν x = 2 * (x / 2) ^ ν / (√π * Gamma (ν + 1 / 2)) *
      ∫ θ in Ioo 0 (π / 2), sinh (x * cos θ) * (sin θ) ^ (2 * ν) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [modStruveL_zero_of_gt_neg_one (by linarith)]; simp
  have hx2 : 0 < x / 2 := half_pos hx_pos
  have hw := integrableOn_cos_pow_odd_mul_sin_rpow 0 hν
  simp only [mul_zero, zero_add, pow_one] at hw
  have hdom := (hasSum_setIntegral_Ioo_of_le
    (F := fun m θ ↦ (x ^ (2 * m + 1) / (2 * m + 1)!) * (cos θ ^ (2 * m + 1) * sin θ ^ (2 * ν)))
    (c := fun m ↦ x ^ (2 * m + 1) / (2 * m + 1)!) (hasSum_sinh x).summable hw
    (fun m ↦ ((integrableOn_cos_pow_odd_mul_sin_rpow m hν).const_mul _).aestronglyMeasurable)
    (fun m θ hθ ↦ by
      have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
      have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
      have hcpow : cos θ ^ (2 * m + 1) ≤ cos θ := by
        rw [pow_succ]; exact mul_le_of_le_one_left hc.le (pow_le_one₀ hc.le (cos_le_one θ))
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr)
    (fun θ _ ↦ ((hasSum_sinh (x * cos θ)).mul_right (sin θ ^ (2 * ν))).congr_fun fun m ↦ by
      rw [mul_pow]; ring)).mul_left (2 * (x / 2) ^ ν / (√π * Gamma (ν + 1 / 2)))
  refine (hasSum_modStruveL ν hx_pos.le).unique (hdom.congr_fun fun m ↦ ?_)
  rw [integral_const_mul, integral_cos_pow_odd_mul_sin_rpow m hν]
  have hfac := factorial_div_two_mul_add_one_factorial m
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  set gν : ℝ := Gamma (ν + 1 / 2)
  set gmv : ℝ := Gamma ((m : ℝ) + ν + 3 / 2)
  have hGν : gν ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hpow : (x / 2) ^ ν * (x ^ (2 * m + 1) / (2 : ℝ) ^ (2 * m + 1)) =
      (x / 2) ^ (2 * (m : ℝ) + ν + 1) := by
    rw [← div_pow, ← rpow_natCast (x / 2) (2 * m + 1), ← rpow_add hx2]; congr 1; push_cast; ring
  rw [← hpow, show x ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) * ((m ! : ℝ) * gν / (2 * gmv)) =
    x ^ (2 * m + 1) * ((m ! : ℝ) / ((2 * m + 1)! : ℝ)) * gν / (2 * gmv) by ring, hfac]
  field_simp [hpi, hGν]

/-- Global integral representation `L_0(x) = (2 / π) * ∫ θ in Ioo 0 (π / 2), sinh (x * cos θ)`. -/
theorem modStruveL_zero_eq_integral (x : ℝ) :
    modStruveL 0 x = (2 / π) * ∫ θ in Ioo 0 (π / 2), sinh (x * cos θ) := by
  have hnonneg (y : ℝ) (hy : 0 ≤ y) :
      modStruveL 0 y = (2 / π) * ∫ θ in Ioo 0 (π / 2), sinh (y * cos θ) := by
    rw [modStruveL_eq_integral (by norm_num) hy]
    simp only [rpow_zero, mul_one, zero_add, Gamma_one_half_eq, mul_zero]
    rw [← sq, sq_sqrt pi_pos.le]
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by linarith)
    rw [modStruveL_zero_neg, show (∫ θ in Ioo 0 (π / 2), sinh (-x * cos θ)) =
      -∫ θ in Ioo 0 (π / 2), sinh (x * cos θ) by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
          rw [neg_mul, sinh_neg]] at h
    linarith

/-- Global interval-integral representation of `Real.modStruveL 0` on `0..(π / 2)`. -/
theorem modStruveL_zero_eq_intervalIntegral (x : ℝ) :
    modStruveL 0 x = (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), sinh (x * cos θ) := by
  rw [modStruveL_zero_eq_integral,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2), integral_Ioc_eq_integral_Ioo]

/-- Global integral representation
`L_{-1}(x) = (2 / π) * ∫ θ in Ioo 0 (π / 2), cos θ * cosh (x * cos θ)`. -/
theorem modStruveL_neg_one_eq_integral (x : ℝ) :
    modStruveL (-1) x = (2 / π) * ∫ θ in Ioo 0 (π / 2), cos θ * cosh (x * cos θ) := by
  have hw : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 (π / 2)) :=
    let _ : Fact (volume (Ioo 0 (π / 2)) < ⊤) := ⟨by simp⟩; integrable_const (1 : ℝ)
  have hdom := (hasSum_setIntegral_Ioo_of_le
    (F := fun m θ ↦ (x ^ (2 * m) / (2 * m)!) * cos θ ^ (2 * m + 1))
    (c := fun m ↦ |x| ^ (2 * m) / (2 * m)!) (hasSum_cosh |x|).summable hw
    (fun m ↦ (by fun_prop : Continuous fun θ : ℝ ↦
      (x ^ (2 * m) / (2 * m)!) * cos θ ^ (2 * m + 1)).aestronglyMeasurable)
    (fun m θ _ ↦ by
      rw [norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, Nat.abs_cast, mul_one]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one θ)))
    (fun θ _ ↦ ((hasSum_cosh (x * cos θ)).mul_left (cos θ)).congr_fun fun m ↦ by
      rw [mul_pow, pow_succ]; ring)).mul_left (2 / π)
  refine (hasSum_modStruveL_neg_one x).unique (hdom.congr_fun fun m ↦ ?_)
  have hint : ∫ θ in Ioo 0 (π / 2), cos θ ^ (2 * m + 1) =
      (m ! : ℝ) * √π / (2 * Gamma ((m : ℝ) + 3 / 2)) := by
    simpa only [mul_zero, rpow_zero, mul_one, zero_add, add_zero, Gamma_one_half_eq] using
      integral_cos_pow_odd_mul_sin_rpow m (ν := 0) (by norm_num)
  rw [integral_const_mul, hint]
  set g1 : ℝ := Gamma ((m : ℝ) + 3 / 2); set g2 : ℝ := Gamma ((m : ℝ) + 1 / 2)
  have hfac : (m ! : ℝ) / ((2 * m)! : ℝ) = √π / ((2 : ℝ) ^ (2 * m) * g2) :=
    factorial_div_two_mul_factorial m
  have hsq : √π * √π = π := by rw [← sq, sq_sqrt pi_pos.le]
  rw [show 2 / π * (x ^ (2 * m) / ((2 * m)! : ℝ) * ((m ! : ℝ) * √π / (2 * g1))) =
    x ^ (2 * m) * ((m ! : ℝ) / ((2 * m)! : ℝ)) * √π / (π * g1) by ring, hfac, div_pow,
    show x ^ (2 * m) * (√π / ((2 : ℝ) ^ (2 * m) * g2)) * √π / (π * g1) =
      x ^ (2 * m) * (√π * √π) / (π * ((2 : ℝ) ^ (2 * m) * (g1 * g2))) by ring, hsq]
  field_simp [pi_ne_zero]

/-- Global interval-integral representation of `Real.modStruveL (-1)` on `0..(π / 2)`. -/
theorem modStruveL_neg_one_eq_intervalIntegral (x : ℝ) :
    modStruveL (-1) x = (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), cos θ * cosh (x * cos θ) := by
  rw [modStruveL_neg_one_eq_integral,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2), integral_Ioc_eq_integral_Ioo]

/-! ### Positivity, reduction to `Real.besselI` at negative half-integers, and sharpness -/

/-- Global lower bound `2 / π ≤ L_{-1}(x)` for every `x : ℝ`. -/
theorem two_div_pi_le_modStruveL_neg_one (x : ℝ) : 2 / π ≤ modStruveL (-1) x := by
  have h0 : (x / 2) ^ (2 * 0) / (Gamma ((0 : ℕ) + 3 / 2) * Gamma ((0 : ℕ) + 1 / 2)) = 2 / π := by
    simp only [mul_zero, pow_zero, Nat.cast_zero, zero_add, Gamma_three_halves_mul_Gamma_one_half]
    field_simp [pi_ne_zero]
  rw [← h0]; refine le_hasSum (hasSum_modStruveL_neg_one x) 0 fun m _ ↦ ?_
  have h1 := Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) + 3 / 2)
  have h2 := Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) + 1 / 2)
  rw [pow_mul]; positivity

/-- Global strict positivity `0 < L_{-1}(x)` for every `x : ℝ`. -/
theorem modStruveL_neg_one_pos (x : ℝ) : 0 < modStruveL (-1) x :=
  (div_pos two_pos pi_pos).trans_le (two_div_pi_le_modStruveL_neg_one x)

/-- Strict positivity `0 < L_ν(x)` for `-3 / 2 < ν` and `0 < x`. -/
theorem modStruveL_pos {ν x : ℝ} (hν : -3 / 2 < ν) (hx : 0 < x) : 0 < modStruveL ν x := by
  have hterm (m : ℕ) : 0 < (x / 2) ^ (2 * (m : ℝ) + ν + 1) /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)) := by
    have hG1 := Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) + 3 / 2)
    have hG2 := Gamma_pos_of_pos (by linarith [m.cast_nonneg (α := ℝ)] : 0 < (m : ℝ) + ν + 3 / 2)
    have hx2 : 0 < x / 2 := half_pos hx
    positivity
  exact hasSum_lt (f := 0) (i := 0) (fun m ↦ (hterm m).le) (hterm 0) hasSum_zero
    (hasSum_modStruveL ν hx.le)

/-- **Reduction to modified Bessel functions at negative half-integer orders** (NIST DLMF 11.2.6):
for every `n : ℕ` and `0 ≤ x`, `L_{-n - 1/2}(x) = I_{n + 1/2}(x)`. -/
theorem modStruveL_neg_nat_sub_half (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    modStruveL (-(n : ℝ) - 1 / 2) x = besselI ((n : ℝ) + 1 / 2) x := by
  have hsum := (hasSum_nat_add_iff' n).mpr (hasSum_modStruveL (-(n : ℝ) - 1 / 2) hx)
  have hinit : ∑ m ∈ Finset.range n,
      (x / 2) ^ (2 * (m : ℝ) + (-(n : ℝ) - 1 / 2) + 1) /
        (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + (-(n : ℝ) - 1 / 2) + 3 / 2)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hcast : ((n - 1 - m : ℕ) : ℝ) + ((m : ℝ) + 1) = (n : ℝ) := by
      exact_mod_cast (show (n - 1 - m : ℕ) + (m + 1) = n by omega)
    rw [show (m : ℝ) + (-(n : ℝ) - 1 / 2) + 3 / 2 = -((n - 1 - m : ℕ) : ℝ) by linarith,
      Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  rw [hinit, sub_zero] at hsum
  refine hsum.unique ((hasSum_besselI ((n : ℝ) + 1 / 2) x).congr_fun fun j ↦ ?_)
  have hg2 : Gamma (((j + n : ℕ) : ℝ) + (-(n : ℝ) - 1 / 2) + 3 / 2) = (j ! : ℝ) := by
    rw [show ((j + n : ℕ) : ℝ) + (-(n : ℝ) - 1 / 2) + 3 / 2 = (j : ℝ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  rw [show 2 * ((j + n : ℕ) : ℝ) + (-(n : ℝ) - 1 / 2) + 1 =
        2 * (j : ℝ) + ((n : ℝ) + 1 / 2) by push_cast; ring,
    show ((j + n : ℕ) : ℝ) + 3 / 2 = (j : ℝ) + ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
    hg2, mul_comm (Gamma _)]

/-- Explicit closed form `L_{-1/2}(x) = √(2 / (π * x)) * sinh x` for `0 < x`. -/
theorem modStruveL_neg_one_half {x : ℝ} (hx : 0 < x) :
    modStruveL (-1 / 2) x = √(2 / (π * x)) * sinh x := by
  have h := modStruveL_neg_nat_sub_half 0 hx.le
  rwa [Nat.cast_zero, show -(0 : ℝ) - 1 / 2 = -1 / 2 by ring, zero_add, besselI_one_half hx] at h

/-- Boundary vanishing witness `L_{-3/2}(0) = 0` showing `0 < x` is needed in `modStruveL_pos`. -/
theorem modStruveL_neg_three_halves_zero : modStruveL (-3 / 2) 0 = 0 := by
  have h := modStruveL_neg_nat_sub_half 1 le_rfl (x := 0)
  rw [Nat.cast_one, show -(1 : ℝ) - 1 / 2 = -3 / 2 by ring, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring]
    at h
  simpa [besselI_zero] using h

private lemma modStruveL_eq_rpow_mul_core (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    modStruveL ν x = (x / 2) ^ (ν + 1) * realModStruveLCore ν ((x / 2) ^ 2) := by
  have hc := congrArg Complex.re
    (Complex.modStruveL_eq_cpow_mul_core (ν : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne'))
  have h1 : (((x : ℂ) / 2) ^ ((ν : ℂ) + 1)) = (((x / 2) ^ (ν + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (half_pos hx).le]; push_cast; rfl
  have h2 : Complex.modStruveLCore (ν : ℂ) (((x : ℂ) / 2) ^ 2) =
      (realModStruveLCore ν ((x / 2) ^ 2) : ℂ) := by
    rw [ofReal_realModStruveLCore]; push_cast; rfl
  rwa [Complex.modStruveL_ofReal_re, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re] at hc

/-- Small-argument power-rescaled limit
`(x / 2)^(-ν - 1) * L_ν(x) → (Γ(3 / 2) * Γ(ν + 3 / 2))⁻¹` as `x → 0⁺` for every `ν : ℝ`. -/
theorem tendsto_rpow_neg_mul_modStruveL_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ (x / 2) ^ (-ν - 1) * modStruveL ν x) (𝓝[>] 0)
      (𝓝 ((Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹)) := by
  have ht : Tendsto (fun x : ℝ ↦ realModStruveLCore ν ((x / 2) ^ 2)) (𝓝[>] 0)
      (𝓝 ((Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹)) := by
    have h0 : realModStruveLCore ν ((0 / 2) ^ 2) = (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ := by
      rw [zero_div, sq, mul_zero, realModStruveLCore_zero]
    rw [← h0]
    exact (((contDiff_realModStruveLCore ν).continuous.comp (by fun_prop)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
  rw [modStruveL_eq_rpow_mul_core ν hx, ← mul_assoc, ← rpow_add (half_pos hx),
    show -ν - 1 + (ν + 1) = 0 by ring, rpow_zero, one_mul]

/-- Negativity `Γ(ν + 3 / 2) < 0` on the order interval `-5 / 2 < ν < -3 / 2`. -/
theorem Gamma_add_three_halves_neg {ν : ℝ} (h1 : -5 / 2 < ν) (h2 : ν < -3 / 2) :
    Gamma (ν + 3 / 2) < 0 := by
  have hpos : 0 < Gamma ((ν + 3 / 2) + 1) := Gamma_pos_of_pos (by linarith)
  rw [Gamma_add_one (by linarith)] at hpos
  nlinarith

/-- Negativity `(Γ(3 / 2) * Γ(ν + 3 / 2))⁻¹ < 0` on the order interval `-5 / 2 < ν < -3 / 2`. -/
theorem inv_Gamma_three_halves_mul_neg {ν : ℝ} (h1 : -5 / 2 < ν) (h2 : ν < -3 / 2) :
    (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ < 0 :=
  inv_lt_zero.mpr
    (mul_neg_of_pos_of_neg (Gamma_pos_of_pos (by norm_num)) (Gamma_add_three_halves_neg h1 h2))

/-- Order-threshold sharpness on `(-5 / 2, -3 / 2)`: for every `ν` with `-5 / 2 < ν < -3 / 2`,
there exists `x > 0` such that `L_ν(x) < 0`. -/
theorem exists_modStruveL_neg {ν : ℝ} (h1 : -5 / 2 < ν) (h2 : ν < -3 / 2) :
    ∃ x > 0, modStruveL ν x < 0 := by
  have ht := tendsto_rpow_neg_mul_modStruveL_nhdsGT_zero ν
  obtain ⟨x, hx, hneg⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (inv_Gamma_three_halves_mul_neg h1 h2)))).exists
  refine ⟨x, hx, ?_⟩
  have hpos : 0 < (x / 2) ^ (ν + 1) := rpow_pos_of_pos (half_pos hx) _
  have hmul := mul_neg_of_pos_of_neg hpos hneg
  rwa [← mul_assoc, ← rpow_add (half_pos hx), show ν + 1 + (-ν - 1) = 0 by ring,
    rpow_zero, one_mul] at hmul

/-- Small-argument limit `(x / 2) * L_{-2}(x) → -1 / π` as `x → 0⁺`. -/
theorem tendsto_mul_modStruveL_neg_two_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ (x / 2) * modStruveL (-2) x) (𝓝[>] 0) (𝓝 (-1 / π)) := by
  have ht := tendsto_rpow_neg_mul_modStruveL_nhdsGT_zero (-2)
  have hstep := Gamma_add_one (s := -1 / 2) (by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at hstep
  have hprod : Gamma (3 / 2 : ℝ) * Gamma ((-2 : ℝ) + 3 / 2) = -π := by
    rw [show (-2 : ℝ) + 3 / 2 = -1 / 2 by ring]
    linarith [Gamma_three_halves_mul_Gamma_one_half,
      congrArg (Gamma (3 / 2 : ℝ) * ·) hstep]
  rw [hprod, show (-π)⁻¹ = -1 / π by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
  rw [show -(-2 : ℝ) - 1 = 1 by ring, rpow_one]

/-- Order-threshold sharpness witness: there exists `x > 0` such that `L_{-2}(x) < 0`. -/
theorem exists_modStruveL_neg_two_neg : ∃ x > 0, modStruveL (-2) x < 0 :=
  exists_modStruveL_neg (by norm_num) (by norm_num)

/-! ### Smoothness, differentiation ladders, contiguous recurrence, and inhomogeneous ODE -/

/-- `Real.modStruveL 0` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_modStruveL_zero : ContDiff ℝ ∞ (modStruveL 0) := by
  rw [funext modStruveL_zero_eq_mul_realCore]
  exact (contDiff_id.div_const 2).mul
    ((contDiff_realModStruveLCore 0).comp ((contDiff_id.div_const 2).pow 2))

/-- `Real.modStruveL (-1)` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_modStruveL_neg_one : ContDiff ℝ ∞ (modStruveL (-1)) := by
  rw [funext modStruveL_neg_one_eq_realCore]
  exact (contDiff_realModStruveLCore (-1)).comp ((contDiff_id.div_const 2).pow 2)

/-- For every `ν : ℝ`, `Real.modStruveL ν` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_modStruveL_Ioi (ν : ℝ) : ContDiffOn ℝ ∞ (modStruveL ν) (Ioi 0) := by
  have hf : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ (x / 2) ^ (ν + 1) * realModStruveLCore ν ((x / 2) ^ 2)) (Ioi 0) :=
    fun x (hx : 0 < x) ↦ (((contDiffAt_id.div_const 2).rpow_const_of_ne
      (half_pos hx).ne').mul (((contDiff_realModStruveLCore ν).comp
        ((contDiff_id.div_const 2).pow 2)).contDiffAt)).contDiffWithinAt
  exact hf.congr fun x hx ↦ modStruveL_eq_rpow_mul_core ν hx

private lemma hasDerivAt_realModStruveLCore_sq (ν x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ realModStruveLCore ν ((y / 2) ^ 2))
      (deriv (realModStruveLCore ν) ((x / 2) ^ 2) * (x / 2)) x := by
  have h1 := ((contDiff_realModStruveLCore ν).differentiable (by simp) ((x / 2) ^ 2)).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ 2) (x / 2) x :=
    (((hasDerivAt_id' x).div_const 2).pow 2).congr_deriv (by ring)
  exact h1.comp x h2

private lemma hasSum_mul_deriv_realModStruveLCore (ν u : ℝ) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * u ^ m /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)))
      (u * deriv (realModStruveLCore ν) u) := by
  have hd_c := Complex.hasSum_deriv_regularizedHGFun
    (a := {1}) (b := {3 / 2, (ν : ℂ) + 3 / 2}) (by simp) (u : ℂ)
  have ha := (Complex.analyticAt_regularizedHGFun_of_card_le
    (a := {1}) (b := {3 / 2, (ν : ℂ) + 3 / 2}) (by simp) (u : ℂ)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (realModStruveLCore ν)
      (deriv (Complex.modStruveLCore (ν : ℂ)) (u : ℂ)).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u ha.comp_ofReal
  have hd_re : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * u ^ k /
      (Gamma ((k : ℝ) + 5 / 2) * Gamma ((k : ℝ) + ν + 5 / 2)))
      (deriv (realModStruveLCore ν) u) := by
    rw [hc.deriv]; refine (Complex.hasSum_re hd_c).congr_fun fun k ↦ ?_
    rw [Complex.regularizedHGFunCoeff_modStruveLCore]
    have hterm : (((k : ℂ) + 1) *
        (Complex.Gamma (((k + 1 : ℕ) : ℂ) + 3 / 2) *
          Complex.Gamma (((k + 1 : ℕ) : ℂ) + (ν : ℂ) + 3 / 2))⁻¹ * (u : ℂ) ^ k) =
        ((((k : ℝ) + 1) * u ^ k /
          (Gamma ((k : ℝ) + 5 / 2) * Gamma ((k : ℝ) + ν + 5 / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
        ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]; push_cast; ring_nf
    exact (congrArg Complex.re hterm).trans (Complex.ofReal_re _) |>.symm
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  refine (hd_re.mul_left u).congr_fun fun k ↦ ?_
  rw [pow_succ, show ((k + 1 : ℕ) : ℝ) + 3 / 2 = (k : ℝ) + 5 / 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) + ν + 3 / 2 = (k : ℝ) + ν + 5 / 2 by push_cast; ring]; push_cast; ring

private lemma self_div_Gamma_add_one (s : ℝ) : s / Gamma (s + 1) = (Gamma s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_div, Gamma_zero, inv_zero]
  · rw [Gamma_add_one hs, div_mul_cancel_left₀ hs]

private lemma realModStruveLCore_lowering (ν u : ℝ) :
    (ν + 1 / 2) * realModStruveLCore ν u + u * deriv (realModStruveLCore ν) u =
      realModStruveLCore (ν - 1) u := by
  refine (((hasSum_realModStruveLCore ν u).mul_left (ν + 1 / 2)).add
    (hasSum_mul_deriv_realModStruveLCore ν u)).unique
    ((hasSum_realModStruveLCore (ν - 1) u).congr_fun fun m ↦ ?_)
  have hs : ((m : ℝ) + ν + 1 / 2) / Gamma ((m : ℝ) + ν + 3 / 2) =
      (Gamma ((m : ℝ) + (ν - 1) + 3 / 2))⁻¹ := by
    rw [show (m : ℝ) + ν + 3 / 2 = ((m : ℝ) + ν + 1 / 2) + 1 by ring,
      self_div_Gamma_add_one, show (m : ℝ) + (ν - 1) + 3 / 2 = (m : ℝ) + ν + 1 / 2 by ring]
  calc (ν + 1 / 2) * (u ^ m / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2))) +
        (m : ℝ) * u ^ m / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2))
      = u ^ m / Gamma ((m : ℝ) + 3 / 2) *
          (((m : ℝ) + ν + 1 / 2) / Gamma ((m : ℝ) + ν + 3 / 2)) := by ring
    _ = u ^ m / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + (ν - 1) + 3 / 2)) := by
        rw [hs, div_mul_eq_div_div, ← div_eq_mul_inv]

private lemma realModStruveLCore_raising (ν u : ℝ) :
    (1 / 2 : ℝ) * realModStruveLCore ν u + u * deriv (realModStruveLCore ν) u =
      (√π * Gamma (ν + 3 / 2))⁻¹ + u * realModStruveLCore (ν + 1) u := by
  have hsimp : HasSum (fun m : ℕ ↦ u ^ m /
      (Gamma ((m : ℝ) + 1 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)))
      ((1 / 2 : ℝ) * realModStruveLCore ν u + u * deriv (realModStruveLCore ν) u) := by
    refine (((hasSum_realModStruveLCore ν u).mul_left (1 / 2 : ℝ)).add
      (hasSum_mul_deriv_realModStruveLCore ν u)).congr_fun fun m ↦ ?_
    have hs : ((m : ℝ) + 1 / 2) / Gamma ((m : ℝ) + 3 / 2) = (Gamma ((m : ℝ) + 1 / 2))⁻¹ := by
      rw [show (m : ℝ) + 3 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring, self_div_Gamma_add_one]
    exact (calc 1 / 2 * (u ^ m / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2))) +
          (m : ℝ) * u ^ m / (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2))
        = u ^ m / Gamma ((m : ℝ) + ν + 3 / 2) *
            (((m : ℝ) + 1 / 2) / Gamma ((m : ℝ) + 3 / 2)) := by ring
      _ = u ^ m / (Gamma ((m : ℝ) + 1 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)) := by
          rw [hs, ← div_eq_mul_inv, div_mul_eq_div_div, div_right_comm]).symm
  have hshift := (hasSum_nat_add_iff' 1).mpr hsimp
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_add, one_div] at hshift
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, Gamma_one_half_eq] at hshift
  have htail : HasSum (fun k : ℕ ↦ u ^ (k + 1) /
      (Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) * Gamma (((k + 1 : ℕ) : ℝ) + ν + 3 / 2)))
      (u * realModStruveLCore (ν + 1) u) :=
    ((hasSum_realModStruveLCore (ν + 1) u).mul_left u).congr_fun fun k ↦ by
      rw [pow_succ, show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k : ℝ) + 3 / 2 by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) + ν + 3 / 2 = (k : ℝ) + (ν + 1) + 3 / 2 by push_cast; ring]; ring
  linarith [hshift.unique htail]

/-- Global derivative `L_0'(x) = L_{-1}(x)` for every `x : ℝ`. -/
theorem hasDerivAt_modStruveL_zero (x : ℝ) :
    HasDerivAt (modStruveL 0) (modStruveL (-1) x) x := by
  refine ((((hasDerivAt_id' x).div_const 2).mul
    (hasDerivAt_realModStruveLCore_sq 0 x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ modStruveL_zero_eq_mul_realCore y)).congr_deriv ?_
  have hlow := realModStruveLCore_lowering 0 ((x / 2) ^ 2)
  rw [zero_add, zero_sub] at hlow; rw [modStruveL_neg_one_eq_realCore]; linear_combination hlow

/-- `Real.modStruveL 0` is strictly increasing on all of `ℝ`. -/
theorem strictMono_modStruveL_zero : StrictMono (modStruveL 0) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_modStruveL_zero x).deriv]; exact modStruveL_neg_one_pos x

/-- Linear lower bound `(2 / π) * x ≤ L_0(x)` for every `0 ≤ x`. -/
theorem two_div_pi_mul_le_modStruveL_zero {x : ℝ} (hx : 0 ≤ x) :
    2 / π * x ≤ modStruveL 0 x := by
  let g : ℝ → ℝ := fun t ↦ modStruveL 0 t - 2 / π * t
  have hmono : Monotone g := monotone_of_deriv_nonneg
    ((contDiff_modStruveL_zero.differentiable (by simp)).sub (by fun_prop)) fun t ↦ by
      have hd : HasDerivAt g (modStruveL (-1) t - 2 / π) t := (hasDerivAt_modStruveL_zero t).sub
        (((hasDerivAt_id' t).const_mul (2 / π)).congr_deriv (by ring))
      rw [hd.deriv]; linarith [two_div_pi_le_modStruveL_neg_one t]
  have h0 := hmono hx; dsimp only [g] at h0
  rw [modStruveL_zero_zero, mul_zero, sub_zero] at h0; linarith

/-- Global derivative `(d/dx)[x * L_{-1}(x)] = 2 / π + x * L_0(x)` for every `x : ℝ`. -/
theorem hasDerivAt_mul_modStruveL_neg_one (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * modStruveL (-1) y) (2 / π + x * modStruveL 0 x) x := by
  have hd := ((hasDerivAt_id' x).mul
    (hasDerivAt_realModStruveLCore_sq (-1) x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ congrArg (y * ·) (modStruveL_neg_one_eq_realCore y))
  refine hd.congr_deriv ?_
  have hraise := realModStruveLCore_raising (-1) ((x / 2) ^ 2)
  rw [show (-1 : ℝ) + 3 / 2 = 1 / 2 by ring, show (-1 : ℝ) + 1 = 0 by ring,
    Gamma_one_half_eq, ← sq, sq_sqrt pi_pos.le] at hraise
  rw [modStruveL_zero_eq_mul_realCore]
  linear_combination 2 * hraise + div_eq_mul_inv 2 π

/-- **Three-term contiguous recurrence** for `Real.modStruveL` on `(0, ∞)` (NIST DLMF 11.4.27). -/
theorem modStruveL_sub_modStruveL (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    modStruveL (ν - 1) x - modStruveL (ν + 1) x =
      2 * ν / x * modStruveL ν x + (x / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have hdiff : realModStruveLCore (ν - 1) ((x / 2) ^ 2) -
      (x / 2) ^ 2 * realModStruveLCore (ν + 1) ((x / 2) ^ 2) =
      ν * realModStruveLCore ν ((x / 2) ^ 2) + (√π * Gamma (ν + 3 / 2))⁻¹ := by
    linear_combination -(realModStruveLCore_lowering ν ((x / 2) ^ 2)) +
      realModStruveLCore_raising ν ((x / 2) ^ 2)
  have hx2 : 0 < x / 2 := half_pos hx
  have hp1 : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by rw [rpow_add hx2, rpow_one]
  have hp2 : (x / 2) ^ (ν + 1 + 1) = (x / 2) ^ ν * (x / 2) ^ 2 := by
    rw [show ν + 1 + 1 = ν + ((2 : ℕ) : ℝ) by push_cast; ring, rpow_add hx2, rpow_natCast]
  rw [modStruveL_eq_rpow_mul_core (ν - 1) hx, modStruveL_eq_rpow_mul_core (ν + 1) hx,
    modStruveL_eq_rpow_mul_core ν hx, show ν - 1 + 1 = ν by ring, hp1, hp2]
  have hmul : 2 * ν / x * ((x / 2) ^ ν * (x / 2) * realModStruveLCore ν ((x / 2) ^ 2)) =
      (x / 2) ^ ν * (ν * realModStruveLCore ν ((x / 2) ^ 2)) := by field_simp [hx.ne']
  rw [hmul, div_eq_mul_inv ((x / 2) ^ ν)]
  linear_combination (x / 2) ^ ν * hdiff

/-- Symmetric derivative formula for `Real.modStruveL ν` on `(0, ∞)` (NIST DLMF 11.4.28). -/
theorem hasDerivAt_modStruveL (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (modStruveL ν)
      ((modStruveL (ν - 1) x + modStruveL (ν + 1) x) / 2 +
        (x / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2))) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hev : modStruveL ν =ᶠ[𝓝 x]
      (fun y : ℝ ↦ (y / 2) ^ (ν + 1)) * fun y : ℝ ↦ realModStruveLCore ν ((y / 2) ^ 2) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using modStruveL_eq_rpow_mul_core ν hy
  have hd_pow := (((hasDerivAt_id' x).div_const 2).rpow_const (p := ν + 1)
    (Or.inl hx2.ne')).congr_deriv (by rw [add_sub_cancel_right])
  refine ((hd_pow.mul (hasDerivAt_realModStruveLCore_sq ν x)).congr_of_eventuallyEq hev).congr_deriv
    ?_
  have hp1 : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by rw [rpow_add hx2, rpow_one]
  have hp2 : (x / 2) ^ (ν + 1 + 1) = (x / 2) ^ ν * (x / 2) ^ 2 := by
    rw [show ν + 1 + 1 = ν + ((2 : ℕ) : ℝ) by push_cast; ring, rpow_add hx2, rpow_natCast]
  rw [modStruveL_eq_rpow_mul_core (ν - 1) hx, modStruveL_eq_rpow_mul_core (ν + 1) hx,
    show ν - 1 + 1 = ν by ring, hp1, hp2,
    show (x / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2)) =
      (x / 2) ^ ν * (√π * Gamma (ν + 3 / 2))⁻¹ / 2 by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring]
  linear_combination (x / 2) ^ ν / 2 * realModStruveLCore_lowering ν ((x / 2) ^ 2) +
    (x / 2) ^ ν / 2 * realModStruveLCore_raising ν ((x / 2) ^ 2)

/-- Order-lowering differentiation ladder `(d/dx)[x^ν L_ν(x)] = x^ν L_{ν - 1}(x)` on `(0, ∞)`
(NIST DLMF 11.4.25). -/
theorem hasDerivAt_rpow_mul_modStruveL (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ ν * modStruveL ν y) (x ^ ν * modStruveL (ν - 1) x) x := by
  refine ((hasDerivAt_rpow_const (p := ν) (Or.inl hx.ne')).mul
    (hasDerivAt_modStruveL ν hx)).congr_deriv ?_
  have hp : x ^ (ν - 1) = x ^ ν * x⁻¹ := by rw [sub_eq_add_neg, rpow_add hx, rpow_neg_one]
  have hrec := modStruveL_sub_modStruveL ν hx
  rw [div_eq_mul_inv (2 * ν) x] at hrec; rw [hp]
  linear_combination -(x ^ ν / 2) * hrec

/-- Order-raising differentiation ladder for `x^(-ν) L_ν(x)` on `(0, ∞)` (NIST DLMF 11.4.26). -/
theorem hasDerivAt_rpow_neg_mul_modStruveL (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ (-ν) * modStruveL ν y)
      ((√π * (2 : ℝ) ^ ν * Gamma (ν + 3 / 2))⁻¹ + x ^ (-ν) * modStruveL (ν + 1) x) x := by
  refine ((hasDerivAt_rpow_const (p := -ν) (Or.inl hx.ne')).mul
    (hasDerivAt_modStruveL ν hx)).congr_deriv ?_
  have hp1 : x ^ (-ν - 1) = x ^ (-ν) * x⁻¹ := by rw [sub_eq_add_neg, rpow_add hx, rpow_neg_one]
  have hp2 : x ^ (-ν) * (x / 2) ^ ν = ((2 : ℝ) ^ ν)⁻¹ := by
    rw [div_eq_mul_inv, mul_rpow hx.le (by positivity), ← mul_assoc, ← rpow_add hx,
      neg_add_cancel, rpow_zero, one_mul, inv_rpow zero_le_two]
  have hrec := modStruveL_sub_modStruveL ν hx
  rw [div_eq_mul_inv (2 * ν) x] at hrec; rw [hp1]
  have hconst : x ^ (-ν) * ((x / 2) ^ ν / (√π * Gamma (ν + 3 / 2))) =
      (√π * (2 : ℝ) ^ ν * Gamma (ν + 3 / 2))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, hp2, mul_inv, mul_inv]; ring
  linear_combination (x ^ (-ν) / 2) * hrec + hconst

/-- **Inhomogeneous modified Struve differential equation** on `(0, ∞)` (NIST DLMF 11.2.8). -/
theorem sq_mul_deriv_deriv_modStruveL_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (modStruveL ν)) x + x * deriv (modStruveL ν) x -
      (x ^ 2 + ν ^ 2) * modStruveL ν x =
      4 * (x / 2) ^ (ν + 1) / (√π * Gamma (ν + 1 / 2)) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hp_sub : (x / 2) ^ ν = (x / 2) ^ (ν - 1) * (x / 2) := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring, rpow_add hx2, rpow_one]
  have hp_add : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by rw [rpow_add hx2, rpow_one]
  have hev : deriv (modStruveL ν) =ᶠ[𝓝 x]
      (fun y ↦ (modStruveL (ν - 1) y + modStruveL (ν + 1) y) / 2) +
        fun y ↦ (y / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (hasDerivAt_modStruveL ν hy).deriv
  have hd_inhom : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2)))
      (ν / x * ((x / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2)))) x :=
    (((hasDerivAt_id' x).div_const 2).rpow_const (p := ν) (Or.inl hx2.ne')
      |>.div_const _).congr_deriv (by rw [hp_sub]; field_simp [hx.ne'])
  have hd2 := ((((hasDerivAt_modStruveL (ν - 1) hx).add
    (hasDerivAt_modStruveL (ν + 1) hx)).div_const 2).add hd_inhom).congr_of_eventuallyEq hev
  have hrec_mul (μ : ℝ) : x * (modStruveL (μ - 1) x - modStruveL (μ + 1) x) =
      2 * μ * modStruveL μ x + x * ((x / 2) ^ μ / (√π * Gamma (μ + 3 / 2))) := by
    rw [modStruveL_sub_modStruveL μ hx, mul_add, ← mul_assoc, mul_div_cancel₀ _ hx.ne']
  have h0' := hrec_mul ν; have hm' := hrec_mul (ν - 1); have hp' := hrec_mul (ν + 1)
  rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 3 / 2 = ν + 1 / 2 by ring] at hm'
  rw [show ν + 1 - 1 = ν by ring] at hp'
  rw [hd2.deriv, (hasDerivAt_modStruveL ν hx).deriv, show ν - 1 + 1 = ν by ring,
    show ν - 1 + 3 / 2 = ν + 1 / 2 by ring, show ν + 1 - 1 = ν by ring, mul_add (x ^ 2),
    show x ^ 2 * (ν / x * ((x / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2)))) =
      ν * x * ((x / 2) ^ ν / (2 * √π * Gamma (ν + 3 / 2))) by field_simp [hx.ne']]
  have hD : x ^ 2 * ((x / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2))) =
      4 * (x / 2) ^ (ν + 1) / (√π * Gamma (ν + 1 / 2)) := by rw [hp_add, hp_sub]; ring
  have hC : (2 * ν + 1) * x * ((x / 2) ^ ν / (√π * Gamma (ν + 3 / 2))) =
      4 * (x / 2) ^ (ν + 1) / (√π * Gamma (ν + 1 / 2)) := by
    have hgam : (ν + 1 / 2) / Gamma (ν + 3 / 2) = (Gamma (ν + 1 / 2))⁻¹ := by
      rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring, self_div_Gamma_add_one]
    calc (2 * ν + 1) * x * ((x / 2) ^ ν / (√π * Gamma (ν + 3 / 2)))
        = 4 * ((x / 2) ^ ν * (x / 2)) * (√π)⁻¹ * ((ν + 1 / 2) / Gamma (ν + 3 / 2)) := by
          rw [div_eq_mul_inv _ (√π * Gamma (ν + 3 / 2)), mul_inv]; ring
      _ = 4 * (x / 2) ^ (ν + 1) / (√π * Gamma (ν + 1 / 2)) := by
          rw [← hp_add, hgam, div_eq_mul_inv _ (√π * Gamma (ν + 1 / 2)), mul_inv]; ring
  linear_combination x / 4 * hm' - x / 4 * hp' + ν / 2 * h0' + 1 / 2 * hD + 1 / 2 * hC

/-! ### Bessel–Struve primitive and tail integral of `Real.besselK 0` (DLMF 11.5.8) -/

/-- Exact derivative `(d/dx)[x (K_0(x) L_{-1}(x) + K_1(x) L_0(x))] = (2 / π) K_0(x)` on `(0, ∞)`
(NIST DLMF 11.5.8 / Abramowitz–Stegun 11.3.14). -/
theorem hasDerivAt_mul_besselK_modStruveL_sum {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ y * (besselK 0 y * modStruveL (-1) y + besselK 1 y * modStruveL 0 y))
      ((2 / π) * besselK 0 x) x := by
  have hdK0 : HasDerivAt (besselK 0) (-besselK 1 x) x :=
    (hasDerivAt_besselK 0 hx).congr_deriv (by rw [zero_sub, zero_add, besselK_neg_left]; ring)
  have hdK1 : HasDerivAt (fun y : ℝ ↦ y * besselK 1 y) (-x * besselK 0 x) x := by
    have hrec := besselK_add_one_sub_besselK_sub_one 1 hx; rw [sub_self] at hrec
    have hK1 : HasDerivAt (besselK 1) (-(1 / x * besselK 1 x) - besselK 0 x) x :=
      (hasDerivAt_besselK 1 hx).congr_deriv (by rw [sub_self]; linear_combination -hrec / 2)
    exact ((hasDerivAt_id' x).mul hK1).congr_deriv (by field_simp [hx.ne']; ring)
  refine (((hdK0.mul (hasDerivAt_mul_modStruveL_neg_one x)).add
    (hdK1.mul (hasDerivAt_modStruveL_zero x))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)).congr_deriv
    (by ring)

/-- Small-argument limit `y * (K_0(y) L_{-1}(y) + K_1(y) L_0(y)) → 0` as `y → 0⁺`. -/
theorem tendsto_mul_besselK_modStruveL_sum_nhdsGT_zero :
    Tendsto
      (fun y : ℝ ↦ y * (besselK 0 y * modStruveL (-1) y + besselK 1 y * modStruveL 0 y))
      (𝓝[>] 0) (𝓝 0) := by
  have hyK0 : Tendsto (fun y : ℝ ↦ y * besselK 0 y) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto
        0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [id_eq, zero_rpow (by norm_num)] at h
    have hub : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * (y ^ (1 / 2 : ℝ) * besselK (1 / 2) y))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt.mul (tendsto_rpow_mul_besselK_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2))
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun y hy ↦
      mul_nonneg hy.le (besselK_pos 0 hy).le)
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ ?_) hub
    have hpow : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
      rw [← rpow_add hy, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, rpow_one]
    exact (mul_le_mul_of_nonneg_left (besselK_mono_left hy le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hy.le).trans_eq (by rw [← mul_assoc, hpow])
  have hyK1 : Tendsto (fun y : ℝ ↦ y * besselK 1 y) (𝓝[>] 0) (𝓝 1) := by
    simpa [rpow_one] using tendsto_rpow_mul_besselK_nhdsGT_zero zero_lt_one
  have hL1 : Tendsto (modStruveL (-1)) (𝓝[>] 0) (𝓝 (2 / π)) :=
    modStruveL_neg_one_zero ▸ (contDiff_modStruveL_neg_one.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hL0 : Tendsto (modStruveL 0) (𝓝[>] 0) (𝓝 0) := by
    have h := (contDiff_modStruveL_zero.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [modStruveL_zero_zero] at h
  simpa [mul_add, mul_assoc] using (hyK0.mul hL1).add (hyK1.mul hL0)

/-- Half-line Lebesgue integrability of `Real.besselK 0` on `(0, ∞)`. -/
theorem integrableOn_besselK_zero_Ioi : IntegrableOn (besselK 0) (Ioi 0) :=
  (integrableOn_rpow_mul_besselK (ν := 0) (s := 1) (by norm_num)).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

/-- Local integrability of `Real.besselK 0` on `(0, x]` for `0 < x`. -/
theorem integrableOn_besselK_zero_Ioc {x : ℝ} (hx : 0 < x) :
    IntegrableOn (besselK 0) (Ioc 0 x) := by
  have h : IntegrableOn (besselK 0) (Ioc 0 x ∪ Ioi x) := by
    rw [Ioc_union_Ioi_eq_Ioi hx.le]
    exact integrableOn_besselK_zero_Ioi
  exact h.mono_set subset_union_left

/-- **Definite Bessel–Struve primitive of `K_0`** (NIST DLMF 11.5.8 / Abramowitz–Stegun 11.3.14). -/
theorem integral_Ioc_besselK_zero {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioc 0 x, besselK 0 t =
      (π * x / 2) * (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) := by
  have hint := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
    (integrableOn_besselK_zero_Ioc hx)).const_mul (2 / π)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx
    (fun t ht ↦ hasDerivAt_mul_besselK_modStruveL_sum ht.1) hint
    tendsto_mul_besselK_modStruveL_sum_nhdsGT_zero
    ((hasDerivAt_mul_besselK_modStruveL_sum hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx.le, sub_zero] at hftc
  field_simp [pi_ne_zero] at hftc ⊢; linarith

/-- Total half-line integral `∫ t in Ioi 0, K_0(t) = π / 2`. -/
theorem integral_Ioi_besselK_zero : ∫ t in Ioi (0 : ℝ), besselK 0 t = π / 2 := by
  have h := integral_rpow_mul_besselK (ν := 0) (s := 1) (by norm_num)
  rw [setIntegral_congr_fun (g := besselK 0) measurableSet_Ioi (fun _ _ ↦ by simp),
    show (1 : ℝ) - 2 = -1 by ring, rpow_neg_one, show (1 - 0 : ℝ) / 2 = 1 / 2 by ring,
    show (1 + 0 : ℝ) / 2 = 1 / 2 by ring, Gamma_one_half_eq] at h
  rw [h, mul_assoc, ← sq, sq_sqrt pi_pos.le]; ring

/-- **Complementary Bessel–Struve tail integral of `K_0`** for `0 < x`. -/
theorem integral_Ioi_besselK_zero_eq_pi_div_two_sub {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi x, besselK 0 t =
      π / 2 - (π * x / 2) * (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) := by
  have hsplit := setIntegral_union (s := Ioc 0 x) (t := Ioi x)
    (disjoint_left.mpr fun _ ht1 ht2 ↦ lt_irrefl x (ht2.trans_le ht1.2)) measurableSet_Ioi
    (integrableOn_besselK_zero_Ioc hx)
    (integrableOn_besselK_zero_Ioi.mono_set (Ioi_subset_Ioi hx.le))
  rw [Ioc_union_Ioi_eq_Ioi hx.le, integral_Ioi_besselK_zero, integral_Ioc_besselK_zero hx] at hsplit
  linarith

end Real

end
