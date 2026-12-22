module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAveraging.Basic

import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import PaperLib.NumericalAnalysis.Approximation.KharshiladzeLozinski
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Fourier.Decay

/-!
# Uniform Spectral Inverse Bound and Logarithmic Projection Lower Bounds

This module proves the uniform sup-norm bound on `Approximation.chebyshevAvgPolyInv` over
`Polynomial.degreeLE ℝ (r - 1)` for `ρ = λ * π / r` with `0 < λ < 1`, and deduces logarithmic
lower bounds for polynomial operators reproducing `Approximation.chebyshevAvg` on
`Polynomial.degreeLE ℝ (r - 1)` and for averaged polynomial projections, together with sharpness
results and private non-vacuity witnesses under standard Lean axioms.

## Main results

* `PaperLib.Approximation.abs_sum_chebyshevUCoeff_cos_mul_U_le`: trigonometric-mode polynomial bound
  $\bigl|\sum_{m=0}^{r-1} c_m \cos((m + 1)\delta) U_m(x)\bigr| \le
    (1 + (\delta r)^2) \|p\|_{[-1, 1]}$.
* `PaperLib.Approximation.exists_uniform_bound_chebyshevAvgPolyInv`: uniform spectral inverse
  bound, giving a constant $C_\lambda > 0$ independent of $r \ge 1$ and $p \in \mathcal{P}_{r-1}$
  such that $\|K_{\lambda\pi/r}^{-1} p\|_{[-1, 1]} \le C_\lambda \|p\|_{[-1, 1]}$.
* `PaperLib.Approximation.exists_norm_ge_log_of_reproduces_chebyshevAvg`,
  `PaperLib.Approximation.exists_norm_ge_log_add_one_of_reproduces_chebyshevAvg`,
  `PaperLib.Approximation.exists_norm_comp_chebyshevAvg_ge_log`,
  `PaperLib.Approximation.exists_norm_chebyshevAvg_comp_ge_log`: logarithmic operator-norm lower
  bounds for averaging-reproducing polynomial maps and averaged projections.
* `PaperLib.Approximation.zero_operator_violates_reproduces_chebyshevAvg_bound`,
  `PaperLib.Approximation.chebyshevAvg_violates_range_bound`,
  `PaperLib.Approximation.chebyshevAvgEig_pi_div_two_eq_zero`: hypothesis-sharpness and boundary
  degeneracy results under standard Lean axioms.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften, Springer Berlin Heidelberg, 1993, doi:10.1007/978-3-662-02888-9.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  doi:10.1017/cbo9781139171502.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2003,
  doi:10.1201/9781420036114, ISBN 978-0-8493-0355-5.
* L. Brutman, *On the Lebesgue Function for Polynomial Interpolation*, SIAM J. Numer. Anal. 15
  (1978), 694–704, doi:10.1137/0715046.
* Ludovico Bruni Bruno, Wolfgang Erb, *The Fekete problem in segmental polynomial
  interpolation*, arXiv:2403.09378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ContDiff Polynomial Topology
open Approximation

namespace PaperLib.Approximation

/-! ### 1. Trigonometric Mode Bound and Uniform Spectral Inverse Bound -/

section UniformInverseBound

/-- Trigonometric-mode bound for real polynomials on `[-1, 1]`: for `1 ≤ r`,
`p ∈ Polynomial.degreeLE ℝ (r - 1)`, `δ : ℝ`, and `x ∈ [-1, 1]`,
$\bigl|\sum_{m=0}^{r-1} c_m \cos((m + 1)\delta) U_m(x)\bigr| \le
  (1 + (\delta r)^2) \|p|_{[-1, 1]}\|_\infty$. -/
theorem abs_sum_chebyshevUCoeff_cos_mul_U_le {r : ℕ} (hr : 1 ≤ r) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ)) (δ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |∑ m ∈ Finset.range r,
        chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * δ) *
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x| ≤
      (1 + (δ * r) ^ 2) * ‖p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  let Q : ℝ[X] := ∑ m ∈ Finset.range r,
    Polynomial.C (chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * δ)) *
      Polynomial.Chebyshev.U ℝ (m : ℤ)
  let M : ℝ := ‖p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
  -- Step 1: Expand `p` and `Q` in the second-kind Chebyshev basis.
  have hp_deg : p.natDegree ≤ r - 1 :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
  have hp_exp : ∀ t : ℝ, p.eval t = ∑ m ∈ Finset.range r,
      chebyshevUCoeff p m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t := fun t ↦ by
    have hsum := congrArg (Polynomial.eval t) (poly_eq_sum_U hp_deg)
    rw [show r - 1 + 1 = r by omega] at hsum
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using hsum
  have hp_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ M := fun t ht ↦ by
    simpa [M, Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply] using
      ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨t, ht⟩
  have hQ_eval : ∀ t : ℝ, Q.eval t = ∑ m ∈ Finset.range r,
      chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * δ) *
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t := fun t ↦ by
    simp [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  -- Step 2: Prove the bound on the open interval `(-1, 1)` via `θ = arccos y` and Markov's bound.
  have hQ_Ioo : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |Q.eval y| ≤ (1 + (δ * r) ^ 2) * M := by
    intro y hy
    set θ : ℝ := Real.arccos y
    have hθ0 : 0 < θ := Real.arccos_pos.mpr hy.2
    have hθpi : θ < Real.pi := Real.arccos_lt_pi.mpr hy.1
    have hcos : Real.cos θ = y := Real.cos_arccos hy.1.le hy.2.le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hsin_sum : ∀ φ : ℝ,
        ∑ m ∈ Finset.range r, chebyshevUCoeff p m * Real.sin (((m : ℝ) + 1) * φ) =
          p.eval (Real.cos φ) * Real.sin φ := fun φ ↦ by
      rw [hp_exp (Real.cos φ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hU := Polynomial.Chebyshev.U_real_cos φ (m : ℤ)
      simp only [Int.cast_natCast] at hU
      rw [mul_assoc, hU]
    have h2sinQ : 2 * Real.sin θ * Q.eval (Real.cos θ) =
        p.eval (Real.cos (θ + δ)) * Real.sin (θ + δ) +
          p.eval (Real.cos (θ - δ)) * Real.sin (θ - δ) := by
      rw [hQ_eval, Finset.mul_sum]
      have hterm : ∑ m ∈ Finset.range r,
            2 * Real.sin θ * (chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * δ) *
              (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ)) =
          ∑ m ∈ Finset.range r, chebyshevUCoeff p m *
            (Real.sin (((m : ℝ) + 1) * (θ + δ)) + Real.sin (((m : ℝ) + 1) * (θ - δ))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hU : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ =
            Real.sin (((m : ℝ) + 1) * θ) := by
          simp [Polynomial.Chebyshev.U_real_cos]
        have htrig : 2 * Real.sin (((m : ℝ) + 1) * θ) * Real.cos (((m : ℝ) + 1) * δ) =
            Real.sin (((m : ℝ) + 1) * (θ + δ)) + Real.sin (((m : ℝ) + 1) * (θ - δ)) := by
          have h1 : ((m : ℝ) + 1) * (θ + δ) = ((m : ℝ) + 1) * θ + ((m : ℝ) + 1) * δ := by ring
          have h2 : ((m : ℝ) + 1) * (θ - δ) = ((m : ℝ) + 1) * θ - ((m : ℝ) + 1) * δ := by ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
        calc 2 * Real.sin θ * (chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * δ) *
                (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ))
            = chebyshevUCoeff p m *
                (2 * ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ) *
                  Real.cos (((m : ℝ) + 1) * δ)) := by ring
          _ = chebyshevUCoeff p m *
                (Real.sin (((m : ℝ) + 1) * (θ + δ)) + Real.sin (((m : ℝ) + 1) * (θ - δ))) := by
              rw [hU, htrig]
      rw [hterm, Finset.sum_congr rfl (fun m _ ↦ mul_add (chebyshevUCoeff p m) _ _),
        Finset.sum_add_distrib, hsin_sum, hsin_sum]
    have hsplit : 2 * Real.sin θ * Q.eval (Real.cos θ) =
        Real.sin θ * Real.cos δ * (p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))) +
          Real.cos θ * Real.sin δ *
            (p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))) := by
      rw [h2sinQ, Real.sin_add, Real.sin_sub]
      ring
    have hQ_repr : Q.eval (Real.cos θ) =
        Real.cos δ * ((p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))) / 2) +
          Real.cos θ * Real.sin δ *
            ((p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))) / (2 * Real.sin θ)) := by
      have h2sin_ne : 2 * Real.sin θ ≠ 0 := (mul_pos two_pos hsin_pos).ne'
      apply mul_left_cancel₀ h2sin_ne
      rw [hsplit]
      field_simp [hsin_pos.ne']
    have hp1 : |p.eval (Real.cos (θ + δ))| ≤ M := hp_bd _ (Real.cos_mem_Icc _)
    have hp2 : |p.eval (Real.cos (θ - δ))| ≤ M := hp_bd _ (Real.cos_mem_Icc _)
    have hterm1 :
        |Real.cos δ * ((p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))) / 2)| ≤ M := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum_bd : |p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))| / 2 ≤ M := by
        calc |p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))| / 2
            ≤ (|p.eval (Real.cos (θ + δ))| + |p.eval (Real.cos (θ - δ))|) / 2 :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ (M + M) / 2 := div_le_div_of_nonneg_right (add_le_add hp1 hp2) (by norm_num)
          _ = M := by ring
      exact (mul_le_mul (Real.abs_cos_le_one δ) hsum_bd (by positivity) zero_le_one).trans_eq
        (one_mul M)
    have hderiv_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖deriv p.eval t‖ ≤ (r : ℝ) ^ 2 * M := by
      intro t ht
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hmark := Polynomial.abs_eval_derivative_le hp_deg hp_bd ht
      have hsq : ((r - 1 : ℕ) : ℝ) ^ 2 * M ≤ (r : ℝ) ^ 2 * M := by gcongr
      rw [Real.norm_eq_abs, (p.hasDerivAt t).deriv]
      exact hmark.trans hsq
    have hdiff_bd : |p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))| ≤
        (r : ℝ) ^ 2 * M * |Real.cos (θ + δ) - Real.cos (θ - δ)| := by
      simpa [Real.norm_eq_abs] using
        (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ p.differentiableAt) hderiv_bd
          (Real.cos_mem_Icc (θ - δ)) (Real.cos_mem_Icc (θ + δ))
    have hcos_diff : |Real.cos (θ + δ) - Real.cos (θ - δ)| =
        2 * Real.sin θ * |Real.sin δ| := by
      rw [Real.cos_add, Real.cos_sub]
      have hid : Real.cos θ * Real.cos δ - Real.sin θ * Real.sin δ -
          (Real.cos θ * Real.cos δ + Real.sin θ * Real.sin δ) =
          -(2 * Real.sin θ * Real.sin δ) := by ring
      rw [hid, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hsin_pos]
    have hterm2 :
        |Real.cos θ * Real.sin δ *
          ((p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))) / (2 * Real.sin θ))| ≤
          (δ * r) ^ 2 * M := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos two_pos hsin_pos)]
      have hfrac : |p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))| / (2 * Real.sin θ) ≤
          (r : ℝ) ^ 2 * M * |Real.sin δ| := by
        rw [hcos_diff] at hdiff_bd
        rw [div_le_iff₀ (mul_pos two_pos hsin_pos)]
        linarith
      calc |Real.cos θ| * |Real.sin δ| *
              (|p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))| / (2 * Real.sin θ))
          ≤ 1 * |Real.sin δ| * ((r : ℝ) ^ 2 * M * |Real.sin δ|) := by
            gcongr
            exact Real.abs_cos_le_one θ
        _ = |Real.sin δ| ^ 2 * ((r : ℝ) ^ 2 * M) := by ring
        _ ≤ |δ| ^ 2 * ((r : ℝ) ^ 2 * M) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2) (by positivity)
        _ = (δ * r) ^ 2 * M := by rw [sq_abs]; ring
    rw [← hcos, hQ_repr]
    calc |Real.cos δ * ((p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))) / 2) +
            Real.cos θ * Real.sin δ *
              ((p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))) / (2 * Real.sin θ))|
        ≤ |Real.cos δ * ((p.eval (Real.cos (θ + δ)) + p.eval (Real.cos (θ - δ))) / 2)| +
            |Real.cos θ * Real.sin δ *
              ((p.eval (Real.cos (θ + δ)) - p.eval (Real.cos (θ - δ))) / (2 * Real.sin θ))| :=
          abs_add_le _ _
      _ ≤ M + (δ * r) ^ 2 * M := add_le_add hterm1 hterm2
      _ = (1 + (δ * r) ^ 2) * M := by ring
  -- Step 3: Extend the bound from `(-1, 1)` to `[-1, 1]` by continuity.
  have hclosed : IsClosed {t : ℝ | |Q.eval t| ≤ (1 + (δ * r) ^ 2) * M} :=
    isClosed_Iic.preimage Q.continuous.abs
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {t : ℝ | |Q.eval t| ≤ (1 + (δ * r) ^ 2) * M} := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact closure_minimal hQ_Ioo hclosed
  simpa [hQ_eval x] using hsub hx

private lemma contDiff_sinc : ContDiff ℝ ∞ Real.sinc := by
  rw [Real.sinc_eq_dslope, contDiff_iff_contDiffAt]
  intro x
  exact ((Real.analyticAt_sin (x := x)).dslope 0).contDiffAt (n := ∞)

private lemma exists_cosine_series_inv_sinc {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ a : ℤ → ℝ,
      Summable (fun n : ℤ ↦ (1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) ∧
      ∀ t : ℝ, |t| ≤ lam * Real.pi →
        HasSum (fun n : ℤ ↦ a n * Real.cos ((n : ℝ) * t)) (Real.sinc t)⁻¹ := by
  -- Step 1: Build an even smooth bump cutoff `φ` equal to `(sinc t)⁻¹` on `[-λπ, λπ]`.
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let rIn : ℝ := lam * Real.pi
  let rOut : ℝ := (1 + lam) / 2 * Real.pi
  have hrIn_pos : 0 < rIn := mul_pos hlam0 hpi_pos
  have hrIn_lt_rOut : rIn < rOut := by dsimp [rIn, rOut]; nlinarith
  have hrOut_lt_pi : rOut < Real.pi := by dsimp [rOut]; nlinarith
  let χ : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn_pos, hrIn_lt_rOut⟩
  let φ : ℝ → ℝ := fun t ↦ χ t * (Real.sinc t)⁻¹
  have hφ_even : ∀ t : ℝ, φ (-t) = φ t := fun t ↦ by
    dsimp [φ]
    rw [χ.neg, Real.sinc_neg]
  have hφ_supp : ∀ t : ℝ, rOut ≤ |t| → φ t = 0 := fun t ht ↦ by
    have h0 : χ t = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
    simp [φ, h0]
  have hφ_one : ∀ t : ℝ, |t| ≤ rIn → φ t = (Real.sinc t)⁻¹ := fun t ht ↦ by
    have hmem : t ∈ Metric.closedBall (0 : ℝ) rIn := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    simp [φ, χ.one_of_mem_closedBall hmem]
  have hφ_smooth : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : |t| < Real.pi
    · have hsinc_ne : Real.sinc t ≠ 0 := (Real.sinc_pos ht).ne'
      exact χ.contDiffAt.mul ((contDiff_sinc.contDiffAt).inv hsinc_ne)
    · have hrOut_lt : rOut < |t| := lt_of_lt_of_le hrOut_lt_pi (not_lt.mp ht)
      have hev : φ =ᶠ[𝓝 t] 0 := by
        filter_upwards [Metric.ball_mem_nhds t (sub_pos.mpr hrOut_lt)] with y hy
        have hy_gt : rOut ≤ |y| := by
          rw [Metric.mem_ball, Real.dist_eq] at hy
          have htri : |t| - |y - t| ≤ |y| := by
            have := abs_sub_abs_le_abs_sub t y
            rw [abs_sub_comm] at this
            linarith
          linarith
        exact hφ_supp y hy_gt
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  -- Step 2: Periodize `φ` to an even smooth `2π`-periodic function `Φ` on `AddCircle (2π)`.
  let Φ : ℝ → ℝ := fun t ↦ ∑' k : ℤ, φ (t - 2 * Real.pi * k)
  have hΦ_local : ∀ t₀ : ℝ, ∀ t ∈ Metric.ball t₀ (Real.pi - rOut),
      Φ t = φ (t - 2 * Real.pi * (round (t₀ / (2 * Real.pi)) : ℤ)) := by
    intro t₀ t ht
    set k₀ : ℤ := round (t₀ / (2 * Real.pi))
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hk₀_bd : |t₀ / (2 * Real.pi) - (k₀ : ℝ)| ≤ 1 / 2 := abs_sub_round (t₀ / (2 * Real.pi))
    refine tsum_eq_single k₀ fun k hk ↦ ?_
    have hk_diff : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
      have hne : k - k₀ ≠ 0 := sub_ne_zero.mpr hk
      have h1 : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs hne
      exact_mod_cast h1
    have hu_ge : 1 / 2 ≤ |t₀ / (2 * Real.pi) - (k : ℝ)| := by
      have htri : |(k : ℝ) - (k₀ : ℝ)| - |t₀ / (2 * Real.pi) - (k₀ : ℝ)| ≤
          |t₀ / (2 * Real.pi) - (k : ℝ)| := by
        have := abs_sub_le (k : ℝ) (t₀ / (2 * Real.pi)) (k₀ : ℝ)
        rw [abs_sub_comm (k : ℝ) (t₀ / (2 * Real.pi))] at this
        linarith
      linarith
    have ht₀_ge : Real.pi ≤ |t₀ - 2 * Real.pi * (k : ℝ)| := by
      have hmul : |2 * Real.pi| * (1 / 2) ≤ |2 * Real.pi| * |t₀ / (2 * Real.pi) - (k : ℝ)| :=
        mul_le_mul_of_nonneg_left hu_ge (abs_nonneg _)
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ h2pi_pos.ne', abs_of_pos h2pi_pos] at hmul
      linarith
    have ht_ball : |t - t₀| < Real.pi - rOut := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_ge : rOut ≤ |t - 2 * Real.pi * (k : ℝ)| := by
      have htri : |t₀ - 2 * Real.pi * (k : ℝ)| - |t - t₀| ≤ |t - 2 * Real.pi * (k : ℝ)| := by
        have := abs_sub_le (t₀ - 2 * Real.pi * (k : ℝ)) (t - 2 * Real.pi * (k : ℝ)) 0
        have hsub : t₀ - 2 * Real.pi * (k : ℝ) - (t - 2 * Real.pi * (k : ℝ)) = -(t - t₀) := by ring
        rw [sub_zero, sub_zero, hsub, abs_neg] at this
        linarith
      linarith
    exact hφ_supp _ ht_ge
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    set k₀ : ℤ := round (t₀ / (2 * Real.pi))
    have hev : Φ =ᶠ[𝓝 t₀] fun t ↦ φ (t - 2 * Real.pi * (k₀ : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds t₀ (sub_pos.mpr hrOut_lt_pi)] with t ht
      exact hΦ_local t₀ t ht
    have hcomp : ContDiff ℝ ∞ fun t : ℝ ↦ φ (t - 2 * Real.pi * (k₀ : ℝ)) :=
      hφ_smooth.comp (contDiff_id.sub contDiff_const)
    exact hcomp.contDiffAt.congr_of_eventuallyEq hev
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun t ↦ by
    dsimp [Φ]
    have hshift : ∀ k : ℤ,
        φ (t + 2 * Real.pi - 2 * Real.pi * (k : ℝ)) =
          φ (t - 2 * Real.pi * ((k - 1 : ℤ) : ℝ)) := fun k ↦ by
      push_cast; ring_nf
    simp_rw [hshift]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq fun k ↦ φ (t - 2 * Real.pi * (k : ℝ))
  have hΦ_even : ∀ t : ℝ, Φ (-t) = Φ t := fun t ↦ by
    dsimp [Φ]
    have hev : ∀ k : ℤ,
        φ (-t - 2 * Real.pi * (k : ℝ)) = φ (t - 2 * Real.pi * ((-k : ℤ) : ℝ)) := fun k ↦ by
      rw [← hφ_even]
      congr 1
      push_cast
      ring
    simp_rw [hev]
    exact (Equiv.neg ℤ).tsum_eq fun k ↦ φ (t - 2 * Real.pi * (k : ℝ))
  have hΦ_on_rIn : ∀ t : ℝ, |t| ≤ rIn → Φ t = (Real.sinc t)⁻¹ := fun t ht ↦ by
    have hPhi_ball : t ∈ Metric.ball t (Real.pi - rOut) :=
      Metric.mem_ball_self (sub_pos.mpr hrOut_lt_pi)
    have hk0 : round (t / (2 * Real.pi)) = 0 := by
      have hhalf : |t / (2 * Real.pi)| < 1 / 2 := by
        rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
        linarith
      rw [round_eq_zero_iff]
      exact ⟨by linarith [abs_lt.mp hhalf], by linarith [abs_lt.mp hhalf]⟩
    have hloc := hΦ_local t t hPhi_ball
    rw [hk0, Int.cast_zero, mul_zero, sub_zero] at hloc
    rw [hloc, hφ_one t ht]
  let Φc : ℝ → ℂ := fun t ↦ (Φ t : ℂ)
  have hΦc_per : Function.Periodic Φc (2 * Real.pi) := fun t ↦ by
    dsimp [Φc]; rw [hΦ_per t]
  let Φ_circle : C(AddCircle (2 * Real.pi), ℂ) :=
    { toFun := hΦc_per.lift
      continuous_toFun :=
        (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
          (Complex.continuous_ofReal.comp hΦ_smooth.continuous) }
  have hΦ_circle_coe : ∀ t : ℝ, Φ_circle (t : AddCircle (2 * Real.pi)) = (Φ t : ℂ) := fun t ↦ by
    change hΦc_per.lift (t : AddCircle (2 * Real.pi)) = (Φ t : ℂ)
    rw [Function.Periodic.lift_coe]
  -- Step 3: Deduce weighted summability from `C^4` Fourier decay and average `t` with `-t`.
  have hfact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hΦ_circle_smooth :
      ContDiff ℝ (4 : ℕ) fun t : ℝ ↦ Φ_circle (t : AddCircle (2 * Real.pi)) := by
    have hfun : (fun t : ℝ ↦ Φ_circle (t : AddCircle (2 * Real.pi))) = fun t : ℝ ↦ (Φ t : ℂ) :=
      funext hΦ_circle_coe
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp hΦ_smooth).of_le (by simp)
  obtain ⟨B, hB⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (k := 4) hΦ_circle_smooth
  let c : ℤ → ℂ := AddCircle.fourierCoeff Φ_circle
  let a : ℤ → ℝ := fun n ↦ (c n).re
  have hinv_sq_sum : Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
  let M_const : ℝ := (1 + rIn ^ 2) * B
  have hsingle_sum : Summable (fun n : ℤ ↦ if n = 0 then ‖c 0‖ else 0) :=
    (hasSum_ite_eq (0 : ℤ) ‖c 0‖).summable
  have hdom_sum :
      Summable (fun n : ℤ ↦ M_const * ((n : ℝ) ^ 2)⁻¹ + if n = 0 then ‖c 0‖ else 0) :=
    (hinv_sq_sum.mul_left M_const).add hsingle_sum
  have hdom_le : ∀ n : ℤ,
      (1 + ((n : ℝ) * rIn) ^ 2) * ‖c n‖ ≤
        M_const * ((n : ℝ) ^ 2)⁻¹ + if n = 0 then ‖c 0‖ else 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      simp
    · have h1_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hn_sq_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by positivity
      have hfac_le : 1 + ((n : ℝ) * rIn) ^ 2 ≤ (1 + rIn ^ 2) * (n : ℝ) ^ 2 := by
        nlinarith [sq_nonneg rIn]
      have hpow4 : |(n : ℝ)| ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
      have hB_n : (n : ℝ) ^ 2 * ‖c n‖ ≤ B * ((n : ℝ) ^ 2)⁻¹ := by
        have hBn := hB n
        rw [hpow4] at hBn
        rw [le_mul_inv_iff₀ hn_sq_pos]
        nlinarith
      simp only [hn, ↓reduceIte, add_zero]
      calc (1 + ((n : ℝ) * rIn) ^ 2) * ‖c n‖
          ≤ (1 + rIn ^ 2) * (n : ℝ) ^ 2 * ‖c n‖ :=
            mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
        _ = (1 + rIn ^ 2) * ((n : ℝ) ^ 2 * ‖c n‖) := by ring
        _ ≤ (1 + rIn ^ 2) * (B * ((n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hB_n (by positivity)
        _ = M_const * ((n : ℝ) ^ 2)⁻¹ := by dsimp [M_const]; ring
  have hweight_sum : Summable (fun n : ℤ ↦ (1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun n ↦ ?_) hdom_sum
    have hre : |a n| ≤ ‖c n‖ := Complex.abs_re_le_norm (c n)
    have hle := hdom_le n
    dsimp only [rIn] at hle
    rw [mul_assoc (n : ℝ) lam Real.pi]
    exact (mul_le_mul_of_nonneg_left hre (by positivity)).trans hle
  have hnorm_sum : Summable c := by
    refine Summable.of_norm_bounded hdom_sum fun n ↦ ?_
    have h1 : ‖c n‖ ≤ (1 + ((n : ℝ) * rIn) ^ 2) * ‖c n‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg ((n : ℝ) * rIn)])
    exact h1.trans (hdom_le n)
  refine ⟨a, hweight_sum, fun t ht ↦ ?_⟩
  have hsum_pos : HasSum (fun n : ℤ ↦ c n * AddCircle.fourier n (t : AddCircle (2 * Real.pi)))
      (Φ_circle (t : AddCircle (2 * Real.pi))) :=
    AddCircle.hasSum_fourier_series_apply_of_summable hnorm_sum (t : AddCircle (2 * Real.pi))
  have hsum_neg :
      HasSum (fun n : ℤ ↦ c n * AddCircle.fourier n ((-t : ℝ) : AddCircle (2 * Real.pi)))
        (Φ_circle ((-t : ℝ) : AddCircle (2 * Real.pi))) :=
    AddCircle.hasSum_fourier_series_apply_of_summable hnorm_sum
      ((-t : ℝ) : AddCircle (2 * Real.pi))
  have hsum_avg : HasSum
      (fun n : ℤ ↦ ((1 / 2 : ℝ) : ℂ) *
        (c n * AddCircle.fourier n (t : AddCircle (2 * Real.pi)) +
          c n * AddCircle.fourier n ((-t : ℝ) : AddCircle (2 * Real.pi))))
      (((1 / 2 : ℝ) : ℂ) *
        (Φ_circle (t : AddCircle (2 * Real.pi)) +
          Φ_circle ((-t : ℝ) : AddCircle (2 * Real.pi)))) :=
    (hsum_pos.add hsum_neg).mul_left ((1 / 2 : ℝ) : ℂ)
  have hsum_re := Complex.reCLM.hasSum hsum_avg
  have htarget_re :
      Complex.reCLM (((1 / 2 : ℝ) : ℂ) *
        (Φ_circle (t : AddCircle (2 * Real.pi)) +
          Φ_circle ((-t : ℝ) : AddCircle (2 * Real.pi)))) =
        (Real.sinc t)⁻¹ := by
    rw [Complex.reCLM_apply, hΦ_circle_coe t, hΦ_circle_coe (-t), hΦ_even t, hΦ_on_rIn t ht]
    simp
    ring
  rw [htarget_re] at hsum_re
  refine hsum_re.congr_fun fun n ↦ ?_
  have hf1 : AddCircle.fourier n (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * ((n : ℝ) * t)) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_pos.ne']
  have hf2 : AddCircle.fourier n ((-t : ℝ) : AddCircle (2 * Real.pi)) =
      Complex.exp (-(Complex.I * ((n : ℝ) * t))) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_pos.ne']
  have hcos_id : ((1 / 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((n : ℝ) * t)) + Complex.exp (-(Complex.I * ((n : ℝ) * t)))) =
      (Real.cos ((n : ℝ) * t) : ℂ) := by
    have h1 : Complex.exp (Complex.I * ((n : ℝ) * t)) =
        Complex.cos (((n : ℝ) * t : ℝ) : ℂ) +
          Complex.sin (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      rw [show Complex.I * (((n : ℝ) : ℂ) * (t : ℂ)) =
          ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    have h2 : Complex.exp (-(Complex.I * ((n : ℝ) * t))) =
        Complex.cos (((n : ℝ) * t : ℝ) : ℂ) -
          Complex.sin (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      have harg : -(Complex.I * (((n : ℝ) : ℂ) * (t : ℂ))) =
          ((-(((n : ℝ) * t : ℝ)) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [h1, h2, ← Complex.ofReal_cos]
    push_cast
    ring
  rw [Complex.reCLM_apply, hf1, hf2]
  have hprod : ((1 / 2 : ℝ) : ℂ) *
      (c n * Complex.exp (Complex.I * ((n : ℝ) * t)) +
        c n * Complex.exp (-(Complex.I * ((n : ℝ) * t)))) =
      c n * (Real.cos ((n : ℝ) * t) : ℂ) := by
    calc ((1 / 2 : ℝ) : ℂ) *
          (c n * Complex.exp (Complex.I * ((n : ℝ) * t)) +
            c n * Complex.exp (-(Complex.I * ((n : ℝ) * t))))
        = c n * (((1 / 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((n : ℝ) * t)) +
              Complex.exp (-(Complex.I * ((n : ℝ) * t))))) := by ring
      _ = c n * (Real.cos ((n : ℝ) * t) : ℂ) := by rw [hcos_id]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  dsimp [a]
  ring

/-- **Uniform Bound on the Spectral Inverse of Chebyshev Averaging**: for every `λ ∈ (0, 1)`,
there exists a constant `C > 0` independent of `r ≥ 1` and `p ∈ Polynomial.degreeLE ℝ (r - 1)`
such that
`‖(chebyshevAvgPolyInv (λ * π / r) p).toContinuousMapOn _‖ ≤ C * ‖p.toContinuousMapOn _‖`. -/
theorem exists_uniform_bound_chebyshevAvgPolyInv {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ}, 1 ≤ r → ∀ {p : ℝ[X]},
      p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) →
      ‖(chebyshevAvgPolyInv (lam * Real.pi / r) p).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
        C * ‖p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  -- Step 1: Obtain the cosine series representation of `(Real.sinc t)⁻¹` on `[-λπ, λπ]`.
  obtain ⟨a, ha_sum, ha_hasSum⟩ := exists_cosine_series_inv_sinc hlam0 hlam1
  let S : ℝ := ∑' n : ℤ, (1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|
  have hS0 : 0 ≤ S := tsum_nonneg fun n ↦ mul_nonneg (by positivity) (abs_nonneg _)
  refine ⟨S + 1, by linarith, fun {r} hr {p} hp ↦ ?_⟩
  let ρ : ℝ := lam * Real.pi / r
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hρ_pos : 0 < ρ := div_pos (mul_pos hlam0 Real.pi_pos) hr_pos
  have hp_deg : p.natDegree ≤ r - 1 :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
  let M : ℝ := ‖p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
  have hM0 : 0 ≤ M := norm_nonneg _
  refine (ContinuousMap.norm_le _ (mul_nonneg (by linarith) hM0)).mpr fun y ↦ ?_
  rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  -- Step 2: Express `(chebyshevAvgPolyInv ρ p).eval y.val` as a `ℤ`-series of trigonometric modes.
  have hinv_exp :
      (chebyshevAvgPolyInv ρ p).eval y.val =
        ∑ m ∈ Finset.range r,
          Real.sinc ρ * (Real.sinc (((m : ℝ) + 1) * ρ))⁻¹ *
            (chebyshevUCoeff p m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val) := by
    have hsum := congrArg (Polynomial.eval y.val)
      (chebyshevAvgPolyInv_eq_sum_of_natDegree_le ρ hp_deg)
    rw [show r - 1 + 1 = r by omega] at hsum
    rw [hsum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, chebyshevAvgEig_def, inv_div]
    ring
  have hseries :
      HasSum
        (fun n : ℤ ↦ Real.sinc ρ * a n *
          ∑ m ∈ Finset.range r, chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ)) *
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val)
        ((chebyshevAvgPolyInv ρ p).eval y.val) := by
    have hterm : ∀ m ∈ Finset.range r,
        HasSum
          (fun n : ℤ ↦
            Real.sinc ρ *
              (chebyshevUCoeff p m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val) *
              (a n * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ))))
          (Real.sinc ρ * (Real.sinc (((m : ℝ) + 1) * ρ))⁻¹ *
            (chebyshevUCoeff p m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val)) := by
      intro m hm
      have hm_lt : m < r := Finset.mem_range.mp hm
      have hm_le : ((m : ℝ) + 1) ≤ (r : ℝ) := by
        have : m + 1 ≤ r := hm_lt
        exact_mod_cast this
      have ht_bd : |((m : ℝ) + 1) * ρ| ≤ lam * Real.pi := by
        have hpos : 0 ≤ ((m : ℝ) + 1) * ρ := mul_nonneg (by positivity) hρ_pos.le
        rw [abs_of_nonneg hpos]
        calc ((m : ℝ) + 1) * ρ ≤ (r : ℝ) * (lam * Real.pi / r) :=
              mul_le_mul_of_nonneg_right hm_le hρ_pos.le
          _ = lam * Real.pi := mul_div_cancel₀ _ hr_pos.ne'
      have hhs := (ha_hasSum (((m : ℝ) + 1) * ρ) ht_bd).mul_left
        (Real.sinc ρ * (chebyshevUCoeff p m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val))
      have hhs' := hhs.congr_fun fun n ↦ by
        have harg : (n : ℝ) * (((m : ℝ) + 1) * ρ) = ((m : ℝ) + 1) * ((n : ℝ) * ρ) := by ring
        rw [harg]
      convert hhs' using 1
      ring
    have hsum_all := hasSum_sum hterm
    rw [← hinv_exp] at hsum_all
    refine hsum_all.congr_fun fun n ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  -- Step 3: Bound each `ℤ`-summand using `abs_sum_chebyshevUCoeff_cos_mul_U_le` and sum over `ℤ`.
  have hterm_norm : ∀ n : ℤ,
      ‖Real.sinc ρ * a n *
        ∑ m ∈ Finset.range r, chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ)) *
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val‖ ≤
        ((1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) * M := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hsinc_bd : |Real.sinc ρ| ≤ 1 := Real.abs_sinc_le_one ρ
    have hmode := abs_sum_chebyshevUCoeff_cos_mul_U_le hr hp ((n : ℝ) * ρ) y.property
    have hprod_eq : ((n : ℝ) * ρ) * (r : ℝ) = (n : ℝ) * lam * Real.pi := by
      dsimp [ρ]
      field_simp [hr_pos.ne']
    rw [hprod_eq] at hmode
    calc |Real.sinc ρ| * |a n| *
            |∑ m ∈ Finset.range r,
              chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ)) *
                (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val|
        ≤ 1 * |a n| * ((1 + ((n : ℝ) * lam * Real.pi) ^ 2) * M) := by
          gcongr
      _ = ((1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) * M := by ring
  have hdom_sum : Summable (fun n : ℤ ↦ ((1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) * M) :=
    ha_sum.mul_right M
  have hterm_sum : Summable (fun n : ℤ ↦
      ‖Real.sinc ρ * a n *
        ∑ m ∈ Finset.range r, chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ)) *
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hdom_sum
  have habs_val : |(chebyshevAvgPolyInv ρ p).eval y.val| ≤
      ∑' n : ℤ, ((1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) * M := by
    rw [← hseries.tsum_eq]
    calc ‖∑' n : ℤ, Real.sinc ρ * a n *
            ∑ m ∈ Finset.range r,
              chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ)) *
                (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val‖
        ≤ ∑' n : ℤ,
            ‖Real.sinc ρ * a n *
              ∑ m ∈ Finset.range r,
                chebyshevUCoeff p m * Real.cos (((m : ℝ) + 1) * ((n : ℝ) * ρ)) *
                  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y.val‖ :=
          norm_tsum_le_tsum_norm hterm_sum
      _ ≤ ∑' n : ℤ, ((1 + ((n : ℝ) * lam * Real.pi) ^ 2) * |a n|) * M :=
          hterm_sum.tsum_le_tsum hterm_norm hdom_sum
  rw [tsum_mul_right] at habs_val
  exact habs_val.trans (mul_le_mul_of_nonneg_right (by linarith) hM0)

end UniformInverseBound

/-! ### 2. Logarithmic Lower Bounds for Averaging-Reproducing Polynomial Operators -/

section LogarithmicLowerBound

private lemma toContinuousMapOn_Icc_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (fun p : ℝ[X] ↦ p.toContinuousMapOn (Set.Icc a b)) := by
  intro p q hpq
  refine Polynomial.eq_of_infinite_eval_eq p q ((Set.Icc_infinite hab).mono fun x hx ↦ ?_)
  have hx' := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f ⟨x, hx⟩) hpq
  simpa [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] using hx'

private lemma lam_pi_div_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {r : ℕ} (hr : 1 ≤ r) :
    0 < lam * Real.pi / r ∧ lam * Real.pi / r < Real.pi / r ∧
      lam * Real.pi / r < Real.pi := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hρ_pos : 0 < lam * Real.pi / r := div_pos (mul_pos hlam0 Real.pi_pos) hr_pos
  have hρ_lt_r : lam * Real.pi / r < Real.pi / r :=
    div_lt_div_of_pos_right (mul_lt_of_lt_one_left Real.pi_pos hlam1) hr_pos
  have hρ_lt_pi : lam * Real.pi / r < Real.pi :=
    lt_of_lt_of_le hρ_lt_r (div_le_self Real.pi_pos.le hr_ge_one)
  exact ⟨hρ_pos, hρ_lt_r, hρ_lt_pi⟩

/-- **Logarithmic Lower Bound ($\log r$ form)**: for every $\lambda \in (0, 1)$, there exist
constants $A > 0$ and $B > 0$ independent of $r \ge 1$ and $L$ such that every bounded linear
operator $L : C([-1, 1], \mathbb{R}) \to C([-1, 1], \mathbb{R})$ mapping into
`Polynomial.degreeLE ℝ (r - 1)` and reproducing `Approximation.chebyshevAvg (λ * π / r)` on
`Polynomial.degreeLE ℝ (r - 1)` satisfies $\|L\| \ge A \log r - B$. -/
theorem exists_norm_ge_log_of_reproduces_chebyshevAvg {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {r : ℕ}, 1 ≤ r →
        ∀ {L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)},
          (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) →
          (∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
              chebyshevAvg (lam * Real.pi / r) (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) →
          A * Real.log (r : ℝ) - B ≤ ‖L‖ := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_uniform_bound_chebyshevAvgPolyInv hlam0 hlam1
  refine ⟨2 / (C * Real.pi ^ 2), 1 / (2 * C), by positivity, by positivity, ?_⟩
  intro r hr L hRange hRepr
  let ρ : ℝ := lam * Real.pi / r
  obtain ⟨hρ_pos, hρ_lt_r, hρ_lt_pi⟩ := lam_pi_div_bounds hlam0 hlam1 hr
  -- Step 1: Extract the unique linear polynomial selector `polyOf : C([-1, 1], ℝ) → ℝ[X]`.
  let polyOf : C(Set.Icc (-1 : ℝ) 1, ℝ) → ℝ[X] := fun f ↦ Classical.choose (hRange f)
  have hpolyOf_mem : ∀ f, polyOf f ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) :=
    fun f ↦ (Classical.choose_spec (hRange f)).1
  have hpolyOf_eq : ∀ f, L f = (polyOf f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) :=
    fun f ↦ (Classical.choose_spec (hRange f)).2
  have hinj := toContinuousMapOn_Icc_injective (by norm_num : (-1 : ℝ) < 1)
  have h_toAdd : ∀ p q : ℝ[X], (p + q).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) + q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) :=
    fun p q ↦ by ext x; simp
  have h_toSmul : ∀ (c : ℝ) (p : ℝ[X]), (c • p).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      c • p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) :=
    fun c p ↦ by ext x; simp
  have hpolyOf_add : ∀ f g, polyOf (f + g) = polyOf f + polyOf g := fun f g ↦ by
    refine hinj ?_
    dsimp only
    rw [h_toAdd, ← hpolyOf_eq f, ← hpolyOf_eq g, ← hpolyOf_eq (f + g), L.map_add]
  have hpolyOf_smul : ∀ (c : ℝ) f, polyOf (c • f) = c • polyOf f := fun c f ↦ by
    refine hinj ?_
    dsimp only
    rw [h_toSmul, ← hpolyOf_eq f, ← hpolyOf_eq (c • f), L.map_smul]
  -- Step 2: Compose with `chebyshevAvgPolyInv ρ` to obtain a polynomial projection `P`.
  let P : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (chebyshevAvgPolyInv ρ (polyOf f)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
        map_add' := fun f g ↦ by
          rw [hpolyOf_add, (chebyshevAvgPolyInv ρ).map_add, h_toAdd]
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, hpolyOf_smul, (chebyshevAvgPolyInv ρ).map_smul, h_toSmul] }
      (C * ‖L‖)
      fun f ↦ by
        have hbd1 : ‖(chebyshevAvgPolyInv ρ (polyOf f)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
            C * ‖(polyOf f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          hC_bd hr (hpolyOf_mem f)
        have hbd2 : ‖L f‖ ≤ ‖L‖ * ‖f‖ := L.le_opNorm f
        rw [← hpolyOf_eq f] at hbd1
        calc ‖(chebyshevAvgPolyInv ρ (polyOf f)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
            ≤ C * ‖L f‖ := hbd1
          _ ≤ C * (‖L‖ * ‖f‖) := mul_le_mul_of_nonneg_left hbd2 hC_pos.le
          _ = C * ‖L‖ * ‖f‖ := by ring
  have hP_norm : ‖P‖ ≤ C * ‖L‖ :=
    LinearMap.mkContinuous_norm_le _ (mul_nonneg hC_pos.le (norm_nonneg L)) _
  have hP_range : ∀ f, ∃ q ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
      P f = q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := fun f ↦
    ⟨chebyshevAvgPolyInv ρ (polyOf f), chebyshevAvgPolyInv_mem_degreeLE ρ (hpolyOf_mem f), rfl⟩
  have hP_fix : ∀ q ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
      P (q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    intro q hq
    have hpoly_q : polyOf (q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = chebyshevAvgPoly ρ q := by
      refine hinj ?_
      dsimp only
      rw [← hpolyOf_eq, hRepr q hq, chebyshevAvg_toContinuousMapOn_poly hρ_pos.le hρ_lt_pi q]
    change (chebyshevAvgPolyInv ρ
        (polyOf (q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)))).toContinuousMapOn
        (Set.Icc (-1 : ℝ) 1) = q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    rw [hpoly_q]
    obtain ⟨_, hm_lt⟩ := rho_lt_pi_and_mul_lt_pi_of_degreeLE hr hρ_pos.le hρ_lt_r hq
    rw [chebyshevAvgPolyInv_chebyshevAvgPoly hρ_pos.le hρ_lt_pi hm_lt]
  -- Step 3: Apply the Kharshiladze–Lozinski lower bound to `P`.
  have hkl := kharshiladze_lozinski_Icc_neg_one_one_add_one (r - 1) P hP_range hP_fix
  have hr_cast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
    have : (r - 1) + 1 = r := by omega
    exact_mod_cast this
  rw [hr_cast] at hkl
  have hle : 2 / Real.pi ^ 2 * Real.log (r : ℝ) - 1 / 2 ≤ C * ‖L‖ := hkl.trans hP_norm
  have hmul : C * (2 / (C * Real.pi ^ 2) * Real.log (r : ℝ) - 1 / (2 * C)) =
      2 / Real.pi ^ 2 * Real.log (r : ℝ) - 1 / 2 := by
    field_simp [hC_pos.ne', Real.pi_pos.ne']
  rw [← hmul] at hle
  exact le_of_mul_le_mul_left hle hC_pos

/-- **Logarithmic Lower Bound ($\log(r + 1)$ form)**: shifted-logarithm version of
`PaperLib.Approximation.exists_norm_ge_log_of_reproduces_chebyshevAvg`. -/
theorem exists_norm_ge_log_add_one_of_reproduces_chebyshevAvg {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {r : ℕ}, 1 ≤ r →
        ∀ {L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)},
          (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) →
          (∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
              chebyshevAvg (lam * Real.pi / r) (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) →
          A * Real.log ((r : ℝ) + 1) - B ≤ ‖L‖ := by
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_norm_ge_log_of_reproduces_chebyshevAvg hlam0 hlam1
  refine ⟨A, B + A * Real.log 2, hA, add_pos hB (mul_pos hA (Real.log_pos one_lt_two)), ?_⟩
  intro r hr L hRange hRepr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog_le : Real.log ((r : ℝ) + 1) ≤ Real.log (r : ℝ) + Real.log 2 := by
    rw [← Real.log_mul hr_pos.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hbd_r := hbd hr hRange hRepr
  nlinarith

/-- **Logarithmic lower bound for post-averaged polynomial projections**: for any
$\lambda \in (0, 1)$, there exist $A, B > 0$ such that every polynomial projection $L$ onto
`Polynomial.degreeLE ℝ (r - 1)` satisfies $\|(K_{\lambda\pi/r}) \circ L\| \ge A \log r - B$. -/
theorem exists_norm_comp_chebyshevAvg_ge_log {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {r : ℕ}, 1 ≤ r →
        ∀ {L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)},
          (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) →
          (∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
              p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) →
          A * Real.log (r : ℝ) - B ≤ ‖(chebyshevAvg (lam * Real.pi / r)).comp L‖ := by
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_norm_ge_log_of_reproduces_chebyshevAvg hlam0 hlam1
  refine ⟨A, B, hA, hB, fun {r} hr {L} hRange hFix ↦ ?_⟩
  let ρ : ℝ := lam * Real.pi / r
  obtain ⟨hρ_pos, _, hρpi⟩ := lam_pi_div_bounds hlam0 hlam1 hr
  refine hbd hr (fun f ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨p, hp, hLf⟩ := hRange f
    refine ⟨chebyshevAvgPoly ρ p, chebyshevAvgPoly_mem_degreeLE ρ hp, ?_⟩
    change chebyshevAvg ρ (L f) = _
    rw [hLf, chebyshevAvg_toContinuousMapOn_poly hρ_pos.le hρpi p]
  · change chebyshevAvg ρ (L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) = _
    rw [hFix p hp]

/-- **Logarithmic lower bound for pre-averaged polynomial projections**: for any
$\lambda \in (0, 1)$, there exist $A, B > 0$ such that every polynomial projection $L$ onto
`Polynomial.degreeLE ℝ (r - 1)` satisfies $\|L \circ (K_{\lambda\pi/r})\| \ge A \log r - B$. -/
theorem exists_norm_chebyshevAvg_comp_ge_log {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {r : ℕ}, 1 ≤ r →
        ∀ {L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)},
          (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) →
          (∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
            L (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
              p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) →
          A * Real.log (r : ℝ) - B ≤ ‖L.comp (chebyshevAvg (lam * Real.pi / r))‖ := by
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_norm_ge_log_of_reproduces_chebyshevAvg hlam0 hlam1
  refine ⟨A, B, hA, hB, fun {r} hr {L} hRange hFix ↦ ?_⟩
  let ρ : ℝ := lam * Real.pi / r
  obtain ⟨hρ_pos, _, hρpi⟩ := lam_pi_div_bounds hlam0 hlam1 hr
  refine hbd hr (fun f ↦ hRange (chebyshevAvg ρ f)) (fun p hp ↦ ?_)
  change L (chebyshevAvg ρ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) = _
  rw [chebyshevAvg_toContinuousMapOn_poly hρ_pos.le hρpi p,
    hFix (chebyshevAvgPoly ρ p) (chebyshevAvgPoly_mem_degreeLE ρ hp)]

end LogarithmicLowerBound

/-! ### 3. Sharpness Results and Private Non-Vacuity Witnesses -/

section Witnesses

private lemma exists_nat_ge_one_log_linear_ge {A : ℝ} (hA : 0 < A) (B M : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ M ≤ A * Real.log (r : ℝ) - B := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ A * Real.log (n : ℝ) - B) Filter.atTop Filter.atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hA).atTop_add
      tendsto_const_nhds
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend M)
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

private theorem constMidpointProjector_reproduces_chebyshevAvg_witness (ρ : ℝ) {A B : ℝ}
    (hB : 0 < B) :
    (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 0,
        constMidpointProjector f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      (∀ p ∈ Polynomial.degreeLE ℝ 0,
        constMidpointProjector (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
          chebyshevAvg ρ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) ∧
      ‖constMidpointProjector‖ = 1 ∧
      A * Real.log ((1 : ℕ) : ℝ) - B < ‖constMidpointProjector‖ := by
  obtain ⟨hrange, hfix, hnorm, _⟩ := constMidpointProjector_witness
  refine ⟨hrange, fun p hp ↦ ?_, hnorm, ?_⟩
  · have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
    rw [hfix p hp, hpC]
    have hc : (Polynomial.C (p.coeff 0)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
        p.coeff 0 • (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) := by
      ext x; simp
    rw [hc, (chebyshevAvg ρ).map_smul, chebyshevAvg_one]
  · rw [hnorm, Nat.cast_one, Real.log_one, mul_zero, zero_sub]
    linarith

private theorem chebyshevAvg_reproducing_non_projection_witness :
    ∃ M : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ),
      (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 1, M f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      (∀ p ∈ Polynomial.degreeLE ℝ 1,
        M (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
          chebyshevAvg (1 / 2 * Real.pi / 2) (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) ∧
      M (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≠
        Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  let L₁ : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          { toFun := fun x ↦
              (f ⟨-1, by norm_num⟩ + f ⟨1, by norm_num⟩) / 2 +
                x.val * (f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩) / 2
            continuous_toFun := by fun_prop }
        map_add' := fun f g ↦ by ext x; simp; ring
        map_smul' := fun c f ↦ by ext x; simp; ring }
      2
      fun f ↦ by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
        rw [Real.norm_eq_abs, ContinuousMap.coe_mk]
        have hm1 : |f ⟨-1, by norm_num⟩| ≤ ‖f‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨-1, by norm_num⟩
        have hp1 : |f ⟨1, by norm_num⟩| ≤ ‖f‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨1, by norm_num⟩
        have hx1 : |x.val| ≤ 1 := abs_le.mpr x.property
        have ht1 : |(f ⟨-1, by norm_num⟩ + f ⟨1, by norm_num⟩) / 2| ≤ ‖f‖ := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ two_pos]
          linarith [abs_add_le (f ⟨-1, by norm_num⟩) (f ⟨1, by norm_num⟩)]
        have ht2 : |x.val * (f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩) / 2| ≤ ‖f‖ := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ two_pos]
          have hsub : |f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩| ≤ 2 * ‖f‖ := by
            linarith [abs_sub (f ⟨1, by norm_num⟩) (f ⟨-1, by norm_num⟩)]
          nlinarith [abs_nonneg (f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩)]
        calc |(f ⟨-1, by norm_num⟩ + f ⟨1, by norm_num⟩) / 2 +
                x.val * (f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩) / 2|
            ≤ |(f ⟨-1, by norm_num⟩ + f ⟨1, by norm_num⟩) / 2| +
                |x.val * (f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩) / 2| := abs_add_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add ht1 ht2
          _ = 2 * ‖f‖ := by ring
  let ρ : ℝ := 1 / 2 * Real.pi / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρpi : ρ < Real.pi := by dsimp [ρ]; linarith [Real.pi_pos]
  let M : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) := (chebyshevAvg ρ).comp L₁
  have hL₁_range : ∀ f, ∃ p ∈ Polynomial.degreeLE ℝ 1,
      L₁ f = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    intro f
    refine ⟨Polynomial.C ((f ⟨-1, by norm_num⟩ + f ⟨1, by norm_num⟩) / 2) +
        Polynomial.C ((f ⟨1, by norm_num⟩ - f ⟨-1, by norm_num⟩) / 2) * Polynomial.X, ?_, ?_⟩
    · rw [Polynomial.mem_degreeLE]
      refine (Polynomial.degree_add_le _ _).trans
        (max_le (Polynomial.degree_C_le.trans (by simp)) ?_)
      exact (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    · ext x
      simp [L₁, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
      ring
  have hL₁_fix : ∀ p ∈ Polynomial.degreeLE ℝ 1,
      L₁ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    intro p hp
    have hp_deg : p.natDegree ≤ 1 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg]
    ext x
    simp [L₁, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
    ring
  refine ⟨M, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨p, hp, hLf⟩ := hL₁_range f
    refine ⟨chebyshevAvgPoly ρ p, chebyshevAvgPoly_mem_degreeLE ρ hp, ?_⟩
    change chebyshevAvg ρ (L₁ f) = _
    rw [hLf, chebyshevAvg_toContinuousMapOn_poly hρ0 hρpi p]
  · intro p hp
    change chebyshevAvg ρ (L₁ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) = _
    rw [hL₁_fix p hp]
  · intro hEq
    have hX1 : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 := by
      rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
    have hMX : M (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        chebyshevAvg ρ (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
      change chebyshevAvg ρ (L₁ (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) = _
      rw [hL₁_fix Polynomial.X hX1]
    have hU1 : (2 : ℝ) • Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
        (Polynomial.Chebyshev.U ℝ 1).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
      ext x
      simp [Polynomial.Chebyshev.U_one]
    have hU1_eig := chebyshevAvg_toContinuousMapOn_U hρ0 hρpi 1
    rw [Nat.cast_one] at hU1_eig
    have hMX_eval : M (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩ =
        chebyshevAvgEig ρ 1 := by
      have h1 : (2 : ℝ) * (chebyshevAvg ρ (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)))
            ⟨1, by norm_num⟩ =
          (chebyshevAvg ρ ((Polynomial.Chebyshev.U ℝ 1).toContinuousMapOn
            (Set.Icc (-1 : ℝ) 1))) ⟨1, by norm_num⟩ := by
        rw [← hU1, (chebyshevAvg ρ).map_smul, smul_apply, smul_eq_mul]
      rw [hU1_eig] at h1
      have hU1_at1 : ((Polynomial.Chebyshev.U ℝ 1).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
          ⟨1, by norm_num⟩ = 2 := by
        simp [Polynomial.Chebyshev.U_one]
      rw [smul_apply, smul_eq_mul, hU1_at1] at h1
      rw [hMX]
      linarith
    have heq1 := congrArg (fun g : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ g ⟨1, by norm_num⟩) hEq
    rw [hMX_eval] at heq1
    have hX_at1 : (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩ = 1 := by
      simp
    rw [hX_at1] at heq1
    have hρ_val : ρ = Real.pi / 4 := by dsimp [ρ]; ring
    have heig_lt : chebyshevAvgEig ρ 1 < 1 := by
      rw [chebyshevAvgEig_eq_div (by positivity) hρpi 1, hρ_val]
      norm_num
      have hsqrt2 : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        show (1 : ℝ) / (2 * (Real.sqrt 2 / 2)) = 1 / Real.sqrt 2 by ring,
        div_lt_one (by positivity)]
      exact hsqrt2
    linarith

/-- **Essentialness of reproducing `Approximation.chebyshevAvg`**: the zero operator maps into
`Polynomial.degreeLE ℝ (r - 1)` for every `r ≥ 1`, fails to reproduce `chebyshevAvg`, and violates
`A * Real.log r - B ≤ ‖0‖` for sufficiently large `r`. -/
theorem zero_operator_violates_reproduces_chebyshevAvg_bound {A B : ℝ} (hA : 0 < A) (ρ : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧
      (∀ f, ∃ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
        (0 : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) f =
          p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
      ¬ (∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
          (0 : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
            (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
            chebyshevAvg ρ (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) ∧
      ‖(0 : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))‖ <
        A * Real.log (r : ℝ) - B := by
  obtain ⟨r, hr_ge, hr_gt⟩ := exists_nat_ge_one_log_linear_ge hA B 1
  refine ⟨r, hr_ge, fun _ ↦ ⟨0, Submodule.zero_mem _, by ext x; simp⟩, ?_, ?_⟩
  · intro hRepr
    have h1mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
      rw [Polynomial.mem_degreeLE, Polynomial.degree_one]
      exact Nat.cast_le.mpr (Nat.zero_le _)
    have heq := hRepr 1 h1mem
    have h1 : (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) = 1 := by ext; simp
    rw [h1, chebyshevAvg_one] at heq
    have h01 := congrArg (fun g : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ g ⟨0, by norm_num⟩) heq
    simp at h01
  · rw [ContinuousLinearMap.opNorm_zero]
    linarith

/-- **Essentialness of polynomial range**: `Approximation.chebyshevAvg (1 / 2 * Real.pi / r)`
reproduces itself on `Polynomial.degreeLE ℝ (r - 1)`, has norm `1`, fails to map into
`Polynomial.degreeLE ℝ (r - 1)` at `r = 2` (witnessed on `U_2`), and violates
`A * Real.log r - B ≤ ‖chebyshevAvg _‖` for sufficiently large `r`. -/
theorem chebyshevAvg_violates_range_bound {A B : ℝ} (hA : 0 < A) :
    (¬ ∃ p ∈ Polynomial.degreeLE ℝ 1,
        chebyshevAvg (1 / 2 * Real.pi / 2)
            ((Polynomial.Chebyshev.U ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
          p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ∧
    ∃ r : ℕ, 1 ≤ r ∧
      ‖chebyshevAvg (1 / 2 * Real.pi / r)‖ < A * Real.log (r : ℝ) - B := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hp_eq⟩
    let ρ : ℝ := 1 / 2 * Real.pi / 2
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρpi : ρ < Real.pi := by dsimp [ρ]; linarith [Real.pi_pos]
    have hU2 := chebyshevAvg_toContinuousMapOn_U hρ0 hρpi 2
    rw [Nat.cast_ofNat] at hU2
    rw [hU2] at hp_eq
    have hsmul : chebyshevAvgEig ρ 2 •
          (Polynomial.Chebyshev.U ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
        (Polynomial.C (chebyshevAvgEig ρ 2) * Polynomial.Chebyshev.U ℝ 2).toContinuousMapOn
          (Set.Icc (-1 : ℝ) 1) := by
      ext x; simp
    rw [hsmul] at hp_eq
    have hpoly := toContinuousMapOn_Icc_injective (by norm_num : (-1 : ℝ) < 1) hp_eq
    have heig_pos : 0 < chebyshevAvgEig ρ 2 := by
      refine chebyshevAvgEig_pos hρ0 hρpi ?_
      dsimp [ρ]
      linarith [Real.pi_pos]
    have hdeg_lhs : (Polynomial.C (chebyshevAvgEig ρ 2) *
        Polynomial.Chebyshev.U ℝ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul heig_pos.ne',
        show (Polynomial.Chebyshev.U ℝ 2) = Polynomial.Chebyshev.U ℝ ((2 : ℕ) : ℤ) from rfl,
        Polynomial.Chebyshev.natDegree_U_natCast]
    have hdeg_p : p.natDegree ≤ 1 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
    rw [hpoly] at hdeg_lhs
    omega
  · obtain ⟨r, hr_ge, hr_gt⟩ := exists_nat_ge_one_log_linear_ge hA B 2
    refine ⟨r, hr_ge, ?_⟩
    rw [norm_chebyshevAvg_eq_one]
    linarith

/-- **Boundary sharpness at `λ = 1`, `r = 2`**: at `ρ = π / 2`, the eigenvalue on `U_1` vanishes
(`Approximation.chebyshevAvgEig (π / 2) 1 = 0`) and `Approximation.chebyshevAvg (π / 2)`
annihilates `U_1` on `[-1, 1]`, showing the strict inequality `ρ < π / r` (`λ < 1`) is essential for
invertibility on `Polynomial.degreeLE ℝ (r - 1)`. -/
theorem chebyshevAvgEig_pi_div_two_eq_zero :
    chebyshevAvgEig (Real.pi / 2) 1 = 0 ∧
      chebyshevAvg (Real.pi / 2)
        ((Polynomial.Chebyshev.U ℝ 1).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0 := by
  have heig : chebyshevAvgEig (Real.pi / 2) 1 = 0 := by
    rw [chebyshevAvgEig_eq_div (by positivity) (by linarith [Real.pi_pos]) 1]
    rw [show (((1 : ℕ) : ℝ) + 1) * (Real.pi / 2) = Real.pi by norm_num; ring, Real.sin_pi,
      zero_div]
  refine ⟨heig, ?_⟩
  have hU1 := chebyshevAvg_toContinuousMapOn_U (ρ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) 1
  rw [Nat.cast_one] at hU1
  rw [hU1, heig, zero_smul]

end Witnesses

end PaperLib.Approximation

end
