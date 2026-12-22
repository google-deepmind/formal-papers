module

public import PaperLib.NumericalAnalysis.Approximation.HermitePade
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Analytic Convergence and Remainder Expansions for Hermite–Jacobi Approximations

Analytic properties of formal Hermite–Jacobi approximants `(P, Q)` over `ℂ`:

1. Whenever `f : Fin k → ℂ⟦X⟧` has convergence radius strictly exceeding `R` (in particular
   `R = 1` on the closed unit disc) and `Q(z) ≠ 0` on `{z | ‖z‖ ≤ R}`, both `f j` and the
   rational fraction `P j / Q` admit convergent power series around `0` on an open disc of radius
   `R' > R`, and their difference `f_j(z) - P_j(z) / Q(z)` expands on `{z | ‖z‖ ≤ R}` as a
   norm-summable power series starting at degree `n + m + 1` with convergence radius strictly
   exceeding `R`:
   `HasSum (fun l ↦ (f j - P j * Q⁻¹).coeff (n + m + 1 + l) * z ^ (n + m + 1 + l))
     ((f j).evalSeries z - (P j).eval z / Q.eval z)`.
2. Rescaling invariance: for `r ∈ ℂ` with `r ≠ 0`, replacing `f` by `f_r(z) := f(r z)` scales the
   Hermite–Jacobi polynomials to `(P(r z), Q(r z))`; if each `f j` has positive radius of
   convergence and `Q(0) ≠ 0`, then for sufficiently small `0 < r < 1`, both `1 < (f_r j).radius`
   and `Q(r z) ≠ 0` on `‖z‖ ≤ 1`.
3. GCD denominator reduction and univariate (`k = 1`) complex-to-real descent for pole-free
   Hermite–Jacobi rational functions.

## Main declarations

* `PowerSeries.isRestricted_inv_poly_of_ne_zero`: if `Q : ℂ[X]` has no zeros on
  `Metric.closedBall 0 R` (`0 < R`), then the reciprocal power series `(Q : ℂ⟦X⟧)⁻¹` has
  convergence radius strictly exceeding `R` and evaluates to `(Q.eval z)⁻¹` on
  `Metric.closedBall 0 R`.
* `PowerSeries.analytic_hermiteJacobi_remainder_hasSum`: if `(P, Q)` is a complex Hermite–Jacobi
  approximant to `f`, each `f j` has `ENNReal.ofReal R < (f j).radius` (`0 < R`), and
  `∀ z ∈ Metric.closedBall 0 R, Q.eval z ≠ 0`, then for every `z` with `‖z‖ ≤ R` and every `j`,
  the remainder `(f j).evalSeries z - (P j).eval z / Q.eval z` is the norm-summable sum
  `∑' l, (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹).coeff (n + m + 1 + l) * z ^ (n + m + 1 + l)`.
* `PowerSeries.exists_gt_summable_norm_coeff_hermiteJacobi_remainder`: exponential decay bound
  `∃ ρ > R, ∀ j, Summable (fun l ↦ ‖(f j - P j * Q⁻¹).coeff l‖ * ρ ^ l)`.
* `PowerSeries.IsHermiteJacobiApprox.rescale`: rescaling a Hermite–Jacobi approximant by `r`.
* `PowerSeries.exists_rescale_radius_gt_and_ne_zero`: rescaling lemma guaranteeing radius `> 1`
  and denominator nonvanishing on `closedBall 0 1` for sufficiently small `0 < r < 1`.
* `PowerSeries.IsHermiteJacobiApprox.exists_reduced_of_no_poles`,
  `PowerSeries.exists_real_reduced_hermiteJacobi_of_complex_fin_one`: GCD denominator reduction
  and univariate (`k = 1`) real descent.

## References

* A. P. Starovoitov, I. V. Kruglikov, *Existence and explicit form of nonlinear
  Hermite-Chebyshev approximations*, arXiv:2502.03880 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal Polynomial PowerSeries

namespace PowerSeries

section AnalyticRemainder

/-- Over `ℂ`, if a polynomial `Q : ℂ[X]` has no zeros on the closed ball `Metric.closedBall 0 R`
with `0 < R`, then there exists `R₁ > R` such that `Q.eval z ≠ 0` on `Metric.ball 0 R₁`, the
formal power series inverse `(Q : ℂ⟦X⟧)⁻¹` has radius at least `ENNReal.ofReal R₁`, and on
`Metric.closedBall 0 R` we have `HasSum (fun k ↦ coeff k ((Q : ℂ⟦X⟧)⁻¹) * z ^ k) (Q.eval z)⁻¹`
and `‖z‖ ≤ R → Summable (fun k ↦ ‖coeff k ((Q : ℂ⟦X⟧)⁻¹) * z ^ k‖)`. -/
theorem isRestricted_inv_poly_of_ne_zero {Q : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) R, Q.eval z ≠ 0) :
    ∃ R₁ : ℝ, R < R₁ ∧ ENNReal.ofReal R₁ ≤ ((Q : ℂ⟦X⟧)⁻¹).radius ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        Summable (fun k ↦ ‖coeff k ((Q : ℂ⟦X⟧)⁻¹) * z ^ k‖) ∧
          HasSum (fun k ↦ coeff k ((Q : ℂ⟦X⟧)⁻¹) * z ^ k) (Q.eval z)⁻¹ := by
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hz := hQ 0 (Metric.mem_closedBall_self hR.le)
    simp [h0] at hz
  have hroots : ∀ w ∈ Q.roots, R < ‖w‖ := by
    intro w hw
    by_contra hle
    push Not at hle
    have hmem : w ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall, dist_zero_right]
    exact hQ w hmem ((Polynomial.mem_roots hQ_ne).mp hw)
  have hex : ∃ R₁ : ℝ, R < R₁ ∧ ∀ w ∈ Q.roots, R₁ < ‖w‖ := by
    by_cases hne : Q.roots = 0
    · refine ⟨R + 1, lt_add_one R, fun w hw ↦ ?_⟩
      simp [hne] at hw
    · have hne' : Q.roots.toFinset.Nonempty := by
        obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne
        exact ⟨w, Multiset.mem_toFinset.mpr hw⟩
      let S : Finset ℝ := Q.roots.toFinset.image (‖·‖)
      have hSne : S.Nonempty := hne'.image _
      let rmin : ℝ := S.min' hSne
      have hrmin : R < rmin := by
        obtain ⟨w, hw, hwn⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        calc
          R < ‖w‖ := hroots w (Multiset.mem_toFinset.mp hw)
          _ = rmin := hwn
      refine ⟨(R + rmin) / 2, by linarith, fun w hw ↦ ?_⟩
      have hwS : ‖w‖ ∈ S := Finset.mem_image.mpr ⟨w, Multiset.mem_toFinset.mpr hw, rfl⟩
      have hle : rmin ≤ ‖w‖ := Finset.min'_le S _ hwS
      linarith
  rcases hex with ⟨R₁, hRR₁, hroots₁⟩
  have hR₁_pos : 0 < R₁ := hR.trans hRR₁
  have hne_ball : ∀ z ∈ Metric.ball (0 : ℂ) R₁, Q.eval z ≠ 0 := by
    intro z hz hQz
    have hmem : z ∈ Q.roots := (Polynomial.mem_roots hQ_ne).mpr hQz
    have hz_norm : ‖z‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    linarith [hroots₁ z hmem]
  let g_inv : ℂ → ℂ := fun z ↦ (Q.eval z)⁻¹
  have hg_an : AnalyticOnNhd ℂ g_inv (Metric.ball 0 R₁) := fun z hz ↦
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q) z (Set.mem_univ _)).inv (hne_ball z hz)
  let T : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k g_inv 0
  have hT_hasSum : ∀ z ∈ Metric.ball 0 R₁, HasSum (fun k ↦ coeff k T * z ^ k) (g_inv z) :=
    fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hg_an.differentiableOn hz).congr_fun
      fun k ↦ by simp only [T, coeff_mk, sub_zero, smul_eq_mul]; ring
  have hR₁_le_T : ENNReal.ofReal R₁ ≤ T.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < R₁ := (ENNReal.ofReal_lt_ofReal_iff hR₁_pos).mp (by simpa using hs)
    have hsum := hT_hasSum (s : ℂ) (by simpa [Metric.mem_ball, dist_zero_right] using hs_lt)
    have hlim : Tendsto (fun k ↦ ‖coeff k T * (s : ℂ) ^ k‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hsum.summable.tendsto_atTop_zero.norm
    have hrestr : IsRestricted (s : ℝ) T := by
      rw [PowerSeries.isRestricted_iff']
      exact hlim.congr fun k ↦ by simp [norm_pow]
    simpa using le_radius_of_isRestricted hrestr
  have hT_disc : T.OnOpenDisc R₁ := by
    rw [onOpenDisc_iff]
    intro s hs hsR₁
    refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hR₁_le_T)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hR₁_pos).mpr hsR₁
  have hQ_disc : (Q : ℂ⟦X⟧).OnOpenDisc R₁ :=
    (TauCeti.PowerSeries.isRestricted_polynomial Q (c := R₁)).onOpenDisc
  have hTQ_eq : T * (Q : ℂ⟦X⟧) = 1 := by
    have hev_eval : ∀ z ∈ Metric.ball (0 : ℂ) R₁, (T * (Q : ℂ⟦X⟧)).evalSeries z = 1 :=
      fun z hz ↦ by
        rw [evalSeries_eq_evalAt, hT_disc.evalAt_mul hQ_disc
          (by simpa [Metric.mem_ball, dist_zero_right] using hz), ← evalSeries_eq_evalAt,
          ← evalSeries_eq_evalAt, evalSeries_def, (hT_hasSum z hz).tsum_eq, evalSeries_coe]
        exact inv_mul_cancel₀ (hne_ball z hz)
    have hR₁_le_TQ : ENNReal.ofReal R₁ ≤ (T * (Q : ℂ⟦X⟧)).radius :=
      ENNReal.le_of_forall_nnreal_lt fun s hs ↦ by
        have hs_lt : (s : ℝ) < R₁ := (ENNReal.ofReal_lt_ofReal_iff hR₁_pos).mp (by simpa using hs)
        simpa using le_radius_of_isRestricted ((hT_disc.mul hQ_disc).isRestricted
          (r := (s : ℝ)) (by simpa [abs_of_nonneg s.val_nonneg] using hs_lt))
    have hrad_TQ : ENNReal.ofReal R₁ ≤
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (T * (Q : ℂ⟦X⟧))).radius := by
      rwa [← radius_eq_radius_ofScalars ℂ (T * (Q : ℂ⟦X⟧))]
    have hfp1 : HasFPowerSeriesOnBall (T * (Q : ℂ⟦X⟧)).evalSeries
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (T * (Q : ℂ⟦X⟧))) 0
        (ENNReal.ofReal R₁) := by
      have hpos :
          0 < (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (T * (Q : ℂ⟦X⟧))).radius :=
        (ENNReal.ofReal_pos.mpr hR₁_pos).trans_le hrad_TQ
      have hb :=
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (T * (Q : ℂ⟦X⟧))).hasFPowerSeriesOnBall
          hpos
      have hfun : (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (T * (Q : ℂ⟦X⟧))).sum =
          (T * (Q : ℂ⟦X⟧)).evalSeries := by
        ext z; exact (evalSeries_eq_ofScalarsSum _ z).symm
      rw [hfun] at hb
      exact hb.mono (ENNReal.ofReal_pos.mpr hR₁_pos) hrad_TQ
    have h1_coe : (1 : ℂ⟦X⟧) = ((1 : ℂ[X]) : ℂ⟦X⟧) := by simp
    have hfp2 : HasFPowerSeriesOnBall (1 : ℂ⟦X⟧).evalSeries
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (1 : ℂ⟦X⟧)) 0
        (ENNReal.ofReal R₁) := by
      have hpos1 :
          0 < (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (1 : ℂ⟦X⟧)).radius := by
        rw [← radius_eq_radius_ofScalars ℂ (1 : ℂ⟦X⟧), h1_coe, radius_coe]
        simp
      have hb :=
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (1 : ℂ⟦X⟧)).hasFPowerSeriesOnBall
          hpos1
      have hfun : (FormalMultilinearSeries.ofScalars ℂ fun k ↦ coeff k (1 : ℂ⟦X⟧)).sum =
          (1 : ℂ⟦X⟧).evalSeries := by
        ext z; exact (evalSeries_eq_ofScalarsSum _ z).symm
      rw [hfun] at hb
      exact hb.mono (ENNReal.ofReal_pos.mpr hR₁_pos)
        (by rw [← radius_eq_radius_ofScalars ℂ (1 : ℂ⟦X⟧), h1_coe, radius_coe]; exact le_top)
    have hev1 : (T * (Q : ℂ⟦X⟧)).evalSeries =ᶠ[𝓝 0] (1 : ℂ⟦X⟧).evalSeries :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR₁_pos) fun z hz ↦ by
        rw [hev_eval z hz, h1_coe, evalSeries_coe]; simp
    ext k
    exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
      ((hfp1.hasFPowerSeriesAt.congr hev1).eq_formalMultilinearSeries hfp2.hasFPowerSeriesAt)) k
  have hQ0 : PowerSeries.constantCoeff (Q : ℂ⟦X⟧) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
    exact hQ 0 (Metric.mem_closedBall_self hR.le)
  have hT_eq : T = (Q : ℂ⟦X⟧)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hQ0).mpr hTQ_eq
  refine ⟨R₁, hRR₁, hT_eq ▸ hR₁_le_T, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R₁ := by
    have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simpa [Metric.mem_ball, dist_zero_right] using hzn.trans_lt hRR₁
  refine ⟨?_, ?_⟩
  · have hnorm := hT_disc.summable_norm_coeff_mul_pow' (t := z)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
    refine hnorm.congr fun k ↦ ?_
    rw [← hT_eq]
  · rw [← hT_eq]
    exact hT_hasSum z hz_ball

/-- **Analytic remainder expansion for Hermite–Jacobi approximations**:
Suppose `(P, Q)` is a complex Hermite–Jacobi approximant to `f : Fin k → ℂ⟦X⟧` of multi-index
`(n, mVec)`, each `f j` has convergence radius strictly exceeding `R`
(`ENNReal.ofReal R < (f j).radius`), and `Q.eval z ≠ 0` on `Metric.closedBall 0 R` (`0 < R`).
Then for every `j : Fin k` and every `z ∈ Metric.closedBall 0 R`, the remainder
`(f j).evalSeries z - (P j).eval z / Q.eval z` equals the norm-summable shifted power series
`∑' l, (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹).coeff (n + m + 1 + l) * z ^ (n + m + 1 + l)`. -/
theorem analytic_hermiteJacobi_remainder_hasSum {k : ℕ} (f : Fin k → ℂ⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) {P : Fin k → ℂ[X]} {Q : ℂ[X]}
    (hPQ : IsHermiteJacobiApprox f n mVec P Q)
    {R : ℝ} (hR : 0 < R)
    (hRf : ∀ j : Fin k, ENNReal.ofReal R < (f j).radius)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) R, Q.eval z ≠ 0) :
    ∀ j : Fin k, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      HasSum (fun l : ℕ ↦
          (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹).coeff (n + multiIndexOrder mVec + 1 + l) *
            z ^ (n + multiIndexOrder mVec + 1 + l))
        ((f j).evalSeries z - (P j).eval z / Q.eval z) := by
  obtain ⟨R₁, hRR₁, hR₁_inv, hinv⟩ := isRestricted_inv_poly_of_ne_zero hR hQ
  intro j z hz
  have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨r₂, hRr₂, hr₂_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hRf j)
  have hRr₂_real : R < (r₂ : ℝ) := by
    have h0 : (0 : ℝ≥0∞) < (r₂ : ℝ≥0∞) := (ENNReal.ofReal_pos.mpr hR).trans hRr₂
    have hr₂_pos : 0 < (r₂ : ℝ) := NNReal.coe_pos.mpr (by simpa using h0)
    rw [← ENNReal.ofReal_coe_nnreal] at hRr₂
    exact (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mp hRr₂
  have hfj_disc : (f j).OnOpenDisc (r₂ : ℝ) := by
    rw [onOpenDisc_iff]
    intro s hs hsr
    refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hr₂_rad.le)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (hR.trans hRr₂_real)).mpr hsr
  have hfj_norm : Summable fun l : ℕ ↦ ‖coeff l (f j) * z ^ l‖ :=
    hfj_disc.summable_norm_coeff_mul_pow' (hzn.trans_lt hRr₂_real)
  have hfj_hasSum : HasSum (fun l : ℕ ↦ coeff l (f j) * z ^ l) ((f j).evalSeries z) := by
    rw [evalSeries_def]
    exact hfj_norm.of_norm.hasSum
  have hPj_disc : ((P j : ℂ⟦X⟧)).OnOpenDisc (R + 1) :=
    (TauCeti.PowerSeries.isRestricted_polynomial (P j) (c := R + 1)).onOpenDisc
  have hPj_norm : Summable fun l : ℕ ↦ ‖coeff l (P j : ℂ⟦X⟧) * z ^ l‖ :=
    hPj_disc.summable_norm_coeff_mul_pow' (by linarith)
  have hPj_hasSum : HasSum (fun l : ℕ ↦ coeff l (P j : ℂ⟦X⟧) * z ^ l) ((P j).eval z) := by
    rw [← evalSeries_coe (P j) z, evalSeries_def]
    exact hPj_norm.of_norm.hasSum
  have hinv_spec := hinv z hz
  have hinv_norm : Summable fun l : ℕ ↦ ‖coeff l ((Q : ℂ⟦X⟧)⁻¹) * z ^ l‖ := hinv_spec.1
  have hinv_hasSum : HasSum (fun l : ℕ ↦ coeff l ((Q : ℂ⟦X⟧)⁻¹) * z ^ l) (Q.eval z)⁻¹ :=
    hinv_spec.2
  have hprod_eq : ((P j).eval z / Q.eval z) =
      (∑' l, coeff l (P j : ℂ⟦X⟧) * z ^ l) * (∑' l, coeff l ((Q : ℂ⟦X⟧)⁻¹) * z ^ l) := by
    rw [div_eq_mul_inv, hPj_hasSum.tsum_eq, hinv_hasSum.tsum_eq]
  have hprod_cauchy :
      ((∑' l, coeff l (P j : ℂ⟦X⟧) * z ^ l) * (∑' l, coeff l ((Q : ℂ⟦X⟧)⁻¹) * z ^ l)) =
        ∑' l : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal l,
          (coeff kl.1 (P j : ℂ⟦X⟧) * z ^ kl.1) * (coeff kl.2 ((Q : ℂ⟦X⟧)⁻¹) * z ^ kl.2) :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hPj_norm hinv_norm
  have hterm_eq : ∀ l : ℕ,
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal l,
          (coeff kl.1 (P j : ℂ⟦X⟧) * z ^ kl.1) * (coeff kl.2 ((Q : ℂ⟦X⟧)⁻¹) * z ^ kl.2) =
        coeff l ((P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹) * z ^ l := by
    intro l
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  have hprod_summable :
      Summable fun l : ℕ ↦ coeff l ((P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹) * z ^ l := by
    have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hPj_norm hinv_norm
    refine hs.of_norm.congr fun l ↦ ?_
    simpa [mul_assoc] using hterm_eq l
  have hprod_hasSum :
      HasSum (fun l : ℕ ↦ coeff l ((P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹) * z ^ l)
        ((P j).eval z / Q.eval z) := by
    rw [hprod_eq, hprod_cauchy, tsum_congr hterm_eq]
    exact hprod_summable.hasSum
  have hdiff_hasSum :
      HasSum (fun l : ℕ ↦ coeff l (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹) * z ^ l)
        ((f j).evalSeries z - (P j).eval z / Q.eval z) := by
    have hs := hfj_hasSum.sub hprod_hasSum
    refine hs.congr_fun fun l ↦ ?_
    rw [map_sub, sub_mul]
  let N : ℕ := n + multiIndexOrder mVec + 1
  have hprefix : ∀ l ∈ Finset.range N,
      coeff l (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹) * z ^ l = 0 := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hl' : l ≤ n + multiIndexOrder mVec := Nat.lt_succ_iff.mp hl
    rw [hPQ.coeff_sub_mul_inv_eq_zero j hl', zero_mul]
  have hshift := (hasSum_nat_add_iff' N).mpr hdiff_hasSum
  rw [Finset.sum_eq_zero hprefix, sub_zero] at hshift
  refine hshift.congr_fun fun l ↦ ?_
  rw [add_comm N l]

/-- Exponential decay of the Hermite–Jacobi analytic remainder coefficients:
if each `f j` has convergence radius strictly exceeding `R > 0` and `Q` has no zeros on
`Metric.closedBall 0 R`, then there exists `ρ > R` such that
`∑_l ‖coeff l (f j - P j * Q⁻¹)‖ * ρ ^ l` converges for every `j : Fin k`. -/
theorem exists_gt_summable_norm_coeff_hermiteJacobi_remainder {k : ℕ} (f : Fin k → ℂ⟦X⟧)
    {P : Fin k → ℂ[X]} {Q : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hRf : ∀ j : Fin k, ENNReal.ofReal R < (f j).radius)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) R, Q.eval z ≠ 0) :
    ∃ ρ : ℝ, R < ρ ∧ ∀ j : Fin k,
      Summable fun l : ℕ ↦ ‖coeff l (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹)‖ * ρ ^ l := by
  obtain ⟨R₁, hRR₁, hR₁_inv, _⟩ := isRestricted_inv_poly_of_ne_zero hR hQ
  have hmin_f : ∃ R₂ : ℝ, R < R₂ ∧ ∀ j : Fin k, ENNReal.ofReal R₂ ≤ (f j).radius := by
    by_cases hk : k = 0
    · subst hk
      exact ⟨R + 1, lt_add_one R, fun j ↦ j.elim0⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let S : Finset ℝ≥0∞ := Finset.univ.image (fun j : Fin k ↦ (f j).radius)
      have hSne : S.Nonempty :=
        ⟨(f ⟨0, hkpos⟩).radius, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      let rmin := S.min' hSne
      have hrmin_gt : ENNReal.ofReal R < rmin := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        dsimp [rmin]
        rw [← hj]
        exact hRf j
      obtain ⟨r₂, hRr₂, hr₂_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrmin_gt
      have hRr₂_real : R < (r₂ : ℝ) := by
        have h0 : (0 : ℝ≥0∞) < (r₂ : ℝ≥0∞) := (ENNReal.ofReal_pos.mpr hR).trans hRr₂
        have hr₂_pos : 0 < (r₂ : ℝ) := NNReal.coe_pos.mpr (by simpa using h0)
        rw [← ENNReal.ofReal_coe_nnreal] at hRr₂
        exact (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mp hRr₂
      refine ⟨(r₂ : ℝ), hRr₂_real, fun j ↦ ?_⟩
      have hle : rmin ≤ (f j).radius :=
        Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simpa using hr₂_lt.le.trans hle
  rcases hmin_f with ⟨R₂, hRR₂, hR₂_f⟩
  let R₀ : ℝ := min R₁ R₂
  have hRR₀ : R < R₀ := lt_min hRR₁ hRR₂
  let ρ : ℝ := (R + R₀) / 2
  have hRρ : R < ρ := by dsimp [ρ]; linarith
  have hρR₀ : ρ < R₀ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hR.trans hRρ
  have hinv_disc : ((Q : ℂ⟦X⟧)⁻¹).OnOpenDisc R₀ := by
    rw [onOpenDisc_iff]
    intro s hs hsR₀
    refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hR₁_inv)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (hR.trans hRR₁)).mpr (hsR₀.trans_le (min_le_left _ _))
  refine ⟨ρ, hRρ, fun j ↦ ?_⟩
  have hfj_disc : (f j).OnOpenDisc R₀ := by
    rw [onOpenDisc_iff]
    intro s hs hsR₀
    refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ (hR₂_f j))
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (hR.trans hRR₂)).mpr (hsR₀.trans_le (min_le_right _ _))
  have hPj_disc : ((P j : ℂ⟦X⟧)).OnOpenDisc R₀ :=
    (TauCeti.PowerSeries.isRestricted_polynomial (P j) (c := R₀)).onOpenDisc
  have hrem_disc : (f j - (P j : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹).OnOpenDisc R₀ :=
    hfj_disc.sub (hPj_disc.mul hinv_disc)
  have hsum := hrem_disc.summable_norm_coeff_mul_pow' (t := (ρ : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] using hρR₀)
  refine hsum.congr fun l ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]

/-- When `H_{n,\vec{m}}(f) ≠ 0`, the analytic remainder coefficients in
`analytic_hermiteJacobi_remainder_hasSum` satisfy
`(f j - P j * Q⁻¹) = (Q⁻¹) * (Q * f j - P j)` where `(Q * f j - P j)` has explicit
determinantal coefficients `hermiteRemainderCoeff f n mVec j l`. -/
theorem hermiteJacobi_evalSeries_sub_eq {k : ℕ} (f : Fin k → ℂ⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) (hdet : hermiteHadamardDet f n mVec ≠ 0)
    {R : ℝ} (hR : 0 < R)
    (hRf : ∀ j : Fin k, ENNReal.ofReal R < (f j).radius)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (hermiteDenPoly f n mVec).eval z ≠ 0) :
    ∀ j : Fin k, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      HasSum (fun l : ℕ ↦
          coeff (n + multiIndexOrder mVec + 1 + l)
            (f j - (hermiteNumPoly f n mVec j : ℂ⟦X⟧) * (hermiteDenPoly f n mVec : ℂ⟦X⟧)⁻¹) *
            z ^ (n + multiIndexOrder mVec + 1 + l))
        ((f j).evalSeries z - (hermiteNumPoly f n mVec j).eval z /
          (hermiteDenPoly f n mVec).eval z) :=
  analytic_hermiteJacobi_remainder_hasSum f n mVec
    (isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly f n mVec (isUnit_iff_ne_zero.mpr hdet))
    hR hRf hQ

end AnalyticRemainder

section Rescaling

/-- Rescaling a polynomial by `r : R` via `PowerSeries.rescale r` yields the polynomial
obtained by evaluating `X ↦ r * X`, preserving `natDegree` upper bounds. -/
noncomputable def rescalePoly {R : Type*} [CommRing R] (r : R) (P : R[X]) : R[X] :=
  P.comp (Polynomial.C r * Polynomial.X)

@[simp]
theorem coeff_rescalePoly {R : Type*} [CommRing R] (r : R) (P : R[X]) (k : ℕ) :
    (rescalePoly r P).coeff k = r ^ k * P.coeff k := by
  dsimp [rescalePoly]
  rw [Polynomial.comp_C_mul_X_coeff, mul_comm]

@[simp]
theorem coe_rescalePoly {R : Type*} [CommRing R] (r : R) (P : R[X]) :
    ((rescalePoly r P : R[X]) : R⟦X⟧) = PowerSeries.rescale r (P : R⟦X⟧) := by
  ext k
  rw [Polynomial.coeff_coe, coeff_rescalePoly, PowerSeries.coeff_rescale, Polynomial.coeff_coe]

@[simp]
theorem eval_rescalePoly {R : Type*} [CommRing R] (r x : R) (P : R[X]) :
    (rescalePoly r P).eval x = P.eval (r * x) := by
  dsimp [rescalePoly]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Rescaling does not increase polynomial degree: `(rescalePoly r P).natDegree ≤ P.natDegree`. -/
theorem natDegree_rescalePoly_le {R : Type*} [CommRing R] (r : R) (P : R[X]) :
    (rescalePoly r P).natDegree ≤ P.natDegree := by
  dsimp [rescalePoly]
  refine (Polynomial.natDegree_comp_le).trans ?_
  have h1 : (Polynomial.C r * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  simpa using Nat.mul_le_mul_left P.natDegree h1

/-- Rescaling all series in a Hermite–Jacobi approximant by `r` over a field `K` yields a
Hermite–Jacobi approximant to `fun j ↦ PowerSeries.rescale r (f j)` with polynomials
`(fun j ↦ rescalePoly r (P j), rescalePoly r Q)`. -/
theorem IsHermiteJacobiApprox.rescale {K : Type*} [Field K] {k : ℕ} {f : Fin k → K⟦X⟧}
    {n : ℕ} {mVec : Fin k → ℕ} {P : Fin k → K[X]} {Q : K[X]}
    (h : IsHermiteJacobiApprox f n mVec P Q) (r : K) :
    IsHermiteJacobiApprox (fun j ↦ PowerSeries.rescale r (f j)) n mVec
      (fun j ↦ rescalePoly r (P j)) (rescalePoly r Q) := by
  rw [isHermiteJacobiApprox_iff_field] at h ⊢
  rcases h with ⟨hQdeg, hPdeg, hQ0, hvan⟩
  refine ⟨(natDegree_rescalePoly_le r Q).trans hQdeg,
    fun j ↦ (natDegree_rescalePoly_le r (P j)).trans (hPdeg j),
    by simpa using hQ0, fun j l hl ↦ ?_⟩
  rw [coe_rescalePoly, coe_rescalePoly, ← map_mul, ← map_sub, PowerSeries.coeff_rescale,
    hvan j l hl, mul_zero]

/-- **Rescaling into an analytic pole-free unit disc**:
Over `ℂ`, if `f : Fin k → ℂ⟦X⟧` admits a Hermite–Jacobi approximant `(P, Q)` and each `f j` has
positive radius of convergence `0 < (f j).radius`, then for a sufficiently small real `r` with
`0 < r < 1`:
1. `(fun j ↦ PowerSeries.rescale (r : ℂ) (f j))` admits the Hermite–Jacobi approximant
   `(fun j ↦ rescalePoly (r : ℂ) (P j), rescalePoly (r : ℂ) Q)`;
2. every rescaled series has convergence radius strictly greater than `1`;
3. `(rescalePoly (r : ℂ) Q)` has no zeros in `Metric.closedBall 0 1`. -/
theorem exists_rescale_radius_gt_and_ne_zero {k : ℕ} {f : Fin k → ℂ⟦X⟧}
    {n : ℕ} {mVec : Fin k → ℕ} {P : Fin k → ℂ[X]} {Q : ℂ[X]}
    (hPQ : IsHermiteJacobiApprox f n mVec P Q)
    (hpos : ∀ j : Fin k, 0 < (f j).radius) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      IsHermiteJacobiApprox (fun j ↦ PowerSeries.rescale (r : ℂ) (f j)) n mVec
        (fun j ↦ rescalePoly (r : ℂ) (P j)) (rescalePoly (r : ℂ) Q) ∧
      (∀ j : Fin k, (1 : ℝ≥0∞) < (PowerSeries.rescale (r : ℂ) (f j)).radius) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (rescalePoly (r : ℂ) Q).eval z ≠ 0) := by
  have hQ0 : Q.eval 0 ≠ 0 := (isHermiteJacobiApprox_iff_field f n mVec P Q).mp hPQ |>.2.2.1
  have hcont : ContinuousAt Q.eval 0 := Q.continuous.continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont ‖Q.eval 0‖ (norm_pos_iff.mpr hQ0)
  have hmin_rad : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin k, ENNReal.ofReal ρ ≤ (f j).radius := by
    by_cases hk : k = 0
    · subst hk
      exact ⟨1, zero_lt_one, fun j ↦ j.elim0⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let S : Finset ℝ≥0∞ := Finset.univ.image (fun j : Fin k ↦ (f j).radius)
      have hSne : S.Nonempty :=
        ⟨(f ⟨0, hkpos⟩).radius, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      let rmin := S.min' hSne
      have hrmin_pos : 0 < rmin := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        calc
          0 < (f j).radius := hpos j
          _ = rmin := hj
      obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrmin_pos
      refine ⟨(ρ : ℝ), NNReal.coe_pos.mpr (by simpa using hρ_pos), fun j ↦ ?_⟩
      have hle : rmin ≤ (f j).radius :=
        Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simpa using hρ_lt.le.trans hle
  rcases hmin_rad with ⟨ρ, hρ_pos, hρ_rad⟩
  let r : ℝ := min (1 / 2) (min (δ₁ / 2) (ρ / 2))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hρ_pos))
  have hr_lt_one : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_lt_δ₁ : r < δ₁ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
  have hr_lt_ρ : r < ρ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ_pos))
  refine ⟨r, hr_pos, hr_lt_one, hPQ.rescale (r : ℂ), fun j ↦ ?_, fun z hz hQz ↦ ?_⟩
  · have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (ρ / r) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (div_pos hρ_pos hr_pos)]
      exact (one_lt_div hr_pos).mpr hr_lt_ρ
    refine lt_of_lt_of_le hlt ?_
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < ρ / r :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos hρ_pos hr_pos)).mp (by simpa using hs)
    have hsr : r * (s : ℝ) < ρ := by
      have := (lt_div_iff₀ hr_pos).mp hs_lt
      linarith
    have hrestr_orig : (f j).IsRestricted (r * (s : ℝ)) := by
      refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ (hρ_rad j))
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Real.norm_of_nonneg (mul_nonneg hr_pos.le s.coe_nonneg)]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hsr
    have hrestr_res : (PowerSeries.rescale (r : ℂ) (f j)).IsRestricted (s : ℝ) := by
      rw [PowerSeries.isRestricted_iff'] at hrestr_orig ⊢
      refine hrestr_orig.congr fun l ↦ ?_
      rw [PowerSeries.coeff_rescale, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      ring
    simpa using le_radius_of_isRestricted hrestr_res
  · rw [eval_rescalePoly] at hQz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hrz : dist ((r : ℂ) * z) 0 < δ₁ := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_of_le_one_right hr_pos.le hzn).trans_lt hr_lt_δ₁
    have hdist := hδ₁ hrz
    rw [hQz, dist_zero_left] at hdist
    exact lt_irrefl ‖Q.eval 0‖ hdist

end Rescaling

section Reduction

private lemma coeff_finset_sum_field {K ι : Type*} [Field K]
    (s : Finset ι) (g : ι → K[X]) (d : ℕ) :
    (∑ i ∈ s, g i).coeff d = ∑ i ∈ s, (g i).coeff d :=
  map_sum (Polynomial.lcoeff K d) g s

private lemma coeff_mul_eq_zero_of_forall_le_field {K : Type*} [Field K] {a b : K⟦X⟧} {N : ℕ}
    (hb : ∀ l ≤ N, b.coeff l = 0) {l : ℕ} (hl : l ≤ N) :
    (a * b).coeff l = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 ≤ N := by
    have hsum : p.1 + p.2 = l := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  rw [hb p.2 hp2, mul_zero]

private lemma exists_common_gcd_fin_poly {K : Type*} [Field K]
    (Q : K[X]) {k : ℕ} (P : Fin k → K[X]) (hQ : Q ≠ 0) :
    ∃ G : K[X], G ≠ 0 ∧ G ∣ Q ∧ (∀ j : Fin k, G ∣ P j) ∧
      ∀ H : K[X], H ∣ Q → (∀ j : Fin k, H ∣ P j) → H ∣ G := by
  classical
  let s : Finset (Fin k) := Finset.univ
  have hind : ∀ t : Finset (Fin k), ∃ G : K[X], G ≠ 0 ∧ G ∣ Q ∧
      (∀ j ∈ t, G ∣ P j) ∧ ∀ H : K[X], H ∣ Q → (∀ j ∈ t, H ∣ P j) → H ∣ G := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨Q, hQ, dvd_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ hHQ _ ↦ hHQ⟩
    | @insert a t hat ih =>
      rcases ih with ⟨G₀, hG₀_ne, hG₀Q, hG₀P, hG₀_univ⟩
      refine ⟨EuclideanDomain.gcd G₀ (P a), ?_,
        (EuclideanDomain.gcd_dvd_left G₀ (P a)).trans hG₀Q, ?_, ?_⟩
      · intro hg0
        exact hG₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj_t
        · exact EuclideanDomain.gcd_dvd_right G₀ (P j)
        · exact (EuclideanDomain.gcd_dvd_left G₀ (P a)).trans (hG₀P j hj_t)
      · intro H hHQ hHP
        exact EuclideanDomain.dvd_gcd
          (hG₀_univ H hHQ fun j hj ↦ hHP j (Finset.mem_insert_of_mem hj))
          (hHP a (Finset.mem_insert_self a t))
  simpa [s] using hind s

/-- Given any Hermite–Jacobi approximant `(P, Q)` over a field `K` to a system `f : Fin k → K⟦X⟧`
whose reduced rational fractions `(P j / Q)` have no poles on a set `S ⊆ K'` (for any field
extension `φ : K →+* K'`, in the sense that at each `z ∈ S` every fraction `P j / Q` admits a local
representation `p / q` with `q(z) ≠ 0` and `p * Q.map φ = q * (P j).map φ`), dividing `(P, Q)` by
the common polynomial `G = gcd(Q, P_0, ..., P_{k-1}) ∈ K[X]` produces a Hermite–Jacobi approximant
`(P₀, Q₀)` over `K` representing the same fractions whose denominator `Q₀` satisfies
`(Q₀.map φ).eval z ≠ 0` on all of `S`. -/
theorem IsHermiteJacobiApprox.exists_reduced_of_no_poles {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {k : ℕ} {f : Fin k → K⟦X⟧} {n : ℕ} {mVec : Fin k → ℕ}
    {P : Fin k → K[X]} {Q : K[X]} (hPQ : IsHermiteJacobiApprox f n mVec P Q)
    {S : Set K'} (hnoPoles : ∀ j : Fin k, ∀ z ∈ S,
      ∃ (p q : K'[X]), q.eval z ≠ 0 ∧ p * (Q.map φ) = q * ((P j).map φ)) :
    ∃ (P₀ : Fin k → K[X]) (Q₀ : K[X]),
      IsHermiteJacobiApprox f n mVec P₀ Q₀ ∧
      Q₀.eval 0 = 1 ∧
      (∀ j : Fin k, P₀ j * Q = P j * Q₀) ∧
      (∀ H : K[X], H ∣ Q₀ → (∀ j : Fin k, H ∣ P₀ j) → IsUnit H) ∧
      ∀ z ∈ S, (Q₀.map φ).eval z ≠ 0 := by
  classical
  rw [isHermiteJacobiApprox_iff_field] at hPQ
  rcases hPQ with ⟨hQdeg, hPdeg, hQ0, hvan⟩
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
  obtain ⟨G, hG_ne, ⟨Q₁, hQ₁⟩, hGP, hG_max⟩ := exists_common_gcd_fin_poly Q P hQ_ne
  choose P₁ hP₁ using hGP
  have hG0 : G.eval 0 ≠ 0 := by
    intro h0
    apply hQ0
    rw [hQ₁, Polynomial.eval_mul, h0, zero_mul]
  have hQ₁0 : Q₁.eval 0 ≠ 0 := by
    intro h0
    apply hQ0
    rw [hQ₁, Polynomial.eval_mul, h0, mul_zero]
  let c : K := (Q₁.eval 0)⁻¹
  let Q₀ : K[X] := c • Q₁
  let P₀ : Fin k → K[X] := fun j ↦ c • P₁ j
  have hQ₀_mul : G * Q₀ = c • Q := by
    dsimp [Q₀]
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc,
      mul_comm G (Polynomial.C c), mul_assoc, ← hQ₁]
  have hP₀_mul : ∀ j : Fin k, G * P₀ j = c • P j := by
    intro j
    dsimp [P₀]
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc,
      mul_comm G (Polynomial.C c), mul_assoc, ← hP₁ j]
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    apply hQ₁0
    have h1 : Q₁ = 0 := by
      have := congrArg (fun p : K[X] ↦ (Q₁.eval 0) • p) h0
      simpa [Q₀, c, smul_smul, mul_inv_cancel₀ hQ₁0] using this
    simp [h1]
  have hQ₀_deg : Q₀.natDegree ≤ multiIndexOrder mVec := by
    refine le_trans ?_ hQdeg
    have hdeg1 : Q₁.natDegree ≤ (G * Q₁).natDegree :=
      Polynomial.natDegree_le_of_dvd ⟨G, by rw [mul_comm]⟩ (by rwa [← hQ₁])
    have hdeg1' : Q₁.natDegree ≤ Q.natDegree := by rwa [← hQ₁] at hdeg1
    exact (Polynomial.natDegree_smul_le c Q₁).trans hdeg1'
  have hP₀_deg : ∀ j : Fin k, (P₀ j).natDegree ≤ hermiteNumDeg n mVec j := by
    intro j
    by_cases hj : P j = 0
    · have hG_mul0 : G * P₁ j = 0 := by rw [← hP₁ j, hj]
      rcases mul_eq_zero.mp hG_mul0 with rfl | hP₁0
      · exact absurd rfl hG_ne
      · simp [P₀, hP₁0]
    · have hdeg1 : (P₁ j).natDegree ≤ (G * P₁ j).natDegree :=
        Polynomial.natDegree_le_of_dvd ⟨G, by rw [mul_comm]⟩ (by rwa [← hP₁ j])
      have hdeg1' : (P₁ j).natDegree ≤ (P j).natDegree := by rwa [← hP₁ j] at hdeg1
      exact (Polynomial.natDegree_smul_le c (P₁ j)).trans (hdeg1'.trans (hPdeg j))
  have hQ₀_0 : Q₀.eval 0 = 1 := by
    simp [Q₀, c, Polynomial.eval_smul, inv_mul_cancel₀ hQ₁0]
  have hG_unit : IsUnit (G : K⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact isUnit_iff_ne_zero.mpr hG0
  have hvan₀ : ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
      ((Q₀ : K⟦X⟧) * f j - (P₀ j : K⟦X⟧)).coeff l = 0 := by
    intro j l hl
    have hmul : ((G : K⟦X⟧) * ((Q₀ : K⟦X⟧) * f j - (P₀ j : K⟦X⟧))) =
        c • ((Q : K⟦X⟧) * f j - (P j : K⟦X⟧)) := by
      have hG_Q₀ : (G : K⟦X⟧) * (Q₀ : K⟦X⟧) = c • (Q : K⟦X⟧) := by
        have hcoe := congrArg (fun p : K[X] ↦ (p : K⟦X⟧)) hQ₀_mul
        rw [Polynomial.coe_mul, Polynomial.coe_smul] at hcoe
        exact hcoe
      have hG_P₀ : (G : K⟦X⟧) * (P₀ j : K⟦X⟧) = c • (P j : K⟦X⟧) := by
        have hcoe := congrArg (fun p : K[X] ↦ (p : K⟦X⟧)) (hP₀_mul j)
        rw [Polynomial.coe_mul, Polynomial.coe_smul] at hcoe
        exact hcoe
      calc
        (G : K⟦X⟧) * ((Q₀ : K⟦X⟧) * f j - (P₀ j : K⟦X⟧))
            = ((G : K⟦X⟧) * (Q₀ : K⟦X⟧)) * f j - (G : K⟦X⟧) * (P₀ j : K⟦X⟧) := by ring
        _ = (c • (Q : K⟦X⟧)) * f j - c • (P j : K⟦X⟧) := by rw [hG_Q₀, hG_P₀]
        _ = c • ((Q : K⟦X⟧) * f j - (P j : K⟦X⟧)) := by
            ext r; simp [PowerSeries.coeff_mul, Finset.mul_sum, mul_sub]
    have hcoeff_mul0 : ∀ r ≤ n + multiIndexOrder mVec,
        ((G : K⟦X⟧) * ((Q₀ : K⟦X⟧) * f j - (P₀ j : K⟦X⟧))).coeff r = 0 := by
      intro r hr
      rw [hmul, map_smul, hvan j r hr, smul_zero]
    rcases hG_unit with ⟨u, hu⟩
    have hinv_eq : ((Q₀ : K⟦X⟧) * f j - (P₀ j : K⟦X⟧)) =
        (u⁻¹ : K⟦X⟧ˣ) * ((G : K⟦X⟧) * ((Q₀ : K⟦X⟧) * f j - (P₀ j : K⟦X⟧))) := by
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
    rw [hinv_eq]
    exact coeff_mul_eq_zero_of_forall_le_field hcoeff_mul0 hl
  have hfrac : ∀ j : Fin k, P₀ j * Q = P j * Q₀ := by
    intro j
    have h1 : G * (P₀ j * Q) = G * (P j * Q₀) := by
      calc
        G * (P₀ j * Q) = (G * P₀ j) * Q := by ring
        _ = (c • P j) * Q := by rw [hP₀_mul j]
        _ = P j * (c • Q) := by simp [Polynomial.smul_eq_C_mul]; ring
        _ = P j * (G * Q₀) := by rw [hQ₀_mul]
        _ = G * (P j * Q₀) := by ring
    exact mul_left_cancel₀ hG_ne h1
  have hcommon : ∀ H : K[X], H ∣ Q₀ → (∀ j : Fin k, H ∣ P₀ j) → IsUnit H := by
    intro H hHQ₀ hHP₀
    have hGHQ : G * H ∣ Q := by
      rcases hHQ₀ with ⟨A, hA⟩
      refine ⟨c⁻¹ • A, ?_⟩
      have hc0 : c ≠ 0 := inv_ne_zero hQ₁0
      calc
        Q = c⁻¹ • (c • Q) := by simp [smul_smul, inv_mul_cancel₀ hc0]
        _ = c⁻¹ • (G * Q₀) := by rw [hQ₀_mul]
        _ = c⁻¹ • (G * (H * A)) := by rw [hA]
        _ = (G * H) * (c⁻¹ • A) := by simp [Polynomial.smul_eq_C_mul]; ring
    have hGHP : ∀ j : Fin k, G * H ∣ P j := by
      intro j
      rcases hHP₀ j with ⟨A, hA⟩
      refine ⟨c⁻¹ • A, ?_⟩
      have hc0 : c ≠ 0 := inv_ne_zero hQ₁0
      calc
        P j = c⁻¹ • (c • P j) := by simp [smul_smul, inv_mul_cancel₀ hc0]
        _ = c⁻¹ • (G * P₀ j) := by rw [hP₀_mul j]
        _ = c⁻¹ • (G * (H * A)) := by rw [hA]
        _ = (G * H) * (c⁻¹ • A) := by simp [Polynomial.smul_eq_C_mul]; ring
    obtain ⟨B, hB⟩ := hG_max (G * H) hGHQ hGHP
    have h1 : G * 1 = G * (H * B) := by simpa [mul_assoc] using hB
    exact isUnit_iff_exists_inv.mpr ⟨B, (mul_left_cancel₀ hG_ne h1).symm⟩
  refine ⟨P₀, Q₀, (isHermiteJacobiApprox_iff_field f n mVec P₀ Q₀).mpr
    ⟨hQ₀_deg, hP₀_deg, by rw [hQ₀_0]; exact one_ne_zero, hvan₀⟩, hQ₀_0, hfrac, hcommon,
    fun z hz hQz ↦ ?_⟩
  have hno_root_all : ¬ (∀ j : Fin k, ((P₀ j).map φ).eval z = 0) := by
    intro hPz
    have hdiv_Q₀ : Polynomial.X - Polynomial.C z ∣ Q₀.map φ := Polynomial.dvd_iff_isRoot.mpr hQz
    have hdiv_P₀ : ∀ j : Fin k, Polynomial.X - Polynomial.C z ∣ (P₀ j).map φ :=
      fun j ↦ Polynomial.dvd_iff_isRoot.mpr (hPz j)
    have hbezout_ind : ∀ t : Finset (Fin k),
        ∃ G_t : K[X], G_t ≠ 0 ∧ G_t ∣ Q₀ ∧ (∀ j ∈ t, G_t ∣ P₀ j) ∧
          (∀ H : K[X], H ∣ Q₀ → (∀ j ∈ t, H ∣ P₀ j) → H ∣ G_t) ∧
          (∀ H' : K'[X], H' ∣ Q₀.map φ → (∀ j ∈ t, H' ∣ (P₀ j).map φ) → H' ∣ G_t.map φ) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨Q₀, hQ₀_ne, dvd_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ hHQ _ ↦ hHQ, fun _ hHQ' _ ↦ hHQ'⟩
      | @insert a t hat ih =>
        rcases ih with ⟨G₀, hG₀_ne, hG₀Q, hG₀P, hG₀_univ, hG₀_map⟩
        refine ⟨EuclideanDomain.gcd G₀ (P₀ a), ?_,
          (EuclideanDomain.gcd_dvd_left G₀ (P₀ a)).trans hG₀Q, ?_, ?_, ?_⟩
        · intro hg0
          exact hG₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj_t
          · exact EuclideanDomain.gcd_dvd_right G₀ (P₀ j)
          · exact (EuclideanDomain.gcd_dvd_left G₀ (P₀ a)).trans (hG₀P j hj_t)
        · intro H hHQ hHP
          exact EuclideanDomain.dvd_gcd
            (hG₀_univ H hHQ fun j hj ↦ hHP j (Finset.mem_insert_of_mem hj))
            (hHP a (Finset.mem_insert_self a t))
        · intro H' hHQ' hHP'
          rw [← Polynomial.gcd_map φ]
          exact EuclideanDomain.dvd_gcd
            (hG₀_map H' hHQ' fun j hj ↦ hHP' j (Finset.mem_insert_of_mem hj))
            (hHP' a (Finset.mem_insert_self a t))
    obtain ⟨U, _, hUQ₀, hUP₀, _, hU_map⟩ := hbezout_ind Finset.univ
    have hU_unit : IsUnit U := hcommon U hUQ₀ fun j ↦ hUP₀ j (Finset.mem_univ j)
    have hdiv_U : Polynomial.X - Polynomial.C z ∣ U.map φ :=
      hU_map _ hdiv_Q₀ fun j _ ↦ hdiv_P₀ j
    have hunit_div : IsUnit (Polynomial.X - Polynomial.C z) :=
      isUnit_of_dvd_unit hdiv_U (hU_unit.map (Polynomial.mapRingHom φ))
    have hdeg_pos : 0 < (Polynomial.X - Polynomial.C z).natDegree := by
      rw [Polynomial.natDegree_X_sub_C]
      exact zero_lt_one
    have hdeg_zero : (Polynomial.X - Polynomial.C z).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit_div
    omega
  apply hno_root_all
  intro j
  obtain ⟨p, q, hqz, hpq⟩ := hnoPoles j z hz
  have hpq₀ : (p * (Q₀.map φ)) * (Q.map φ) = (q * ((P₀ j).map φ)) * (Q.map φ) := by
    calc
      (p * (Q₀.map φ)) * (Q.map φ)
          = (p * (Q.map φ)) * (Q₀.map φ) := by ring
      _ = (q * ((P j).map φ)) * (Q₀.map φ) := by rw [hpq]
      _ = q * (((P j * Q₀).map φ)) := by rw [Polynomial.map_mul]; ring
      _ = q * (((P₀ j * Q).map φ)) := by rw [hfrac j]
      _ = (q * ((P₀ j).map φ)) * (Q.map φ) := by rw [Polynomial.map_mul]; ring
  have hQ_map_ne : Q.map φ ≠ 0 := Polynomial.map_ne_zero hQ_ne
  have hred := mul_right_cancel₀ hQ_map_ne hpq₀
  have heval := congrArg (Polynomial.eval z) hred
  simp only [Polynomial.eval_mul, hQz, mul_zero] at heval
  exact (mul_eq_zero.mp heval.symm).resolve_left hqz

/-- For `k = 1` (classical Padé–Jacobi case), any *complex* Hermite–Jacobi approximant `(P, Q)`
to a real power series `f : Fin 1 → ℝ⟦X⟧` whose rational fraction `P 0 / Q` has no poles on a set
`S ⊆ ℂ` automatically yields a reduced *real* Hermite–Jacobi approximant `(P₀, Q₀)` representing
the same complex rational fraction `P 0 / Q` with `Q₀.eval 0 = 1` and
`(Q₀.map Complex.ofRealHom).eval z ≠ 0` on all of `S`. -/
theorem exists_real_reduced_hermiteJacobi_of_complex_fin_one (f : Fin 1 → ℝ⟦X⟧) (n : ℕ)
    (mVec : Fin 1 → ℕ) {P : Fin 1 → ℂ[X]} {Q : ℂ[X]}
    (hPQ : IsHermiteJacobiApprox (fun j ↦ PowerSeries.map Complex.ofRealHom (f j)) n mVec P Q)
    {S : Set ℂ} (hnoPoles : ∀ j : Fin 1, ∀ z ∈ S,
      ∃ (p q : ℂ[X]), q.eval z ≠ 0 ∧ p * Q = q * P j) :
    ∃ (P₀ : Fin 1 → ℝ[X]) (Q₀ : ℝ[X]),
      IsHermiteJacobiApprox f n mVec P₀ Q₀ ∧
      Q₀.eval 0 = 1 ∧
      (∀ j : Fin 1, (P₀ j).map Complex.ofRealHom * Q = P j * Q₀.map Complex.ofRealHom) ∧
      ∀ z ∈ S, (Q₀.map Complex.ofRealHom).eval z ≠ 0 := by
  classical
  have hnoPoles' : ∀ j : Fin 1, ∀ z ∈ S,
      ∃ (p q : ℂ[X]), q.eval z ≠ 0 ∧
        p * Q.map (RingHom.id ℂ) = q * (P j).map (RingHom.id ℂ) := by
    simpa [Polynomial.map_id] using hnoPoles
  obtain ⟨P₁, Q₁, hPQ₁, hQ₁0, hfrac₁, hcommon₁, hne₁⟩ :=
    hPQ.exists_reduced_of_no_poles (RingHom.id ℂ) hnoPoles'
  simp only [Polynomial.map_id] at hfrac₁ hne₁
  let Qconj : ℂ[X] := Q₁.map (starRingEnd ℂ)
  let Pconj : Fin 1 → ℂ[X] := fun j ↦ (P₁ j).map (starRingEnd ℂ)
  have hQ₁_ne : Q₁ ≠ 0 := fun h ↦ by simp [h] at hQ₁0
  have hQconj0 : Qconj.eval 0 = 1 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      hQ₁0, map_one]
  have hPQconj : IsHermiteJacobiApprox
      (fun j ↦ PowerSeries.map Complex.ofRealHom (f j)) n mVec Pconj Qconj := by
    rw [isHermiteJacobiApprox_iff_field] at hPQ₁ ⊢
    rcases hPQ₁ with ⟨hQdeg, hPdeg, _, hvan⟩
    refine ⟨(Polynomial.natDegree_map_le).trans hQdeg,
      fun j ↦ (Polynomial.natDegree_map_le).trans (hPdeg j),
      by rw [hQconj0]; exact one_ne_zero, fun j l hl ↦ ?_⟩
    have h1 := congrArg (starRingEnd ℂ) (hvan j l hl)
    have hcoeff_conj : ((Qconj : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f j) -
        (Pconj j : ℂ⟦X⟧)).coeff l =
        starRingEnd ℂ (((Q₁ : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f j) -
          (P₁ j : ℂ⟦X⟧)).coeff l) := by
      rw [map_sub, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sub, map_sum,
        Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map,
        PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
    rw [hcoeff_conj, h1, map_zero]
  have hcross_deg : (P₁ 0 * Qconj - Pconj 0 * Q₁).natDegree ≤ n + multiIndexOrder mVec := by
    rw [isHermiteJacobiApprox_iff_field] at hPQ₁ hPQconj
    have hm_eq : multiIndexOrder mVec = mVec 0 := by rw [multiIndexOrder_def]; simp
    have hn₀ : hermiteNumDeg n mVec 0 = n := by rw [hermiteNumDeg_def, hm_eq]; omega
    have h1 : (P₁ 0 * Qconj).natDegree ≤ n + multiIndexOrder mVec := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      exact Nat.add_le_add ((hPQ₁.2.1 0).trans (le_of_eq hn₀)) hPQconj.1
    have h2 : (Pconj 0 * Q₁).natDegree ≤ n + multiIndexOrder mVec := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      exact Nat.add_le_add ((hPQconj.2.1 0).trans (le_of_eq hn₀)) hPQ₁.1
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  have hcross_van : ∀ l ≤ n + multiIndexOrder mVec,
      (P₁ 0 * Qconj - Pconj 0 * Q₁).coeff l = 0 := by
    intro l hl
    have hdiff : ((P₁ 0 : ℂ⟦X⟧) * (Qconj : ℂ⟦X⟧) - (Pconj 0 : ℂ⟦X⟧) * (Q₁ : ℂ⟦X⟧)) =
        (Q₁ : ℂ⟦X⟧) * ((Qconj : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f 0) -
          (Pconj 0 : ℂ⟦X⟧)) -
        (Qconj : ℂ⟦X⟧) * ((Q₁ : ℂ⟦X⟧) * PowerSeries.map Complex.ofRealHom (f 0) -
          (P₁ 0 : ℂ⟦X⟧)) := by ring
    rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      hdiff, map_sub]
    rw [isHermiteJacobiApprox_iff_field] at hPQ₁ hPQconj
    rw [coeff_mul_eq_zero_of_forall_le_field (hPQconj.2.2.2 0) hl,
      coeff_mul_eq_zero_of_forall_le_field (hPQ₁.2.2.2 0) hl, sub_zero]
  have hcross_zero : P₁ 0 * Qconj = Pconj 0 * Q₁ := by
    apply sub_eq_zero.mp
    ext l
    by_cases hl : l ≤ n + multiIndexOrder mVec
    · exact hcross_van l hl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcross_deg (not_le.mp hl))
  have hcoprime : IsCoprime (P₁ 0) Q₁ := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    exact hcommon₁ (EuclideanDomain.gcd (P₁ 0) Q₁)
      (EuclideanDomain.gcd_dvd_right (P₁ 0) Q₁)
      fun j ↦ (Fin.eq_zero j).symm ▸ EuclideanDomain.gcd_dvd_left (P₁ 0) Q₁
  have hQ₁_dvd_Qconj : Q₁ ∣ Qconj :=
    hcoprime.symm.dvd_of_dvd_mul_left ⟨Pconj 0, by rw [hcross_zero, mul_comm]⟩
  have hdeg_Qconj : Qconj.natDegree = Q₁.natDegree := Polynomial.natDegree_map_eq_of_injective
    (starRingEnd ℂ).injective _
  rcases hQ₁_dvd_Qconj with ⟨C₀, hC₀⟩
  have hQconj_ne : Qconj ≠ 0 := Polynomial.map_ne_zero hQ₁_ne
  have hC₀_ne : C₀ ≠ 0 := by
    intro h0
    apply hQconj_ne
    rw [hC₀, h0, mul_zero]
  have hdeg_C₀ : C₀.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hQ₁_ne hC₀_ne
    rw [← hC₀, hdeg_Qconj] at hmul_deg
    omega
  have hC₀_eq : C₀ = Polynomial.C (C₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_C₀
  have hC₀0 : C₀.eval 0 = 1 := by
    have h1 := congrArg (Polynomial.eval 0) hC₀
    rw [hQconj0, Polynomial.eval_mul, hQ₁0, one_mul] at h1
    exact h1.symm
  have hQ_conj_eq : Qconj = Q₁ := by
    have hcoeff0 : C₀.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [hC₀, hC₀_eq, hcoeff0, map_one, mul_one]
  have hP_conj_eq : Pconj 0 = P₁ 0 := by
    have h1 : P₁ 0 * Q₁ = Pconj 0 * Q₁ := by rwa [hQ_conj_eq] at hcross_zero
    exact (mul_right_cancel₀ hQ₁_ne h1).symm
  let Q₀ : ℝ[X] := ∑ d ∈ Finset.range (multiIndexOrder mVec + 1),
    Polynomial.C (Q₁.coeff d).re * Polynomial.X ^ d
  let P₀ : Fin 1 → ℝ[X] := fun j ↦
    ∑ d ∈ Finset.range (hermiteNumDeg n mVec j + 1),
      Polynomial.C ((P₁ j).coeff d).re * Polynomial.X ^ d
  have hQ₁_coeff_im : ∀ d : ℕ, (Q₁.coeff d).im = 0 := by
    intro d
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff d) hQ_conj_eq
    simp only [Qconj, Polynomial.coeff_map, starRingEnd_apply] at h
    exact Complex.conj_eq_iff_im.mp h
  have hP₁_coeff_im : ∀ j : Fin 1, ∀ d : ℕ, ((P₁ j).coeff d).im = 0 := by
    intro j d
    rcases Fin.eq_zero j with rfl
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff d) hP_conj_eq
    simp only [Pconj, Polynomial.coeff_map, starRingEnd_apply] at h
    exact Complex.conj_eq_iff_im.mp h
  rw [isHermiteJacobiApprox_iff_field] at hPQ₁
  have hQ₀_map : Q₀.map Complex.ofRealHom = Q₁ := by
    ext d
    rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
    dsimp [Q₀]
    rw [coeff_finset_sum_field]
    by_cases hd : d ≤ multiIndexOrder mVec
    · rw [Finset.sum_eq_single d]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        apply Complex.ext <;> simp [hQ₁_coeff_im d]
      · intro r _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
    · rw [Finset.sum_eq_zero, Complex.ofReal_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPQ₁.1 (not_le.mp hd))]
      intro r hr
      rw [Finset.mem_range] at hr
      have hne' : d ≠ r := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne']
  have hP₀_map : ∀ j : Fin 1, (P₀ j).map Complex.ofRealHom = P₁ j := by
    intro j
    ext d
    rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
    dsimp [P₀]
    rw [coeff_finset_sum_field]
    by_cases hd : d ≤ hermiteNumDeg n mVec j
    · rw [Finset.sum_eq_single d]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        apply Complex.ext <;> simp [hP₁_coeff_im j d]
      · intro r _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
    · rw [Finset.sum_eq_zero, Complex.ofReal_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPQ₁.2.1 j) (not_le.mp hd))]
      intro r hr
      rw [Finset.mem_range] at hr
      have hne' : d ≠ r := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne']
  have hQ₀_0 : Q₀.eval 0 = 1 := by
    apply Complex.ofReal_injective
    have h1 := congrArg (Polynomial.eval 0) hQ₀_map
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Complex.ofRealHom_eq_coe, hQ₁0] at h1
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h1
  have hPQ₀ : IsHermiteJacobiApprox f n mVec P₀ Q₀ := by
    rw [isHermiteJacobiApprox_iff_field]
    refine ⟨?_, fun j ↦ ?_, by rw [hQ₀_0]; exact one_ne_zero, fun j l hl ↦ ?_⟩
    · simpa [← Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective Q₀, hQ₀_map]
        using hPQ₁.1
    · simpa [← Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective (P₀ j),
        hP₀_map j] using hPQ₁.2.1 j
    · apply Complex.ofReal_injective
      have hcoeff := hPQ₁.2.2.2 j l hl
      rw [← hQ₀_map, ← hP₀_map j] at hcoeff
      simpa [PowerSeries.coeff_map, PowerSeries.coeff_mul, Polynomial.coeff_coe,
        Polynomial.coeff_map, Complex.ofRealHom_eq_coe] using hcoeff
  refine ⟨P₀, Q₀, hPQ₀, hQ₀_0, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hP₀_map j, hQ₀_map]
    exact hfrac₁ j
  · rw [hQ₀_map]
    exact hne₁ z hz

end Reduction

end PowerSeries
