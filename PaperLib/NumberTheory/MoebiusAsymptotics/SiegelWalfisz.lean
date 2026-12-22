module

public import PaperLib.NumberTheory.MoebiusAsymptotics.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/-!
# The Siegel–Walfisz Theorem for the Möbius Function

This module proves the Siegel–Walfisz bounds for $\mu$ twisted by Dirichlet characters,
on coprime integers, and in arithmetic progressions, plus $\sum_{\gcd(n, q) = 1} \mu(n) / n = 0$:

1. **Twisted Möbius sums**: `moebiusTwistSum`, unfolding, and norm bounds.
2. **Reciprocal $L$-function bound**: `exists_norm_inv_LFunction_zeroFree_siegel`.
3. **Twisted Siegel–Walfisz bound**: `exists_moebiusTwistSum_exp_bound`.
4. **Coprime, progression, and series limits**: `exists_moebiusCoprime_exp_bound`,
   `exists_moebius_ap_exp_bound`, polylogarithmic bounds, and `tendsto_sum_Icc_moebius_coprime_div`.

## Main declarations

- `ArithmeticFunction.moebiusTwistSum`, `moebiusTwistSum_def`, `moebiusTwistSum_natCast`,
  `moebiusTwistSum_eq_zero_of_lt_one`, `norm_moebiusTwistSum_le_self`,
  `exists_norm_inv_LFunction_zeroFree_siegel`, `exists_moebiusTwistSum_exp_bound`,
  `exists_moebiusCoprime_exp_bound`, `exists_moebius_ap_exp_bound`,
  `exists_moebius_ap_poly_bound`, `exists_moebius_coprime_poly_bound`,
  `tendsto_sum_Icc_moebius_coprime_div`.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Metric Real Topology
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-! ### Section 1: Twisted Möbius Sums and Basic Identities -/

/-- The twisted Möbius summatory function $M(x, \chi) = \sum_{1 \le n \le x} \mu(n)\,\chi(n)$. -/
noncomputable def moebiusTwistSum (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n

/-- Definitional unfolding of `ArithmeticFunction.moebiusTwistSum`. -/
theorem moebiusTwistSum_def (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    moebiusTwistSum q χ x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n := rfl

/-- At a natural number $N$, `moebiusTwistSum q χ (N : ℝ)` is the sum over `Finset.Icc 1 N`. -/
@[grind =]
theorem moebiusTwistSum_natCast (q : ℕ) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    moebiusTwistSum q χ (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * χ n := by
  rw [moebiusTwistSum_def, Nat.floor_natCast]

/-- For $x < 1$, `moebiusTwistSum q χ x` vanishes. -/
theorem moebiusTwistSum_eq_zero_of_lt_one {q : ℕ} {χ : DirichletCharacter ℂ q} {x : ℝ}
    (hx : x < 1) : moebiusTwistSum q χ x = 0 := by
  rw [moebiusTwistSum_def, Nat.floor_eq_zero.mpr hx]; simp

/-- Trivial linear bound `‖moebiusTwistSum q χ x‖ ≤ x` for `0 ≤ x`. -/
theorem norm_moebiusTwistSum_le_self (q : ℕ) (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 ≤ x) : ‖moebiusTwistSum q χ x‖ ≤ x := by
  rw [moebiusTwistSum_def]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ by
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_mul (by exact_mod_cast abs_moebius_le_one (n := n)) (χ.norm_le_one n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans ((by
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_one_sub_one] : ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) = (⌊x⌋₊ : ℝ)).trans_le
    (Nat.floor_le hx)))

/-! ### Section 2: Reciprocal Bound for `L(s, χ)` on the Siegel Zero-Free Strip -/

private lemma re_inv_sub_le_three_mul {a a₁ b : ℝ} (ha : 0 < a) (haa₁ : a ≤ a₁)
    (ha₁3 : a₁ ≤ 3 * a) : a / (a ^ 2 + b ^ 2) ≤ 3 * (a₁ / (a₁ ^ 2 + b ^ 2)) := by
  have ha₁ : 0 < a₁ := lt_of_lt_of_le ha haa₁
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (mul_pos ha ha₁).le (by linarith : 0 ≤ 3 * a - a₁),
    mul_nonneg (by linarith : 0 ≤ 3 * a₁ - a) (sq_nonneg b)]

private lemma log_thirtySix_le_four : Real.log 36 ≤ 4 :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr (by
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    linarith [show (36 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num])

private lemma hasDerivAt_half_log_normSq_LFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {t u : ℝ}
    (hne : χ.LFunction ((u : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (χ.LFunction ((x : ℂ) + t * I))))
      (_root_.logDeriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re u := by
  let f : ℝ → ℂ := fun x ↦ χ.LFunction ((x : ℂ) + (t : ℂ) * I)
  have hf_d : HasDerivAt f (deriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)) u :=
    (((DirichletCharacter.differentiable_LFunction hχ
      ((u : ℂ) + (t : ℂ) * I)).hasDerivAt.comp (u : ℂ)
      ((hasDerivAt_id' (u : ℂ)).add_const _)).congr_deriv (mul_one _)).comp_ofReal
  have hre : HasDerivAt (fun x : ℝ ↦ (f x).re) (deriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re u :=
    by convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf_d <;> simp
  have him : HasDerivAt (fun x : ℝ ↦ (f x).im) (deriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).im u :=
    by convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf_d <;> simp
  have hnsq_d : HasDerivAt (fun x : ℝ ↦ Complex.normSq (f x))
      (2 * (f u).re * (deriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re +
        2 * (f u).im * (deriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).im) u := by
    rw [show (fun x : ℝ ↦ Complex.normSq (f x)) = fun x : ℝ ↦ (f x).re ^ 2 + (f x).im ^ 2 from
      funext fun x ↦ by simp [Complex.normSq_apply, sq]]
    exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
  refine ((hnsq_d.log (mt Complex.normSq_eq_zero.mp hne)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [_root_.logDeriv_apply, Complex.div_re]; dsimp only [f]; ring

/-- Reciprocal bound for nonprincipal Dirichlet $L$-functions on the de la Vallée Poussin + Siegel
zero-free strip: for every `ε > 0`, there exist `c₀, C₀ > 0` such that on
`1 - min (c₀ / (Real.log ((q : ℝ) * (|z.im| + 4)) + 2)) (c₀ * (q : ℝ) ^ (-ε)) ≤ z.re ≤ 2`,
`χ.LFunction z ≠ 0` and
`‖(χ.LFunction z)⁻¹‖ ≤ C₀ * max (Real.log ((q : ℝ) * (|z.im| + 4)) + 2) ((q : ℝ) ^ ε)`. -/
theorem exists_norm_inv_LFunction_zeroFree_siegel {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ z : ℂ,
        1 - min (c₀ / (Real.log ((q : ℝ) * (|z.im| + 4)) + 2)) (c₀ * (q : ℝ) ^ (-ε)) ≤ z.re →
        z.re ≤ 2 →
          χ.LFunction z ≠ 0 ∧ ‖(χ.LFunction z)⁻¹‖ ≤
            C₀ * max (Real.log ((q : ℝ) * (|z.im| + 4)) + 2) ((q : ℝ) ^ ε) := by
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region_siegel hε
  obtain ⟨C_ld1, hC_ld1_nn, hC_ld1⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  let δ_const : ℝ := min c_zf (1 / 16)
  have hδc_pos : 0 < δ_const := lt_min hc_zf_pos (by norm_num)
  have hδc_le : δ_const ≤ 1 / 16 := min_le_right _ _
  have hδc_zf : δ_const ≤ c_zf := min_le_left _ _
  let c₀ : ℝ := δ_const / 2; have hc₀_pos : 0 < c₀ := by positivity
  let C₀ : ℝ := Real.exp (56 + C_ld1) * (c₀⁻¹ + 1)
  refine ⟨c₀, C₀, hc₀_pos, by positivity, fun q _ χ hχ z hz_lo hz_hi ↦ ?_⟩
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  let t : ℝ := z.im; let σ : ℝ := z.re; let lg : ℝ := Real.log ((q : ℝ) * (|t| + 4)) + 2
  have hlg_ge2 : 2 ≤ lg := by
    linarith [Real.log_nonneg (by nlinarith [abs_nonneg t] : (1 : ℝ) ≤ q * (|t| + 4))]
  let δ : ℝ := min (c₀ / lg) (c₀ * (q : ℝ) ^ (-ε))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_lg : δ ≤ c₀ / lg := min_le_left _ _
  have hδ_le_q : δ ≤ c₀ * (q : ℝ) ^ (-ε) := min_le_right _ _
  have hδ_le64 : δ ≤ 1 / 64 := hδ_le_lg.trans
    ((div_le_iff₀ (by linarith)).mpr (by dsimp only [c₀]; nlinarith))
  have hσ_lo : 1 - δ ≤ σ := hz_lo
  have h2δ_zf : ∀ w : ℂ, |w.im| + 3 ≤ |t| + 4 → 1 - 2 * δ ≤ w.re → χ.LFunction w ≠ 0 :=
    fun w hw_im hw_re ↦ hzf q χ hχ w <| by
      have hlog_w_pos : 0 < Real.log ((q : ℝ) * (|w.im| + 3)) + 2 := by
        linarith [Real.log_nonneg (by nlinarith [abs_nonneg w.im] : (1 : ℝ) ≤ q * (|w.im| + 3))]
      have hlog_w_le : Real.log ((q : ℝ) * (|w.im| + 3)) + 2 ≤ lg := by
        linarith [Real.log_le_log (by positivity : 0 < (q : ℝ) * (|w.im| + 3))
          (mul_le_mul_of_nonneg_left hw_im hq_pos.le)]
      have h1 := ((mul_le_mul_of_nonneg_left hδ_le_lg zero_le_two).trans_eq
        (by dsimp only [c₀]; ring)).trans (div_le_div₀ hc_zf_pos.le hδc_zf hlog_w_pos hlog_w_le)
      have h2 : 2 * δ ≤ c_zf * (q : ℝ) ^ (-ε) :=
        (mul_le_mul_of_nonneg_left hδ_le_q zero_le_two).trans (by
          dsimp only [c₀]; nlinarith [Real.rpow_pos_of_pos hq_pos (-ε)])
      linarith [le_min h1 h2]
  have hne_z : χ.LFunction z ≠ 0 :=
    h2δ_zf z (by dsimp only [t]; linarith) (by change _ ≤ σ; linarith)
  refine ⟨hne_z, ?_⟩
  have hmax_ge2 : 2 ≤ max lg ((q : ℝ) ^ ε) := hlg_ge2.trans (le_max_left _ _)
  have hδinv_le : δ⁻¹ + 2 ≤ (c₀⁻¹ + 1) * max lg ((q : ℝ) ^ ε) := by
    have hδinv : δ⁻¹ ≤ c₀⁻¹ * max lg ((q : ℝ) ^ ε) := by
      dsimp only [δ]; rcases le_or_gt (c₀ / lg) (c₀ * (q : ℝ) ^ (-ε)) with hle | hgt
      · rw [min_eq_left hle, inv_div, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · rw [min_eq_right hgt.le, mul_inv, Real.rpow_neg hq_pos.le, inv_inv]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    linarith
  by_cases hσ_gt : 1 + δ ≤ σ
  · have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_LFunction_le χ
      (by change 1 < σ; linarith : 1 < z.re)
    have hinv_le : (z.re - 1)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos (by change _ ≤ σ - 1; linarith)
    exact (by linarith : ‖(χ.LFunction z)⁻¹‖ ≤ (c₀⁻¹ + 1) * max lg ((q : ℝ) ^ ε)).trans
      ((le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp (by linarith : 0 ≤ 56 + C_ld1))).trans_eq (by dsimp only [C₀]; ring))
  · push Not at hσ_gt
    let s₀ : ℂ := ((1 + 1 / 16 : ℝ) : ℂ) + (t : ℂ) * I
    let z₁ : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I
    have hs₀_re : s₀.re = 1 + 1 / 16 := by simp [s₀]
    have hs₀_im : s₀.im = t := by simp [s₀]
    have hs₀_gt1 : 1 < s₀.re := by linarith
    have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs₀_gt1.le
    have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 18 := by
      have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_LFunction_le χ hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at hbd; linarith [show (1 / 16 : ℝ)⁻¹ = 16 by norm_num]
    let M : ℝ := Real.log (36 * (q : ℝ) * (|t| + 4))
    have hM_pos : 0 < M := Real.log_pos (by nlinarith [abs_nonneg t])
    have hM_le : M ≤ 2 * lg := by
      dsimp only [M, lg]; rw [show 36 * (q : ℝ) * (|t| + 4) = 36 * ((q : ℝ) * (|t| + 4)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith [log_thirtySix_le_four]
    have hbd : ∀ w ∈ closedBall s₀ (1 / 2), ‖χ.LFunction w‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ :=
      fun w hw ↦ by
      have hdw : ‖w - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have hw_re : 1 / 2 ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
      have hw_im : |w.im| ≤ |t| + 1 / 2 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_im, hs₀_im] at this; linarith [abs_sub_abs_le_abs_sub w.im t]
      have hwn : ‖w‖ ≤ |t| + 3 := by
        have hw_re_hi : w.re ≤ 2 := by
          have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
          rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).2]
        exact (Complex.norm_le_abs_re_add_abs_im w).trans
          (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hLw : ‖χ.LFunction w‖ ≤ 2 * (q : ℝ) * (|t| + 4) := by
        refine (χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < w.re)).trans ?_
        rw [div_le_iff₀ (by linarith : 0 < w.re)]
        exact ((mul_le_mul_of_nonneg_left (by linarith : ‖w‖ ≤ |t| + 4) hq_pos.le).trans
          (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 2 * w.re))).trans_eq
          (by ring)
      rw [Real.exp_log (by positivity), ← div_le_iff₀ (norm_pos_iff.mpr hs₀_ne),
        div_eq_mul_inv, ← norm_inv]
      exact (mul_le_mul hLw hinv_s₀ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hL_an : AnalyticOnNhd ℂ χ.LFunction (closedBall s₀ (1 / 2)) :=
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
        isOpen_univ).mono (Set.subset_univ _)
    have hL_half := hL_an.mono (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    let D := MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4))
    have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall s₀ (1 / 4))
    let S : Finset ℂ := hD_fin.toFinset
    have hS_prop : ∀ ρ ∈ S, 0 < D ρ ∧ ρ.re < 1 - 2 * δ := fun ρ hρS ↦ by
      have hρB := D.supportWithinDomain ((Set.Finite.mem_toFinset hD_fin).mp hρS)
      have hDpos : 0 < D ρ := lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hL_half ρ)
        (Ne.symm ((Set.Finite.mem_toFinset hD_fin).mp hρS))
      have hρ0 : χ.LFunction ρ = 0 := by
        by_contra hne
        exact hDpos.ne' (by rw [hL_half.meromorphicOn.divisor_apply hρB,
          (hL_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]; rfl)
      have hρ_im : |ρ.im| + 3 ≤ |t| + 4 := by
        have him := (Complex.abs_im_le_norm (ρ - s₀)).trans
          (by simpa [mem_closedBall, dist_eq_norm] using hρB : ‖ρ - s₀‖ ≤ 1 / 4)
        rw [Complex.sub_im, hs₀_im] at him; linarith [abs_sub_abs_le_abs_sub ρ.im t]
      refine ⟨hDpos, ?_⟩; by_contra hge; push Not at hge; exact absurd hρ0 (h2δ_zf ρ hρ_im hge)
    have hmem_ball : ∀ u ∈ Set.Icc (1 - δ) (1 + δ),
        ((u : ℂ) + (t : ℂ) * I) ∈ closedBall s₀ ((1 / 2 : ℝ) / 4) := fun u hu ↦ by
      rw [mem_closedBall, dist_eq_norm, show ((u : ℂ) + (t : ℂ) * I) - s₀ =
        (((u - (1 + 1 / 16) : ℝ) : ℂ)) from by apply Complex.ext <;> simp [s₀],
        Complex.norm_real, Real.norm_eq_abs]
      linarith [(abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩ :
        |u - (1 + 1 / 16)| ≤ 1 / 16 + δ)]
    have hne_strip : ∀ u ∈ Set.Icc (1 - δ) (1 + δ), χ.LFunction ((u : ℂ) + (t : ℂ) * I) ≠ 0 :=
      fun u hu ↦ h2δ_zf _ (by simp; linarith) (by simp; linarith [hu.1])
    have hz₁_ne : χ.LFunction z₁ ≠ 0 := hne_strip (1 + δ) ⟨by linarith, le_rfl⟩
    have hz₁_re : z₁.re = 1 + δ := by simp [z₁]
    have hld_z₁_bd : ‖_root_.logDeriv χ.LFunction z₁‖ ≤ δ⁻¹ + C_ld1 := by
      simpa [hz₁_re, add_sub_cancel_left] using hC_ld1 q χ z₁ (by linarith)
    have hfinsum_eq : ∀ w : ℂ,
        ∑ᶠ ρ, (MeromorphicOn.divisor χ.LFunction (closedBall s₀ ((1 / 2 : ℝ) / 2)) ρ : ℂ) /
            (w - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (w - ρ) := fun w ↦ by
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
      refine finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ (Set.Finite.mem_toFinset hD_fin).mpr
        fun h0 ↦ (Function.mem_support.mp hρ) (by
          rw [show (MeromorphicOn.divisor χ.LFunction (closedBall s₀ (1 / 4)) ρ : ℂ) =
            (D ρ : ℂ) from rfl, h0]; simp)
    have hsum_re_eq : ∀ w : ℂ, (∑ ρ ∈ S, (D ρ : ℂ) / (w - ρ)).re =
        ∑ ρ ∈ S, (D ρ : ℝ) * ((w - ρ)⁻¹).re := fun w ↦ by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    have hlandau_z₁ := MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound (R := 1 / 2)
      (by norm_num) hM_pos hL_an hs₀_ne hbd z₁ (hmem_ball (1 + δ) ⟨by linarith, le_rfl⟩) hz₁_ne
    rw [hfinsum_eq z₁, show 50 * M / (1 / 2 : ℝ) = 100 * M by ring] at hlandau_z₁
    have hsum_z₁_le : ∑ ρ ∈ S, (D ρ : ℝ) * ((z₁ - ρ)⁻¹).re ≤
        ‖_root_.logDeriv χ.LFunction z₁‖ + 100 * M := by
      have h := (Complex.abs_re_le_norm _).trans hlandau_z₁; rw [Complex.sub_re, hsum_re_eq] at h
      have hre2 := (le_abs_self (_root_.logDeriv χ.LFunction z₁).re).trans
        (Complex.abs_re_le_norm _)
      linarith [(abs_le.mp h).1]
    have hre_ld_le : ∀ u ∈ Set.Icc (1 - δ) (1 + δ),
        (_root_.logDeriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re ≤
          3 * δ⁻¹ + 3 * C_ld1 + 400 * M := fun u hu ↦ by
      let w : ℂ := (u : ℂ) + (t : ℂ) * I
      have hlandau_w := MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound (R := 1 / 2)
        (by norm_num) hM_pos hL_an hs₀_ne hbd w (hmem_ball u hu) (hne_strip u hu)
      rw [hfinsum_eq w, show 50 * M / (1 / 2 : ℝ) = 100 * M by ring] at hlandau_w
      have hre_w : (_root_.logDeriv χ.LFunction w).re ≤
          (∑ ρ ∈ S, (D ρ : ℝ) * ((w - ρ)⁻¹).re) + 100 * M := by
        have h := (Complex.abs_re_le_norm _).trans hlandau_w; rw [Complex.sub_re, hsum_re_eq] at h
        linarith [(abs_le.mp h).2]
      have hsum_w_le : ∑ ρ ∈ S, (D ρ : ℝ) * ((w - ρ)⁻¹).re ≤
          3 * ∑ ρ ∈ S, (D ρ : ℝ) * ((z₁ - ρ)⁻¹).re := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρS ↦ ?_
        obtain ⟨hDpos, hρ_re⟩ := hS_prop ρ hρS
        rw [← mul_assoc, mul_comm (3 : ℝ) (D ρ : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hDpos.le)
        rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          show w.re = u by simp [w], show w.im = t by simp [w], Complex.inv_re,
          Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hz₁_re, show z₁.im = t by simp [z₁]]
        simp only [← sq]
        exact re_inv_sub_le_three_mul (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [hu.1])
      linarith
    have hcont_ld : ContinuousOn
        (fun u : ℝ ↦ (_root_.logDeriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re)
        (Set.Icc σ (1 + δ)) := by
      have hline : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (Set.Icc σ (1 + δ)) :=
        (Complex.continuous_ofReal.add continuous_const).continuousOn
      refine Complex.continuous_re.comp_continuousOn ?_; simp_rw [_root_.logDeriv_apply]
      exact ((DirichletCharacter.differentiable_LFunction hχ).deriv.continuous.comp_continuousOn
        hline).div ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp_continuousOn
        hline) fun u hu ↦ hne_strip u ⟨hσ_lo.trans hu.1, hu.2⟩
    have hftc : Real.log ‖χ.LFunction z₁‖ - Real.log ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ =
        ∫ u in σ..(1 + δ), (_root_.logDeriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re := by
      have hlog_norm : ∀ w : ℂ, (1 / 2 : ℝ) * Real.log (Complex.normSq w) = Real.log ‖w‖ :=
        fun w ↦ by rw [Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]; ring
      rw [← hlog_norm, ← hlog_norm]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
        rw [Set.uIcc_of_le hσ_gt.le] at hu
        exact hasDerivAt_half_log_normSq_LFunction hχ (hne_strip u ⟨hσ_lo.trans hu.1, hu.2⟩))
        ((hcont_ld.mono (by rw [Set.uIcc_of_le hσ_gt.le])).intervalIntegrable)).symm
    have hint_le : ∫ u in σ..(1 + δ), (_root_.logDeriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re ≤
        56 + C_ld1 := by
      have h2δM : (2 * δ) * M ≤ 1 / 8 := by
        have h1 : 2 * δ * M ≤ (δ_const / lg) * (2 * lg) :=
          mul_le_mul ((mul_le_mul_of_nonneg_left hδ_le_lg zero_le_two).trans_eq
            (by dsimp only [c₀]; ring)) hM_le hM_pos.le (by positivity)
        have h2 : (δ_const / lg) * (2 * lg) = 2 * δ_const := by field_simp
        linarith
      calc ∫ u in σ..(1 + δ), (_root_.logDeriv χ.LFunction ((u : ℂ) + (t : ℂ) * I)).re
          ≤ ∫ _u in σ..(1 + δ), (3 * δ⁻¹ + 3 * C_ld1 + 400 * M) :=
            intervalIntegral.integral_mono_on hσ_gt.le ((hcont_ld.mono
              (by rw [Set.uIcc_of_le hσ_gt.le])).intervalIntegrable) intervalIntegrable_const
              fun u hu ↦ hre_ld_le u ⟨hσ_lo.trans hu.1, hu.2⟩
        _ = (1 + δ - σ) * (3 * δ⁻¹ + 3 * C_ld1 + 400 * M) := by simp [smul_eq_mul]; ring
        _ ≤ (2 * δ) * (3 * δ⁻¹ + 3 * C_ld1 + 400 * M) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 6 + 6 * δ * C_ld1 + 400 * ((2 * δ) * M) := by field_simp; ring
        _ ≤ 56 + C_ld1 := by nlinarith
    have hz_eq : z = (σ : ℂ) + (t : ℂ) * I := by simp [σ, t, Complex.re_add_im]
    have hσ_ne : χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := hz_eq ▸ hne_z
    have hratio_exp : ‖χ.LFunction z₁‖ / ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (56 + C_ld1) := by
      have := Real.exp_le_exp.mpr (by rw [Real.log_div (norm_ne_zero_iff.mpr hz₁_ne)
        (norm_ne_zero_iff.mpr hσ_ne)]; linarith :
        Real.log (‖χ.LFunction z₁‖ / ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖) ≤ 56 + C_ld1)
      rwa [Real.exp_log (div_pos (norm_pos_iff.mpr hz₁_ne) (norm_pos_iff.mpr hσ_ne))] at this
    have hinv_exp : ‖(χ.LFunction z)⁻¹‖ ≤ Real.exp (56 + C_ld1) * ‖(χ.LFunction z₁)⁻¹‖ := by
      rw [hz_eq, norm_inv, norm_inv, inv_eq_one_div, inv_eq_one_div, mul_one_div,
        le_div_iff₀ (norm_pos_iff.mpr hz₁_ne)]
      exact (by ring : (1 / ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖) * ‖χ.LFunction z₁‖ =
        ‖χ.LFunction z₁‖ / ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖).symm ▸ hratio_exp
    have hbd_z₁ : ‖(χ.LFunction z₁)⁻¹‖ ≤ δ⁻¹ + 2 := by
      have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_LFunction_le χ
        (by linarith : 1 < z₁.re)
      rwa [hz₁_re, add_sub_cancel_left] at h1
    exact ((hinv_exp.trans (mul_le_mul_of_nonneg_left hbd_z₁ (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left hδinv_le (Real.exp_pos _).le)).trans_eq (by dsimp only [C₀]; ring)

/-! ### Section 3: Shared Truncated Perron Shift and Twisted Möbius Bound -/

private lemma norm_inv_le_two_div_one_add_abs {z : ℂ} (hz : 3 / 4 ≤ z.re) :
    ‖z‖⁻¹ ≤ 2 / (1 + |z.im|) := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4)
    (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  have hsq : (1 + |z.im|) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hre2 : (3 / 4 : ℝ) ^ 2 ≤ z.re ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|z.im| - 1 / 3), sq_abs z.im]
  have hle : 1 + |z.im| ≤ 2 * ‖z‖ := by by_contra hlt; push Not at hlt; nlinarith [abs_nonneg z.im]
  rw [inv_eq_one_div, div_le_div_iff₀ hz_pos (by positivity)]; linarith

private lemma exp_bound_of_le_u0 {S u₀ c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (hS : S ≤ x) (hsmall : Real.log x ≤ u₀) :
    S ≤ Real.exp (c * Real.sqrt u₀) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hexp_ge : 1 ≤ Real.exp (c * Real.sqrt u₀) * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
  exact (hS.trans (le_mul_of_one_le_right hx hexp_ge)).trans_eq (by ring)

private lemma abs_sum_Icc_ite_moebius_le (P : ℕ → Prop) [DecidablePred P] {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if P n then (moebius n : ℝ) else 0| ≤ x :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ by
    split_ifs <;> [exact_mod_cast abs_moebius_le_one (n := n); simp]).trans ((by
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_one_sub_one] :
    ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) = (⌊x⌋₊ : ℝ)).trans_le (Nat.floor_le hx)))

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  simpa [Real.log_exp] using Real.log_le_log (by norm_num)
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2)

private lemma perron_log_y_setup {x u₀ c_z : ℝ} (hx : 3 ≤ x) (hbig : u₀ < Real.log x)
    (hc_z : 0 < c_z) (hc_z20 : c_z ≤ 1 / 20)
    (hu₀8 : 8 ≤ u₀) (hu₀2 : 2 * ((Real.log 2 / c_z) ^ 2 + 1) ≤ u₀) :
    let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2; let u : ℝ := Real.log y
    3 ≤ y ∧ y ≤ 2 * x ∧ x ≤ 2 * y ∧ 4 ≤ u ∧ Real.log x ≤ 2 * u ∧ 2 ≤ Real.sqrt u ∧
      Real.sqrt u ≤ u ∧ Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u ∧
      c_z / Real.sqrt u ≤ 1 / 4 ∧ 2 ≤ Real.exp (c_z * Real.sqrt u) := by
  let N : ℕ := ⌊x⌋₊
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 3 ≤ N)
  let y : ℝ := (N : ℝ) + 1 / 2; have hy3 : (3 : ℝ) ≤ y := by dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_2x : y ≤ 2 * x := by
    have : (N : ℝ) ≤ x := Nat.floor_le (by linarith); dsimp only [y]; linarith
  have hx_le_2y : x ≤ 2 * y := by
    have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x; dsimp only [y]; linarith
  let u : ℝ := Real.log y; have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le_2u : Real.log x ≤ 2 * u := by
    have h1 := Real.log_le_log (by linarith) hx_le_2y
    rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
    linarith [Real.log_le_log zero_lt_two (by linarith : 2 ≤ y)]
  have hu4 : 4 ≤ u := by linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_le : Real.sqrt u ≤ u := by
    simpa [Real.sqrt_sq (by linarith : 0 ≤ u)] using Real.sqrt_le_sqrt (by nlinarith : u ≤ u ^ 2)
  have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
    have h2 := Real.sqrt_le_sqrt (by linarith : Real.log x / 4 ≤ u)
    rwa [Real.sqrt_div hlogx_pos.le, hsqrt4] at h2
  have hT2 : 2 ≤ Real.exp (c_z * Real.sqrt u) := by
    have hsq := Real.sqrt_le_sqrt (by linarith : (Real.log 2 / c_z) ^ 2 ≤ u)
    rw [Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hc_z.le), div_le_iff₀ hc_z,
      mul_comm] at hsq
    exact (Real.exp_log zero_lt_two).symm.le.trans (Real.exp_le_exp.mpr hsq)
  have hsqrt_ge2 : 2 ≤ Real.sqrt u := hsqrt4 ▸ Real.sqrt_le_sqrt hu4
  exact ⟨hy3, hy_le_2x, hx_le_2y, hu4, hlogx_le_2u, hsqrt_ge2, hsqrt_le,
    hsqrt_rel, (div_le_self hc_z.le (by linarith)).trans (by linarith), hT2⟩

private lemma c_z_div_sqrt_le_c0_div_log {c_z c₀ u L : ℝ} (hc_z : 0 < c_z) (hc₀ : 0 < c₀)
    (hc20 : c_z ≤ 1 / 20) (hc : c_z ≤ c₀ / 4) (hu : 0 < u) (hL_pos : 0 < L)
    (hL : L ≤ 2 * c_z * Real.sqrt u) :
    c_z / Real.sqrt u ≤ c₀ / L := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hc_div : c_z ≤ c₀ / (2 * c_z) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hc_z, hc20, hc])
  exact ((div_le_div_of_nonneg_right hc_div hsu.le).trans_eq (by ring)).trans
    (div_le_div_of_nonneg_left hc₀.le hL_pos hL)

private lemma perron_rect_exp_bound {x u₀ c_z deg M₀ K_abs C_p : ℝ}
    (hx : 3 ≤ x) (hbig : u₀ < Real.log x) (hc_z : 0 < c_z) (hc_z20 : c_z ≤ 1 / 20)
    (hu₀8 : 8 ≤ u₀) (hu₀2 : 2 * ((Real.log 2 / c_z) ^ 2 + 1) ≤ u₀)
    (hdeg : 0 ≤ deg) (hM₀ : 0 < M₀) (hK_abs : 0 < K_abs) (hC_p : 0 < C_p)
    (f : ℕ → ℂ) (hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (hperron : ∀ (N' : ℕ) (T' : ℝ) (f' : ℕ → ℂ), 3 ≤ N' → 2 ≤ T' → (∀ n, ‖f' n‖ ≤ 1) →
      let y' := (N' : ℝ) + 1 / 2; let c' := 1 + 1 / Real.log y'
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T')..T', LSeries f' ((c' : ℂ) + t * I) *
        TauCeti.perronIntegrand y' c' t) - ∑ n ∈ Finset.Icc 1 N', f' n‖ ≤
        C_p * y' * Real.log y' / T')
    (hlog1T : Real.log (1 + Real.exp (c_z * Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)))) ≤
      Real.log ((⌊x⌋₊ : ℝ) + 1 / 2))
    (hK : (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) ^ (deg + 1) *
      Real.exp (-(c_z / 2) * Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2))) ≤ K_abs)
    (F : ℂ → ℂ)
    (hF_diff : DifferentiableOn ℂ F
      (Set.uIcc (1 - c_z / Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)))
        (1 + 1 / Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) ×ℂ
        Set.uIcc (-Real.exp (c_z * Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2))))
          (Real.exp (c_z * Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2))))))
    (hF_bd : ∀ z ∈
      Set.uIcc (1 - c_z / Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)))
        (1 + 1 / Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) ×ℂ
        Set.uIcc (-Real.exp (c_z * Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2))))
          (Real.exp (c_z * Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)))),
      ‖F z‖ ≤ M₀ * (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) ^ deg)
    (hF_eq : ∀ t : ℝ,
      LSeries f (((1 + 1 / Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) : ℝ) : ℂ) + t * I) =
        F (((1 + 1 / Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) : ℝ) : ℂ) + t * I)) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      2 * (C_p + 10 * M₀) * K_abs * x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
  obtain ⟨hy3, hy_le_2x, _, hu4, _, _, _, hsqrt_rel, hr4, hT2⟩ :=
    perron_log_y_setup hx hbig hc_z hc_z20 hu₀8 hu₀2
  let N : ℕ := ⌊x⌋₊; have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  let y : ℝ := (N : ℝ) + 1 / 2; let u : ℝ := Real.log y
  let r : ℝ := c_z / Real.sqrt u; let T : ℝ := Real.exp (c_z * Real.sqrt u); let c : ℝ := 1 + 1 / u
  have hy3' : 3 ≤ y := hy3; have hy_le_2x' : y ≤ 2 * x := hy_le_2x; have hu4' : 4 ≤ u := hu4
  have hsqrt_rel' : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := hsqrt_rel
  have hr4' : r ≤ 1 / 4 := hr4; have hT2' : 2 ≤ T := hT2; have hy_pos : 0 < y := by linarith
  have hr_pos : 0 < r := div_pos hc_z (Real.sqrt_pos.mpr (by linarith))
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one (by linarith : 0 < u)).mpr (by linarith)
    dsimp only [c]; linarith
  have hper := hperron N T f hN3 hT2' hf1; dsimp only at hper
  let H : ℂ → ℂ := fun s ↦ F s * ((y : ℂ) ^ s / s)
  let rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
  have hH_diff : DifferentiableOn ℂ H rect := fun s hs ↦ by
    have hsre : s.re ∈ Set.Icc (1 - r) c := by
      have h1 := hs.1; rwa [Set.uIcc_of_le (by linarith : 1 - r ≤ c)] at h1
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre; linarith [hsre.1]
    exact (hF_diff s hs).mul (((differentiableAt_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).div
        differentiableAt_id hs0).differentiableWithinAt)
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]; rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel (by linarith : Real.log y ≠ 0)]
    nlinarith [Real.exp_one_lt_d9]
  have hy_mr : y ^ (1 - r) = y * Real.exp (-c_z * Real.sqrt u) := by
    rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos]
    congr 2; have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
    dsimp only [r, u]; rw [mul_neg, neg_mul, neg_inj]
    calc Real.log y * (c_z / Real.sqrt (Real.log y))
        = (c_z / Real.sqrt (Real.log y)) * (Real.sqrt u * Real.sqrt u) := by rw [hmul]; ring
      _ = c_z * Real.sqrt (Real.log y) := by dsimp only [u]; field_simp
  let M_F := M₀ * u ^ deg; have hM_F : 0 ≤ M_F := by positivity
  let M_v := 2 * M_F * y * Real.exp (-c_z * Real.sqrt u); have hMv_nn : 0 ≤ M_v := by positivity
  let M_h := 3 * M_F * y * Real.exp (-c_z * Real.sqrt u); have hMh_nn : 0 ≤ M_h := by positivity
  have hhoriz : ∀ (s_im : ℝ), |s_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
      ‖H ((σ : ℂ) + (s_im : ℂ) * I)‖ ≤ M_h := fun s_im hsim σ hσ ↦ by
    let z : ℂ := (σ : ℂ) + (s_im : ℂ) * I
    have hz_mem : z ∈ rect :=
      ⟨by simpa [z, Set.uIcc_of_le (by linarith : 1 - r ≤ c)] using hσ,
       by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using abs_le.mp hsim.le⟩
    have hcpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = σ by simp [z]]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans hyc_le
    have hinv : ‖z‖⁻¹ ≤ Real.exp (-c_z * Real.sqrt u) := by
      rw [show (-c_z * Real.sqrt u) = -(c_z * Real.sqrt u) by ring, Real.exp_neg]
      exact inv_anti₀ (by linarith) (by simpa [z, hsim] using Complex.abs_im_le_norm z : T ≤ ‖z‖)
    refine (show ‖H z‖ = ‖F z‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) by
      simp only [H, div_eq_mul_inv, norm_mul, norm_inv]).trans_le ?_
    exact (mul_le_mul (hF_bd z hz_mem) (mul_le_mul hcpow hinv (by positivity) (by positivity))
      (by positivity) hM_F).trans_eq (by dsimp only [M_h]; ring)
  have hshift :=
    MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one
      (H := H) (G := H) (R := 0) hr_pos hc1 (by linarith : 0 < T) hH_diff (fun _ _ _ ↦ by simp)
      (fun t ht ↦ by
        let z : ℂ := ((1 - r : ℝ) : ℂ) + (t : ℂ) * I
        have hz_mem : z ∈ rect := ⟨by simp [z],
          by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using ht⟩
        have hz_re : z.re = 1 - r := by simp [z]
        have hcpow : ‖(y : ℂ) ^ z‖ = y * Real.exp (-c_z * Real.sqrt u) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hz_re, hy_mr]
        have hinv : ‖z‖⁻¹ ≤ 2 / (1 + |t|) := by
          simpa only [z, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using
            norm_inv_le_two_div_one_add_abs (z := z) (by rw [hz_re]; linarith)
        refine (show ‖H z‖ = ‖F z‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) by
          simp only [H, div_eq_mul_inv, norm_mul, norm_inv]).trans_le ?_
        have hzv : ‖(y : ℂ) ^ z‖ * ‖z‖⁻¹ ≤
            (y * Real.exp (-c_z * Real.sqrt u)) * (2 / (1 + |t|)) := by
          rw [hcpow]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        exact ((mul_le_mul (hF_bd z hz_mem) hzv (by positivity) hM_F).trans_eq
          (by dsimp only [M_v, M_F]; ring) : ‖F z‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) ≤ M_v / (1 + |t|)))
      (hhoriz T (abs_of_pos (by linarith)))
      (hhoriz (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
  have hint_eq : (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) =
      ∫ t in (-T)..T, H ((c : ℂ) + t * I) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [hF_eq t, TauCeti.perronIntegrand_def]
  rw [hint_eq] at hper; rw [sub_zero] at hshift
  have htri : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I))‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
          ∑ n ∈ Finset.Icc 1 N, f n‖ := by
    simpa [sub_sub_cancel] using norm_sub_le
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)))
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Finset.Icc 1 N, f n)
  have hpi1 : 1 ≤ π := by linarith only [Real.pi_gt_three]
  have hu1 : 1 ≤ u := by linarith only [hu4']
  have hudeg1 : u ^ deg * u = u ^ (deg + 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hu_le : u ≤ u ^ (deg + 1) := ((one_mul u).symm.trans_le
    (mul_le_mul_of_nonneg_right (Real.one_le_rpow hu1 hdeg) (by linarith))).trans_eq hudeg1
  have hudeg_le : u ^ deg ≤ u ^ (deg + 1) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have h1_le : M_v * Real.log (1 + T) / π ≤
      4 * M₀ * y * u ^ (deg + 1) * Real.exp (-c_z * Real.sqrt u) := by
    refine ((div_le_self (mul_nonneg hMv_nn (Real.log_nonneg (by linarith))) hpi1).trans
      (mul_le_mul_of_nonneg_left hlog1T hMv_nn)).trans ?_
    dsimp only [M_v, M_F]; rw [show 2 * (M₀ * u ^ deg) * y * Real.exp (-c_z * Real.sqrt u) * u =
      2 * M₀ * y * (u ^ deg * u) * Real.exp (-c_z * Real.sqrt u) by ring, hudeg1]
    linarith [show 0 ≤ M₀ * y * u ^ (deg + 1) * Real.exp (-c_z * Real.sqrt u) by positivity]
  have h2_le : M_h * (c - (1 - r)) / π ≤
      6 * M₀ * y * u ^ (deg + 1) * Real.exp (-c_z * Real.sqrt u) := by
    refine ((div_le_self (mul_nonneg hMh_nn (by linarith only [hc1, hr_pos])) hpi1).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hc2, hr4'] : c - (1 - r) ≤ 2) hMh_nn)).trans ?_
    rw [show M_h * 2 = 6 * M₀ * y * u ^ deg * Real.exp (-c_z * Real.sqrt u) by
      dsimp only [M_h, M_F]; ring]; gcongr
  have hper_le : C_p * y * Real.log y / T ≤
      C_p * y * u ^ (deg + 1) * Real.exp (-c_z * Real.sqrt u) := by
    rw [div_eq_mul_inv, show (-c_z * Real.sqrt u) = -(c_z * Real.sqrt u) by ring, Real.exp_neg]
    change C_p * y * u * T⁻¹ ≤ C_p * y * u ^ (deg + 1) * T⁻¹; gcongr
  have hexp_split : Real.exp (-c_z * Real.sqrt u) =
      Real.exp (-(c_z / 2) * Real.sqrt u) * Real.exp (-(c_z / 2) * Real.sqrt u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_x := Real.exp_le_exp.mpr (by nlinarith only [hc_z, hsqrt_rel'] :
    -(c_z / 2) * Real.sqrt u ≤ -(c_z / 4) * Real.sqrt (Real.log x))
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      (C_p + 10 * M₀) * y * u ^ (deg + 1) * Real.exp (-c_z * Real.sqrt u) :=
    (htri.trans (add_le_add (hshift.trans (add_le_add h1_le h2_le))
      (hper.trans hper_le))).trans_eq (by ring)
  exact ((hsum_bd.trans_eq (by rw [hexp_split]; ring)).trans (by gcongr : (C_p + 10 * M₀) * y *
    (u ^ (deg + 1) * Real.exp (-(c_z / 2) * Real.sqrt u)) * Real.exp (-(c_z / 2) * Real.sqrt u) ≤
      (C_p + 10 * M₀) * (2 * x) * K_abs * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)))).trans_eq
    (by ring)

private lemma LSeries_moebius_twist_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeries (fun n ↦ (moebius n : ℂ) * χ n) s = (χ.LFunction s)⁻¹ :=
  (LSeries_congr (fun _ ↦ mul_comm _ _) s).trans (eq_inv_of_mul_eq_one_right
    (χ.LFunction_eq_LSeries hs ▸ DirichletCharacter.LSeries.mul_mu_eq_one χ hs))

/-- Uniform exponential-saving Siegel–Walfisz bound for twisted Möbius sums:
for every `A > 0`, there exist `C, c > 0` such that for all `x ≥ 3`, `1 ≤ q ≤ (log x) ^ A`, and
nonprincipal `χ : DirichletCharacter ℂ q`,
`‖moebiusTwistSum q χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))`. -/
theorem exists_moebiusTwistSum_exp_bound (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖moebiusTwistSum q χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  let ε : ℝ := 1 / (4 * max A 1)
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, hL_inv⟩ :=
    exists_norm_inv_LFunction_zeroFree_siegel (ε := ε) (by positivity)
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_bounded_error_log
  let c_z : ℝ := min (c₀ / 4) (1 / 20)
  have hc_z_pos : 0 < c_z := lt_min (by positivity) (by norm_num)
  have hc_z_le20 : c_z ≤ 1 / 20 := min_le_right _ _
  have hc_z_c₀ : c_z ≤ c₀ / 4 := min_le_left _ _
  let M_u : ℝ := (4 * A + 10) / c_z
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c_z) ^ 2 + 1)) (2 * (M_u ^ 4 + 1)))
  obtain ⟨K_abs, hK_abs_pos, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (c_z / 2) 2 (by positivity)
  let C_big : ℝ := 2 * (C_p + 10 * (2 * C₀)) * K_abs
  let C_small : ℝ := Real.exp (c_z / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, c_z / 4, by positivity, by positivity, fun x hx q _ hq_le χ hχ ↦ ?_⟩
  by_cases hsmall : Real.log x ≤ u₀
  · exact (exp_bound_of_le_u0 (by positivity) (by linarith)
      (norm_moebiusTwistSum_le_self q χ (by linarith)) hsmall).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_big C_small)
        (by linarith)) (Real.exp_pos _).le)
  · push Not at hsmall
    obtain ⟨hy3, _, _, hu4, hlogx_le_2u, _, hsqrt_le, _, hr4, hT2⟩ :=
      perron_log_y_setup hx hsmall hc_z_pos hc_z_le20 (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
    let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2; let u : ℝ := Real.log y
    let r : ℝ := c_z / Real.sqrt u; let T : ℝ := Real.exp (c_z * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hu4' : 4 ≤ u := hu4; have hT2' : 2 ≤ T := hT2; have hsq_u : Real.sqrt u ≤ u := hsqrt_le
    have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
    have hc2 : c ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one (by linarith : 0 < u)).mpr (by linarith)
      dsimp only [c]; linarith
    have hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A := hq_le.trans
      (Real.rpow_le_rpow (by linarith [Real.log_pos (by linarith : 1 < x)]) hlogx_le_2u hA.le)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c_z * Real.sqrt u := by
      have hlog1 : Real.log ((q : ℝ) * (T + 4)) ≤
          A * Real.log (2 * u) + c_z * Real.sqrt u + Real.log 3 :=
        (Real.log_le_log (by positivity) (mul_le_mul hq_le_2u (by linarith only [hT2'] :
          T + 4 ≤ 3 * T) (by positivity) (by positivity))).trans_eq (by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
              Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_pos _).ne',
              show Real.log T = c_z * Real.sqrt u from Real.log_exp _]; ring)
      have hlog2u : Real.log (2 * u) ≤ 4 * u ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul two_ne_zero (by linarith)]
        have hexp := Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log u)
        rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)] at hexp; linarith [Real.log_two_lt_d9]
      have hM_le : M_u ≤ u ^ (1 / 4 : ℝ) := by
        have hu_M : M_u ^ 4 ≤ u := by
          have : 2 * (M_u ^ 4 + 1) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
          linarith only [hu4', hlogx_le_2u, hsmall, this]
        have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by linarith)
      have hsq_eq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
        rw [← Real.rpow_add (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      have h1le : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hkey : A * Real.log (2 * u) + Real.log 3 + 2 ≤ c_z * Real.sqrt u :=
        (by nlinarith [log_three_le_two] :
          A * Real.log (2 * u) + Real.log 3 + 2 ≤ (4 * A + 10) * u ^ (1 / 4 : ℝ)).trans
          ((by dsimp only [M_u]; field_simp : (4 * A + 10) * u ^ (1 / 4 : ℝ) =
            c_z * M_u * u ^ (1 / 4 : ℝ)).trans_le ((by gcongr :
            c_z * M_u * u ^ (1 / 4 : ℝ) ≤ c_z * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)).trans_eq
            (by rw [mul_assoc, hsq_eq])))
      linarith
    have hlog1T_le : Real.log (1 + T) ≤ u := by
      have h1 := Real.log_le_log (by linarith : 0 < 1 + T) (by linarith only [hT2'] : 1 + T ≤ 2 * T)
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
      nlinarith only [h1, Real.log_two_lt_d9, hc_z_pos, hc_z_le20, hsq_u, hu4']
    let f : ℕ → ℂ := fun n ↦ (moebius n : ℂ) * χ n
    have hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ by
      dsimp only [f]; rw [norm_mul, Complex.norm_intCast]
      exact (mul_le_mul (by exact_mod_cast abs_moebius_le_one (n := n)) (χ.norm_le_one n)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    let rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
    have hr_nn : 0 ≤ r := div_nonneg hc_z_pos.le (Real.sqrt_nonneg _)
    have hrect_zf : ∀ s ∈ rect, χ.LFunction s ≠ 0 ∧ ‖(χ.LFunction s)⁻¹‖ ≤ 2 * C₀ * u ^ (1 : ℝ) :=
      fun s hs ↦ by
      have hsre : s.re ∈ Set.Icc (1 - r) c := by
        have h1 := hs.1; rwa [Set.uIcc_of_le (by linarith : 1 - r ≤ c)] at h1
      have hsim : |s.im| ≤ T := by
        have h2 := hs.2; rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2; exact abs_le.mpr h2
      have hlg_le : Real.log ((q : ℝ) * (|s.im| + 4)) + 2 ≤ 2 * c_z * Real.sqrt u := by
        linarith [Real.log_le_log (by positivity : 0 < (q : ℝ) * (|s.im| + 4))
          (mul_le_mul_of_nonneg_left (by linarith : |s.im| + 4 ≤ T + 4) hq_pos.le)]
      have hr_le1 : r ≤ c₀ / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2) :=
        c_z_div_sqrt_le_c0_div_log hc_z_pos hc₀_pos hc_z_le20 hc_z_c₀ (by linarith) (by
          have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
          linarith [Real.log_nonneg (by nlinarith [abs_nonneg s.im] : (1 : ℝ) ≤ q * (|s.im| + 4))])
          hlg_le
      have hr_le2 : r ≤ c₀ * (q : ℝ) ^ (-ε) := by
        have hAε : A * ε ≤ 1 / 4 := by
          dsimp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [le_max_left A 1]
        have hq_neg : (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (q : ℝ) ^ (-ε) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by linarith : -(1 / 4 : ℝ) ≤ -(A * ε))).trans
            ((by rw [← Real.rpow_mul (by linarith)]; congr 1; ring :
              (2 * u) ^ (-(A * ε)) = ((2 * u) ^ A) ^ (-ε)).symm ▸
              Real.rpow_le_rpow_of_nonpos hq_pos hq_le_2u (neg_nonpos.mpr (by positivity)))
        have h2pow : (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.mul_rpow zero_le_two (by linarith)]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Real.rpow_neg zero_le_two, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by positivity) ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2))
        have hu_pow : u ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [show r = c_z * u ^ (-(1 / 2 : ℝ)) from by
          dsimp only [r]; rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith), div_eq_mul_inv]]
        exact ((mul_le_mul (by linarith : c_z ≤ c₀ / 2) hu_pow (by positivity)
          (by positivity)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (h2pow.trans hq_neg) hc₀_pos.le)
      have hre_lo : 1 - min (c₀ / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2)) (c₀ * (q : ℝ) ^ (-ε)) ≤
          s.re := (sub_le_sub_left (le_min hr_le1 hr_le2) 1).trans hsre.1
      obtain ⟨hne, hbd⟩ := hL_inv q χ hχ s hre_lo (hsre.2.trans hc2)
      have hq_eps : (q : ℝ) ^ ε ≤ 2 * u := by
        have hAε : A * ε ≤ 1 := by
          dsimp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith [le_max_left A 1, le_max_right A 1]
        exact ((Real.rpow_le_rpow hq_pos.le hq_le_2u (by positivity)).trans_eq
          (by rw [← Real.rpow_mul (by linarith)])).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) hAε).trans_eq (Real.rpow_one _))
      have h2cz_le : Real.log ((q : ℝ) * (|s.im| + 4)) + 2 ≤ 2 * u := by
        nlinarith only [hlg_le, hc_z_pos, hc_z_le20, hsq_u, hu4']
      refine ⟨hne, hbd.trans ?_⟩; rw [Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (max_le h2cz_le hq_eps) hC₀_pos.le).trans_eq (by ring)
    have hF_diff : DifferentiableOn ℂ (fun s ↦ (χ.LFunction s)⁻¹) rect := fun s hs ↦
      ((DirichletCharacter.differentiable_LFunction hχ s).inv
        (hrect_zf s hs).1).differentiableWithinAt
    have hF_eq : ∀ t : ℝ, LSeries f ((c : ℂ) + t * I) = (χ.LFunction ((c : ℂ) + t * I))⁻¹ :=
      fun t ↦ LSeries_moebius_twist_eq χ (by simpa [c] using hc1)
    have hK_u : u ^ ((1 : ℝ) + 1) * Real.exp (-(c_z / 2) * Real.sqrt u) ≤ K_abs := by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, u] using hK y hy3
    have hres := perron_rect_exp_bound (deg := 1) (M₀ := 2 * C₀) hx hsmall hc_z_pos hc_z_le20
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) zero_le_one (by positivity)
      hK_abs_pos hC_p_pos f hf1 hperron hlog1T_le hK_u (fun s ↦ (χ.LFunction s)⁻¹) hF_diff
      (fun s hs ↦ (hrect_zf s hs).2) hF_eq
    exact hres.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C_big C_small) (by linarith)) (Real.exp_pos _).le)

/-! ### Section 4: Coprime and Arithmetic-Progression Siegel–Walfisz Bounds -/

private lemma norm_inv_one_sub_prime_cpow_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖(1 - (p : ℂ) ^ (-s))⁻¹‖ ≤ (if p < 5 then 4 else (p : ℝ) ^ (1 / 2 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  have hpow_le : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have htri : 1 - (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s)); rw [norm_one, hnorm_p] at h; linarith
  by_cases hp5 : p < 5
  · simp only [hp5, ↓reduceIte]
    have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (by positivity) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul zero_le_two]; norm_num)
    have h2pow : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg zero_le_two]; exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
    have hppow := Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
    rw [norm_inv]; exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (by linarith)).trans_eq
      (by norm_num)
  · simp only [hp5, ↓reduceIte]
    have hp_ge5 : (5 : ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
    have h2 : (2 : ℝ) ≤ (5 : ℝ) ^ (3 / 4 : ℝ) := le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (by positivity) (by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]; norm_num)
    have h5pow : (5 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by norm_num)]; exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
    have hppow :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge5 (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
    have hinv_le2 : ‖(1 - (p : ℂ) ^ (-s))⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq
        (by norm_num)
    exact hinv_le2.trans (le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
      (by rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by positivity)]
          norm_num; linarith))

private lemma prod_rpow_half_le_nat {S : Finset ℕ} :
    ∏ p ∈ S, (p : ℝ) ^ (1 / 2 : ℝ) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ih, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma prod_norm_inv_one_sub_prime_cpow_le (q : ℕ) [NeZero q] {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖(∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)))⁻¹‖ ≤ 16 * (q : ℝ) ^ (1 / 2 : ℝ) := by
  rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (· < 5)]
  have hterm : ∀ p ∈ q.primeFactors,
      ‖1 - (p : ℂ) ^ (-s)‖⁻¹ ≤ if p < 5 then 4 else (p : ℝ) ^ (1 / 2 : ℝ) := fun p hp ↦ by
    rw [← norm_inv]; exact norm_inv_one_sub_prime_cpow_le (Nat.prime_of_mem_primeFactors hp) hs
  have h1 : ∏ p ∈ q.primeFactors.filter (· < 5), ‖1 - (p : ℂ) ^ (-s)‖⁻¹ ≤ 16 := by
    have hsub : q.primeFactors.filter (· < 5) ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp5 : p < 5 := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by have := hp_pr.two_le; omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp_pr (by decide)
    exact ((Finset.prod_le_prod₀ (g := fun _ : ℕ ↦ (4 : ℝ)) (fun _ _ ↦ by positivity)
      fun p hp ↦ (hterm p (Finset.mem_filter.mp hp).1).trans_eq
        (by simp [(Finset.mem_filter.mp hp).2])).trans_eq
      (by rw [Finset.prod_const])).trans ((pow_le_pow_right₀ (by norm_num)
        ((Finset.card_le_card hsub).trans (by decide : ({2, 3} : Finset ℕ).card ≤ 2))).trans_eq
        (by norm_num))
  have h2 : ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < 5), ‖1 - (p : ℂ) ^ (-s)‖⁻¹ ≤
      (q : ℝ) ^ (1 / 2 : ℝ) := by
    refine (Finset.prod_le_prod₀ (g := fun p : ℕ ↦ (p : ℝ) ^ (1 / 2 : ℝ))
      (fun _ _ ↦ by positivity) fun p hp ↦ (hterm p (Finset.mem_filter.mp hp).1).trans_eq
        (by simp [(Finset.mem_filter.mp hp).2])).trans ?_
    exact (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun _ _ ↦ by positivity) fun p hp _ ↦ Real.one_le_rpow (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) (by norm_num)).trans
      (prod_rpow_half_le_nat ▸ Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))
        (by norm_num))
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Uniform exponential-saving bound for the coprime Möbius summatory function
$\sum_{1 \le n \le x,\, \gcd(n, q) = 1} \mu(n)$ for `q ≤ (log x) ^ A`. -/
theorem exists_moebiusCoprime_exp_bound (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n q then (moebius n : ℝ) else 0| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hζ_inv⟩ := exists_inv_riemannZeta_zeroFree_bound
  obtain ⟨C_p, hC_p, hperron⟩ := exists_perron_bounded_error_log
  let c_z : ℝ := min (c₀ / 4) (1 / 20)
  have hc_z_pos : 0 < c_z := lt_min (by positivity) (by norm_num)
  have hc_z_le20 : c_z ≤ 1 / 20 := min_le_right _ _; have hc_z_c₀ : c_z ≤ c₀ / 4 := min_le_left _ _
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c_z) ^ 2 + 1)) (2 * ((4 / c_z) ^ 2 + 1)))
  let M₀ : ℝ := 16 * C₀ * (2 : ℝ) ^ (A / 2 + 1)
  obtain ⟨K_abs, hK_abs, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (c_z / 2) (A / 2 + 2)
      (by positivity)
  let C_big := 2 * (C_p + 10 * M₀) * K_abs; let C_small := Real.exp (c_z / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, c_z / 4, by positivity, by positivity, fun x hx q _ hq_le ↦ ?_⟩
  by_cases hsmall : Real.log x ≤ u₀
  · exact (exp_bound_of_le_u0 (by positivity) (by linarith)
      (abs_sum_Icc_ite_moebius_le (fun n ↦ Nat.Coprime n q) (by linarith)) hsmall).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_big C_small)
        (by linarith)) (Real.exp_pos _).le)
  · push Not at hsmall
    obtain ⟨hy3, _, _, hu4, hlogx_le_2u, _, hsqrt_le, _, hr4, hT2⟩ :=
      perron_log_y_setup hx hsmall hc_z_pos hc_z_le20 (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
    let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2; let u : ℝ := Real.log y
    let r : ℝ := c_z / Real.sqrt u; let T : ℝ := Real.exp (c_z * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hu4' : 4 ≤ u := hu4; have hr4' : r ≤ 1 / 4 := hr4
    have hT2' : 2 ≤ T := hT2; have hsq_u : Real.sqrt u ≤ u := hsqrt_le
    have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
    have hc2 : c ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one (by linarith : 0 < u)).mpr (by linarith)
      dsimp only [c]; linarith
    have hlogT4 : Real.log (T + 4) + 2 ≤ 2 * c_z * Real.sqrt u := by
      have hu₀_4 : 2 * ((4 / c_z) ^ 2 + 1) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
      have hsq : 4 / c_z ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / c_z)]
        exact Real.sqrt_le_sqrt (by linarith only [hlogx_le_2u, hsmall, hu₀_4])
      have hlog4 : 4 ≤ c_z * Real.sqrt u := by rwa [div_le_iff₀ hc_z_pos, mul_comm] at hsq
      have h1 := Real.log_le_log (by linarith : 0 < T + 4) (by linarith only [hT2'] : T + 4 ≤ 3 * T)
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith [log_three_le_two]
    have hlog1T_le : Real.log (1 + T) ≤ u := by
      have h1 := Real.log_le_log (by linarith : 0 < 1 + T) (by linarith : 1 + T ≤ T + 4)
      nlinarith only [h1, hlogT4, hc_z_pos, hc_z_le20, hsq_u, hu4']
    have hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A := hq_le.trans
      (Real.rpow_le_rpow (by linarith [Real.log_pos (by linarith : 1 < x)]) hlogx_le_2u hA.le)
    let f : ℕ → ℂ := fun n ↦ if Nat.Coprime n q then (moebius n : ℂ) else 0
    have hf_eq : ∀ n : ℕ, f n = (moebius n : ℂ) * (1 : DirichletCharacter ℂ q) n := fun n ↦ by
      dsimp only [f]; split_ifs with hcop
      · simp [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
      · simp [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hcop)]
    have hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ by
      dsimp only [f]; split_ifs
      · rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := n)
      · simp
    let P_q : ℂ → ℂ := fun s ↦ ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let F : ℂ → ℂ := fun s ↦ (P_q s)⁻¹ * ((s - 1) * (riemannZeta₁ s)⁻¹)
    let rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
    have hr_nn : 0 ≤ r := div_nonneg hc_z_pos.le (Real.sqrt_nonneg _)
    have hrect_zf : ∀ s ∈ rect, riemannZeta₁ s ≠ 0 ∧
        (∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0) ∧
        ‖F s‖ ≤ M₀ * u ^ (A / 2 + 1) := fun s hs ↦ by
      have hsre : s.re ∈ Set.Icc (1 - r) c := by
        have h1 := hs.1; rwa [Set.uIcc_of_le (by linarith : 1 - r ≤ c)] at h1
      have hsim : |s.im| ≤ T := by
        have h2 := hs.2; rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2; exact abs_le.mpr h2
      have hlg_le : Real.log (|s.im| + 4) + 2 ≤ 2 * c_z * Real.sqrt u := by
        linarith [Real.log_le_log (by linarith [abs_nonneg s.im])
          (by linarith : |s.im| + 4 ≤ T + 4)]
      have hr_le : r ≤ c₀ / (Real.log (|s.im| + 4) + 2) :=
        c_z_div_sqrt_le_c0_div_log hc_z_pos hc₀ hc_z_le20 hc_z_c₀ (by linarith)
          (by linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 4)])
          hlg_le
      obtain ⟨hne, hbd⟩ := hζ_inv s ((sub_le_sub_left hr_le 1).trans hsre.1) (hsre.2.trans hc2)
      have hs34 : 3 / 4 ≤ s.re := by linarith only [hsre.1, hr4']
      have hfac_ne : ∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hp_pr.pos, neg_re]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_pr.one_lt) (by linarith)
        exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hq_half : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * u) ^ (A / 2) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le_2u (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul (by linarith)]; congr 1; ring)
      have hlg_2u : Real.log (|s.im| + 4) + 2 ≤ 2 * u := by
        nlinarith only [hlg_le, hc_z_pos, hc_z_le20, hsq_u, hu4']
      have hpow_comb : (2 * u) ^ (A / 2) * (2 * u) = (2 * u) ^ (A / 2 + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      have hmul_rhs : 16 * (2 * u) ^ (A / 2) * (C₀ * (2 * u)) = M₀ * u ^ (A / 2 + 1) := by
        rw [show 16 * (2 * u) ^ (A / 2) * (C₀ * (2 * u)) =
          16 * C₀ * ((2 * u) ^ (A / 2) * (2 * u)) by ring,
          hpow_comb, Real.mul_rpow zero_le_two (by linarith)]
        dsimp only [M₀]; ring
      refine ⟨hne, hfac_ne, (norm_mul _ _).trans_le ((mul_le_mul
        ((prod_norm_inv_one_sub_prime_cpow_le q hs34).trans
          (mul_le_mul_of_nonneg_left hq_half (by norm_num)))
        (hbd.trans (mul_le_mul_of_nonneg_left hlg_2u hC₀.le)) (norm_nonneg _)
        (by positivity)).trans_eq hmul_rhs)⟩
    have hF_diff : DifferentiableOn ℂ F rect := fun s hs ↦ by
      obtain ⟨hne1, hfac_ne, _⟩ := hrect_zf s hs
      have hP_diff : DifferentiableAt ℂ P_q s :=
        (Finset.analyticAt_fun_prod q.primeFactors fun p hp ↦ (Differentiable.analyticAt
          (f := fun w : ℂ ↦ (1 : ℂ) - (p : ℂ) ^ (-w)) fun w ↦ (differentiableAt_const (1 : ℂ)).sub
            ((differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr
              (Nat.prime_of_mem_primeFactors hp).ne_zero)))) s).differentiableAt
      exact ((hP_diff.inv (Finset.prod_ne_zero_iff.mpr hfac_ne)).mul
        ((differentiableAt_id.sub_const 1).mul
          (differentiable_riemannZeta₁.differentiableAt.inv hne1))).differentiableWithinAt
    have hF_eq : ∀ t : ℝ, LSeries f ((c : ℂ) + t * I) = F ((c : ℂ) + t * I) := fun t ↦ by
      let s : ℂ := (c : ℂ) + t * I
      have hs_gt1 : 1 < s.re := by simpa [s] using hc1
      have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs_gt1
      rw [LSeries_congr (fun {n} _ ↦ hf_eq n) s, LSeries_moebius_twist_eq 1 hs_gt1]
      change (DirichletCharacter.LFunctionTrivChar q s)⁻¹ = F ((c : ℂ) + t * I)
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs_ne1, mul_inv,
        inv_riemannZeta_eq_sub_mul_of_ne_one hs_ne1]
    have hK_u : u ^ ((A / 2 + 1) + 1) * Real.exp (-(c_z / 2) * Real.sqrt u) ≤ K_abs := by
      simpa only [show A / 2 + 1 + 1 = A / 2 + 2 by ring, u] using hK y hy3
    have hM_eq : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n q then (moebius n : ℝ) else 0| =
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ := by
      rw [(show ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n = ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          if Nat.Coprime n q then (moebius n : ℝ) else 0 : ℝ) : ℂ) by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
          dsimp only [f]; split_ifs <;> simp), Complex.norm_real, Real.norm_eq_abs]
    rw [hM_eq]
    exact (perron_rect_exp_bound (deg := A / 2 + 1) (M₀ := M₀) hx hsmall hc_z_pos hc_z_le20
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
      (by positivity) hK_abs hC_p f hf1 hperron hlog1T_le hK_u F hF_diff
      (fun s hs ↦ (hrect_zf s hs).2.2) hF_eq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_big C_small) (by linarith)) (Real.exp_pos _).le)

private lemma exists_moebius_ap_exp_bound_coprime (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ℕ), Nat.Coprime a q →
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨C₁, c₁, hC₁, hc₁, hcop_bd⟩ := exists_moebiusCoprime_exp_bound A hA
  obtain ⟨C₂, c₂, hC₂, hc₂, htw_bd⟩ := exists_moebiusTwistSum_exp_bound A hA
  let c : ℝ := min c₁ c₂; have hc_pos : 0 < c := lt_min hc₁ hc₂
  refine ⟨C₁ + C₂, c, by positivity, hc_pos, fun x hx q _ hq_le a ha_cop ↦ ?_⟩
  let a₀ : ZMod q := (a : ZMod q)
  have ha_unit : IsUnit a₀ := (ZMod.isUnit_iff_coprime a q).mpr ha_cop
  have ha_inv_unit : IsUnit a₀⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨a₀, (ZMod.inv_mul_eq_one_of_isUnit ha_unit a₀).mpr rfl⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsum_ap_c : (q.totient : ℂ) *
      ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ) : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ a₀⁻¹ * moebiusTwistSum q χ x := by
    rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
    have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (q.totient : ℂ) * ((if n % q = a % q then (moebius n : ℝ) else 0 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) *
          (∑ χ : DirichletCharacter ℂ q, χ a₀⁻¹ * χ (n : ZMod q)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
      have heq_mod : (a₀ = (n : ZMod q)) ↔ n % q = a % q :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff' n a q)
      by_cases hmod : n % q = a % q
      · simp [heq_mod.mpr hmod, hmod, mul_comm]
      · have : a₀ ≠ (n : ZMod q) := fun h ↦ hmod (heq_mod.mp h); simp [this, hmod]
    rw [hlhs]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [moebiusTwistSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (· ≠ 1)
  have hsplit : ∑ χ : DirichletCharacter ℂ q, χ a₀⁻¹ * moebiusTwistSum q χ x =
      moebiusTwistSum q 1 x + ∑ χ ∈ nonprinc, χ a₀⁻¹ * moebiusTwistSum q χ x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply ha_inv_unit, one_mul]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext χ; simp [nonprinc]
  have hone_eq : moebiusTwistSum q 1 x =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n q then (moebius n : ℝ) else 0 : ℝ) : ℂ) := by
    rw [moebiusTwistSum_def, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]; split_ifs with hcop
    · simp [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      simp [MulChar.map_nonunit _ hnu]
  have hcard_le : (nonprinc.card : ℝ) ≤ q.totient := by
    exact_mod_cast (Finset.card_le_univ nonprinc).trans_eq (by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity])
  have hexp1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₁ := min_le_left _ _; nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hexp2 : Real.exp (-c₂ * Real.sqrt (Real.log x)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₂ := min_le_right _ _; nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hnorm_eq := congrArg norm hsum_ap_c
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, hsplit, hone_eq]
    at hnorm_eq
  have htri : (q.totient : ℝ) *
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n q then (moebius n : ℝ) else 0| +
        ∑ χ ∈ nonprinc, ‖moebiusTwistSum q χ x‖ := by
    rw [hnorm_eq]; refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real,
      Real.norm_eq_abs]) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a₀⁻¹))))
  have h1tot : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hcop_x := ((hcop_bd x hx q hq_le).trans (mul_le_mul_of_nonneg_left hexp1
    (by positivity))).trans (le_mul_of_one_le_left (by positivity) h1tot)
  have htw_x := ((Finset.sum_le_sum fun χ hχ ↦ (htw_bd x hx q hq_le χ
    (Finset.mem_filter.mp hχ).2).trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans
    (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  exact le_of_mul_le_mul_left (by linarith : (q.totient : ℝ) *
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
      (q.totient : ℝ) * ((C₁ + C₂) * x * Real.exp (-c * Real.sqrt (Real.log x)))) htot_pos

private lemma moebius_mul_of_squarefree_left {d m : ℕ} (hd : Squarefree d) :
    moebius (d * m) = if Nat.Coprime m d then moebius d * moebius m else 0 := by
  split_ifs with hcop
  · exact isMultiplicative_moebius.map_mul_of_coprime hcop.symm
  · apply moebius_eq_zero_of_not_squarefree; intro hsq
    have hgt1 : 1 < Nat.gcd m d := by
      have hne0 : Nat.gcd m d ≠ 0 :=
        fun h0 ↦ not_squarefree_zero ((Nat.gcd_eq_zero_iff.mp h0).2 ▸ hd)
      have hne1 : Nat.gcd m d ≠ 1 := fun h1 ↦ hcop h1; omega
    exact (Nat.minFac_prime hgt1.ne').not_isUnit (hsq _ (mul_dvd_mul
      ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m d))
      ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m d))))

private lemma abs_sum_ap_le_mul_gcd {x : ℝ} (hx : 0 ≤ x) {q a : ℕ} [NeZero q]
    (C c : ℝ) (hC : 0 < C)
    (hcop : ∀ b : ℕ, Nat.Coprime b q →
      |∑ m ∈ (Finset.Icc 1 ⌊x / (Nat.gcd a q : ℝ)⌋₊).filter (fun m ↦ m % q = b % q),
        (moebius m : ℝ)| ≤ C * (x / (Nat.gcd a q : ℝ)) *
          Real.exp (-c * Real.sqrt (Real.log (x / (Nat.gcd a q : ℝ))))) :
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log (x / (Nat.gcd a q : ℝ)))) := by
  classical
  let d : ℕ := Nat.gcd a q; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (NeZero.pos q)
  have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hda : d ∣ a := Nat.gcd_dvd_left a q; have hdq : d ∣ q := Nat.gcd_dvd_right a q
  let q' : ℕ := q / d; let a' : ℕ := a / d
  have hq'_mul : d * q' = q := Nat.mul_div_cancel' hdq
  have ha'_mul : d * a' = a := Nat.mul_div_cancel' hda
  have ha'q'_cop : Nat.Coprime a' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hd_dvd : ∀ n : ℕ, n % q = a % q → d ∣ n := fun n hmod ↦ by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd n hdq, hmod, Nat.mod_mod_of_dvd a hdq,
      ← Nat.dvd_iff_mod_eq_zero]; exact hda
  have hsum_red : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ) =
      ∑ m ∈ (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter (fun m ↦ m % q' = a' % q'),
        (moebius (d * m) : ℝ) := by
    symm; refine Finset.sum_nbij' (fun m ↦ d * m) (fun n ↦ n / d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmI, hmod⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1, Nat.le_floor ?_⟩,
        by rw [← hq'_mul, ← ha'_mul, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]⟩
      rw [Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ hd_pos_r).mp ((Nat.cast_le.mpr hmfl).trans (Nat.floor_le (by positivity)))
    · intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hmod⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnfl⟩
      have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' (hd_dvd n hmod)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, ?_⟩
      · by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; rw [h0, mul_zero] at hmul_eq; omega
      · rw [le_div_iff₀ hd_pos_r, mul_comm, ← Nat.cast_mul, hmul_eq]
        exact (Nat.cast_le.mpr hnfl).trans (Nat.floor_le hx)
      · apply Nat.mul_left_cancel hd_pos
        rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, hmul_eq, hq'_mul, ha'_mul, hmod]
    · intro m _; exact Nat.mul_div_cancel_left m hd_pos
    · intro n hn; exact Nat.mul_div_cancel' (hd_dvd n (Finset.mem_filter.mp hn).2)
  rw [hsum_red]
  by_cases hsq : Squarefree d
  · have hsum_sf : ∑ m ∈ (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter (fun m ↦ m % q' = a' % q'),
          (moebius (d * m) : ℝ) =
        (moebius d : ℝ) * ∑ m ∈ (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter
          (fun m ↦ m % q' = a' % q' ∧ Nat.Coprime m d), (moebius m : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [moebius_mul_of_squarefree_left hsq]
      by_cases h1 : m % q' = a' % q' <;> by_cases h2 : Nat.Coprime m d <;> simp [h1, h2]
    let S := (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter (fun m ↦ m % q' = a' % q' ∧ Nat.Coprime m d)
    let B := (Finset.range q).filter (fun b ↦ b % q' = a' % q' ∧ Nat.Coprime b d)
    have hq'_dvd_q : q' ∣ q := ⟨d, by rw [mul_comm, hq'_mul]⟩
    have hgcd_mod : ∀ m : ℕ, Nat.Coprime (m % q) d ↔ Nat.Coprime m d := fun m ↦ by
      simp only [Nat.coprime_iff_gcd_eq_one]
      rw [Nat.gcd_comm (m % q) d, Nat.gcd_rec d (m % q), Nat.mod_mod_of_dvd m hdq,
        ← Nat.gcd_rec d m, Nat.gcd_comm d m]
    have hS_eq : S = B.biUnion (fun b ↦ (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter
        (fun m ↦ m % q = b % q)) := by
      ext m; simp only [S, B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hmI, hm_q', hm_d⟩ ↦ ⟨m % q, ⟨Nat.mod_lt m (NeZero.pos q),
        by rw [Nat.mod_mod_of_dvd m hq'_dvd_q, hm_q'], (hgcd_mod m).mpr hm_d⟩,
        hmI, (Nat.mod_mod m q).symm⟩, fun ⟨b, ⟨hbq, hb_q', hb_d⟩, hmI, hm_b⟩ ↦ by
        rw [Nat.mod_eq_of_lt hbq] at hm_b
        exact ⟨hmI, by rw [← Nat.mod_mod_of_dvd m hq'_dvd_q, hm_b, hb_q'],
          (hgcd_mod m).mp (hm_b ▸ hb_d)⟩⟩
    have hdisj : Set.PairwiseDisjoint (B : Set ℕ)
        (fun b ↦ (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter (fun m ↦ m % q = b % q)) := by
      intro b₁ hb₁ b₂ hb₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have h1 := (Finset.mem_filter.mp hm₁).2; have h2 := (Finset.mem_filter.mp hm₂).2
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1)] at h1
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1)] at h2
      exact hne (h1.symm.trans h2)
    have hB_card : B.card ≤ d := by
      refine (Finset.card_le_card_of_injOn (t := Finset.range d) (· / q') (fun b hb ↦ ?_)
        (fun b₁ hb₁ b₂ hb₂ hdiv ↦ ?_)).trans_eq (Finset.card_range d)
      · rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul (Nat.div_pos
          (Nat.le_of_dvd (NeZero.pos q) hdq) hd_pos)]
        change b < d * q'; rw [hq'_mul]; exact Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      · have h1 := (Finset.mem_filter.mp hb₁).2.1; have h2 := (Finset.mem_filter.mp hb₂).2.1
        dsimp only at hdiv; rw [← Nat.div_add_mod b₁ q', ← Nat.div_add_mod b₂ q', hdiv, h1, h2]
    have hB_cop : ∀ b ∈ B, Nat.Coprime b q := fun b hb ↦ by
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb_q', hb_d⟩
      rw [← hq'_mul]; refine hb_d.mul_right ?_
      simp only [Nat.coprime_iff_gcd_eq_one]
      rw [Nat.gcd_comm b q', Nat.gcd_rec q' b, hb_q', ← Nat.gcd_rec q' a', Nat.gcd_comm q' a']
      exact ha'q'_cop
    rw [hsum_sf]; change |(moebius d : ℝ) * ∑ m ∈ S, (moebius m : ℝ)| ≤ _
    rw [hS_eq, Finset.sum_biUnion hdisj, abs_mul]
    have hμd : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    have hB_le : (B.card : ℝ) ≤ d := Nat.cast_le.mpr hB_card
    exact ((mul_le_mul hμd (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one).trans
      ((one_mul _).trans_le (((Finset.sum_le_sum fun b hb ↦ hcop b (hB_cop b hb)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans
        (mul_le_mul_of_nonneg_right hB_le (by positivity))))).trans_eq
      (by dsimp only [d] at hd_pos_r ⊢; field_simp)
  · have hzero : ∑ m ∈ (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter (fun m ↦ m % q' = a' % q'),
        (moebius (d * m) : ℝ) = 0 := Finset.sum_eq_zero fun m _ ↦ by
      simp [moebius_eq_zero_of_not_squarefree fun h ↦ hsq (h.squarefree_of_dvd (dvd_mul_right d m))]
    rw [hzero, abs_zero]; positivity

/-- Uniform exponential-saving Siegel–Walfisz bound for the Möbius function in arbitrary
arithmetic progressions: for every `A > 0`, there exist `C, c > 0` such that for all `x ≥ 3`,
`1 ≤ q ≤ (log x) ^ A`, and all `a : ℕ`,
`|∑_{1 ≤ n ≤ x, n % q = a % q} μ(n)| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))`. -/
theorem exists_moebius_ap_exp_bound (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ℕ),
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hcop⟩ := exists_moebius_ap_exp_bound_coprime (A + 1) (by positivity)
  let k : ℕ := Nat.ceil A + 1
  let u₀ : ℝ := max 8 (max (2 * Real.log (3 * (2 : ℝ) ^ k * (k.factorial : ℝ) + 1))
    (max (16 * A ^ 2 + 1) ((2 : ℝ) ^ (A + 1))))
  let c : ℝ := c₁ / 2; have hc_pos : 0 < c := by positivity
  refine ⟨max C₁ (Real.exp (c * Real.sqrt u₀)), c, by positivity, hc_pos, fun x hx q _ hq_le a ↦ ?_⟩
  by_cases hsmall : Real.log x ≤ u₀
  · have htriv : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
        x := by rw [Finset.sum_filter]; exact abs_sum_Icc_ite_moebius_le _ (by linarith)
    exact (exp_bound_of_le_u0 hc_pos (by linarith) htriv hsmall).trans
      (by gcongr; exact le_max_right _ _)
  · push Not at hsmall
    let d : ℕ := Nat.gcd a q; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (NeZero.pos q)
    have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hd_le_q : (d : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right a q)
    let u : ℝ := Real.log x; have hu_ge8 : 8 ≤ u := (le_max_left _ _).trans hsmall.le
    have h3uA : 3 * u ^ A ≤ x := by
      have huA_le : u ^ A ≤ u ^ k := (Real.rpow_natCast u k) ▸ Real.rpow_le_rpow_of_exponent_le
        (by linarith) (by dsimp only [k]; push_cast; linarith [Nat.le_ceil A])
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have huk : u ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (u / 2) := by
        have h1 := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (u / 2) (by linarith) k)
        rw [div_pow, div_le_iff₀ (by positivity)] at h1; linarith
      have h2exp : 3 * (2 : ℝ) ^ k * (k.factorial : ℝ) ≤ Real.exp (u / 2) := by
        have hu_exp : 2 * Real.log (3 * (2 : ℝ) ^ k * (k.factorial : ℝ) + 1) ≤ u :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hsmall.le
        have h1 : 3 * (2 : ℝ) ^ k * (k.factorial : ℝ) + 1 ≤ Real.exp (u / 2) :=
          (Real.exp_log (by positivity : (0 : ℝ) <
            3 * (2 : ℝ) ^ k * (k.factorial : ℝ) + 1)) ▸ Real.exp_le_exp.mpr (by linarith)
        linarith
      exact ((mul_le_mul_of_nonneg_left huA_le zero_le_three).trans
        ((mul_le_mul_of_nonneg_left huk zero_le_three).trans
          (by nlinarith [Real.exp_pos (u / 2)] :
            3 * ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (u / 2)) ≤
              Real.exp (u / 2) * Real.exp (u / 2)))).trans_eq
        (by rw [← Real.exp_add, show u / 2 + u / 2 = u by ring, Real.exp_log (by linarith)])
    have hxd3 : 3 ≤ x / (d : ℝ) := by rw [le_div_iff₀ hd_pos_r]; nlinarith [hd_le_q, hq_le]
    have hlogd_le : Real.log (d : ℝ) ≤ u / 2 := by
      have h1 : Real.log (d : ℝ) ≤ A * Real.log u :=
        (Real.log_le_log hd_pos_r (hd_le_q.trans hq_le)).trans_eq (Real.log_rpow (by linarith) A)
      have hlog_u : Real.log u ≤ 2 * Real.sqrt u := by
        have h0 := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log u)
        rw [mul_comm, ← Real.rpow_def_of_pos (by linarith), ← Real.sqrt_eq_rpow] at h0; linarith
      have hsq_u : 4 * A ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * A)]; apply Real.sqrt_le_sqrt
        have : 16 * A ^ 2 + 1 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _) |>.trans hsmall.le
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right hsq_u (Real.sqrt_nonneg u)
      rw [Real.mul_self_sqrt (by linarith)] at h3; nlinarith
    have hlog_xd : u / 2 ≤ Real.log (x / (d : ℝ)) := by
      rw [Real.log_div (by linarith) hd_pos_r.ne']; change u - Real.log (d : ℝ) ≥ u / 2; linarith
    have hq_xd : (q : ℝ) ≤ (Real.log (x / (d : ℝ))) ^ (A + 1) := by
      have h2A : (2 : ℝ) ^ A ≤ Real.log (x / (d : ℝ)) := by
        have h1 : (2 : ℝ) ^ (A + 1) ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _) |>.trans hsmall.le
        rw [Real.rpow_add zero_lt_two, Real.rpow_one] at h1; linarith
      have hlog_mul : Real.log (x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ A =
          (Real.log (x / (d : ℝ))) ^ (A + 1) := by
        nth_rw 1 [← Real.rpow_one (Real.log (x / (d : ℝ)))]
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      exact (hq_le.trans (Real.rpow_le_rpow (by linarith)
        (by linarith : Real.log x ≤ 2 * Real.log (x / (d : ℝ))) hA.le)).trans
        ((Real.mul_rpow zero_le_two (by linarith)).trans_le ((mul_le_mul_of_nonneg_right h2A
          (Real.rpow_nonneg (by linarith) _)).trans_eq hlog_mul))
    have hsqrt_rel : Real.sqrt u / 2 ≤ Real.sqrt (Real.log (x / (d : ℝ))) := by
      have h2 := Real.sqrt_le_sqrt (by linarith : u / 4 ≤ Real.log (x / (d : ℝ)))
      rwa [Real.sqrt_div (by linarith),
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] : Real.sqrt 4 = 2)]
        at h2
    have hbd := abs_sum_ap_le_mul_gcd (by linarith : 0 ≤ x) (a := a) C₁ c₁ hC₁
      fun b hb_cop ↦ hcop (x / (d : ℝ)) hxd3 q hq_xd b hb_cop
    have hexp_le : Real.exp (-c₁ * Real.sqrt (Real.log (x / (d : ℝ)))) ≤
        Real.exp (-c * Real.sqrt u) := Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith)
    exact (hbd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans
      (by gcongr; exact le_max_left _ _)

/-- Polylogarithmic Siegel–Walfisz bound for the Möbius function in arithmetic progressions:
for every `A > 0` and `B : ℝ`, there exists `C > 0` such that for all `x ≥ 3`,
`1 ≤ q ≤ (log x) ^ A`, and all `a : ℕ`,
`|∑_{1 ≤ n ≤ x, n % q = a % q} μ(n)| ≤ C * x / (Real.log x) ^ B`. -/
theorem exists_moebius_ap_poly_bound (A B : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ℕ),
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℝ)| ≤
          C * x / (Real.log x) ^ B := by
  obtain ⟨C₀, c, hC₀, hc, hexp⟩ := exists_moebius_ap_exp_bound A hA
  obtain ⟨K, hK, hK_bd⟩ := MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c B hc
  refine ⟨C₀ * K, mul_pos hC₀ hK, fun x hx q _ hq_le a ↦ ((hexp x hx q hq_le a).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' (Real.rpow_pos_of_pos (Real.log_pos (by linarith))
      B)).mpr (hK_bd x hx)) (by positivity))).trans_eq (by ring)⟩

/-- Polylogarithmic Siegel–Walfisz bound for the coprime Möbius summatory function:
for every `A > 0` and `B : ℝ`, there exists `C > 0` such that for all `x ≥ 3` and
`1 ≤ q ≤ (log x) ^ A`,
`|∑_{1 ≤ n ≤ x, gcd(n, q) = 1} μ(n)| ≤ C * x / (Real.log x) ^ B`. -/
theorem exists_moebius_coprime_poly_bound (A B : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime n q then (moebius n : ℝ) else 0| ≤
          C * x / (Real.log x) ^ B := by
  obtain ⟨C₀, c, hC₀, hc, hexp⟩ := exists_moebiusCoprime_exp_bound A hA
  obtain ⟨K, hK, hK_bd⟩ := MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c B hc
  refine ⟨C₀ * K, mul_pos hC₀ hK, fun x hx q _ hq_le ↦ ((hexp x hx q hq_le).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' (Real.rpow_pos_of_pos (Real.log_pos (by linarith))
      B)).mpr (hK_bd x hx)) (by positivity))).trans_eq (by ring)⟩

private lemma abel_sum_Icc (a w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * w n =
      (∑ n ∈ Finset.Icc 1 N, a n) * w N +
        ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  cases N with | zero => simp | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1))]; ring

private lemma rpow_neg_sub_succ_bounds {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) :
    0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-σ))
    (fun x ↦ -σ * x ^ (-σ - 1)) (by linarith : (n : ℝ) < (n : ℝ) + 1)
    (fun x hx ↦
      (Real.continuousAt_rpow_const x (-σ) (Or.inl (by linarith [hx.1]))).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsub_eq : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * c ^ (-(σ + 1)) := by
    rw [show (n : ℝ) + 1 - n = 1 by ring, div_one] at hslope
    rw [show -(σ + 1) = -σ - 1 by ring]; push_cast; linarith
  rw [hsub_eq]; refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg hc_pos.le _), ?_⟩
  have hpow_ge : (n : ℝ) ^ 2 ≤ c ^ (σ + 1) := by
    simpa [Real.rpow_two] using (Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith : (2 : ℝ) ≤ σ + 1)).trans (Real.rpow_le_rpow hn_pos.le hc.1.le (by linarith))
  exact (mul_le_mul hσ2 ((Real.rpow_neg hc_pos.le (σ + 1)).symm ▸ (one_div (c ^ (σ + 1))).symm ▸
    one_div_le_one_div_of_le (by positivity) hpow_ge) (Real.rpow_nonneg hc_pos.le _)
    zero_le_two).trans_eq (by ring)

private lemma tendsto_inv_LFunctionTrivChar_re_nhdsGT_one (q : ℕ) [NeZero q] :
    Tendsto (fun σ : ℝ ↦ ((DirichletCharacter.LFunctionTrivChar q (σ : ℂ))⁻¹).re)
      (𝓝[>] 1) (𝓝 0) := by
  have hL_res_ne : (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr fun h ↦
      (Nat.prime_of_mem_primeFactors hp).ne_one
        ((Nat.cast_inj (R := ℂ)).mp (by simpa using congrArg Inv.inv h.symm))
  have hinv := (DirichletCharacter.LFunctionTrivChar_residue_one (N := q)).inv₀ hL_res_ne
  have hsub : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h0 : Continuous fun s : ℂ ↦ s - 1 := continuous_id.sub continuous_const
    exact (by simpa using h0.tendsto (1 : ℂ) :
      Tendsto (fun s : ℂ ↦ s - 1) (𝓝 1) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have heq : Tendsto (fun s : ℂ ↦ (DirichletCharacter.LFunctionTrivChar q s)⁻¹)
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hmul := hsub.mul hinv; simp only [zero_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : s ≠ 1)
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
  have hofReal : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ); simpa using hσ.ne')
  simpa only [Function.comp_def, Complex.zero_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp (heq.comp hofReal))

/-- Conditional convergence of the coprime reciprocal Möbius series:
$\lim_{N \to \infty} \sum_{1 \le n \le N,\, \gcd(n, q) = 1} \mu(n) / n = 0$ for every $q \ge 1$. -/
theorem tendsto_sum_Icc_moebius_coprime_div (q : ℕ) [NeZero q] :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime n q then (moebius n : ℝ) / (n : ℝ) else 0)
      Filter.atTop (𝓝 0) := by
  obtain ⟨C₂, hC₂, hM₂⟩ := exists_moebius_coprime_poly_bound 1 2 zero_lt_one
  let N₀ : ℕ := max 3 ⌈Real.exp (q : ℝ)⌉₊
  let a : ℕ → ℝ := fun n ↦ if Nat.Coprime n q then (moebius n : ℝ) else 0
  let M_q : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  let termAbel : ℝ → ℕ → ℝ := fun σ n ↦
    if 1 ≤ n then M_q n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) else 0
  let bound : ℕ → ℝ := fun n ↦
    if n < N₀ then 4 else 2 * C₂ / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
  have hsum_bound : Summable bound := by
    refine (summable_congr_atTop ?_).mpr (summable_one_div_mul_log_sq.mul_left (2 * C₂))
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    simp only [bound, show ¬n < N₀ by omega, ↓reduceIte]; ring
  have ha_le1 : ∀ n : ℕ, |a n| ≤ 1 := fun n ↦ by
    dsimp only [a]; split_ifs <;> [exact_mod_cast abs_moebius_le_one (n := n); simp]
  have hMq_triv : ∀ n : ℕ, |M_q n| ≤ n := fun n ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ ha_le1 k).trans_eq (by simp))
  have hMq_poly : ∀ n : ℕ, N₀ ≤ n → |M_q n| ≤ C₂ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := fun n hn ↦ by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast ((le_max_left 3 _).trans hn : 3 ≤ n)
    have hq_le : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) := by
      have h2 := Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_right 3 _).trans hn)))
      rw [Real.log_exp] at h2; rwa [Real.rpow_one]
    simpa only [M_q, a, Nat.floor_natCast, Real.rpow_two] using hM₂ (n : ℝ) hn3 q hq_le
  have hbd_unif : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, ‖termAbel σ n‖ ≤ bound n := fun σ hσ n ↦ by
    by_cases hn1 : 1 ≤ n
    · obtain ⟨hsub_nn, hsub_le⟩ := rpow_neg_sub_succ_bounds hn1 hσ.1 hσ.2
      simp only [termAbel, bound, hn1, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsub_nn]
      by_cases hn0 : n < N₀
      · simp only [hn0, ↓reduceIte]; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hmul_eq : (n : ℝ) * (2 / (n : ℝ) ^ 2) = 2 / (n : ℝ) := by field_simp
        exact ((mul_le_mul (hMq_triv n) hsub_le hsub_nn (Nat.cast_nonneg n)).trans_eq
          hmul_eq).trans (by
            rw [div_le_iff₀ hn_pos]; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])
      · simp only [hn0, ↓reduceIte]; have hn_ge : N₀ ≤ n := by omega
        have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast ((le_max_left 3 _).trans hn_ge : 3 ≤ n)
        have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hmul_eq : C₂ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (2 / (n : ℝ) ^ 2) =
            2 * C₂ / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by field_simp
        exact (mul_le_mul (hMq_poly n hn_ge) hsub_le hsub_nn (by positivity)).trans_eq hmul_eq
    · rw [not_le, Nat.lt_one_iff] at hn1; subst hn1; simp only [termAbel]; norm_num
      dsimp only [bound]; split_ifs <;> [norm_num; exact div_nonneg (by positivity) (by positivity)]
  have hsum_one := hsum_bound.of_norm_bounded (hbd_unif 1 ⟨le_rfl, one_le_two⟩)
  have h_id_gt1 : ∀ σ ∈ Set.Ioo (1 : ℝ) 2,
      ∑' n : ℕ, termAbel σ n = ((DirichletCharacter.LFunctionTrivChar q (σ : ℂ))⁻¹).re := by
    intro σ hσ; have hσ1 : 1 < σ := hσ.1; let f : ℕ → ℂ := fun n ↦ (a n : ℂ)
    have hsum_L : LSeriesSummable f (σ : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by
        dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs]; exact ha_le1 n)
        (by simpa using hσ1)
    have hL_eq : LSeries f (σ : ℂ) = (DirichletCharacter.LFunctionTrivChar q (σ : ℂ))⁻¹ := by
      rw [show LSeries f (σ : ℂ) = LSeries (fun n ↦ (moebius n : ℂ) *
          (1 : DirichletCharacter ℂ q) n) (σ : ℂ) from LSeries_congr (fun {n} _ ↦ by
        dsimp only [f, a]; split_ifs with hcop
        · simp [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
        · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
          simp [MulChar.map_nonunit _ hnu]) (σ : ℂ)]
      exact LSeries_moebius_twist_eq 1 (by simpa using hσ1)
    have htend_lhs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ) ^ (-σ))
        atTop (𝓝 ((DirichletCharacter.LFunctionTrivChar q (σ : ℂ))⁻¹).re) := by
      have hhas := hsum_L.LSeriesHasSum; rw [hL_eq] at hhas
      refine ((Complex.continuous_re.continuousAt.tendsto.comp hhas.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
      have hsum_range : ∑ n ∈ Finset.range (N + 1), LSeries.term f (σ : ℂ) n =
          ∑ n ∈ Finset.Icc 1 N, ((a n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
          LSeries.term_zero, zero_add, show Nat.succ N = N + 1 from rfl,
          Finset.Ico_add_one_right_eq_Icc]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, Complex.ofReal_mul]; congr 1
        rw [Real.rpow_neg hn_pos.le, Complex.ofReal_inv, Complex.ofReal_cpow hn_pos.le,
          Complex.ofReal_natCast]
      have hre := congrArg Complex.re hsum_range; rw [Complex.re_sum] at hre
      simpa [Function.comp_def, Complex.ofReal_re] using hre
    have htend_bdry : Tendsto (fun N : ℕ ↦ M_q N * (N : ℝ) ^ (-σ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ (N : ℝ) ^ (1 - σ)) ?_
        (((tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
          tendsto_natCast_atTop_atTop).congr fun N ↦ by
            simp only [Function.comp_def]; congr 1; ring)
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
      exact (mul_le_mul_of_nonneg_right (hMq_triv N) (Real.rpow_nonneg hN_pos.le _)).trans_eq
        (by rw [show (1 - σ : ℝ) = 1 + (-σ) by ring, Real.rpow_add hN_pos, Real.rpow_one])
    have htend_rhs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 N, termAbel σ n) atTop
        (𝓝 (∑' n : ℕ, termAbel σ n)) := by
      refine (hsum_bound.of_norm_bounded
        (hbd_unif σ ⟨hσ.1.le, hσ.2.le⟩)).hasSum.tendsto_sum_nat.congr fun N ↦ ?_
      cases N with | zero => simp | succ m =>
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]; simp [termAbel]
    exact tendsto_nhds_unique (by simpa using htend_bdry.add htend_rhs) (htend_lhs.congr fun N ↦ by
      rw [abel_sum_Icc a (fun n ↦ (n : ℝ) ^ (-σ)) N]; congr 1
      exact Finset.sum_congr rfl fun n hn ↦ by simp [termAbel, (Finset.mem_Ico.mp hn).1, M_q])
  have htend_tsum : Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, termAbel σ n) (𝓝[>] 1)
      (𝓝 (∑' n : ℕ, termAbel 1 n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun k ↦ ?_) (by
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ hσ; exact hbd_unif σ ⟨hσ.1.le, hσ.2.le⟩)
    by_cases hk1 : 1 ≤ k
    · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hcont_k : Continuous (fun σ : ℝ ↦
          M_q k * ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ))) :=
        continuous_const.mul ((continuous_const.rpow continuous_id.neg
          (fun _ ↦ Or.inl hk0)).sub (continuous_const.rpow continuous_id.neg
            (fun _ ↦ Or.inl (by positivity))))
      exact (hcont_k.congr fun σ ↦ by simp [termAbel, hk1]).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · simp [termAbel, hk1]
  have htsum_eq0 : ∑' n : ℕ, termAbel 1 n = 0 := tendsto_nhds_unique htend_tsum
    ((tendsto_inv_LFunctionTrivChar_re_nhdsGT_one q).congr' (by
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ hσ; exact (h_id_gt1 σ hσ).symm))
  have htend_bdry1 : Tendsto (fun N : ℕ ↦ M_q N * (N : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop
      (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) :
      Tendsto (fun N : ℕ ↦ C₂ / (Real.log (N : ℝ)) ^ 2) Filter.atTop (𝓝 0))
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hN_pos : (0 : ℝ) < N := by have : 3 ≤ N := (le_max_left 3 _).trans hN; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    exact (mul_le_mul_of_nonneg_right (hMq_poly N hN) (inv_nonneg.mpr hN_pos.le)).trans_eq
      (by field_simp)
  simpa using (htend_bdry1.add (htsum_eq0 ▸ hsum_one.hasSum.tendsto_sum_nat)).congr'
    (EventuallyEq.symm (by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      rw [(show ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n q then (moebius n : ℝ) / (n : ℝ) else 0) =
          ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ)⁻¹ from Finset.sum_congr rfl fun n _ ↦ by
            dsimp only [a]; split_ifs <;> simp [div_eq_mul_inv]),
        abel_sum_Icc a (fun n ↦ (n : ℝ)⁻¹) N]
      congr 1
      rw [(show ∑ n ∈ Finset.Ico 1 N, M_q n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
          ∑ n ∈ Finset.Ico 1 N, termAbel 1 n from Finset.sum_congr rfl fun n hn ↦ by
            simp [termAbel, (Finset.mem_Ico.mp hn).1, M_q, Real.rpow_neg_one]),
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN1]
      simp [termAbel]))

end ArithmeticFunction
