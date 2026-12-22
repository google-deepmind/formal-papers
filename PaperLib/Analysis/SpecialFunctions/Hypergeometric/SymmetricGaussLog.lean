module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SymmetricGauss
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Logarithmic Singularity of Symmetric Half-Integer Gauss Hypergeometric Functions

This module establishes the DLMF 15.8.8 logarithmic branch-point expansion at `z = 1` for the
slit-plane continuation `Hypergeometric.symmGaussSlit` of
`${}_2F_1(1/2 - m, 1/2 + m; 1; z)` (`m : ℤ`) under standard Lean axioms, building on
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.SymmetricGauss`.

## Main declarations

* `Hypergeometric.exists_analyticAt_symmGaussSlit_one_sub`: for every `m : ℤ`, there exists
  `fReg : ℂ → ℂ` analytic on `Metric.ball 0 1` such that on
  `Metric.ball 0 1 ∩ Complex.slitPlane`, `symmGaussSlit m (1 - w) =
  ((-1) ^ (m + 1) / π) * log w * ordinaryHypergeometric (1/2 - m) (1/2 + m) 1 w + fReg w`.
* `Hypergeometric.symmGaussLog_witness`: concrete `m = 0` check of the logarithmic decomposition
  at `w = 1/2`.

## References

* Guido Carlet, Francisco Hernández Iglesias, *Infinite-dimensional Dubrovin-Frobenius manifolds
  and the Stokes phenomenon*, arXiv:2203.13142 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Hypergeometric

private noncomputable def symmRealCoeffZero (k : ℕ) : ℝ :=
  ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2 : ℝ) (1 : ℝ) k

private lemma ascPochhammer_eval_eq_prod {K : Type*} [CommRing K] (a : K) :
    ∀ n : ℕ, (ascPochhammer K n).eval a = ∏ j ∈ range n, (a + (j : K))
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ascPochhammer_eval_eq_prod a n,
      prod_range_succ]; simp

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [CommRing K] :
    ∀ k : ℕ, (ascPochhammer K k).eval (1 : K) = (k ! : K)
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ascPochhammer_eval_one_eq_factorial k,
      Nat.factorial_succ]; simp [add_comm]; ring

private lemma two_mul_factorial_eq {K : Type*} [Field K] [CharZero K] :
    ∀ k : ℕ, ((2 * k)! : K) = (k ! : K) * (4 : K) ^ k * (ascPochhammer K k).eval (1 / 2)
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ k, ascPochhammer_succ_right, Polynomial.eval_mul]
    push_cast; rw [two_mul_factorial_eq (K := K) k, pow_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]; ring

private lemma ofReal_symmRealCoeffZero (k : ℕ) :
    (symmRealCoeffZero k : ℂ) =
      ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) k := by
  simp only [symmRealCoeffZero, ordinaryHypergeometricCoefficient, ascPochhammer_eval_eq_prod]
  push_cast; rfl

private lemma symmRealCoeffZero_succ (k : ℕ) :
    symmRealCoeffZero (k + 1) =
      ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 * symmRealCoeffZero k := by
  simp only [symmRealCoeffZero, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one_eq_factorial, ascPochhammer_succ_right, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0)]; ring

private lemma symmRealCoeffZero_bounds (k : ℕ) :
    0 ≤ symmRealCoeffZero k ∧ symmRealCoeffZero k ≤ 1 := by
  induction k with
  | zero => simp [symmRealCoeffZero, ordinaryHypergeometricCoefficient]
  | succ k ih =>
    rw [symmRealCoeffZero_succ]
    have hq0 : 0 ≤ ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 := by positivity
    have hq1 : ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨mul_nonneg hq0 ih.1, by nlinarith⟩

private lemma one_add_natCast_ne_zero (k : ℕ) : (1 : ℂ) + (k : ℂ) ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma natCast_add_three_halves_ne_zero (M : ℕ) : ((M : ℂ) + 3 / 2) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; rw [Complex.add_re, Complex.natCast_re, Complex.zero_re,
    show (3 / 2 : ℂ).re = 3 / 2 by norm_num] at hre; linarith [Nat.cast_nonneg (α := ℝ) M]

private lemma hasSum_shift_mul {f : ℕ → ℂ} {s z : ℂ} (h : HasSum (fun k ↦ f k * z ^ k) s) :
    HasSum (fun k ↦ (if k = 0 then 0 else f (k - 1)) * z ^ k) (z * s) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]; simp only [↓reduceIte, zero_mul, sub_zero]
  exact (h.mul_left z).congr_fun fun k ↦ by
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]; ring

private lemma isOpen_one_sub_slitPlane : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

private lemma analyticOnNhd_symmGaussZero :
    AnalyticOnNhd ℂ symmGaussZero {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  AnalyticOnNhd.congr isOpen_one_sub_slitPlane (analyticOnNhd_symmGaussSlit 0)
    fun z _ ↦ symmGaussSlit_zero_left z

private lemma symmGaussZero_eq_ordinaryHypergeometric {z : ℂ} (hz : ‖z‖ < 1) :
    symmGaussZero z = ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) z := by
  simpa using (symmGaussSlit_zero_left z).symm.trans (symmGaussSlit_eq_ordinaryHypergeometric 0 hz)

private lemma ordinaryHypergeometric_symm_one_eq {z : ℂ} (hz : ‖z‖ < 1) :
    ordinaryHypergeometric (1 / 2 - (1 : ℂ)) (1 / 2 + (1 : ℂ)) (1 : ℂ) z =
      (1 - 2 * z) * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) z +
        4 * z * (1 - z) *
          deriv (ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)) z := by
  have heq :
      symmGaussZero =ᶠ[𝓝 z] ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
      (by rwa [Metric.mem_ball, dist_zero_right])] with w hw
    exact symmGaussZero_eq_ordinaryHypergeometric (by rwa [Metric.mem_ball, dist_zero_right] at hw)
  have h1 := symmGaussSlit_eq_ordinaryHypergeometric 1 hz
  rw [symmGaussSlit_apply, Int.natAbs_one, symmGaussNat_one,
    symmGaussZero_eq_ordinaryHypergeometric hz, heq.deriv_eq, Int.cast_one] at h1
  exact h1.symm

private lemma ordinaryHypergeometric_symm_recurrence (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((M : ℂ) + 3 / 2) *
        ordinaryHypergeometric (1 / 2 - ((M + 2 : ℕ) : ℂ)) (1 / 2 + ((M + 2 : ℕ) : ℂ)) (1 : ℂ) z =
      2 * ((M : ℂ) + 1) * (1 - 2 * z) *
          ordinaryHypergeometric (1 / 2 - ((M + 1 : ℕ) : ℂ))
            (1 / 2 + ((M + 1 : ℕ) : ℂ)) (1 : ℂ) z -
        ((M : ℂ) + 1 / 2) *
          ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) z := by
  have hrec := symmGaussSlit_recurrence (show 1 ≤ M + 1 by omega) z
  rw [Nat.add_sub_cancel, show M + 1 + 1 = M + 2 by omega] at hrec
  rw [symmGaussSlit_eq_ordinaryHypergeometric ((M + 2 : ℕ) : ℤ) hz,
    symmGaussSlit_eq_ordinaryHypergeometric ((M + 1 : ℕ) : ℤ) hz,
    symmGaussSlit_eq_ordinaryHypergeometric (M : ℤ) hz] at hrec
  push_cast at hrec ⊢; linear_combination hrec

private lemma ordinaryHypergeometric_symm_natAbs (m : ℤ) (z : ℂ) :
    ordinaryHypergeometric (1 / 2 - (m.natAbs : ℂ)) (1 / 2 + (m.natAbs : ℂ)) (1 : ℂ) z =
      ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) z := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_rhs => rw [hm]
    simp
  · conv_rhs => rw [hm]
    rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add,
      show 1 / 2 + -(m.natAbs : ℂ) = 1 / 2 - (m.natAbs : ℂ) by ring]
    exact ordinaryHypergeometric_symm _ _ _ _

private noncomputable def frobHarmonic (k : ℕ) : ℂ :=
  ∑ j ∈ range k, (2 / ((j : ℂ) + 1 / 2) - 2 / ((j : ℂ) + 1))

private noncomputable def frobCompCoeff (k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) k * frobHarmonic k

private noncomputable def frobComp (w : ℂ) : ℂ := ∑' k : ℕ, frobCompCoeff k * w ^ k

private lemma summable_mul_frobCompCoeff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖frobCompCoeff k‖ * r ^ k := by
  have hB : ∀ k : ℕ, ‖frobCompCoeff k‖ ≤ 2 * (k : ℝ) := fun k ↦ by
    have hharm : ‖frobHarmonic k‖ ≤ 2 * (k : ℝ) := (norm_sum_le _ _).trans <| by
      refine (sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp [mul_comm])
      set a : ℝ := (j : ℝ) + 1 / 2; set b : ℝ := (j : ℝ) + 1
      have ha : 0 < a := by dsimp only [a]; positivity
      have hb : 0 < b := by dsimp only [b]; positivity
      have hterm : (2 : ℂ) / ((j : ℂ) + 1 / 2) - 2 / ((j : ℂ) + 1) = ((1 / (a * b) : ℝ) : ℂ) := by
        rw [show (2 : ℂ) / ((j : ℂ) + 1 / 2) - 2 / ((j : ℂ) + 1) =
          ((2 / a - 2 / b : ℝ) : ℂ) by dsimp only [a, b]; push_cast; ring]
        congr 1; rw [show (1 : ℝ) = 2 * (b - a) by dsimp only [a, b]; ring]
        field_simp [ha.ne', hb.ne']
      rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_le_iff₀ (mul_pos ha hb)]
      dsimp only [a, b]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hc := symmRealCoeffZero_bounds k
    rw [frobCompCoeff, ← ofReal_symmRealCoeffZero k, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc.1]
    exact (mul_le_mul hc.2 hharm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])).congr fun k ↦ by rw [pow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ (mul_le_mul_of_nonneg_right (hB k) (pow_nonneg hr0 k)).trans_eq (by ring))
    (h1.mul_left 2)

private lemma hasSum_frobComp {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ frobCompCoeff k * w ^ k) (frobComp w) := by
  refine Summable.hasSum ?_; rw [← summable_norm_iff]
  simpa [norm_mul, norm_pow] using summable_mul_frobCompCoeff (norm_nonneg w) hw

private lemma analyticOnNhd_frobComp : AnalyticOnNhd ℂ frobComp (Metric.ball (0 : ℂ) 1) := by
  have hmem : ∀ {y : ℂ}, y ∈ Metric.eball (0 : ℂ) 1 ↔ ‖y‖ < 1 := fun {y} ↦ by
    rw [Metric.mem_eball, edist_dist, dist_zero_right,
      show (1 : ENNReal) = ENNReal.ofReal 1 by simp, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have hfps : HasFPowerSeriesOnBall frobComp
      (FormalMultilinearSeries.ofScalars ℂ frobCompCoeff) 0 1 :=
    ⟨ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦
      FormalMultilinearSeries.le_radius_of_summable _ (by
        simpa [FormalMultilinearSeries.ofScalars_norm] using
          summable_mul_frobCompCoeff r.coe_nonneg (by exact_mod_cast hr1)),
      zero_lt_one, fun {y} hy ↦ by
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
          hasSum_frobComp (hmem.mp hy)⟩
  exact fun _ hw ↦ hfps.analyticAt_of_mem (hmem.mpr (by simpa using hw))

private lemma frobComp_ode_rhs {w : ℂ} (hw : ‖w‖ < 1) :
    w * (1 - w) * deriv (deriv frobComp) w + (1 - 2 * w) * deriv frobComp w -
        (1 / 4 : ℂ) * frobComp w =
      -((2 * (1 - w) * deriv (ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)) w -
          ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) w)) := by
  let c0 : ℕ → ℂ := ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
  let F0 : ℂ → ℂ := ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
  have hg0 : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun k : ℕ ↦ c0 k * u ^ k) (F0 u) :=
    fun _ hu ↦ hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) hu
  have hgH : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun k : ℕ ↦ frobCompCoeff k * u ^ k) (frobComp u) :=
    fun _ hu ↦ hasSum_frobComp hu
  have hH1 := Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 1 hgH hw
  have hH2 := Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 2 hgH hw
  have hF1 := Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 1 hg0 hw
  rw [iteratedDeriv_one] at hH1 hF1; rw [iteratedDeriv_succ, iteratedDeriv_one] at hH2
  have hs_H2 := hasSum_shift_mul hH2
  have hlhs_sum := ((hs_H2.sub (hasSum_shift_mul hs_H2)).add
    (hH1.sub ((hasSum_shift_mul hH1).mul_left 2))).sub ((hgH w hw).mul_left (1 / 4 : ℂ))
  have hrhs_sum := (((hF1.sub (hasSum_shift_mul hF1)).mul_left 2).sub (hg0 w hw)).neg
  change _ = -((2 * (1 - w) * deriv F0 w - F0 w))
  rw [show w * (1 - w) * deriv (deriv frobComp) w + (1 - 2 * w) * deriv frobComp w -
        (1 / 4 : ℂ) * frobComp w =
      (w * deriv (deriv frobComp) w - w * (w * deriv (deriv frobComp) w)) +
        (deriv frobComp w - 2 * (w * deriv frobComp w)) - (1 / 4 : ℂ) * frobComp w by ring,
    show -((2 * (1 - w) * deriv F0 w - F0 w)) =
      -(2 * (deriv F0 w - w * deriv F0 w) - F0 w) by ring]
  refine hlhs_sum.unique (hrhs_sum.congr_fun fun k ↦ ?_)
  set a : ℂ := (k : ℂ) + 1 / 2; set b : ℂ := (k : ℂ) + 1
  have ha : a ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [Complex.add_re, Complex.natCast_re, Complex.zero_re,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb : b ≠ 0 := by dsimp only [b]; simpa [add_comm] using one_add_natCast_ne_zero k
  have hc0_succ : c0 (k + 1) = (a ^ 2 / b ^ 2) * c0 k := by
    have h1 : c0 k = (symmRealCoeffZero k : ℂ) := (ofReal_symmRealCoeffZero k).symm
    have h2 : c0 (k + 1) = (symmRealCoeffZero (k + 1) : ℂ) :=
      (ofReal_symmRealCoeffZero (k + 1)).symm
    rw [h1, h2, symmRealCoeffZero_succ k]; dsimp only [a, b]; push_cast; ring
  have hdf2 : ∀ n : ℕ, ((n + 2).descFactorial 2 : ℂ) = ((n : ℂ) + 2) * ((n : ℂ) + 1) := fun n ↦ by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, show n + 2 - 1 = n + 1 by omega]
    push_cast; ring
  have hterm1 : ∀ (g : ℕ → ℂ) (n : ℕ), (if n = 0 then (0 : ℂ) else
      (((n - 1 + 1).descFactorial 1 : ℂ) * g (n - 1 + 1))) = (n : ℂ) * g n := by
    rintro g (_ | n) <;> simp
  have hterm2 : (if k = 0 then (0 : ℂ) else
        (((k - 1 + 2).descFactorial 2 : ℂ) * frobCompCoeff (k - 1 + 2))) =
      b * (k : ℂ) * frobCompCoeff (k + 1) := by
    dsimp only [b]; rcases k with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hdf2 n]; push_cast; ring
  have hterm3 : (if k = 0 then (0 : ℂ) else
        (if k - 1 = 0 then 0 else ((k - 1 - 1 + 2).descFactorial 2 : ℂ) *
          frobCompCoeff (k - 1 - 1 + 2))) = (k : ℂ) * ((k : ℂ) - 1) * frobCompCoeff k := by
    rcases k with _ | _ | n
    · simp
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hdf2 n]; push_cast; ring
  have hfac1 : ((k + 1).descFactorial 1 : ℂ) = b := by
    dsimp only [b]; rw [Nat.descFactorial_one]; push_cast; ring
  rw [hterm1 frobCompCoeff k, hterm1 c0 k, hterm2, hterm3, hfac1]
  simp only [frobCompCoeff, sum_range_succ, frobHarmonic]
  rw [show ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) 1 (k + 1) = c0 (k + 1) from
      rfl, show ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) 1 k = c0 k from rfl,
    hc0_succ, show (2 : ℂ) / ((k : ℂ) + 1 / 2) - 2 / ((k : ℂ) + 1) = 2 / a - 2 / b from rfl]
  field_simp [ha, hb]; dsimp only [a, b]; ring

private noncomputable def frobLogSol (w : ℂ) : ℂ :=
  Complex.log w * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) w + frobComp w

private lemma frobLogSol_ode {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) (hw_ball : ‖w‖ < 1) :
    w * (1 - w) * deriv (deriv frobLogSol) w + (1 - 2 * w) * deriv frobLogSol w -
      (1 / 4 : ℂ) * frobLogSol w = 0 := by
  let F : ℂ → ℂ := ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
  have hwU : w ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1 := ⟨hw_slit, by simpa using hw_ball⟩
  have hF_d1 := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2 : ℂ)
    1).differentiableOn
  have hH_d1 := analyticOnNhd_frobComp.differentiableOn
  have hd1 : ∀ u ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1,
      deriv frobLogSol u = u⁻¹ * F u + Complex.log u * deriv F u + deriv frobComp u := fun u hu ↦
    (((Complex.hasDerivAt_log hu.1).mul
      (hF_d1.differentiableAt (Metric.isOpen_ball.mem_nhds hu.2)).hasDerivAt).add
      (hH_d1.differentiableAt (Metric.isOpen_ball.mem_nhds hu.2)).hasDerivAt).deriv
  have hd2 : deriv (deriv frobLogSol) w = -(w ^ 2)⁻¹ * F w + 2 * w⁻¹ * deriv F w +
      Complex.log w * deriv (deriv F) w + deriv (deriv frobComp) w := by
    have hev : deriv frobLogSol =ᶠ[𝓝 w]
        fun u ↦ u⁻¹ * F u + Complex.log u * deriv F u + deriv frobComp u :=
      Filter.eventually_of_mem
        ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds hwU) hd1
    have hd : HasDerivAt (fun u ↦ u⁻¹ * F u + Complex.log u * deriv F u + deriv frobComp u)
        ((-(w ^ 2)⁻¹ * F w + w⁻¹ * deriv F w) + (w⁻¹ * deriv F w +
          Complex.log w * deriv (deriv F) w) + deriv (deriv frobComp) w) w :=
      (((hasDerivAt_inv (Complex.slitPlane_ne_zero hw_slit)).mul
        (hF_d1.differentiableAt (Metric.isOpen_ball.mem_nhds hwU.2)).hasDerivAt).add
        ((Complex.hasDerivAt_log hw_slit).mul ((hF_d1.deriv Metric.isOpen_ball).differentiableAt
          (Metric.isOpen_ball.mem_nhds hwU.2)).hasDerivAt)).add
        ((hH_d1.deriv Metric.isOpen_ball).differentiableAt
          (Metric.isOpen_ball.mem_nhds hwU.2)).hasDerivAt
    rw [hev.deriv_eq, hd.deriv]; ring
  have hF_ode : w * (1 - w) * deriv (deriv F) w + (1 - 2 * w) * deriv F w -
      (1 / 4 : ℂ) * F w = 0 := by
    linear_combination ordinaryHypergeometric_ode (1 / 2 : ℂ) (1 / 2 : ℂ) (c := (1 : ℂ))
      one_add_natCast_ne_zero hw_ball
  rw [hd2, hd1 w hwU]
  have hsplit : w * (1 - w) * (-(w ^ 2)⁻¹ * F w + 2 * w⁻¹ * deriv F w +
        Complex.log w * deriv (deriv F) w + deriv (deriv frobComp) w) +
      (1 - 2 * w) * (w⁻¹ * F w + Complex.log w * deriv F w + deriv frobComp w) -
      (1 / 4 : ℂ) * frobLogSol w =
      Complex.log w * (w * (1 - w) * deriv (deriv F) w + (1 - 2 * w) * deriv F w -
          (1 / 4 : ℂ) * F w) +
        (w * (1 - w) * deriv (deriv frobComp) w + (1 - 2 * w) * deriv frobComp w -
          (1 / 4 : ℂ) * frobComp w) + (2 * (1 - w) * deriv F w - F w) := by
    dsimp only [frobLogSol, F]; field_simp [Complex.slitPlane_ne_zero hw_slit]; ring
  rw [hsplit, hF_ode, frobComp_ode_rhs hw_ball]; ring

private lemma symmGaussZero_one_sub_ode {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) :
    w * (1 - w) * deriv (deriv (fun u ↦ symmGaussZero (1 - u))) w +
      (1 - 2 * w) * deriv (fun u ↦ symmGaussZero (1 - u)) w -
        (1 / 4 : ℂ) * symmGaussZero (1 - w) = 0 := by
  have hd1 : ∀ u ∈ Complex.slitPlane,
      deriv (fun s ↦ symmGaussZero (1 - s)) u = -deriv symmGaussZero (1 - u) := fun u hu ↦ by
    have hcomp : HasDerivAt (fun s ↦ symmGaussZero (1 - s))
        (deriv symmGaussZero (1 - u) * (-1)) u :=
      (analyticOnNhd_symmGaussZero (1 - u) (by simpa using hu)).differentiableAt.hasDerivAt.comp u
        (by simpa using (hasDerivAt_id u).const_sub (1 : ℂ))
    rw [hcomp.deriv]; ring
  have hd2 : deriv (deriv (fun s ↦ symmGaussZero (1 - s))) w =
      deriv (deriv symmGaussZero) (1 - w) := by
    have hev : deriv (fun s ↦ symmGaussZero (1 - s)) =ᶠ[𝓝 w]
        fun s ↦ -deriv symmGaussZero (1 - s) :=
      Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hw_slit) hd1
    have hd : HasDerivAt (fun s ↦ -deriv symmGaussZero (1 - s))
        (-(deriv (deriv symmGaussZero) (1 - w) * (-1))) w :=
      (((analyticOnNhd_symmGaussZero.differentiableOn.deriv
        isOpen_one_sub_slitPlane).differentiableAt
        (isOpen_one_sub_slitPlane.mem_nhds (by simpa using hw_slit))).hasDerivAt.comp w
        (by simpa using (hasDerivAt_id w).const_sub (1 : ℂ))).neg
    rw [hev.deriv_eq, hd.deriv]; ring
  have hode := symmGaussSlit_ode 0 (z := 1 - w) (by simpa using hw_slit)
  rw [show symmGaussSlit 0 = symmGaussZero from funext symmGaussSlit_zero_left] at hode
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hode
  rw [hd2, hd1 w hw_slit]; linear_combination hode

private lemma wronskian_deriv_eq_zero {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf_ode : ∀ w ∈ U, w * (1 - w) * deriv (deriv f) w + (1 - 2 * w) * deriv f w -
      (1 / 4 : ℂ) * f w = 0)
    (hg_ode : ∀ w ∈ U, w * (1 - w) * deriv (deriv g) w + (1 - 2 * w) * deriv g w -
      (1 / 4 : ℂ) * g w = 0)
    {w : ℂ} (hw : w ∈ U) :
    deriv (fun u ↦ u * (1 - u) * (f u * deriv g u - deriv f u * g u)) w = 0 := by
  have hpoly : HasDerivAt (fun u : ℂ ↦ u * (1 - u)) (1 - 2 * w) w :=
    ((hasDerivAt_id w).mul ((hasDerivAt_id w).const_sub (1 : ℂ))).congr_deriv (by simp; ring)
  have hprod : HasDerivAt (fun u ↦ u * (1 - u) * (f u * deriv g u - deriv f u * g u))
      ((1 - 2 * w) * (f w * deriv g w - deriv f w * g w) +
        w * (1 - w) * (f w * deriv (deriv g) w - deriv (deriv f) w * g w)) w :=
    hpoly.mul ((((hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt.mul
      ((hg.deriv hU).differentiableAt (hU.mem_nhds hw)).hasDerivAt).sub
      (((hf.deriv hU).differentiableAt (hU.mem_nhds hw)).hasDerivAt.mul
        (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt)).congr_deriv (by ring))
  rw [hprod.deriv]; linear_combination f w * hg_ode w hw - g w * hf_ode w hw

private lemma symmRealCoeffZero_eq_wallis (n : ℕ) :
    symmRealCoeffZero n = 1 / ((2 * (n : ℝ) + 1) * Real.Wallis.W n) := by
  have hco : symmRealCoeffZero n = ((ascPochhammer ℝ n).eval (1 / 2)) ^ 2 / ((n ! : ℝ) ^ 2) := by
    rw [symmRealCoeffZero, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_eq_factorial]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have h4 : (2 : ℝ) ^ (4 * n) = ((4 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
  have hp_ne : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod]; exact prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  rw [Real.Wallis.W_eq_factorial_ratio n, hco, two_mul_factorial_eq (K := ℝ) n, h4]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, hp_ne,
    (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]

private lemma symmGaussZero_ofReal_eq_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    symmGaussZero (1 - (x : ℂ)) =
      ((ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (1 : ℝ) (1 - x) : ℝ) : ℂ) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hz1 : ‖(1 : ℂ) - (x : ℂ)‖ < 1 := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1x]; linarith
  rw [symmGaussZero_eq_ordinaryHypergeometric hz1]
  have hsR := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (1 : ℝ)
    (by rw [Real.norm_eq_abs, abs_of_pos h1x]; linarith)
  refine (hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) hz1).unique
    ((Complex.hasSum_ofReal.mpr hsR).congr_fun fun k ↦ ?_)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  congr 1; exact (ofReal_symmRealCoeffZero k).symm

private lemma tendsto_symmGaussZero_one_sub_div_neg_log :
    Tendsto (fun x : ℝ ↦ (symmGaussZero (1 - (x : ℂ))).re / (-Real.log x))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / Real.pi)) := by
  have hc0_low : ∀ n : ℕ, 1 / (Real.pi * ((n : ℝ) + 1)) ≤ symmRealCoeffZero n := fun n ↦ by
    rw [symmRealCoeffZero_eq_wallis n]
    have hW := Real.Wallis.W_le n; have hW_pos := Real.Wallis.W_pos n
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    nlinarith [Real.pi_pos]
  have hc0_up : ∀ n : ℕ, 1 ≤ n → symmRealCoeffZero n ≤ 1 / (Real.pi * (n : ℝ)) := fun n hn ↦ by
    rw [symmRealCoeffZero_eq_wallis n]
    have hW := Real.Wallis.le_W n; have hW_pos := Real.Wallis.W_pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ (by positivity) (mul_pos Real.pi_pos hn_pos), one_mul, one_mul]
    have h2 : (2 * (n : ℝ) + 1) * (((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2)) ≤
        (2 * (n : ℝ) + 1) * Real.Wallis.W n := by gcongr
    have h3 : Real.pi * (n : ℝ) ≤
        (2 * (n : ℝ) + 1) * (((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2)) := by
      rw [show (2 * (n : ℝ) + 1) * (((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2)) =
        Real.pi * ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 1))) by
          field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0)]
          ring]
      gcongr; rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hlow_t : Tendsto (fun x : ℝ ↦ (1 / Real.pi) * (1 - x)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / Real.pi)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 / Real.pi) * (1 - x)⁻¹) 0 :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hup_t : Tendsto (fun x : ℝ ↦ 1 / Real.pi + 1 / (-Real.log x))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / Real.pi)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero) (a := (1 : ℝ)))
  have hcore : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      (1 / Real.pi) * (1 - x)⁻¹ ≤ (symmGaussZero (1 - (x : ℂ))).re / (-Real.log x) ∧
      (symmGaussZero (1 - (x : ℂ))).re / (-Real.log x) ≤ 1 / Real.pi + 1 / (-Real.log x) := by
    intro x hx; have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1x_lt : 1 - x < 1 := by linarith [hx.1]
    have hneg_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 (by linarith [hx.2]))
    have hsR : HasSum (fun n : ℕ ↦ symmRealCoeffZero n * (1 - x) ^ n)
        (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (1 : ℝ) (1 - x)) := by
      simpa [symmRealCoeffZero] using hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (1 : ℝ)
        (by rw [Real.norm_eq_abs, abs_of_pos h1x]; exact h1x_lt)
    have hs_re : (symmGaussZero (1 - (x : ℂ))).re =
        ∑' n : ℕ, symmRealCoeffZero n * (1 - x) ^ n := by
      rw [symmGaussZero_ofReal_eq_real hx.1 (by linarith [hx.2]), Complex.ofReal_re, hsR.tsum_eq]
    have hlog_sum : HasSum (fun n : ℕ ↦ (1 - x) ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log x) := by
      simpa [sub_sub_cancel] using Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - x)
        (by rw [abs_of_pos h1x]; exact h1x_lt)
    refine ⟨?_, ?_⟩
    · have hlow_sum : HasSum (fun n : ℕ ↦ (1 / (Real.pi * ((n : ℝ) + 1))) * (1 - x) ^ n)
          ((1 / Real.pi) * (1 - x)⁻¹ * (-Real.log x)) :=
        (hlog_sum.mul_left ((1 / Real.pi) * (1 - x)⁻¹)).congr_fun fun n ↦ by
          rw [pow_succ]; field_simp [Real.pi_ne_zero, h1x.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]
      rw [hs_re, le_div_iff₀ hneg_pos, ← hlow_sum.tsum_eq]
      exact hlow_sum.summable.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (hc0_low n) (by positivity)) hsR.summable
    · have hup_sum : HasSum (fun n : ℕ ↦ (1 / (Real.pi * ((n : ℝ) + 1))) * (1 - x) ^ (n + 1))
          ((1 / Real.pi) * (-Real.log x)) :=
        (hlog_sum.mul_left (1 / Real.pi)).congr_fun fun n ↦ by
          field_simp [Real.pi_ne_zero, (by positivity : ((n : ℝ) + 1) ≠ 0)]
      have htail : ∑' n : ℕ, symmRealCoeffZero (n + 1) * (1 - x) ^ (n + 1) ≤
          (1 / Real.pi) * (-Real.log x) := by
        rw [← hup_sum.tsum_eq]
        refine ((summable_nat_add_iff 1).mpr hsR.summable).tsum_le_tsum (fun n ↦ ?_)
          hup_sum.summable
        have hbd := hc0_up (n + 1) (Nat.succ_pos n); push_cast at hbd
        exact mul_le_mul_of_nonneg_right hbd (by positivity)
      rw [hs_re, hsR.summable.tsum_eq_zero_add,
        show symmRealCoeffZero 0 * (1 - x) ^ 0 = 1 by simp [symmRealCoeffZero,
          ordinaryHypergeometricCoefficient], div_le_iff₀ hneg_pos]
      exact (add_le_add_right htail 1).trans_eq (by
        field_simp [Real.pi_ne_zero, (by linarith : Real.log x ≠ 0)]; ring)
  have hmem := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hup_t
    (by filter_upwards [hmem] with x hx; exact (hcore x hx).1)
    (by filter_upwards [hmem] with x hx; exact (hcore x hx).2)

private lemma exists_analyticAt_symmGaussZero_one_sub :
    ∃ fReg : ℂ → ℂ, AnalyticOnNhd ℂ fReg (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∈ Complex.slitPlane →
        symmGaussZero (1 - w) =
          (-1 / (Real.pi : ℂ)) * Complex.log w *
            ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) w + fReg w := by
  let U : Set ℂ := Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U := Complex.isOpen_slitPlane.inter Metric.isOpen_ball
  have hhalf_U : (1 / 2 : ℂ) ∈ U := ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)),
    by simp [Metric.mem_ball]; norm_num⟩
  have hU_conn : IsPreconnected U := by
    have hstar : StarConvex ℝ (1 / 2 : ℂ) U := fun w hw a b ha hb hab ↦ by
      refine ⟨?_, (convex_ball (0 : ℂ) 1) hhalf_U.2 hw.2 ha hb hab⟩
      rw [Complex.mem_slitPlane_iff, Complex.real_smul, Complex.real_smul]
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · left; rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        norm_num; linarith
      · rcases Complex.mem_slitPlane_iff.mp hw.1 with hre | him
        · left; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]; nlinarith
        · right; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, zero_add]
          exact mul_ne_zero hb_pos.ne' him
    exact (hstar.isPathConnected hhalf_U).isConnected.isPreconnected
  let F : ℂ → ℂ := ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
  let G : ℂ → ℂ := fun w ↦ symmGaussZero (1 - w)
  let IsSol (f : ℂ → ℂ) : Prop := ∀ w ∈ U,
    w * (1 - w) * deriv (deriv f) w + (1 - 2 * w) * deriv f w - (1 / 4 : ℂ) * f w = 0
  have hF_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2 : ℂ) 1
  have hF_d : DifferentiableOn ℂ F U := hF_an.differentiableOn.mono Set.inter_subset_right
  have hG_d : DifferentiableOn ℂ G U := fun w hw ↦
    ((analyticOnNhd_symmGaussZero (1 - w) (by simpa using hw.1)).differentiableAt.comp w
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)).differentiableWithinAt
  have hL_d : DifferentiableOn ℂ frobLogSol U := fun w hw ↦
    (((Complex.hasDerivAt_log hw.1).differentiableAt.mul (hF_an w hw.2).differentiableAt).add
      (analyticOnNhd_frobComp w hw.2).differentiableAt).differentiableWithinAt
  have hF_ode : IsSol F := fun w hw ↦ by
    linear_combination ordinaryHypergeometric_ode (1 / 2 : ℂ) (1 / 2 : ℂ) (c := (1 : ℂ))
      one_add_natCast_ne_zero (by simpa using hw.2)
  have hW_const : ∀ f g : ℂ → ℂ, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
      IsSol f → IsSol g → ∃ C : ℂ, ∀ w ∈ U,
        w * (1 - w) * (f w * deriv g w - deriv f w * g w) = C :=
    fun f g hf hg hfo hgo ↦ hU_open.exists_is_const_of_deriv_eq_zero hU_conn
      ((differentiableOn_id.mul ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)).mul
        ((hf.mul (hg.deriv hU_open)).sub ((hf.deriv hU_open).mul hg)))
      (fun _ hw ↦ wronskian_deriv_eq_zero hU_open hf hg hfo hgo hw)
  obtain ⟨C_FL, hC_FL⟩ := hW_const F frobLogSol hF_d hL_d hF_ode
    (fun _ hw ↦ frobLogSol_ode hw.1 (by simpa using hw.2))
  obtain ⟨C_FG, hC_FG⟩ := hW_const F G hF_d hG_d hF_ode
    (fun _ hw ↦ symmGaussZero_one_sub_ode hw.1)
  obtain ⟨C_GL, hC_GL⟩ := hW_const G frobLogSol hG_d hL_d
    (fun _ hw ↦ symmGaussZero_one_sub_ode hw.1)
    (fun _ hw ↦ frobLogSol_ode hw.1 (by simpa using hw.2))
  have hxU_of : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → (x : ℂ) ∈ U := fun {x} hx ↦
    ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx.1)),
      by simpa [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2⟩
  have hofR : ContinuousAt Complex.ofReal (0 : ℝ) := Complex.continuous_ofReal.continuousAt
  have hcont0 : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.ball 0 1) →
      ContinuousAt (fun x : ℝ ↦ g (x : ℂ)) 0 := fun hg ↦
    ContinuousAt.comp (hg 0 (Metric.mem_ball_self zero_lt_one)).continuousAt hofR
  have hC_FL_eq : C_FL = 1 := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - (x : ℂ)) *
        (F x * F x + (x : ℂ) * (F x * deriv frobComp x - deriv F x * frobComp x))) 0 :=
      (continuousAt_const.sub hofR).mul (((hcont0 hF_an).mul (hcont0 hF_an)).add
        (hofR.mul (((hcont0 hF_an).mul
          (hcont0 ((analyticOnNhd_frobComp.differentiableOn.deriv
            Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball))).sub
          ((hcont0 ((hF_an.differentiableOn.deriv Metric.isOpen_ball).analyticOnNhd
            Metric.isOpen_ball)).mul (hcont0 analyticOnNhd_frobComp)))))
    have hlim0 : Tendsto (fun x : ℝ ↦ (1 - (x : ℂ)) *
        (F x * F x + (x : ℂ) * (F x * deriv frobComp x - deriv F x * frobComp x)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [F, ordinaryHypergeometric_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact (hC_FL (x : ℂ) (hxU_of hx)).symm)) (hlim0.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hxU := hxU_of hx
    have hdL : deriv frobLogSol (x : ℂ) = (x : ℂ)⁻¹ * F x + Complex.log x * deriv F x +
        deriv frobComp x := (((Complex.hasDerivAt_log hxU.1).mul
      (hF_an (x : ℂ) hxU.2).differentiableAt.hasDerivAt).add
      (analyticOnNhd_frobComp (x : ℂ) hxU.2).differentiableAt.hasDerivAt).deriv
    rw [hdL]; dsimp only [frobLogSol, F]; field_simp [Complex.slitPlane_ne_zero hxU.1]; ring
  have hlin : ∀ w ∈ U, G w = C_GL * F w + C_FG * frobLogSol w := fun w hw ↦ by
    have h1w : 1 - w ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ)
      (by simpa [show w = 1 by linear_combination -h0] using hw.2)
    have hdet : w * (1 - w) * (G w - (C_GL * F w + C_FG * frobLogSol w)) = 0 := by
      have halg : w * (1 - w) * (F w * deriv frobLogSol w - deriv F w * frobLogSol w) * G w -
          w * (1 - w) * (G w * deriv frobLogSol w - deriv G w * frobLogSol w) * F w -
          w * (1 - w) * (F w * deriv G w - deriv F w * G w) * frobLogSol w = 0 := by ring
      rw [hC_FL w hw, hC_FL_eq, hC_GL w hw, hC_FG w hw, one_mul] at halg
      linear_combination (w * (1 - w)) * halg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left
      (mul_ne_zero (Complex.slitPlane_ne_zero hw.1) h1w))
  have hC_FG_eq : C_FG = -1 / (Real.pi : ℂ) := by
    have hF_lim : Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [F, ordinaryHypergeometric_zero] using
        (hcont0 hF_an).tendsto.mono_left nhdsWithin_le_nhds
    have hinv0 : Tendsto (fun x : ℝ ↦ (((-Real.log x : ℝ) : ℂ))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def] using hofR.tendsto.comp
        (tendsto_inv_atTop_zero.comp (Filter.tendsto_neg_atBot_atTop.comp
          Real.tendsto_log_nhdsGT_zero))
    have hlim_ratio : Tendsto (fun x : ℝ ↦ G x / ((-Real.log x : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (-C_FG)) := by
      have hsum : Tendsto (fun x : ℝ ↦ (-C_FG) * F (x : ℂ) +
          (C_GL * F (x : ℂ) + C_FG * frobComp (x : ℂ)) * (((-Real.log x : ℝ) : ℂ))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (-C_FG)) := by
        simpa using (hF_lim.const_mul (-C_FG)).add (((hF_lim.const_mul C_GL).add
          (((hcont0 analyticOnNhd_frobComp).tendsto.mono_left
            nhdsWithin_le_nhds).const_mul C_FG)).mul hinv0)
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      rw [hlin (x : ℂ) (hxU_of hx)]; dsimp only [frobLogSol, F]
      rw [← Complex.ofReal_log hx.1.le, Complex.ofReal_neg]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.log_neg hx.1 hx.2).ne]; ring
    have hre_val : (-C_FG).re = 1 / Real.pi := tendsto_nhds_unique
      ((Complex.continuous_re.continuousAt.tendsto.comp hlim_ratio).congr fun x : ℝ ↦
        Complex.div_ofReal_re (G (x : ℂ)) (-Real.log x))
      tendsto_symmGaussZero_one_sub_div_neg_log
    have him_val : (-C_FG).im = 0 := tendsto_nhds_unique
      (Complex.continuous_im.continuousAt.tendsto.comp hlim_ratio)
      (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        change (0 : ℝ) = (G (x : ℂ) / ((-Real.log x : ℝ) : ℂ)).im
        rw [Complex.div_ofReal_im, show (G (x : ℂ)).im = 0 by
          dsimp only [G]; rw [symmGaussZero_ofReal_eq_real hx.1 hx.2, Complex.ofReal_im],
          zero_div]))
    have hneg : -C_FG = 1 / (Real.pi : ℂ) := Complex.ext
      (by simpa [Complex.div_ofReal_re] using hre_val)
      (by simpa [Complex.div_ofReal_im] using him_val)
    linear_combination -hneg
  exact ⟨fun w ↦ C_GL * F w + (-1 / (Real.pi : ℂ)) * frobComp w,
    (analyticOnNhd_const.mul hF_an).add (analyticOnNhd_const.mul analyticOnNhd_frobComp),
    fun w hw_b hw_s ↦ by
      have h := hlin w ⟨hw_s, hw_b⟩; rw [hC_FG_eq] at h
      dsimp only [G, frobLogSol, F] at h; rw [h]; ring⟩

private lemma exists_analyticAt_symmGaussNat_one_sub :
    ∀ M : ℕ, ∃ fReg : ℂ → ℂ, AnalyticOnNhd ℂ fReg (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∈ Complex.slitPlane →
        symmGaussNat M (1 - w) =
          ((-1 : ℂ) ^ (M + 1) / (Real.pi : ℂ)) * Complex.log w *
            ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) w + fReg w := by
  let P (M : ℕ) : Prop := ∃ fReg : ℂ → ℂ, AnalyticOnNhd ℂ fReg (Metric.ball (0 : ℂ) 1) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∈ Complex.slitPlane →
      symmGaussNat M (1 - w) =
        ((-1 : ℂ) ^ (M + 1) / (Real.pi : ℂ)) * Complex.log w *
          ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) w + fReg w
  have hpair : ∀ M : ℕ, P M ∧ P (M + 1) := by
    intro M; induction M with
    | zero =>
      obtain ⟨f0, hf0_an, hf0_eq⟩ := exists_analyticAt_symmGaussZero_one_sub
      refine ⟨⟨f0, hf0_an, by simpa using hf0_eq⟩, ?_⟩
      let F0 : ℂ → ℂ := ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
      have hF0_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2 : ℂ) 1
      have hf0_d := (hf0_an.differentiableOn.deriv Metric.isOpen_ball).analyticOnNhd
        Metric.isOpen_ball
      let f1 : ℂ → ℂ := fun w ↦
        (2 * w - 1) * f0 w - 4 * (1 - w) * ((-1 / (Real.pi : ℂ)) * F0 w + w * deriv f0 w)
      refine ⟨f1, (((analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const).mul
          hf0_an).sub ((analyticOnNhd_const.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
          ((analyticOnNhd_const.mul hF0_an).add (analyticOnNhd_id.mul hf0_d))),
        fun w hw_b hw_s ↦ ?_⟩
      have hd_sub : deriv symmGaussZero (1 - w) =
          -((-1 / (Real.pi : ℂ)) * (w⁻¹ * F0 w + Complex.log w * deriv F0 w) + deriv f0 w) := by
        have hcomp : (fun u ↦ symmGaussZero (1 - u)) =ᶠ[𝓝 w]
            fun u ↦ (-1 / (Real.pi : ℂ)) * Complex.log u * F0 u + f0 u :=
          Filter.eventually_of_mem ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
            ⟨hw_s, hw_b⟩) fun _ hu ↦ hf0_eq _ hu.2 hu.1
        have hl : HasDerivAt (fun u ↦ symmGaussZero (1 - u))
            (deriv symmGaussZero (1 - w) * (-1)) w :=
          (analyticOnNhd_symmGaussZero (1 - w)
            (by simpa using hw_s)).differentiableAt.hasDerivAt.comp w
            (by simpa using (hasDerivAt_id w).const_sub (1 : ℂ))
        have hr : HasDerivAt (fun u ↦ (-1 / (Real.pi : ℂ)) * Complex.log u * F0 u + f0 u)
            (((-1 / (Real.pi : ℂ)) * w⁻¹) * F0 w +
              ((-1 / (Real.pi : ℂ)) * Complex.log w) * deriv F0 w + deriv f0 w) w :=
          (((Complex.hasDerivAt_log hw_s).const_mul (-1 / (Real.pi : ℂ))).mul
            (hF0_an w hw_b).differentiableAt.hasDerivAt).add
            (hf0_an w hw_b).differentiableAt.hasDerivAt
        have heq := hcomp.deriv_eq; rw [hl.deriv, hr.deriv] at heq; linear_combination -heq
      rw [symmGaussNat_one, hf0_eq w hw_b hw_s, hd_sub,
        show 1 - 2 * (1 - w) = -(1 - 2 * w) by ring, show 1 - (1 - w) = w by ring]
      have hF1 := ordinaryHypergeometric_symm_one_eq (by simpa using hw_b)
      dsimp only [f1, F0] at hF1 ⊢
      rw [show (-(1 - 2 * w)) * ((-1 / (Real.pi : ℂ)) * Complex.log w * F0 w + f0 w) +
            4 * (1 - w) * w *
              -((-1 / (Real.pi : ℂ)) * (w⁻¹ * F0 w + Complex.log w * deriv F0 w) + deriv f0 w) =
          (1 / (Real.pi : ℂ)) * Complex.log w *
              ((1 - 2 * w) * F0 w + 4 * w * (1 - w) * deriv F0 w) +
            ((2 * w - 1) * f0 w - 4 * (1 - w) * ((-1 / (Real.pi : ℂ)) * F0 w + w * deriv f0 w)) by
          field_simp [Complex.slitPlane_ne_zero hw_s]; ring]
      change (1 / (Real.pi : ℂ)) * Complex.log w *
            ((1 - 2 * w) * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) w +
              4 * w * (1 - w) *
                deriv (ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)) w) +
          ((2 * w - 1) * f0 w - 4 * (1 - w) * ((-1 / (Real.pi : ℂ)) * F0 w + w * deriv f0 w)) = _
      rw [← hF1]; simp only [Nat.zero_add, Nat.cast_one, show (-1 : ℂ) ^ (0 + 2) = 1 by norm_num]
      rfl
    | succ M ih =>
      obtain ⟨⟨fM, hfM_an, hfM_eq⟩, ⟨fM1, hfM1_an, hfM1_eq⟩⟩ := ih
      refine ⟨⟨fM1, hfM1_an, hfM1_eq⟩, ?_⟩
      let fM2 : ℂ → ℂ := fun w ↦
        (2 * ((M : ℂ) + 1) * (2 * w - 1) * fM1 w - ((M : ℂ) + 1 / 2) * fM w) / ((M : ℂ) + 3 / 2)
      refine ⟨fM2, by simpa [fM2, div_eq_mul_inv] using
          (((analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).sub
              analyticOnNhd_const)).mul hfM1_an).sub
            (analyticOnNhd_const.mul hfM_an)).mul analyticOnNhd_const,
        fun w hw_b hw_s ↦ ?_⟩
      have hden := natCast_add_three_halves_ne_zero M
      have hG2 : ordinaryHypergeometric (1 / 2 - ((M + 2 : ℕ) : ℂ))
          (1 / 2 + ((M + 2 : ℕ) : ℂ)) 1 w =
          (2 * ((M : ℂ) + 1) * (1 - 2 * w) *
              ordinaryHypergeometric (1 / 2 - ((M + 1 : ℕ) : ℂ))
                (1 / 2 + ((M + 1 : ℕ) : ℂ)) 1 w -
            ((M : ℂ) + 1 / 2) *
              ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) 1 w) /
            ((M : ℂ) + 3 / 2) := (eq_div_iff hden).mpr (by
              rw [mul_comm]; exact ordinaryHypergeometric_symm_recurrence M (by simpa using hw_b))
      rw [symmGaussNat_add_two, hfM_eq w hw_b hw_s, hfM1_eq w hw_b hw_s, hG2,
        show (1 : ℂ) - 2 * (1 - w) = 2 * w - 1 by ring, show M + 1 + 2 = M + 3 by omega,
        show (-1 : ℂ) ^ (M + 3) = (-1 : ℂ) ^ (M + 1) by rw [pow_succ, pow_succ]; ring,
        show (-1 : ℂ) ^ (M + 2) = -((-1 : ℂ) ^ (M + 1)) by rw [pow_succ]; ring]
      dsimp only [fM2]; field_simp [hden]; ring
  exact fun M ↦ (hpair M).1

/-- **Logarithmic singularity at `z = 1` (DLMF 15.8.8)**: for every `m : ℤ`, there exists a
function `fReg : ℂ → ℂ` analytic on the open unit disk `Metric.ball 0 1` such that for all
`w ∈ Metric.ball 0 1 ∩ Complex.slitPlane`,
`symmGaussSlit m (1 - w) = ((-1) ^ (m + 1) / π) * log w * ₂F₁(1/2 - m, 1/2 + m; 1; w) + fReg w`.
-/
theorem exists_analyticAt_symmGaussSlit_one_sub (m : ℤ) :
    ∃ fReg : ℂ → ℂ, AnalyticOnNhd ℂ fReg (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∈ Complex.slitPlane →
        symmGaussSlit m (1 - w) =
          ((-1 : ℂ) ^ (m + 1) / (Real.pi : ℂ)) * Complex.log w *
            ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) w + fReg w := by
  obtain ⟨fReg, hfReg_an, hfReg_eq⟩ := exists_analyticAt_symmGaussNat_one_sub m.natAbs
  refine ⟨fReg, hfReg_an, fun w hw_b hw_s ↦ ?_⟩
  rw [symmGaussSlit_apply, hfReg_eq w hw_b hw_s, ordinaryHypergeometric_symm_natAbs]
  have hsign : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m.natAbs + 1) := by
    rcases Int.natAbs_eq m with hm | hm
    · conv_lhs => rw [hm]
      norm_cast
    · conv_lhs => rw [hm]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, zpow_neg, zpow_natCast,
        ← inv_pow, inv_neg, inv_one, pow_succ]
  rw [hsign]

/-- Concrete witness for the logarithmic branch-point decomposition at `m = 0` and `w = 1 / 2`. -/
theorem symmGaussLog_witness :
    ∃ fReg : ℂ → ℂ, AnalyticOnNhd ℂ fReg (Metric.ball (0 : ℂ) 1) ∧
      symmGaussSlit 0 (1 - (1 / 2 : ℂ)) =
        (-1 / (Real.pi : ℂ)) * Complex.log (1 / 2 : ℂ) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) (1 / 2 : ℂ) +
        fReg (1 / 2 : ℂ) := by
  obtain ⟨fReg, hf_an, hf_eq⟩ := exists_analyticAt_symmGaussSlit_one_sub 0
  refine ⟨fReg, hf_an, ?_⟩
  have hb : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp [Metric.mem_ball]; norm_num
  have hs : (1 / 2 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  simpa using hf_eq (1 / 2) hb hs

end Hypergeometric
