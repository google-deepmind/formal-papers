module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.MarkovStieltjes
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.ZeroWeightBounds

import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein.Prufer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sonin–Gronwall Estimates and Interior Gauss–Jacobi Weight Lower Bounds

Develops the Sonin energy Gronwall estimate along `[C₀ / n, π - C₀ / n]` for the Liouville-
normalized Jacobi function `JacobiBernstein.jacU` and derives the uniform Szegő lower bound for
interior Gauss–Jacobi quadrature weights `gaussJacobiWeight γ δ n k` (`-1 < γ`, `-1 < δ`).

## Main declarations

* `Polynomial.exists_pos_gaussJacobiWeight_lower_interior`: uniform lower bound
  `c_int * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n ≤`
  `gaussJacobiWeight γ δ n k`
  for all interior zeros satisfying `arccos (jacobiZero γ δ n k) ∈ [C₀ / n, π - C₀ / n]`.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., Amer. Math. Soc., 1975.
* P. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. **18** (1979), no. 213.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Nat Topology

namespace Polynomial

section SoninHelpers

private lemma sin_half_ge_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    θ / π ≤ Real.sin (θ / 2) := by
  have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ π / 2)
  rw [show θ / π = 2 / π * (θ / 2) by ring]
  exact h

private lemma cos_half_ge_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    (π - θ) / π ≤ Real.cos (θ / 2) := by
  have h := sin_half_ge_mul (by linarith : 0 ≤ π - θ) (by linarith : π - θ ≤ π)
  rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub] at h
  exact h

private lemma cos_mem_Ioo_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Real.cos t ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : Real.cos π < Real.cos t :=
    Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
  have h2 : Real.cos t < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  rw [Real.cos_pi] at h1
  rw [Real.cos_zero] at h2
  exact ⟨h1, h2⟩

private lemma uIcc_Ioo_subset_neg_one_one {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    Set.uIcc (-1 : ℝ) z ⊆ Set.uIcc (-1 : ℝ) 1 ∧
      Set.uIcc z 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
  have hz' : z ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self hz
  exact ⟨Set.uIcc_subset_uIcc_left hz', Set.uIcc_subset_uIcc_right hz'⟩

private lemma uIcc_Ioo_subset_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (hb : b ∈ Set.Ioo (-1 : ℝ) 1) : Set.uIcc a b ⊆ Set.uIcc (-1 : ℝ) 1 := by
  have ha' : a ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self ha
  have hb' : b ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self hb
  exact Set.uIcc_subset_uIcc ha' hb'

private lemma continuousOn_sin_cos_half_pos {a b : ℝ} (ha : 0 < a) (hb : b < π) :
    ∀ t ∈ Icc a b, t ∈ Ioo 0 π ∧ 0 < Real.sin (t / 2) ∧ 0 < Real.cos (t / 2) := by
  intro t ht
  have ht_ioo : t ∈ Ioo 0 π := ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  exact ⟨ht_ioo,
    Real.sin_pos_of_pos_of_lt_pi (half_pos ht_ioo.1) (by linarith [ht_ioo.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_ioo.1, Real.pi_pos], by linarith [ht_ioo.2]⟩⟩

private lemma continuousOn_jacPhiDeriv (A B : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < π) :
    ContinuousOn (JacobiBernstein.jacPhiDeriv A B) (Icc a b) := by
  have hsc := continuousOn_sin_cos_half_pos ha hb
  have h1 : ContinuousOn (fun t ↦ -A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3))
      (Icc a b) :=
    (continuousOn_const.mul ((continuous_cos.comp (continuous_id.div_const 2)).continuousOn)).div
      (continuousOn_const.mul (((continuous_sin.comp
        (continuous_id.div_const 2)).continuousOn).pow 3))
      fun t ht ↦ mul_ne_zero four_ne_zero (pow_ne_zero 3 (hsc t ht).2.1.ne')
  have h2 : ContinuousOn (fun t ↦ B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3))
      (Icc a b) :=
    (continuousOn_const.mul ((continuous_sin.comp (continuous_id.div_const 2)).continuousOn)).div
      (continuousOn_const.mul (((continuous_cos.comp
        (continuous_id.div_const 2)).continuousOn).pow 3))
      fun t ht ↦ mul_ne_zero four_ne_zero (pow_ne_zero 3 (hsc t ht).2.2.ne')
  exact h1.add h2

private lemma continuousOn_jacPhi (N A B : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < π) :
    ContinuousOn (JacobiBernstein.jacPhi N A B) (Icc a b) := by
  have hsc := continuousOn_sin_cos_half_pos ha hb
  have h1 : ContinuousOn (fun t ↦ A / (4 * Real.sin (t / 2) ^ 2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.mul (((continuous_sin.comp
      (continuous_id.div_const 2)).continuousOn).pow 2))
      fun t ht ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (hsc t ht).2.1.ne')
  have h2 : ContinuousOn (fun t ↦ B / (4 * Real.cos (t / 2) ^ 2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.mul (((continuous_cos.comp
      (continuous_id.div_const 2)).continuousOn).pow 2))
      fun t ht ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (hsc t ht).2.2.ne')
  exact (continuousOn_const.add h1).add h2

private lemma jacPhi_upper_bound {γ δ : ℝ} {c : ℝ} (hc : 0 < c) :
    ∃ M_hi > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (c / (n : ℝ)) (π - c / (n : ℝ)),
      JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ <
        (M_hi * (n : ℝ)) ^ 2 := by
  let K_N : ℝ := 1 + (|γ + δ + 1| + 1) / 2
  let M_A : ℝ := |1 / 4 - γ ^ 2| + 1
  let M_B : ℝ := |1 / 4 - δ ^ 2| + 1
  let M_hi : ℝ := Real.sqrt (K_N ^ 2 + (M_A + M_B) * (π / c) ^ 2 / 4 + 1)
  have hKN : 0 < K_N := by dsimp only [K_N]; positivity
  have hMA : 0 < M_A := by dsimp only [M_A]; positivity
  have hMB : 0 < M_B := by dsimp only [M_B]; positivity
  have hMhi : 0 < M_hi := Real.sqrt_pos.mpr (by positivity)
  refine ⟨M_hi, hMhi, fun n hn θ hθ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
  have hθπ : θ ≤ π := le_trans hθ.2 (by linarith [div_pos hc hn_pos])
  have hs_lo : c / (π * (n : ℝ)) ≤ Real.sin (θ / 2) := by
    calc c / (π * (n : ℝ)) = (c / (n : ℝ)) / π := by ring
      _ ≤ θ / π := div_le_div_of_nonneg_right hθ.1 Real.pi_pos.le
      _ ≤ Real.sin (θ / 2) := sin_half_ge_mul hθ0 hθπ
  have hc_lo : c / (π * (n : ℝ)) ≤ Real.cos (θ / 2) := by
    calc c / (π * (n : ℝ)) = (c / (n : ℝ)) / π := by ring
      _ ≤ (π - θ) / π := div_le_div_of_nonneg_right (by linarith [hθ.2]) Real.pi_pos.le
      _ ≤ Real.cos (θ / 2) := cos_half_ge_mul hθ0 hθπ
  have hs_pos : 0 < c / (π * (n : ℝ)) := by positivity
  have hc_sq : (c / (π * (n : ℝ))) ^ 2 ≤ Real.cos (θ / 2) ^ 2 := by nlinarith
  have hs_sq : (c / (π * (n : ℝ))) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
  have hN_abs : |(n : ℝ) + (γ + δ + 1) / 2| ≤ K_N * (n : ℝ) := by
    have h1 : |(n : ℝ) + (γ + δ + 1) / 2| ≤ (n : ℝ) + |γ + δ + 1| / 2 := by
      calc |(n : ℝ) + (γ + δ + 1) / 2| ≤ |(n : ℝ)| + |(γ + δ + 1) / 2| := abs_add_le _ _
        _ = (n : ℝ) + |γ + δ + 1| / 2 := by
          rw [abs_of_pos hn_pos, abs_div (γ + δ + 1) 2, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h2 : |γ + δ + 1| / 2 ≤ (|γ + δ + 1| + 1) / 2 * (n : ℝ) := by
      nlinarith [abs_nonneg (γ + δ + 1)]
    dsimp only [K_N]; linarith
  have hN_sq : ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 ≤ (K_N * (n : ℝ)) ^ 2 := by
    rw [← sq_abs ((n : ℝ) + (γ + δ + 1) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hN_abs 2
  have hA_bd : (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) ≤
      M_A * (π / c) ^ 2 / 4 * (n : ℝ) ^ 2 := by
    have hle1 : (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) ≤
        M_A / (4 * (c / (π * (n : ℝ))) ^ 2) := by
      calc (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2)
          ≤ |1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ M_A / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_A]; linarith) (by positivity)
        _ ≤ M_A / (4 * (c / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMA.le (by positivity) (by linarith)
    refine hle1.trans_eq ?_
    field_simp [hc.ne', Real.pi_pos.ne', hn_pos.ne']
  have hB_bd : (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) ≤
      M_B * (π / c) ^ 2 / 4 * (n : ℝ) ^ 2 := by
    have hle1 : (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) ≤
        M_B / (4 * (c / (π * (n : ℝ))) ^ 2) := by
      calc (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2)
          ≤ |1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ M_B / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_B]; linarith) (by positivity)
        _ ≤ M_B / (4 * (c / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMB.le (by positivity) (by linarith)
    refine hle1.trans_eq ?_
    field_simp [hc.ne', Real.pi_pos.ne', hn_pos.ne']
  have hPhi_eq : JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2)
        (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ =
      ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 + (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
        (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := rfl
  rw [hPhi_eq]
  have hMhi_sq : (M_hi * (n : ℝ)) ^ 2 =
      (K_N ^ 2 + (M_A + M_B) * (π / c) ^ 2 / 4 + 1) * (n : ℝ) ^ 2 := by
    rw [mul_pow]; dsimp only [M_hi]; rw [Real.sq_sqrt (by positivity)]
  have hpos_n2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  linarith

private lemma jacPhi_lower_bound {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ C₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (C₀ / (n : ℝ)) (π - C₀ / (n : ℝ)),
      ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤
        JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ := by
  let M_A : ℝ := |1 / 4 - γ ^ 2| + 1
  let M_B : ℝ := |1 / 4 - δ ^ 2| + 1
  let C₀ : ℝ := 2 * π * Real.sqrt (M_A + M_B) + 1
  have hMA : 0 < M_A := by dsimp only [M_A]; positivity
  have hMB : 0 < M_B := by dsimp only [M_B]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, fun n hn θ hθ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
  have hθπ : θ ≤ π := le_trans hθ.2 (by linarith [div_pos hC₀ hn_pos])
  have hs_lo : C₀ / (π * (n : ℝ)) ≤ Real.sin (θ / 2) := by
    calc C₀ / (π * (n : ℝ)) = (C₀ / (n : ℝ)) / π := by ring
      _ ≤ θ / π := div_le_div_of_nonneg_right hθ.1 Real.pi_pos.le
      _ ≤ Real.sin (θ / 2) := sin_half_ge_mul hθ0 hθπ
  have hc_lo : C₀ / (π * (n : ℝ)) ≤ Real.cos (θ / 2) := by
    calc C₀ / (π * (n : ℝ)) = (C₀ / (n : ℝ)) / π := by ring
      _ ≤ (π - θ) / π := div_le_div_of_nonneg_right (by linarith [hθ.2]) Real.pi_pos.le
      _ ≤ Real.cos (θ / 2) := cos_half_ge_mul hθ0 hθπ
  have hs_pos : 0 < C₀ / (π * (n : ℝ)) := by positivity
  have hs_sq : (C₀ / (π * (n : ℝ))) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
  have hc_sq : (C₀ / (π * (n : ℝ))) ^ 2 ≤ Real.cos (θ / 2) ^ 2 := by nlinarith
  have hC₀_sq : 16 * π ^ 2 * (M_A + M_B) ≤ 4 * C₀ ^ 2 := by
    have h1 : 2 * π * Real.sqrt (M_A + M_B) ≤ C₀ := by dsimp only [C₀]; linarith
    have h2 : (2 * π * Real.sqrt (M_A + M_B)) ^ 2 ≤ C₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have hA_lo : -((M_A * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) ≤
      (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) := by
    have h1 : |1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2) ≤
        M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2) := by
      calc |1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2)
          ≤ M_A / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_A]; linarith) (by positivity)
        _ ≤ M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMA.le (by positivity) (by linarith)
    have h2 : -(M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) ≤
        (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) := by
      calc -(M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2))
          ≤ -(|1 / 4 - γ ^ 2| / (4 * Real.sin (θ / 2) ^ 2)) := neg_le_neg h1
        _ = (-|1 / 4 - γ ^ 2|) / (4 * Real.sin (θ / 2) ^ 2) := (neg_div _ _).symm
        _ ≤ (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (neg_abs_le _) (by positivity)
    have h3 : -(M_A / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) =
        -((M_A * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) := by
      field_simp [hC₀.ne', Real.pi_pos.ne', hn_pos.ne']
    linarith
  have hB_lo : -((M_B * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) ≤
      (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := by
    have h1 : |1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2) ≤
        M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2) := by
      calc |1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2)
          ≤ M_B / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (by dsimp only [M_B]; linarith) (by positivity)
        _ ≤ M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hMB.le (by positivity) (by linarith)
    have h2 : -(M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) ≤
        (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := by
      calc -(M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2))
          ≤ -(|1 / 4 - δ ^ 2| / (4 * Real.cos (θ / 2) ^ 2)) := neg_le_neg h1
        _ = (-|1 / 4 - δ ^ 2|) / (4 * Real.cos (θ / 2) ^ 2) := (neg_div _ _).symm
        _ ≤ (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) :=
            div_le_div_of_nonneg_right (neg_abs_le _) (by positivity)
    have h3 : -(M_B / (4 * (C₀ / (π * (n : ℝ))) ^ 2)) =
        -((M_B * π ^ 2) / (4 * C₀ ^ 2) * (n : ℝ) ^ 2) := by
      field_simp [hC₀.ne', Real.pi_pos.ne', hn_pos.ne']
    linarith
  have hAB_sum : (M_A + M_B) * π ^ 2 / (4 * C₀ ^ 2) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hN_lo : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) + (γ + δ + 1) / 2 := by linarith
  have hN_sq : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hN_lo 2
    linarith
  have hPhi_eq : JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2)
        (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) θ =
      ((n : ℝ) + (γ + δ + 1) / 2) ^ 2 + (1 / 4 - γ ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
        (1 / 4 - δ ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := rfl
  rw [hPhi_eq]
  have hAB_mul : ((M_A * π ^ 2) / (4 * C₀ ^ 2) + (M_B * π ^ 2) / (4 * C₀ ^ 2)) * (n : ℝ) ^ 2 ≤
      (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
    have heq : (M_A * π ^ 2) / (4 * C₀ ^ 2) + (M_B * π ^ 2) / (4 * C₀ ^ 2) =
        (M_A + M_B) * π ^ 2 / (4 * C₀ ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hAB_sum (sq_nonneg _)
  nlinarith

end SoninHelpers

section SoninGronwall

private lemma integral_abs_jacPhiDeriv_div_jacPhi_le {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ C₀ > 0, ∃ B_gr > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ a b : ℝ, C₀ / (n : ℝ) ≤ a → a ≤ b → b ≤ π - C₀ / (n : ℝ) →
        (∀ t ∈ Icc a b, ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤
          JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2)
            (1 / 4 - δ ^ 2) t) ∧
        ∫ t in a..b,
          |JacobiBernstein.jacPhiDeriv (1 / 4 - γ ^ 2) (1 / 4 - δ ^ 2) t| /
            JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2)
              (1 / 4 - δ ^ 2) t ≤ B_gr := by
  obtain ⟨C₀, hC₀, hPhi_lo⟩ := jacPhi_lower_bound hγ hδ
  let A : ℝ := 1 / 4 - γ ^ 2
  let B : ℝ := 1 / 4 - δ ^ 2
  let B_gr : ℝ := (9 * π ^ 2 * (|A| + |B| + 1)) / (4 * C₀ ^ 2)
  refine ⟨C₀, hC₀, B_gr, by positivity, fun n hn a b ha_lo hab hb_hi ↦ ?_⟩
  let N : ℝ := (n : ℝ) + (γ + δ + 1) / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPhi_on : ∀ t ∈ Icc a b, ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤ JacobiBernstein.jacPhi N A B t :=
    fun t ht ↦ hPhi_lo n hn t ⟨ha_lo.trans ht.1, ht.2.trans hb_hi⟩
  refine ⟨hPhi_on, ?_⟩
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_lo
  have hb_lt : b < π := lt_of_le_of_lt hb_hi (by linarith [div_pos hC₀ hn_pos])
  have hsc_on := continuousOn_sin_cos_half_pos ha_pos hb_lt
  have hPhi_pos_on : ∀ t ∈ Icc a b, 0 < JacobiBernstein.jacPhi N A B t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hPhi_on t ht)
  let rhs : ℝ → ℝ := fun t ↦
    (9 / (n : ℝ) ^ 2) * (|A| / 4 * (Real.cos (t / 2) / Real.sin (t / 2) ^ 3) +
      |B| / 4 * (Real.sin (t / 2) / Real.cos (t / 2) ^ 3))
  let F : ℝ → ℝ := fun t ↦
    (9 / (n : ℝ) ^ 2) * (-|A| / 4 * (Real.sin (t / 2) ^ 2)⁻¹ +
      |B| / 4 * (Real.cos (t / 2) ^ 2)⁻¹)
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivAt F (rhs t) t := fun t ht ↦ by
    have hs := (hsc_on t ht).2.1
    have hc := (hsc_on t ht).2.2
    have hd_sin : HasDerivAt (fun τ ↦ Real.sin (τ / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
      ((hasDerivAt_id' t).div_const 2).sin.congr_deriv (by ring)
    have hd_cos : HasDerivAt (fun τ ↦ Real.cos (τ / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
      ((hasDerivAt_id' t).div_const 2).cos.congr_deriv (by ring)
    have hd1 : HasDerivAt (fun τ ↦ (Real.sin (τ / 2) ^ 2)⁻¹)
        (-(Real.cos (t / 2) / Real.sin (t / 2) ^ 3)) t := by
      refine ((hd_sin.pow 2).inv (pow_ne_zero 2 hs.ne')).congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp [hs.ne']; ring
    have hd2 : HasDerivAt (fun τ ↦ (Real.cos (τ / 2) ^ 2)⁻¹)
        (Real.sin (t / 2) / Real.cos (t / 2) ^ 3) t := by
      refine ((hd_cos.pow 2).inv (pow_ne_zero 2 hc.ne')).congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp [hc.ne']; ring
    refine (((hd1.const_mul (-|A| / 4)).add (hd2.const_mul (|B| / 4))).const_mul
      (9 / (n : ℝ) ^ 2)).congr_deriv ?_
    dsimp only [rhs]; ring
  have hcont_lhs : ContinuousOn (fun t ↦
      |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t) (Icc a b) :=
    (continuousOn_jacPhiDeriv A B ha_pos hb_lt).abs.div
      (continuousOn_jacPhi N A B ha_pos hb_lt) fun t ht ↦ (hPhi_pos_on t ht).ne'
  have hcont_rhs : ContinuousOn rhs (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ |A| / 4 * (Real.cos (t / 2) / Real.sin (t / 2) ^ 3))
        (Icc a b) :=
      continuousOn_const.mul (((continuous_cos.comp (continuous_id.div_const 2)).continuousOn).div
        (((continuous_sin.comp (continuous_id.div_const 2)).continuousOn).pow 3)
        fun t ht ↦ pow_ne_zero 3 (hsc_on t ht).2.1.ne')
    have h2 : ContinuousOn (fun t ↦ |B| / 4 * (Real.sin (t / 2) / Real.cos (t / 2) ^ 3))
        (Icc a b) :=
      continuousOn_const.mul (((continuous_sin.comp (continuous_id.div_const 2)).continuousOn).div
        (((continuous_cos.comp (continuous_id.div_const 2)).continuousOn).pow 3)
        fun t ht ↦ pow_ne_zero 3 (hsc_on t ht).2.2.ne')
    exact continuousOn_const.mul (h1.add h2)
  have hpw : ∀ t ∈ Icc a b,
      |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t ≤ rhs t := by
    intro t ht
    have hs := (hsc_on t ht).2.1
    have hc := (hsc_on t ht).2.2
    have hPhi := hPhi_on t ht
    have hPhi_ge : (n : ℝ) ^ 2 / 9 ≤ JacobiBernstein.jacPhi N A B t := by
      have : ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 / 9 := by ring
      linarith
    have hnum_le : |JacobiBernstein.jacPhiDeriv A B t| ≤
        |A| / 4 * (Real.cos (t / 2) / Real.sin (t / 2) ^ 3) +
          |B| / 4 * (Real.sin (t / 2) / Real.cos (t / 2) ^ 3) := by
      have heq : JacobiBernstein.jacPhiDeriv A B t =
          -A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) +
            B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3) := rfl
      have hterm1 : |-A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3)| =
          |A| / 4 * (Real.cos (t / 2) / Real.sin (t / 2) ^ 3) := by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos hc,
          abs_of_pos (by positivity : 0 < 4 * Real.sin (t / 2) ^ 3)]
        ring
      have hterm2 : |B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3)| =
          |B| / 4 * (Real.sin (t / 2) / Real.cos (t / 2) ^ 3) := by
        rw [abs_div, abs_mul, abs_of_pos hs,
          abs_of_pos (by positivity : 0 < 4 * Real.cos (t / 2) ^ 3)]
        ring
      rw [heq]
      calc |-A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3) +
              B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3)|
          ≤ |-A * Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 3)| +
              |B * Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 3)| := abs_add_le _ _
        _ = |A| / 4 * (Real.cos (t / 2) / Real.sin (t / 2) ^ 3) +
              |B| / 4 * (Real.sin (t / 2) / Real.cos (t / 2) ^ 3) := by rw [hterm1, hterm2]
    have hn2_pos : 0 < (n : ℝ) ^ 2 / 9 := by positivity
    calc |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t
        ≤ (|A| / 4 * (Real.cos (t / 2) / Real.sin (t / 2) ^ 3) +
            |B| / 4 * (Real.sin (t / 2) / Real.cos (t / 2) ^ 3)) / ((n : ℝ) ^ 2 / 9) :=
          div_le_div₀ (by positivity) hnum_le hn2_pos hPhi_ge
      _ = rhs t := by dsimp only [rhs]; ring
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hcont_lhs.intervalIntegrable_of_Icc hab) (hcont_rhs.intervalIntegrable_of_Icc hab) hpw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF_deriv t (Set.uIcc_of_le hab ▸ ht))
    (hcont_rhs.intervalIntegrable_of_Icc hab)
  rw [hftc] at hint_mono
  have hsa : C₀ / (π * (n : ℝ)) ≤ Real.sin (a / 2) := by
    calc C₀ / (π * (n : ℝ)) = (C₀ / (n : ℝ)) / π := by ring
      _ ≤ a / π := div_le_div_of_nonneg_right ha_lo Real.pi_pos.le
      _ ≤ Real.sin (a / 2) := sin_half_ge_mul ha_pos.le (le_trans hab hb_lt.le)
  have hcb : C₀ / (π * (n : ℝ)) ≤ Real.cos (b / 2) := by
    calc C₀ / (π * (n : ℝ)) = (C₀ / (n : ℝ)) / π := by ring
      _ ≤ (π - b) / π := div_le_div_of_nonneg_right (by linarith [hb_hi]) Real.pi_pos.le
      _ ≤ Real.cos (b / 2) := cos_half_ge_mul (ha_pos.le.trans hab) hb_lt.le
  have hsa_inv : (Real.sin (a / 2) ^ 2)⁻¹ ≤ ((C₀ / (π * (n : ℝ))) ^ 2)⁻¹ := by
    have hpos : 0 < C₀ / (π * (n : ℝ)) := by positivity
    exact inv_anti₀ (sq_pos_of_pos hpos) (by nlinarith)
  have hcb_inv : (Real.cos (b / 2) ^ 2)⁻¹ ≤ ((C₀ / (π * (n : ℝ))) ^ 2)⁻¹ := by
    have hpos : 0 < C₀ / (π * (n : ℝ)) := by positivity
    exact inv_anti₀ (sq_pos_of_pos hpos) (by nlinarith)
  have hsb_nn : 0 ≤ (Real.sin (b / 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hca_nn : 0 ≤ (Real.cos (a / 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hF_bd : F b - F a ≤ B_gr := by
    have hdiff : F b - F a =
        (9 / (n : ℝ) ^ 2) * (|A| / 4 * ((Real.sin (a / 2) ^ 2)⁻¹ - (Real.sin (b / 2) ^ 2)⁻¹) +
          |B| / 4 * ((Real.cos (b / 2) ^ 2)⁻¹ - (Real.cos (a / 2) ^ 2)⁻¹)) := by
      dsimp only [F]; ring
    rw [hdiff]
    have h1 : (Real.sin (a / 2) ^ 2)⁻¹ - (Real.sin (b / 2) ^ 2)⁻¹ ≤
        ((C₀ / (π * (n : ℝ))) ^ 2)⁻¹ := by linarith
    have h2 : (Real.cos (b / 2) ^ 2)⁻¹ - (Real.cos (a / 2) ^ 2)⁻¹ ≤
        ((C₀ / (π * (n : ℝ))) ^ 2)⁻¹ := by linarith
    calc (9 / (n : ℝ) ^ 2) *
          (|A| / 4 * ((Real.sin (a / 2) ^ 2)⁻¹ - (Real.sin (b / 2) ^ 2)⁻¹) +
           |B| / 4 * ((Real.cos (b / 2) ^ 2)⁻¹ - (Real.cos (a / 2) ^ 2)⁻¹))
        ≤ (9 / (n : ℝ) ^ 2) * (|A| / 4 * ((C₀ / (π * (n : ℝ))) ^ 2)⁻¹ +
            |B| / 4 * ((C₀ / (π * (n : ℝ))) ^ 2)⁻¹) := by gcongr
      _ = (9 * π ^ 2 * (|A| + |B|)) / (4 * C₀ ^ 2) := by
          field_simp [hC₀.ne', Real.pi_pos.ne', hn_pos.ne']
      _ ≤ B_gr := by
          dsimp only [B_gr]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [Real.pi_pos]
  exact hint_mono.trans hF_bd

private lemma sonin_gronwall_on_Icc {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ C₀ > 0, ∃ B_gr > 0,
      (∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc (C₀ / (n : ℝ)) (π - C₀ / (n : ℝ)),
        ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤
          JacobiBernstein.jacPhi ((n : ℝ) + (γ + δ + 1) / 2) (1 / 4 - γ ^ 2)
            (1 / 4 - δ ^ 2) t) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∀ t₁ t₂ : ℝ, C₀ / (n : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π - C₀ / (n : ℝ) →
          let A := 1 / 4 - γ ^ 2
          let B := 1 / 4 - δ ^ 2
          let N := (n : ℝ) + (γ + δ + 1) / 2
          let E : ℝ → ℝ := fun t ↦
            JacobiBernstein.jacU γ δ n t ^ 2 +
              JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t
          E t₁ ≤ E t₂ * Real.exp B_gr ∧ E t₂ ≤ E t₁ * Real.exp B_gr := by
  obtain ⟨C₀, hC₀, B_gr, hB_gr, hbd⟩ := integral_abs_jacPhiDeriv_div_jacPhi_le hγ hδ
  refine ⟨C₀, hC₀, B_gr, hB_gr, fun n hn t ht ↦
    (hbd n hn t t ht.1 le_rfl ht.2).1 t ⟨le_rfl, le_rfl⟩, fun n hn t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_⟩
  dsimp only
  let A : ℝ := 1 / 4 - γ ^ 2
  let B : ℝ := 1 / 4 - δ ^ 2
  let N : ℝ := (n : ℝ) + (γ + δ + 1) / 2
  let E : ℝ → ℝ := fun t ↦
    JacobiBernstein.jacU γ δ n t ^ 2 +
      JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t
  obtain ⟨hPhi_on, hint_B⟩ := hbd n hn t₁ t₂ ht₁ ht₁₂ ht₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by positivity) ht₁
  have ht₂_lt : t₂ < π := lt_of_le_of_lt ht₂ (by linarith [div_pos hC₀ hn_pos])
  have hsc_on := continuousOn_sin_cos_half_pos ht₁_pos ht₂_lt
  have hPhi_pos : ∀ t ∈ Icc t₁ t₂, 0 < JacobiBernstein.jacPhi N A B t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hPhi_on t ht)
  have hE_nn : ∀ t ∈ Icc t₁ t₂, 0 ≤ E t := fun t ht ↦
    add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hPhi_pos t ht).le)
  have hE_deriv : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt E (-JacobiBernstein.jacPhiDeriv A B t / JacobiBernstein.jacPhi N A B t ^ 2 *
        JacobiBernstein.jacUDeriv γ δ n t ^ 2) t := fun t ht ↦ by
    have hU := JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (hsc_on t ht).1
    exact JacobiBernstein.hasDerivAt_soninEnergy hU.1 hU.2
      (JacobiBernstein.hasDerivAt_jacPhi N A B (hsc_on t ht).1) (hPhi_pos t ht)
  have h_eps : ∀ ε : ℝ, 0 < ε →
      E t₁ + ε ≤ (E t₂ + ε) * Real.exp B_gr ∧ E t₂ + ε ≤ (E t₁ + ε) * Real.exp B_gr := by
    intro ε hε
    let L : ℝ → ℝ := fun t ↦ Real.log (E t + ε)
    let L' : ℝ → ℝ := fun t ↦
      (-JacobiBernstein.jacPhiDeriv A B t / JacobiBernstein.jacPhi N A B t ^ 2 *
        JacobiBernstein.jacUDeriv γ δ n t ^ 2) / (E t + ε)
    have hEε_pos : ∀ t ∈ Icc t₁ t₂, 0 < E t + ε := fun t ht ↦ by linarith [hE_nn t ht]
    have hL_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivAt L (L' t) t := fun t ht ↦
      ((hE_deriv t ht).add_const ε).log (hEε_pos t ht).ne'
    have hL'_cont : ContinuousOn L' (Icc t₁ t₂) := by
      have h1 := continuousOn_jacPhiDeriv A B ht₁_pos ht₂_lt
      have h2 := continuousOn_jacPhi N A B ht₁_pos ht₂_lt
      have h3 : ContinuousOn (JacobiBernstein.jacUDeriv γ δ n) (Icc t₁ t₂) := fun t ht ↦
        ContinuousAt.continuousWithinAt
          ((JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (hsc_on t ht).1).2).continuousAt
      have hEd_cont := (h1.neg.div (h2.pow 2)
        fun t ht ↦ pow_ne_zero 2 (hPhi_pos t ht).ne').mul (h3.pow 2)
      have hE_c : ContinuousOn E (Icc t₁ t₂) := fun t ht ↦
        ContinuousAt.continuousWithinAt (hE_deriv t ht).continuousAt
      have hE_cont : ContinuousOn (fun t ↦ E t + ε) (Icc t₁ t₂) := hE_c.add continuousOn_const
      exact hEd_cont.div hE_cont fun t ht ↦ (hEε_pos t ht).ne'
    have hL_ftc : L t₂ - L t₁ = ∫ t in t₁..t₂, L' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hL_deriv t (Set.uIcc_of_le ht₁₂ ▸ ht))
        (hL'_cont.intervalIntegrable_of_Icc ht₁₂)).symm
    have hL'_bd : ∀ t ∈ Icc t₁ t₂,
        |L' t| ≤ |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t := by
      intro t ht
      have hPhi_p := hPhi_pos t ht
      have hEε_p := hEε_pos t ht
      have hratio_le : JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t ≤
          E t + ε := by
        dsimp only [E]; linarith [sq_nonneg (JacobiBernstein.jacU γ δ n t)]
      have hL'_eq : |L' t| =
          (|JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t) *
            ((JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t) /
              (E t + ε)) := by
        dsimp only [L']
        rw [abs_div, abs_mul, abs_div, abs_neg,
          abs_of_pos (sq_pos_of_pos hPhi_p),
          abs_of_nonneg (sq_nonneg (JacobiBernstein.jacUDeriv γ δ n t)),
          abs_of_pos hEε_p]
        field_simp [hPhi_p.ne', hEε_p.ne']
      rw [hL'_eq]
      have hfrac_le : (JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t) /
          (E t + ε) ≤ 1 := (div_le_one hEε_p).mpr hratio_le
      have hfac_nn : 0 ≤ |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t :=
        div_nonneg (abs_nonneg _) hPhi_p.le
      calc (|JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t) *
            ((JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t) /
              (E t + ε))
          ≤ (|JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t) * 1 :=
            mul_le_mul_of_nonneg_left hfrac_le hfac_nn
        _ = |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t := mul_one _
    have hint_abs_L' : IntervalIntegrable (fun t ↦ |L' t|) volume t₁ t₂ :=
      (ContinuousOn.abs hL'_cont).intervalIntegrable_of_Icc ht₁₂
    have hint_phi_abs : IntervalIntegrable (fun t ↦
        |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t) volume t₁ t₂ :=
      ((continuousOn_jacPhiDeriv A B ht₁_pos ht₂_lt).abs.div
        (continuousOn_jacPhi N A B ht₁_pos ht₂_lt)
        fun t ht ↦ (hPhi_pos t ht).ne').intervalIntegrable_of_Icc ht₁₂
    have habs_int : |L t₂ - L t₁| ≤ B_gr := by
      rw [hL_ftc]
      calc |∫ t in t₁..t₂, L' t|
          ≤ ∫ t in t₁..t₂, |L' t| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := L') ht₁₂
        _ ≤ ∫ t in t₁..t₂,
              |JacobiBernstein.jacPhiDeriv A B t| / JacobiBernstein.jacPhi N A B t :=
            intervalIntegral.integral_mono_on ht₁₂ hint_abs_L' hint_phi_abs hL'_bd
        _ ≤ B_gr := hint_B
    have hlog1 : L t₁ - L t₂ ≤ B_gr := (abs_sub_le_iff.mp habs_int).2
    have hlog2 : L t₂ - L t₁ ≤ B_gr := (abs_sub_le_iff.mp habs_int).1
    have hp1 := hEε_pos t₁ (left_mem_Icc.mpr ht₁₂)
    have hp2 := hEε_pos t₂ (right_mem_Icc.mpr ht₁₂)
    have hexp1 : (E t₁ + ε) / (E t₂ + ε) ≤ Real.exp B_gr := by
      rw [← Real.exp_log hp1, ← Real.exp_log hp2, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr hlog1
    have hexp2 : (E t₂ + ε) / (E t₁ + ε) ≤ Real.exp B_gr := by
      rw [← Real.exp_log hp2, ← Real.exp_log hp1, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr hlog2
    exact ⟨((div_le_iff₀ hp2).mp hexp1).trans_eq (mul_comm _ _),
      ((div_le_iff₀ hp1).mp hexp2).trans_eq (mul_comm _ _)⟩
  have hlim_le : ∀ X Y M : ℝ, 0 < M → (∀ ε > 0, X + ε ≤ (Y + ε) * M) → X ≤ Y * M := by
    intro X Y M hM hspec
    by_contra hlt
    push Not at hlt
    have hε : 0 < (X - Y * M) / (2 * M) := by positivity
    have h1 := hspec _ hε
    have h2 : (X - Y * M) / (2 * M) * M = (X - Y * M) / 2 := by field_simp [hM.ne']
    linarith
  exact ⟨hlim_le (E t₁) (E t₂) (Real.exp B_gr) (Real.exp_pos _) (fun ε hε ↦ (h_eps ε hε).1),
    hlim_le (E t₂) (E t₁) (Real.exp B_gr) (Real.exp_pos _) (fun ε hε ↦ (h_eps ε hε).2)⟩

private lemma exists_pos_arccos_jacobiZero_subinterval {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ N_sub : ℕ, 2 ≤ N_sub ∧ ∀ n : ℕ, N_sub ≤ n →
      ∃ a ∈ Icc (C₀ / (n : ℝ)) (π / 4), ∃ b ∈ Icc (3 * π / 4) (π - C₀ / (n : ℝ)),
        (jacobiPoly ℝ γ δ n).eval (Real.cos a) = 0 ∧
        (jacobiPoly ℝ γ δ n).eval (Real.cos b) = 0 := by
  obtain ⟨_, _, Cθ, _, hθ_bd⟩ := exists_pos_arccos_jacobiZero_bounds hγ hδ
  let N_sub : ℕ := max 2 (Nat.ceil (8 * (C₀ + Cθ) / π) + 1)
  have hN_ge : 2 ≤ N_sub := le_max_left _ _
  have hN_b : 8 * (C₀ + Cθ) / π ≤ (N_sub : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 2 _)))
  refine ⟨N_sub, hN_ge, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum_bd : (C₀ + Cθ) / (n : ℝ) ≤ π / 8 := by
    have h1 : 8 * (C₀ + Cθ) / π ≤ (n : ℝ) := hN_b.trans (by exact_mod_cast hn)
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : 8 * (C₀ + Cθ) ≤ (n : ℝ) * π := (div_le_iff₀ Real.pi_pos).mp h1
    linarith
  have hC₀_bd : C₀ / (n : ℝ) ≤ π / 8 :=
    (div_le_div_of_nonneg_right (by linarith : C₀ ≤ C₀ + Cθ) hn_pos.le).trans hsum_bd
  have hCθ_bd : Cθ / (n : ℝ) ≤ π / 8 :=
    (div_le_div_of_nonneg_right (by linarith : Cθ ≤ C₀ + Cθ) hn_pos.le).trans hsum_bd
  let θ : Fin n → ℝ := fun k ↦ Real.arccos (jacobiZero γ δ n k)
  have hθ_eval : ∀ k : Fin n, (jacobiPoly ℝ γ δ n).eval (Real.cos (θ k)) = 0 := fun k ↦ by
    have hx := jacobiZero_mem_Ioo hγ hδ n k
    rw [Real.cos_arccos hx.1.le hx.2.le, eval_jacobiZero hγ hδ n k]
  let k_last : Fin n := ⟨n - 1, by omega⟩
  let k_first : Fin n := ⟨0, by omega⟩
  have hθ_first : π - Cθ / (n : ℝ) ≤ θ k_first := by
    have h := (hθ_bd n hn1).2.2.1
    rw [jacobiSmallestZero_def] at h
    simp only [show 0 < n by omega, ↓reduceDIte] at h
    dsimp only [θ, k_first]; linarith
  have hθ_last : θ k_last ≤ Cθ / (n : ℝ) := by
    have h := (hθ_bd n hn1).2.1
    rw [jacobiLargestZero_def] at h
    simp only [show 0 < n by omega, ↓reduceDIte] at h
    exact h
  let S_a : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ C₀ / (n : ℝ) ≤ θ k)
  have hS_a_ne : S_a.Nonempty :=
    ⟨k_first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [Real.pi_pos]⟩⟩
  let ka : Fin n := S_a.max' hS_a_ne
  have hka_lo : C₀ / (n : ℝ) ≤ θ ka := (Finset.mem_filter.mp (Finset.max'_mem S_a hS_a_ne)).2
  have hka_hi : θ ka ≤ π / 4 := by
    by_cases hlast : ka.val + 1 = n
    · have heq : ka = k_last := Fin.ext (by dsimp [k_last]; omega)
      rw [heq]; linarith [Real.pi_pos]
    · have hlt : ka.val + 1 < n := by have := ka.isLt; omega
      let kap1 : Fin n := ⟨ka.val + 1, hlt⟩
      have hnot : kap1 ∉ S_a := fun hmem ↦ by
        have hle : kap1 ≤ ka := Finset.le_max' S_a kap1 hmem
        change ka.val + 1 ≤ ka.val at hle; omega
      simp only [S_a, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hgap : θ ka - θ kap1 ≤ Cθ / (n : ℝ) := ((hθ_bd n hn1).2.2.2 ka hlt).2
      linarith
  let S_b : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ θ k ≤ π - C₀ / (n : ℝ))
  have hS_b_ne : S_b.Nonempty :=
    ⟨k_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [Real.pi_pos]⟩⟩
  let kb : Fin n := S_b.min' hS_b_ne
  have hkb_hi : θ kb ≤ π - C₀ / (n : ℝ) := (Finset.mem_filter.mp (Finset.min'_mem S_b hS_b_ne)).2
  have hkb_lo : 3 * π / 4 ≤ θ kb := by
    by_cases hk0 : kb.val = 0
    · have heq : kb = k_first := Fin.ext hk0
      rw [heq]; linarith [Real.pi_pos]
    · have hpos : 0 < kb.val := by omega
      let kbm1 : Fin n := ⟨kb.val - 1, by omega⟩
      have hnot : kbm1 ∉ S_b := fun hmem ↦ by
        have hle : kb ≤ kbm1 := Finset.min'_le S_b kbm1 hmem
        change kb.val ≤ kb.val - 1 at hle; omega
      simp only [S_b, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hk_eq : (⟨kbm1.val + 1, by change kb.val - 1 + 1 < n; omega⟩ : Fin n) = kb := by
        ext; dsimp [kbm1]; omega
      have hgap : θ kbm1 - θ kb ≤ Cθ / (n : ℝ) := by
        have h := ((hθ_bd n hn1).2.2.2 kbm1 (by change kb.val - 1 + 1 < n; omega)).2
        rwa [hk_eq] at h
      linarith
  exact ⟨θ ka, ⟨hka_lo, hka_hi⟩, θ kb, ⟨hkb_lo, hkb_hi⟩, hθ_eval ka, hθ_eval kb⟩

private lemma jacU_sq_integral_le {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 ≤
      2 ^ (-(γ + δ + 1)) * jacobiNormSq γ δ n := by
  have hsc_on := continuousOn_sin_cos_half_pos ha hb
  have hcont_P : ContinuousOn (fun x : ℝ ↦
      jacobiWeight γ δ x * ((jacobiPoly ℝ γ δ n).eval x) ^ 2)
      (Set.uIcc (Real.cos b) (Real.cos a)) := by
    have ha' := cos_mem_Ioo_of_mem_Ioo ⟨ha, hab.trans_lt hb⟩
    have hb' := cos_mem_Ioo_of_mem_Ioo ⟨ha.trans_le hab, hb⟩
    have hsub : Set.uIcc (Real.cos b) (Real.cos a) ⊆ Set.Ioo (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (Real.cos_le_cos_of_nonneg_of_le_pi ha.le hb.le hab)]
      exact fun _ hx ↦ ⟨lt_of_lt_of_le hb'.1 hx.1, lt_of_le_of_lt hx.2 ha'.2⟩
    have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ γ) (Set.Ioo (-1 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦ by
        left; dsimp only [Pi.sub_apply, id_eq]; linarith [hx.2]
    have h2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ δ) (Set.Ioo (-1 : ℝ) 1) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦ by
        left; dsimp only [Pi.add_apply, id_eq]; linarith [hx.1]
    have hw : ContinuousOn (jacobiWeight γ δ) (Set.Ioo (-1 : ℝ) 1) := by
      have heq : (fun x : ℝ ↦ (1 - x) ^ γ * (1 + x) ^ δ) = jacobiWeight γ δ := by
        ext x; simp [jacobiWeight_def]
      rw [← heq]
      exact h1.mul h2
    exact (hw.mono hsub).mul (((jacobiPoly ℝ γ δ n).continuous.pow 2).continuousOn)
  have hU_eq : ∀ t ∈ Icc a b, JacobiBernstein.jacU γ δ n t ^ 2 =
      2 ^ (-(γ + δ + 1)) * (jacobiWeight γ δ (Real.cos t) *
        ((jacobiPoly ℝ γ δ n).eval (Real.cos t)) ^ 2 * Real.sin t) := by
    intro t ht
    have hs := (hsc_on t ht).2.1
    have hc := (hsc_on t ht).2.2
    have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
    have h1mc' : Real.sin (t / 2) ^ 2 = 2⁻¹ * (1 - Real.cos t) := by
      have h := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h; linarith
    have h1pc' : Real.cos (t / 2) ^ 2 = 2⁻¹ * (1 + Real.cos t) := by
      have h := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h; linarith
    have h2pos : (0 : ℝ) < 2 := two_pos
    have hsin_pow : Real.sin (t / 2) ^ (2 * γ) = 2 ^ (-γ) * (1 - Real.cos t) ^ γ := by
      calc Real.sin (t / 2) ^ (2 * γ)
          = (Real.sin (t / 2) ^ (2 : ℕ)) ^ γ := by
            rw [← Real.rpow_natCast (Real.sin (t / 2)) 2, ← Real.rpow_mul hs.le]; norm_num
        _ = (2⁻¹ * (1 - Real.cos t)) ^ γ := by rw [h1mc']
        _ = 2 ^ (-γ) * (1 - Real.cos t) ^ γ := by
            rw [Real.mul_rpow (by positivity) (sub_nonneg.mpr (Real.cos_le_one t)),
              ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul h2pos.le, neg_one_mul]
    have hcos_pow : Real.cos (t / 2) ^ (2 * δ) = 2 ^ (-δ) * (1 + Real.cos t) ^ δ := by
      calc Real.cos (t / 2) ^ (2 * δ)
          = (Real.cos (t / 2) ^ (2 : ℕ)) ^ δ := by
            rw [← Real.rpow_natCast (Real.cos (t / 2)) 2, ← Real.rpow_mul hc.le]; norm_num
        _ = (2⁻¹ * (1 + Real.cos t)) ^ δ := by rw [h1pc']
        _ = 2 ^ (-δ) * (1 + Real.cos t) ^ δ := by
            rw [Real.mul_rpow (by positivity) (by linarith [Real.neg_one_le_cos t]),
              ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul h2pos.le, neg_one_mul]
    have hU_sq : JacobiBernstein.jacU γ δ n t ^ 2 =
        Real.sin (t / 2) ^ (2 * γ + 1) * Real.cos (t / 2) ^ (2 * δ + 1) *
          ((jacobiPoly ℝ γ δ n).eval (Real.cos t)) ^ 2 := by
      have h : JacobiBernstein.jacU γ δ n t =
          Real.sin (t / 2) ^ (γ + 1 / 2) * Real.cos (t / 2) ^ (δ + 1 / 2) *
            (jacobiPoly ℝ γ δ n).eval (Real.cos t) := rfl
      have h1 : (Real.sin (t / 2) ^ (γ + 1 / 2)) ^ 2 = Real.sin (t / 2) ^ (2 * γ + 1) := by
        rw [← Real.rpow_natCast (Real.sin (t / 2) ^ (γ + 1 / 2)) 2, ← Real.rpow_mul hs.le]
        congr 1; push_cast; ring
      have h2 : (Real.cos (t / 2) ^ (δ + 1 / 2)) ^ 2 = Real.cos (t / 2) ^ (2 * δ + 1) := by
        rw [← Real.rpow_natCast (Real.cos (t / 2) ^ (δ + 1 / 2)) 2, ← Real.rpow_mul hc.le]
        congr 1; push_cast; ring
      rw [h, mul_pow, mul_pow, h1, h2]
    rw [hU_sq, Real.rpow_add hs, Real.rpow_one, Real.rpow_add hc, Real.rpow_one,
      hsin_pow, hcos_pow, jacobiWeight_def]
    have h2sum : (2 : ℝ) ^ (-(γ + δ + 1)) = 2 ^ (-γ) * 2 ^ (-δ) * 2⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      congr 1; ring
    rw [h2sum, hsin2]
    ring
  have hsub_cos :
      ∫ t in a..b, jacobiWeight γ δ (Real.cos t) * ((jacobiPoly ℝ γ δ n).eval (Real.cos t)) ^ 2 *
        Real.sin t =
      ∫ x in (Real.cos b)..(Real.cos a),
        jacobiWeight γ δ x * ((jacobiPoly ℝ γ δ n).eval x) ^ 2 := by
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.cos (-Real.sin t) t := fun t _ ↦
      Real.hasDerivAt_cos t
    have hcont_sin : ContinuousOn (fun t ↦ -Real.sin t) (Set.uIcc a b) :=
      continuous_sin.neg.continuousOn
    have himg : Set.MapsTo Real.cos (Set.uIcc a b) (Set.uIcc (Real.cos b) (Real.cos a)) := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      rw [Set.uIcc_of_le (Real.cos_le_cos_of_nonneg_of_le_pi ha.le hb.le hab)]
      exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (ha.le.trans ht.1) hb.le ht.2,
        Real.cos_le_cos_of_nonneg_of_le_pi ha.le (ht.2.trans hb.le) ht.1⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_sin
      (hcont_P.mono himg.image_subset)
    have hcomp' :
        ∫ t in a..b, jacobiWeight γ δ (Real.cos t) *
          ((jacobiPoly ℝ γ δ n).eval (Real.cos t)) ^ 2 * (-Real.sin t) =
        ∫ x in (Real.cos a)..(Real.cos b),
          jacobiWeight γ δ x * ((jacobiPoly ℝ γ δ n).eval x) ^ 2 :=
      hcomp
    rw [intervalIntegral.integral_symm (Real.cos a) (Real.cos b), ← hcomp',
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hle_full :
      ∫ x in (Real.cos b)..(Real.cos a),
        jacobiWeight γ δ x * ((jacobiPoly ℝ γ δ n).eval x) ^ 2 ≤
      jacobiNormSq γ δ n := by
    have ha_mem := cos_mem_Ioo_of_mem_Ioo ⟨ha, hab.trans_lt hb⟩
    have hb_mem := cos_mem_Ioo_of_mem_Ioo ⟨ha.trans_le hab, hb⟩
    let g : ℝ → ℝ := fun x ↦ jacobiWeight γ δ x * ((jacobiPoly ℝ γ δ n).eval x) ^ 2
    have hg_int : IntervalIntegrable g volume (-1) 1 := by
      have h := intervalIntegrable_jacobiWeight_mul hγ hδ
        (((jacobiPoly ℝ γ δ n).continuous.pow 2).continuousOn)
      exact ⟨h.1.congr_fun (fun x _ ↦ by simp [g, jacobiWeight_def]) measurableSet_Ioc,
        h.2.congr_fun (fun x _ ↦ by simp [g, jacobiWeight_def]) measurableSet_Ioc⟩
    have hg1 : IntervalIntegrable g volume (-1) (Real.cos b) :=
      hg_int.mono_set (uIcc_Ioo_subset_neg_one_one hb_mem).1
    have hg2 : IntervalIntegrable g volume (Real.cos b) (Real.cos a) :=
      hg_int.mono_set (uIcc_Ioo_subset_Ioo hb_mem ha_mem)
    have hg3 : IntervalIntegrable g volume (Real.cos a) 1 :=
      hg_int.mono_set (uIcc_Ioo_subset_neg_one_one ha_mem).2
    have hsplit1 : ∫ x in (-1 : ℝ)..(Real.cos a), g x =
        (∫ x in (-1 : ℝ)..(Real.cos b), g x) + (∫ x in (Real.cos b)..(Real.cos a), g x) :=
      (intervalIntegral.integral_add_adjacent_intervals hg1 hg2).symm
    have hsplit2 : ∫ x in (-1 : ℝ)..1, g x =
        (∫ x in (-1 : ℝ)..(Real.cos a), g x) + (∫ x in (Real.cos a)..1, g x) :=
      (intervalIntegral.integral_add_adjacent_intervals (hg1.trans hg2) hg3).symm
    have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..(Real.cos b), g x :=
      intervalIntegral.integral_nonneg hb_mem.1.le fun x hx ↦
        mul_nonneg (jacobiWeight_nonneg γ δ ⟨hx.1, hx.2.trans hb_mem.2.le⟩) (sq_nonneg _)
    have hnn3 : 0 ≤ ∫ x in (Real.cos a)..1, g x :=
      intervalIntegral.integral_nonneg ha_mem.2.le fun x hx ↦
        mul_nonneg (jacobiWeight_nonneg γ δ ⟨ha_mem.1.le.trans hx.1, hx.2⟩) (sq_nonneg _)
    have hnorm : ∫ x in (-1 : ℝ)..1, g x = jacobiNormSq γ δ n := (jacobiNormSq_def γ δ n).symm
    linarith
  have hcongr : ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 =
      2 ^ (-(γ + δ + 1)) *
        ∫ t in a..b, jacobiWeight γ δ (Real.cos t) *
          ((jacobiPoly ℝ γ δ n).eval (Real.cos t)) ^ 2 * Real.sin t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    exact hU_eq t ht
  rw [hcongr, hsub_cos]
  exact mul_le_mul_of_nonneg_left hle_full (Real.rpow_pos_of_pos two_pos _).le

/-- **Uniform interior lower bound for Gauss–Jacobi quadrature weights** via the Sonin–Gronwall
estimate: for `-1 < γ` and `-1 < δ`, there exist `C₀ > 0`, `N_int ≥ 2`, and `c_int > 0` such that
for all `n ≥ N_int` and every `k : Fin n` with `arccos (jacobiZero γ δ n k) ∈ [C₀ / n, π - C₀ / n]`,
`c_int * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n ≤ gaussJacobiWeight γ δ n k`.
-/
theorem exists_pos_gaussJacobiWeight_lower_interior {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ C₀ > 0, ∃ N_int : ℕ, 2 ≤ N_int ∧ ∃ c_int > 0,
      ∀ n : ℕ, N_int ≤ n → ∀ k : Fin n,
        Real.arccos (jacobiZero γ δ n k) ∈ Icc (C₀ / (n : ℝ)) (π - C₀ / (n : ℝ)) →
          c_int * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) ≤
            gaussJacobiWeight γ δ n k := by
  obtain ⟨C₀, hC₀, B_gr, hB_gr, hPhi_lo, hgron⟩ := sonin_gronwall_on_Icc hγ hδ
  obtain ⟨M_hi, hM_hi, hPhi_hi⟩ := jacPhi_upper_bound (γ := γ) (δ := δ) hC₀
  obtain ⟨N_sub, hN_sub, hsub⟩ := exists_pos_arccos_jacobiZero_subinterval hγ hδ C₀ hC₀
  obtain ⟨c_h, hc_h, C_h, hC_h, hnorm⟩ := exists_pos_jacobiNormSq_bounds hγ hδ
  let N_int : ℕ := max N_sub (Nat.ceil (8 * C₀ / π) + 1 + Nat.ceil (|γ + δ + 1| + 1))
  have hN_ge : 2 ≤ N_int := hN_sub.trans (le_max_left _ _)
  let K_int : ℝ := (1 + 9 * M_hi ^ 2) * 2 ^ (-(γ + δ + 1)) * C_h
  let C_E : ℝ := 2 * Real.exp B_gr * K_int / π
  let c_int : ℝ := 2 ^ (-(γ + δ + 1)) * c_h / (M_hi ^ 2 * (Real.exp B_gr * C_E))
  refine ⟨C₀, hC₀, N_int, hN_ge, c_int, by positivity, fun n hn k hθ_mem ↦ ?_⟩
  have hn_sub : N_sub ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN_sub.trans hn_sub
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hC₀_le : C₀ / (n : ℝ) ≤ π / 8 := by
    have h1 : 8 * C₀ / π ≤ (n : ℝ) := by
      have hceil : 8 * C₀ / π ≤ (Nat.ceil (8 * C₀ / π) + 1 : ℕ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hnat : Nat.ceil (8 * C₀ / π) + 1 ≤ n := by
        have hle : Nat.ceil (8 * C₀ / π) + 1 + Nat.ceil (|γ + δ + 1| + 1) ≤ N_int :=
          le_max_right _ _
        omega
      exact hceil.trans (by exact_mod_cast hnat)
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : 8 * C₀ ≤ (n : ℝ) * π := (div_le_iff₀ Real.pi_pos).mp h1
    linarith
  have hN_den_ge : (n : ℝ) ≤ 2 * (n : ℝ) + γ + δ + 1 := by
    have hceil : |γ + δ + 1| ≤ (n : ℝ) := by
      have h1 : |γ + δ + 1| + 1 ≤ (Nat.ceil (|γ + δ + 1| + 1) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (|γ + δ + 1| + 1) ≤ n := by
        have hle : Nat.ceil (8 * C₀ / π) + 1 + Nat.ceil (|γ + δ + 1| + 1) ≤ N_int :=
          le_max_right _ _
        omega
      linarith [show (Nat.ceil (|γ + δ + 1| + 1) : ℝ) ≤ n from by exact_mod_cast hnat]
    linarith [neg_abs_le (γ + δ + 1)]
  obtain ⟨a, ha, b, hb, ha_root, hb_root⟩ := hsub n hn_sub
  have ha_lo : C₀ / (n : ℝ) ≤ a := ha.1
  have hb_hi : b ≤ π - C₀ / (n : ℝ) := hb.2
  have hab : a ≤ b := (ha.2.trans (by linarith [Real.pi_pos] : π / 4 ≤ 3 * π / 4)).trans hb.1
  have hba_len : π / 2 ≤ b - a := by linarith [ha.2, hb.1]
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_lo
  have hb_lt : b < π := lt_of_le_of_lt hb_hi (by linarith [div_pos hC₀ hn_pos])
  let A : ℝ := 1 / 4 - γ ^ 2
  let B : ℝ := 1 / 4 - δ ^ 2
  let N : ℝ := (n : ℝ) + (γ + δ + 1) / 2
  let E : ℝ → ℝ := fun t ↦
    JacobiBernstein.jacU γ δ n t ^ 2 +
      JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t
  have hPhi_on : ∀ t ∈ Icc a b, ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤ JacobiBernstein.jacPhi N A B t :=
    fun t ht ↦ hPhi_lo n hn1 t ⟨ha_lo.trans ht.1, ht.2.trans hb_hi⟩
  have hsc_on := continuousOn_sin_cos_half_pos ha_pos hb_lt
  have hPhi_pos : ∀ t ∈ Icc a b, 0 < JacobiBernstein.jacPhi N A B t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hPhi_on t ht)
  have hPhi_hi_on : ∀ t ∈ Icc a b, JacobiBernstein.jacPhi N A B t ≤ (M_hi * (n : ℝ)) ^ 2 :=
    fun t ht ↦ (hPhi_hi n hn1 t ⟨ha_lo.trans ht.1, ht.2.trans hb_hi⟩).le
  have hcont_U : ContinuousOn (JacobiBernstein.jacU γ δ n) (Icc a b) := fun t ht ↦
    ContinuousAt.continuousWithinAt
      ((JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (hsc_on t ht).1).1).continuousAt
  have hcont_Ud : ContinuousOn (JacobiBernstein.jacUDeriv γ δ n) (Icc a b) := fun t ht ↦
    ContinuousAt.continuousWithinAt
      ((JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (hsc_on t ht).1).2).continuousAt
  have hcont_Phi : ContinuousOn (JacobiBernstein.jacPhi N A B) (Icc a b) :=
    continuousOn_jacPhi N A B ha_pos hb_lt
  have hIBP : ∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 =
      ∫ t in a..b, JacobiBernstein.jacPhi N A B t * JacobiBernstein.jacU γ δ n t ^ 2 := by
    have hderiv : ∀ t ∈ Icc a b,
        HasDerivAt (fun τ ↦ JacobiBernstein.jacU γ δ n τ * JacobiBernstein.jacUDeriv γ δ n τ)
          (JacobiBernstein.jacUDeriv γ δ n t ^ 2 -
            JacobiBernstein.jacPhi N A B t * JacobiBernstein.jacU γ δ n t ^ 2) t := fun t ht ↦ by
      have hU := JacobiBernstein.hasDerivAt_jacU_and_ode γ δ n (hsc_on t ht).1
      exact (hU.1.mul hU.2).congr_deriv (by ring)
    have hint_diff : IntervalIntegrable (fun t ↦ JacobiBernstein.jacUDeriv γ δ n t ^ 2 -
        JacobiBernstein.jacPhi N A B t * JacobiBernstein.jacU γ δ n t ^ 2) volume a b :=
      ((hcont_Ud.pow 2).sub (hcont_Phi.mul (hcont_U.pow 2))).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (Set.uIcc_of_le hab ▸ ht)) hint_diff
    have hUa : JacobiBernstein.jacU γ δ n a = 0 := by
      have hU : JacobiBernstein.jacU γ δ n a =
          Real.sin (a / 2) ^ (γ + 1 / 2) * Real.cos (a / 2) ^ (δ + 1 / 2) *
            (jacobiPoly ℝ γ δ n).eval (Real.cos a) := rfl
      rw [hU, ha_root, mul_zero]
    have hUb : JacobiBernstein.jacU γ δ n b = 0 := by
      have hU : JacobiBernstein.jacU γ δ n b =
          Real.sin (b / 2) ^ (γ + 1 / 2) * Real.cos (b / 2) ^ (δ + 1 / 2) *
            (jacobiPoly ℝ γ δ n).eval (Real.cos b) := rfl
      rw [hU, hb_root, mul_zero]
    rw [hUa, hUb, zero_mul, zero_mul, sub_zero] at hftc
    have hint1 : IntervalIntegrable (fun t ↦ JacobiBernstein.jacUDeriv γ δ n t ^ 2) volume a b :=
      (hcont_Ud.pow 2).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun t ↦
        JacobiBernstein.jacPhi N A B t * JacobiBernstein.jacU γ δ n t ^ 2) volume a b :=
      (hcont_Phi.mul (hcont_U.pow 2)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    linarith
  have hU_sq_bd := jacU_sq_integral_le hγ hδ n ha_pos hab hb_lt
  have hnorm_hi := (hnorm n hn1).2
  have hnorm_lo := (hnorm n hn1).1
  have hU_int_bd : ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 ≤
      2 ^ (-(γ + δ + 1)) * C_h / (n : ℝ) := by
    calc ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2
        ≤ 2 ^ (-(γ + δ + 1)) * jacobiNormSq γ δ n := hU_sq_bd
      _ ≤ 2 ^ (-(γ + δ + 1)) * (C_h / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_hi (Real.rpow_pos_of_pos two_pos _).le
      _ = 2 ^ (-(γ + δ + 1)) * C_h / (n : ℝ) := by ring
  have hE_int_bd : ∫ t in a..b, E t ≤ K_int / (n : ℝ) := by
    have hint_U2 : IntervalIntegrable (fun t ↦ JacobiBernstein.jacU γ δ n t ^ 2) volume a b :=
      (hcont_U.pow 2).intervalIntegrable_of_Icc hab
    have hint_Ud2 : IntervalIntegrable (fun t ↦ JacobiBernstein.jacUDeriv γ δ n t ^ 2)
        volume a b := (hcont_Ud.pow 2).intervalIntegrable_of_Icc hab
    have hint_PhiU2 : IntervalIntegrable (fun t ↦
        JacobiBernstein.jacPhi N A B t * JacobiBernstein.jacU γ δ n t ^ 2) volume a b :=
      (hcont_Phi.mul (hcont_U.pow 2)).intervalIntegrable_of_Icc hab
    have hint_div : IntervalIntegrable (fun t ↦
        JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t) volume a b :=
      ((hcont_Ud.pow 2).div hcont_Phi fun t ht ↦ (hPhi_pos t ht).ne').intervalIntegrable_of_Icc hab
    have h1 : ∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t ≤
        (9 / (n : ℝ) ^ 2) * ∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab hint_div (hint_Ud2.const_mul _) fun t ht ↦ ?_
      have hge : (n : ℝ) ^ 2 / 9 ≤ JacobiBernstein.jacPhi N A B t := by
        have : ((1 / 3 : ℝ) * (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 / 9 := by ring
        linarith [hPhi_on t ht]
      calc JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t
          ≤ JacobiBernstein.jacUDeriv γ δ n t ^ 2 / ((n : ℝ) ^ 2 / 9) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hge
        _ = (9 / (n : ℝ) ^ 2) * JacobiBernstein.jacUDeriv γ δ n t ^ 2 := by ring
    have h2 : ∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 ≤
        (M_hi * (n : ℝ)) ^ 2 * ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 := by
      rw [hIBP, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab hint_PhiU2 (hint_U2.const_mul _) fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_right (hPhi_hi_on t ht) (sq_nonneg _)
    have h3 : (9 / (n : ℝ) ^ 2) * ((M_hi * (n : ℝ)) ^ 2 *
          ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2) =
        (9 * M_hi ^ 2) * ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 := by
      field_simp [hn_pos.ne']
    have hdiv_sum : ∫ t in a..b, E t =
        (∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2) +
        (∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t) :=
      intervalIntegral.integral_add hint_U2 hint_div
    have hstep_div : ∫ t in a..b,
          JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t ≤
        (9 * M_hi ^ 2) * ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 := by
      calc ∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t
          ≤ (9 / (n : ℝ) ^ 2) * ∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 := h1
        _ ≤ (9 / (n : ℝ) ^ 2) * ((M_hi * (n : ℝ)) ^ 2 *
              ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2) := by gcongr
        _ = (9 * M_hi ^ 2) * ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 := h3
    rw [hdiv_sum]
    calc (∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2) +
          (∫ t in a..b, JacobiBernstein.jacUDeriv γ δ n t ^ 2 / JacobiBernstein.jacPhi N A B t)
        ≤ (1 + 9 * M_hi ^ 2) * ∫ t in a..b, JacobiBernstein.jacU γ δ n t ^ 2 := by linarith
      _ ≤ (1 + 9 * M_hi ^ 2) * (2 ^ (-(γ + δ + 1)) * C_h / (n : ℝ)) := by gcongr
      _ = K_int / (n : ℝ) := by dsimp only [K_int]; ring
  have hpi2_lo : C₀ / (n : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have hpi2_hi : π / 2 ≤ π - C₀ / (n : ℝ) := by linarith [Real.pi_pos]
  have hE_pi2 : E (π / 2) ≤ C_E / (n : ℝ) := by
    have hgr_on : ∀ t ∈ Icc a b, E (π / 2) ≤ E t * Real.exp B_gr := fun t ht ↦ by
      rcases le_total (π / 2) t with hle | hge
      · exact (hgron n hn1 (π / 2) t hpi2_lo hle (ht.2.trans hb_hi)).1
      · exact (hgron n hn1 t (π / 2) (ha_lo.trans ht.1) hge hpi2_hi).2
    have hcont_E : ContinuousOn E (Icc a b) :=
      (hcont_U.pow 2).add ((hcont_Ud.pow 2).div hcont_Phi fun t ht ↦ (hPhi_pos t ht).ne')
    have hint_E : IntervalIntegrable E volume a b := hcont_E.intervalIntegrable_of_Icc hab
    have hmul_exp : ∀ t ∈ Icc a b, E (π / 2) * Real.exp (-B_gr) ≤ E t := fun t ht ↦ by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos B_gr)]
      exact hgr_on t ht
    have hint_lo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_E hmul_exp
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_lo
    have hE_nn_pi2 : 0 ≤ E (π / 2) := by
      have hp := lt_of_lt_of_le (by positivity) (hPhi_lo n hn1 (π / 2) ⟨hpi2_lo, hpi2_hi⟩)
      dsimp only [E]; exact add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hp.le)
    have hstep1 : (π / 2) * (E (π / 2) * Real.exp (-B_gr)) ≤
        (b - a) * (E (π / 2) * Real.exp (-B_gr)) :=
      mul_le_mul_of_nonneg_right hba_len (mul_nonneg hE_nn_pi2 (Real.exp_pos _).le)
    have hstep2 : (π / 2) * (E (π / 2) * Real.exp (-B_gr)) ≤ K_int / (n : ℝ) :=
      hstep1.trans (hint_lo.trans hE_int_bd)
    have hpi_pos : (0 : ℝ) < π := Real.pi_pos
    calc E (π / 2)
        = (2 * Real.exp B_gr / π) * ((π / 2) * (E (π / 2) * Real.exp (-B_gr))) := by
          rw [Real.exp_neg]; field_simp [hpi_pos.ne', (Real.exp_pos B_gr).ne']
      _ ≤ (2 * Real.exp B_gr / π) * (K_int / (n : ℝ)) := by gcongr
      _ = C_E / (n : ℝ) := by dsimp only [C_E]; ring
  let θ : ℝ := Real.arccos (jacobiZero γ δ n k)
  have hE_θ : E θ ≤ Real.exp B_gr * C_E / (n : ℝ) := by
    have hgr_θ : E θ ≤ E (π / 2) * Real.exp B_gr := by
      rcases le_total θ (π / 2) with hle | hge
      · exact (hgron n hn1 θ (π / 2) hθ_mem.1 hle hpi2_hi).1
      · exact (hgron n hn1 (π / 2) θ hpi2_lo hge hθ_mem.2).2
    calc E θ ≤ E (π / 2) * Real.exp B_gr := hgr_θ
      _ ≤ (C_E / (n : ℝ)) * Real.exp B_gr := by gcongr
      _ = Real.exp B_gr * C_E / (n : ℝ) := by ring
  have hPhi_θ_hi : JacobiBernstein.jacPhi N A B θ ≤ (M_hi * (n : ℝ)) ^ 2 :=
    (hPhi_hi n hn1 θ hθ_mem).le
  have hPhi_θ_pos : 0 < JacobiBernstein.jacPhi N A B θ :=
    lt_of_lt_of_le (by positivity) (hPhi_lo n hn1 θ hθ_mem)
  have hE_θ_nn : 0 ≤ E θ :=
    add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hPhi_θ_pos.le)
  have hx := jacobiZero_mem_Ioo hγ hδ n k
  have hcos_θ : Real.cos θ = jacobiZero γ δ n k := Real.cos_arccos hx.1.le hx.2.le
  have hθ_ioo : θ ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  have hs_θ := (continuousOn_sin_cos_half_pos hθ_ioo.1 hθ_ioo.2 θ ⟨le_rfl, le_rfl⟩).2.1
  have hc_θ := (continuousOn_sin_cos_half_pos hθ_ioo.1 hθ_ioo.2 θ ⟨le_rfl, le_rfl⟩).2.2
  have hU_θ : JacobiBernstein.jacU γ δ n θ = 0 := by
    have hU : JacobiBernstein.jacU γ δ n θ =
        Real.sin (θ / 2) ^ (γ + 1 / 2) * Real.cos (θ / 2) ^ (δ + 1 / 2) *
          (jacobiPoly ℝ γ δ n).eval (Real.cos θ) := rfl
    rw [hU, hcos_θ, eval_jacobiZero hγ hδ n k, mul_zero]
  have hUd_sq : JacobiBernstein.jacUDeriv γ δ n θ ^ 2 =
      2 ^ (-(γ + δ + 1)) * jacobiNormSq γ δ n *
        jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) *
        ((1 - jacobiZero γ δ n k ^ 2) *
          ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2) := by
    have hUd_def : JacobiBernstein.jacUDeriv γ δ n θ =
        Real.sin (θ / 2) ^ (γ + 1 / 2) * Real.cos (θ / 2) ^ (δ + 1 / 2) *
          (((γ + 1 / 2) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
            (δ + 1 / 2) / 2 * (Real.sin (θ / 2) / Real.cos (θ / 2))) *
            (jacobiPoly ℝ γ δ n).eval (Real.cos θ) -
            Real.sin θ * (jacobiPoly ℝ γ δ n).derivative.eval (Real.cos θ)) := rfl
    have hUd_eq : JacobiBernstein.jacUDeriv γ δ n θ =
        -(Real.sin (θ / 2) ^ (γ + 1 / 2) * Real.cos (θ / 2) ^ (δ + 1 / 2) *
          Real.sin θ * (jacobiPoly ℝ γ δ n).derivative.eval (jacobiZero γ δ n k)) := by
      rw [hUd_def, hcos_θ, eval_jacobiZero hγ hδ n k]
      ring
    have hsin_sq : Real.sin θ ^ 2 = 1 - jacobiZero γ δ n k ^ 2 := by
      rw [← hcos_θ]; linarith [Real.sin_sq_add_cos_sq θ]
    have h1mc' : Real.sin (θ / 2) ^ 2 = 2⁻¹ * (1 - jacobiZero γ δ n k) := by
      rw [← hcos_θ]
      have h := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith
    have h1pc' : Real.cos (θ / 2) ^ 2 = 2⁻¹ * (1 + jacobiZero γ δ n k) := by
      rw [← hcos_θ]
      have h := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith
    have h2pos : (0 : ℝ) < 2 := two_pos
    have hw_sq : Real.sin (θ / 2) ^ (2 * (γ + 1 / 2)) * Real.cos (θ / 2) ^ (2 * (δ + 1 / 2)) =
        2 ^ (-(γ + δ + 1)) * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) := by
      have hs_p : Real.sin (θ / 2) ^ (2 * (γ + 1 / 2)) =
          2 ^ (-(γ + 1 / 2)) * (1 - jacobiZero γ δ n k) ^ (γ + 1 / 2) := by
        calc Real.sin (θ / 2) ^ (2 * (γ + 1 / 2))
            = (Real.sin (θ / 2) ^ (2 : ℕ)) ^ (γ + 1 / 2) := by
              rw [← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_mul hs_θ.le]; norm_num
          _ = (2⁻¹ * (1 - jacobiZero γ δ n k)) ^ (γ + 1 / 2) := by rw [h1mc']
          _ = 2 ^ (-(γ + 1 / 2)) * (1 - jacobiZero γ δ n k) ^ (γ + 1 / 2) := by
              rw [Real.mul_rpow (by positivity) (sub_nonneg.mpr hx.2.le),
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul h2pos.le, neg_one_mul]
      have hc_p : Real.cos (θ / 2) ^ (2 * (δ + 1 / 2)) =
          2 ^ (-(δ + 1 / 2)) * (1 + jacobiZero γ δ n k) ^ (δ + 1 / 2) := by
        calc Real.cos (θ / 2) ^ (2 * (δ + 1 / 2))
            = (Real.cos (θ / 2) ^ (2 : ℕ)) ^ (δ + 1 / 2) := by
              rw [← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc_θ.le]; norm_num
          _ = (2⁻¹ * (1 + jacobiZero γ δ n k)) ^ (δ + 1 / 2) := by rw [h1pc']
          _ = 2 ^ (-(δ + 1 / 2)) * (1 + jacobiZero γ δ n k) ^ (δ + 1 / 2) := by
              rw [Real.mul_rpow (by positivity) (by linarith [hx.1]),
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul h2pos.le, neg_one_mul]
      rw [hs_p, hc_p, jacobiWeight_def]
      have h2sum : (2 : ℝ) ^ (-(γ + δ + 1)) = 2 ^ (-(γ + 1 / 2)) * 2 ^ (-(δ + 1 / 2)) := by
        rw [← Real.rpow_add h2pos]; congr 1; ring
      rw [h2sum]; ring
    have hP_der : ((jacobiPoly ℝ γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2 =
        jacobiNormSq γ δ n *
          ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2 := by
      have hp : (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k) =
          (Real.sqrt (jacobiNormSq γ δ n))⁻¹ *
            (jacobiPoly ℝ γ δ n).derivative.eval (jacobiZero γ δ n k) := by
        rw [orthonormalJacobiPoly_def, derivative_C_mul, eval_mul, eval_C]
      rw [hp, mul_pow, inv_pow, Real.sq_sqrt (jacobiNormSq_pos hγ hδ n).le]
      field_simp [(jacobiNormSq_pos hγ hδ n).ne']
    have hsin_r : (Real.sin (θ / 2) ^ (γ + 1 / 2)) ^ 2 = Real.sin (θ / 2) ^ (2 * (γ + 1 / 2)) := by
      rw [← Real.rpow_natCast (Real.sin (θ / 2) ^ (γ + 1 / 2)) 2, ← Real.rpow_mul hs_θ.le]
      congr 1; push_cast; ring
    have hcos_r : (Real.cos (θ / 2) ^ (δ + 1 / 2)) ^ 2 = Real.cos (θ / 2) ^ (2 * (δ + 1 / 2)) := by
      rw [← Real.rpow_natCast (Real.cos (θ / 2) ^ (δ + 1 / 2)) 2, ← Real.rpow_mul hc_θ.le]
      congr 1; push_cast; ring
    rw [hUd_eq, neg_sq, mul_pow, mul_pow, mul_pow, hsin_r, hcos_r, hw_sq, hsin_sq, hP_der]
    ring
  have hE_eq : JacobiBernstein.jacPhi N A B θ * E θ = JacobiBernstein.jacUDeriv γ δ n θ ^ 2 := by
    dsimp only [E]
    rw [hU_θ, zero_pow two_ne_zero, zero_add]
    field_simp [hPhi_θ_pos.ne']
  have hw_formula := gaussJacobiWeight_eq_div_derivative_sq hγ hδ hn1 k
  have h1mx2_pos : 0 < 1 - jacobiZero γ δ n k ^ 2 := by
    have h1m : 0 < 1 - jacobiZero γ δ n k := sub_pos.mpr hx.2
    have h1p : 0 < 1 + jacobiZero γ δ n k := by linarith [hx.1]
    rw [show 1 - jacobiZero γ δ n k ^ 2 =
      (1 - jacobiZero γ δ n k) * (1 + jacobiZero γ δ n k) by ring]
    exact mul_pos h1m h1p
  have hden_pos : 0 < (1 - jacobiZero γ δ n k ^ 2) *
      ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2 := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ (1 - jacobiZero γ δ n k ^ 2) *
        ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2 :=
      mul_nonneg h1mx2_pos.le (sq_nonneg _)
    have h0 : (1 - jacobiZero γ δ n k ^ 2) *
        ((orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) ^ 2 = 0 :=
      le_antisymm hle hnn
    rw [h0, div_zero] at hw_formula
    linarith [gaussJacobiWeight_pos hγ hδ n k]
  have hw_mul_eq : gaussJacobiWeight γ δ n k * (JacobiBernstein.jacPhi N A B θ * E θ) =
      2 ^ (-(γ + δ + 1)) * jacobiNormSq γ δ n * (2 * (n : ℝ) + γ + δ + 1) *
        jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) := by
    have hdp_ne : (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k) ≠ 0 := by
      intro h
      rw [h, sq_eq_zero_iff.mpr rfl, mul_zero] at hden_pos
      exact lt_irrefl _ hden_pos
    rw [hE_eq, hUd_sq, hw_formula]
    field_simp [h1mx2_pos.ne', hdp_ne]
  have hlhs_le : gaussJacobiWeight γ δ n k * (JacobiBernstein.jacPhi N A B θ * E θ) ≤
      gaussJacobiWeight γ δ n k * (M_hi ^ 2 * (Real.exp B_gr * C_E) * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (gaussJacobiWeight_pos hγ hδ n k).le
    calc JacobiBernstein.jacPhi N A B θ * E θ
        ≤ (M_hi * (n : ℝ)) ^ 2 * (Real.exp B_gr * C_E / (n : ℝ)) :=
          mul_le_mul hPhi_θ_hi hE_θ hE_θ_nn (by positivity)
      _ = M_hi ^ 2 * (Real.exp B_gr * C_E) * (n : ℝ) := by field_simp [hn_pos.ne']
  have hw2_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) :=
    jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self hx)
  have hrhs_ge : 2 ^ (-(γ + δ + 1)) * c_h *
        jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) ≤
      2 ^ (-(γ + δ + 1)) * jacobiNormSq γ δ n * (2 * (n : ℝ) + γ + δ + 1) *
        jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) := by
    have hprod_ge : c_h ≤ jacobiNormSq γ δ n * (2 * (n : ℝ) + γ + δ + 1) := by
      calc c_h = (c_h / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ jacobiNormSq γ δ n * (2 * (n : ℝ) + γ + δ + 1) :=
            mul_le_mul hnorm_lo hN_den_ge hn_pos.le (jacobiNormSq_pos hγ hδ n).le
    calc 2 ^ (-(γ + δ + 1)) * c_h *
          jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k)
        = (2 ^ (-(γ + δ + 1)) * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k)) *
            c_h := by ring
      _ ≤ (2 ^ (-(γ + δ + 1)) * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k)) *
            (jacobiNormSq γ δ n * (2 * (n : ℝ) + γ + δ + 1)) :=
          mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le hw2_nn)
      _ = 2 ^ (-(γ + δ + 1)) * jacobiNormSq γ δ n * (2 * (n : ℝ) + γ + δ + 1) *
            jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) := by ring
  have hcomb : 2 ^ (-(γ + δ + 1)) * c_h *
      jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) ≤
      gaussJacobiWeight γ δ n k * (M_hi ^ 2 * (Real.exp B_gr * C_E) * (n : ℝ)) :=
    hrhs_ge.trans (hw_mul_eq.symm.trans_le hlhs_le)
  have hden_M : 0 < M_hi ^ 2 * (Real.exp B_gr * C_E) * (n : ℝ) := by positivity
  rw [← div_le_iff₀ hden_M] at hcomb
  refine le_trans ?_ hcomb
  dsimp only [c_int]; ring_nf; rfl

end SoninGronwall

end Polynomial
