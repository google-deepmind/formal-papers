module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.MarkovStieltjes
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.ZeroWeightBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Uniform Upper Bounds for Gauss–Jacobi Quadrature Weights

Establishes the uniform Szegő upper bound for the Gauss–Jacobi quadrature weights
`gaussJacobiWeight γ δ n k` across all `-1 < γ`, `-1 < δ`, `n ≥ 1`, and `k : Fin n`, combining the
Posse–Markov–Stieltjes enclosure (`MarkovStieltjes`) for interior weights with direct
near-endpoint integral comparison for the extreme weights `k = 0` and `k = n - 1`.

## Main declarations

* `Polynomial.exists_pos_gaussJacobiWeight_upper_bounds`: uniform upper bound
  `gaussJacobiWeight γ δ n k ≤ C * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n`.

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

section UpperHelpers

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

private lemma jacobiWeight_neg (γ δ x : ℝ) : jacobiWeight γ δ (-x) = jacobiWeight δ γ x := by
  simp only [jacobiWeight_def, sub_neg_eq_add]
  rw [show (1 : ℝ) + (-x) = 1 - x by ring, mul_comm]

private lemma intervalIntegrable_jacobiWeight {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 := by
  have h := intervalIntegrable_jacobiWeight_mul hγ hδ (continuousOn_const (c := (1 : ℝ)))
  have heq : (fun x ↦ (1 - x) ^ γ * (1 + x) ^ δ * (1 : ℝ)) = jacobiWeight γ δ := by
    ext x; simp [jacobiWeight_def]
  rwa [heq] at h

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

end UpperHelpers

section GaussJacobiWeightUpperBound

private lemma exists_pos_gaussJacobiWeight_upper_zero {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C₀ > 0, ∀ n : ℕ, ∀ hn2 : 2 ≤ n, N₀ ≤ n →
      gaussJacobiWeight γ δ n ⟨0, by omega⟩ ≤
        C₀ * jacobiWeight (γ + 1 / 2) (δ + 1 / 2)
          (jacobiZero γ δ n ⟨0, by omega⟩) / (n : ℝ) := by
  obtain ⟨_, _, Cθ, _, hθ_bd⟩ := exists_pos_arccos_jacobiZero_bounds hγ hδ
  obtain ⟨c0, hc0, C0, hC0, h0_bd⟩ := exists_pos_one_add_jacobiSmallestZero_bounds hγ hδ
  let N₀ : ℕ := max 2 (Nat.ceil (2 * Cθ) + 1)
  have hN₀_ge : 2 ≤ N₀ := le_max_left _ _
  have hN₀_b : 2 * Cθ ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 2 _)))
  let M_b : ℝ := 2 * Cθ ^ 2
  have hM_b : 0 < M_b := by positivity
  let K₁ : ℝ := max 1 (2 ^ γ)
  let K₂ : ℝ := max 1 (2 ^ (-(γ + 1 / 2)))
  let K₃ : ℝ := max (c0 ^ (-(δ + 1 / 2))) (C0 ^ (-(δ + 1 / 2)))
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK₃ : 0 < K₃ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) (le_max_left _ _)
  let C₀ : ℝ := K₁ * K₂ * K₃ * (M_b ^ (δ + 1) / (δ + 1))
  have hC₀_pos : 0 < C₀ := by
    refine mul_pos (mul_pos (mul_pos hK₁ hK₂) hK₃) (div_pos (Real.rpow_pos_of_pos hM_b _) ?_)
    linarith
  refine ⟨N₀, hN₀_ge, C₀, hC₀_pos, fun n hn2 hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have hk1_lt : k0.val + 1 < n := by dsimp [k0]; omega
  have hsum := sum_gaussJacobiWeight_lt_le_integral hγ hδ hn1 k1
  have hw0_le_sum : gaussJacobiWeight γ δ n k0 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k1), gaussJacobiWeight γ δ n j := by
    have heq : Finset.univ.filter (fun j : Fin n ↦ j < k1) = {k0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, k0, k1,
        Fin.ext_iff]
      change j.val < 1 ↔ j.val = 0
      omega
    rw [heq, Finset.sum_singleton]
  have hx1 := jacobiZero_mem_Ioo hγ hδ n k1
  have hθ0_pi : π - Real.arccos (jacobiZero γ δ n k0) ≤ Cθ / (n : ℝ) := by
    have h := (hθ_bd n hn1).2.2.1
    rw [jacobiSmallestZero_def] at h
    simp only [show 0 < n by omega, ↓reduceDIte] at h
    exact h
  have hθ_gap : Real.arccos (jacobiZero γ δ n k0) - Real.arccos (jacobiZero γ δ n k1) ≤
      Cθ / (n : ℝ) := ((hθ_bd n hn1).2.2.2 k0 hk1_lt).2
  have hpi_θ1 : π - Real.arccos (jacobiZero γ δ n k1) ≤ 2 * Cθ / (n : ℝ) := by
    have h2 : 2 * Cθ / (n : ℝ) = Cθ / (n : ℝ) + Cθ / (n : ℝ) := by ring
    linarith
  have h1px1 : 1 + jacobiZero γ δ n k1 ≤ M_b / (n : ℝ) ^ 2 := by
    have hcos_eq : 1 + jacobiZero γ δ n k1 =
        1 - Real.cos (π - Real.arccos (jacobiZero γ δ n k1)) := by
      rw [Real.cos_pi_sub, Real.cos_arccos hx1.1.le hx1.2.le]; ring
    rw [hcos_eq]
    calc 1 - Real.cos (π - Real.arccos (jacobiZero γ δ n k1))
        ≤ (π - Real.arccos (jacobiZero γ δ n k1)) ^ 2 / 2 := one_sub_cos_le_half_sq _
      _ ≤ (2 * Cθ / (n : ℝ)) ^ 2 / 2 := by
          have hnn : 0 ≤ π - Real.arccos (jacobiZero γ δ n k1) :=
            sub_nonneg.mpr (Real.arccos_le_pi _)
          gcongr
      _ = M_b / (n : ℝ) ^ 2 := by dsimp only [M_b]; ring
  have h1px1_half : 1 + jacobiZero γ δ n k1 ≤ 1 / 2 := by
    have hn_ge : 2 * Cθ ≤ (n : ℝ) := hN₀_b.trans (by exact_mod_cast hn)
    have hsq : 4 * Cθ ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hdiv : M_b / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) two_pos]
      dsimp only [M_b]; linarith
    exact h1px1.trans hdiv
  have hx1_neg_half : jacobiZero γ δ n k1 ≤ -1 / 2 := by linarith
  have hint_full : IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 :=
    intervalIntegrable_jacobiWeight hγ hδ
  have hint_k1 : IntervalIntegrable (jacobiWeight γ δ) volume (-1) (jacobiZero γ δ n k1) :=
    hint_full.mono_set (uIcc_Ioo_subset_neg_one_one hx1).1
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ δ)
      volume (-1) (jacobiZero γ δ n k1) := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow'
      (a := (1 : ℝ) + (-1)) (b := (1 : ℝ) + jacobiZero γ δ n k1) hδ).comp_add_left (1 : ℝ)
    simpa only [add_comm (1 : ℝ), add_sub_cancel_right] using h1
  have hint_bd : ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k1), jacobiWeight γ δ t ≤
      K₁ * ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k1), (1 + t) ^ δ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx1.1.le hint_k1 (hint_rpow.const_mul K₁)
      fun t ht ↦ ?_
    have h1mt_lo : 1 ≤ 1 - t := by linarith [ht.2, hx1_neg_half]
    have h1mt_hi : 1 - t ≤ 2 := by linarith [ht.1]
    have hpow_le : (1 - t) ^ γ ≤ K₁ := by
      rcases le_total γ 0 with hγ0 | hγ0
      · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1mt_lo hγ0).trans
          (by rw [Real.one_rpow]; exact le_max_left _ _)
      · exact (Real.rpow_le_rpow (by positivity) h1mt_hi hγ0).trans (le_max_right _ _)
    have h1pt_nn : 0 ≤ (1 + t) ^ δ := Real.rpow_nonneg (by linarith [ht.1]) δ
    rw [jacobiWeight_def, mul_comm ((1 - t) ^ γ), mul_comm K₁]
    exact mul_le_mul_of_nonneg_left hpow_le h1pt_nn
  have hint_eval : ∫ t in (-1 : ℝ)..(jacobiZero γ δ n k1), (1 + t) ^ δ =
      (1 + jacobiZero γ δ n k1) ^ (δ + 1) / (δ + 1) := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ δ) 1
      (a := (-1 : ℝ)) (b := jacobiZero γ δ n k1)
    have h01 : (1 : ℝ) + (-1) = 0 := by ring
    rw [h01] at hcomp
    have hrp := integral_rpow (a := (0 : ℝ)) (b := 1 + jacobiZero γ δ n k1) (r := δ)
      (Or.inl hδ)
    have h0pow : (0 : ℝ) ^ (δ + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0pow, sub_zero] at hrp
    simpa [add_comm (1 : ℝ)] using hcomp.trans hrp
  have hint_pow_bd : (1 + jacobiZero γ δ n k1) ^ (δ + 1) / (δ + 1) ≤
      (M_b ^ (δ + 1) / (δ + 1)) * (n : ℝ) ^ (-(2 * δ + 2)) := by
    have h1p_pos : 0 < 1 + jacobiZero γ δ n k1 := by linarith [hx1.1]
    have hp := Real.rpow_le_rpow h1p_pos.le h1px1 (by linarith : 0 ≤ δ + 1)
    have hrw : (M_b / (n : ℝ) ^ 2) ^ (δ + 1) =
        M_b ^ (δ + 1) * (n : ℝ) ^ (-(2 * δ + 2)) := by
      rw [Real.div_rpow hM_b.le (sq_nonneg _), div_eq_mul_inv,
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg hn_pos.le]
      congr 1; ring_nf
    rw [hrw] at hp
    calc (1 + jacobiZero γ δ n k1) ^ (δ + 1) / (δ + 1)
        ≤ (M_b ^ (δ + 1) * (n : ℝ) ^ (-(2 * δ + 2))) / (δ + 1) :=
          div_le_div_of_nonneg_right hp (by linarith)
      _ = (M_b ^ (δ + 1) / (δ + 1)) * (n : ℝ) ^ (-(2 * δ + 2)) := by ring
  have hw_lo : (K₂⁻¹ * K₃⁻¹) * (n : ℝ) ^ (-(2 * δ + 2)) ≤
      jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k0) / (n : ℝ) := by
    have hx0 := jacobiZero_mem_Ioo hγ hδ n k0
    have hx0_le_x1 : jacobiZero γ δ n k0 ≤ jacobiZero γ δ n k1 :=
      (strictMono_jacobiZero hγ hδ n).monotone (by change 0 ≤ 1; omega)
    have h1mx0_lo : 1 ≤ 1 - jacobiZero γ δ n k0 := by linarith [hx0_le_x1, hx1_neg_half]
    have h1mx0_hi : 1 - jacobiZero γ δ n k0 ≤ 2 := by linarith [hx0.1]
    have h1mx0_pow : K₂⁻¹ ≤ (1 - jacobiZero γ δ n k0) ^ (γ + 1 / 2) := by
      rcases le_total (γ + 1 / 2) 0 with hg | hg
      · have hle := Real.rpow_le_rpow_of_nonpos (by linarith [hx0.2]) h1mx0_hi hg
        have hK2 : K₂⁻¹ ≤ 2 ^ (γ + 1 / 2) := by
          calc K₂⁻¹ ≤ (2 ^ (-(γ + 1 / 2)))⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
            _ = 2 ^ (γ + 1 / 2) := by rw [← Real.rpow_neg two_pos.le, neg_neg]
        exact hK2.trans hle
      · have hle := Real.rpow_le_rpow zero_le_one h1mx0_lo hg
        rw [Real.one_rpow] at hle
        exact (inv_le_one_of_one_le₀ (le_max_left _ _)).trans hle
    have h0_est : c0 / (n : ℝ) ^ 2 ≤ 1 + jacobiZero γ δ n k0 ∧
        1 + jacobiZero γ δ n k0 ≤ C0 / (n : ℝ) ^ 2 := by
      have h := h0_bd n hn1
      rw [jacobiSmallestZero_def] at h
      simp only [show 0 < n by omega, ↓reduceDIte] at h
      exact h
    have h1px0_pow : K₃⁻¹ * (n : ℝ) ^ (-(2 * δ + 1)) ≤
        (1 + jacobiZero γ δ n k0) ^ (δ + 1 / 2) := by
      have hn2p : (n : ℝ) ^ (-(2 * δ + 1)) = ((n : ℝ) ^ 2) ^ (-(δ + 1 / 2)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [hn2p]
      rcases le_total (δ + 1 / 2) 0 with hd | hd
      · have hle := Real.rpow_le_rpow_of_nonpos (by linarith [hx0.1]) h0_est.2 hd
        rw [Real.div_rpow hC0.le (sq_nonneg _), div_eq_mul_inv,
          ← Real.rpow_neg (sq_nonneg _)] at hle
        have hK3 : K₃⁻¹ ≤ C0 ^ (δ + 1 / 2) := by
          dsimp only [K₃]
          have h1 : C0 ^ (-(δ + 1 / 2)) ≤
              max (c0 ^ (-(δ + 1 / 2))) (C0 ^ (-(δ + 1 / 2))) := le_max_right _ _
          have h2 := inv_anti₀ (Real.rpow_pos_of_pos hC0 _) h1
          rwa [← Real.rpow_neg hC0.le, neg_neg] at h2
        calc K₃⁻¹ * ((n : ℝ) ^ 2) ^ (-(δ + 1 / 2))
            ≤ C0 ^ (δ + 1 / 2) * ((n : ℝ) ^ 2) ^ (-(δ + 1 / 2)) := by gcongr
          _ ≤ (1 + jacobiZero γ δ n k0) ^ (δ + 1 / 2) := hle
      · have hle := Real.rpow_le_rpow (by positivity) h0_est.1 hd
        rw [Real.div_rpow hc0.le (sq_nonneg _), div_eq_mul_inv,
          ← Real.rpow_neg (sq_nonneg _)] at hle
        have hK3 : K₃⁻¹ ≤ c0 ^ (δ + 1 / 2) := by
          dsimp only [K₃]
          have h1 : c0 ^ (-(δ + 1 / 2)) ≤
              max (c0 ^ (-(δ + 1 / 2))) (C0 ^ (-(δ + 1 / 2))) := le_max_left _ _
          have h2 := inv_anti₀ (Real.rpow_pos_of_pos hc0 _) h1
          rwa [← Real.rpow_neg hc0.le, neg_neg] at h2
        calc K₃⁻¹ * ((n : ℝ) ^ 2) ^ (-(δ + 1 / 2))
            ≤ c0 ^ (δ + 1 / 2) * ((n : ℝ) ^ 2) ^ (-(δ + 1 / 2)) := by gcongr
          _ ≤ (1 + jacobiZero γ δ n k0) ^ (δ + 1 / 2) := hle
    have h1mx0_nn : 0 ≤ (1 - jacobiZero γ δ n k0) ^ (γ + 1 / 2) :=
      Real.rpow_nonneg (by linarith [hx0.2]) _
    have hn_pow : (n : ℝ) ^ (-(2 * δ + 2)) = (n : ℝ) ^ (-(2 * δ + 1)) / (n : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      congr 1; ring
    rw [jacobiWeight_def, hn_pow]
    calc K₂⁻¹ * K₃⁻¹ * ((n : ℝ) ^ (-(2 * δ + 1)) / (n : ℝ))
        = (K₂⁻¹ * (K₃⁻¹ * (n : ℝ) ^ (-(2 * δ + 1)))) / (n : ℝ) := by ring
      _ ≤ ((1 - jacobiZero γ δ n k0) ^ (γ + 1 / 2) *
            (1 + jacobiZero γ δ n k0) ^ (δ + 1 / 2)) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul h1mx0_pow h1px0_pow (by positivity) h1mx0_nn
  have hmain := (hw0_le_sum.trans hsum).trans hint_bd
  rw [hint_eval] at hmain
  have hmain2 := hmain.trans (mul_le_mul_of_nonneg_left hint_pow_bd hK₁.le)
  calc gaussJacobiWeight γ δ n k0
      ≤ K₁ * ((M_b ^ (δ + 1) / (δ + 1)) * (n : ℝ) ^ (-(2 * δ + 2))) := hmain2
    _ = C₀ * (K₂⁻¹ * K₃⁻¹ * (n : ℝ) ^ (-(2 * δ + 2))) := by
        dsimp only [C₀]; field_simp [hK₂.ne', hK₃.ne']
    _ ≤ C₀ * (jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k0) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hw_lo hC₀_pos.le
    _ = C₀ * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k0) / (n : ℝ) := by ring

/-- **Uniform upper bound for Gauss–Jacobi quadrature weights**: for `-1 < γ` and `-1 < δ`,
there exists `C > 0` independent of `n` and `k` such that
`gaussJacobiWeight γ δ n k ≤ C * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / n`
for all `n ≥ 1` and `k : Fin n`. -/
theorem exists_pos_gaussJacobiWeight_upper_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n,
      gaussJacobiWeight γ δ n k ≤
        C * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) := by
  obtain ⟨c_eq, hc_eq, _, _, hw_eq⟩ :=
    exists_pos_jacobiWeight_equiv_on_jacobiZero_Icc hγ hδ γ δ
  obtain ⟨_, _, C_sp, hC_sp, hsp⟩ :=
    exists_pos_jacobiZero_succ_sub_bounds hγ hδ
  obtain ⟨N₀, hN₀_ge, C₀, hC₀, hbd0⟩ := exists_pos_gaussJacobiWeight_upper_zero hγ hδ
  obtain ⟨N₁, hN₁_ge, C₁, hC₁, hbd1⟩ := exists_pos_gaussJacobiWeight_upper_zero hδ hγ
  let N_tot : ℕ := max N₀ N₁
  let C_tot : ℝ := max (2 * c_eq⁻¹ * C_sp) (max C₀ C₁)
  have hC_tot : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hAsym : ∀ n : ℕ, N_tot ≤ n → ∀ k : Fin n,
      gaussJacobiWeight γ δ n k ≤
        C_tot * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) := by
    intro n hn k
    have hN₀n : N₀ ≤ n := (le_max_left _ _).trans hn
    have hN₁n : N₁ ≤ n := (le_max_right _ _).trans hn
    have hn2 : 2 ≤ n := hN₀_ge.trans hN₀n
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq]
      have hle := hbd0 n hn2 hN₀n
      have hw_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2)
          (jacobiZero γ δ n ⟨0, by omega⟩) :=
        jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n ⟨0, by omega⟩))
      have hC_le : C₀ ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
      exact hle.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le hw_nn) hn_pos.le)
    · by_cases hkn : k.val + 1 = n
      · have hk_lt : k.val < n := k.isLt
        have hk_rev : k.rev = ⟨0, by omega⟩ := by
          ext; dsimp; omega
        rw [gaussJacobiWeight_eq_rev hγ hδ n k, hk_rev]
        have hle := hbd1 n (hN₁_ge.trans hN₁n) hN₁n
        have hnode : jacobiZero δ γ n ⟨0, by omega⟩ = -jacobiZero γ δ n k := by
          rw [← hk_rev, jacobiZero_eq_neg_jacobiZero_rev hδ hγ n k.rev, Fin.rev_rev]
        rw [hnode, jacobiWeight_neg] at hle
        have hw_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) :=
          jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n k))
        have hC_le : C₁ ≤ C_tot := (le_max_right _ _).trans (le_max_right _ _)
        exact hle.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le hw_nn) hn_pos.le)
      · have hk1 : 1 ≤ k.val := by omega
        have hk2 : k.val + 1 < n := by have := k.isLt; omega
        let km1 : Fin n := ⟨k.val - 1, by omega⟩
        let kp1 : Fin n := ⟨k.val + 1, hk2⟩
        have hx_m1 := jacobiZero_mem_Ioo hγ hδ n km1
        have hx_k := jacobiZero_mem_Ioo hγ hδ n k
        have hx_p1 := jacobiZero_mem_Ioo hγ hδ n kp1
        have hlt1 : jacobiZero γ δ n km1 < jacobiZero γ δ n k :=
          strictMono_jacobiZero hγ hδ n (by change k.val - 1 < k.val; omega)
        have hlt2 : jacobiZero γ δ n k < jacobiZero γ δ n kp1 :=
          strictMono_jacobiZero hγ hδ n (by change k.val < k.val + 1; omega)
        have hint_enc := gaussJacobiWeight_le_integral_Icc hγ hδ hn2 k hk1 hk2
        have hint_full : IntervalIntegrable (jacobiWeight γ δ) volume (-1) 1 :=
          intervalIntegrable_jacobiWeight hγ hδ
        have hint1 : IntervalIntegrable (jacobiWeight γ δ)
            volume (jacobiZero γ δ n km1) (jacobiZero γ δ n k) :=
          hint_full.mono_set (uIcc_Ioo_subset_Ioo hx_m1 hx_k)
        have hint2 : IntervalIntegrable (jacobiWeight γ δ)
            volume (jacobiZero γ δ n k) (jacobiZero γ δ n kp1) :=
          hint_full.mono_set (uIcc_Ioo_subset_Ioo hx_k hx_p1)
        have hint_split :
            ∫ t in (jacobiZero γ δ n km1)..(jacobiZero γ δ n kp1), jacobiWeight γ δ t =
              (∫ t in (jacobiZero γ δ n km1)..(jacobiZero γ δ n k), jacobiWeight γ δ t) +
              (∫ t in (jacobiZero γ δ n k)..(jacobiZero γ δ n kp1), jacobiWeight γ δ t) :=
          (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        have heq1 : ∀ t ∈ Icc (jacobiZero γ δ n km1) (jacobiZero γ δ n k),
            jacobiWeight γ δ t ≤ c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k) := by
          intro t ht
          have hk_eq : (⟨km1.val + 1, by change k.val - 1 + 1 < n; omega⟩ : Fin n) = k := by
            ext; dsimp [km1]; omega
          have h1 := (hw_eq n hn1 km1 (by change k.val - 1 + 1 < n; omega) t
            (by rw [hk_eq]; exact ht)).2.2.1
          rw [hk_eq] at h1
          calc jacobiWeight γ δ t = c_eq⁻¹ * (c_eq * jacobiWeight γ δ t) := by
                field_simp [hc_eq.ne']
            _ ≤ c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k) := by gcongr
        have heq2 : ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n kp1),
            jacobiWeight γ δ t ≤ c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k) := by
          intro t ht
          have h1 := (hw_eq n hn1 k hk2 t ht).1
          calc jacobiWeight γ δ t = c_eq⁻¹ * (c_eq * jacobiWeight γ δ t) := by
                field_simp [hc_eq.ne']
            _ ≤ c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k) := by gcongr
        have hint1_bd : ∫ t in (jacobiZero γ δ n km1)..(jacobiZero γ δ n k), jacobiWeight γ δ t ≤
            (c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k)) *
              (jacobiZero γ δ n k - jacobiZero γ δ n km1) := by
          have hmono := intervalIntegral.integral_mono_on hlt1.le hint1
            (intervalIntegrable_const) heq1
          simpa [smul_eq_mul, mul_comm, mul_assoc] using hmono
        have hint2_bd : ∫ t in (jacobiZero γ δ n k)..(jacobiZero γ δ n kp1), jacobiWeight γ δ t ≤
            (c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k)) *
              (jacobiZero γ δ n kp1 - jacobiZero γ δ n k) := by
          have hmono := intervalIntegral.integral_mono_on hlt2.le hint2
            (intervalIntegrable_const) heq2
          simpa [smul_eq_mul, mul_comm, mul_assoc] using hmono
        have hgap1 : jacobiZero γ δ n k - jacobiZero γ δ n km1 ≤
            C_sp * Real.sqrt (1 - jacobiZero γ δ n k ^ 2) / (n : ℝ) := by
          have hk_eq : (⟨km1.val + 1, by change k.val - 1 + 1 < n; omega⟩ : Fin n) = k := by
            ext; dsimp [km1]; omega
          have h := (hsp n hn1 km1 (by change k.val - 1 + 1 < n; omega) (jacobiZero γ δ n k)
            (by rw [hk_eq]; exact ⟨hlt1.le, le_rfl⟩)).2
          rwa [hk_eq] at h
        have hgap2 : jacobiZero γ δ n kp1 - jacobiZero γ δ n k ≤
            C_sp * Real.sqrt (1 - jacobiZero γ δ n k ^ 2) / (n : ℝ) :=
          (hsp n hn1 k hk2 (jacobiZero γ δ n k) ⟨le_rfl, hlt2.le⟩).2
        have hprod_w : jacobiWeight γ δ (jacobiZero γ δ n k) *
            Real.sqrt (1 - jacobiZero γ δ n k ^ 2) =
            jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) := by
          have h1m : 0 < 1 - jacobiZero γ δ n k := sub_pos.mpr hx_k.2
          have h1p : 0 < 1 + jacobiZero γ δ n k := by linarith [hx_k.1]
          have hsq : 1 - jacobiZero γ δ n k ^ 2 =
              (1 - jacobiZero γ δ n k) * (1 + jacobiZero γ δ n k) := by ring
          rw [hsq, Real.sqrt_mul h1m.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            jacobiWeight_def, jacobiWeight_def, Real.rpow_add h1m, Real.rpow_add h1p]
          ring
        have hC_le : 2 * c_eq⁻¹ * C_sp ≤ C_tot := le_max_left _ _
        have hcw_nn : 0 ≤ c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k) :=
          mul_nonneg (inv_nonneg.mpr hc_eq.le)
            (jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self hx_k))
        calc gaussJacobiWeight γ δ n k
            ≤ (∫ t in (jacobiZero γ δ n km1)..(jacobiZero γ δ n k), jacobiWeight γ δ t) +
              (∫ t in (jacobiZero γ δ n k)..(jacobiZero γ δ n kp1), jacobiWeight γ δ t) :=
                hint_enc.trans_eq hint_split
          _ ≤ (c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k)) *
                (jacobiZero γ δ n k - jacobiZero γ δ n km1) +
              (c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k)) *
                (jacobiZero γ δ n kp1 - jacobiZero γ δ n k) := add_le_add hint1_bd hint2_bd
          _ ≤ (c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k)) *
                (C_sp * Real.sqrt (1 - jacobiZero γ δ n k ^ 2) / (n : ℝ)) +
              (c_eq⁻¹ * jacobiWeight γ δ (jacobiZero γ δ n k)) *
                (C_sp * Real.sqrt (1 - jacobiZero γ δ n k ^ 2) / (n : ℝ)) := by
                gcongr
          _ = (2 * c_eq⁻¹ * C_sp) *
                (jacobiWeight γ δ (jacobiZero γ δ n k) *
                  Real.sqrt (1 - jacobiZero γ δ n k ^ 2)) / (n : ℝ) := by ring
          _ = (2 * c_eq⁻¹ * C_sp) *
                jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) := by
                rw [hprod_w]
          _ ≤ C_tot * jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) := by
                have hw2_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) :=
                  jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self hx_k)
                gcongr
  let S : Finset (Σ n : ℕ, Fin n) := (Finset.Ico 1 N_tot).sigma fun _ ↦ Finset.univ
  let ratio : (Σ n : ℕ, Fin n) → ℝ := fun p ↦
    gaussJacobiWeight γ δ p.1 p.2 /
      (jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ p.1 p.2) / (p.1 : ℝ))
  by_cases hS : S.Nonempty
  · let C : ℝ := max C_tot (S.sup' hS ratio)
    refine ⟨C, lt_of_lt_of_le hC_tot (le_max_left _ _), fun n hn k ↦ ?_⟩
    have hQpos : 0 < jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) / (n : ℝ) :=
      div_pos (jacobiWeight_pos _ _ (jacobiZero_mem_Ioo hγ hδ n k)) (Nat.cast_pos.mpr hn)
    by_cases hlt : n < N_tot
    · have hmem : (⟨n, k⟩ : Σ m : ℕ, Fin m) ∈ S :=
        Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Finset.mem_univ k⟩
      have hmax : ratio ⟨n, k⟩ ≤ C := (Finset.le_sup' ratio hmem).trans (le_max_right _ _)
      have hdiv := (div_le_iff₀ hQpos).mp hmax
      simpa only [mul_div_assoc] using hdiv
    · have hge : N_tot ≤ n := by omega
      have hw_nn : 0 ≤ jacobiWeight (γ + 1 / 2) (δ + 1 / 2) (jacobiZero γ δ n k) :=
        jacobiWeight_nonneg _ _ (Set.Ioo_subset_Icc_self (jacobiZero_mem_Ioo hγ hδ n k))
      exact (hAsym n hge k).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_nn) (Nat.cast_pos.mpr hn).le)
  · refine ⟨C_tot, hC_tot, fun n hn k ↦ ?_⟩
    have hge : N_tot ≤ n := by
      by_contra hlt
      push Not at hlt
      exact hS ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Finset.mem_univ k⟩⟩
    exact hAsym n hge k

end GaussJacobiWeightUpperBound

end Polynomial
