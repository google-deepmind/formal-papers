module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.CesaroKernelSummation
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Endpoint Pointwise and Weighted $L^1$ Bounds for Jacobi Cesàro Kernels

This module establishes the Szegő/Dai–Xu endpoint pointwise bounds across all four angular regimes
on $[0, \pi]$ and the uniform weighted-$L^1$ bound
$$n^{-1} \int_{-1}^1 |K_n^{(\alpha,\beta;\gamma)}(1, u)| (1 - u)^{\alpha - 1/2} (1 + u)^\beta
  \, du \le C$$
for all real parameters $\alpha > -1/2$, $\beta > -1/2$, and $\gamma > \alpha - 1/2$, under
standard Lean axioms. The Cesàro monotonicity identity
`PaperLib.Polynomial.jacobiCesaroKernel_eq_sum_lower` and weighted-$L^1$ order-monotonicity
`PaperLib.Polynomial.integral_abs_jacobiCesaroKernel_weighted_le_of_lower` are imported from
`CesaroKernelSummation`.

## Main results

- `PaperLib.Polynomial.exists_pos_abs_jacobiCesaroKernel_cos_le`: four-region pointwise bound for
  $|K_n^{(\alpha,\beta;\gamma)}(1, \cos\theta)|$ on $\theta \in [0, \pi]$ for
  $\alpha, \beta > -1/2$ and $\gamma > -1$.
- `PaperLib.Polynomial.exists_pos_integral_abs_jacobiCesaroKernel_weighted_le`: uniform
  weighted-$L^1$ bound for $\alpha, \beta > -1/2$ and $\gamma > \alpha - 1/2$.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications, Vol. 23, 1975.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer
  Monographs in Mathematics, 2013.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace PaperLib.Polynomial

/-! ### Section 1: Four-Region Endpoint Pointwise Bounds -/

private lemma sum_ringChoose_add_range (γ : ℝ) (M : ℕ) :
    ∑ k ∈ range (M + 1), Ring.choose (γ + (k : ℝ)) k = Ring.choose (γ + 1 + (M : ℝ)) M := by
  have h := sum_ringChoose_add_mul_ringChoose_add γ 0 M
  have h0 : ∀ j ∈ range (M + 1),
      Ring.choose (0 + ((M - j : ℕ) : ℝ)) (M - j) * Ring.choose (γ + (j : ℝ)) j =
        Ring.choose (γ + (j : ℝ)) j := fun j _ ↦ by
    rw [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_mul]
  rw [sum_congr rfl h0, add_zero] at h; exact h

private lemma jacobiCesaroKernel_one_eq_sum (α β γ : ℝ) (n : ℕ) (x : ℝ) :
    jacobiCesaroKernel α β γ n 1 x = (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
      ∑ m ∈ range (n + 1), cesaroWeight α β γ n 0 m * jacobiTerm α β m x := by
  rw [jacobiCesaroKernel_def]; congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  rw [cesaroWeight_zero_of_le _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), jacobiTerm_def]

private lemma exists_pos_inv_ringChoose_add_le {γ : ℝ} (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (Ring.choose (γ + (n : ℝ)) n)⁻¹ ≤ C * (n : ℝ) ^ (-γ) := by
  obtain ⟨c, _, hc, _, hth⟩ := isTheta_ringChoose_add_nat_of_one_le hγ
  refine ⟨c⁻¹, inv_pos.mpr hc, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlow := (hth n hn).1; rw [add_comm] at hlow
  have h1 := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hn_pos γ)) hlow
  rwa [mul_inv, ← Real.rpow_neg hn_pos.le] at h1

private lemma exists_pos_cesaro_region1_le {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤ C * (n : ℝ) ^ (2 * α + 2) := by
  obtain ⟨Ct, hCt, ht⟩ := exists_pos_abs_jacobiTerm_le hα hβ
  have hγ1 : 0 < γ + 1 := by linarith
  have hq1 : 0 < (γ + 2) / (γ + 1) + 1 := add_pos (div_pos (by linarith) hγ1) zero_lt_one
  let C : ℝ := ((γ + 2) / (γ + 1) + 1) * Ct * (2 : ℝ) ^ (2 * α + 1)
  refine ⟨C, by positivity, fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hch_pos : 0 < (Ring.choose (γ + (n : ℝ)) n)⁻¹ := inv_pos.mpr (ringChoose_add_pos hγ n)
  have hsum_w : ∑ m ∈ range (n + 1), Ring.choose (γ + ((n - m : ℕ) : ℝ)) (n - m) =
      Ring.choose (γ + 1 + (n : ℝ)) n := by
    rw [← sum_ringChoose_add_range γ n]
    refine sum_nbij' (fun m ↦ n - m) (fun k ↦ n - k) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro m hm; rw [Finset.mem_range] at hm; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
  have hratio : (Ring.choose (γ + (n : ℝ)) n)⁻¹ * Ring.choose (γ + 1 + (n : ℝ)) n =
      (γ + 1 + (n : ℝ)) / (γ + 1) := by
    rw [ringChoose_add_eq_pochhammer γ n, ringChoose_add_eq_pochhammer (γ + 1) n,
      show γ + 1 + 1 = (γ + 1) + 1 by ring]
    field_simp [(ascPochhammer_eval_pos (a := γ + 1) hγ1 n).ne', hγ1.ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    linear_combination ascPochhammer_eval_succ n (γ + 1)
  rw [jacobiCesaroKernel_one_eq_sum, abs_mul, abs_of_pos hch_pos]
  have htri : |∑ m ∈ range (n + 1), cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| ≤
      (∑ m ∈ range (n + 1), Ring.choose (γ + ((n - m : ℕ) : ℝ)) (n - m)) *
        (Ct * (2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (2 * α + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_; rw [sum_mul]
    refine sum_le_sum fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [cesaroWeight_zero_of_le _ _ _ hmn, abs_mul,
      abs_of_pos (ringChoose_add_pos hγ (n - m))]
    refine mul_le_mul_of_nonneg_left ((ht m θ hθ).trans ?_) (ringChoose_add_pos hγ (n - m)).le
    calc Ct * ((m : ℝ) + 1) ^ (2 * α + 1) ≤ Ct * (2 * (n : ℝ)) ^ (2 * α + 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]) (by linarith)) hCt.le
      _ = _ := by rw [Real.mul_rpow zero_le_two hn_pos.le]; ring
  calc _ ≤ ((Ring.choose (γ + (n : ℝ)) n)⁻¹ * Ring.choose (γ + 1 + (n : ℝ)) n) *
          (Ct * (2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (2 * α + 1)) := by
        rw [← hsum_w, mul_assoc]; exact mul_le_mul_of_nonneg_left htri hch_pos.le
    _ = ((γ + 1 + (n : ℝ)) / (γ + 1)) * (Ct * (2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (2 * α + 1)) := by
        rw [hratio]
    _ ≤ (((γ + 2) / (γ + 1) + 1) * (n : ℝ)) *
          (Ct * (2 : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (2 * α + 1)) := by
        gcongr; rw [div_le_iff₀ hγ1]
        have : (γ + 2) / (γ + 1) * (n : ℝ) * (γ + 1) = (γ + 2) * (n : ℝ) := by field_simp [hγ1.ne']
        nlinarith
    _ = C * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ)) := by simp only [C]; ring
    _ = C * (n : ℝ) ^ (2 * α + 2) := by rw [← Real.rpow_add_one hn_pos.ne']; congr 2; ring

private lemma exists_pos_cesaro_weighted_sum_le {α β γ s : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (hγ : -1 < γ) {r : ℕ} (hr : 1 ≤ r) (hrγ : γ + 2 < (r : ℝ)) (hrs : s + 2 < (r : ℝ)) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
        ∑ m ∈ range (n + 1), |cesaroWeight α β γ n r m| * ((m : ℝ) + 1) ^ (s + (r : ℝ) - 1) ≤
      C * ((n : ℝ) ^ (s - γ) + 1) := by
  obtain ⟨Ci, hCi, hinv⟩ := exists_pos_inv_ringChoose_add_le hγ
  obtain ⟨Cw, hCw, hW⟩ := exists_pos_abs_cesaroWeight_le (γ := γ) hα hβ r hr
  have hk_bound : ∀ k ∈ range r, ∃ Ck > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (-γ) * ∑ m ∈ range (n + 1), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          ((m : ℝ) + 1) ^ (s - ((r - 1 - k : ℕ) : ℝ)) ≤ Ck * ((n : ℝ) ^ (s - γ) + 1) := by
    intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    set j : ℕ := r - 1 - k
    have hjk : (k : ℝ) + (j : ℝ) = (r : ℝ) - 1 := by
      have : (k : ℝ) + (j : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (by omega : k + j + 1 = r)
      linarith
    let Kn := max ((1 / 2 : ℝ) ^ (γ - 1 - (k : ℝ))) ((2 : ℝ) ^ (γ - 1 - (k : ℝ)))
    let Km := max ((1 / 2 : ℝ) ^ (s - (j : ℝ))) ((2 : ℝ) ^ (s - (j : ℝ)))
    have hKn : 0 < Kn := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hKm : 0 < Km := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    let b1 : ℝ := if s - (j : ℝ) < -1 then -(s - (j : ℝ) + 1) - (-1 - (k : ℝ))
      else 1 / 2 - (-1 - (k : ℝ) + 1 / 2)
    let b1' : ℝ := -(-1 - (k : ℝ) + (s - (j : ℝ) + 1))
    obtain ⟨C1, hC1, hp1⟩ := exists_pos_rpow_mul_sum_Ico_window_le (s - (j : ℝ)) (-1 - (k : ℝ)) 0
      0 b1 0 b1'
      (fun h ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by simp only [b1, h, ↓reduceIte]; ring⟩)
      (fun h ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by
        simp only [b1, show ¬(s - (j : ℝ) < -1) by linarith, ↓reduceIte]; ring⟩)
      (fun _ ↦ ⟨by linarith, by simp only [b1']; ring⟩)
    let b2 : ℝ := if γ - 1 - (k : ℝ) < -1 then -(γ - 1 - (k : ℝ) + 1) - (-(j : ℝ))
      else 1 / 2 - (-(j : ℝ) + 1 / 2)
    let b2' : ℝ := -(s - γ - (j : ℝ) + (γ - 1 - (k : ℝ) + 1))
    obtain ⟨C2, hC2, hp2⟩ := exists_pos_rpow_mul_sum_Ico_window_le (γ - 1 - (k : ℝ))
      (s - γ - (j : ℝ)) 0 (s - γ) b2 0 b2'
      (fun h ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by simp only [b2, h, ↓reduceIte]; ring⟩)
      (fun h ↦ ⟨by linarith, by
        simp only [b2, show ¬(γ - 1 - (k : ℝ) < -1) by linarith, ↓reduceIte]; ring⟩)
      (fun _ ↦ ⟨by linarith, by simp only [b2']; ring⟩)
    refine ⟨Kn * (1 + 2 * C1) + Km * (1 + C2), by positivity, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Nat.Ico_zero_eq_range,
      ← sum_Ico_consecutive _ (Nat.zero_le (n / 2 + 1)) (by omega : n / 2 + 1 ≤ n + 1), mul_add]
    have hb1 : (n : ℝ) ^ (-γ) * ∑ m ∈ Finset.Ico 0 (n / 2 + 1),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) * ((m : ℝ) + 1) ^ (s - (j : ℝ)) ≤
        Kn * (1 + 2 * C1) * ((n : ℝ) ^ (s - γ) + 1) := by
      set S1 := ∑ m ∈ Finset.Ico 0 (n / 2 + 1), ((m : ℝ) + 1) ^ (s - (j : ℝ))
      have hS1 : (n : ℝ) ^ (-1 - (k : ℝ)) * S1 ≤ 1 + 2 * C1 := by
        rw [show S1 = 1 + ∑ m ∈ Finset.Ico 1 (n / 2 + 1), ((m : ℝ) + 1) ^ (s - (j : ℝ)) by
          simp only [S1]; rw [← sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ n / 2 + 1)]
          simp]
        have hw := hp1 n 1 (n / 2 + 1) hn le_rfl (by omega) (by omega) 1 zero_lt_one (by linarith)
          (by norm_num)
        simp only [Real.one_rpow, mul_one, Real.rpow_zero] at hw
        have h0 : (n : ℝ) ^ (-1 - (k : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith [mul_add ((n : ℝ) ^ (-1 - (k : ℝ))) 1
          (∑ m ∈ Finset.Ico 1 (n / 2 + 1), ((m : ℝ) + 1) ^ (s - (j : ℝ)))]
      calc _ ≤ (n : ℝ) ^ (-γ) * ∑ m ∈ Finset.Ico 0 (n / 2 + 1),
              (Kn * (n : ℝ) ^ (γ - 1 - (k : ℝ))) * ((m : ℝ) + 1) ^ (s - (j : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
              (rpow_le_half_two _ (by positivity) hn_pos
                (by have : m ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
                    exact_mod_cast (by omega : n ≤ 2 * (n - m + 1)))
                (by exact_mod_cast (by omega : n - m + 1 ≤ 2 * n))) (by positivity)) (by positivity)
        _ = Kn * ((n : ℝ) ^ (-1 - (k : ℝ)) * S1) := by
            rw [← mul_sum, show (n : ℝ) ^ (-γ) * (Kn * (n : ℝ) ^ (γ - 1 - (k : ℝ)) * S1) =
              Kn * (((n : ℝ) ^ (-γ) * (n : ℝ) ^ (γ - 1 - (k : ℝ))) * S1) by ring,
              ← Real.rpow_add hn_pos]; congr 3; ring
        _ ≤ Kn * (1 + 2 * C1) := mul_le_mul_of_nonneg_left hS1 hKn.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (by linarith [Real.rpow_nonneg hn_pos.le (s - γ)])
    have hb2 : (n : ℝ) ^ (-γ) * ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) * ((m : ℝ) + 1) ^ (s - (j : ℝ)) ≤
        Km * (1 + C2) * ((n : ℝ) ^ (s - γ) + 1) := by
      set S2 := ∑ d ∈ Finset.Ico 0 (n - n / 2), ((d : ℝ) + 1) ^ (γ - 1 - (k : ℝ))
      have hre : ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) = S2 := by
        refine sum_nbij' (fun m ↦ n - m) (fun d ↦ n - d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; omega
        · intro d hd; rw [Finset.mem_Ico] at hd; omega
      have hS2 : (n : ℝ) ^ (s - γ - (j : ℝ)) * S2 ≤ (1 + C2) * ((n : ℝ) ^ (s - γ) + 1) := by
        rcases eq_or_ne (n - n / 2) 0 with h0 | hne
        · simp only [S2, h0, Finset.Ico_self, sum_empty, mul_zero]; positivity
        · rw [show S2 = 1 + ∑ d ∈ Finset.Ico 1 (n - n / 2), ((d : ℝ) + 1) ^ (γ - 1 - (k : ℝ)) by
            simp only [S2]; rw [← sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.pos_of_ne_zero hne)]
            simp]
          have hw := hp2 n 1 (n - n / 2) hn le_rfl (Nat.pos_of_ne_zero hne) (by omega) 1
            zero_lt_one (by linarith) (by norm_num)
          simp only [Real.one_rpow, mul_one, Real.rpow_zero] at hw
          have h0 : (n : ℝ) ^ (s - γ - (j : ℝ)) ≤ (n : ℝ) ^ (s - γ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [Nat.cast_nonneg (α := ℝ) j])
          linarith [mul_add ((n : ℝ) ^ (s - γ - (j : ℝ))) 1
            (∑ d ∈ Finset.Ico 1 (n - n / 2), ((d : ℝ) + 1) ^ (γ - 1 - (k : ℝ)))]
      calc _ ≤ (n : ℝ) ^ (-γ) * ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1),
              ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) * (Km * (n : ℝ) ^ (s - (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
              (rpow_le_half_two _ (by positivity) hn_pos
                (by have hlo : n / 2 + 1 ≤ m := (Finset.mem_Ico.mp hm).1
                    exact_mod_cast (by omega : n ≤ 2 * (m + 1)))
                (by have hhi : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
                    exact_mod_cast (by omega : m + 1 ≤ 2 * n))) (by positivity)) (by positivity)
        _ = Km * ((n : ℝ) ^ (s - γ - (j : ℝ)) * S2) := by
            rw [← sum_mul, hre, show (n : ℝ) ^ (-γ) * (S2 * (Km * (n : ℝ) ^ (s - (j : ℝ)))) =
              Km * (((n : ℝ) ^ (-γ) * (n : ℝ) ^ (s - (j : ℝ))) * S2) by ring,
              ← Real.rpow_add hn_pos]; congr 3; ring
        _ ≤ Km * ((1 + C2) * ((n : ℝ) ^ (s - γ) + 1)) := mul_le_mul_of_nonneg_left hS2 hKm.le
        _ = _ := by ring
    linarith
  choose Cfun hCfun using hk_bound
  refine ⟨Ci * Cw * ∑ k ∈ (range r).attach, Cfun k.val k.property,
    mul_pos (mul_pos hCi hCw) (sum_pos (fun k _ ↦ (hCfun k.val k.property).1)
      ⟨⟨0, Finset.mem_range.mpr (by omega)⟩, mem_attach _ _⟩), fun n hn ↦ ?_⟩
  have h1 : ∑ m ∈ range (n + 1), |cesaroWeight α β γ n r m| * ((m : ℝ) + 1) ^ (s + (r : ℝ) - 1) ≤
      Cw * ∑ k ∈ range r, ∑ m ∈ range (n + 1), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
        ((m : ℝ) + 1) ^ (s - ((r - 1 - k : ℕ) : ℝ)) := by
    rw [sum_comm, mul_sum]; refine sum_le_sum fun m hm ↦ ?_
    calc _ ≤ (Cw * ∑ k ∈ range r, ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
              ((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ))) *
            ((m : ℝ) + 1) ^ (s + (r : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (hW n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
            (by positivity)
      _ = _ := by
          rw [mul_assoc, sum_mul]; congr 1; refine sum_congr rfl fun k hk ↦ ?_
          have hkr : k < r := Finset.mem_range.mp hk
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2
          have h1 : ((2 * (r - 1) - k : ℕ) : ℝ) + (k : ℝ) + 2 = 2 * (r : ℝ) := by
            exact_mod_cast (by omega : (2 * (r - 1) - k) + k + 2 = 2 * r)
          have h2 : ((r - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = (r : ℝ) := by
            exact_mod_cast (by omega : (r - 1 - k) + k + 1 = r)
          linarith
  calc _ ≤ (Ci * (n : ℝ) ^ (-γ)) * (Cw * ∑ k ∈ range r, ∑ m ∈ range (n + 1),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (s - ((r - 1 - k : ℕ) : ℝ))) :=
        mul_le_mul (hinv n hn) h1 (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = Ci * Cw * ∑ k ∈ (range r).attach, ((n : ℝ) ^ (-γ) * ∑ m ∈ range (n + 1),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k.val : ℝ)) *
            ((m : ℝ) + 1) ^ (s - ((r - 1 - k.val : ℕ) : ℝ))) := by
        rw [← sum_attach (range r), mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Ci * Cw * ∑ k ∈ (range r).attach, Cfun k.val k.property * ((n : ℝ) ^ (s - γ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ (hCfun k.val k.property).2 n hn)
            (by positivity)
    _ = _ := by rw [← sum_mul]; ring

private lemma exists_pos_cesaro_r2_bnd_s {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ Cs > (0 : ℝ), ∀ n A : ℕ, 1 ≤ n → 1 ≤ A → 4 * A < n →
      ∀ θ ∈ Icc (n : ℝ)⁻¹ (Real.pi / 2), θ⁻¹ ≤ (A : ℝ) → (A : ℝ) ≤ 3 * θ⁻¹ →
      (n : ℝ) ^ (-γ) * (|cesaroShiftWeight α β γ n s A *
          jacobiShiftTerm α β (s + 1) (A - 1) (Real.cos θ)| +
        |cesaroShiftWeight α β γ n s (n - A) *
          jacobiShiftTerm α β (s + 1) (n - A - 1) (Real.cos θ)|) ≤
      Cs * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
  obtain ⟨Csw, hCsw, hSW⟩ := exists_pos_abs_cesaroShiftWeight_le (γ := γ) hα hβ s hs
  obtain ⟨Cjs, hCjs, hJs⟩ := exists_pos_abs_jacobiShiftTerm_angle_le hα hβ (s + 1)
  have hk_bnd : ∀ k ∈ range s, ∃ Ck > (0 : ℝ), ∀ n A : ℕ, 1 ≤ n → 1 ≤ A → 4 * A < n →
      ∀ θ : ℝ, 0 < θ → 1 ≤ (n : ℝ) * θ → θ⁻¹ ≤ (A : ℝ) → (A : ℝ) ≤ 3 * θ⁻¹ →
      (n : ℝ) ^ (-γ) * (((n - A : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          ((A : ℝ) + 1) ^ (-((2 * s - 1 - k : ℕ) : ℝ)) *
          (((A - 1 : ℕ) : ℝ) + 1) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2) *
          θ ^ (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2))) +
      (n : ℝ) ^ (-γ) * (((n - (n - A) : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          (((n - A : ℕ) : ℝ) + 1) ^ (-((2 * s - 1 - k : ℕ) : ℝ)) *
          (((n - A - 1 : ℕ) : ℝ) + 1) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2) *
          θ ^ (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2))) ≤
      Ck * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
    intro k hk
    have hks : k < s := Finset.mem_range.mp hk
    have h2s : ((2 * s - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = 2 * (s : ℝ) := by
      exact_mod_cast (by omega : (2 * s - 1 - k) + k + 1 = 2 * s)
    obtain ⟨Ka, hKa, hqa⟩ := exists_pos_rpow_quad_lo (-γ) (γ - 1 - (k : ℝ))
      (-((2 * s - 1 - k : ℕ) : ℝ)) (α + ((s + 1 : ℕ) : ℝ) - 1 / 2)
      (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2)) 0 (-(2 * α + 2))
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast; linarith)
    obtain ⟨Kb, hKb, hqb⟩ := exists_pos_rpow_quad_hi (-γ) (γ - 1 - (k : ℝ))
      (-((2 * s - 1 - k : ℕ) : ℝ)) (α + ((s + 1 : ℕ) : ℝ) - 1 / 2)
      (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2)) (α + 1 / 2 - γ) (-(α + γ + 3 / 2))
      (by have : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hks
          push_cast; linarith) (by push_cast; linarith)
    refine ⟨max Ka Kb, lt_of_lt_of_le hKa (le_max_left _ _),
      fun n A hn hA h4A θ hθ h1 hAlo hAhi ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have ht1 := hqa (n : ℝ) θ ((n - A : ℕ) + 1 : ℝ) ((A : ℝ) + 1) (((A - 1 : ℕ) : ℝ) + 1)
      hn_pos hθ h1 (by positivity) (by exact_mod_cast (by omega : n ≤ 2 * (n - A + 1)))
      (by exact_mod_cast (by omega : n - A + 1 ≤ 2 * n)) (by positivity) (by linarith)
      (by linarith) (by positivity)
      (by rw [show (((A - 1 : ℕ) : ℝ) + 1) = (A : ℝ) by exact_mod_cast (by omega : A - 1 + 1 = A)]
          exact hAlo)
      (by rw [show (((A - 1 : ℕ) : ℝ) + 1) = (A : ℝ) by exact_mod_cast (by omega : A - 1 + 1 = A)]
          linarith)
    simp only [Real.rpow_zero, one_mul] at ht1
    have ht2 := hqb (n : ℝ) θ ((n - (n - A) : ℕ) + 1 : ℝ) (((n - A : ℕ) : ℝ) + 1)
      (((n - A - 1 : ℕ) : ℝ) + 1) hn_pos hθ h1 (by positivity)
      (by rw [show ((n - (n - A) : ℕ) + 1 : ℝ) = (A : ℝ) + 1 by
            exact_mod_cast (by omega : n - (n - A) + 1 = A + 1)]; linarith)
      (by rw [show ((n - (n - A) : ℕ) + 1 : ℝ) = (A : ℝ) + 1 by
            exact_mod_cast (by omega : n - (n - A) + 1 = A + 1)]; linarith)
      (by positivity) (by exact_mod_cast (by omega : n ≤ 2 * (n - A + 1)))
      (by exact_mod_cast (by omega : n - A + 1 ≤ 2 * n)) (by positivity)
      (by exact_mod_cast (by omega : n ≤ 2 * (n - A - 1 + 1)))
      (by exact_mod_cast (by omega : n - A - 1 + 1 ≤ 2 * n))
    calc _ ≤ max Ka Kb * θ ^ (-(2 * α + 2)) +
            max Ka Kb * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2))) :=
          add_le_add (ht1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (ht2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      _ = _ := by ring
  choose Cfk hCfk using hk_bnd
  refine ⟨Csw * Cjs * ∑ k ∈ (range s).attach, Cfk k.val k.property,
    mul_pos (mul_pos hCsw hCjs) (sum_pos (fun k _ ↦ (hCfk k.val k.property).1)
      ⟨⟨0, Finset.mem_range.mpr (by omega)⟩, mem_attach _ _⟩),
    fun n A hn hA h4A θ hθ hAlo hAhi ↦ ?_⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hn)) hθ.1
  have h1 : 1 ≤ (n : ℝ) * θ := by
    have := mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg n)
    rwa [mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne'] at this
  have hA_b := mul_le_mul (hSW n A (by omega)) (hJs (A - 1) θ ⟨hθ_pos, hθ.2⟩) (abs_nonneg _)
    (by positivity)
  have hB_b := mul_le_mul (hSW n (n - A) (Nat.sub_le n A)) (hJs (n - A - 1) θ ⟨hθ_pos, hθ.2⟩)
    (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_mul]
  calc _ ≤ (n : ℝ) ^ (-γ) * ((Csw * ∑ k ∈ range s, ((n - A : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((A : ℝ) + 1) ^ (-((2 * s - 1 - k : ℕ) : ℝ))) *
            (Cjs * (((A - 1 : ℕ) : ℝ) + 1) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2) *
              θ ^ (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2))) +
          (Csw * ∑ k ∈ range s, ((n - (n - A) : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            (((n - A : ℕ) : ℝ) + 1) ^ (-((2 * s - 1 - k : ℕ) : ℝ))) *
            (Cjs * (((n - A - 1 : ℕ) : ℝ) + 1) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2) *
              θ ^ (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hA_b hB_b) (by positivity)
    _ = Csw * Cjs * ∑ k ∈ (range s).attach, ((n : ℝ) ^ (-γ) * (((n - A : ℕ) + 1 : ℝ) ^
          (γ - 1 - (k.val : ℝ)) * ((A : ℝ) + 1) ^ (-((2 * s - 1 - k.val : ℕ) : ℝ)) *
          (((A - 1 : ℕ) : ℝ) + 1) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2) *
          θ ^ (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2))) + (n : ℝ) ^ (-γ) *
          (((n - (n - A) : ℕ) + 1 : ℝ) ^ (γ - 1 - (k.val : ℝ)) *
          (((n - A : ℕ) : ℝ) + 1) ^ (-((2 * s - 1 - k.val : ℕ) : ℝ)) *
          (((n - A - 1 : ℕ) : ℝ) + 1) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2) *
          θ ^ (-(α + ((s + 1 : ℕ) : ℝ) + 1 / 2)))) := by
        rw [mul_add, mul_sum, mul_sum, sum_mul, sum_mul, mul_sum, mul_sum, ← sum_add_distrib,
          ← sum_attach (range s), mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Csw * Cjs * ∑ k ∈ (range s).attach, Cfk k.val k.property *
          ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦
          (hCfk k.val k.property).2 n A hn hA h4A θ hθ_pos h1 hAlo hAhi) (by positivity)
    _ = _ := by rw [← sum_mul]; ring

private lemma exists_pos_cesaro_r2_int {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (hγ : -1 < γ) {r : ℕ} (hr : 1 ≤ r) (hrγ : γ + 2 < (r : ℝ)) (hrα : α + 3 / 2 ≤ (r : ℝ)) :
    ∃ C > (0 : ℝ), ∀ n A : ℕ, 1 ≤ n → 1 ≤ A → 4 * A < n →
      ∀ θ ∈ Icc (n : ℝ)⁻¹ (Real.pi / 2), θ⁻¹ ≤ (A : ℝ) →
      (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
        |∑ m ∈ Finset.Ico A (n - A), cesaroWeight α β γ n r m *
          jacobiShiftTerm α β r m (Real.cos θ)| ≤
      C * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
  obtain ⟨Ci, hCi, hinv⟩ := exists_pos_inv_ringChoose_add_le hγ
  obtain ⟨Cw, hCw, hW⟩ := exists_pos_abs_cesaroWeight_le (γ := γ) hα hβ r hr
  obtain ⟨Cjr, hCjr, hJr⟩ := exists_pos_abs_jacobiShiftTerm_angle_le hα hβ r
  have hint_k : ∀ k ∈ range r, ∃ Ck > (0 : ℝ), ∀ n A : ℕ, 1 ≤ n → 1 ≤ A → 4 * A < n →
      ∀ θ : ℝ, 0 < θ → 1 ≤ (n : ℝ) * θ → θ⁻¹ ≤ (A : ℝ) →
      (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
        ∑ m ∈ Finset.Ico A (n - A), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          ((m : ℝ) + 1) ^ (α + 1 / 2 - ((r - 1 - k : ℕ) : ℝ)) ≤
      Ck * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
    intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    set j : ℕ := r - 1 - k
    have hjk : (k : ℝ) + (j : ℝ) = (r : ℝ) - 1 := by
      have : (k : ℝ) + (j : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (by omega : k + j + 1 = r)
      linarith
    let Kn := max ((1 / 2 : ℝ) ^ (γ - 1 - (k : ℝ))) ((2 : ℝ) ^ (γ - 1 - (k : ℝ)))
    let Km := max ((1 / 2 : ℝ) ^ (α + 1 / 2 - (j : ℝ))) ((2 : ℝ) ^ (α + 1 / 2 - (j : ℝ)))
    have hKn : 0 < Kn := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hKm : 0 < Km := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨C1, hC1, hp1⟩ := exists_pos_rpow_mul_sum_Ico_window_le (α + 1 / 2 - (j : ℝ))
      (-1 - (k : ℝ)) (-(α + (r : ℝ) + 1 / 2)) 0 (-(2 * α + 2)) 0 (-(2 * α + 2))
      (fun _ ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩)
      (fun _ ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩)
      (fun _ ↦ ⟨by linarith, by linarith⟩)
    obtain ⟨C2, hC2, hp2⟩ := exists_pos_rpow_mul_sum_Ico_window_le (γ - 1 - (k : ℝ))
      (α + 1 / 2 - γ - (j : ℝ)) (-(α + (r : ℝ) + 1 / 2)) (α + 1 / 2 - γ) (-(α + γ + 3 / 2))
      0 (-(2 * α + 2))
      (fun _ ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith⟩)
      (fun _ ↦ ⟨by linarith, by linarith⟩) (fun _ ↦ ⟨by linarith, by linarith⟩)
    refine ⟨2 * Kn * C1 + Km * C2, by positivity, fun n A hn hA h4A θ hθ h1 hAlo ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← sum_Ico_consecutive _ (by omega : A ≤ n / 2) (by omega : n / 2 ≤ n - A), mul_add]
    have hb1 : (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
          ∑ m ∈ Finset.Ico A (n / 2), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (α + 1 / 2 - (j : ℝ)) ≤ 2 * Kn * C1 * θ ^ (-(2 * α + 2)) := by
      set S1 := ∑ m ∈ Finset.Ico A (n / 2), ((m : ℝ) + 1) ^ (α + 1 / 2 - (j : ℝ))
      have hw1 := hp1 n A (n / 2) hn hA (by omega) (by omega) θ hθ h1 hAlo
      simp only [Real.rpow_zero, one_mul] at hw1
      calc _ ≤ (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
              ∑ m ∈ Finset.Ico A (n / 2), (Kn * (n : ℝ) ^ (γ - 1 - (k : ℝ))) *
                ((m : ℝ) + 1) ^ (α + 1 / 2 - (j : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
              (rpow_le_half_two _ (by positivity) hn_pos
                (by have : m < n / 2 := (Finset.mem_Ico.mp hm).2
                    exact_mod_cast (by omega : n ≤ 2 * (n - m + 1)))
                (by exact_mod_cast (by omega : n - m + 1 ≤ 2 * n))) (by positivity)) (by positivity)
        _ = Kn * ((n : ℝ) ^ (-1 - (k : ℝ)) * θ ^ (-(α + (r : ℝ) + 1 / 2)) * S1) := by
            rw [← mul_sum, show (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
              (Kn * (n : ℝ) ^ (γ - 1 - (k : ℝ)) * S1) = Kn * (((n : ℝ) ^ (-γ) *
                (n : ℝ) ^ (γ - 1 - (k : ℝ))) * θ ^ (-(α + (r : ℝ) + 1 / 2)) * S1) by ring,
              ← Real.rpow_add hn_pos]; congr 4; ring
        _ ≤ Kn * (C1 * (θ ^ (-(2 * α + 2)) + θ ^ (-(2 * α + 2)))) :=
            mul_le_mul_of_nonneg_left hw1 hKn.le
        _ = _ := by ring
    have hb2 : (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
          ∑ m ∈ Finset.Ico (n / 2) (n - A), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (α + 1 / 2 - (j : ℝ)) ≤
        Km * C2 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
      set S2 := ∑ d ∈ Finset.Ico (A + 1) (n - n / 2 + 1), ((d : ℝ) + 1) ^ (γ - 1 - (k : ℝ))
      have hre : ∑ m ∈ Finset.Ico (n / 2) (n - A),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) = S2 := by
        refine sum_nbij' (fun m ↦ n - m) (fun d ↦ n - d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; omega
        · intro d hd; rw [Finset.mem_Ico] at hd; omega
      have hw2 := hp2 n (A + 1) (n - n / 2 + 1) hn (by omega) (by omega) (by omega) θ hθ h1
        (by push_cast; linarith)
      simp only [Real.rpow_zero, one_mul] at hw2
      calc _ ≤ (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
              ∑ m ∈ Finset.Ico (n / 2) (n - A), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
                (Km * (n : ℝ) ^ (α + 1 / 2 - (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
              (rpow_le_half_two _ (by positivity) hn_pos
                (by have hlo : n / 2 ≤ m := (Finset.mem_Ico.mp hm).1
                    exact_mod_cast (by omega : n ≤ 2 * (m + 1)))
                (by have hhi : m < n - A := (Finset.mem_Ico.mp hm).2
                    exact_mod_cast (by omega : m + 1 ≤ 2 * n))) (by positivity)) (by positivity)
        _ = Km * ((n : ℝ) ^ (α + 1 / 2 - γ - (j : ℝ)) * θ ^ (-(α + (r : ℝ) + 1 / 2)) * S2) := by
            rw [← sum_mul, hre, show (n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
              (S2 * (Km * (n : ℝ) ^ (α + 1 / 2 - (j : ℝ)))) = Km * (((n : ℝ) ^ (-γ) *
                (n : ℝ) ^ (α + 1 / 2 - (j : ℝ))) * θ ^ (-(α + (r : ℝ) + 1 / 2)) * S2) by ring,
              ← Real.rpow_add hn_pos]; congr 4; ring
        _ ≤ Km * (C2 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) +
              θ ^ (-(2 * α + 2)))) := mul_le_mul_of_nonneg_left hw2 hKm.le
        _ = _ := by ring
    calc _ ≤ 2 * Kn * C1 * θ ^ (-(2 * α + 2)) +
            Km * C2 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) :=
          add_le_add hb1 hb2
      _ ≤ _ := by
          have : 0 ≤ 2 * Kn * C1 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2))) := by
            positivity
          linarith
  choose Cik hCik using hint_k
  refine ⟨Ci * Cw * Cjr * ∑ k ∈ (range r).attach, Cik k.val k.property,
    mul_pos (mul_pos (mul_pos hCi hCw) hCjr) (sum_pos (fun k _ ↦ (hCik k.val k.property).1)
      ⟨⟨0, Finset.mem_range.mpr (by omega)⟩, mem_attach _ _⟩),
    fun n A hn hA h4A θ hθ hAlo ↦ ?_⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hn)) hθ.1
  have h1 : 1 ≤ (n : ℝ) * θ := by
    have := mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg n)
    rwa [mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne'] at this
  have hsum : |∑ m ∈ Finset.Ico A (n - A), cesaroWeight α β γ n r m *
        jacobiShiftTerm α β r m (Real.cos θ)| ≤
      Cw * Cjr * θ ^ (-(α + (r : ℝ) + 1 / 2)) * ∑ k ∈ range r, ∑ m ∈ Finset.Ico A (n - A),
        ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          ((m : ℝ) + 1) ^ (α + 1 / 2 - ((r - 1 - k : ℕ) : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_; rw [sum_comm, mul_sum]
    refine sum_le_sum fun m hm ↦ ?_; rw [abs_mul]
    have hmn : m ≤ n := by have := (Finset.mem_Ico.mp hm).2; omega
    calc _ ≤ (Cw * ∑ k ∈ range r, ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ))) *
          (Cjr * ((m : ℝ) + 1) ^ (α + (r : ℝ) - 1 / 2) * θ ^ (-(α + (r : ℝ) + 1 / 2))) :=
          mul_le_mul (hW n m hmn) (hJr m θ ⟨hθ_pos, hθ.2⟩) (abs_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_sum, sum_mul, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
          have hkr : k < r := Finset.mem_range.mp hk
          rw [show Cw * (((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ))) *
            (Cjr * ((m : ℝ) + 1) ^ (α + (r : ℝ) - 1 / 2) * θ ^ (-(α + (r : ℝ) + 1 / 2))) =
            Cw * Cjr * θ ^ (-(α + (r : ℝ) + 1 / 2)) * (((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
              (((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ)) *
                ((m : ℝ) + 1) ^ (α + (r : ℝ) - 1 / 2))) by ring,
            ← Real.rpow_add (by positivity)]
          congr 3
          have h1 : ((2 * (r - 1) - k : ℕ) : ℝ) + (k : ℝ) + 2 = 2 * (r : ℝ) := by
            exact_mod_cast (by omega : (2 * (r - 1) - k) + k + 2 = 2 * r)
          have h2 : ((r - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = (r : ℝ) := by
            exact_mod_cast (by omega : (r - 1 - k) + k + 1 = r)
          linarith
  calc _ ≤ (Ci * (n : ℝ) ^ (-γ)) * (Cw * Cjr * θ ^ (-(α + (r : ℝ) + 1 / 2)) * ∑ k ∈ range r,
          ∑ m ∈ Finset.Ico A (n - A), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (α + 1 / 2 - ((r - 1 - k : ℕ) : ℝ))) :=
        mul_le_mul (hinv n hn) hsum (abs_nonneg _) (by positivity)
    _ = Ci * Cw * Cjr * ∑ k ∈ (range r).attach, ((n : ℝ) ^ (-γ) * θ ^ (-(α + (r : ℝ) + 1 / 2)) *
          ∑ m ∈ Finset.Ico A (n - A), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k.val : ℝ)) *
            ((m : ℝ) + 1) ^ (α + 1 / 2 - ((r - 1 - k.val : ℕ) : ℝ))) := by
        rw [← sum_attach (range r), mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Ci * Cw * Cjr * ∑ k ∈ (range r).attach, Cik k.val k.property *
          ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦
          (hCik k.val k.property).2 n A hn hA h4A θ hθ_pos h1 hAlo) (by positivity)
    _ = _ := by rw [← sum_mul]; ring

private lemma exists_pos_cesaro_region2_le {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (hγ : -1 < γ) {r : ℕ} (hr : 1 ≤ r) (hrγ : γ + 2 < (r : ℝ)) (hrα : α + 3 / 2 ≤ (r : ℝ)) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (n : ℝ)⁻¹ (Real.pi / 2),
      |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤
        C * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
  obtain ⟨Cr1, hCr1, hR1⟩ := exists_pos_cesaro_region1_le hα hβ hγ
  obtain ⟨Ci, hCi, hinv⟩ := exists_pos_inv_ringChoose_add_le hγ
  obtain ⟨Cw0, hCw0, hW0⟩ := exists_pos_abs_ringChoose_add_nat_le γ
  obtain ⟨Ct, hCt, hT⟩ := exists_pos_abs_jacobiTerm_le hα hβ
  obtain ⟨Cta, hCta, hTa⟩ := exists_pos_abs_jacobiTerm_angle_le hα hβ
  obtain ⟨Cj1, hCj1, hJ1⟩ := exists_pos_abs_jacobiShiftTerm_angle_le hα hβ 1
  obtain ⟨Cint, hCint, hInt⟩ := exists_pos_cesaro_r2_int hα hβ hγ hr hrγ hrα
  obtain ⟨Ka0, hKa0, hqa0⟩ := exists_pos_rpow_quad_lo (-γ) γ 0 (α + (1 : ℕ) - 1 / 2)
    (-(α + (1 : ℕ) + 1 / 2)) 0 (-(2 * α + 2)) (by linarith) (by push_cast; ring)
  obtain ⟨Kb0, hKb0, hqb0⟩ := exists_pos_rpow_quad_hi (-γ) γ 0 (α + (1 : ℕ) - 1 / 2)
    (-(α + (1 : ℕ) + 1 / 2)) (α + 1 / 2 - γ) (-(α + γ + 3 / 2)) (by push_cast; linarith)
    (by push_cast; ring)
  have hbnd_s : ∀ s ∈ Finset.Ico 1 r, ∃ Cs > (0 : ℝ), ∀ n A : ℕ, 1 ≤ n → 1 ≤ A → 4 * A < n →
      ∀ θ ∈ Icc (n : ℝ)⁻¹ (Real.pi / 2), θ⁻¹ ≤ (A : ℝ) → (A : ℝ) ≤ 3 * θ⁻¹ →
      (n : ℝ) ^ (-γ) * (|cesaroShiftWeight α β γ n s A *
          jacobiShiftTerm α β (s + 1) (A - 1) (Real.cos θ)| +
        |cesaroShiftWeight α β γ n s (n - A) *
          jacobiShiftTerm α β (s + 1) (n - A - 1) (Real.cos θ)|) ≤
      Cs * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) :=
    fun s hs ↦ exists_pos_cesaro_r2_bnd_s hα hβ s (Finset.mem_Ico.mp hs).1
  choose Cbs hCbs using hbnd_s
  let Kγ := max ((1 / 2 : ℝ) ^ γ) ((2 : ℝ) ^ γ)
  let Kα := max ((1 / 2 : ℝ) ^ (α + 1 / 2)) ((2 : ℝ) ^ (α + 1 / 2))
  have hKγ : 0 < Kγ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hKα : 0 < Kα := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hαp : 0 < 1 + (2 * α + 2)⁻¹ := add_pos zero_lt_one (inv_pos.mpr (by linarith))
  have hγp : 0 < 1 + (γ + 1)⁻¹ := add_pos zero_lt_one (inv_pos.mpr (by linarith))
  let CcaseA : ℝ := Cr1 * (12 : ℝ) ^ (2 * α + 2)
  let Cpart1 : ℝ := Ci * Cw0 * Kγ * Ct * (1 + (2 * α + 2)⁻¹) * (6 : ℝ) ^ (2 * α + 2)
  let Cpart2 : ℝ := Ci * Cw0 * Cta * Kα * (1 + (γ + 1)⁻¹) * (9 : ℝ) ^ (γ + 1)
  let Cb0 : ℝ := Ci * Cw0 * Cj1 * (Ka0 + Kb0)
  let Cbsum : ℝ := Ci * ∑ s ∈ (Finset.Ico 1 r).attach, Cbs s.val s.property
  have hCbsum_nn : 0 ≤ Cbsum :=
      mul_nonneg hCi.le (sum_nonneg fun s _ ↦ (hCbs s.val s.property).1.le)
  let Ctot : ℝ := max CcaseA (Cpart1 + Cpart2 + Cb0 + Cbsum + Cint)
  refine ⟨Ctot, lt_of_lt_of_le (by positivity : 0 < CcaseA) (le_max_left _ _),
    fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hθ_pos : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hn_pos) hθ.1
  have hθi : 0 < θ⁻¹ := inv_pos.mpr hθ_pos
  have h1 : 1 ≤ (n : ℝ) * θ := by
    have := mul_le_mul_of_nonneg_left hθ.1 hn_pos.le
    rwa [mul_inv_cancel₀ hn_pos.ne'] at this
  set A : ℕ := ⌊θ⁻¹⌋₊ + 1
  have hA1 : 1 ≤ A := Nat.succ_pos _
  have hAlo : θ⁻¹ ≤ (A : ℝ) := by
    simp only [A, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one θ⁻¹).le
  have hAhi : (A : ℝ) ≤ 3 * θ⁻¹ := by
    have hfl : (⌊θ⁻¹⌋₊ : ℝ) ≤ θ⁻¹ := Nat.floor_le hθi.le
    have h12 : 1 ≤ 2 * θ⁻¹ := by
      have hθ2 : θ ≤ 2 := hθ.2.trans (by linarith [Real.pi_le_four])
      have := mul_le_mul_of_nonneg_right hθ2 hθi.le
      rwa [mul_inv_cancel₀ hθ_pos.ne'] at this
    push_cast [A]; linarith
  by_cases h4A : n ≤ 4 * A
  · have hpow : (n : ℝ) ^ (2 * α + 2) ≤ (12 : ℝ) ^ (2 * α + 2) * θ ^ (-(2 * α + 2)) := by
      calc _ ≤ (12 * θ⁻¹) ^ (2 * α + 2) := Real.rpow_le_rpow hn_pos.le
            (by linarith [show (n : ℝ) ≤ 4 * (A : ℝ) by exact_mod_cast h4A]) (by linarith)
        _ = _ := by rw [Real.mul_rpow (by positivity) hθi.le, Real.inv_rpow hθ_pos.le,
            Real.rpow_neg hθ_pos.le]
    have hR := (hR1 n hn θ ⟨hθ_pos.le, hθ.2⟩).trans (mul_le_mul_of_nonneg_left hpow hCr1.le)
    have hle1 : CcaseA ≤ Ctot := le_max_left _ _
    have hnn1 : 0 ≤ (n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) := by positivity
    have hnn2 : 0 ≤ θ ^ (-(2 * α + 2)) := by positivity
    calc |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤ CcaseA * θ ^ (-(2 * α + 2)) := by
          simp only [CcaseA]; linarith
      _ ≤ Ctot * θ ^ (-(2 * α + 2)) := mul_le_mul_of_nonneg_right hle1 hnn2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (lt_of_lt_of_le (by positivity) hle1).le
  · push Not at h4A
    set B : ℕ := n - A
    have hA1_r : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    rw [jacobiCesaroKernel_one_eq_sum, abs_mul, abs_of_pos (inv_pos.mpr (ringChoose_add_pos hγ n)),
      ← Nat.Ico_zero_eq_range,
      ← sum_Ico_consecutive _ (Nat.zero_le A) (by omega : A ≤ n + 1),
      ← sum_Ico_consecutive _ (by omega : A ≤ B) (by omega : B ≤ n + 1)]
    have hp1 : (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
          |∑ m ∈ Finset.Ico 0 A, cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| ≤
        Cpart1 * θ ^ (-(2 * α + 2)) := by
      have hA1_le : ((A : ℝ) + 1) ^ (2 * α + 2) ≤ (6 : ℝ) ^ (2 * α + 2) * θ ^ (-(2 * α + 2)) := by
        calc _ ≤ (6 * θ⁻¹) ^ (2 * α + 2) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = _ := by rw [Real.mul_rpow (by positivity) hθi.le, Real.inv_rpow hθ_pos.le,
              Real.rpow_neg hθ_pos.le]
      have hsum : |∑ m ∈ Finset.Ico 0 A, cesaroWeight α β γ n 0 m *
            jacobiTerm α β m (Real.cos θ)| ≤ Cw0 * Kγ * (n : ℝ) ^ γ * Ct *
            ((1 + (2 * α + 2)⁻¹) * ((6 : ℝ) ^ (2 * α + 2) * θ ^ (-(2 * α + 2)))) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ (Cw0 * Kγ * (n : ℝ) ^ γ * Ct) *
                ∑ m ∈ Finset.Ico 0 A, ((m : ℝ) + 1) ^ (2 * α + 1) := by
              rw [mul_sum]; refine sum_le_sum fun m hm ↦ ?_
              have hmn : m ≤ n := by have := (Finset.mem_Ico.mp hm).2; omega
              rw [abs_mul, cesaroWeight_zero_of_le _ _ _ hmn]
              have hnm := rpow_le_half_two γ (a := ((n - m : ℕ) + 1 : ℝ)) (by positivity) hn_pos
                (by have : m < A := (Finset.mem_Ico.mp hm).2
                    exact_mod_cast (by omega : n ≤ 2 * (n - m + 1)))
                (by exact_mod_cast (by omega : n - m + 1 ≤ 2 * n))
              calc _ ≤ (Cw0 * (Kγ * (n : ℝ) ^ γ)) * (Ct * ((m : ℝ) + 1) ^ (2 * α + 1)) :=
                    mul_le_mul ((hW0 (n - m)).trans (mul_le_mul_of_nonneg_left hnm hCw0.le))
                      (hT m θ ⟨hθ_pos.le, hθ.2⟩) (abs_nonneg _) (by positivity)
                _ = _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_Ico_rpow_le_of_gt_neg_one (by linarith)
                (Nat.zero_le A)).trans (by rw [show 2 * α + 1 + 1 = 2 * α + 2 by ring]
                                           exact mul_le_mul_of_nonneg_left hA1_le hαp.le))
              (by positivity)
      calc _ ≤ (Ci * (n : ℝ) ^ (-γ)) * (Cw0 * Kγ * (n : ℝ) ^ γ * Ct * ((1 + (2 * α + 2)⁻¹) *
              ((6 : ℝ) ^ (2 * α + 2) * θ ^ (-(2 * α + 2))))) :=
            mul_le_mul (hinv n hn) hsum (abs_nonneg _) (by positivity)
        _ = Cpart1 * (((n : ℝ) ^ (-γ) * (n : ℝ) ^ γ) * θ ^ (-(2 * α + 2))) := by
            simp only [Cpart1]; ring
        _ = _ := by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hp2 : (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
          |∑ m ∈ Finset.Ico B (n + 1), cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| ≤
        Cpart2 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2))) := by
      have hre : ∑ m ∈ Finset.Ico B (n + 1), ((n - m : ℕ) + 1 : ℝ) ^ γ =
          ∑ d ∈ Finset.Ico 0 (A + 1), ((d : ℝ) + 1) ^ γ := by
        refine sum_nbij' (fun m ↦ n - m) (fun d ↦ n - d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; omega
        · intro d hd; rw [Finset.mem_Ico] at hd; omega
      have hA2_le : (((A + 1 : ℕ) : ℝ) + 1) ^ (γ + 1) ≤ (9 : ℝ) ^ (γ + 1) * θ ^ (-(γ + 1)) := by
        calc _ ≤ (9 * θ⁻¹) ^ (γ + 1) := Real.rpow_le_rpow (by positivity) (by push_cast; linarith)
              (by linarith)
          _ = _ := by rw [Real.mul_rpow (by positivity) hθi.le, Real.inv_rpow hθ_pos.le,
              Real.rpow_neg hθ_pos.le]
      have hsum : |∑ m ∈ Finset.Ico B (n + 1), cesaroWeight α β γ n 0 m *
            jacobiTerm α β m (Real.cos θ)| ≤ Cw0 * (Cta * Kα * (n : ℝ) ^ (α + 1 / 2) *
            θ ^ (-(α + 1 / 2))) * ((1 + (γ + 1)⁻¹) * ((9 : ℝ) ^ (γ + 1) * θ ^ (-(γ + 1)))) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ (Cw0 * (Cta * Kα * (n : ℝ) ^ (α + 1 / 2) * θ ^ (-(α + 1 / 2)))) *
                ∑ d ∈ Finset.Ico 0 (A + 1), ((d : ℝ) + 1) ^ γ := by
              rw [← hre, mul_sum]; refine sum_le_sum fun m hm ↦ ?_
              have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
              rw [abs_mul, cesaroWeight_zero_of_le _ _ _ hmn]
              have hm_r := rpow_le_half_two (α + 1 / 2) (a := (m : ℝ) + 1) (by positivity) hn_pos
                (by have hlo : B ≤ m := (Finset.mem_Ico.mp hm).1
                    exact_mod_cast (by omega : n ≤ 2 * (m + 1)))
                (by exact_mod_cast (by omega : m + 1 ≤ 2 * n))
              calc _ ≤ (Cw0 * ((n - m : ℕ) + 1 : ℝ) ^ γ) * (Cta * (Kα * (n : ℝ) ^ (α + 1 / 2)) *
                    θ ^ (-(α + 1 / 2))) := mul_le_mul (hW0 (n - m)) ((hTa m θ ⟨hθ_pos, hθ.2⟩).trans
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_r hCta.le)
                        (by positivity))) (abs_nonneg _) (by positivity)
                _ = _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_Ico_rpow_le_of_gt_neg_one hγ
                (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left hA2_le hγp.le)) (by positivity)
      calc _ ≤ (Ci * (n : ℝ) ^ (-γ)) * (Cw0 * (Cta * Kα * (n : ℝ) ^ (α + 1 / 2) *
              θ ^ (-(α + 1 / 2))) * ((1 + (γ + 1)⁻¹) * ((9 : ℝ) ^ (γ + 1) * θ ^ (-(γ + 1))))) :=
            mul_le_mul (hinv n hn) hsum (abs_nonneg _) (by positivity)
        _ = Cpart2 * (((n : ℝ) ^ (-γ) * (n : ℝ) ^ (α + 1 / 2)) *
              (θ ^ (-(α + 1 / 2)) * θ ^ (-(γ + 1)))) := by simp only [Cpart2]; ring
        _ = _ := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hθ_pos]
            congr 2; · congr 1; ring
            · congr 1; ring
    have hab := sum_Ico_cesaroWeight_mul_jacobiTerm (α := α) (β := β) (γ := γ) hα hβ n
      (by omega : A ≤ B) r hr (Real.cos θ)
    simp only [show B ≠ 0 by omega, show A ≠ 0 by omega, ↓reduceIte] at hab
    have hp3_b0 : (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
          (|cesaroWeight α β γ n 0 A * jacobiShiftTerm α β 1 (A - 1) (Real.cos θ)| +
           |cesaroWeight α β γ n 0 B * jacobiShiftTerm α β 1 (B - 1) (Real.cos θ)|) ≤
        Cb0 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
      have htA := hqa0 (n : ℝ) θ ((n - A : ℕ) + 1 : ℝ) (A : ℝ) (((A - 1 : ℕ) : ℝ) + 1)
        hn_pos hθ_pos h1 (by positivity) (by exact_mod_cast (by omega : n ≤ 2 * (n - A + 1)))
        (by exact_mod_cast (by omega : n - A + 1 ≤ 2 * n)) (by positivity) hAlo (by linarith)
        (by positivity) (by rw [show (((A - 1 : ℕ) : ℝ) + 1) = (A : ℝ) by
          exact_mod_cast (by omega : A - 1 + 1 = A)]; exact hAlo)
        (by rw [show (((A - 1 : ℕ) : ℝ) + 1) = (A : ℝ) by
          exact_mod_cast (by omega : A - 1 + 1 = A)]; linarith)
      simp only [Real.rpow_zero, mul_one, one_mul] at htA
      have htB := hqb0 (n : ℝ) θ ((n - B : ℕ) + 1 : ℝ) (B : ℝ) (((B - 1 : ℕ) : ℝ) + 1)
        hn_pos hθ_pos h1 (by positivity)
        (by rw [show ((n - B : ℕ) + 1 : ℝ) = (A : ℝ) + 1 by
              exact_mod_cast (by omega : n - B + 1 = A + 1)]
            linarith)
        (by rw [show ((n - B : ℕ) + 1 : ℝ) = (A : ℝ) + 1 by
              exact_mod_cast (by omega : n - B + 1 = A + 1)]
            linarith)
        (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n ≤ 2 * B))
        (by exact_mod_cast (by omega : B ≤ 2 * n)) (by positivity)
        (by exact_mod_cast (by omega : n ≤ 2 * (B - 1 + 1)))
        (by exact_mod_cast (by omega : B - 1 + 1 ≤ 2 * n))
      simp only [Real.rpow_zero, mul_one] at htB
      have hA_b : |cesaroWeight α β γ n 0 A * jacobiShiftTerm α β 1 (A - 1) (Real.cos θ)| ≤
          Cw0 * Cj1 * (((n - A : ℕ) + 1 : ℝ) ^ γ * (((A - 1 : ℕ) : ℝ) + 1) ^ (α + (1 : ℕ) - 1 / 2) *
            θ ^ (-(α + (1 : ℕ) + 1 / 2))) := by
        rw [abs_mul, cesaroWeight_zero_of_le _ _ _ (by omega)]
        calc _ ≤ (Cw0 * ((n - A : ℕ) + 1 : ℝ) ^ γ) * (Cj1 * (((A - 1 : ℕ) : ℝ) + 1) ^
              (α + (1 : ℕ) - 1 / 2) * θ ^ (-(α + (1 : ℕ) + 1 / 2))) :=
              mul_le_mul (hW0 (n - A)) (hJ1 (A - 1) θ ⟨hθ_pos, hθ.2⟩) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hB_b : |cesaroWeight α β γ n 0 B * jacobiShiftTerm α β 1 (B - 1) (Real.cos θ)| ≤
          Cw0 * Cj1 * (((n - B : ℕ) + 1 : ℝ) ^ γ * (((B - 1 : ℕ) : ℝ) + 1) ^ (α + (1 : ℕ) - 1 / 2) *
            θ ^ (-(α + (1 : ℕ) + 1 / 2))) := by
        rw [abs_mul, cesaroWeight_zero_of_le _ _ _ (by omega)]
        calc _ ≤ (Cw0 * ((n - B : ℕ) + 1 : ℝ) ^ γ) * (Cj1 * (((B - 1 : ℕ) : ℝ) + 1) ^
              (α + (1 : ℕ) - 1 / 2) * θ ^ (-(α + (1 : ℕ) + 1 / 2))) :=
              mul_le_mul (hW0 (n - B)) (hJ1 (B - 1) θ ⟨hθ_pos, hθ.2⟩) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      calc _ ≤ (Ci * (n : ℝ) ^ (-γ)) * (Cw0 * Cj1 * (((n - A : ℕ) + 1 : ℝ) ^ γ *
              (((A - 1 : ℕ) : ℝ) + 1) ^ (α + (1 : ℕ) - 1 / 2) * θ ^ (-(α + (1 : ℕ) + 1 / 2))) +
            Cw0 * Cj1 * (((n - B : ℕ) + 1 : ℝ) ^ γ * (((B - 1 : ℕ) : ℝ) + 1) ^
              (α + (1 : ℕ) - 1 / 2) * θ ^ (-(α + (1 : ℕ) + 1 / 2)))) :=
            mul_le_mul (hinv n hn) (add_le_add hA_b hB_b) (by positivity) (by positivity)
        _ = Ci * Cw0 * Cj1 * ((n : ℝ) ^ (-γ) * (((n - A : ℕ) + 1 : ℝ) ^ γ *
              (((A - 1 : ℕ) : ℝ) + 1) ^ (α + (1 : ℕ) - 1 / 2) * θ ^ (-(α + (1 : ℕ) + 1 / 2))) +
            (n : ℝ) ^ (-γ) * (((n - B : ℕ) + 1 : ℝ) ^ γ * (((B - 1 : ℕ) : ℝ) + 1) ^
              (α + (1 : ℕ) - 1 / 2) * θ ^ (-(α + (1 : ℕ) + 1 / 2)))) := by ring
        _ ≤ Ci * Cw0 * Cj1 * (Ka0 * θ ^ (-(2 * α + 2)) +
              Kb0 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)))) :=
            mul_le_mul_of_nonneg_left (add_le_add htA htB) (by positivity)
        _ ≤ _ := by
            simp only [Cb0]
            have hnn1 : 0 ≤ Ka0 * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2))) := by
              positivity
            have hnn2 : 0 ≤ Kb0 * θ ^ (-(2 * α + 2)) := by positivity
            have : 0 ≤ Ci * Cw0 * Cj1 := by positivity
            nlinarith
    have hp3_bs : (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
          (|∑ s ∈ Finset.Ico 1 r, cesaroShiftWeight α β γ n s B *
              jacobiShiftTerm α β (s + 1) (B - 1) (Real.cos θ)| +
           |∑ s ∈ Finset.Ico 1 r, cesaroShiftWeight α β γ n s A *
              jacobiShiftTerm α β (s + 1) (A - 1) (Real.cos θ)|) ≤
        Cbsum * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) := by
      have htri : |∑ s ∈ Finset.Ico 1 r, cesaroShiftWeight α β γ n s B *
              jacobiShiftTerm α β (s + 1) (B - 1) (Real.cos θ)| +
            |∑ s ∈ Finset.Ico 1 r, cesaroShiftWeight α β γ n s A *
              jacobiShiftTerm α β (s + 1) (A - 1) (Real.cos θ)| ≤
          ∑ s ∈ Finset.Ico 1 r, (|cesaroShiftWeight α β γ n s A *
              jacobiShiftTerm α β (s + 1) (A - 1) (Real.cos θ)| +
            |cesaroShiftWeight α β γ n s B *
              jacobiShiftTerm α β (s + 1) (B - 1) (Real.cos θ)|) := by
        rw [sum_add_distrib, add_comm]
        exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
      calc _ ≤ (Ci * (n : ℝ) ^ (-γ)) * ∑ s ∈ Finset.Ico 1 r, _ :=
            mul_le_mul (hinv n hn) htri (by positivity) (by positivity)
        _ = Ci * ∑ s ∈ (Finset.Ico 1 r).attach, ((n : ℝ) ^ (-γ) * _) := by
            rw [← sum_attach (Finset.Ico 1 r), mul_assoc, mul_sum]
        _ ≤ Ci * ∑ s ∈ (Finset.Ico 1 r).attach, Cbs s.val s.property *
              ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦
              (hCbs s.val s.property).2 n A hn hA1 h4A θ hθ hAlo hAhi) hCi.le
        _ = _ := by rw [← sum_mul]; simp only [Cbsum]; ring
    have hp3_int := hInt n A hn hA1 h4A θ hθ hAlo
    have hab_tri : ∀ a b c d e f g : ℝ,
        |a + (b + (c + d) - (e + f) + g)| ≤ |a| + |g| + |b| + (|e| + |c|) + (|d| + |f|) :=
      fun a b c d e f g ↦ by
        linarith [abs_add_le a (b + (c + d) - (e + f) + g),
          abs_add_le (b + (c + d) - (e + f)) g, abs_sub (b + (c + d)) (e + f),
          abs_add_le b (c + d), abs_add_le c d, abs_add_le e f]
    rw [hab]
    refine (mul_le_mul_of_nonneg_left (hab_tri _ _ _ _ _ _ _)
      (inv_nonneg.mpr (ringChoose_add_pos hγ n).le)).trans ?_
    set T1 : ℝ := (n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2))
    set T2 : ℝ := θ ^ (-(2 * α + 2))
    have hT1 : 0 ≤ T1 := by positivity
    have hT2 : 0 ≤ T2 := by positivity
    have hle2 : Cpart1 + Cpart2 + Cb0 + Cbsum + Cint ≤ Ctot := le_max_right _ _
    have h1' : (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
        |∑ m ∈ Finset.Ico 0 A, cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| ≤
        Cpart1 * (T1 + T2) := hp1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2' : (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
        |∑ m ∈ Finset.Ico B (n + 1), cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| ≤
        Cpart2 * (T1 + T2) := hp2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc _ = (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
            |∑ m ∈ Finset.Ico 0 A, cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| +
          (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
            |∑ m ∈ Finset.Ico B (n + 1), cesaroWeight α β γ n 0 m * jacobiTerm α β m (Real.cos θ)| +
          (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
            |∑ m ∈ Finset.Ico A B, cesaroWeight α β γ n r m *
              jacobiShiftTerm α β r m (Real.cos θ)| +
          (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
            (|cesaroWeight α β γ n 0 A * jacobiShiftTerm α β 1 (A - 1) (Real.cos θ)| +
             |cesaroWeight α β γ n 0 B * jacobiShiftTerm α β 1 (B - 1) (Real.cos θ)|) +
          (Ring.choose (γ + (n : ℝ)) n)⁻¹ *
            (|∑ s ∈ Finset.Ico 1 r, cesaroShiftWeight α β γ n s B *
                jacobiShiftTerm α β (s + 1) (B - 1) (Real.cos θ)| +
             |∑ s ∈ Finset.Ico 1 r, cesaroShiftWeight α β γ n s A *
                jacobiShiftTerm α β (s + 1) (A - 1) (Real.cos θ)|) := by ring
      _ ≤ (Cpart1 + Cpart2 + Cb0 + Cbsum + Cint) * (T1 + T2) := by linarith
      _ ≤ Ctot * (T1 + T2) := mul_le_mul_of_nonneg_right hle2 (by positivity)

/-- **Szegő / Dai–Xu four-region endpoint pointwise bound** for the 1D Jacobi Cesàro kernel
`K_n^{(α, β; γ)}(1, cos θ)` for all real `-1 / 2 < α`, `-1 / 2 < β`, and `-1 < γ`. -/
theorem exists_pos_abs_jacobiCesaroKernel_cos_le {α β γ : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      (θ ≤ (n : ℝ)⁻¹ →
        |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤ C * (n : ℝ) ^ (2 * α + 2)) ∧
      ((n : ℝ)⁻¹ ≤ θ → θ ≤ Real.pi / 2 →
        |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤
          C * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) +
            θ ^ (-(2 * α + 2)))) ∧
      (Real.pi / 2 ≤ θ → θ ≤ Real.pi - (n : ℝ)⁻¹ →
        |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤
          C * (((n : ℝ) ^ (α + 1 / 2 - γ) + 1) * (Real.pi - θ) ^ (-(β + 1 / 2)))) ∧
      (Real.pi - (n : ℝ)⁻¹ ≤ θ →
        |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| ≤
          C * ((n : ℝ) ^ (α + 1 + β - γ) + 1)) := by
  obtain ⟨r, hr_gt⟩ := exists_nat_gt (max 1 (max (γ + 2) (max (α + β + 3) (α + 5 / 2))))
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr_gt
    exact_mod_cast this.le
  have hrγ : γ + 2 < (r : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hr_gt
  have hrαβ : α + β + 3 < (r : ℝ) :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hr_gt
  have hrα : α + 5 / 2 < (r : ℝ) :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hr_gt
  obtain ⟨C1, hC1, hR1⟩ := exists_pos_cesaro_region1_le hα hβ hγ
  obtain ⟨C2, hC2, hR2⟩ := exists_pos_cesaro_region2_le hα hβ hγ hr1 hrγ (by linarith)
  obtain ⟨Cj3, hCj3, hJ3⟩ := exists_pos_abs_jacobiShiftTerm_neg_cos_angle_le hα hβ r
  obtain ⟨Cs3, hCs3, hS3⟩ := exists_pos_cesaro_weighted_sum_le (s := α + 1 / 2) hα hβ hγ hr1 hrγ
    (by linarith)
  obtain ⟨Cj4, hCj4, hJ4⟩ := exists_pos_abs_jacobiShiftTerm_neg_cos_le hα hβ r
  obtain ⟨Cs4, hCs4, hS4⟩ := exists_pos_cesaro_weighted_sum_le (s := α + 1 + β) hα hβ hγ hr1 hrγ
    (by linarith)
  let C : ℝ := max (max C1 C2) (max (Cj3 * Cs3) (Cj4 * Cs4))
  refine ⟨C, lt_of_lt_of_le hC1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun n hn θ hθ ↦ ⟨fun h1 ↦ ?_, fun h2a h2b ↦ ?_, fun h3a h3b ↦ ?_, fun h4 ↦ ?_⟩⟩
  · have hθ_le : θ ≤ Real.pi / 2 := h1.trans (by
      have h1n : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      linarith [Real.two_le_pi])
    exact (hR1 n hn θ ⟨hθ.1, hθ_le⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · have hθ_pos : 0 < θ := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hn)) h2a
    exact (hR2 n hn θ ⟨h2a, h2b⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · set t : ℝ := Real.pi - θ
    have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hn)) (by linarith)
    have hch_pos : 0 < (Ring.choose (γ + (n : ℝ)) n)⁻¹ := inv_pos.mpr (ringChoose_add_pos hγ n)
    rw [show Real.cos θ = -Real.cos t by rw [show θ = Real.pi - t by simp only [t]; ring,
      Real.cos_pi_sub], jacobiCesaroKernel_one_eq_sum,
      sum_range_cesaroWeight_mul_jacobiTerm hα hβ n r hr1, abs_mul, abs_of_pos hch_pos]
    have hsum : |∑ m ∈ range (n + 1), cesaroWeight α β γ n r m *
          jacobiShiftTerm α β r m (-Real.cos t)| ≤ (Cj3 * t ^ (-(β + 1 / 2))) *
          ∑ m ∈ range (n + 1), |cesaroWeight α β γ n r m| *
            ((m : ℝ) + 1) ^ (α + 1 / 2 + (r : ℝ) - 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_; rw [mul_sum]; refine sum_le_sum fun m _ ↦ ?_
      rw [abs_mul, show α + 1 / 2 + (r : ℝ) - 1 = α + (r : ℝ) - 1 / 2 by ring]
      calc _ ≤ |cesaroWeight α β γ n r m| * (Cj3 * ((m : ℝ) + 1) ^ (α + (r : ℝ) - 1 / 2) *
              t ^ (-(β + 1 / 2))) := mul_le_mul_of_nonneg_left
              (hJ3 m t ⟨ht_pos, by linarith⟩) (abs_nonneg _)
        _ = _ := by ring
    calc _ ≤ (Cj3 * t ^ (-(β + 1 / 2))) * ((Ring.choose (γ + (n : ℝ)) n)⁻¹ *
            ∑ m ∈ range (n + 1), |cesaroWeight α β γ n r m| *
              ((m : ℝ) + 1) ^ (α + 1 / 2 + (r : ℝ) - 1)) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hsum hch_pos.le
      _ ≤ (Cj3 * t ^ (-(β + 1 / 2))) * (Cs3 * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1)) :=
          mul_le_mul_of_nonneg_left (hS3 n hn) (by positivity)
      _ = (Cj3 * Cs3) * (((n : ℝ) ^ (α + 1 / 2 - γ) + 1) * t ^ (-(β + 1 / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by positivity)
  · set t : ℝ := Real.pi - θ
    have hch_pos : 0 < (Ring.choose (γ + (n : ℝ)) n)⁻¹ := inv_pos.mpr (ringChoose_add_pos hγ n)
    have ht_cc : t ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.2], by
      have h1n : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      linarith [Real.two_le_pi]⟩
    rw [show Real.cos θ = -Real.cos t by rw [show θ = Real.pi - t by simp only [t]; ring,
      Real.cos_pi_sub], jacobiCesaroKernel_one_eq_sum,
      sum_range_cesaroWeight_mul_jacobiTerm hα hβ n r hr1, abs_mul, abs_of_pos hch_pos]
    have hsum : |∑ m ∈ range (n + 1), cesaroWeight α β γ n r m *
          jacobiShiftTerm α β r m (-Real.cos t)| ≤ Cj4 * ∑ m ∈ range (n + 1),
          |cesaroWeight α β γ n r m| * ((m : ℝ) + 1) ^ (α + 1 + β + (r : ℝ) - 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_; rw [mul_sum]; refine sum_le_sum fun m _ ↦ ?_
      rw [abs_mul, show α + 1 + β + (r : ℝ) - 1 = α + (r : ℝ) + β by ring]
      calc _ ≤ |cesaroWeight α β γ n r m| * (Cj4 * ((m : ℝ) + 1) ^ (α + (r : ℝ) + β)) :=
            mul_le_mul_of_nonneg_left (hJ4 m t ht_cc) (abs_nonneg _)
        _ = _ := by ring
    calc _ ≤ Cj4 * ((Ring.choose (γ + (n : ℝ)) n)⁻¹ * ∑ m ∈ range (n + 1),
            |cesaroWeight α β γ n r m| * ((m : ℝ) + 1) ^ (α + 1 + β + (r : ℝ) - 1)) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hsum hch_pos.le
      _ ≤ Cj4 * (Cs4 * ((n : ℝ) ^ (α + 1 + β - γ) + 1)) :=
          mul_le_mul_of_nonneg_left (hS4 n hn) hCj4.le
      _ = (Cj4 * Cs4) * ((n : ℝ) ^ (α + 1 + β - γ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by positivity)

/-! ### Section 5: Uniform Weighted `L¹` Bound -/

private lemma integral_neg_one_one_eq_cos (f : ℝ → ℝ) :
    ∫ u in (-1 : ℝ)..1, f u = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * f (Real.cos θ) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
    ext u; constructor
    · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
      constructor
      · rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨h0.le, hπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hπ
      · rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hπ.le⟩ h0
    · rintro ⟨h1, h2⟩
      exact ⟨Real.arccos u, ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩,
        Real.cos_arccos h1.le h2.le⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

private lemma trig_jacobi_weight_eq {α β θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.sin θ * ((1 - Real.cos θ) ^ (α - 1 / 2) * (1 + Real.cos θ) ^ β) =
      (2 : ℝ) ^ (α + β + 1 / 2) * Real.sin (θ / 2) ^ (2 * α) *
        Real.cos (θ / 2) ^ (2 * β + 1) := by
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h1m : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h1p : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  rw [h1m, h1p, hsin, Real.mul_rpow zero_le_two (by positivity),
    Real.mul_rpow zero_le_two (by positivity),
    ← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_mul hs.le,
    ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc.le]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (α - 1 / 2) * (2 : ℝ) ^ β = (2 : ℝ) ^ (α + β + 1 / 2) := by
    calc _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (α - 1 / 2) * (2 : ℝ) ^ β := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  have hs2 : Real.sin (θ / 2) * Real.sin (θ / 2) ^ (2 * (α - 1 / 2)) =
      Real.sin (θ / 2) ^ (2 * α) := by
    calc _ = Real.sin (θ / 2) ^ (1 : ℝ) * Real.sin (θ / 2) ^ (2 * (α - 1 / 2)) := by
          rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
  have hc2 : Real.cos (θ / 2) * Real.cos (θ / 2) ^ (2 * β) =
      Real.cos (θ / 2) ^ (2 * β + 1) := by
    calc _ = Real.cos (θ / 2) ^ (1 : ℝ) * Real.cos (θ / 2) ^ (2 * β) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hc]; congr 1; ring
  simp only [Nat.cast_ofNat]
  calc _ = ((2 : ℝ) * (2 : ℝ) ^ (α - 1 / 2) * (2 : ℝ) ^ β) *
        (Real.sin (θ / 2) * Real.sin (θ / 2) ^ (2 * (α - 1 / 2))) *
        (Real.cos (θ / 2) * Real.cos (θ / 2) ^ (2 * β)) := by ring
    _ = _ := by rw [h2, hs2, hc2]

private lemma trig_jacobi_weight_bounds {α β : ℝ} (hβ : -1 / 2 < β) :
    (∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
      Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1) ≤
        max ((Real.pi⁻¹) ^ (2 * α)) ((1 / 2 : ℝ) ^ (2 * α)) * θ ^ (2 * α)) ∧
    (∀ θ ∈ Icc (Real.pi / 2) Real.pi,
      Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1) ≤
        max ((1 / 2 : ℝ) ^ (2 * α)) 1 * (Real.pi - θ) ^ (2 * β + 1)) := by
  constructor
  · intro θ hθ
    have hθ_pos : 0 < θ := hθ.1
    have hs_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, Real.pi_pos])
    have hs_r := rpow_le_const_mul_rpow (c₂ := 1 / 2) (s := 2 * α) hs_pos hθ_pos
      (inv_pos.mpr Real.pi_pos)
      (by have := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith [hθ.2, Real.pi_pos])
          calc Real.pi⁻¹ * θ = 2 / Real.pi * (θ / 2) := by ring
            _ ≤ Real.sin (θ / 2) := this)
      (by linarith [Real.sin_le (by linarith : 0 ≤ θ / 2)])
    have hc_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hc_le : Real.cos (θ / 2) ^ (2 * β + 1) ≤ 1 :=
      Real.rpow_le_one hc_nn (Real.cos_le_one _) (by linarith)
    have hnn : 0 ≤ Real.cos (θ / 2) ^ (2 * β + 1) := Real.rpow_nonneg hc_nn _
    have hnn2 : 0 ≤ max ((Real.pi⁻¹) ^ (2 * α)) ((1 / 2 : ℝ) ^ (2 * α)) * θ ^ (2 * α) :=
      mul_nonneg (le_trans (by positivity) (le_max_right _ _)) (by positivity)
    exact (mul_le_mul hs_r hc_le hnn hnn2).trans_eq (mul_one _)
  · intro θ hθ
    have hs_lo : (1 / 2 : ℝ) ≤ Real.sin (θ / 2) := by
      have := Real.mul_le_sin (by linarith [hθ.1, Real.pi_pos] : 0 ≤ θ / 2) (by linarith [hθ.2])
      have h12 : (1 / 2 : ℝ) ≤ 2 / Real.pi * (θ / 2) := by
        rw [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring, div_le_div_iff₀ two_pos Real.pi_pos]
        linarith [hθ.1]
      linarith
    have hs_r : Real.sin (θ / 2) ^ (2 * α) ≤ max ((1 / 2 : ℝ) ^ (2 * α)) 1 := by
      have h1 := rpow_le_const_mul_rpow (a := Real.sin (θ / 2)) (b := 1) (c₁ := 1 / 2) (c₂ := 1)
        (s := 2 * α) (by linarith) zero_lt_one (by norm_num) (by linarith)
        (by linarith [Real.sin_le_one (θ / 2)])
      simpa only [Real.one_rpow, mul_one] using h1
    have hc_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hc_le : Real.cos (θ / 2) ^ (2 * β + 1) ≤ (Real.pi - θ) ^ (2 * β + 1) := by
      have hc_eq : Real.cos (θ / 2) = Real.sin ((Real.pi - θ) / 2) := by
        rw [← Real.cos_pi_div_two_sub]; congr 1; ring
      exact Real.rpow_le_rpow hc_nn (by
        rw [hc_eq]
        exact (Real.sin_le (by linarith [hθ.2])).trans (by linarith [hθ.2])) (by linarith)
    exact mul_le_mul hs_r hc_le (Real.rpow_nonneg hc_nn _)
      (le_trans zero_le_one (le_max_right _ _))

/-- **Uniform weighted-`L¹` bound for 1D Jacobi Cesàro kernels**: for all real `-1 / 2 < α`,
`-1 / 2 < β`, and `α - 1 / 2 < γ`, the normalized weighted `L¹` integral
`n⁻¹ * ∫_{-1}^{1} |K_n^{(α, β; γ)}(1, u)| (1 - u)^{α - 1/2} (1 + u)^β du` is uniformly bounded
for all `n ≥ 1`. -/
theorem exists_pos_integral_abs_jacobiCesaroKernel_weighted_le
    {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (hγ : α - 1 / 2 < γ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1,
        |jacobiCesaroKernel α β γ n 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β ≤ C := by
  obtain ⟨C₀, hC₀, hpt⟩ := exists_pos_abs_jacobiCesaroKernel_cos_le hα hβ (by linarith)
  obtain ⟨hwt_lo0, hwt_hi0⟩ := trig_jacobi_weight_bounds (α := α) hβ
  let c₀ : ℝ := (2 : ℝ) ^ (α + β + 1 / 2)
  let Ks : ℝ := max ((Real.pi⁻¹) ^ (2 * α)) ((1 / 2 : ℝ) ^ (2 * α))
  let Ks2 : ℝ := max ((1 / 2 : ℝ) ^ (2 * α)) 1
  have hc₀ : 0 < c₀ := by positivity
  have hKs : 0 < Ks := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hKs2 : 0 < Ks2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let p : ℝ := α - γ - 3 / 2
  have hp1 : 0 < -(p + 1) := by simp only [p]; linarith
  let B1 : ℝ := C₀ * c₀ * Ks * (2 * α + 1)⁻¹
  let B2 : ℝ := C₀ * c₀ * Ks * ((-(p + 1))⁻¹ + 1)
  let B3 : ℝ := 2 * C₀ * c₀ * Ks2 * Real.pi * Real.pi ^ (β + 1 / 2)
  let B4 : ℝ := 2 * C₀ * c₀ * Ks2
  have hB1 : 0 < B1 := by
    have : 0 < 2 * α + 1 := by linarith
    simp only [B1]; positivity
  have hB2 : 0 < B2 := by
    have : 0 < (-(p + 1))⁻¹ + 1 := by positivity
    simp only [B2]; positivity
  refine ⟨B1 + B2 + B3 + B4, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hπ2 : (n : ℝ)⁻¹ ≤ Real.pi / 2 := hn_inv.trans (by linarith [Real.two_le_pi])
  have hπ_sub : Real.pi / 2 ≤ Real.pi - (n : ℝ)⁻¹ := by linarith
  let g : ℝ → ℝ := fun θ ↦ |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| *
    (c₀ * (Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1)))
  have hwt_nn : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      0 ≤ c₀ * (Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1)) := fun θ hθ ↦
    mul_nonneg hc₀.le (mul_nonneg (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])) _) (Real.rpow_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩) _))
  have hint_eq : ∫ u in (-1 : ℝ)..1, |jacobiCesaroKernel α β γ n 1 u| * (1 - u) ^ (α - 1 / 2) *
        (1 + u) ^ β = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [integral_neg_one_one_eq_cos, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    calc _ = |jacobiCesaroKernel α β γ n 1 (Real.cos θ)| *
          (Real.sin θ * ((1 - Real.cos θ) ^ (α - 1 / 2) * (1 + Real.cos θ) ^ β)) := by ring
      _ = g θ := by rw [trig_jacobi_weight_eq hθ]; simp only [g, c₀]; ring
  have hcontK : Continuous (fun θ : ℝ ↦ |jacobiCesaroKernel α β γ n 1 (Real.cos θ)|) := by
    refine Continuous.abs ?_
    have hfun : (fun θ : ℝ ↦ jacobiCesaroKernel α β γ n 1 (Real.cos θ)) = fun θ ↦
        (Ring.choose (γ + (n : ℝ)) n)⁻¹ * ∑ k ∈ range (n + 1),
          Ring.choose (γ + ((n - k : ℕ) : ℝ)) (n - k) * ((jacobiPoly ℝ α β k).eval 1 *
            (jacobiPoly ℝ α β k).eval (Real.cos θ) / normalizedJacobiNormSq α β k) :=
      _root_.funext fun θ ↦ jacobiCesaroKernel_def α β γ n 1 (Real.cos θ)
    change Continuous (fun θ ↦ _); rw [hfun]; fun_prop
  have hcont_at : ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → ContinuousAt g θ := fun θ h0 hπ ↦ by
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.sin (t / 2) ^ (2 * α)) θ :=
      ContinuousAt.rpow_const (Real.continuous_sin.continuousAt.comp
        ((continuous_id (X := ℝ)).div_const 2).continuousAt)
        (Or.inl (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne')
    have h2 : ContinuousAt (fun t : ℝ ↦ Real.cos (t / 2) ^ (2 * β + 1)) θ :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * β + 1)).comp
        (Real.continuous_cos.comp ((continuous_id (X := ℝ)).div_const 2))).continuousAt
    exact hcontK.continuousAt.mul (continuousAt_const.mul (h1.mul h2))
  have hg_cont : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ Real.pi → IntervalIntegrable g volume a b :=
    fun a b ha hab hb ↦ ContinuousOn.intervalIntegrable fun θ hθ ↦ by
      rw [uIcc_of_le hab] at hθ
      exact (hcont_at θ (lt_of_lt_of_le ha hθ.1) (hθ.2.trans hb)).continuousWithinAt
  have hdom1 : IntervalIntegrable (fun θ : ℝ ↦ C₀ * (n : ℝ) ^ (2 * α + 2) * (c₀ * Ks * θ ^ (2 * α)))
      volume 0 (n : ℝ)⁻¹ :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * α)).const_mul
      (c₀ * Ks)).const_mul (C₀ * (n : ℝ) ^ (2 * α + 2))
  have hg_b1 : ∀ θ ∈ Ioc (0 : ℝ) (n : ℝ)⁻¹,
      g θ ≤ C₀ * (n : ℝ) ^ (2 * α + 2) * (c₀ * Ks * θ ^ (2 * α)) := fun θ hθ ↦ by
    have hθ_cc : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hθ.1.le, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hw : c₀ * (Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1)) ≤
        c₀ * Ks * θ ^ (2 * α) :=
      (mul_le_mul_of_nonneg_left (hwt_lo0 θ ⟨hθ.1, hθ.2.trans hπ2⟩) hc₀.le).trans_eq (by ring)
    exact mul_le_mul ((hpt n hn θ hθ_cc).1 hθ.2) hw (hwt_nn θ hθ_cc) (by positivity)
  have hg_i1 : IntervalIntegrable g volume 0 (n : ℝ)⁻¹ := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (uIoc 0 (n : ℝ)⁻¹)) := by
      rw [uIoc_of_le (by positivity), MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ (hcont_at θ hθ.1
        (hθ.2.le.trans (by linarith [Real.pi_pos]))).continuousWithinAt) measurableSet_Ioo
    refine hdom1.mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by positivity)] at hθ
    have hθ_cc : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hθ.1.le, hθ.2.trans (by linarith [Real.pi_pos])⟩
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hwt_nn θ hθ_cc))]
    exact hg_b1 θ hθ
  have hg_i2 := hg_cont (n : ℝ)⁻¹ (Real.pi / 2) (inv_pos.mpr hn_pos) hπ2 (by linarith [Real.pi_pos])
  have hg_i3 := hg_cont (Real.pi / 2) (Real.pi - (n : ℝ)⁻¹) (by positivity) hπ_sub
    (by linarith [inv_pos.mpr hn_pos])
  have hg_i4 := hg_cont (Real.pi - (n : ℝ)⁻¹) Real.pi (by linarith [Real.pi_pos])
    (by linarith [inv_pos.mpr hn_pos]) le_rfl
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      (∫ θ in (0 : ℝ)..(n : ℝ)⁻¹, g θ) + (∫ θ in (n : ℝ)⁻¹..(Real.pi / 2), g θ) +
      (∫ θ in (Real.pi / 2)..(Real.pi - (n : ℝ)⁻¹), g θ) +
      (∫ θ in (Real.pi - (n : ℝ)⁻¹)..Real.pi, g θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hg_i1 hg_i2,
      intervalIntegral.integral_add_adjacent_intervals (hg_i1.trans hg_i2) hg_i3,
      intervalIntegral.integral_add_adjacent_intervals ((hg_i1.trans hg_i2).trans hg_i3) hg_i4]
  have hI1 : (n : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(n : ℝ)⁻¹, g θ ≤ B1 := by
    have hle : ∫ θ in (0 : ℝ)..(n : ℝ)⁻¹, g θ ≤
        ∫ θ in (0 : ℝ)..(n : ℝ)⁻¹, C₀ * (n : ℝ) ^ (2 * α + 2) * (c₀ * Ks * θ ^ (2 * α)) := by
      rw [intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by positivity)]
      exact MeasureTheory.setIntegral_mono_on hg_i1.1 hdom1.1 measurableSet_Ioc hg_b1
    have hval : ∫ θ in (0 : ℝ)..(n : ℝ)⁻¹, C₀ * (n : ℝ) ^ (2 * α + 2) * (c₀ * Ks * θ ^ (2 * α)) =
        B1 * (n : ℝ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < 2 * α)), Real.zero_rpow (by linarith), sub_zero,
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
      simp only [B1]
      rw [show C₀ * (n : ℝ) ^ (2 * α + 2) * (c₀ * Ks * ((n : ℝ) ^ (-(2 * α + 1)) / (2 * α + 1))) =
        C₀ * c₀ * Ks * (2 * α + 1)⁻¹ * ((n : ℝ) ^ (2 * α + 2) * (n : ℝ) ^ (-(2 * α + 1))) by ring,
        ← Real.rpow_add hn_pos, show 2 * α + 2 + -(2 * α + 1) = 1 by ring, Real.rpow_one]
    calc _ ≤ (n : ℝ)⁻¹ * (B1 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hval) (by positivity)
      _ = B1 := by field_simp [hn_pos.ne']
  have hI2 : (n : ℝ)⁻¹ * ∫ θ in (n : ℝ)⁻¹..(Real.pi / 2), g θ ≤ B2 := by
    have hcont_p : ∀ q : ℝ, IntervalIntegrable (fun θ : ℝ ↦ θ ^ q) volume (n : ℝ)⁻¹ (Real.pi / 2) :=
      fun q ↦ ContinuousOn.intervalIntegrable fun θ hθ ↦ by
        rw [uIcc_of_le hπ2] at hθ
        exact (Real.continuousAt_rpow_const θ q
          (Or.inl (lt_of_lt_of_le (inv_pos.mpr hn_pos) hθ.1).ne')).continuousWithinAt
    have hdom : IntervalIntegrable (fun θ : ℝ ↦ C₀ * c₀ * Ks *
          ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ p + θ ^ (-(2 : ℝ)))) volume (n : ℝ)⁻¹ (Real.pi / 2) :=
      (((hcont_p p).const_mul _).add (hcont_p (-2))).const_mul _
    have hle := intervalIntegral.integral_mono_on hπ2 hg_i2 hdom fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hn_pos) hθ.1
      have hθ_cc : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hθ_pos.le, hθ.2.trans (by linarith [Real.pi_pos])⟩
      have hw : c₀ * (Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1)) ≤
          c₀ * Ks * θ ^ (2 * α) :=
        (mul_le_mul_of_nonneg_left (hwt_lo0 θ ⟨hθ_pos, hθ.2⟩) hc₀.le).trans_eq (by ring)
      calc g θ ≤ (C₀ * ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ (-(α + γ + 3 / 2)) + θ ^ (-(2 * α + 2)))) *
              (c₀ * Ks * θ ^ (2 * α)) := mul_le_mul ((hpt n hn θ hθ_cc).2.1 hθ.1 hθ.2) hw
              (hwt_nn θ hθ_cc) (by positivity)
        _ = C₀ * c₀ * Ks * ((n : ℝ) ^ (α + 1 / 2 - γ) * (θ ^ (-(α + γ + 3 / 2)) * θ ^ (2 * α)) +
              θ ^ (-(2 * α + 2)) * θ ^ (2 * α)) := by ring
        _ = _ := by rw [← Real.rpow_add hθ_pos, ← Real.rpow_add hθ_pos]; congr 2
                    · congr 2; simp only [p]; ring
                    · congr 1; ring
    have hint_neg : ∀ q : ℝ, q < -1 → ∫ θ in (n : ℝ)⁻¹..(Real.pi / 2), θ ^ q ≤
        (-(q + 1))⁻¹ * (n : ℝ) ^ (-(q + 1)) := fun q hq ↦ by
      rw [integral_rpow (Or.inr ⟨by linarith, by
        rw [uIcc_of_le hπ2]; intro h0; linarith [h0.1, inv_pos.mpr hn_pos]⟩),
        ← neg_div_neg_eq, neg_sub]
      calc ((n : ℝ)⁻¹ ^ (q + 1) - (Real.pi / 2) ^ (q + 1)) / (-(q + 1))
          ≤ (n : ℝ)⁻¹ ^ (q + 1) / (-(q + 1)) := div_le_div_of_nonneg_right
            (by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) (q + 1)])
            (by linarith)
        _ = (-(q + 1))⁻¹ * (n : ℝ) ^ (-(q + 1)) := by
            rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]; ring
    have hval : ∫ θ in (n : ℝ)⁻¹..(Real.pi / 2), C₀ * c₀ * Ks *
          ((n : ℝ) ^ (α + 1 / 2 - γ) * θ ^ p + θ ^ (-(2 : ℝ))) ≤ B2 * (n : ℝ) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hcont_p p).const_mul _) (hcont_p (-2)),
        intervalIntegral.integral_const_mul]
      have h1' := mul_le_mul_of_nonneg_left (hint_neg p (by simp only [p]; linarith))
        (Real.rpow_nonneg hn_pos.le (α + 1 / 2 - γ))
      have h2' := hint_neg (-2) (by norm_num)
      rw [show -((-2 : ℝ) + 1) = 1 by norm_num, inv_one, one_mul, Real.rpow_one] at h2'
      have h1'' : (n : ℝ) ^ (α + 1 / 2 - γ) * ((-(p + 1))⁻¹ * (n : ℝ) ^ (-(p + 1))) =
          (-(p + 1))⁻¹ * (n : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hn_pos,
          show α + 1 / 2 - γ + -(p + 1) = 1 by simp only [p]; ring, Real.rpow_one]
      calc _ ≤ C₀ * c₀ * Ks * ((-(p + 1))⁻¹ * (n : ℝ) + (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = B2 * (n : ℝ) := by simp only [B2]; ring
    calc _ ≤ (n : ℝ)⁻¹ * (B2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hle.trans hval) (by positivity)
      _ = B2 := by field_simp [hn_pos.ne']
  have hI3 : (n : ℝ)⁻¹ * ∫ θ in (Real.pi / 2)..(Real.pi - (n : ℝ)⁻¹), g θ ≤ B3 := by
    have hle := intervalIntegral.integral_mono_on hπ_sub hg_i3
      (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ by
        have hθ_cc : θ ∈ Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, inv_pos.mpr hn_pos]⟩
        have ht_pos : 0 < Real.pi - θ := lt_of_lt_of_le (inv_pos.mpr hn_pos) (by linarith [hθ.2])
        have hw : c₀ * (Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1)) ≤
            c₀ * Ks2 * (Real.pi - θ) ^ (2 * β + 1) :=
          (mul_le_mul_of_nonneg_left (hwt_hi0 θ ⟨hθ.1, hθ_cc.2⟩) hc₀.le).trans_eq (by ring)
        calc g θ ≤ (C₀ * (((n : ℝ) ^ (α + 1 / 2 - γ) + 1) * (Real.pi - θ) ^ (-(β + 1 / 2)))) *
                (c₀ * Ks2 * (Real.pi - θ) ^ (2 * β + 1)) :=
              mul_le_mul ((hpt n hn θ hθ_cc).2.2.1 hθ.1 hθ.2) hw (hwt_nn θ hθ_cc) (by positivity)
          _ = C₀ * c₀ * Ks2 * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1) *
                ((Real.pi - θ) ^ (-(β + 1 / 2)) * (Real.pi - θ) ^ (2 * β + 1)) := by ring
          _ = C₀ * c₀ * Ks2 * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1) * (Real.pi - θ) ^ (β + 1 / 2) := by
              rw [← Real.rpow_add ht_pos]; congr 2; ring
          _ ≤ C₀ * c₀ * Ks2 * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1) * Real.pi ^ (β + 1 / 2) := by
              have : Real.pi - θ ≤ Real.pi := by linarith [hθ_cc.1]
              gcongr; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : Real.pi - (n : ℝ)⁻¹ - Real.pi / 2 ≤ Real.pi := by linarith [inv_pos.mpr hn_pos]
    have hpow : (n : ℝ)⁻¹ * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1) ≤ 2 := by
      rw [mul_add, mul_one, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      have h1' : (n : ℝ) ^ (-1 + (α + 1 / 2 - γ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have h2' : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
      linarith
    calc _ ≤ (n : ℝ)⁻¹ * ((Real.pi - (n : ℝ)⁻¹ - Real.pi / 2) *
            (C₀ * c₀ * Ks2 * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1) * Real.pi ^ (β + 1 / 2))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (n : ℝ)⁻¹ * (Real.pi * (C₀ * c₀ * Ks2 * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1) *
            Real.pi ^ (β + 1 / 2))) := by gcongr
      _ = C₀ * c₀ * Ks2 * Real.pi * Real.pi ^ (β + 1 / 2) *
            ((n : ℝ)⁻¹ * ((n : ℝ) ^ (α + 1 / 2 - γ) + 1)) := by ring
      _ ≤ C₀ * c₀ * Ks2 * Real.pi * Real.pi ^ (β + 1 / 2) * 2 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B3 := by simp only [B3]; ring
  have hI4 : (n : ℝ)⁻¹ * ∫ θ in (Real.pi - (n : ℝ)⁻¹)..Real.pi, g θ ≤ B4 := by
    have hle := intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hn_pos]) hg_i4
      (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ by
        have hθ_cc : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1, hπ_sub, Real.pi_pos], hθ.2⟩
        have hw : c₀ * (Real.sin (θ / 2) ^ (2 * α) * Real.cos (θ / 2) ^ (2 * β + 1)) ≤
            c₀ * Ks2 * (Real.pi - θ) ^ (2 * β + 1) :=
          (mul_le_mul_of_nonneg_left (hwt_hi0 θ ⟨hπ_sub.trans hθ.1, hθ.2⟩) hc₀.le).trans_eq
            (by ring)
        calc g θ ≤ (C₀ * ((n : ℝ) ^ (α + 1 + β - γ) + 1)) *
                (c₀ * Ks2 * (Real.pi - θ) ^ (2 * β + 1)) :=
              mul_le_mul ((hpt n hn θ hθ_cc).2.2.2 hθ.1) hw (hwt_nn θ hθ_cc) (by positivity)
          _ ≤ (C₀ * ((n : ℝ) ^ (α + 1 + β - γ) + 1)) * (c₀ * Ks2 * (n : ℝ)⁻¹ ^ (2 * β + 1)) := by
              have : 0 ≤ Real.pi - θ := by linarith [hθ.2]
              gcongr <;> linarith [hθ.1]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - (Real.pi - (n : ℝ)⁻¹) = (n : ℝ)⁻¹ by ring] at hle
    have hpow : (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (((n : ℝ) ^ (α + 1 + β - γ) + 1) *
        (n : ℝ)⁻¹ ^ (2 * β + 1))) ≤ 2 := by
      rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
        show (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (((n : ℝ) ^ (α + 1 + β - γ) + 1) *
          (n : ℝ) ^ (-(2 * β + 1)))) =
        (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(2 * β + 1)) *
          ((n : ℝ) ^ (α + 1 + β - γ) + 1) by simp [Real.rpow_neg_one]; ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, mul_add, mul_one, ← Real.rpow_add hn_pos]
      have h1' : (n : ℝ) ^ (-1 + -1 + -(2 * β + 1) + (α + 1 + β - γ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have h2' : (n : ℝ) ^ (-1 + -1 + -(2 * β + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      linarith
    calc _ ≤ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (C₀ * ((n : ℝ) ^ (α + 1 + β - γ) + 1) *
            (c₀ * Ks2 * (n : ℝ)⁻¹ ^ (2 * β + 1)))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C₀ * c₀ * Ks2 * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (((n : ℝ) ^ (α + 1 + β - γ) + 1) *
            (n : ℝ)⁻¹ ^ (2 * β + 1)))) := by ring
      _ ≤ C₀ * c₀ * Ks2 * 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B4 := by simp only [B4]; ring
  rw [hint_eq, hsplit, mul_add, mul_add, mul_add]; linarith

end PaperLib.Polynomial
end
end
