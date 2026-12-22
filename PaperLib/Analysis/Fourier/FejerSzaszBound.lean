module

public import PaperLib.Analysis.Fourier.FejerQuadrature

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Positivity

/-!
# Fejér–Egerváry–Szász Coefficient Bounds

This module establishes the classical Fejér–Egerváry–Szász coefficient bounds for nonnegative
trigonometric and cosine polynomials of degree `n ≥ 1`, together with sharpness and strict
degree-improvement witnesses.

## Main declarations

* `Real.fejer_szasz_trig_bound`, `Real.fejer_szasz_trig_sq_bound`, `Real.fejer_szasz_cos_bound`:
  Fejér–Szász coefficient bounds for nonnegative trigonometric and cosine polynomials.
* `Real.fejer_szasz_cos_bound_sharp_one`, `Real.fejer_szasz_cos_bound_strict_one_lt_two`:
  sharpness at `n = 1` and strict degree-improvement witness at `n = 2`.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Real

private lemma cos_pi_div_add_two_pos' (n : ℕ) (hn : 1 ≤ n) :
    0 < Real.cos (Real.pi / (n + 2 : ℝ)) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hden : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hpos : 0 < Real.pi / (n + 2 : ℝ) := div_pos Real.pi_pos hden
    linarith [Real.pi_pos, hpos]
  · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
    exact_mod_cast show 2 < n + 2 by omega

private lemma fejer_szasz_cos_one_upper {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℝ)
    (hpos : ∀ θ : ℝ,
      0 ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (a k * Real.cos ((k : ℝ) * θ) +
        b k * Real.sin ((k : ℝ) * θ))) :
    a 1 ≤ 2 * Real.cos (Real.pi / (n + 2 : ℝ)) := by
  let S : ℝ := ∑ m ∈ Finset.range (n + 2), fejerWeight n m *
    (1 + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * fejerNode (n + 2) m) +
        b k * Real.sin ((k : ℝ) * fejerNode (n + 2) m)))
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun m _ ↦ ?_
    exact mul_nonneg (fejerWeight_nonneg hn m) (hpos (fejerNode (n + 2) m))
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  have hcos_sum :
      ∑ k ∈ Finset.Icc 1 n,
        a k * ∑ m ∈ Finset.range (n + 2),
          fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) =
      -(a 1 * ((n + 2 : ℝ) / (2 * Real.cos (Real.pi / (n + 2 : ℝ))))) := by
    rw [hsplit, Finset.sum_insert h1_not]
    have hrest :
        ∑ k ∈ Finset.Icc 2 n,
          a k * ∑ m ∈ Finset.range (n + 2),
            fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [sum_fejerWeight_mul_cos_eq_zero hn hk.1 hk.2, mul_zero]
    rw [hrest, add_zero, Nat.cast_one]
    simp_rw [one_mul, sum_fejerWeight_mul_cos_one hn]
    ring
  have hsin_sum :
      ∑ k ∈ Finset.Icc 1 n,
        b k * ∑ m ∈ Finset.range (n + 2),
          fejerWeight n m * Real.sin ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sum_fejerWeight_mul_sin_eq_zero, mul_zero]
  have hS_eval : S = ((n : ℝ) + 2) -
      a 1 * ((n + 2 : ℝ) / (2 * Real.cos (Real.pi / (n + 2 : ℝ)))) := by
    dsimp [S]
    have hsplit_inner : ∀ m,
        fejerWeight n m * (1 + ∑ k ∈ Finset.Icc 1 n,
          (a k * Real.cos ((k : ℝ) * fejerNode (n + 2) m) +
            b k * Real.sin ((k : ℝ) * fejerNode (n + 2) m))) =
        fejerWeight n m +
          ((∑ k ∈ Finset.Icc 1 n,
              a k * (fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m))) +
            ∑ k ∈ Finset.Icc 1 n,
              b k * (fejerWeight n m * Real.sin ((k : ℝ) * fejerNode (n + 2) m))) := by
      intro m
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      simp_rw [mul_add, mul_left_comm (fejerWeight n m), Finset.sum_add_distrib]
    simp_rw [hsplit_inner, Finset.sum_add_distrib, sum_fejerWeight_eq hn]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      arg 2
      rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [hcos_sum, hsin_sum]
    ring
  rw [hS_eval] at hS_nonneg
  have hcos_pos : 0 < Real.cos (Real.pi / (n + 2 : ℝ)) := cos_pi_div_add_two_pos' n hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : a 1 * ((n + 2 : ℝ) / (2 * Real.cos (Real.pi / (n + 2 : ℝ)))) ≤ (n : ℝ) + 2 := by
    linarith
  have h2 : a 1 * (n + 2 : ℝ) ≤ ((n : ℝ) + 2) * (2 * Real.cos (Real.pi / (n + 2 : ℝ))) := by
    rwa [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
  nlinarith

/-- Fejér–Egerváry–Szász coefficient bound for nonnegative trigonometric polynomials of degree
`n ≥ 1`. -/
theorem fejer_szasz_trig_bound {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℝ)
    (hpos : ∀ θ : ℝ,
      0 ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (a k * Real.cos ((k : ℝ) * θ) +
        b k * Real.sin ((k : ℝ) * θ))) :
    Real.sqrt (a 1 ^ 2 + b 1 ^ 2) ≤ 2 * Real.cos (Real.pi / (n + 2 : ℝ)) := by
  let r : ℝ := Real.sqrt (a 1 ^ 2 + b 1 ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  change r ≤ 2 * Real.cos (Real.pi / (n + 2 : ℝ))
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · rw [← hr0]
    exact mul_nonneg zero_le_two (cos_pi_div_add_two_pos' n hn).le
  · let c : ℝ := a 1 / r
    let s : ℝ := b 1 / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hr2 : r ^ 2 = a 1 ^ 2 + b 1 ^ 2 := Real.sq_sqrt (by positivity)
      dsimp [c, s]
      field_simp [hr_pos.ne']
      linarith [hr2]
    have hc_le : c ∈ Set.Icc (-1 : ℝ) 1 := by
      have hc2 : c ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg s]
      exact Set.mem_Icc.mpr (abs_le_of_sq_le_sq' hc2 (by norm_num))
    let φ : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hcos_φ : Real.cos φ = c := by
      dsimp [φ]
      split_ifs <;> simp [Real.cos_arccos hc_le.1 hc_le.2]
    have hsin_φ : Real.sin φ = s := by
      have hsq : Real.sin (Real.arccos c) = |s| := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      dsimp [φ]
      split_ifs with hs
      · rw [hsq, abs_of_nonneg hs]
      · rw [Real.sin_neg, hsq, abs_of_neg (lt_of_not_ge hs), neg_neg]
    let a' : ℕ → ℝ := fun k ↦ a k * Real.cos ((k : ℝ) * φ) + b k * Real.sin ((k : ℝ) * φ)
    let b' : ℕ → ℝ := fun k ↦ b k * Real.cos ((k : ℝ) * φ) - a k * Real.sin ((k : ℝ) * φ)
    have hpos' : ∀ θ : ℝ,
        0 ≤ 1 + ∑ k ∈ Finset.Icc 1 n,
          (a' k * Real.cos ((k : ℝ) * θ) + b' k * Real.sin ((k : ℝ) * θ)) := by
      intro θ
      have hshift := hpos (θ + φ)
      have hterm : ∀ k, a' k * Real.cos ((k : ℝ) * θ) + b' k * Real.sin ((k : ℝ) * θ) =
          a k * Real.cos ((k : ℝ) * (θ + φ)) + b k * Real.sin ((k : ℝ) * (θ + φ)) := by
        intro k
        dsimp [a', b']
        rw [mul_add ((k : ℝ)), Real.cos_add, Real.sin_add]
        ring
      simp_rw [hterm]
      exact hshift
    have ha1' : a' 1 = r := by
      dsimp [a']
      rw [Nat.cast_one, one_mul, hcos_φ, hsin_φ]
      dsimp [c, s]
      have hr2 : r ^ 2 = a 1 ^ 2 + b 1 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr_pos.ne']
      linarith [hr2]
    rw [← ha1']
    exact fejer_szasz_cos_one_upper hn a' b' hpos'

/-- Squared form of `Real.fejer_szasz_trig_bound` for `1 ≤ n`. -/
theorem fejer_szasz_trig_sq_bound {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℝ)
    (hpos : ∀ θ : ℝ,
      0 ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (a k * Real.cos ((k : ℝ) * θ) +
        b k * Real.sin ((k : ℝ) * θ))) :
    a 1 ^ 2 + b 1 ^ 2 ≤ (2 * Real.cos (Real.pi / (n + 2 : ℝ))) ^ 2 := by
  have h := fejer_szasz_trig_bound hn a b hpos
  have hr := Real.sq_sqrt (show 0 ≤ a 1 ^ 2 + b 1 ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (a 1 ^ 2 + b 1 ^ 2)]

/-- Fejér–Egerváry–Szász coefficient bound for nonnegative cosine polynomials of degree
`n ≥ 1`. -/
theorem fejer_szasz_cos_bound {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ)
    (hpos : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ)) :
    |c 1| ≤ Real.cos (Real.pi / (n + 2 : ℝ)) := by
  have hpos' : ∀ θ : ℝ,
      0 ≤ 1 + ∑ k ∈ Finset.Icc 1 n,
        ((2 * c k) * Real.cos ((k : ℝ) * θ) + (0 : ℝ) * Real.sin ((k : ℝ) * θ)) := by
    intro θ
    simp only [zero_mul, add_zero, mul_assoc, ← Finset.mul_sum]
    exact hpos θ
  have h := fejer_szasz_trig_bound hn (fun k ↦ 2 * c k) (fun _ ↦ 0) hpos'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs, abs_mul, Nat.abs_ofNat] at h
  linarith

/-- Sharpness witness at `n = 1`: `1 + cos θ ≥ 0` attains `|c 1| = cos (π / 3) = 1 / 2`. -/
theorem fejer_szasz_cos_bound_sharp_one :
    let c : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 0
    (∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 1, c k * Real.cos ((k : ℝ) * θ)) ∧
      |c 1| = Real.cos (Real.pi / (1 + 2 : ℝ)) := by
  dsimp
  refine ⟨fun θ ↦ ?_, ?_⟩
  · simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, Nat.cast_one, one_mul]
    linarith [Real.neg_one_le_cos θ]
  · rw [show (1 + 2 : ℝ) = 3 by norm_num, Real.cos_pi_div_three, abs_of_pos (by norm_num)]

/-- Negative witness against extending the `n = 1` bound to `n = 2`: there exists a nonnegative
degree-`2` cosine polynomial whose first coefficient exceeds `cos (π / 3)` and attains
`cos (π / 4)`. -/
theorem fejer_szasz_cos_bound_strict_one_lt_two :
    ∃ c : ℕ → ℝ,
      (∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 2, c k * Real.cos ((k : ℝ) * θ)) ∧
      Real.cos (Real.pi / (1 + 2 : ℝ)) < |c 1| ∧
      |c 1| = Real.cos (Real.pi / (2 + 2 : ℝ)) := by
  let c : ℕ → ℝ := fun k ↦ if k = 1 then Real.sqrt 2 / 2 else if k = 2 then 1 / 4 else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro θ
    have hsum : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hsum, Finset.sum_pair (by decide)]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hsq : 0 ≤ (Real.cos θ + Real.sqrt 2 / 2) ^ 2 := sq_nonneg _
    dsimp [c]
    simp only [Nat.cast_one, one_mul]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hcos2, hsq]
  · dsimp [c]
    rw [abs_of_pos (by positivity), show (1 + 2 : ℝ) = 3 by norm_num,
      Real.cos_pi_div_three]
    have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · dsimp [c]
    rw [abs_of_pos (by positivity), show (2 + 2 : ℝ) = 4 by norm_num,
      Real.cos_pi_div_four]

end Real
