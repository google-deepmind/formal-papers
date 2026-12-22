module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Sheppard's `₃F₂(1)` Transformation, Complex Euler Beta Integral, and Complex Gauss Summation

This module develops three foundational pillars of algebraic and complex-analytic hypergeometric
theory:

1. **Sheppard's terminating `₃F₂(1)` transformation and continuous dual Hahn symmetry**:
   - pole-free commutative-ring double-sum identity `Hypergeometric.sheppard_terminating_3F2_sum`;
   - quotient form `Hypergeometric.sheppard_terminating_3F2` over characteristic-zero fields;
   - full parameter-permutation symmetry (`a ↔ b`, `b ↔ c`, `a ↔ c`) of the pole-free continuous
     dual Hahn sum (`Hypergeometric.continuousDualHahn_sum_symm_ab`, `symm_bc`, `symm_ac`).
2. **Complex Euler Beta integral representation for `₂F₁(a, b; c; z)`**:
   - left-parameter Beta shift `Complex.betaIntegral_add_nat_left`;
   - Gamma-normalized integral representation
     `Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral` for `‖z‖ < 1`, `0 < b.re`,
     `0 < (c - b).re`.
3. **Complex Gauss summation theorem at `z = 1`**:
   - Euler-limit Gamma ratio asymptotic `Complex.isEquivalent_Gamma_natCast_add_one_add`;
   - absolute summability `Complex.summable_norm_ordinaryHypergeometricCoefficient` and
     `Complex.summable_ordinaryHypergeometricCoefficient` under `∀ n : ℕ, c + n ≠ 0` and
     `0 < (c - a - b).re`;
   - full complex Gauss summation `Complex.hasSum_ordinaryHypergeometricCoefficient` and
     `Complex.tsum_ordinaryHypergeometricCoefficient`, together with non-vacuity and
     boundary-sharpness witnesses.

## Main declarations

* `Hypergeometric.sheppard_terminating_3F2_sum`, `Hypergeometric.sheppard_terminating_3F2`,
  `Hypergeometric.continuousDualHahn_sum_symm_ab`, `Hypergeometric.continuousDualHahn_sum_symm_bc`,
  `Hypergeometric.continuousDualHahn_sum_symm_ac`.
* `Complex.betaIntegral_add_nat_left`, `Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral`.
* `Complex.isEquivalent_Gamma_natCast_add_one_add`,
  `Complex.summable_norm_ordinaryHypergeometricCoefficient`,
  `Complex.summable_ordinaryHypergeometricCoefficient`,
  `Complex.hasSum_ordinaryHypergeometricCoefficient`,
  `Complex.tsum_ordinaryHypergeometricCoefficient`,
  `Complex.tsum_ordinaryHypergeometricCoefficient_one_one_three`,
  `Complex.hasSum_ordinaryHypergeometricCoefficient_I_neg_I_one`,
  `Complex.not_summable_ordinaryHypergeometricCoefficient_one_one_two`.

## References

* Aaron Hendrickson, Claude F. Leibovici, *Exact and approximate solutions to the minimum of
  $1+x+\cdots+x^{2n}$*, arXiv:2105.00135 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics Nat Topology

/-! ### 1. Sheppard's Terminating `₃F₂(1)` Transformation and Continuous Dual Hahn Symmetry -/

namespace Hypergeometric

/-- **Pole-free Sheppard `₃F₂(1)` identity** over an arbitrary commutative ring `R`:
`∑ k ≤ n, C(n, k) (-1)^k (A)_k (B)_k (D + k)_{n - k} (E + k)_{n - k} =`
`∑ k ≤ n, C(n, k) (A)_k (D - B)_k (D + k)_{n - k} (E - A)_{n - k}`. -/
theorem sheppard_terminating_3F2_sum {R : Type*} [CommRing R] (n : ℕ) (A B D E : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval A * (ascPochhammer R k).eval B *
        (ascPochhammer R (n - k)).eval (D + k) * (ascPochhammer R (n - k)).eval (E + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) *
        (ascPochhammer R k).eval A * (ascPochhammer R k).eval (D - B) *
        (ascPochhammer R (n - k)).eval (D + k) * (ascPochhammer R (n - k)).eval (E - A) := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval A *
          (ascPochhammer R k).eval B * (ascPochhammer R (n - k)).eval (D + k) *
          (ascPochhammer R (n - k)).eval (E + k) =
        ∑ m ∈ Ico k (n + 1),
          (n.choose m : R) * (m.choose k : R) * (-1 : R) ^ k *
            (ascPochhammer R m).eval A * (ascPochhammer R k).eval B *
            (ascPochhammer R (m - k)).eval (D + k) *
            (ascPochhammer R (n - m)).eval (D + m) *
            (ascPochhammer R (n - m)).eval (E - A) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hE : (ascPochhammer R (n - k)).eval (E + k) =
        ∑ j ∈ range (n - k + 1), ((n - k).choose j : R) *
          (ascPochhammer R j).eval (A + k) *
          (ascPochhammer R (n - k - j)).eval (E - A) := by
      rw [show E + (k : R) = (A + k) + (E - A) by ring, ascPochhammer_eval_add_eq_sum]
    rw [hE, mul_sum, sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcomb : (n.choose k : R) * ((n - k).choose j : R) =
        (n.choose (k + j) : R) * ((k + j).choose k : R) := by
      have h1 := Nat.choose_mul (n := n) (k := k + j) (s := k) (Nat.le_add_right k j)
      rw [Nat.add_sub_cancel_left] at h1
      simpa only [Nat.cast_mul, mul_comm] using congrArg (Nat.cast : ℕ → R) h1.symm
    have hA : (ascPochhammer R k).eval A * (ascPochhammer R j).eval (A + k) =
        (ascPochhammer R (k + j)).eval A := (TauCeti.ascPochhammer_add_eval A k j).symm
    have hD : (ascPochhammer R (n - k)).eval (D + k) =
        (ascPochhammer R j).eval (D + k) *
          (ascPochhammer R (n - (k + j))).eval (D + ((k + j : ℕ) : R)) := by
      have hsub : n - k = j + (n - (k + j)) := by omega
      conv_lhs => rw [hsub, TauCeti.ascPochhammer_add_eval]
      rw [Nat.cast_add, add_assoc]
    rw [Nat.add_sub_cancel_left, show n - k - j = n - (k + j) by omega, hD]
    linear_combination
      ((-1 : R) ^ k * (ascPochhammer R (k + j)).eval A * (ascPochhammer R k).eval B *
        (ascPochhammer R j).eval (D + k) *
        (ascPochhammer R (n - (k + j))).eval (D + ↑(k + j)) *
        (ascPochhammer R (n - (k + j))).eval (E - A)) * hcomb +
      ((n.choose k : R) * ((n - k).choose j : R) * (-1 : R) ^ k * (ascPochhammer R k).eval B *
        (ascPochhammer R j).eval (D + k) *
        (ascPochhammer R (n - (k + j))).eval (D + ↑(k + j)) *
        (ascPochhammer R (n - (k + j))).eval (E - A)) * hA
  rw [sum_congr rfl hterm]; simp_rw [range_eq_Ico]
  rw [sum_Ico_Ico_comm]; simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun m _ ↦ ?_
  have hinner : ∑ k ∈ range (m + 1),
      (n.choose m : R) * (m.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R m).eval A * (ascPochhammer R k).eval B *
        (ascPochhammer R (m - k)).eval (D + k) *
        (ascPochhammer R (n - m)).eval (D + m) *
        (ascPochhammer R (n - m)).eval (E - A) =
      (n.choose m : R) * (ascPochhammer R m).eval A *
        (ascPochhammer R (n - m)).eval (D + m) * (ascPochhammer R (n - m)).eval (E - A) *
        ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) *
          (ascPochhammer R k).eval B * (ascPochhammer R (m - k)).eval (D + k) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hinner, TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer m B D]; ring

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

/-- **Sheppard's terminating `₃F₂(1)` transformation** over a characteristic-zero field `K`:
`(E)_n * ₃F₂(-n, A, B; D, E; 1) = (E - A)_n * ₃F₂(-n, A, D - B; D, 1 + A - E - n; 1)`
whenever the denominator Pochhammer factors `(D)_n`, `(E)_n`, and `(1 + A - E - n)_n` are
nonzero. -/
theorem sheppard_terminating_3F2 {K : Type*} [Field K] [CharZero K] (n : ℕ) (A B D E : K)
    (hD : ∀ k < n, D + k ≠ 0) (hE : ∀ k < n, E + k ≠ 0)
    (hEA : ∀ k < n, 1 + A - E - n + k ≠ 0) :
    (ascPochhammer K n).eval E *
        terminatingGeneralized n ![-(n : K), A, B] ![D, E] 1 =
      (ascPochhammer K n).eval (E - A) *
        terminatingGeneralized n ![-(n : K), A, D - B] ![D, 1 + A - E - n] 1 := by
  have hDn : (ascPochhammer K n).eval D ≠ 0 := ascPochhammer_eval_ne_zero hD
  have hEn : (ascPochhammer K n).eval E ≠ 0 := ascPochhammer_eval_ne_zero hE
  have hEAn0 : (ascPochhammer K n).eval (1 + A - E - n) ≠ 0 := ascPochhammer_eval_ne_zero hEA
  apply mul_left_cancel₀ hDn
  rw [← mul_assoc, ← mul_assoc, terminatingGeneralized_def, terminatingGeneralized_def,
    mul_sum, mul_sum]
  have hlhs : ∑ k ∈ range (n + 1),
      (ascPochhammer K n).eval D * (ascPochhammer K n).eval E *
        generalizedCoeff ![-(n : K), A, B] ![D, E] 1 k =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval A * (ascPochhammer K k).eval B *
        (ascPochhammer K (n - k)).eval (D + k) * (ascPochhammer K (n - k)).eval (E + k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hDk : (ascPochhammer K k).eval D ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hDn
    have hEk : (ascPochhammer K k).eval E ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hEn
    have hDs : (ascPochhammer K n).eval D =
        (ascPochhammer K k).eval D * (ascPochhammer K (n - k)).eval (D + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hEs : (ascPochhammer K n).eval E =
        (ascPochhammer K k).eval E * (ascPochhammer K (n - k)).eval (E + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg' : (ascPochhammer K k).eval (-(n : K)) =
        (-1 : K) ^ k * (n.choose k : K) * (k ! : K) := by
      rw [TauCeti.ascPochhammer_eval_neg_natCast]; ring
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [hDs, hEs, hneg']; field_simp [hfk, hDk, hEk]
  have hrhs : ∑ k ∈ range (n + 1),
      (ascPochhammer K n).eval D * (ascPochhammer K n).eval (E - A) *
        generalizedCoeff ![-(n : K), A, D - B] ![D, 1 + A - E - n] 1 k =
      ∑ k ∈ range (n + 1), (n.choose k : K) *
        (ascPochhammer K k).eval A * (ascPochhammer K k).eval (D - B) *
        (ascPochhammer K (n - k)).eval (D + k) * (ascPochhammer K (n - k)).eval (E - A) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hDk : (ascPochhammer K k).eval D ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hDn
    have hEAk : (ascPochhammer K k).eval (1 + A - E - n) ≠ 0 :=
      TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hEAn0
    have hDs : (ascPochhammer K n).eval D =
        (ascPochhammer K k).eval D * (ascPochhammer K (n - k)).eval (D + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hEAn : (ascPochhammer K n).eval (E - A) =
        (-1 : K) ^ k * (ascPochhammer K k).eval (1 + A - E - n) *
          (ascPochhammer K (n - k)).eval (E - A) := by
      have href := TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub (E - A)
        (Nat.sub_le n k)
      rw [Nat.sub_sub_self hkn, show (1 : K) - (n : K) - (E - A) = 1 + A - E - n by ring] at href
      linear_combination (ascPochhammer K n).eval (E - A) * (-hsq) - (-1 : K) ^ k * href
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg' : (ascPochhammer K k).eval (-(n : K)) =
        (-1 : K) ^ k * (n.choose k : K) * (k ! : K) := by
      rw [TauCeti.ascPochhammer_eval_neg_natCast]; ring
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [hDs, hEAn, hneg']
    field_simp [hfk, hDk, hEAk]
    linear_combination
      ((n.choose k : K) * (ascPochhammer K k).eval A * (ascPochhammer K k).eval (D - B) *
        (ascPochhammer K (n - k)).eval (D + k) * (ascPochhammer K (n - k)).eval (E - A)) * hsq
  rw [hlhs, hrhs, sheppard_terminating_3F2_sum]

/-- **Continuous dual Hahn symmetry (`a ↔ b`)**: the pole-free continuous dual Hahn hypergeometric
sum is invariant under exchanging `a` and `b` over any commutative ring `R`. -/
theorem continuousDualHahn_sum_symm_ab {R : Type*} [CommRing R] (n : ℕ) (a b c w : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + b + k) *
        (ascPochhammer R (n - k)).eval (a + c + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (b + w) * (ascPochhammer R k).eval (b - w) *
        (ascPochhammer R (n - k)).eval (b + a + k) *
        (ascPochhammer R (n - k)).eval (b + c + k) := by
  rw [sheppard_terminating_3F2_sum n (a + w) (a - w) (a + b) (a + c),
    sheppard_terminating_3F2_sum n (b + w) (b - w) (b + a) (b + c)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show a + b - (a - w) = b + w by ring, show a + c - (a + w) = c - w by ring,
    show b + a - (b - w) = a + w by ring, show b + c - (b + w) = c - w by ring,
    show b + a + (k : R) = a + b + k by ring]
  ring

/-- **Continuous dual Hahn symmetry (`b ↔ c`)**: the pole-free continuous dual Hahn hypergeometric
sum is invariant under exchanging `b` and `c` over any commutative ring `R`. -/
theorem continuousDualHahn_sum_symm_bc {R : Type*} [CommRing R] (n : ℕ) (a b c w : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + b + k) *
        (ascPochhammer R (n - k)).eval (a + c + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + c + k) *
        (ascPochhammer R (n - k)).eval (a + b + k) :=
  sum_congr rfl fun _ _ ↦ by ring

/-- **Continuous dual Hahn symmetry (`a ↔ c`)**: the pole-free continuous dual Hahn hypergeometric
sum is invariant under exchanging `a` and `c` over any commutative ring `R`. -/
theorem continuousDualHahn_sum_symm_ac {R : Type*} [CommRing R] (n : ℕ) (a b c w : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + b + k) *
        (ascPochhammer R (n - k)).eval (a + c + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (c + w) * (ascPochhammer R k).eval (c - w) *
        (ascPochhammer R (n - k)).eval (c + b + k) *
        (ascPochhammer R (n - k)).eval (c + a + k) := by
  calc _ = ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (a + w) * (ascPochhammer R k).eval (a - w) *
        (ascPochhammer R (n - k)).eval (a + c + k) *
        (ascPochhammer R (n - k)).eval (a + b + k) :=
        continuousDualHahn_sum_symm_bc n a b c w
    _ = ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (c + w) * (ascPochhammer R k).eval (c - w) *
        (ascPochhammer R (n - k)).eval (c + a + k) *
        (ascPochhammer R (n - k)).eval (c + b + k) :=
        continuousDualHahn_sum_symm_ab n a c b w
    _ = _ := continuousDualHahn_sum_symm_bc n c a b w

end Hypergeometric

/-! ### 2. Complex Euler Beta Integral Representation for `₂F₁(a, b; c; z)` -/

namespace Complex

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w + (k : ℂ) ≠ 0 :=
  fun h ↦ ne_neg_natCast_of_re_pos hw k (by linear_combination h)

/-- **Left-parameter natural shift for `Complex.betaIntegral`**: for `0 < b.re` and
`0 < (c - b).re`, `Β(b + n, c - b) = ((b)_n / (c)_n) * Β(b, c - b)`. -/
theorem betaIntegral_add_nat_left {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) (n : ℕ) :
    betaIntegral (b + n) (c - b) =
      ((ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c) * betaIntegral b (c - b) := by
  have hc : 0 < c.re := by
    have hre : (c - b).re = c.re - b.re := sub_re c b
    linarith
  have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos hb)
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos hc)
  have hpc : (ascPochhammer ℂ n).eval c ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero (ne_neg_natCast_of_re_pos hc) n
  have hGbn : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b :=
    Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hb) n
  have hGcn : Gamma (c + n) = (ascPochhammer ℂ n).eval c * Gamma c :=
    Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hc) n
  rw [betaIntegral_eq_Gamma_mul_div (b + n) (c - b) hbn hcb,
    betaIntegral_eq_Gamma_mul_div b (c - b) hb hcb,
    show b + (n : ℂ) + (c - b) = c + n by ring, show b + (c - b) = c by ring, hGbn, hGcn]
  field_simp [hGb, hGc, hpc]

/-- **Gamma-normalized complex Euler Beta integral representation for `₂F₁(a, b; c; z)`**: for
`‖z‖ < 1`, `0 < b.re`, and `0 < (c - b).re`,
`ordinaryHypergeometric a b c z = Γ(c) / (Γ(b) * Γ(c - b)) *`
`∫ t in Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * z) ^ (-a)`. -/
theorem ordinaryHypergeometric_eq_gamma_mul_betaIntegral {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    ordinaryHypergeometric a b c z =
      Gamma c / (Gamma b * Gamma (c - b)) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
  have hbc : b.re < c.re := by simpa [sub_re, sub_pos] using hcb
  have hc : 0 < c.re := hb.trans hbc
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero (ne_neg_natCast_of_re_pos hc)
  have hreg := regularizedGaussHGFun_eq_eulerIntegral a hb hbc hz
  rw [← ordinaryHypergeometric_div_Gamma_eq (ne_neg_natCast_of_re_pos hc), eulerIntegral_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hreg
  have hint :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * (t : ℂ)) ^ (-a)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; ring_nf
  rw [hint] at hreg
  have hmul := congrArg (Gamma c * ·) hreg
  rw [mul_div_cancel₀ _ hGc, ← mul_assoc, ← div_eq_mul_inv] at hmul
  exact hmul

/-! ### 3. Complex Gauss Summation Theorem at `z = 1` -/

/-- **Complex Euler limit formula in ratio form**: for every `s : ℂ`,
`Complex.Gamma (n + 1 + s) ~[atTop] (n : ℂ) ^ s * n!`. -/
theorem isEquivalent_Gamma_natCast_add_one_add (s : ℂ) :
    (fun n : ℕ ↦ Gamma ((n : ℂ) + 1 + s)) ~[atTop] fun n : ℕ ↦ (n : ℂ) ^ s * (n ! : ℂ) := by
  refine (Asymptotics.isEquivalent_of_tendsto_one ?_).symm
  refine (tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow (s + 1)).congr fun n ↦ ?_
  simp only [Pi.div_apply, add_sub_cancel_right]
  rw [show (s : ℂ) + 1 + (n : ℂ) = (n : ℂ) + 1 + s by ring, div_eq_inv_mul, mul_comm ((n ! : ℂ))]

private lemma Gamma_mul_coeff_regularizedGaussHGFunSeries {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    Gamma c * (regularizedGaussHGFunSeries a b c).coeff n =
      ordinaryHypergeometricCoefficient a b c n := by
  have hc' : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ hc k (by linear_combination hk)
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc'
  rw [coeff_regularizedGaussHGFunSeries, Gamma_add_natCast_eq_ascPochhammer_eval_mul hc' n]
  simp only [ordinaryHypergeometricCoefficient]
  field_simp [hGc]

/-- At `z = 1`, `ordinaryHypergeometricCoefficient a b c` is absolutely summable over `ℂ` when
`c + n ≠ 0` (`∀ n : ℕ`) and `0 < (c - a - b).re`. -/
theorem summable_norm_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖) := by
  have hreg := summable_norm_regularizedHGFunCoeff_of_re_pos (a := {a, b}) (b := {c})
    (by simp) (by simpa [sub_sub] using hcab) (z := 1) (by simp)
  refine (hreg.mul_left ‖Gamma c‖).congr fun n ↦ ?_
  rw [← norm_mul, one_pow, mul_one, ← Gamma_mul_coeff_regularizedGaussHGFunSeries hc n,
    coeff_regularizedGaussHGFunSeries]
  simp [regularizedHGFunCoeff]

/-- At `z = 1`, `ordinaryHypergeometricCoefficient a b c` is summable over `ℂ` when
`c + n ≠ 0` (`∀ n : ℕ`) and `0 < (c - a - b).re`. -/
theorem summable_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Summable (ordinaryHypergeometricCoefficient a b c) :=
  (summable_norm_ordinaryHypergeometricCoefficient hc hcab).of_norm

/-- **Complex Gauss summation theorem at `z = 1`**: for all complex parameters `a, b, c : ℂ`
satisfying `∀ n : ℕ, c + n ≠ 0` and `0 < (c - a - b).re`,
`HasSum (ordinaryHypergeometricCoefficient a b c) (Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b)))`.
-/
theorem hasSum_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    HasSum (ordinaryHypergeometricCoefficient a b c)
      (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) := by
  have hs_reg : Summable (fun n : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff n) := by
    have hreg := summable_norm_regularizedHGFunCoeff_of_re_pos (a := {a, b}) (b := {c})
      (by simp) (by simpa [sub_sub] using hcab) (z := 1) (by simp)
    exact (hreg.congr fun n ↦ by
      simp [coeff_regularizedGaussHGFunSeries, regularizedHGFunCoeff]).of_norm
  have hA := tendsto_tsum_powerSeries_nhdsWithin_lt hs_reg.hasSum.tendsto_sum_nat
  simp_rw [← regularizedGaussHGFun_eq_tsum_coeff_mul_pow] at hA
  have hball : Tendsto ofReal (𝓝[<] 1) (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
      simpa [abs_lt] using hx
  have hlim := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at hcab ⊢; linarith)).mono_left hball
  have hsum_reg : HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff n)
      (Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) := by
    rw [← tendsto_nhds_unique hA hlim]; exact hs_reg.hasSum
  rw [mul_div_assoc]
  exact (hsum_reg.mul_left (Gamma c)).congr_fun
    fun n ↦ (Gamma_mul_coeff_regularizedGaussHGFunSeries hc n).symm

/-- **Complex Gauss summation formula (`tsum` form)** at `z = 1`. -/
theorem tsum_ordinaryHypergeometricCoefficient {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) :=
  (hasSum_ordinaryHypergeometricCoefficient hc hcab).tsum_eq

/-- Non-vacuity witness for `Complex.tsum_ordinaryHypergeometricCoefficient`:
`₂F₁(1, 1; 3; 1) = 2`. -/
theorem tsum_ordinaryHypergeometricCoefficient_one_one_three :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 : ℂ) 1 3 n) = 2 := by
  rw [tsum_ordinaryHypergeometricCoefficient
    (add_natCast_ne_zero_of_re_pos (by norm_num : 0 < (3 : ℂ).re))
    (by norm_num : 0 < ((3 : ℂ) - 1 - 1).re)]
  have hG3 : Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num
  rw [show (3 : ℂ) - 1 - 1 = 1 by norm_num, show (3 : ℂ) - 1 = 2 by norm_num, hG3, hG2,
    Gamma_one]
  norm_num

/-- Non-real complex witness for `Complex.hasSum_ordinaryHypergeometricCoefficient`:
`HasSum (ordinaryHypergeometricCoefficient I (-I) 1) (1 / (Γ(1 - I) * Γ(1 + I)))`. -/
theorem hasSum_ordinaryHypergeometricCoefficient_I_neg_I_one :
    HasSum (ordinaryHypergeometricCoefficient I (-I) 1)
      (1 / (Gamma (1 - I) * Gamma (1 + I))) := by
  have h := hasSum_ordinaryHypergeometricCoefficient
    (a := I) (b := -I) (c := 1)
    (add_natCast_ne_zero_of_re_pos (by simp))
    (by simp)
  simpa [sub_neg_eq_add, Gamma_one] using h

/-- Sharpness witness for `0 < (c - a - b).re` in complex Gauss summation: at
`(a, b, c) = (1, 1, 2)` the non-pole condition holds and `(c - a - b).re = 0`, yet the series
reduces to the harmonic series `∑ (n + 1)⁻¹` and is not summable. -/
theorem not_summable_ordinaryHypergeometricCoefficient_one_one_two :
    ¬ Summable (ordinaryHypergeometricCoefficient (1 : ℂ) 1 2) := by
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM (ordinaryHypergeometricCoefficient (1 : ℂ) 1 2 n)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    funext n
    have h2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
      have h1 : (ascPochhammer ℂ (n + 1)).eval (1 : ℂ) =
          (1 : ℂ) * (ascPochhammer ℂ n).eval (2 : ℂ) := by
        simpa [one_add_one_eq_two] using
          TauCeti.ascPochhammer_succ_eval_left (R := ℂ) n (1 : ℂ)
      rw [ascPochhammer_eval_one, one_mul] at h1
      exact h1.symm
    have hcoeff : ordinaryHypergeometricCoefficient (1 : ℂ) 1 2 n = ((n : ℂ) + 1)⁻¹ := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, h2, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hn_ne, hn1_ne]
    rw [hcoeff, reCLM_apply]
    simp only [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_inv, ofReal_re, one_div]
  rw [hterm] at hre
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))

end Complex

end
