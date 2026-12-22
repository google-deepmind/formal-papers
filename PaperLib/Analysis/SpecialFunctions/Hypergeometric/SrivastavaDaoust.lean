module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Integer-Indexed Pochhammer Symbols and Srivastava–Daoust Hypergeometric Series

This module develops integer-indexed Pochhammer symbols over arbitrary fields, Gamma-ratio
generalized Pochhammer symbols over `ℝ` and `ℂ`, and the Srivastava–Daoust generalized Lauricella
multivariate hypergeometric functions:

1. **Integer-indexed Pochhammer symbol (`Hypergeometric.intPochhammer`)**: extension of the rising
   factorial $(a)_k$ to $k \in \mathbb{Z}$ over any field `K` via
   $(a)_n = \prod_{j=0}^{n-1}(a+j)$ for $n \in \mathbb{N}$ and
   $(a)_{-m} = (-1)^m / (1 - a)_m$ for $m \in \mathbb{N}$, together with the shift-reflection
   identity $(a)_{-m+p} (1 - a)_m = (-1)^m (a - m)_p$.
2. **Gamma-ratio Pochhammer symbols (`Hypergeometric.realPochhammer`,
   `Hypergeometric.complexPochhammer`)**: real and complex generalized Pochhammer symbols
   $(a)_x = \Gamma(a + x) / \Gamma(a)$, bridging to `ascPochhammer` at natural numbers and to
   `intPochhammer` at integers away from the poles of $\Gamma$, with explicit specialization at
   $a = -1/2$ and $k = -m + p$.
3. **Srivastava–Daoust generalized Lauricella hypergeometric functions
   (`Hypergeometric.srivastavaDaoustCoeff`, `Hypergeometric.srivastavaDaoust`,
   `Hypergeometric.srivastavaDaoustComplexCoeff`, `Hypergeometric.srivastavaDaoustComplex`)**:
   multi-index Gamma-ratio coefficients and multivariate power series over `ℝ` and `ℂ`, origin
   normalization, specialization of the bivariate unit-weight case to Kampé de Fériet's
   `Hypergeometric.kampeDeFerietCoeff`, and iterated triple-series expansion for $n = 3$.

## Main declarations

* `Hypergeometric.intPochhammer`, `Hypergeometric.intPochhammer_def`,
  `Hypergeometric.intPochhammer_zero`, `Hypergeometric.intPochhammer_natCast`,
  `Hypergeometric.intPochhammer_neg_natCast`,
  `Hypergeometric.intPochhammer_neg_natCast_add_natCast`.
* `Hypergeometric.realPochhammer`, `Hypergeometric.realPochhammer_def`,
  `Hypergeometric.realPochhammer_zero`, `Hypergeometric.realPochhammer_natCast`,
  `Hypergeometric.realPochhammer_intCast`, `Hypergeometric.realPochhammer_neg_half_intCast`,
  `Hypergeometric.realPochhammer_neg_half_intCast_ne_zero`.
* `Hypergeometric.complexPochhammer`, `Hypergeometric.complexPochhammer_def`,
  `Hypergeometric.complexPochhammer_zero`, `Hypergeometric.complexPochhammer_natCast`.
* `Hypergeometric.srivastavaDaoustCoeff`, `Hypergeometric.srivastavaDaoustCoeff_def`,
  `Hypergeometric.srivastavaDaoustCoeff_zero`, `Hypergeometric.srivastavaDaoust`,
  `Hypergeometric.srivastavaDaoust_def`, `Hypergeometric.srivastavaDaoust_zero`.
* `Hypergeometric.srivastavaDaoustComplexCoeff`, `Hypergeometric.srivastavaDaoustComplexCoeff_def`,
  `Hypergeometric.srivastavaDaoustComplexCoeff_zero`, `Hypergeometric.srivastavaDaoustComplex`,
  `Hypergeometric.srivastavaDaoustComplex_def`, `Hypergeometric.srivastavaDaoustComplex_zero`.
* `Hypergeometric.srivastavaDaoustCoeff_two_eq_kampeDeFerietCoeff`,
  `Hypergeometric.srivastavaDaoustComplexCoeff_two_eq_kampeDeFerietCoeff`,
  `Hypergeometric.srivastavaDaoust_triple_eq_tsum`,
  `Hypergeometric.srivastavaDaoustComplex_triple_eq_tsum`.

## References

* M. A. Pathan, M. I. Qureshi, Javid Majid, *Analytical expression for the exact curved surface
  area and volume of a hyperboloid of one sheet via Mellin-Barnes type contour integration*,
  arXiv:2210.08446 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Integer-Indexed Pochhammer Symbols over Arbitrary Fields -/

section IntPochhammer

/-- Integer-indexed rising Pochhammer symbol `(a)_k` over a field `K`, extending
`(ascPochhammer K n).eval a` for `k = n : ℕ` by `(a)_{-(n + 1)} = (-1)^{n + 1} / (1 - a)_{n + 1}`
on negative integers. -/
def intPochhammer {K : Type*} [Field K] (a : K) (k : ℤ) : K :=
  k.casesOn (fun n ↦ (ascPochhammer K n).eval a)
    (fun n ↦ (-1 : K) ^ (n + 1) / (ascPochhammer K (n + 1)).eval (1 - a))

/-- Definitional expansion of `Hypergeometric.intPochhammer`. -/
theorem intPochhammer_def {K : Type*} [Field K] (a : K) (k : ℤ) :
    intPochhammer a k =
      k.casesOn (fun n ↦ (ascPochhammer K n).eval a)
        (fun n ↦ (-1 : K) ^ (n + 1) / (ascPochhammer K (n + 1)).eval (1 - a)) :=
  rfl

/-- Constant normalization `intPochhammer a 0 = 1`. -/
@[simp, grind =]
theorem intPochhammer_zero {K : Type*} [Field K] (a : K) :
    intPochhammer a 0 = 1 := by
  change (ascPochhammer K 0).eval a = 1
  simp

/-- Evaluation of `Hypergeometric.intPochhammer` at a natural number `n : ℕ`. -/
theorem intPochhammer_natCast {K : Type*} [Field K] (a : K) (n : ℕ) :
    intPochhammer a (n : ℤ) = (ascPochhammer K n).eval a :=
  rfl

/-- Reflection formula `intPochhammer a (-(m : ℤ)) = (-1)^m / (1 - a)_m` for `m : ℕ`. -/
theorem intPochhammer_neg_natCast {K : Type*} [Field K] (a : K) (m : ℕ) :
    intPochhammer a (-(m : ℤ)) = (-1 : K) ^ m / (ascPochhammer K m).eval (1 - a) := by
  cases m with
  | zero => simp
  | succ n =>
    have hneg : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := rfl
    rw [hneg, intPochhammer_def]

private lemma ascPochhammer_eval_sub_natCast {K : Type*} [Field K] (a : K) (m : ℕ) :
    (ascPochhammer K m).eval (a - (m : K)) =
      (-1 : K) ^ m * (ascPochhammer K m).eval (1 - a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (ascPochhammer K (m + 1)).eval (a - ((m + 1 : ℕ) : K)) =
        (ascPochhammer K 1).eval (a - ((m + 1 : ℕ) : K)) *
          (ascPochhammer K m).eval (a - ((m + 1 : ℕ) : K) + 1) := by
      rw [show m + 1 = 1 + m from Nat.add_comm m 1]
      simp only [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_one,
        Nat.cast_one]
    have hstep : a - ((m + 1 : ℕ) : K) + 1 = a - (m : K) := by
      push_cast; ring
    have hsign : a - ((m + 1 : ℕ) : K) = -(1 - a + (m : K)) := by
      push_cast; ring
    rw [hmul, ascPochhammer_one, eval_X, hstep, ih, hsign, ascPochhammer_succ_eval]
    ring

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {x : K} {m : ℕ}
    (hx : ∀ j < m, x + (j : K) ≠ 0) :
    (ascPochhammer K m).eval x ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)) (hx m (Nat.lt_succ_self m))

/-- Shift-reflection identity `(a)_{-m + p} * (1 - a)_m = (-1)^m * (a - m)_p` over any field `K`,
valid whenever `1 - a + j ≠ 0` for all `j < m`. -/
theorem intPochhammer_neg_natCast_add_natCast {K : Type*} [Field K] {a : K} {m : ℕ}
    (ha : ∀ j < m, 1 - a + (j : K) ≠ 0) (p : ℕ) :
    intPochhammer a (-(m : ℤ) + (p : ℤ)) * (ascPochhammer K m).eval (1 - a) =
      (-1 : K) ^ m * (ascPochhammer K p).eval (a - (m : K)) := by
  by_cases hmp : m ≤ p
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmp
    have hidx : -(m : ℤ) + ((m + r : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
    have hsplit : (ascPochhammer K (m + r)).eval (a - (m : K)) =
        (ascPochhammer K m).eval (a - (m : K)) * (ascPochhammer K r).eval a := by
      simp only [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast,
        sub_add_cancel]
    rw [hidx, intPochhammer_natCast, hsplit, ascPochhammer_eval_sub_natCast]
    have hsign : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (ascPochhammer K r).eval a * (ascPochhammer K m).eval (1 - a) =
          ((-1 : K) ^ m * (-1 : K) ^ m) *
            ((ascPochhammer K m).eval (1 - a) * (ascPochhammer K r).eval a) := by
        rw [hsign]; ring
      _ = (-1 : K) ^ m *
            (((-1 : K) ^ m * (ascPochhammer K m).eval (1 - a)) * (ascPochhammer K r).eval a) := by
        ring
  · push Not at hmp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hmp)
    have hidx : -((p + q : ℕ) : ℤ) + (p : ℤ) = -(q : ℤ) := by push_cast; ring
    have hq_ne : (ascPochhammer K q).eval (1 - a) ≠ 0 :=
      ascPochhammer_eval_ne_zero fun j hj ↦ ha j (by omega)
    have hsplit : (ascPochhammer K (p + q)).eval (1 - a) =
        (ascPochhammer K q).eval (1 - a) * (ascPochhammer K p).eval (1 - a + (q : K)) := by
      rw [Nat.add_comm p q]
      simp only [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
    have hrefl : (ascPochhammer K p).eval (a - ((p + q : ℕ) : K)) =
        (-1 : K) ^ p * (ascPochhammer K p).eval (1 - a + (q : K)) := by
      have harg : a - ((p + q : ℕ) : K) = (a - (q : K)) - (p : K) := by push_cast; ring
      have harg' : 1 - (a - (q : K)) = 1 - a + (q : K) := by ring
      rw [harg, ascPochhammer_eval_sub_natCast, harg']
    rw [hidx, intPochhammer_neg_natCast, hsplit, hrefl]
    have hpow : (-1 : K) ^ (p + q) * (-1 : K) ^ p = (-1 : K) ^ q := by
      calc
        (-1 : K) ^ (p + q) * (-1 : K) ^ p = ((-1 : K) ^ p * (-1 : K) ^ p) * (-1 : K) ^ q := by
          rw [pow_add]; ring
        _ = (-1 : K) ^ q := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      ((-1 : K) ^ q / (ascPochhammer K q).eval (1 - a)) *
          ((ascPochhammer K q).eval (1 - a) * (ascPochhammer K p).eval (1 - a + (q : K))) =
          (-1 : K) ^ q * (ascPochhammer K p).eval (1 - a + (q : K)) := by
        field_simp [hq_ne]
      _ = (-1 : K) ^ (p + q) * ((-1 : K) ^ p * (ascPochhammer K p).eval (1 - a + (q : K))) := by
        rw [← hpow]; ring

end IntPochhammer

/-! ### 2. Gamma-Ratio Generalized Pochhammer Symbols over `ℝ` and `ℂ` -/

section GammaPochhammer

/-- Real Gamma-ratio generalized Pochhammer symbol `(a)_x = Real.Gamma (a + x) / Real.Gamma a`. -/
def realPochhammer (a x : ℝ) : ℝ :=
  Real.Gamma (a + x) / Real.Gamma a

/-- Definitional expansion of `Hypergeometric.realPochhammer`. -/
theorem realPochhammer_def (a x : ℝ) :
    realPochhammer a x = Real.Gamma (a + x) / Real.Gamma a :=
  rfl

/-- Constant normalization `realPochhammer a 0 = 1` away from poles of `Real.Gamma`. -/
@[simp, grind =]
theorem realPochhammer_zero {a : ℝ} (ha : Real.Gamma a ≠ 0) :
    realPochhammer a 0 = 1 := by
  simp [realPochhammer_def, div_self ha]

/-- Bridge between `Hypergeometric.realPochhammer` at a natural number `m : ℕ` and
`ascPochhammer ℝ m` away from nonpositive integer poles of `Real.Gamma`. -/
theorem realPochhammer_natCast {a : ℝ} (ha : ∀ n : ℕ, a ≠ -(n : ℝ)) (m : ℕ) :
    realPochhammer a m = (ascPochhammer ℝ m).eval a :=
  Real.Gamma_add_nat_div_Gamma_eq (n := m) a ha

/-- Bridge between `Hypergeometric.realPochhammer` at an integer cast `(k : ℝ)` and
`Hypergeometric.intPochhammer a k` when neither `a` nor `a + k` is a nonpositive integer. -/
theorem realPochhammer_intCast {a : ℝ} (ha : ∀ n : ℕ, a ≠ -(n : ℝ))
    {k : ℤ} (hak : ∀ n : ℕ, a + (k : ℝ) ≠ -(n : ℝ)) :
    realPochhammer a (k : ℝ) = intPochhammer a k := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, intPochhammer_natCast]
    exact realPochhammer_natCast ha m
  | negSucc n =>
    set m : ℕ := n + 1
    have hk : (Int.negSucc n : ℝ) = -(m : ℝ) := by
      simp [m, Int.negSucc_eq]
    have hneg : (Int.negSucc n : ℤ) = -(m : ℤ) := by
      simp [m, Int.negSucc_eq]
    rw [hk, hneg, realPochhammer_def, intPochhammer_neg_natCast]
    have hb : ∀ j : ℕ, a - (m : ℝ) ≠ -(j : ℝ) := by
      intro j hj
      apply hak j
      rw [hk]
      linarith
    have hgamma_a : Real.Gamma a ≠ 0 := by
      rw [Ne, Real.Gamma_eq_zero_iff]
      rintro ⟨j, rfl⟩
      exact ha j rfl
    have hgamma_b : Real.Gamma (a - (m : ℝ)) ≠ 0 := by
      rw [Ne, Real.Gamma_eq_zero_iff]
      rintro ⟨j, hj⟩
      exact hb j hj
    have hrec : Real.Gamma a / Real.Gamma (a - (m : ℝ)) =
        (ascPochhammer ℝ m).eval (a - (m : ℝ)) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := m) (a - (m : ℝ)) hb
      simpa [sub_add_cancel] using h
    rw [ascPochhammer_eval_sub_natCast] at hrec
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpoch_ne : (ascPochhammer ℝ m).eval (1 - a) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, div_eq_zero_iff] at hrec
      rcases hrec with h1 | h2
      · exact hgamma_a h1
      · exact hgamma_b h2
    have hsub : a + -(m : ℝ) = a - (m : ℝ) := by ring
    rw [hsub]
    calc
      Real.Gamma (a - (m : ℝ)) / Real.Gamma a =
          1 / (Real.Gamma a / Real.Gamma (a - (m : ℝ))) := by
        field_simp [hgamma_a, hgamma_b]
      _ = 1 / ((-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval (1 - a)) := by
        rw [hrec]
      _ = (-1 : ℝ) ^ m / (ascPochhammer ℝ m).eval (1 - a) := by
        field_simp [hpoch_ne]
        linarith [hsign]

private lemma neg_half_ne_neg_natCast (n : ℕ) : (-1 / 2 : ℝ) ≠ -(n : ℝ) := by
  intro h
  have hcast : ((-1 : ℤ) : ℝ) = ((-2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hint : (-1 : ℤ) = -2 * (n : ℤ) := Int.cast_injective hcast
  omega

private lemma neg_half_add_int_ne_neg_natCast (k : ℤ) (n : ℕ) :
    (-1 / 2 : ℝ) + (k : ℝ) ≠ -(n : ℝ) := by
  intro h
  have hcast : ((-1 + 2 * k : ℤ) : ℝ) = ((-2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hint : (-1 + 2 * k : ℤ) = -2 * (n : ℤ) := Int.cast_injective hcast
  omega

/-- Half-integer shift-reflection identity for `Hypergeometric.realPochhammer` at `a = -1 / 2` and
`k = -(m : ℤ) + (p : ℤ)`:
`realPochhammer (-1 / 2) (-m + p) * (3 / 2)_m = (-1)^m * (-1 / 2 - m)_p`. -/
theorem realPochhammer_neg_half_intCast (m p : ℕ) :
    realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
        (ascPochhammer ℝ m).eval (3 / 2) =
      (-1 : ℝ) ^ m * (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ)) := by
  rw [realPochhammer_intCast neg_half_ne_neg_natCast
    (neg_half_add_int_ne_neg_natCast (-(m : ℤ) + (p : ℤ)))]
  have h32 : (3 / 2 : ℝ) = 1 - (-1 / 2 : ℝ) := by norm_num
  rw [h32]
  exact intPochhammer_neg_natCast_add_natCast (fun j _ ↦ by positivity) p

/-- Nonvanishing of `realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)` for all `m, p : ℕ`. -/
theorem realPochhammer_neg_half_intCast_ne_zero (m p : ℕ) :
    realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) ≠ 0 := by
  rw [realPochhammer_def]
  refine div_ne_zero ?_ ?_
  · rw [Ne, Real.Gamma_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact neg_half_add_int_ne_neg_natCast (-(m : ℤ) + (p : ℤ)) n hn
  · rw [Ne, Real.Gamma_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact neg_half_ne_neg_natCast n hn

/-- Complex Gamma-ratio generalized Pochhammer symbol
`(a)_z = Complex.Gamma (a + z) / Complex.Gamma a`. -/
def complexPochhammer (a z : ℂ) : ℂ :=
  Complex.Gamma (a + z) / Complex.Gamma a

/-- Definitional expansion of `Hypergeometric.complexPochhammer`. -/
theorem complexPochhammer_def (a z : ℂ) :
    complexPochhammer a z = Complex.Gamma (a + z) / Complex.Gamma a :=
  rfl

/-- Constant normalization `complexPochhammer a 0 = 1` away from poles of `Complex.Gamma`. -/
@[simp, grind =]
theorem complexPochhammer_zero {a : ℂ} (ha : Complex.Gamma a ≠ 0) :
    complexPochhammer a 0 = 1 := by
  simp [complexPochhammer_def, div_self ha]

/-- Bridge between `Hypergeometric.complexPochhammer` at a natural number `m : ℕ` and
`ascPochhammer ℂ m` away from nonpositive integer poles of `Complex.Gamma`. -/
theorem complexPochhammer_natCast {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (m : ℕ) :
    complexPochhammer a m = (ascPochhammer ℂ m).eval a :=
  Complex.Gamma_add_nat_div_Gamma_eq (n := m) a ha

end GammaPochhammer

/-! ### 3. Srivastava–Daoust Generalized Lauricella Hypergeometric Functions -/

section SrivastavaDaoust

/-- Multi-index Gamma-ratio coefficient of the real Srivastava–Daoust generalized Lauricella
hypergeometric series in `n` variables. -/
def srivastavaDaoustCoeff {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℝ) (ϑ : Fin A → Fin n → ℝ)
    (b : (i : Fin n) → Fin (B i) → ℝ) (phi : (i : Fin n) → Fin (B i) → ℝ)
    (c : Fin C → ℝ) (ψ : Fin C → Fin n → ℝ)
    (d : (i : Fin n) → Fin (D i) → ℝ) (δ : (i : Fin n) → Fin (D i) → ℝ)
    (m : Fin n → ℕ) : ℝ :=
  ((∏ j : Fin A, realPochhammer (a j) (∑ i : Fin n, (m i : ℝ) * ϑ j i)) *
      ∏ i : Fin n, ∏ j : Fin (B i), realPochhammer (b i j) ((m i : ℝ) * phi i j)) /
    ((∏ j : Fin C, realPochhammer (c j) (∑ i : Fin n, (m i : ℝ) * ψ j i)) *
      ∏ i : Fin n, ∏ j : Fin (D i), realPochhammer (d i j) ((m i : ℝ) * δ i j))

/-- Definitional expansion of `Hypergeometric.srivastavaDaoustCoeff`. -/
theorem srivastavaDaoustCoeff_def {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℝ) (ϑ : Fin A → Fin n → ℝ)
    (b : (i : Fin n) → Fin (B i) → ℝ) (phi : (i : Fin n) → Fin (B i) → ℝ)
    (c : Fin C → ℝ) (ψ : Fin C → Fin n → ℝ)
    (d : (i : Fin n) → Fin (D i) → ℝ) (δ : (i : Fin n) → Fin (D i) → ℝ)
    (m : Fin n → ℕ) :
    srivastavaDaoustCoeff a ϑ b phi c ψ d δ m =
      ((∏ j : Fin A, realPochhammer (a j) (∑ i : Fin n, (m i : ℝ) * ϑ j i)) *
          ∏ i : Fin n, ∏ j : Fin (B i), realPochhammer (b i j) ((m i : ℝ) * phi i j)) /
        ((∏ j : Fin C, realPochhammer (c j) (∑ i : Fin n, (m i : ℝ) * ψ j i)) *
          ∏ i : Fin n, ∏ j : Fin (D i), realPochhammer (d i j) ((m i : ℝ) * δ i j)) :=
  rfl

/-- Constant-term normalization `srivastavaDaoustCoeff a ϑ b phi c ψ d δ 0 = 1` away from poles of
`Real.Gamma`. -/
@[simp, grind =]
theorem srivastavaDaoustCoeff_zero {n A C : ℕ} {B D : Fin n → ℕ}
    {a : Fin A → ℝ} (ha : ∀ j : Fin A, Real.Gamma (a j) ≠ 0)
    (ϑ : Fin A → Fin n → ℝ)
    {b : (i : Fin n) → Fin (B i) → ℝ} (hb : ∀ i j, Real.Gamma (b i j) ≠ 0)
    (phi : (i : Fin n) → Fin (B i) → ℝ)
    {c : Fin C → ℝ} (hc : ∀ j : Fin C, Real.Gamma (c j) ≠ 0)
    (ψ : Fin C → Fin n → ℝ)
    {d : (i : Fin n) → Fin (D i) → ℝ} (hd : ∀ i j, Real.Gamma (d i j) ≠ 0)
    (δ : (i : Fin n) → Fin (D i) → ℝ) :
    srivastavaDaoustCoeff a ϑ b phi c ψ d δ 0 = 1 := by
  simp [srivastavaDaoustCoeff_def, ha, hb, hc, hd]

/-- Real `n`-variable Srivastava–Daoust generalized Lauricella hypergeometric series
`∑' m : Fin n → ℕ, srivastavaDaoustCoeff a ϑ b phi c ψ d δ m * ∏ i, x i ^ m i / (m i)!`. -/
def srivastavaDaoust {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℝ) (ϑ : Fin A → Fin n → ℝ)
    (b : (i : Fin n) → Fin (B i) → ℝ) (phi : (i : Fin n) → Fin (B i) → ℝ)
    (c : Fin C → ℝ) (ψ : Fin C → Fin n → ℝ)
    (d : (i : Fin n) → Fin (D i) → ℝ) (δ : (i : Fin n) → Fin (D i) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑' m : Fin n → ℕ,
    srivastavaDaoustCoeff a ϑ b phi c ψ d δ m *
      ∏ i : Fin n, x i ^ m i / ((m i)! : ℝ)

/-- Definitional expansion of `Hypergeometric.srivastavaDaoust`. -/
theorem srivastavaDaoust_def {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℝ) (ϑ : Fin A → Fin n → ℝ)
    (b : (i : Fin n) → Fin (B i) → ℝ) (phi : (i : Fin n) → Fin (B i) → ℝ)
    (c : Fin C → ℝ) (ψ : Fin C → Fin n → ℝ)
    (d : (i : Fin n) → Fin (D i) → ℝ) (δ : (i : Fin n) → Fin (D i) → ℝ)
    (x : Fin n → ℝ) :
    srivastavaDaoust a ϑ b phi c ψ d δ x =
      ∑' m : Fin n → ℕ,
        srivastavaDaoustCoeff a ϑ b phi c ψ d δ m *
          ∏ i : Fin n, x i ^ m i / ((m i)! : ℝ) :=
  rfl

/-- Origin evaluation `srivastavaDaoust a ϑ b phi c ψ d δ 0 = 1` away from poles of `Real.Gamma`. -/
@[simp, grind =]
theorem srivastavaDaoust_zero {n A C : ℕ} {B D : Fin n → ℕ}
    {a : Fin A → ℝ} (ha : ∀ j : Fin A, Real.Gamma (a j) ≠ 0)
    (ϑ : Fin A → Fin n → ℝ)
    {b : (i : Fin n) → Fin (B i) → ℝ} (hb : ∀ i j, Real.Gamma (b i j) ≠ 0)
    (phi : (i : Fin n) → Fin (B i) → ℝ)
    {c : Fin C → ℝ} (hc : ∀ j : Fin C, Real.Gamma (c j) ≠ 0)
    (ψ : Fin C → Fin n → ℝ)
    {d : (i : Fin n) → Fin (D i) → ℝ} (hd : ∀ i j, Real.Gamma (d i j) ≠ 0)
    (δ : (i : Fin n) → Fin (D i) → ℝ) :
    srivastavaDaoust a ϑ b phi c ψ d δ 0 = 1 := by
  rw [srivastavaDaoust_def, tsum_eq_single 0]
  · simp [ha, hb, hc, hd]
  · intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have h0 : ∏ j : Fin n, (0 : ℝ) ^ m j / ((m j)! : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
    simp [h0]

/-- Multi-index Gamma-ratio coefficient of the complex Srivastava–Daoust generalized Lauricella
hypergeometric series in `n` variables. -/
def srivastavaDaoustComplexCoeff {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℂ) (ϑ : Fin A → Fin n → ℂ)
    (b : (i : Fin n) → Fin (B i) → ℂ) (phi : (i : Fin n) → Fin (B i) → ℂ)
    (c : Fin C → ℂ) (ψ : Fin C → Fin n → ℂ)
    (d : (i : Fin n) → Fin (D i) → ℂ) (δ : (i : Fin n) → Fin (D i) → ℂ)
    (m : Fin n → ℕ) : ℂ :=
  ((∏ j : Fin A, complexPochhammer (a j) (∑ i : Fin n, (m i : ℂ) * ϑ j i)) *
      ∏ i : Fin n, ∏ j : Fin (B i), complexPochhammer (b i j) ((m i : ℂ) * phi i j)) /
    ((∏ j : Fin C, complexPochhammer (c j) (∑ i : Fin n, (m i : ℂ) * ψ j i)) *
      ∏ i : Fin n, ∏ j : Fin (D i), complexPochhammer (d i j) ((m i : ℂ) * δ i j))

/-- Definitional expansion of `Hypergeometric.srivastavaDaoustComplexCoeff`. -/
theorem srivastavaDaoustComplexCoeff_def {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℂ) (ϑ : Fin A → Fin n → ℂ)
    (b : (i : Fin n) → Fin (B i) → ℂ) (phi : (i : Fin n) → Fin (B i) → ℂ)
    (c : Fin C → ℂ) (ψ : Fin C → Fin n → ℂ)
    (d : (i : Fin n) → Fin (D i) → ℂ) (δ : (i : Fin n) → Fin (D i) → ℂ)
    (m : Fin n → ℕ) :
    srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ m =
      ((∏ j : Fin A, complexPochhammer (a j) (∑ i : Fin n, (m i : ℂ) * ϑ j i)) *
          ∏ i : Fin n, ∏ j : Fin (B i), complexPochhammer (b i j) ((m i : ℂ) * phi i j)) /
        ((∏ j : Fin C, complexPochhammer (c j) (∑ i : Fin n, (m i : ℂ) * ψ j i)) *
          ∏ i : Fin n, ∏ j : Fin (D i), complexPochhammer (d i j) ((m i : ℂ) * δ i j)) :=
  rfl

/-- Constant-term normalization `srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ 0 = 1` away from
poles of `Complex.Gamma`. -/
@[simp, grind =]
theorem srivastavaDaoustComplexCoeff_zero {n A C : ℕ} {B D : Fin n → ℕ}
    {a : Fin A → ℂ} (ha : ∀ j : Fin A, Complex.Gamma (a j) ≠ 0)
    (ϑ : Fin A → Fin n → ℂ)
    {b : (i : Fin n) → Fin (B i) → ℂ} (hb : ∀ i j, Complex.Gamma (b i j) ≠ 0)
    (phi : (i : Fin n) → Fin (B i) → ℂ)
    {c : Fin C → ℂ} (hc : ∀ j : Fin C, Complex.Gamma (c j) ≠ 0)
    (ψ : Fin C → Fin n → ℂ)
    {d : (i : Fin n) → Fin (D i) → ℂ} (hd : ∀ i j, Complex.Gamma (d i j) ≠ 0)
    (δ : (i : Fin n) → Fin (D i) → ℂ) :
    srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ 0 = 1 := by
  simp [srivastavaDaoustComplexCoeff_def, ha, hb, hc, hd]

/-- Complex `n`-variable Srivastava–Daoust generalized Lauricella hypergeometric series
`∑' m : Fin n → ℕ, srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ m * ∏ i, z i ^ m i / (m i)!`. -/
def srivastavaDaoustComplex {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℂ) (ϑ : Fin A → Fin n → ℂ)
    (b : (i : Fin n) → Fin (B i) → ℂ) (phi : (i : Fin n) → Fin (B i) → ℂ)
    (c : Fin C → ℂ) (ψ : Fin C → Fin n → ℂ)
    (d : (i : Fin n) → Fin (D i) → ℂ) (δ : (i : Fin n) → Fin (D i) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∑' m : Fin n → ℕ,
    srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ m *
      ∏ i : Fin n, z i ^ m i / ((m i)! : ℂ)

/-- Definitional expansion of `Hypergeometric.srivastavaDaoustComplex`. -/
theorem srivastavaDaoustComplex_def {n A C : ℕ} {B D : Fin n → ℕ}
    (a : Fin A → ℂ) (ϑ : Fin A → Fin n → ℂ)
    (b : (i : Fin n) → Fin (B i) → ℂ) (phi : (i : Fin n) → Fin (B i) → ℂ)
    (c : Fin C → ℂ) (ψ : Fin C → Fin n → ℂ)
    (d : (i : Fin n) → Fin (D i) → ℂ) (δ : (i : Fin n) → Fin (D i) → ℂ)
    (z : Fin n → ℂ) :
    srivastavaDaoustComplex a ϑ b phi c ψ d δ z =
      ∑' m : Fin n → ℕ,
        srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ m *
          ∏ i : Fin n, z i ^ m i / ((m i)! : ℂ) :=
  rfl

/-- Origin evaluation `srivastavaDaoustComplex a ϑ b phi c ψ d δ 0 = 1` away from poles of
`Complex.Gamma`. -/
@[simp, grind =]
theorem srivastavaDaoustComplex_zero {n A C : ℕ} {B D : Fin n → ℕ}
    {a : Fin A → ℂ} (ha : ∀ j : Fin A, Complex.Gamma (a j) ≠ 0)
    (ϑ : Fin A → Fin n → ℂ)
    {b : (i : Fin n) → Fin (B i) → ℂ} (hb : ∀ i j, Complex.Gamma (b i j) ≠ 0)
    (phi : (i : Fin n) → Fin (B i) → ℂ)
    {c : Fin C → ℂ} (hc : ∀ j : Fin C, Complex.Gamma (c j) ≠ 0)
    (ψ : Fin C → Fin n → ℂ)
    {d : (i : Fin n) → Fin (D i) → ℂ} (hd : ∀ i j, Complex.Gamma (d i j) ≠ 0)
    (δ : (i : Fin n) → Fin (D i) → ℂ) :
    srivastavaDaoustComplex a ϑ b phi c ψ d δ 0 = 1 := by
  rw [srivastavaDaoustComplex_def, tsum_eq_single 0]
  · simp [ha, hb, hc, hd]
  · intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have h0 : ∏ j : Fin n, (0 : ℂ) ^ m j / ((m j)! : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
    simp [h0]

/-- Reduction of the two-variable unit-weight real Srivastava–Daoust coefficient (divided by
`p! * q!`) to Kampé de Fériet's coefficient `Hypergeometric.kampeDeFerietCoeff`. -/
theorem srivastavaDaoustCoeff_two_eq_kampeDeFerietCoeff {A C : ℕ} {B D : Fin 2 → ℕ}
    {a : Fin A → ℝ} (ha : ∀ j (k : ℕ), a j ≠ -(k : ℝ))
    {b : (i : Fin 2) → Fin (B i) → ℝ} (hb : ∀ i j (k : ℕ), b i j ≠ -(k : ℝ))
    {c : Fin C → ℝ} (hc : ∀ j (k : ℕ), c j ≠ -(k : ℝ))
    {d : (i : Fin 2) → Fin (D i) → ℝ} (hd : ∀ i j (k : ℕ), d i j ≠ -(k : ℝ))
    (p q : ℕ) :
    srivastavaDaoustCoeff a (fun _ _ ↦ 1) b (fun _ _ ↦ 1) c (fun _ _ ↦ 1) d (fun _ _ ↦ 1)
        ![p, q] / ((p ! : ℝ) * (q ! : ℝ)) =
      kampeDeFerietCoeff a (b 0) (b 1) c (d 0) (d 1) p q := by
  have ha' : ∀ j : Fin A,
      realPochhammer (a j) (∑ i : Fin 2, ((![p, q] i : ℕ) : ℝ) * 1) =
        (ascPochhammer ℝ (p + q)).eval (a j) := by
    intro j
    have hsum : (∑ i : Fin 2, ((![p, q] i : ℕ) : ℝ) * 1) = ((p + q : ℕ) : ℝ) := by
      simp [Fin.sum_univ_two]
    rw [hsum, realPochhammer_natCast (ha j)]
  have hc' : ∀ j : Fin C,
      realPochhammer (c j) (∑ i : Fin 2, ((![p, q] i : ℕ) : ℝ) * 1) =
        (ascPochhammer ℝ (p + q)).eval (c j) := by
    intro j
    have hsum : (∑ i : Fin 2, ((![p, q] i : ℕ) : ℝ) * 1) = ((p + q : ℕ) : ℝ) := by
      simp [Fin.sum_univ_two]
    rw [hsum, realPochhammer_natCast (hc j)]
  have hb0 : ∀ j : Fin (B 0),
      realPochhammer (b 0 j) (((![p, q] (0 : Fin 2) : ℕ) : ℝ) * 1) =
        (ascPochhammer ℝ p).eval (b 0 j) := by
    intro j
    simp [realPochhammer_natCast (hb 0 j)]
  have hb1 : ∀ j : Fin (B 1),
      realPochhammer (b 1 j) (((![p, q] (1 : Fin 2) : ℕ) : ℝ) * 1) =
        (ascPochhammer ℝ q).eval (b 1 j) := by
    intro j
    simp [realPochhammer_natCast (hb 1 j)]
  have hd0 : ∀ j : Fin (D 0),
      realPochhammer (d 0 j) (((![p, q] (0 : Fin 2) : ℕ) : ℝ) * 1) =
        (ascPochhammer ℝ p).eval (d 0 j) := by
    intro j
    simp [realPochhammer_natCast (hd 0 j)]
  have hd1 : ∀ j : Fin (D 1),
      realPochhammer (d 1 j) (((![p, q] (1 : Fin 2) : ℕ) : ℝ) * 1) =
        (ascPochhammer ℝ q).eval (d 1 j) := by
    intro j
    simp [realPochhammer_natCast (hd 1 j)]
  simp only [srivastavaDaoustCoeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_two, ha', hc',
    hb0, hb1, hd0, hd1, div_div]
  ring

/-- Reduction of the two-variable unit-weight complex Srivastava–Daoust coefficient (divided by
`p! * q!`) to Kampé de Fériet's coefficient `Hypergeometric.kampeDeFerietCoeff`. -/
theorem srivastavaDaoustComplexCoeff_two_eq_kampeDeFerietCoeff {A C : ℕ} {B D : Fin 2 → ℕ}
    {a : Fin A → ℂ} (ha : ∀ j (k : ℕ), a j ≠ -(k : ℂ))
    {b : (i : Fin 2) → Fin (B i) → ℂ} (hb : ∀ i j (k : ℕ), b i j ≠ -(k : ℂ))
    {c : Fin C → ℂ} (hc : ∀ j (k : ℕ), c j ≠ -(k : ℂ))
    {d : (i : Fin 2) → Fin (D i) → ℂ} (hd : ∀ i j (k : ℕ), d i j ≠ -(k : ℂ))
    (p q : ℕ) :
    srivastavaDaoustComplexCoeff a (fun _ _ ↦ 1) b (fun _ _ ↦ 1) c (fun _ _ ↦ 1) d (fun _ _ ↦ 1)
        ![p, q] / ((p ! : ℂ) * (q ! : ℂ)) =
      kampeDeFerietCoeff a (b 0) (b 1) c (d 0) (d 1) p q := by
  have ha' : ∀ j : Fin A,
      complexPochhammer (a j) (∑ i : Fin 2, ((![p, q] i : ℕ) : ℂ) * 1) =
        (ascPochhammer ℂ (p + q)).eval (a j) := by
    intro j
    have hsum : (∑ i : Fin 2, ((![p, q] i : ℕ) : ℂ) * 1) = ((p + q : ℕ) : ℂ) := by
      simp [Fin.sum_univ_two]
    rw [hsum, complexPochhammer_natCast (ha j)]
  have hc' : ∀ j : Fin C,
      complexPochhammer (c j) (∑ i : Fin 2, ((![p, q] i : ℕ) : ℂ) * 1) =
        (ascPochhammer ℂ (p + q)).eval (c j) := by
    intro j
    have hsum : (∑ i : Fin 2, ((![p, q] i : ℕ) : ℂ) * 1) = ((p + q : ℕ) : ℂ) := by
      simp [Fin.sum_univ_two]
    rw [hsum, complexPochhammer_natCast (hc j)]
  have hb0 : ∀ j : Fin (B 0),
      complexPochhammer (b 0 j) (((![p, q] (0 : Fin 2) : ℕ) : ℂ) * 1) =
        (ascPochhammer ℂ p).eval (b 0 j) := by
    intro j
    simp [complexPochhammer_natCast (hb 0 j)]
  have hb1 : ∀ j : Fin (B 1),
      complexPochhammer (b 1 j) (((![p, q] (1 : Fin 2) : ℕ) : ℂ) * 1) =
        (ascPochhammer ℂ q).eval (b 1 j) := by
    intro j
    simp [complexPochhammer_natCast (hb 1 j)]
  have hd0 : ∀ j : Fin (D 0),
      complexPochhammer (d 0 j) (((![p, q] (0 : Fin 2) : ℕ) : ℂ) * 1) =
        (ascPochhammer ℂ p).eval (d 0 j) := by
    intro j
    simp [complexPochhammer_natCast (hd 0 j)]
  have hd1 : ∀ j : Fin (D 1),
      complexPochhammer (d 1 j) (((![p, q] (1 : Fin 2) : ℕ) : ℂ) * 1) =
        (ascPochhammer ℂ q).eval (d 1 j) := by
    intro j
    simp [complexPochhammer_natCast (hd 1 j)]
  simp only [srivastavaDaoustComplexCoeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_two, ha', hc',
    hb0, hb1, hd0, hd1, div_div]
  ring

private def natTripleEquivFinThree : (ℕ × ℕ × ℕ) ≃ (Fin 3 → ℕ) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv t := by rcases t with ⟨m, n, p⟩; simp
  right_inv f := by ext i; fin_cases i <;> rfl

/-- Iterated triple-series expansion of the three-variable real Srivastava–Daoust function
`srivastavaDaoust` when the multi-index series is summable over `Fin 3 → ℕ`. -/
theorem srivastavaDaoust_triple_eq_tsum {A C : ℕ} {B D : Fin 3 → ℕ}
    (a : Fin A → ℝ) (ϑ : Fin A → Fin 3 → ℝ)
    (b : (i : Fin 3) → Fin (B i) → ℝ) (phi : (i : Fin 3) → Fin (B i) → ℝ)
    (c : Fin C → ℝ) (ψ : Fin C → Fin 3 → ℝ)
    (d : (i : Fin 3) → Fin (D i) → ℝ) (δ : (i : Fin 3) → Fin (D i) → ℝ)
    (x : Fin 3 → ℝ)
    (hs : Summable (fun m : Fin 3 → ℕ ↦
      srivastavaDaoustCoeff a ϑ b phi c ψ d δ m *
        ∏ i : Fin 3, x i ^ m i / ((m i)! : ℝ))) :
    srivastavaDaoust a ϑ b phi c ψ d δ x =
      ∑' m : ℕ, ∑' n : ℕ, ∑' p : ℕ,
        srivastavaDaoustCoeff a ϑ b phi c ψ d δ ![m, n, p] *
          (x 0 ^ m / (m ! : ℝ)) * (x 1 ^ n / (n ! : ℝ)) * (x 2 ^ p / (p ! : ℝ)) := by
  let g : (Fin 3 → ℕ) → ℝ := fun m ↦
    srivastavaDaoustCoeff a ϑ b phi c ψ d δ m * ∏ i : Fin 3, x i ^ m i / ((m i)! : ℝ)
  have hs_triple : Summable (fun t : ℕ × (ℕ × ℕ) ↦ g (natTripleEquivFinThree t)) :=
    hs.comp_injective natTripleEquivFinThree.injective
  have htsum_eq : srivastavaDaoust a ϑ b phi c ψ d δ x =
      ∑' t : ℕ × (ℕ × ℕ), g (natTripleEquivFinThree t) := by
    rw [srivastavaDaoust_def]
    exact (Equiv.tsum_eq natTripleEquivFinThree g).symm
  rw [htsum_eq, hs_triple.tsum_prod'
    (fun m ↦ hs_triple.comp_injective (fun _ _ h ↦ Prod.mk.inj h |>.2))]
  refine tsum_congr fun m ↦ ?_
  have hs_pair : Summable (fun np : ℕ × ℕ ↦ g (natTripleEquivFinThree (m, np))) :=
    hs_triple.comp_injective (fun _ _ h ↦ Prod.mk.inj h |>.2)
  rw [hs_pair.tsum_prod'
    (fun n ↦ hs_pair.comp_injective (fun _ _ h ↦ Prod.mk.inj h |>.2))]
  refine tsum_congr fun n ↦ tsum_congr fun p ↦ ?_
  simp only [g, natTripleEquivFinThree, Equiv.coe_fn_mk, Fin.prod_univ_three, mul_assoc]
  rfl

/-- Iterated triple-series expansion of the three-variable complex Srivastava–Daoust function
`srivastavaDaoustComplex` when the multi-index series is summable over `Fin 3 → ℕ`. -/
theorem srivastavaDaoustComplex_triple_eq_tsum {A C : ℕ} {B D : Fin 3 → ℕ}
    (a : Fin A → ℂ) (ϑ : Fin A → Fin 3 → ℂ)
    (b : (i : Fin 3) → Fin (B i) → ℂ) (phi : (i : Fin 3) → Fin (B i) → ℂ)
    (c : Fin C → ℂ) (ψ : Fin C → Fin 3 → ℂ)
    (d : (i : Fin 3) → Fin (D i) → ℂ) (δ : (i : Fin 3) → Fin (D i) → ℂ)
    (z : Fin 3 → ℂ)
    (hs : Summable (fun m : Fin 3 → ℕ ↦
      srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ m *
        ∏ i : Fin 3, z i ^ m i / ((m i)! : ℂ))) :
    srivastavaDaoustComplex a ϑ b phi c ψ d δ z =
      ∑' m : ℕ, ∑' n : ℕ, ∑' p : ℕ,
        srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ ![m, n, p] *
          (z 0 ^ m / (m ! : ℂ)) * (z 1 ^ n / (n ! : ℂ)) * (z 2 ^ p / (p ! : ℂ)) := by
  let g : (Fin 3 → ℕ) → ℂ := fun m ↦
    srivastavaDaoustComplexCoeff a ϑ b phi c ψ d δ m * ∏ i : Fin 3, z i ^ m i / ((m i)! : ℂ)
  have hs_triple : Summable (fun t : ℕ × (ℕ × ℕ) ↦ g (natTripleEquivFinThree t)) :=
    hs.comp_injective natTripleEquivFinThree.injective
  have htsum_eq : srivastavaDaoustComplex a ϑ b phi c ψ d δ z =
      ∑' t : ℕ × (ℕ × ℕ), g (natTripleEquivFinThree t) := by
    rw [srivastavaDaoustComplex_def]
    exact (Equiv.tsum_eq natTripleEquivFinThree g).symm
  rw [htsum_eq, hs_triple.tsum_prod'
    (fun m ↦ hs_triple.comp_injective (fun _ _ h ↦ Prod.mk.inj h |>.2))]
  refine tsum_congr fun m ↦ ?_
  have hs_pair : Summable (fun np : ℕ × ℕ ↦ g (natTripleEquivFinThree (m, np))) :=
    hs_triple.comp_injective (fun _ _ h ↦ Prod.mk.inj h |>.2)
  rw [hs_pair.tsum_prod'
    (fun n ↦ hs_pair.comp_injective (fun _ _ h ↦ Prod.mk.inj h |>.2))]
  refine tsum_congr fun n ↦ tsum_congr fun p ↦ ?_
  simp only [g, natTripleEquivFinThree, Equiv.coe_fn_mk, Fin.prod_univ_three, mul_assoc]
  rfl

end SrivastavaDaoust

end Hypergeometric
