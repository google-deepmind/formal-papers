module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Kampé de Fériet and Appell $F_4$ Bivariate Hypergeometric Series

This module develops the formal and complex-analytic theory of Kampé de Fériet bivariate
hypergeometric series and Appell's fourth hypergeometric function $F_4$:

1. **Kampé de Fériet bivariate hypergeometric series**: multi-index rising-Pochhammer coefficients
   `Hypergeometric.kampeDeFerietCoeff` over any field `K`, formal bivariate power series
   `Hypergeometric.kampeDeFerietSeries` in `MvPowerSeries (Fin 2) K`, complex bivariate series
   `Hypergeometric.kampeDeFeriet`, origin values, and termination / polynomial reduction under
   nonpositive integer upper parameters (`b i₀ = -M`, `c j₀ = -N`, or `a k₀ = -L`).
2. **Classical Appell $F_4$ function**: coefficients `Hypergeometric.appellF4Coeff`, formal series
   `Hypergeometric.appellF4Series`, complex function `Hypergeometric.appellF4`, upper-parameter
   symmetry (`a ↔ b`), swap symmetry (`(c₁, x) ↔ (c₂, y)`), identification with
   `kampeDeFeriet ![a, b] ![] ![] ![] ![c₁] ![c₂] x y`, coordinate-axis reductions to Gauss's
   `₂F₁`, Horn's absolute convergence theorem on `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`
   (`summable_norm_appellF4`, `summable_appellF4`, and `Re`-based non-pole variants), and concrete
   convergence and terminating polynomial witnesses.

## Main declarations

* `Hypergeometric.kampeDeFerietCoeff`, `Hypergeometric.kampeDeFerietSeries`,
  `Hypergeometric.kampeDeFeriet`, `Hypergeometric.kampeDeFerietCoeff_eq_zero_of_b_neg_natCast`,
  `Hypergeometric.kampeDeFerietCoeff_eq_zero_of_c_neg_natCast`,
  `Hypergeometric.kampeDeFerietCoeff_eq_zero_of_a_neg_natCast`,
  `Hypergeometric.summable_kampeDeFeriet_of_support`,
  `Hypergeometric.kampeDeFeriet_eq_sum_of_support`,
  `Hypergeometric.summable_kampeDeFeriet_of_b_c_neg_natCast`,
  `Hypergeometric.kampeDeFeriet_eq_sum_of_b_c_neg_natCast`,
  `Hypergeometric.summable_kampeDeFeriet_of_a_neg_natCast`,
  `Hypergeometric.kampeDeFeriet_eq_sum_of_a_neg_natCast`.
* `Hypergeometric.appellF4Coeff`, `Hypergeometric.appellF4Series`, `Hypergeometric.appellF4`,
  `Hypergeometric.appellF4_eq_kampeDeFeriet`,
  `Hypergeometric.appellF4_zero_right_eq_ordinaryHypergeometric`,
  `Hypergeometric.appellF4_zero_left_eq_ordinaryHypergeometric`, `Hypergeometric.appellF4_swap`.
* `Hypergeometric.summable_norm_appellF4`, `Hypergeometric.summable_appellF4`,
  `Hypergeometric.summable_norm_appellF4_of_re_ne_neg_nat`,
  `Hypergeometric.summable_appellF4_of_re_ne_neg_nat`, `Hypergeometric.hasSum_appellF4`,
  `Hypergeometric.appellF4_eq_tsum_prod`.
* `Hypergeometric.summable_appellF4_witness`, `Hypergeometric.appellF4_neg_natCast_eq_sum`,
  `Hypergeometric.appellF4_neg_one_left`, `Hypergeometric.appellF4_neg_one_witness`.

## References

* Ravi Dwivedi, Vivek Sahai, *On the discrete analogues of Appell function $F_4$*,
  arXiv:2402.18931 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Kampé de Fériet Bivariate Hypergeometric Series -/

section KampeDeFeriet

/-- Multi-index `(p, q)` coefficient of the Kampé de Fériet bivariate hypergeometric series over a
field `K`. -/
def kampeDeFerietCoeff {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) (p q : ℕ) : K :=
  ((∏ i : Fin l, (ascPochhammer K (p + q)).eval (a i)) *
      (∏ i : Fin m, (ascPochhammer K p).eval (b i)) *
      (∏ i : Fin n, (ascPochhammer K q).eval (c i))) /
    ((∏ i : Fin l', (ascPochhammer K (p + q)).eval (d i)) *
      (∏ i : Fin m', (ascPochhammer K p).eval (e i)) *
      (∏ i : Fin n', (ascPochhammer K q).eval (f i)) * ((p ! : K) * (q ! : K)))

/-- Definitional expansion of `Hypergeometric.kampeDeFerietCoeff`. -/
theorem kampeDeFerietCoeff_def {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) (p q : ℕ) :
    kampeDeFerietCoeff a b c d e f p q =
      ((∏ i : Fin l, (ascPochhammer K (p + q)).eval (a i)) *
          (∏ i : Fin m, (ascPochhammer K p).eval (b i)) *
          (∏ i : Fin n, (ascPochhammer K q).eval (c i))) /
        ((∏ i : Fin l', (ascPochhammer K (p + q)).eval (d i)) *
          (∏ i : Fin m', (ascPochhammer K p).eval (e i)) *
          (∏ i : Fin n', (ascPochhammer K q).eval (f i)) * ((p ! : K) * (q ! : K))) :=
  rfl

/-- Constant-term normalization `kampeDeFerietCoeff a b c d e f 0 0 = 1`. -/
@[simp, grind =]
theorem kampeDeFerietCoeff_zero_zero {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) :
    kampeDeFerietCoeff a b c d e f 0 0 = 1 := by
  simp [kampeDeFerietCoeff_def]

/-- Formal bivariate power series in `MvPowerSeries (Fin 2) K` associated with
`Hypergeometric.kampeDeFerietCoeff`. -/
def kampeDeFerietSeries {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) : MvPowerSeries (Fin 2) K :=
  fun nu ↦ kampeDeFerietCoeff a b c d e f (nu 0) (nu 1)

/-- Definitional expansion of `Hypergeometric.kampeDeFerietSeries`. -/
theorem kampeDeFerietSeries_def {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) :
    kampeDeFerietSeries a b c d e f =
      fun nu ↦ kampeDeFerietCoeff a b c d e f (nu 0) (nu 1) :=
  rfl

/-- Coefficient extraction for `Hypergeometric.kampeDeFerietSeries`. -/
@[simp, grind =]
theorem coeff_kampeDeFerietSeries {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (kampeDeFerietSeries a b c d e f) =
      kampeDeFerietCoeff a b c d e f (nu 0) (nu 1) :=
  rfl

/-- Constant coefficient of `Hypergeometric.kampeDeFerietSeries` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_kampeDeFerietSeries {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K) :
    MvPowerSeries.constantCoeff (kampeDeFerietSeries a b c d e f) = 1 := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Complex Kampé de Fériet bivariate hypergeometric series
`∑' pq : ℕ × ℕ, kampeDeFerietCoeff a b c d e f pq.1 pq.2 * x ^ pq.1 * y ^ pq.2`. -/
def kampeDeFeriet {l m n l' m' n' : ℕ}
    (a : Fin l → ℂ) (b : Fin m → ℂ) (c : Fin n → ℂ)
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ) (x y : ℂ) : ℂ :=
  ∑' pq : ℕ × ℕ, kampeDeFerietCoeff a b c d e f pq.1 pq.2 * x ^ pq.1 * y ^ pq.2

/-- Definitional expansion of `Hypergeometric.kampeDeFeriet`. -/
theorem kampeDeFeriet_def {l m n l' m' n' : ℕ}
    (a : Fin l → ℂ) (b : Fin m → ℂ) (c : Fin n → ℂ)
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ) (x y : ℂ) :
    kampeDeFeriet a b c d e f x y =
      ∑' pq : ℕ × ℕ, kampeDeFerietCoeff a b c d e f pq.1 pq.2 * x ^ pq.1 * y ^ pq.2 :=
  rfl

/-- Origin evaluation `kampeDeFeriet a b c d e f 0 0 = 1`. -/
@[simp, grind =]
theorem kampeDeFeriet_zero_zero {l m n l' m' n' : ℕ}
    (a : Fin l → ℂ) (b : Fin m → ℂ) (c : Fin n → ℂ)
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ) :
    kampeDeFeriet a b c d e f 0 0 = 1 := by
  rw [kampeDeFeriet_def, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨p, q⟩ hpq
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun hq ↦ hpq (Prod.ext hp hq)
      simp [zero_pow hq]
    · simp [zero_pow hp]

/-- If `b i₀ = -(M : K)`, then `kampeDeFerietCoeff a b c d e f p q = 0` for all `M < p`. -/
theorem kampeDeFerietCoeff_eq_zero_of_b_neg_natCast {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) {b : Fin m → K} (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K)
    {i₀ : Fin m} {M p q : ℕ} (hb : b i₀ = -(M : K)) (hp : M < p) :
    kampeDeFerietCoeff a b c d e f p q = 0 := by
  have hzero : ∏ i : Fin m, (ascPochhammer K p).eval (b i) = 0 :=
    prod_eq_zero (mem_univ i₀) (hb ▸ ascPochhammer_eval_neg_natCast_of_lt hp)
  simp [kampeDeFerietCoeff_def, hzero]

/-- If `c j₀ = -(N : K)`, then `kampeDeFerietCoeff a b c d e f p q = 0` for all `N < q`. -/
theorem kampeDeFerietCoeff_eq_zero_of_c_neg_natCast {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    (a : Fin l → K) (b : Fin m → K) {c : Fin n → K}
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K)
    {j₀ : Fin n} {N p q : ℕ} (hc : c j₀ = -(N : K)) (hq : N < q) :
    kampeDeFerietCoeff a b c d e f p q = 0 := by
  have hzero : ∏ j : Fin n, (ascPochhammer K q).eval (c j) = 0 :=
    prod_eq_zero (mem_univ j₀) (hc ▸ ascPochhammer_eval_neg_natCast_of_lt hq)
  simp [kampeDeFerietCoeff_def, hzero]

/-- If `a k₀ = -(L : K)`, then `kampeDeFerietCoeff a b c d e f p q = 0` for all `L < p + q`. -/
theorem kampeDeFerietCoeff_eq_zero_of_a_neg_natCast {K : Type*} [Field K] {l m n l' m' n' : ℕ}
    {a : Fin l → K} (b : Fin m → K) (c : Fin n → K)
    (d : Fin l' → K) (e : Fin m' → K) (f : Fin n' → K)
    {k₀ : Fin l} {L p q : ℕ} (ha : a k₀ = -(L : K)) (hpq : L < p + q) :
    kampeDeFerietCoeff a b c d e f p q = 0 := by
  have hzero : ∏ k : Fin l, (ascPochhammer K (p + q)).eval (a k) = 0 :=
    prod_eq_zero (mem_univ k₀) (ha ▸ ascPochhammer_eval_neg_natCast_of_lt hpq)
  simp [kampeDeFerietCoeff_def, hzero]

/-- If `kampeDeFerietCoeff a b c d e f p q = 0` whenever `M ≤ p ∨ N ≤ q`, then the complex Kampé de
Fériet series is summable for all `x, y : ℂ`. -/
theorem summable_kampeDeFeriet_of_support {l m n l' m' n' : ℕ}
    {a : Fin l → ℂ} {b : Fin m → ℂ} {c : Fin n → ℂ}
    {d : Fin l' → ℂ} {e : Fin m' → ℂ} {f : Fin n' → ℂ}
    {M N : ℕ} (hsupp : ∀ p q, M ≤ p ∨ N ≤ q → kampeDeFerietCoeff a b c d e f p q = 0)
    (x y : ℂ) :
    Summable (fun pq : ℕ × ℕ ↦
      kampeDeFerietCoeff a b c d e f pq.1 pq.2 * x ^ pq.1 * y ^ pq.2) := by
  refine summable_of_ne_finset_zero (s := range M ×ˢ range N) fun pq hpq ↦ ?_
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hpq
  simp [hsupp pq.1 pq.2 hpq]

/-- If `kampeDeFerietCoeff a b c d e f p q = 0` whenever `M ≤ p ∨ N ≤ q`, then `kampeDeFeriet`
collapses to a finite rectangular polynomial sum over `range M × range N` for all `x, y : ℂ`. -/
theorem kampeDeFeriet_eq_sum_of_support {l m n l' m' n' : ℕ}
    {a : Fin l → ℂ} {b : Fin m → ℂ} {c : Fin n → ℂ}
    {d : Fin l' → ℂ} {e : Fin m' → ℂ} {f : Fin n' → ℂ}
    {M N : ℕ} (hsupp : ∀ p q, M ≤ p ∨ N ≤ q → kampeDeFerietCoeff a b c d e f p q = 0)
    (x y : ℂ) :
    kampeDeFeriet a b c d e f x y =
      ∑ p ∈ range M, ∑ q ∈ range N,
        kampeDeFerietCoeff a b c d e f p q * x ^ p * y ^ q := by
  rw [kampeDeFeriet_def, tsum_eq_sum (s := range M ×ˢ range N), sum_product]
  intro pq hpq
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hpq
  simp [hsupp pq.1 pq.2 hpq]

/-- If `b i₀ = -(M : ℂ)` and `c j₀ = -(N : ℂ)`, then `kampeDeFeriet` is summable for all
`x, y : ℂ`. -/
theorem summable_kampeDeFeriet_of_b_c_neg_natCast {l m n l' m' n' : ℕ}
    (a : Fin l → ℂ) {b : Fin m → ℂ} {c : Fin n → ℂ}
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ)
    {i₀ : Fin m} {j₀ : Fin n} {M N : ℕ}
    (hb : b i₀ = -(M : ℂ)) (hc : c j₀ = -(N : ℂ)) (x y : ℂ) :
    Summable (fun pq : ℕ × ℕ ↦
      kampeDeFerietCoeff a b c d e f pq.1 pq.2 * x ^ pq.1 * y ^ pq.2) :=
  summable_kampeDeFeriet_of_support (M := M + 1) (N := N + 1) (fun _ _ h ↦ h.elim
    (fun hp ↦ kampeDeFerietCoeff_eq_zero_of_b_neg_natCast a c d e f hb (Nat.lt_of_succ_le hp))
    (fun hq ↦ kampeDeFerietCoeff_eq_zero_of_c_neg_natCast a b d e f hc (Nat.lt_of_succ_le hq)))
    x y

/-- If `b i₀ = -(M : ℂ)` and `c j₀ = -(N : ℂ)`, then `kampeDeFeriet` equals its finite polynomial
sum over `range (M + 1) × range (N + 1)` for all `x, y : ℂ`. -/
theorem kampeDeFeriet_eq_sum_of_b_c_neg_natCast {l m n l' m' n' : ℕ}
    (a : Fin l → ℂ) {b : Fin m → ℂ} {c : Fin n → ℂ}
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ)
    {i₀ : Fin m} {j₀ : Fin n} {M N : ℕ}
    (hb : b i₀ = -(M : ℂ)) (hc : c j₀ = -(N : ℂ)) (x y : ℂ) :
    kampeDeFeriet a b c d e f x y =
      ∑ p ∈ range (M + 1), ∑ q ∈ range (N + 1),
        kampeDeFerietCoeff a b c d e f p q * x ^ p * y ^ q :=
  kampeDeFeriet_eq_sum_of_support (M := M + 1) (N := N + 1) (fun _ _ h ↦ h.elim
    (fun hp ↦ kampeDeFerietCoeff_eq_zero_of_b_neg_natCast a c d e f hb (Nat.lt_of_succ_le hp))
    (fun hq ↦ kampeDeFerietCoeff_eq_zero_of_c_neg_natCast a b d e f hc (Nat.lt_of_succ_le hq)))
    x y

/-- If `a k₀ = -(L : ℂ)`, then `kampeDeFeriet` is summable for all `x, y : ℂ`. -/
theorem summable_kampeDeFeriet_of_a_neg_natCast {l m n l' m' n' : ℕ}
    {a : Fin l → ℂ} (b : Fin m → ℂ) (c : Fin n → ℂ)
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ)
    {k₀ : Fin l} {L : ℕ} (ha : a k₀ = -(L : ℂ)) (x y : ℂ) :
    Summable (fun pq : ℕ × ℕ ↦
      kampeDeFerietCoeff a b c d e f pq.1 pq.2 * x ^ pq.1 * y ^ pq.2) :=
  summable_kampeDeFeriet_of_support (M := L + 1) (N := L + 1) (fun _ _ h ↦
    kampeDeFerietCoeff_eq_zero_of_a_neg_natCast b c d e f ha (by omega)) x y

/-- If `a k₀ = -(L : ℂ)`, then `kampeDeFeriet` equals its finite polynomial sum over
`range (L + 1) × range (L + 1)` for all `x, y : ℂ`. -/
theorem kampeDeFeriet_eq_sum_of_a_neg_natCast {l m n l' m' n' : ℕ}
    {a : Fin l → ℂ} (b : Fin m → ℂ) (c : Fin n → ℂ)
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ)
    {k₀ : Fin l} {L : ℕ} (ha : a k₀ = -(L : ℂ)) (x y : ℂ) :
    kampeDeFeriet a b c d e f x y =
      ∑ p ∈ range (L + 1), ∑ q ∈ range (L + 1),
        kampeDeFerietCoeff a b c d e f p q * x ^ p * y ^ q :=
  kampeDeFeriet_eq_sum_of_support (M := L + 1) (N := L + 1) (fun _ _ h ↦
    kampeDeFerietCoeff_eq_zero_of_a_neg_natCast b c d e f ha (by omega)) x y

/-- If `a k₀ = -(L : ℂ)`, then `kampeDeFeriet` collapses to the total-degree `≤ L` triangular
polynomial sum for all `x, y : ℂ`. -/
theorem kampeDeFeriet_eq_sum_triangle_of_a_neg_natCast {l m n l' m' n' : ℕ}
    {a : Fin l → ℂ} (b : Fin m → ℂ) (c : Fin n → ℂ)
    (d : Fin l' → ℂ) (e : Fin m' → ℂ) (f : Fin n' → ℂ)
    {k₀ : Fin l} {L : ℕ} (ha : a k₀ = -(L : ℂ)) (x y : ℂ) :
    kampeDeFeriet a b c d e f x y =
      ∑ p ∈ range (L + 1), ∑ q ∈ range (L + 1 - p),
        kampeDeFerietCoeff a b c d e f p q * x ^ p * y ^ q := by
  rw [kampeDeFeriet_eq_sum_of_a_neg_natCast b c d e f ha x y]
  refine sum_congr rfl fun p _ ↦
    (sum_subset (range_mono (Nat.sub_le (L + 1) p)) fun q _ hq ↦ ?_).symm
  rw [mem_range, not_lt] at hq
  have h0 : kampeDeFerietCoeff a b c d e f p q = 0 :=
    kampeDeFerietCoeff_eq_zero_of_a_neg_natCast b c d e f ha (by omega)
  simp [h0]

end KampeDeFeriet

/-! ### 2. Classical Appell $F_4$ Function -/

section AppellF4

/-- Coefficient `(a)_{m+n} (b)_{m+n} / ((c₁)_m (c₂)_n m! n!)` of Appell's fourth bivariate
hypergeometric series `F₄` over a field `K`. -/
def appellF4Coeff {K : Type*} [Field K] (a b c₁ c₂ : K) (m n : ℕ) : K :=
  ((ascPochhammer K (m + n)).eval a * (ascPochhammer K (m + n)).eval b) /
    ((ascPochhammer K m).eval c₁ * (ascPochhammer K n).eval c₂ * ((m ! : K) * (n ! : K)))

/-- Definitional expansion of `Hypergeometric.appellF4Coeff`. -/
theorem appellF4Coeff_def {K : Type*} [Field K] (a b c₁ c₂ : K) (m n : ℕ) :
    appellF4Coeff a b c₁ c₂ m n =
      ((ascPochhammer K (m + n)).eval a * (ascPochhammer K (m + n)).eval b) /
        ((ascPochhammer K m).eval c₁ * (ascPochhammer K n).eval c₂ * ((m ! : K) * (n ! : K))) :=
  rfl

/-- Constant-term normalization `appellF4Coeff a b c₁ c₂ 0 0 = 1`. -/
@[simp, grind =]
theorem appellF4Coeff_zero_zero {K : Type*} [Field K] (a b c₁ c₂ : K) :
    appellF4Coeff a b c₁ c₂ 0 0 = 1 := by
  simp [appellF4Coeff_def]

/-- Upper-parameter symmetry `appellF4Coeff a b c₁ c₂ m n = appellF4Coeff b a c₁ c₂ m n`. -/
theorem appellF4Coeff_symm {K : Type*} [Field K] (a b c₁ c₂ : K) (m n : ℕ) :
    appellF4Coeff a b c₁ c₂ m n = appellF4Coeff b a c₁ c₂ m n := by
  simp only [appellF4Coeff_def, mul_comm ((ascPochhammer K (m + n)).eval a)]

/-- Identification of `appellF4Coeff` with the Kampé de Fériet coefficient
`kampeDeFerietCoeff ![a, b] ![] ![] ![] ![c₁] ![c₂]`. -/
theorem appellF4Coeff_eq_kampeDeFerietCoeff {K : Type*} [Field K] (a b c₁ c₂ : K) (m n : ℕ) :
    appellF4Coeff a b c₁ c₂ m n =
      kampeDeFerietCoeff ![a, b] ![] ![] ![] ![c₁] ![c₂] m n := by
  simp [appellF4Coeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_two]

/-- Formal bivariate power series in `MvPowerSeries (Fin 2) K` for Appell's `F₄`. -/
def appellF4Series {K : Type*} [Field K] (a b c₁ c₂ : K) : MvPowerSeries (Fin 2) K :=
  fun nu ↦ appellF4Coeff a b c₁ c₂ (nu 0) (nu 1)

/-- Definitional expansion of `Hypergeometric.appellF4Series`. -/
theorem appellF4Series_def {K : Type*} [Field K] (a b c₁ c₂ : K) :
    appellF4Series a b c₁ c₂ = fun nu ↦ appellF4Coeff a b c₁ c₂ (nu 0) (nu 1) :=
  rfl

/-- Coefficient extraction for `Hypergeometric.appellF4Series`. -/
@[simp, grind =]
theorem coeff_appellF4Series {K : Type*} [Field K] (a b c₁ c₂ : K) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (appellF4Series a b c₁ c₂) = appellF4Coeff a b c₁ c₂ (nu 0) (nu 1) :=
  rfl

/-- Upper-parameter symmetry `appellF4Series a b c₁ c₂ = appellF4Series b a c₁ c₂`. -/
theorem appellF4Series_symm {K : Type*} [Field K] (a b c₁ c₂ : K) :
    appellF4Series a b c₁ c₂ = appellF4Series b a c₁ c₂ := by
  ext nu
  exact appellF4Coeff_symm a b c₁ c₂ (nu 0) (nu 1)

/-- Identification of `appellF4Series` with `kampeDeFerietSeries ![a, b] ![] ![] ![] ![c₁] ![c₂]`.
-/
theorem appellF4Series_eq_kampeDeFerietSeries {K : Type*} [Field K] (a b c₁ c₂ : K) :
    appellF4Series a b c₁ c₂ = kampeDeFerietSeries ![a, b] ![] ![] ![] ![c₁] ![c₂] := by
  ext nu
  exact appellF4Coeff_eq_kampeDeFerietCoeff a b c₁ c₂ (nu 0) (nu 1)

/-- Complex Appell fourth bivariate hypergeometric function
`F₄(a, b; c₁, c₂; x, y) = ∑' mn : ℕ × ℕ, appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2`.
-/
def appellF4 (a b c₁ c₂ x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

/-- Definitional expansion of `Hypergeometric.appellF4`. -/
theorem appellF4_def (a b c₁ c₂ x y : ℂ) :
    appellF4 a b c₁ c₂ x y =
      ∑' mn : ℕ × ℕ, appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 :=
  rfl

/-- Upper-parameter symmetry `appellF4 a b c₁ c₂ x y = appellF4 b a c₁ c₂ x y`. -/
theorem appellF4_symm (a b c₁ c₂ x y : ℂ) :
    appellF4 a b c₁ c₂ x y = appellF4 b a c₁ c₂ x y := by
  simp only [appellF4_def, appellF4Coeff_symm a b c₁ c₂]

/-- Identification of `appellF4` with `kampeDeFeriet ![a, b] ![] ![] ![] ![c₁] ![c₂] x y`. -/
theorem appellF4_eq_kampeDeFeriet (a b c₁ c₂ x y : ℂ) :
    appellF4 a b c₁ c₂ x y = kampeDeFeriet ![a, b] ![] ![] ![] ![c₁] ![c₂] x y := by
  simp only [appellF4_def, kampeDeFeriet_def, appellF4Coeff_eq_kampeDeFerietCoeff]

/-- Origin evaluation `appellF4 a b c₁ c₂ 0 0 = 1`. -/
@[simp, grind =]
theorem appellF4_zero_zero (a b c₁ c₂ : ℂ) : appellF4 a b c₁ c₂ 0 0 = 1 := by
  rw [appellF4_eq_kampeDeFeriet, kampeDeFeriet_zero_zero]

/-- Coordinate-axis symmetry `appellF4 a b c₁ c₂ x y = appellF4 a b c₂ c₁ y x`. -/
theorem appellF4_swap (a b c₁ c₂ x y : ℂ) :
    appellF4 a b c₁ c₂ x y = appellF4 a b c₂ c₁ y x := by
  rw [appellF4_def, appellF4_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, appellF4Coeff_def, add_comm n m]
  ring

/-- Reduction of `appellF4` along the `y = 0` axis to Gauss's ordinary hypergeometric function
`ordinaryHypergeometric a b c₁ x`. -/
theorem appellF4_zero_right_eq_ordinaryHypergeometric (a b c₁ c₂ x : ℂ) :
    appellF4 a b c₁ c₂ x 0 = ordinaryHypergeometric a b c₁ x := by
  rw [appellF4_def, ordinaryHypergeometric_eq_tsum]
  have htsum :
      ∑' mn : ℕ × ℕ, appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * (0 : ℂ) ^ mn.2 =
        ∑' m : ℕ, appellF4Coeff a b c₁ c₂ m 0 * x ^ m * (0 : ℂ) ^ 0 := by
    refine (Function.Injective.tsum_eq (g := fun m : ℕ ↦ (m, 0))
      (fun _ _ h ↦ (Prod.mk.inj h).1) ?_).symm
    rintro ⟨m, n⟩ hmn
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨m, rfl⟩
    · exact False.elim (hmn (by simp [zero_pow hn]))
  rw [htsum]
  refine tsum_congr fun m ↦ ?_
  simp only [appellF4Coeff_def, smul_eq_mul, add_zero, ascPochhammer_zero, eval_one,
    Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Reduction of `appellF4` along the `x = 0` axis to Gauss's ordinary hypergeometric function
`ordinaryHypergeometric a b c₂ y`. -/
theorem appellF4_zero_left_eq_ordinaryHypergeometric (a b c₁ c₂ y : ℂ) :
    appellF4 a b c₁ c₂ 0 y = ordinaryHypergeometric a b c₂ y := by
  rw [appellF4_swap, appellF4_zero_right_eq_ordinaryHypergeometric]

end AppellF4

/-! ### 3. Horn's Absolute Convergence Theorem for Appell's $F_4$ -/

section Convergence

private lemma exists_le_mul_pow_of_step {f : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ n, 0 ≤ f n) (K : ℕ) (hstep : ∀ N, K ≤ N → f (N + 1) ≤ r * f N) :
    ∃ C > 0, ∀ N : ℕ, f N ≤ C * r ^ N := by
  let C : ℝ := 1 + ∑ k ∈ range (K + 1), f k
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), f k := sum_nonneg fun k _ ↦ hf k
  refine ⟨C, by dsimp [C]; linarith, fun N ↦ ?_⟩
  induction N with
  | zero =>
    have hle : f 0 ≤ ∑ k ∈ range (K + 1), f k :=
      single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.zero_lt_succ K))
    dsimp [C]; linarith [pow_zero r]
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · have hle : f (N + 1) ≤ ∑ k ∈ range (K + 1), f k :=
        single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.lt_succ_of_le hNK))
      have hpow : (1 : ℝ) ≤ r ^ (N + 1) := one_le_pow₀ hr
      dsimp [C]; nlinarith
    · calc f (N + 1) ≤ r * f N := hstep N (by omega)
        _ ≤ r * (C * r ^ N) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * r ^ (N + 1) := by rw [pow_succ]; ring

private lemma exists_norm_ascPochhammer_div_factorial_le (u : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, ‖(ascPochhammer ℂ N).eval u‖ / (N ! : ℝ) ≤ C * (1 + η) ^ N := by
  let r : ℕ → ℝ := fun N ↦ ‖(ascPochhammer ℂ N).eval u‖ / (N ! : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt (‖u‖ / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) K fun N hKN ↦ ?_
  have hfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrec : r (N + 1) = r N * (‖u + (N : ℂ)‖ / ((N : ℝ) + 1)) := by
    dsimp only [r]
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hfac_pos.ne', hN1_pos.ne']
  have hKN1 : (K : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ N + 1)
  have huN : ‖u‖ ≤ η * ((N : ℝ) + 1) :=
    ((div_lt_iff₀ hη).mp hK).le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN1 hη.le)
  have hstep : ‖u + (N : ℂ)‖ / ((N : ℝ) + 1) ≤ 1 + η := by
    rw [div_le_iff₀ hN1_pos]
    calc ‖u + (N : ℂ)‖ ≤ ‖u‖ + ‖(N : ℂ)‖ := norm_add_le u (N : ℂ)
      _ = ‖u‖ + (N : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ η * ((N : ℝ) + 1) + ((N : ℝ) + 1) := by linarith
      _ = (1 + η) * ((N : ℝ) + 1) := by ring
  change r (N + 1) ≤ (1 + η) * r N
  rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep
    (div_nonneg (norm_nonneg ((ascPochhammer ℂ N).eval u)) (Nat.cast_nonneg N !))

private lemma ascPochhammer_eval_ne_zero_of_add_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (N : ℕ) : (ascPochhammer ℂ N).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma exists_factorial_div_norm_ascPochhammer_le {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, (N ! : ℝ) / ‖(ascPochhammer ℂ N).eval c‖ ≤ C * (1 + η) ^ N := by
  let s : ℕ → ℝ := fun N ↦ (N ! : ℝ) / ‖(ascPochhammer ℂ N).eval c‖
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 + (1 + η) * ‖c‖) / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) K fun N hKN ↦ ?_
  have hpoch_ne : ‖(ascPochhammer ℂ N).eval c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc N)
  have hcn_pos : 0 < ‖c + (N : ℂ)‖ := norm_pos_iff.mpr (hc N)
  have hrec : s (N + 1) = s N * (((N : ℝ) + 1) / ‖c + (N : ℂ)‖) := by
    dsimp only [s]
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hpoch_ne, hcn_pos.ne']
  have hKN' : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hKN
  have hN_mul : 1 + (1 + η) * ‖c‖ < η * (N : ℝ) := ((div_lt_iff₀ hη).mp hK).trans_le
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN' hη.le)
  have hrev : (N : ℝ) - ‖c‖ ≤ ‖c + (N : ℂ)‖ := by
    have htri : (N : ℝ) ≤ ‖c + (N : ℂ)‖ + ‖c‖ := by
      calc (N : ℝ) = ‖(N : ℂ)‖ := (Complex.norm_natCast N).symm
        _ = ‖(c + (N : ℂ)) + (-c)‖ := by ring_nf
        _ ≤ ‖c + (N : ℂ)‖ + ‖-c‖ := norm_add_le _ _
        _ = ‖c + (N : ℂ)‖ + ‖c‖ := by rw [norm_neg]
    linarith
  have hstep : ((N : ℝ) + 1) / ‖c + (N : ℂ)‖ ≤ 1 + η := by
    rw [div_le_iff₀ hcn_pos]
    have hlin : (N : ℝ) + 1 ≤ (1 + η) * ((N : ℝ) - ‖c‖) := by
      rw [show (1 + η) * ((N : ℝ) - ‖c‖) = (N : ℝ) + η * (N : ℝ) - (1 + η) * ‖c‖ by ring]
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_left hrev (by positivity))
  change s (N + 1) ≤ (1 + η) * s N
  rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep
    (div_nonneg (Nat.cast_nonneg N !) (norm_nonneg ((ascPochhammer ℂ N).eval c)))

private lemma choose_sq_mul_pow_le {x y : ℂ} (m n : ℕ) :
    ((m + n).choose m : ℝ) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n ≤
      (Real.sqrt ‖x‖ + Real.sqrt ‖y‖) ^ (2 * (m + n)) := by
  let r₁ : ℝ := Real.sqrt ‖x‖
  let r₂ : ℝ := Real.sqrt ‖y‖
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hsingle : r₁ ^ m * r₂ ^ n * ((m + n).choose m : ℝ) ≤ (r₁ + r₂) ^ (m + n) := by
    rw [add_pow r₁ r₂ (m + n)]
    have hle := single_le_sum (f := fun k ↦ r₁ ^ k * r₂ ^ (m + n - k) * ((m + n).choose k : ℝ))
      (fun k _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m n)))
    simpa only [Nat.add_sub_cancel_left] using hle
  have hsq : (r₁ ^ m * r₂ ^ n * ((m + n).choose m : ℝ)) ^ 2 ≤ ((r₁ + r₂) ^ (m + n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsingle 2
  have hlhs : (r₁ ^ m * r₂ ^ n * ((m + n).choose m : ℝ)) ^ 2 =
      ((m + n).choose m : ℝ) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n := by
    have hx : (r₁ ^ m) ^ 2 = ‖x‖ ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (norm_nonneg x)]
    have hy : (r₂ ^ n) ^ 2 = ‖y‖ ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (norm_nonneg y)]
    calc (r₁ ^ m * r₂ ^ n * ((m + n).choose m : ℝ)) ^ 2
        = ((m + n).choose m : ℝ) ^ 2 * (r₁ ^ m) ^ 2 * (r₂ ^ n) ^ 2 := by ring
      _ = ((m + n).choose m : ℝ) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n := by rw [hx, hy]
  rw [hlhs, ← pow_mul, mul_comm (m + n) 2] at hsq
  exact hsq

private lemma add_natCast_ne_zero_of_re_ne_neg_nat {c : ℂ}
    (hc : ∀ n : ℕ, c.re ≠ -(n : ℝ)) (n : ℕ) : c + (n : ℂ) ≠ 0 := by
  intro h
  have hre : c.re + (n : ℝ) = 0 := by
    simpa only [Complex.add_re, Complex.natCast_re, Complex.zero_re] using congrArg Complex.re h
  exact hc n (by linarith)

/-- **Horn's absolute convergence theorem for Appell's `F₄`** (norm summability): for all
`a b c₁ c₂ : ℂ` with `c₁ + n ≠ 0` and `c₂ + n ≠ 0` (`∀ n : ℕ`) and all `x y : ℂ` inside Horn's
domain `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`, the bivariate series of norms of terms of
`appellF4 a b c₁ c₂ x y` is summable over `ℕ × ℕ`. -/
theorem summable_norm_appellF4 (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + n ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + n ≠ 0)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦ ‖appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2‖) := by
  let s : ℝ := Real.sqrt ‖x‖ + Real.sqrt ‖y‖
  have hs0 : 0 ≤ s := by positivity
  let η : ℝ := (1 - s) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have h1s : (1 + η) ^ 2 * s < 1 := by
    have h1 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
    have h2 : (1 + 3 * η) * s = 1 - (1 - s) * (1 - 3 / 4 * s) := by dsimp [η]; ring
    have h3 : 0 < (1 - s) * (1 - 3 / 4 * s) := mul_pos (by linarith) (by linarith)
    have h4 : (1 + η) ^ 2 * s ≤ (1 + 3 * η) * s := mul_le_mul_of_nonneg_right h1 hs0
    linarith
  let q : ℝ := (1 + η) ^ 4 * s ^ 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hq_eq : q = ((1 + η) ^ 2 * s) ^ 2 := by dsimp [q]; ring
    rw [hq_eq, sq]
    exact (mul_le_mul_of_nonneg_left h1s.le (by positivity)).trans_lt (by linarith)
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_ascPochhammer_div_factorial_le a hη
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_ascPochhammer_div_factorial_le b hη
  obtain ⟨C₃, _, hC₃⟩ := exists_factorial_div_norm_ascPochhammer_le hc₁ hη
  obtain ⟨C₄, _, hC₄⟩ := exists_factorial_div_norm_ascPochhammer_le hc₂ hη
  have hgeom : Summable (fun mn : ℕ × ℕ ↦ (C₁ * C₂ * C₃ * C₄) * (q ^ mn.1 * q ^ mn.2)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_of_nonneg
      (summable_geometric_of_lt_one hq0 hq1)
      (fun _ ↦ pow_nonneg hq0 _) (fun _ ↦ pow_nonneg hq0 _)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hmn_ne : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
  have hpc₁_ne : ‖(ascPochhammer ℂ m).eval c₁‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc₁ m)
  have hpc₂_ne : ‖(ascPochhammer ℂ n).eval c₂‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc₂ n)
  have hchoose : ((m + n).choose m : ℝ) = ((m + n)! : ℝ) / ((m ! : ℝ) * (n ! : ℝ)) := by
    have hnat : ((m + n).choose m * m ! * n ! : ℕ) = (m + n)! := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [eq_div_iff (mul_ne_zero hm_ne hn_ne), ← mul_assoc]
    exact_mod_cast hnat
  have hnorm_eq : ‖appellF4Coeff a b c₁ c₂ m n * x ^ m * y ^ n‖ =
      (‖(ascPochhammer ℂ (m + n)).eval a‖ / ((m + n)! : ℝ)) *
        (‖(ascPochhammer ℂ (m + n)).eval b‖ / ((m + n)! : ℝ)) *
        ((m ! : ℝ) / ‖(ascPochhammer ℂ m).eval c₁‖) *
        ((n ! : ℝ) / ‖(ascPochhammer ℂ n).eval c₂‖) *
        (((m + n).choose m : ℝ) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n) := by
    simp only [appellF4Coeff_def, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    rw [hchoose]; field_simp [hm_ne, hn_ne, hmn_ne, hpc₁_ne, hpc₂_ne]
  have hraw : ‖appellF4Coeff a b c₁ c₂ m n * x ^ m * y ^ n‖ ≤
      (C₁ * (1 + η) ^ (m + n)) * (C₂ * (1 + η) ^ (m + n)) *
        (C₃ * (1 + η) ^ m) * (C₄ * (1 + η) ^ n) * s ^ (2 * (m + n)) := by
    rw [hnorm_eq]
    gcongr
    · exact hC₁ (m + n)
    · exact hC₂ (m + n)
    · exact hC₃ m
    · exact hC₄ n
    · exact choose_sq_mul_pow_le m n
  have hpow_le : (1 + η) ^ (m + n) * (1 + η) ^ (m + n) * (1 + η) ^ m * (1 + η) ^ n ≤
      (1 + η) ^ (4 * (m + n)) := by
    rw [← pow_add, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hq_eq : (1 + η) ^ (4 * (m + n)) * s ^ (2 * (m + n)) = q ^ m * q ^ n := by
    dsimp [q]; rw [mul_add 4 m n, mul_add 2 m n, pow_add, pow_add]
    simp only [mul_pow, ← pow_mul]; ring
  calc ‖appellF4Coeff a b c₁ c₂ m n * x ^ m * y ^ n‖
      ≤ (C₁ * C₂ * C₃ * C₄) * ((1 + η) ^ (m + n) * (1 + η) ^ (m + n) *
          (1 + η) ^ m * (1 + η) ^ n * s ^ (2 * (m + n))) := hraw.trans_eq (by ring)
    _ ≤ (C₁ * C₂ * C₃ * C₄) * ((1 + η) ^ (4 * (m + n)) * s ^ (2 * (m + n))) := by gcongr
    _ = (C₁ * C₂ * C₃ * C₄) * (q ^ m * q ^ n) := by rw [hq_eq]

/-- **Horn's absolute convergence theorem for Appell's `F₄`**: when `c₁ + n ≠ 0` and
`c₂ + n ≠ 0` (`∀ n : ℕ`) and `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`, the bivariate series defining
`appellF4 a b c₁ c₂ x y` is summable over `ℕ × ℕ`. -/
theorem summable_appellF4 (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + n ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + n ≠ 0)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦ appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) :=
  (summable_norm_appellF4 a b hc₁ hc₂ hxy).of_norm

/-- Real-part variant of `Hypergeometric.summable_norm_appellF4` assuming `c₁.re ≠ -(n : ℝ)` and
`c₂.re ≠ -(n : ℝ)` for all `n : ℕ`. -/
theorem summable_norm_appellF4_of_re_ne_neg_nat (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁.re ≠ -(n : ℝ)) (hc₂ : ∀ n : ℕ, c₂.re ≠ -(n : ℝ))
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦ ‖appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2‖) :=
  summable_norm_appellF4 a b (add_natCast_ne_zero_of_re_ne_neg_nat hc₁)
    (add_natCast_ne_zero_of_re_ne_neg_nat hc₂) hxy

/-- Real-part variant of `Hypergeometric.summable_appellF4` assuming `c₁.re ≠ -(n : ℝ)` and
`c₂.re ≠ -(n : ℝ)` for all `n : ℕ`. -/
theorem summable_appellF4_of_re_ne_neg_nat (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁.re ≠ -(n : ℝ)) (hc₂ : ∀ n : ℕ, c₂.re ≠ -(n : ℝ))
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦ appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) :=
  (summable_norm_appellF4_of_re_ne_neg_nat a b hc₁ hc₂ hxy).of_norm

/-- `HasSum` formulation of `Hypergeometric.summable_appellF4`. -/
theorem hasSum_appellF4 (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + n ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + n ≠ 0)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    HasSum (fun mn : ℕ × ℕ ↦ appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      (appellF4 a b c₁ c₂ x y) :=
  (summable_appellF4 a b hc₁ hc₂ hxy).hasSum

/-- Inside Horn's convergence domain `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`, `appellF4` coincides with
its iterated double sum `∑' m, ∑' n, ...`. -/
theorem appellF4_eq_tsum_prod (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + n ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + n ≠ 0)
    {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    appellF4 a b c₁ c₂ x y =
      ∑' m : ℕ, ∑' n : ℕ, appellF4Coeff a b c₁ c₂ m n * x ^ m * y ^ n := by
  have hs := summable_appellF4 a b hc₁ hc₂ hxy
  rw [appellF4_def, hs.tsum_prod' (fun m ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

end Convergence

/-! ### 4. Terminating Polynomial Evaluations and Concrete Witnesses -/

section Witnesses

/-- Concrete convergence witness for `appellF4`: at `(a, b, c₁, c₂) = (1, 2, 3, 4)` and
`(x, y) = (1 / 9, 1 / 9)` (`Real.sqrt (1 / 9) + Real.sqrt (1 / 9) = 2 / 3 < 1`), the Appell `F₄`
series is summable. -/
theorem summable_appellF4_witness :
    Summable (fun mn : ℕ × ℕ ↦
      appellF4Coeff (1 : ℂ) 2 3 4 mn.1 mn.2 * (1 / 9 : ℂ) ^ mn.1 * (1 / 9 : ℂ) ^ mn.2) := by
  refine summable_appellF4_of_re_ne_neg_nat 1 2
    (fun n ↦ by norm_num; linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]) ?_
  have hsqrt : Real.sqrt ‖(1 / 9 : ℂ)‖ = 1 / 3 := by
    rw [show ‖(1 / 9 : ℂ)‖ = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

/-- When `a = -(L : ℂ)`, `appellF4` is summable for all `x, y : ℂ` and evaluates to the finite
total-degree `≤ L` polynomial sum. -/
theorem appellF4_neg_natCast_eq_sum (L : ℕ) (b c₁ c₂ x y : ℂ) :
    appellF4 (-(L : ℂ)) b c₁ c₂ x y =
      ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1 - m),
        appellF4Coeff (-(L : ℂ)) b c₁ c₂ m n * x ^ m * y ^ n := by
  rw [appellF4_eq_kampeDeFeriet,
    kampeDeFeriet_eq_sum_triangle_of_a_neg_natCast (k₀ := 0) (L := L) ![] ![] ![] ![c₁] ![c₂]
      (by simp) x y]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [appellF4Coeff_eq_kampeDeFerietCoeff]

/-- Linear polynomial evaluation for `a = -1`:
`appellF4 (-1) b c₁ c₂ x y = 1 - b / c₁ * x - b / c₂ * y` for all `b, c₁, c₂, x, y : ℂ`. -/
theorem appellF4_neg_one_left (b c₁ c₂ x y : ℂ) :
    appellF4 (-1) b c₁ c₂ x y = 1 - b / c₁ * x - b / c₂ * y := by
  have h := appellF4_neg_natCast_eq_sum 1 b c₁ c₂ x y
  rw [Nat.cast_one] at h; rw [h]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, sum_range_succ, sum_range_zero,
    zero_add, add_zero, pow_zero, pow_one, mul_one, appellF4Coeff_def, ascPochhammer_zero,
    ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  ring

/-- Concrete polynomial evaluation witness outside Horn's unit-boundary domain:
`appellF4 (-1) 2 3 5 1 1 = -(1 / 15)`. -/
theorem appellF4_neg_one_witness : appellF4 (-1) 2 3 5 1 1 = -(1 / 15 : ℂ) := by
  rw [appellF4_neg_one_left]; norm_num

end Witnesses

end Hypergeometric
