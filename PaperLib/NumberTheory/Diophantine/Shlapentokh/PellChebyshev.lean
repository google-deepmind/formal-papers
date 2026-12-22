module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Chebyshev–Pell Sequences, Denef's Fundamental Unit Lemma, and Real Approximation

This module develops the algebraic and analytic Chebyshev–Pell machinery underlying the
definability of $\mathbb{Z}$ in rings of algebraic integers $\mathcal{O}_K$ for number fields
$K$ with at most one complex place (`NumberField.InfinitePlace.nrComplexPlaces K ≤ 1`):

1. **Chebyshev–Pell recurrences (`NumberField.pellX`, `NumberField.pellY`)** over any commutative
   ring: Pell equation, addition/subtraction formulas, multiple-index congruences modulo
   `pellY a m ^ 3`, congruence transfer modulo `a - b`, and Matiyasevich's step-down congruence
   modulo `pellX a L`.
2. **Real and complex estimates**: trigonometric evaluation `pellX (cos θ) k = cos (k θ)` and
   `sin θ * pellY (cos θ) k = sin (k θ)`, uniform bounds `|pellX a k| ≤ 1` and `|pellY a k| ≤ 2`
   for `|a| ≤ 1 / 2`, and exponential growth in `ℂ` for `‖a‖ ≥ 4`.
3. **Elementary Denef Fundamental Unit Lemma (`NumberField.denef_fundamental_unit`)**: if every
   infinite place `w ≠ w₀` of `K` is real, `|a|_w ≤ 1 / 2` for all `w ≠ w₀`, and
   `w₀ a > 2 ^ (2 * [K : ℚ] + 2)`, then every solution `(x, y) ∈ 𝓞 K × 𝓞 K` to
   `x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1` is of the form `(± pellX a m, ± pellY a m)` for some `m : ℕ`.
4. **Simultaneous real approximation (`NumberField.exists_mul_approx_at_realPlaces`)** using
   Dirichlet's contracting unit and `ZSpan.floor` on `mixedEmbedding.latticeBasis K`, together with
   Dirichlet's simultaneous cosine approximation (`NumberField.exists_pos_nat_cos_gt_half`).

## References

* J. Denef, *Diophantine sets over algebraic integer rings. II*, Trans. Amer. Math. Soc. **257**
  (1980), no. 1, 227–236.
* T. Pheidas, *Hilbert's tenth problem for a class of rings of algebraic integers*, Proc. Amer.
  Math. Soc. **104** (1988), no. 2, 611–620.
* A. Shlapentokh, *Extension of Hilbert's tenth problem to some algebraic number fields*, Comm.
  Pure Appl. Math. **42** (1989), no. 7, 939–962.
* A. Shlapentokh, *Hilbert's Tenth Problem: Diophantine Classes and Extensions to Global Fields*,
  New Mathematical Monographs **7**, Cambridge University Press, 2007, Ch. 7, §7.2.
* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Shlapentokh

open NumberField

/-! ### 1. Algebraic Chebyshev–Pell Sequences -/

section Algebraic

variable {R : Type*} [CommRing R]

/-- Simultaneous recurrence `(X_k(a), Y_k(a))` for `(a + √(a^2 - 1))^k` over a commutative ring. -/
def pellPair (a : R) : ℕ → R × R
  | 0 => (1, 0)
  | k + 1 =>
      let p := pellPair a k
      (a * p.1 + (a ^ 2 - 1) * p.2, p.1 + a * p.2)

/-- First coordinate `X_k(a)` of `(a + √(a^2 - 1))^k`. -/
def pellX (a : R) (k : ℕ) : R := (pellPair a k).1

/-- Second coordinate `Y_k(a)` of `(a + √(a^2 - 1))^k`. -/
def pellY (a : R) (k : ℕ) : R := (pellPair a k).2

@[simp] theorem pellX_zero (a : R) : pellX a 0 = 1 := by simp [pellX, pellPair]

@[simp] theorem pellY_zero (a : R) : pellY a 0 = 0 := by simp [pellY, pellPair]

@[simp] theorem pellX_succ (a : R) (k : ℕ) :
    pellX a (k + 1) = a * pellX a k + (a ^ 2 - 1) * pellY a k := by
  simp [pellX, pellY, pellPair]

@[simp] theorem pellY_succ (a : R) (k : ℕ) :
    pellY a (k + 1) = pellX a k + a * pellY a k := by
  simp [pellX, pellY, pellPair]

theorem pellX_one (a : R) : pellX a 1 = a := by simp

theorem pellY_one (a : R) : pellY a 1 = 1 := by simp

theorem pellX_succ_succ (a : R) (k : ℕ) :
    pellX a (k + 2) = 2 * a * pellX a (k + 1) - pellX a k := by
  simp only [pellX_succ, pellY_succ]; ring

theorem pellY_succ_succ (a : R) (k : ℕ) :
    pellY a (k + 2) = 2 * a * pellY a (k + 1) - pellY a k := by
  simp only [pellX_succ, pellY_succ]; ring

theorem pellX_succ_eq (a : R) (k : ℕ) :
    pellX a (k + 1) = a * pellY a (k + 1) - pellY a k := by
  simp only [pellX_succ, pellY_succ]; ring

theorem pell_eq (a : R) (k : ℕ) :
    pellX a k ^ 2 - (a ^ 2 - 1) * pellY a k ^ 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pellX_succ, pellY_succ]
    linear_combination ih

private lemma pell_add_aux (a : R) (m n : ℕ) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n ∧
    pellY a (m + n) = pellX a m * pellY a n + pellY a m * pellX a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ihX, ihY⟩
    constructor
    · simp only [Nat.add_succ, pellX_succ, pellY_succ, ihX, ihY]; ring
    · simp only [Nat.add_succ, pellX_succ, pellY_succ, ihX, ihY]; ring

theorem pellX_add (a : R) (m n : ℕ) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n :=
  (pell_add_aux a m n).1

theorem pellY_add (a : R) (m n : ℕ) :
    pellY a (m + n) = pellX a m * pellY a n + pellY a m * pellX a n :=
  (pell_add_aux a m n).2

theorem pellX_sub (a : R) (m n : ℕ) :
    pellX a m = pellX a (m + n) * pellX a n - (a ^ 2 - 1) * pellY a (m + n) * pellY a n := by
  rw [pellX_add, pellY_add]
  linear_combination -pellX a m * pell_eq a n

theorem pellY_sub (a : R) (m n : ℕ) :
    pellY a m = pellY a (m + n) * pellX a n - pellX a (m + n) * pellY a n := by
  rw [pellX_add, pellY_add]
  linear_combination -pellY a m * pell_eq a n

theorem pellX_two_mul (a : R) (m : ℕ) :
    pellX a (2 * m) = 2 * pellX a m ^ 2 - 1 := by
  rw [two_mul, pellX_add]
  linear_combination -pell_eq a m

theorem pellY_two_mul (a : R) (m : ℕ) :
    pellY a (2 * m) = 2 * pellX a m * pellY a m := by
  rw [two_mul, pellY_add]; ring

theorem pellY_dvd_pellY_mul (a : R) (m q : ℕ) : pellY a m ∣ pellY a (m * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pellY_add]
    obtain ⟨c, hc⟩ := ih
    exact ⟨pellX a (m * q) + c * pellX a m, by rw [hc]; ring⟩

private lemma pell_mul_mod_aux (a : R) (m q : ℕ) :
    (∃ B : R, pellX a (m * q) = pellX a m ^ q + B * pellY a m ^ 2) ∧
    (∃ C : R, pellY a (m * q) = (q : R) * pellX a m ^ (q - 1) * pellY a m + C * pellY a m ^ 3) := by
  induction q with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ q ih =>
    rcases ih with ⟨⟨B, hB⟩, ⟨C, hC⟩⟩
    obtain ⟨d, hd⟩ := pellY_dvd_pellY_mul a m q
    constructor
    · refine ⟨B * pellX a m + (a ^ 2 - 1) * d, ?_⟩
      rw [Nat.mul_succ, pellX_add, hB, hd]
      ring
    · refine ⟨B + C * pellX a m, ?_⟩
      rw [Nat.mul_succ, pellY_add, hB, hC]
      cases q with
      | zero => simp; ring
      | succ k =>
        have hpow : pellX a m ^ k * pellX a m = pellX a m ^ (k + 1) := (pow_succ _ _).symm
        simp only [Nat.succ_sub_one]
        push_cast
        linear_combination ((k : R) + 1) * pellY a m * hpow

/-- Multiple-index congruence for `pellY`:
`pellY a (m * q) ≡ q * pellX a m ^ (q - 1) * pellY a m (mod pellY a m ^ 3)`. -/
theorem pellY_mul_mod_cube (a : R) (m q : ℕ) :
    ∃ C : R, pellY a (m * q) = (q : R) * pellX a m ^ (q - 1) * pellY a m + C * pellY a m ^ 3 :=
  (pell_mul_mod_aux a m q).2

/-- Odd-multiple congruence for `pellY`:
`pellY a (m * (2 * r + 1)) ≡ (2 * r + 1) * pellY a m (mod pellY a m ^ 3)`. -/
theorem pellY_mul_odd_mod_cube (a : R) (m r : ℕ) :
    ∃ C : R,
      pellY a (m * (2 * r + 1)) = ((2 * r + 1 : ℕ) : R) * pellY a m + C * pellY a m ^ 3 := by
  have hsq : ∃ D : R, pellX a m ^ (2 * r) = 1 + D * pellY a m ^ 2 := by
    have h1 : pellX a m ^ 2 = 1 + (a ^ 2 - 1) * pellY a m ^ 2 := by
      linear_combination pell_eq a m
    rw [pow_mul, h1]
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨D + (a ^ 2 - 1) + D * (a ^ 2 - 1) * pellY a m ^ 2, ?_⟩
      rw [pow_succ, hD]; ring
  obtain ⟨C, hC⟩ := pellY_mul_mod_cube a m (2 * r + 1)
  obtain ⟨D, hD⟩ := hsq
  refine ⟨C + ((2 * r + 1 : ℕ) : R) * D, ?_⟩
  rw [hC, Nat.add_sub_cancel, hD]
  ring

theorem map_pellX {S : Type*} [CommRing S] (f : R →+* S) (a : R) (k : ℕ) :
    f (pellX a k) = pellX (f a) k := by
  have h : f (pellX a k) = pellX (f a) k ∧ f (pellY a k) = pellY (f a) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor <;> simp [map_add, map_mul, map_sub, map_pow, ihX, ihY]
  exact h.1

theorem map_pellY {S : Type*} [CommRing S] (f : R →+* S) (a : R) (k : ℕ) :
    f (pellY a k) = pellY (f a) k := by
  have h : f (pellX a k) = pellX (f a) k ∧ f (pellY a k) = pellY (f a) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor <;> simp [map_add, map_mul, map_sub, map_pow, ihX, ihY]
  exact h.2

@[simp] theorem pellX_one_arg (k : ℕ) : pellX (1 : R) k = 1 := by
  have h : pellX (1 : R) k = 1 ∧ pellY (1 : R) k = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor
      · simp [ihX, ihY]
      · simp [ihX, ihY]; ring
  exact h.1

@[simp] theorem pellY_one_arg (k : ℕ) : pellY (1 : R) k = k := by
  have h : pellX (1 : R) k = 1 ∧ pellY (1 : R) k = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor
      · simp [ihX, ihY]
      · simp [ihX, ihY]; ring
  exact h.2

theorem pellY_zero_four_mul_add_one (t : ℕ) : pellY (0 : R) (4 * t + 1) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : pellY (0 : R) (4 * (t + 1) + 1) = pellY (0 : R) (4 * t + 1) := by
      have h1 : 4 * (t + 1) + 1 = (4 * t + 1) + 4 := by omega
      rw [h1, pellY_add]
      have hX4 : pellX (0 : R) 4 = 1 := by
        simp [pellX_succ, pellY_succ]
      have hY4 : pellY (0 : R) 4 = 0 := by
        simp [pellX_succ, pellY_succ]
      rw [hX4, hY4]; ring
    rw [hstep, ih]

private lemma pell_congr_aux {M a b : R} (h : M ∣ a - b) (k : ℕ) :
    M ∣ pellX a k - pellX b k ∧ M ∣ pellY a k - pellY b k := by
  obtain ⟨d, hd⟩ := h
  induction k with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨cX, hcX⟩, ⟨cY, hcY⟩⟩
    constructor
    · refine ⟨d * pellX a k + b * cX + d * (a + b) * pellY a k + (b ^ 2 - 1) * cY, ?_⟩
      simp only [pellX_succ]
      linear_combination pellX a k * hd + b * hcX + (a + b) * pellY a k * hd + (b ^ 2 - 1) * hcY
    · refine ⟨cX + d * pellY a k + b * cY, ?_⟩
      simp only [pellY_succ]
      linear_combination hcX + pellY a k * hd + b * hcY

theorem pellX_sub_dvd_of_dvd {M a b : R} (h : M ∣ a - b) (k : ℕ) :
    M ∣ pellX a k - pellX b k :=
  (pell_congr_aux h k).1

theorem pellY_sub_dvd_of_dvd {M a b : R} (h : M ∣ a - b) (k : ℕ) :
    M ∣ pellY a k - pellY b k :=
  (pell_congr_aux h k).2

/-- Matiyasevich step-down congruence modulo `pellX a L`: for any `L ≥ 1` and `k : ℕ`, there exist
`r ≤ L` and a sign `s ∈ {±1}` such that `L ∣ k - r` or `L ∣ k + r` in `ℤ` and
`pellX a L ∣ pellY a k - s * pellY a r`. -/
theorem pellY_stepDown_mod_pellX (a : R) {L : ℕ} (hL : 0 < L) (k : ℕ) :
    ∃ (r : ℕ) (s : ℤ), r ≤ L ∧ s ^ 2 = 1 ∧
      ((L : ℤ) ∣ (k : ℤ) - r ∨ (L : ℤ) ∣ (k : ℤ) + r) ∧
      pellX a L ∣ pellY a k - (s : R) * pellY a r := by
  have hshift : ∀ t r' : ℕ,
      pellX a L ∣ pellY a (2 * L * t + r') - ((-1 : ℤ) ^ t : R) * pellY a r' := by
    intro t r'
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      have hidx : 2 * L * (t + 1) + r' = (2 * L * t + r') + 2 * L := by ring
      rw [hidx, pellY_add, pellX_two_mul, pellY_two_mul]
      refine ⟨2 * pellX a L * pellY a (2 * L * t + r') +
        2 * pellY a L * pellX a (2 * L * t + r') - c, ?_⟩
      push_cast [pow_succ]
      linear_combination -hc
  have hreflect : ∀ r : ℕ, r ≤ 2 * L →
      pellX a L ∣ pellY a (2 * L - r) - pellY a r := by
    intro r hr
    have hadd : (2 * L - r) + r = 2 * L := Nat.sub_add_cancel hr
    have hsub := pellY_sub a (2 * L - r) r
    rw [hadd, pellX_two_mul, pellY_two_mul] at hsub
    refine ⟨2 * pellY a L * pellX a r - 2 * pellX a L * pellY a r, ?_⟩
    linear_combination hsub
  have h2L : 0 < 2 * L := by omega
  let t : ℕ := k / (2 * L)
  let r' : ℕ := k % (2 * L)
  have hk_eq : 2 * L * t + r' = k := Nat.div_add_mod k (2 * L)
  have hk_int : (2 : ℤ) * (L : ℤ) * (t : ℤ) + (r' : ℤ) = (k : ℤ) := by
    exact_mod_cast hk_eq
  have hr'_lt : r' < 2 * L := Nat.mod_lt k h2L
  by_cases hr'le : r' ≤ L
  · refine ⟨r', (-1 : ℤ) ^ t, hr'le, ?_, Or.inl ⟨2 * (t : ℤ), by linarith⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; simp
    · simpa [hk_eq] using hshift t r'
  · let r : ℕ := 2 * L - r'
    have hr_le : r ≤ L := by omega
    have hr'_eq : 2 * L - r = r' := by omega
    have hr_int : (r : ℤ) + (r' : ℤ) = 2 * (L : ℤ) := by omega
    refine ⟨r, (-1 : ℤ) ^ t, hr_le, ?_, Or.inr ⟨2 * ((t : ℤ) + 1), by linarith⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; simp
    · have h1 := hshift t r'
      rw [hk_eq] at h1
      have h2 := hreflect r (by omega)
      rw [hr'_eq] at h2
      obtain ⟨c₁, hc₁⟩ := h1
      obtain ⟨c₂, hc₂⟩ := h2
      refine ⟨c₁ + ((-1 : ℤ) ^ t : R) * c₂, ?_⟩
      push_cast at hc₁ ⊢
      linear_combination hc₁ + (-1 : R) ^ t * hc₂

end Algebraic

/-! ### 2. Analytic Bounds in `ℝ` and `ℂ` -/

section Analytic

private lemma pell_cos_aux (θ : ℝ) (k : ℕ) :
    pellX (Real.cos θ) k = Real.cos (k * θ) ∧
    Real.sin θ * pellY (Real.cos θ) k = Real.sin (k * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihX, ihY⟩
    constructor
    · rw [pellX_succ, ihX, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add]
      have hsq : Real.cos θ ^ 2 - 1 = -(Real.sin θ ^ 2) := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsq]
      linear_combination -Real.sin θ * ihY
    · rw [pellY_succ, ihX, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
      linear_combination Real.cos θ * ihY

theorem pellX_cos (θ : ℝ) (k : ℕ) : pellX (Real.cos θ) k = Real.cos (k * θ) :=
  (pell_cos_aux θ k).1

theorem sin_mul_pellY_cos (θ : ℝ) (k : ℕ) :
    Real.sin θ * pellY (Real.cos θ) k = Real.sin (k * θ) :=
  (pell_cos_aux θ k).2

theorem abs_pellX_le_one_of_abs_le_half {a : ℝ} (ha : |a| ≤ 1 / 2) (k : ℕ) :
    |pellX a k| ≤ 1 := by
  have ha1 : -1 ≤ a ∧ a ≤ 1 := by
    have := abs_le.mp ha
    exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos (Real.arccos a) = a := Real.cos_arccos ha1.1 ha1.2
  rw [← hcos, pellX_cos]
  exact Real.abs_cos_le_one _

theorem abs_pellY_le_two_of_abs_le_half {a : ℝ} (ha : |a| ≤ 1 / 2) (k : ℕ) :
    |pellY a k| ≤ 2 := by
  have ha1 : -1 ≤ a ∧ a ≤ 1 := by
    have := abs_le.mp ha
    exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos (Real.arccos a) = a := Real.cos_arccos ha1.1 ha1.2
  have hsin : Real.sin (Real.arccos a) = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
  have h1a : (1 : ℝ) / 4 ≤ 1 - a ^ 2 := by
    have hsq : a ^ 2 ≤ (1 / 2) ^ 2 := by
      nlinarith [abs_le.mp ha]
    linarith
  have hsin_ge : (1 : ℝ) / 2 ≤ Real.sin (Real.arccos a) := by
    rw [hsin]
    calc (1 : ℝ) / 2 = Real.sqrt ((1 / 2) ^ 2) := by
            rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hmul := sin_mul_pellY_cos (Real.arccos a) k
  rw [hcos] at hmul
  have habs : |Real.sin (Real.arccos a)| * |pellY a k| ≤ 1 := by
    rw [← abs_mul, hmul]
    exact Real.abs_sin_le_one _
  have hsin_pos : 0 < Real.sin (Real.arccos a) := by linarith
  rw [abs_of_pos hsin_pos] at habs
  nlinarith [abs_nonneg (pellY a k)]

theorem norm_pellY_succ_ge {a : ℂ} (ha : 2 ≤ ‖a‖) :
    ∀ k : ℕ, (2 * ‖a‖ - 1) * ‖pellY a k‖ ≤ ‖pellY a (k + 1)‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hge1 : 1 ≤ 2 * ‖a‖ - 1 := by linarith
    have hmono : ‖pellY a k‖ ≤ ‖pellY a (k + 1)‖ := by
      calc ‖pellY a k‖ = 1 * ‖pellY a k‖ := (one_mul _).symm
        _ ≤ (2 * ‖a‖ - 1) * ‖pellY a k‖ :=
            mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
        _ ≤ ‖pellY a (k + 1)‖ := ih
    have htri : ‖2 * a * pellY a (k + 1)‖ - ‖pellY a k‖ ≤ ‖pellY a (k + 2)‖ := by
      rw [pellY_succ_succ]
      exact norm_sub_norm_le _ _
    have hnorm2a : ‖2 * a * pellY a (k + 1)‖ = 2 * ‖a‖ * ‖pellY a (k + 1)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    rw [hnorm2a] at htri
    linarith

theorem norm_pellY_pos {a : ℂ} (ha : 2 ≤ ‖a‖) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < ‖pellY a k‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hj : 0 < ‖pellY a (j + 1)‖ := ih (Nat.succ_le_succ (Nat.zero_le j))
      have hge := norm_pellY_succ_ge ha (j + 1)
      nlinarith

theorem norm_pellY_strictMono {a : ℂ} (ha : 2 ≤ ‖a‖) :
    StrictMono (fun k : ℕ => ‖pellY a k‖) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero => simp
  | succ k =>
    have hpos := norm_pellY_pos ha (Nat.succ_le_succ (Nat.zero_le k))
    have hge := norm_pellY_succ_ge ha (k + 1)
    nlinarith

theorem norm_pellY_ge_pow {a : ℂ} (ha : 2 ≤ ‖a‖) :
    ∀ {k : ℕ}, 1 ≤ k → (2 * ‖a‖ - 1) ^ (k - 1) ≤ ‖pellY a k‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hj : (2 * ‖a‖ - 1) ^ j ≤ ‖pellY a (j + 1)‖ := by
        simpa using ih (Nat.succ_le_succ (Nat.zero_le j))
      have hstep := norm_pellY_succ_ge ha (j + 1)
      have hpos : 0 ≤ 2 * ‖a‖ - 1 := by linarith
      calc (2 * ‖a‖ - 1) ^ (j + 1)
          = (2 * ‖a‖ - 1) * (2 * ‖a‖ - 1) ^ j := by rw [pow_succ']
        _ ≤ (2 * ‖a‖ - 1) * ‖pellY a (j + 1)‖ := mul_le_mul_of_nonneg_left hj hpos
        _ ≤ ‖pellY a (j + 2)‖ := hstep

theorem norm_pellX_ge_mul_norm_pellY {a : ℂ} (ha : 2 ≤ ‖a‖) {k : ℕ} (hk : 1 ≤ k) :
    (‖a‖ - 1) * ‖pellY a k‖ ≤ ‖pellX a k‖ := by
  cases k with
  | zero => omega
  | succ j =>
    have hmono : ‖pellY a j‖ ≤ ‖pellY a (j + 1)‖ :=
      (norm_pellY_strictMono ha).monotone (Nat.le_succ j)
    have htri : ‖a * pellY a (j + 1)‖ - ‖pellY a j‖ ≤ ‖pellX a (j + 1)‖ := by
      rw [pellX_succ_eq]
      exact norm_sub_norm_le _ _
    rw [norm_mul] at htri
    linarith

end Analytic

/-! ### 3. Elementary Denef Fundamental Unit Lemma -/

section DenefFundamentalUnit

variable {K : Type*} [Field K] [NumberField K]

/-- Product of infinite places of a nonzero algebraic integer is at least `1`. -/
theorem one_le_prod_infinitePlace_of_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    (1 : ℝ) ≤ ∏ w : InfinitePlace K, w (x : K) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm]
  rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

private lemma real_pell_bounds {a u v : ℝ} (ha : |a| ≤ 1 / 2)
    (heq : u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1) :
    |u| ≤ 1 ∧ |v| ≤ 2 := by
  have h1a : (3 : ℝ) / 4 ≤ 1 - a ^ 2 := by
    have hsq : a ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_le.mp ha]
    linarith
  have hsum : u ^ 2 + (1 - a ^ 2) * v ^ 2 = 1 := by linarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ 4 := by nlinarith [sq_nonneg u, sq_nonneg v]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- The number of infinite places other than `w₀` is at most `[K : ℚ]`. -/
theorem card_infinitePlace_erase_le [DecidableEq (InfinitePlace K)]
    (w₀ : InfinitePlace K) :
    (Finset.univ.erase w₀).card ≤ Module.finrank ℚ K := by
  have hcard : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  calc (Finset.univ.erase w₀).card
      ≤ (Finset.univ : Finset (InfinitePlace K)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
    _ = Fintype.card (InfinitePlace K) := Finset.card_univ
    _ ≤ Module.finrank ℚ K := hcard

omit [NumberField K] in
/-- The multiplicity of any infinite place is either `1` or `2`. -/
theorem mult_pos_and_le_two (w : InfinitePlace K) : 1 ≤ w.mult ∧ w.mult ≤ 2 := by
  unfold InfinitePlace.mult
  split_ifs <;> omega

private lemma pell_step_preserves {R : Type*} [CommRing R] {a u v u' v' : R} {s : ℤ}
    (hs : s ^ 2 = 1)
    (hu' : u' = a * u + (s : R) * (a ^ 2 - 1) * v)
    (hv' : v' = (s : R) * u + a * v)
    (hsol : ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      u' = (ε₁ : R) * pellX a m ∧ v' = (ε₂ : R) * pellY a m) :
    ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      u = (ε₁ : R) * pellX a m ∧ v = (ε₂ : R) * pellY a m := by
  have hsR : (s : R) ^ 2 = 1 := by rw [← Int.cast_pow, hs, Int.cast_one]
  have hu_inv : u = a * u' - (s : R) * (a ^ 2 - 1) * v' := by
    rw [hu', hv']
    linear_combination (a ^ 2 - 1) * u * hsR
  have hv_inv : v = -(s : R) * u' + a * v' := by
    rw [hu', hv']
    linear_combination (a ^ 2 - 1) * v * hsR
  obtain ⟨m, ε₁, ε₂, hε₁, hε₂, hu'eq, hv'eq⟩ := hsol
  have hε₁_cases : ε₁ = 1 ∨ ε₁ = -1 := sq_eq_one_iff.mp hε₁
  have hε₂_cases : ε₂ = 1 ∨ ε₂ = -1 := sq_eq_one_iff.mp hε₂
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  by_cases hsign : -s * ε₁ = ε₂
  · refine ⟨m + 1, ε₁, ε₂, hε₁, hε₂, ?_, ?_⟩
    · rw [hu_inv, hu'eq, hv'eq, pellX_succ]
      have h1 : -(s : R) * (ε₂ : R) = (ε₁ : R) := by
        have hZ : -s * ε₂ = ε₁ := by
          rcases hε₁_cases with rfl | rfl <;> rcases hε₂_cases with rfl | rfl <;>
            rcases hs_cases with rfl | rfl <;> omega
        rw [← Int.cast_neg, ← Int.cast_mul, hZ]
      linear_combination (a ^ 2 - 1) * pellY a m * h1
    · rw [hv_inv, hu'eq, hv'eq, pellY_succ]
      have h2 : -(s : R) * (ε₁ : R) = (ε₂ : R) := by
        rw [← Int.cast_neg, ← Int.cast_mul, hsign]
      linear_combination pellX a m * h2
  · have hsign' : s * ε₁ = ε₂ := by
      rcases hε₁_cases with rfl | rfl <;> rcases hε₂_cases with rfl | rfl <;>
        rcases hs_cases with rfl | rfl <;> omega
    cases m with
    | zero =>
      refine ⟨1, ε₁, -ε₂, hε₁, by simpa using hε₂, ?_, ?_⟩
      · rw [hu_inv, hu'eq, hv'eq]; simp; ring
      · rw [hv_inv, hu'eq, hv'eq]
        have h2 : -(s : R) * (ε₁ : R) = -(ε₂ : R) := by
          have hZ : -s * ε₁ = -ε₂ := by linarith
          rw [← Int.cast_neg, ← Int.cast_mul, hZ, Int.cast_neg]
        simp only [pellX_zero, pellY_zero, pellY_one, mul_one, mul_zero, add_zero, Int.cast_neg]
        exact h2
    | succ k =>
      refine ⟨k, ε₁, ε₂, hε₁, hε₂, ?_, ?_⟩
      · rw [hu_inv, hu'eq, hv'eq, pellX_succ, pellY_succ]
        have h1 : (s : R) * (ε₂ : R) = (ε₁ : R) := by
          have hZ : s * ε₂ = ε₁ := by
            rcases hε₁_cases with rfl | rfl <;> rcases hε₂_cases with rfl | rfl <;>
              rcases hs_cases with rfl | rfl <;> omega
          rw [← Int.cast_mul, hZ]
        linear_combination -(a ^ 2 - 1) * (pellX a k + a * pellY a k) * h1
      · rw [hv_inv, hu'eq, hv'eq, pellX_succ, pellY_succ]
        have h2 : (s : R) * (ε₁ : R) = (ε₂ : R) := by rw [← Int.cast_mul, hsign']
        linear_combination -(a * pellX a k + (a ^ 2 - 1) * pellY a k) * h2

/-- **Elementary Denef Fundamental Unit Lemma**: if every infinite place `w ≠ w₀` of `K` is real,
`a ∈ 𝓞 K` satisfies `w a ≤ 1 / 2` for all `w ≠ w₀` and `w₀ a > 2 ^ (2 * [K : ℚ] + 2)`, then every
solution `(x, y) ∈ 𝓞 K × 𝓞 K` to `x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1` is of the form
`(± pellX a m, ± pellY a m)` for some `m : ℕ`. -/
theorem denef_fundamental_unit {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {a : 𝓞 K} (ha_small : ∀ w : InfinitePlace K, w ≠ w₀ → w (a : K) ≤ 1 / 2)
    (ha_big : (2 : ℝ) ^ (2 * Module.finrank ℚ K + 2) < w₀ (a : K))
    {x y : 𝓞 K} (hxy : x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1) :
    ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      x = (ε₁ : 𝓞 K) * pellX a m ∧ y = (ε₂ : 𝓞 K) * pellY a m := by
  classical
  set n := Module.finrank ℚ K
  have hreal_bound : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 →
      ∀ w : InfinitePlace K, w ≠ w₀ → w (v : K) ≤ 2 := by
    intro u v huv w hw
    have hr := hreal w hw
    let σ := InfinitePlace.embedding_of_isReal hr
    have hσ_abs : ∀ z : K, |σ z| = w z := fun z => by
      rw [← Real.norm_eq_abs]
      exact InfinitePlace.norm_embedding_of_isReal hr z
    have ha' : |σ (a : K)| ≤ 1 / 2 := by
      rw [hσ_abs]; exact ha_small w hw
    have heq : (σ (u : K)) ^ 2 - ((σ (a : K)) ^ 2 - 1) * (σ (v : K)) ^ 2 = 1 := by
      have hK : ((u : K)) ^ 2 - ((a : K) ^ 2 - 1) * ((v : K)) ^ 2 = 1 := by
        exact_mod_cast huv
      have := congrArg σ hK
      simpa [map_sub, map_mul, map_pow, map_one] using this
    have hv' := (real_pell_bounds ha' heq).2
    rw [← hσ_abs]
    exact hv'
  have hv_lower : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 → v ≠ 0 →
      ((2 : ℝ) ^ n)⁻¹ ≤ w₀ (v : K) := by
    intro u v huv hv0
    have hprod := one_le_prod_infinitePlace_of_ne_zero hv0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (v : K) ^ w.mult ≤ (2 : ℝ) ^ n := by
      calc ∏ w ∈ Finset.univ.erase w₀, w (v : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, (2 : ℝ) := by
            refine Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne : w ≠ w₀ := Finset.ne_of_mem_erase hw
            have hmw : w.mult = 1 := by simp [InfinitePlace.mult, hreal w hne]
            rw [hmw, pow_one]
            exact hreal_bound huv w hne
        _ = (2 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const _
        _ ≤ (2 : ℝ) ^ n :=
            pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀)
    have hw₀_pow : ((2 : ℝ) ^ n)⁻¹ ≤ w₀ (v : K) ^ w₀.mult := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [inv_le_iff_one_le_mul₀' hpos]
      calc (1 : ℝ) ≤ w₀ (v : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (v : K) ^ w.mult := hprod
        _ ≤ w₀ (v : K) ^ w₀.mult * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _)
        _ = (2 : ℝ) ^ n * w₀ (v : K) ^ w₀.mult := mul_comm _ _
    by_contra hlt
    push Not at hlt
    have hlt1 : w₀ (v : K) < 1 :=
      lt_of_lt_of_le hlt (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have hpow_le : w₀ (v : K) ^ w₀.mult ≤ w₀ (v : K) :=
      pow_le_of_le_one (apply_nonneg _ _) hlt1.le
        (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
    linarith
  have hzero_sol : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 → v = 0 →
      ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        u = (ε₁ : 𝓞 K) * pellX a m ∧ v = (ε₂ : 𝓞 K) * pellY a m := by
    intro u v huv hv0
    rw [hv0] at huv
    have hu2 : u ^ 2 = 1 := by linear_combination huv
    rcases sq_eq_one_iff.mp hu2 with rfl | rfl
    · exact ⟨0, 1, 1, by norm_num, by norm_num, by simp, by simp [hv0]⟩
    · exact ⟨0, -1, 1, by norm_num, by norm_num, by simp, by simp [hv0]⟩
  have hstep_min : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 → v ≠ 0 →
      ∃ (s : ℤ), s ^ 2 = 1 ∧
        w₀ (((s : 𝓞 K) * u + a * v : 𝓞 K) : K) ≤
          (w₀ (v : K) ^ 2 + 1) / (w₀ (a : K) * w₀ (v : K)) := by
    intro u v huv hv0
    let vpos : 𝓞 K := u + a * v
    let vneg : 𝓞 K := -u + a * v
    have hsum : (vpos : K) + (vneg : K) = 2 * (a : K) * (v : K) := by
      simp only [vpos, vneg, map_add, map_neg, map_mul]; ring
    have hprod_eq : (vpos : K) * (vneg : K) = (v : K) ^ 2 - 1 := by
      have hK : ((u : K)) ^ 2 - ((a : K) ^ 2 - 1) * ((v : K)) ^ 2 = 1 := by exact_mod_cast huv
      simp only [vpos, vneg, map_add, map_neg, map_mul]
      linear_combination -hK
    have hw₀_add : ∀ z₁ z₂ : K, w₀ (z₁ + z₂) ≤ w₀ z₁ + w₀ z₂ := fun z₁ z₂ => by
      simp only [← InfinitePlace.norm_embedding_eq, map_add]
      exact norm_add_le _ _
    have h2av : 2 * w₀ (a : K) * w₀ (v : K) ≤ w₀ (vpos : K) + w₀ (vneg : K) := by
      have h1 : w₀ ((vpos : K) + (vneg : K)) ≤ w₀ (vpos : K) + w₀ (vneg : K) :=
        hw₀_add _ _
      rw [hsum, map_mul, map_mul, show w₀ (2 : K) = 2 by
        rw [← InfinitePlace.norm_embedding_eq, map_ofNat, Complex.norm_ofNat]] at h1
      exact h1
    have hprod_le : w₀ (vpos : K) * w₀ (vneg : K) ≤ w₀ (v : K) ^ 2 + 1 := by
      rw [← map_mul, hprod_eq, sub_eq_add_neg]
      calc w₀ ((v : K) ^ 2 + (-1 : K))
          ≤ w₀ ((v : K) ^ 2) + w₀ (-1 : K) := hw₀_add _ _
        _ = w₀ (v : K) ^ 2 + 1 := by
          simp only [← InfinitePlace.norm_embedding_eq, map_pow, map_neg, map_one,
            norm_neg, norm_one]
    have hv_pos : 0 < w₀ (v : K) :=
      InfinitePlace.pos_iff.mpr (by exact_mod_cast hv0)
    have ha_pos : 0 < w₀ (a : K) := lt_trans (by positivity) ha_big
    by_cases hle : w₀ (vpos : K) ≤ w₀ (vneg : K)
    · have hbig : w₀ (a : K) * w₀ (v : K) ≤ w₀ (vneg : K) := by linarith
      refine ⟨1, by norm_num, ?_⟩
      have hvpos_eq : (((1 : ℤ) : 𝓞 K) * u + a * v : 𝓞 K) = vpos := by simp [vpos]
      rw [hvpos_eq, le_div_iff₀ (mul_pos ha_pos hv_pos)]
      calc w₀ (vpos : K) * (w₀ (a : K) * w₀ (v : K))
          ≤ w₀ (vpos : K) * w₀ (vneg : K) :=
            mul_le_mul_of_nonneg_left hbig (apply_nonneg _ _)
        _ ≤ w₀ (v : K) ^ 2 + 1 := hprod_le
    · have hbig : w₀ (a : K) * w₀ (v : K) ≤ w₀ (vpos : K) := by linarith
      refine ⟨-1, by norm_num, ?_⟩
      have hvneg_eq : (((-1 : ℤ) : 𝓞 K) * u + a * v : 𝓞 K) = vneg := by simp [vneg]
      rw [hvneg_eq, le_div_iff₀ (mul_pos ha_pos hv_pos)]
      calc w₀ (vneg : K) * (w₀ (a : K) * w₀ (v : K))
          ≤ w₀ (vneg : K) * w₀ (vpos : K) :=
            mul_le_mul_of_nonneg_left hbig (apply_nonneg _ _)
        _ = w₀ (vpos : K) * w₀ (vneg : K) := mul_comm _ _
        _ ≤ w₀ (v : K) ^ 2 + 1 := hprod_le
  have hmain : ∀ (N : ℕ) (u v : 𝓞 K), u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 →
      w₀ (v : K) < (2 : ℝ) ^ N →
      ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        u = (ε₁ : 𝓞 K) * pellX a m ∧ v = (ε₂ : 𝓞 K) * pellY a m := by
    intro N
    induction N with
    | zero =>
      intro u v huv hlt
      by_cases hv0 : v = 0
      · exact hzero_sol huv hv0
      · obtain ⟨s, hs, hbound⟩ := hstep_min huv hv0
        let u' : 𝓞 K := a * u + (s : 𝓞 K) * (a ^ 2 - 1) * v
        let v' : 𝓞 K := (s : 𝓞 K) * u + a * v
        have hsO : (s : 𝓞 K) ^ 2 = 1 := by rw [← Int.cast_pow, hs, Int.cast_one]
        have huv' : u' ^ 2 - (a ^ 2 - 1) * v' ^ 2 = 1 := by
          simp only [u', v']
          linear_combination huv - (a ^ 2 - 1) * u ^ 2 * hsO + (a ^ 2 - 1) ^ 2 * v ^ 2 * hsO
        have hv_ge := hv_lower huv hv0
        have hlt1 : w₀ (v : K) < 1 := by simpa using hlt
        have hv'_lt : w₀ (v' : K) < ((2 : ℝ) ^ n)⁻¹ := by
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have ha_pos : (0 : ℝ) < w₀ (a : K) := lt_trans (by positivity) ha_big
          have hv_pos : (0 : ℝ) < w₀ (v : K) := lt_of_lt_of_le (inv_pos.mpr h2n_pos) hv_ge
          have hnum : w₀ (v : K) ^ 2 + 1 < 2 := by nlinarith [apply_nonneg w₀ (v : K)]
          have hden : (2 : ℝ) ^ (n + 2) < w₀ (a : K) * w₀ (v : K) := by
            have hpow_eq : (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (n + 2) := by
              rw [show 2 * n + 2 = (n + 2) + n by omega, pow_add]
              field_simp [h2n_pos.ne']
            calc (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ n)⁻¹ := hpow_eq.symm
              _ < w₀ (a : K) * ((2 : ℝ) ^ n)⁻¹ :=
                  mul_lt_mul_of_pos_right ha_big (inv_pos.mpr h2n_pos)
              _ ≤ w₀ (a : K) * w₀ (v : K) := mul_le_mul_of_nonneg_left hv_ge ha_pos.le
          have hfrac : (w₀ (v : K) ^ 2 + 1) / (w₀ (a : K) * w₀ (v : K)) < ((2 : ℝ) ^ n)⁻¹ := by
            rw [div_lt_iff₀ (mul_pos ha_pos hv_pos)]
            calc w₀ (v : K) ^ 2 + 1 < 2 := hnum
              _ < ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n + 2) := by
                  rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
                  field_simp [h2n_pos.ne']
                  norm_num
              _ < ((2 : ℝ) ^ n)⁻¹ * (w₀ (a : K) * w₀ (v : K)) :=
                  mul_lt_mul_of_pos_left hden (inv_pos.mpr h2n_pos)
          exact lt_of_le_of_lt hbound hfrac
        have hv'0 : v' = 0 := by
          by_contra hne
          exact not_le_of_gt hv'_lt (hv_lower huv' hne)
        exact pell_step_preserves hs rfl rfl (hzero_sol huv' hv'0)
    | succ N ih =>
      intro u v huv hlt
      by_cases hsmall : w₀ (v : K) < 1
      · exact ih u v huv (lt_of_lt_of_le hsmall (one_le_pow₀ (by norm_num)))
      · push Not at hsmall
        have hv0 : v ≠ 0 := by
          intro h0
          simp [h0] at hsmall
          linarith
        obtain ⟨s, hs, hbound⟩ := hstep_min huv hv0
        let u' : 𝓞 K := a * u + (s : 𝓞 K) * (a ^ 2 - 1) * v
        let v' : 𝓞 K := (s : 𝓞 K) * u + a * v
        have hsO : (s : 𝓞 K) ^ 2 = 1 := by rw [← Int.cast_pow, hs, Int.cast_one]
        have huv' : u' ^ 2 - (a ^ 2 - 1) * v' ^ 2 = 1 := by
          simp only [u', v']
          linear_combination huv - (a ^ 2 - 1) * u ^ 2 * hsO + (a ^ 2 - 1) ^ 2 * v ^ 2 * hsO
        have ha4 : (4 : ℝ) < w₀ (a : K) := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (2 * n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ < w₀ (a : K) := ha_big
        have hv'_lt : w₀ (v' : K) < (2 : ℝ) ^ N := by
          have hv_pos : 0 < w₀ (v : K) := lt_of_lt_of_le zero_lt_one hsmall
          have ha_pos : 0 < w₀ (a : K) := by linarith
          have hfrac : (w₀ (v : K) ^ 2 + 1) / (w₀ (a : K) * w₀ (v : K)) < w₀ (v : K) / 2 := by
            rw [div_lt_div_iff₀ (mul_pos ha_pos hv_pos) (by norm_num)]
            have h1 : (w₀ (v : K) ^ 2 + 1) * 2 ≤ 4 * w₀ (v : K) ^ 2 := by nlinarith
            have h2 : 4 * w₀ (v : K) ^ 2 < w₀ (a : K) * w₀ (v : K) ^ 2 :=
              mul_lt_mul_of_pos_right ha4 (sq_pos_of_pos hv_pos)
            nlinarith
          have hhalf : w₀ (v : K) / 2 < (2 : ℝ) ^ N := by
            rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), ← pow_succ]
            exact hlt
          exact lt_trans (lt_of_le_of_lt hbound hfrac) hhalf
        exact pell_step_preserves hs rfl rfl (ih u' v' huv' hv'_lt)
  obtain ⟨N, hN⟩ := exists_nat_gt (w₀ (y : K))
  have hlt : w₀ (y : K) < (2 : ℝ) ^ N :=
    lt_trans hN (by exact_mod_cast Nat.lt_two_pow_self)
  exact hmain N x y hxy hlt

end DenefFundamentalUnit

/-! ### 4. Simultaneous Real Approximation and Dirichlet Cosine Approximation -/

section Approximation

variable {K : Type*} [Field K] [NumberField K]

/-- **Density of `D ⋅ 𝓞 K` at all real places `w ≠ w₀`**: if every `w ≠ w₀` is real and
`D ∈ 𝓞 K` is nonzero, then for any real targets `t w` (`w ≠ w₀`) and `ε > 0`, there exists
`c ∈ 𝓞 K` with `|σ_w(D * c) - t w| < ε` for every `w ≠ w₀`. -/
theorem exists_mul_approx_at_realPlaces {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {D : 𝓞 K} (hD : D ≠ 0)
    (t : {w : InfinitePlace K // w ≠ w₀} → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : 𝓞 K, ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      |InfinitePlace.embedding_of_isReal (hreal w hw) ((D * c : 𝓞 K) : K) - t ⟨w, hw⟩| < ε := by
  classical
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K w₀
  let b := mixedEmbedding.latticeBasis K
  let A : ℝ := ∑ i, ‖b i‖ + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hu_lt : ∀ w : InfinitePlace K, w ≠ w₀ → w ((u : 𝓞 K) : K) < 1 := by
    intro w hw
    have hlog := hu w hw
    have hpos : 0 < w ((u : 𝓞 K) : K) :=
      InfinitePlace.pos_iff.mpr (by exact_mod_cast u.ne_zero)
    exact (Real.log_neg_iff hpos).mp hlog
  have hex_k : ∀ w : {w : InfinitePlace K // w ≠ w₀},
      ∃ k : ℕ, w.val (D : K) * w.val ((u : 𝓞 K) : K) ^ k * A < ε := by
    intro ⟨w, hw⟩
    have h1 := hu_lt w hw
    have h0 : 0 ≤ w ((u : 𝓞 K) : K) := apply_nonneg _ _
    have htend : Filter.Tendsto (fun k : ℕ => w (D : K) * w ((u : 𝓞 K) : K) ^ k * A)
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ => w ((u : 𝓞 K) : K) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      simpa using (hpow.const_mul (w (D : K))).mul_const A
    have hev := (tendsto_order.mp htend).2 ε hε
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
    exact ⟨k, hk k le_rfl⟩
  choose kf hkf using hex_k
  let k : ℕ := Finset.univ.sup kf
  have hk_all : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      w (D : K) * w ((u : 𝓞 K) : K) ^ k * A < ε := by
    intro w hw
    have hle : kf ⟨w, hw⟩ ≤ k :=
      Finset.le_sup (f := kf) (Finset.mem_univ (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}))
    have hpow : w ((u : 𝓞 K) : K) ^ k ≤ w ((u : 𝓞 K) : K) ^ kf ⟨w, hw⟩ :=
      pow_le_pow_of_le_one (apply_nonneg _ _) (hu_lt w hw).le hle
    have hD_nn : 0 ≤ w (D : K) := apply_nonneg _ _
    calc w (D : K) * w ((u : 𝓞 K) : K) ^ k * A
        ≤ w (D : K) * w ((u : 𝓞 K) : K) ^ kf ⟨w, hw⟩ * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD_nn) hA_pos.le
      _ < ε := hkf ⟨w, hw⟩
  let z : mixedEmbedding.mixedSpace K :=
    (fun w => if hw : w.val = w₀ then 0 else
        t ⟨w.val, hw⟩ / (InfinitePlace.embedding_of_isReal w.property (D : K) *
          InfinitePlace.embedding_of_isReal w.property ((u : 𝓞 K) : K) ^ k),
      fun _ => 0)
  have hfloor : ((ZSpan.floor b z : Submodule.span ℤ (Set.range b)) :
      mixedEmbedding.mixedSpace K) ∈ mixedEmbedding.integerLattice K := by
    rw [← mixedEmbedding.span_latticeBasis K]
    exact (ZSpan.floor b z).property
  obtain ⟨y, hy⟩ := hfloor
  replace hy : mixedEmbedding K (y : K) = ZSpan.floor b z := by simpa using hy
  refine ⟨(u : 𝓞 K) ^ k * y, fun w hw => ?_⟩
  let hr := hreal w hw
  let σ := InfinitePlace.embedding_of_isReal hr
  have hD_ne : σ (D : K) ≠ 0 := by
    rw [map_ne_zero_iff σ σ.injective]
    exact_mod_cast hD
  have hu_ne : σ ((u : 𝓞 K) : K) ≠ 0 := by
    rw [map_ne_zero_iff σ σ.injective]
    exact_mod_cast u.ne_zero
  have hden_ne : σ (D : K) * σ ((u : 𝓞 K) : K) ^ k ≠ 0 :=
    mul_ne_zero hD_ne (pow_ne_zero k hu_ne)
  have hdiff : σ (((D * ((u : 𝓞 K) ^ k * y) : 𝓞 K) : K)) - t ⟨w, hw⟩ =
      (σ (D : K) * σ ((u : 𝓞 K) : K) ^ k) * (σ (y : K) - z.1 ⟨w, hr⟩) := by
    have hz_eq : z.1 ⟨w, hr⟩ = t ⟨w, hw⟩ / (σ (D : K) * σ ((u : 𝓞 K) : K) ^ k) := by
      simp [z, hw, σ]
    rw [hz_eq, mul_sub, mul_div_cancel₀ _ hden_ne]
    simp only [map_mul, map_pow]
    ring
  have hfract_le : |σ (y : K) - z.1 ⟨w, hr⟩| ≤ A := by
    have hcomp : |(ZSpan.fract b z).1 ⟨w, hr⟩| = |σ (y : K) - z.1 ⟨w, hr⟩| := by
      rw [ZSpan.fract_apply, ← hy, abs_sub_comm]
      rfl
    rw [← hcomp]
    calc |(ZSpan.fract b z).1 ⟨w, hr⟩|
        = mixedEmbedding.normAtPlace w (ZSpan.fract b z) := by
          rw [mixedEmbedding.normAtPlace_apply_of_isReal hr, Real.norm_eq_abs]
      _ ≤ ‖ZSpan.fract b z‖ := by
          rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
          exact Finset.le_sup' (fun v => mixedEmbedding.normAtPlace v (ZSpan.fract b z))
            (Finset.mem_univ w)
      _ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b z
      _ ≤ A := by linarith
  rw [hdiff, abs_mul, abs_mul, abs_pow]
  have hnormD : |σ (D : K)| = w (D : K) := by
    simpa [Real.norm_eq_abs] using InfinitePlace.norm_embedding_of_isReal hr (D : K)
  have hnormu : |σ ((u : 𝓞 K) : K)| = w ((u : 𝓞 K) : K) := by
    simpa [Real.norm_eq_abs] using InfinitePlace.norm_embedding_of_isReal hr ((u : 𝓞 K) : K)
  rw [hnormD, hnormu]
  calc w (D : K) * w ((u : 𝓞 K) : K) ^ k * |σ (y : K) - z.1 ⟨w, hr⟩|
      ≤ w (D : K) * w ((u : 𝓞 K) : K) ^ k * A :=
        mul_le_mul_of_nonneg_left hfract_le (mul_nonneg (apply_nonneg _ _)
          (pow_nonneg (apply_nonneg _ _) _))
    _ < ε := hk_all w hw

/-- **Dirichlet simultaneous cosine approximation**: for any finite family `φ : ι → ℝ`, there
exists a positive integer `s ≥ 1` such that `cos (s * φ i) > 1 / 2` for all `i : ι`. -/
theorem exists_pos_nat_cos_gt_half {ι : Type*} [Finite ι] (φ : ι → ℝ) :
    ∃ s : ℕ, 0 < s ∧ ∀ i : ι, (1 : ℝ) / 2 < Real.cos ((s : ℝ) * φ i) := by
  classical
  let _ := Fintype.ofFinite ι
  let M : ℕ := 7
  let box : Fin (M ^ Fintype.card ι + 1) → (ι → Fin M) := fun j i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((j : ℝ) * φ i / (2 * Real.pi))), by
      have h0 : 0 ≤ Int.fract ((j : ℝ) * φ i / (2 * Real.pi)) := Int.fract_nonneg _
      have h1 : Int.fract ((j : ℝ) * φ i / (2 * Real.pi)) < 1 := Int.fract_lt_one _
      have hlt : (M : ℝ) * Int.fract ((j : ℝ) * φ i / (2 * Real.pi)) < (M : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt⟩
  have hcard : Fintype.card (ι → Fin M) < Fintype.card (Fin (M ^ Fintype.card ι + 1)) := by
    simp [Fintype.card_pi]
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have horder : ∃ a b : Fin (M ^ Fintype.card ι + 1), a.val < b.val ∧ box a = box b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₁, j₂, hlt, heq⟩
    · exact ⟨j₂, j₁, hgt, heq.symm⟩
  obtain ⟨a, b, hab, hbox⟩ := horder
  let s : ℕ := b.val - a.val
  have hs_pos : 0 < s := Nat.sub_pos_of_lt hab
  refine ⟨s, hs_pos, fun i => ?_⟩
  have hbi := congrArg (fun f => (f i).val) hbox
  dsimp only [box] at hbi
  let fa := Int.fract ((a.val : ℝ) * φ i / (2 * Real.pi))
  let fb := Int.fract ((b.val : ℝ) * φ i / (2 * Real.pi))
  have hfa_ge : ((Nat.floor ((7 : ℝ) * fa) : ℕ) : ℝ) ≤ (7 : ℝ) * fa :=
    Nat.floor_le (by positivity)
  have hfa_lt : (7 : ℝ) * fa < ((Nat.floor ((7 : ℝ) * fa) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hfb_ge : ((Nat.floor ((7 : ℝ) * fb) : ℕ) : ℝ) ≤ (7 : ℝ) * fb :=
    Nat.floor_le (by positivity)
  have hfb_lt : (7 : ℝ) * fb < ((Nat.floor ((7 : ℝ) * fb) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hfl_eq : ((Nat.floor ((7 : ℝ) * fa) : ℕ) : ℝ) = ((Nat.floor ((7 : ℝ) * fb) : ℕ) : ℝ) := by
    have hbi' : Nat.floor ((7 : ℝ) * fa) = Nat.floor ((7 : ℝ) * fb) := by
      simpa [M, fa, fb] using hbi
    exact_mod_cast hbi'
  have hdiff_abs : |fb - fa| < 1 / 7 := by
    rw [abs_lt]
    constructor <;> linarith
  let k : ℤ := ⌊(b.val : ℝ) * φ i / (2 * Real.pi)⌋ - ⌊(a.val : ℝ) * φ i / (2 * Real.pi)⌋
  have hs_real : (s : ℝ) = (b.val : ℝ) - (a.val : ℝ) := Nat.cast_sub hab.le
  have hangle : (s : ℝ) * φ i - (k : ℝ) * (2 * Real.pi) = (fb - fa) * (2 * Real.pi) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [fb, fa, Int.fract, k, Int.cast_sub, hs_real]
    field_simp [h2pi]
    ring
  have hper : Real.cos ((s : ℝ) * φ i) = Real.cos ((fb - fa) * (2 * Real.pi)) := by
    have h1 : (s : ℝ) * φ i = (fb - fa) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      linarith [hangle]
    rw [h1, Real.cos_add_int_mul_two_pi]
  rw [hper, ← Real.cos_abs]
  have habs_lt : |(fb - fa) * (2 * Real.pi)| < Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  rw [← hpi3]
  exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩)
    (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) habs_lt

end Approximation

end PaperLib.Shlapentokh

end
