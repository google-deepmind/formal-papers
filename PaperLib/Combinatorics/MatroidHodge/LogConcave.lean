module

public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# Log-Concave and Ultra-Log-Concave Finite Sequences and Polynomials
This module develops discrete log-concavity, internal zero-freeness, ultra-log-concavity,
slope monotonicity, unimodality, and Cauchy convolution stability over ordered rings.

## Main declarations
- `HasNoInternalZerosFin`, `IsLogConcaveFin`, `IsUltraLogConcaveFin`, `zeroExtendFin`.
- `Polynomial.HasLogConcaveCoeffsAt`, `Polynomial.HasUltraLogConcaveCoeffsAt`.
- `isUltraLogConcaveFin_iff_cleared`, `IsUltraLogConcaveFin.isLogConcaveFin`.
- `IsLogConcaveFin.mul_sub_one_add_one_le`, `IsLogConcaveFin.zeroExtendFin_mul_le`,
  `IsLogConcaveFin.isUnimodalFin`.
- `Polynomial.HasLogConcaveCoeffsAt.mul`, `Polynomial.HasUltraLogConcaveCoeffsAt.mul_linear`,
  `Polynomial.hasUltraLogConcaveCoeffsAt_prod_linear`.

## References

* Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng, *Weighted Tutte-Grothendieck
  polynomials of graphs*, arXiv:2203.14366 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

/-! ### 1. Internal Zero-Freeness, Log-Concavity, and Ultra-Log-Concavity -/

section SequenceDefs

/-- A finite sequence $a : \mathrm{Fin}\, n \to R$ has no internal zeros if whenever
$0 \le i \le j \le k < n$ satisfy $0 < a_i$ and $0 < a_k$, one also has $0 < a_j$. -/
def HasNoInternalZerosFin {R : Type*} [Zero R] [Preorder R] {n : ℕ} (a : Fin n → R) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j

/-- Definitional equation for `HasNoInternalZerosFin`. -/
lemma hasNoInternalZerosFin_def {R : Type*} [Zero R] [Preorder R] {n : ℕ} (a : Fin n → R) :
    HasNoInternalZerosFin a = (∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j) :=
  rfl

/-- Characterization of `HasNoInternalZerosFin`. -/
@[simp, grind =]
lemma hasNoInternalZerosFin_iff {R : Type*} [Zero R] [Preorder R] {n : ℕ} {a : Fin n → R} :
    HasNoInternalZerosFin a ↔ ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j :=
  Iff.rfl

/-- Every strictly positive finite sequence has no internal zeros. -/
theorem hasNoInternalZerosFin_of_pos {R : Type*} [Zero R] [Preorder R] {n : ℕ}
    {a : Fin n → R} (ha : ∀ i, 0 < a i) : HasNoInternalZerosFin a := fun _ j _ _ _ _ _ ↦ ha j

/-- Any constant finite sequence has no internal zeros. -/
theorem hasNoInternalZerosFin_const {R : Type*} [Zero R] [Preorder R] (n : ℕ) (c : R) :
    HasNoInternalZerosFin (fun _ : Fin n ↦ c) := fun _ _ _ _ _ hc _ ↦ hc

/-- Reversing a finite sequence via `Fin.rev` preserves `HasNoInternalZerosFin`. -/
theorem hasNoInternalZerosFin_comp_rev_iff {R : Type*} [Zero R] [Preorder R] {n : ℕ}
    {a : Fin n → R} : HasNoInternalZerosFin (a ∘ Fin.rev) ↔ HasNoInternalZerosFin a := by
  refine ⟨fun h i j k hij hjk hai hak ↦ ?_,
    fun h i j k hij hjk hai hak ↦ h (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij) hak hai⟩
  have hai' : 0 < (a ∘ Fin.rev) i.rev := by simpa only [Function.comp_apply, Fin.rev_rev] using hai
  have hak' : 0 < (a ∘ Fin.rev) k.rev := by simpa only [Function.comp_apply, Fin.rev_rev] using hak
  simpa only [Function.comp_apply, Fin.rev_rev] using
    h (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij) hak' hai'

/-- A finite sequence $a : \mathrm{Fin}\, n \to R$ is log-concave if $a_k a_{k + 2} \le a_{k + 1}^2$
for every $k \in \mathbb{N}$ with $k + 2 < n$. -/
def IsLogConcaveFin {R : Type*} [Monoid R] [Preorder R] {n : ℕ} (a : Fin n → R) : Prop :=
  ∀ (k : ℕ) (hk : k + 2 < n), a ⟨k, by omega⟩ * a ⟨k + 2, hk⟩ ≤ a ⟨k + 1, by omega⟩ ^ 2

/-- Definitional equation for `IsLogConcaveFin`. -/
lemma isLogConcaveFin_def {R : Type*} [Monoid R] [Preorder R] {n : ℕ} (a : Fin n → R) :
    IsLogConcaveFin a = (∀ (k : ℕ) (hk : k + 2 < n),
      a ⟨k, by omega⟩ * a ⟨k + 2, hk⟩ ≤ a ⟨k + 1, by omega⟩ ^ 2) := rfl

/-- Characterization of `IsLogConcaveFin`. -/
@[simp, grind =]
lemma isLogConcaveFin_iff {R : Type*} [Monoid R] [Preorder R] {n : ℕ} {a : Fin n → R} :
    IsLogConcaveFin a ↔ ∀ (k : ℕ) (hk : k + 2 < n),
      a ⟨k, by omega⟩ * a ⟨k + 2, hk⟩ ≤ a ⟨k + 1, by omega⟩ ^ 2 := Iff.rfl

/-- Every sequence of length at most $2$ is log-concave. -/
theorem isLogConcaveFin_of_le_two {R : Type*} [Monoid R] [Preorder R] {n : ℕ} (hn : n ≤ 2)
    (a : Fin n → R) : IsLogConcaveFin a := fun _ hk ↦ absurd hk (by omega)

/-- Every constant sequence in a commutative monoid with preorder is log-concave. -/
theorem isLogConcaveFin_const {R : Type*} [CommMonoid R] [Preorder R] (n : ℕ) (c : R) :
    IsLogConcaveFin (fun _ : Fin n ↦ c) := fun _ _ ↦ by rw [sq]

/-- Reversing a finite sequence in a commutative monoid via `Fin.rev` preserves
`IsLogConcaveFin`. -/
theorem isLogConcaveFin_comp_rev_iff {R : Type*} [CommMonoid R] [Preorder R] {n : ℕ}
    {a : Fin n → R} : IsLogConcaveFin (a ∘ Fin.rev) ↔ IsLogConcaveFin a := by
  have aux : ∀ b : Fin n → R, IsLogConcaveFin b → IsLogConcaveFin (b ∘ Fin.rev) := by
    intro b hb k hk
    dsimp only [Function.comp_apply, Fin.rev]
    have hk' : n - 1 - (k + 2) + 2 < n := by omega
    have h0 : (⟨n - (k + 1), by omega⟩ : Fin n) = ⟨n - 1 - (k + 2) + 2, hk'⟩ :=
      Fin.ext (by simp only; omega)
    have h1 : (⟨n - (k + 1 + 1), by omega⟩ : Fin n) = ⟨n - 1 - (k + 2) + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have h2 : (⟨n - (k + 2 + 1), by omega⟩ : Fin n) = ⟨n - 1 - (k + 2), by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [h0, h1, h2, mul_comm]; exact hb (n - 1 - (k + 2)) hk'
  exact ⟨fun h ↦ (funext fun i ↦ by simp : (a ∘ Fin.rev) ∘ Fin.rev = a) ▸ aux (a ∘ Fin.rev) h,
    aux a⟩

/-- Pointwise multiplication preserves `IsLogConcaveFin` for nonnegative sequences over an ordered
commutative semiring. -/
theorem IsLogConcaveFin.mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} {a b : Fin n → R} (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : IsLogConcaveFin a) (hb : IsLogConcaveFin b) :
    IsLogConcaveFin (fun i ↦ a i * b i) := fun k hk ↦ by
  calc (a ⟨k, by omega⟩ * b ⟨k, by omega⟩) * (a ⟨k + 2, hk⟩ * b ⟨k + 2, hk⟩)
      = (a ⟨k, by omega⟩ * a ⟨k + 2, hk⟩) * (b ⟨k, by omega⟩ * b ⟨k + 2, hk⟩) := by ring
    _ ≤ (a ⟨k + 1, by omega⟩ ^ 2) * (b ⟨k + 1, by omega⟩ ^ 2) :=
        mul_le_mul (ha k hk) (hb k hk) (mul_nonneg (hb0 _) (hb0 _)) (pow_nonneg (ha0 _) 2)
    _ = (a ⟨k + 1, by omega⟩ * b ⟨k + 1, by omega⟩) ^ 2 := by ring

/-- Scaling a log-concave sequence by a scalar with nonnegative square preserves log-concavity. -/
theorem IsLogConcaveFin.const_mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} {a : Fin n → R} (ha : IsLogConcaveFin a) {c : R} (hc : 0 ≤ c ^ 2) :
    IsLogConcaveFin (fun i ↦ c * a i) := fun k hk ↦ by
  calc (c * a ⟨k, by omega⟩) * (c * a ⟨k + 2, hk⟩)
      = c ^ 2 * (a ⟨k, by omega⟩ * a ⟨k + 2, hk⟩) := by ring
    _ ≤ c ^ 2 * (a ⟨k + 1, by omega⟩ ^ 2) := mul_le_mul_of_nonneg_left (ha k hk) hc
    _ = (c * a ⟨k + 1, by omega⟩) ^ 2 := by ring

/-- A sequence $b : \mathrm{Fin}\, (d + 1) \to R$ is ultra-log-concave of order $d$ if for every
$k \in \mathbb{N}$ with $k + 2 \le d$,
$\binom{d}{k + 1}^2 b_k b_{k + 2} \le \binom{d}{k} \binom{d}{k + 2} b_{k + 1}^2$. -/
def IsUltraLogConcaveFin {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    (b : Fin (d + 1) → R) : Prop :=
  ∀ (k : ℕ) (hk : k + 2 ≤ d),
    ((d.choose (k + 1) : R) ^ 2) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩) ≤
      (d.choose k : R) * (d.choose (k + 2) : R) * (b ⟨k + 1, by omega⟩ ^ 2)

/-- Definitional equation for `IsUltraLogConcaveFin`. -/
lemma isUltraLogConcaveFin_def {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    (b : Fin (d + 1) → R) : IsUltraLogConcaveFin b =
      (∀ (k : ℕ) (hk : k + 2 ≤ d),
        ((d.choose (k + 1) : R) ^ 2) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩) ≤
          (d.choose k : R) * (d.choose (k + 2) : R) * (b ⟨k + 1, by omega⟩ ^ 2)) := rfl

/-- Characterization of `IsUltraLogConcaveFin`. -/
@[simp, grind =]
lemma isUltraLogConcaveFin_iff {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    {b : Fin (d + 1) → R} : IsUltraLogConcaveFin b ↔
      ∀ (k : ℕ) (hk : k + 2 ≤ d),
        ((d.choose (k + 1) : R) ^ 2) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩) ≤
          (d.choose k : R) * (d.choose (k + 2) : R) * (b ⟨k + 1, by omega⟩ ^ 2) := Iff.rfl

/-- Every sequence of order $d \le 1$ is vacuously ultra-log-concave. -/
theorem isUltraLogConcaveFin_of_le_one {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    (hd : d ≤ 1) (b : Fin (d + 1) → R) : IsUltraLogConcaveFin b :=
  fun _ hk ↦ absurd hk (by omega)

/-- Reversing $b : \mathrm{Fin}\, (d + 1) \to R$ via `Fin.rev` preserves `IsUltraLogConcaveFin`. -/
theorem isUltraLogConcaveFin_comp_rev_iff {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    {b : Fin (d + 1) → R} : IsUltraLogConcaveFin (b ∘ Fin.rev) ↔ IsUltraLogConcaveFin b := by
  have aux : ∀ c : Fin (d + 1) → R,
      IsUltraLogConcaveFin c → IsUltraLogConcaveFin (c ∘ Fin.rev) := by
    intro c hc k hk
    dsimp only [Function.comp_apply, Fin.rev]
    have hstep := hc (d - (k + 2)) (by omega)
    have hidx0 : (⟨d + 1 - (k + 1), by omega⟩ : Fin (d + 1)) = ⟨(d - (k + 2)) + 2, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have hidx1 : (⟨d + 1 - (k + 1 + 1), by omega⟩ : Fin (d + 1)) = ⟨(d - (k + 2)) + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have hidx2 : (⟨d + 1 - (k + 2 + 1), by omega⟩ : Fin (d + 1)) = ⟨d - (k + 2), by omega⟩ :=
      Fin.ext (by simp only; omega)
    have hch1 : d.choose ((d - (k + 2)) + 1) = d.choose (k + 1) := by
      rw [show (d - (k + 2)) + 1 = d - (k + 1) by omega, Nat.choose_symm (by omega)]
    have hch2 : d.choose ((d - (k + 2)) + 2) = d.choose k := by
      rw [show (d - (k + 2)) + 2 = d - k by omega, Nat.choose_symm (by omega)]
    rw [hch1, Nat.choose_symm hk, hch2] at hstep
    rw [hidx0, hidx1, hidx2, mul_comm (c _) (c _),
      mul_comm (d.choose k : R) (d.choose (k + 2) : R)]
    exact hstep
  exact ⟨fun h ↦ (funext fun i ↦ by simp : (b ∘ Fin.rev) ∘ Fin.rev = b) ▸ aux (b ∘ Fin.rev) h,
    aux b⟩

end SequenceDefs

namespace Polynomial

/-- A univariate polynomial $p \in R[X]$ has log-concave coefficients up to degree $d$ if
$\deg(p) \le d$ and $(p_0, \dots, p_d)$ is nonnegative, internal-zero-free, and log-concave. -/
def HasLogConcaveCoeffsAt {R : Type*} [CommSemiring R] [Preorder R] (d : ℕ) (p : R[X]) : Prop :=
  p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 ≤ p.coeff i) ∧
    HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ p.coeff i) ∧
    IsLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i)

/-- Definitional equation for `Polynomial.HasLogConcaveCoeffsAt`. -/
lemma hasLogConcaveCoeffsAt_def {R : Type*} [CommSemiring R] [Preorder R] (d : ℕ) (p : R[X]) :
    p.HasLogConcaveCoeffsAt d = (p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 ≤ p.coeff i) ∧
      HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ p.coeff i) ∧
      IsLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i)) := rfl

/-- Characterization of `Polynomial.HasLogConcaveCoeffsAt`. -/
@[simp, grind =]
lemma hasLogConcaveCoeffsAt_iff {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ} {p : R[X]} :
    p.HasLogConcaveCoeffsAt d ↔ p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 ≤ p.coeff i) ∧
      HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ p.coeff i) ∧
      IsLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i) := Iff.rfl

/-- A univariate polynomial $p \in R[X]$ has ultra-log-concave coefficients of order $d$ if
$\deg(p) \le d$ and $(p_0, \dots, p_d)$ is nonnegative, internal-zero-free, and ultra-log-concave
of order $d$. -/
def HasUltraLogConcaveCoeffsAt {R : Type*} [CommSemiring R] [Preorder R] (d : ℕ)
    (p : R[X]) : Prop :=
  p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 ≤ p.coeff i) ∧
    HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ p.coeff i) ∧
    IsUltraLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i)

/-- Definitional equation for `Polynomial.HasUltraLogConcaveCoeffsAt`. -/
lemma hasUltraLogConcaveCoeffsAt_def {R : Type*} [CommSemiring R] [Preorder R] (d : ℕ)
    (p : R[X]) : p.HasUltraLogConcaveCoeffsAt d =
      (p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 ≤ p.coeff i) ∧
        HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ p.coeff i) ∧
        IsUltraLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i)) := rfl

/-- Characterization of `Polynomial.HasUltraLogConcaveCoeffsAt`. -/
@[simp, grind =]
lemma hasUltraLogConcaveCoeffsAt_iff {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    {p : R[X]} : p.HasUltraLogConcaveCoeffsAt d ↔
      p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 ≤ p.coeff i) ∧
        HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ p.coeff i) ∧
        IsUltraLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i) := Iff.rfl

end Polynomial

/-! ### 2. Binomial Ratio Identities and Cleared-Denominator Ultra-Log-Concavity -/

namespace Nat

/-- Adjacent binomial coefficient identity $(d - k) \binom{d}{k} = (k + 1) \binom{d}{k + 1}$. -/
theorem sub_mul_choose_eq (d k : ℕ) : (d - k) * d.choose k = (k + 1) * d.choose (k + 1) := by
  linarith [Nat.choose_succ_right_eq d k]

/-- Shifted adjacent binomial coefficient identity
$(k + 2) \binom{d}{k + 2} = (d - k - 1) \binom{d}{k + 1}$. -/
theorem add_two_mul_choose_add_two_eq (d k : ℕ) :
    (k + 2) * d.choose (k + 2) = (d - k - 1) * d.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq d (k + 1)
  rw [Nat.sub_add_eq] at h; linarith

/-- Squared binomial ratio identity
$(k + 2)(d - k) \binom{d}{k} \binom{d}{k + 2} = (k + 1)(d - k - 1) \binom{d}{k + 1}^2$. -/
theorem binomial_ratio_sq_eq (d k : ℕ) :
    (k + 2) * (d - k) * (d.choose k * d.choose (k + 2)) =
      (k + 1) * (d - k - 1) * d.choose (k + 1) ^ 2 := by
  calc (k + 2) * (d - k) * (d.choose k * d.choose (k + 2))
      = ((d - k) * d.choose k) * ((k + 2) * d.choose (k + 2)) := by ring
    _ = ((k + 1) * d.choose (k + 1)) * ((d - k - 1) * d.choose (k + 1)) := by
        rw [Nat.sub_mul_choose_eq, Nat.add_two_mul_choose_add_two_eq]
    _ = (k + 1) * (d - k - 1) * d.choose (k + 1) ^ 2 := by ring

end Nat

section BinomialRatioULC

/-- Over a linearly ordered integral domain, ultra-log-concavity of order $d$ is equivalent to
$(k + 2)(d - k) b_k b_{k + 2} \le (k + 1)(d - k - 1) b_{k + 1}^2$ for all $k + 2 \le d$. -/
theorem isUltraLogConcaveFin_iff_cleared {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {b : Fin (d + 1) → R} :
    IsUltraLogConcaveFin b ↔
      ∀ (k : ℕ) (hk : k + 2 ≤ d),
        ((k + 2 : R) * (d - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩) ≤
          ((k + 1 : R) * (d - k - 1 : ℕ)) * (b ⟨k + 1, by omega⟩ ^ 2) := by
  have hbin (k : ℕ) : (k + 2 : R) * (d - k : ℕ) * ((d.choose k : R) * (d.choose (k + 2) : R)) =
      (k + 1 : R) * (d - k - 1 : ℕ) * ((d.choose (k + 1) : R) ^ 2) := by
    exact_mod_cast Nat.binomial_ratio_sq_eq d k
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hpos_ch : (0 : R) < ((d.choose (k + 1) : ℕ) ^ 2 : R) := by
      exact_mod_cast pow_pos (Nat.choose_pos (by omega : k + 1 ≤ d)) 2
    have hmul := mul_le_mul_of_nonneg_left (h k hk)
      (by positivity : (0 : R) ≤ (k + 2 : R) * (d - k : ℕ))
    refine le_of_mul_le_mul_left ?_ hpos_ch
    calc ((d.choose (k + 1) : R) ^ 2) *
          (((k + 2 : R) * (d - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩))
        = ((k + 2 : R) * (d - k : ℕ)) *
            (((d.choose (k + 1) : R) ^ 2) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩)) := by ring
      _ ≤ ((k + 2 : R) * (d - k : ℕ)) *
            ((d.choose k : R) * (d.choose (k + 2) : R) * (b ⟨k + 1, by omega⟩ ^ 2)) := hmul
      _ = ((k + 2 : R) * (d - k : ℕ) * ((d.choose k : R) * (d.choose (k + 2) : R))) *
            (b ⟨k + 1, by omega⟩ ^ 2) := by ring
      _ = ((d.choose (k + 1) : R) ^ 2) *
            (((k + 1 : R) * (d - k - 1 : ℕ)) * (b ⟨k + 1, by omega⟩ ^ 2)) := by rw [hbin k]; ring
  · have hpos_kd : (0 : R) < (k + 2 : R) * (d - k : ℕ) := by
      have h1 : (0 : R) < (k + 2 : ℕ) := by exact_mod_cast (by omega : 0 < k + 2)
      have h2 : (0 : R) < (d - k : ℕ) := by exact_mod_cast (by omega : 0 < d - k)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using mul_pos h1 h2
    have hmul := mul_le_mul_of_nonneg_left (h k hk) (sq_nonneg (d.choose (k + 1) : R))
    refine le_of_mul_le_mul_left ?_ hpos_kd
    calc ((k + 2 : R) * (d - k : ℕ)) *
          (((d.choose (k + 1) : R) ^ 2) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩))
        = ((d.choose (k + 1) : R) ^ 2) *
            (((k + 2 : R) * (d - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩)) := by ring
      _ ≤ ((d.choose (k + 1) : R) ^ 2) *
            (((k + 1 : R) * (d - k - 1 : ℕ)) * (b ⟨k + 1, by omega⟩ ^ 2)) := hmul
      _ = ((k + 1 : R) * (d - k - 1 : ℕ) * ((d.choose (k + 1) : R) ^ 2)) *
            (b ⟨k + 1, by omega⟩ ^ 2) := by ring
      _ = ((k + 2 : R) * (d - k : ℕ)) *
            ((d.choose k : R) * (d.choose (k + 2) : R) * (b ⟨k + 1, by omega⟩ ^ 2)) := by
            rw [← hbin k]; ring

/-- Every ultra-log-concave sequence over a linearly ordered integral domain is log-concave. -/
theorem IsUltraLogConcaveFin.isLogConcaveFin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {b : Fin (d + 1) → R}
    (hb : IsUltraLogConcaveFin b) : IsLogConcaveFin b := by
  rw [isUltraLogConcaveFin_iff_cleared] at hb
  intro k hk
  have hcoef : (k + 1 : R) * (d - k - 1 : ℕ) ≤ (k + 2 : R) * (d - k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul (by omega : k + 1 ≤ k + 2) (by omega : d - k - 1 ≤ d - k)
  have hpos_kd : (0 : R) < (k + 2 : R) * (d - k : ℕ) := by
    have h1 : (0 : R) < (k + 2 : ℕ) := by exact_mod_cast (by omega : 0 < k + 2)
    have h2 : (0 : R) < (d - k : ℕ) := by exact_mod_cast (by omega : 0 < d - k)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using mul_pos h1 h2
  exact le_of_mul_le_mul_left
    ((hb k (by omega)).trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))) hpos_kd

/-- Every polynomial with ultra-log-concave coefficients of order $d$ over a linearly ordered
integral domain also has log-concave coefficients up to degree $d$. -/
theorem Polynomial.HasUltraLogConcaveCoeffsAt.hasLogConcaveCoeffsAt {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {d : ℕ} {p : R[X]}
    (hp : p.HasUltraLogConcaveCoeffsAt d) : p.HasLogConcaveCoeffsAt d :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.isLogConcaveFin⟩

/-- The binomial sequence $i \mapsto \binom{d}{i}$ is ultra-log-concave of order $d$. -/
theorem isUltraLogConcaveFin_choose (R : Type*) [CommSemiring R] [Preorder R] (d : ℕ) :
    IsUltraLogConcaveFin (fun i : Fin (d + 1) ↦ (d.choose i : R)) :=
  fun _ _ ↦ le_of_eq (by dsimp only; ring)

/-- The binomial sequence $i \mapsto \binom{d}{i}$ has no internal zeros. -/
theorem hasNoInternalZerosFin_choose (R : Type*) [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (d : ℕ) :
    HasNoInternalZerosFin (fun i : Fin (d + 1) ↦ (d.choose i : R)) :=
  hasNoInternalZerosFin_of_pos fun i ↦ by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)

/-- Separation witness: $(1, 1, 1) : \mathrm{Fin}\, 3 \to \mathbb{Z}$ is log-concave. -/
theorem isLogConcaveFin_ones_fin3 : IsLogConcaveFin (![1, 1, 1] : Fin 3 → ℤ) := by
  intro k hk; obtain rfl : k = 0 := by omega
  norm_num

/-- Separation witness: $(1, 1, 1) : \mathrm{Fin}\, 3 \to \mathbb{Z}$ is nonnegative,
internal-zero-free, and log-concave, yet not ultra-log-concave of order $2$. -/
theorem not_isUltraLogConcaveFin_ones_fin3 :
    (∀ i : Fin 3, 0 ≤ (![1, 1, 1] : Fin 3 → ℤ) i) ∧
      HasNoInternalZerosFin (![1, 1, 1] : Fin 3 → ℤ) ∧
      IsLogConcaveFin (![1, 1, 1] : Fin 3 → ℤ) ∧
      ¬ IsUltraLogConcaveFin (![1, 1, 1] : Fin 3 → ℤ) := by
  refine ⟨by decide, by rw [hasNoInternalZerosFin_iff]; decide, isLogConcaveFin_ones_fin3,
    fun h ↦ ?_⟩
  have h0 := h 0 (le_refl 2); norm_num [Nat.choose] at h0

/-- Non-vacuity witness for `IsUltraLogConcaveFin` on a nontrivial carrier. -/
theorem exists_nontrivial_isUltraLogConcaveFin :
    ∃ (d : ℕ) (b : Fin (d + 1) → ℤ), Nontrivial (Fin (d + 1)) ∧ IsUltraLogConcaveFin b :=
  ⟨2, fun i ↦ (Nat.choose 2 i : ℤ), inferInstance, isUltraLogConcaveFin_choose ℤ 2⟩

/-- Non-tautology witness for `IsUltraLogConcaveFin` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isUltraLogConcaveFin :
    ∃ (d : ℕ) (b : Fin (d + 1) → ℤ), Nontrivial (Fin (d + 1)) ∧ ¬ IsUltraLogConcaveFin b :=
  ⟨2, ![1, 1, 1], inferInstance, not_isUltraLogConcaveFin_ones_fin3.2.2.2⟩

end BinomialRatioULC

/-! ### 3. Slope Monotonicity and Unimodality of Log-Concave Sequences -/

section SlopeAndUnimodality

/-- Zero-extension of $a : \mathrm{Fin}\, n \to R$ to $\mathbb{Z} \to R$. -/
def zeroExtendFin {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) (z : ℤ) : R :=
  if 0 ≤ z then if hn : z.natAbs < n then a ⟨z.natAbs, hn⟩ else 0 else 0

/-- Definitional equation for `zeroExtendFin`. -/
lemma zeroExtendFin_def {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) (z : ℤ) :
    zeroExtendFin a z =
      if 0 ≤ z then if hn : z.natAbs < n then a ⟨z.natAbs, hn⟩ else 0 else 0 := rfl

/-- Evaluating `zeroExtendFin a` at an in-range natural number recovers the sequence entry. -/
@[simp, grind =]
lemma zeroExtendFin_natCast {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) {k : ℕ} (hk : k < n) :
    zeroExtendFin a (k : ℤ) = a ⟨k, hk⟩ := by simp [zeroExtendFin, hk]

/-- `zeroExtendFin a` vanishes at negative integers. -/
@[simp, grind =]
lemma zeroExtendFin_of_neg {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) {z : ℤ} (hz : z < 0) :
    zeroExtendFin a z = 0 := by
  rw [zeroExtendFin, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hz)]

/-- `zeroExtendFin a` vanishes at integers `z ≥ n`. -/
@[simp, grind =]
lemma zeroExtendFin_of_le {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) {z : ℤ}
    (hz : (n : ℤ) ≤ z) : zeroExtendFin a z = 0 := by
  rw [zeroExtendFin]; split_ifs with h0 hn <;> [omega; rfl; rfl]

/-- Nonnegativity of `a` passes to its `ℤ`-zero-extension `zeroExtendFin a`. -/
lemma zeroExtendFin_nonneg {R : Type*} [Zero R] [Preorder R] {n : ℕ} {a : Fin n → R}
    (ha0 : ∀ i, 0 ≤ a i) (z : ℤ) : 0 ≤ zeroExtendFin a z := by
  rw [zeroExtendFin]; split_ifs with h0 hn <;>
    [exact ha0 ⟨z.natAbs, hn⟩; exact le_rfl; exact le_rfl]

/-- Absence of internal zeros passes from `a` to its `ℤ`-zero-extension `zeroExtendFin a`. -/
lemma HasNoInternalZerosFin.zeroExtendFin {R : Type*} [Zero R] [Preorder R] {n : ℕ}
    {a : Fin n → R} (ha : HasNoInternalZerosFin a) {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : 0 < _root_.zeroExtendFin a x) (hz : 0 < _root_.zeroExtendFin a z) :
    0 < _root_.zeroExtendFin a y := by
  have hx0 : 0 ≤ x := by
    by_contra hneg; exact lt_irrefl 0 (zeroExtendFin_of_neg a (not_le.mp hneg) ▸ hx)
  have hzn : z < n := by
    by_contra hge; exact lt_irrefl 0 (zeroExtendFin_of_le a (not_lt.mp hge) ▸ hz)
  obtain ⟨ix, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨iy, rfl⟩ := Int.eq_ofNat_of_zero_le (hx0.trans hxy)
  obtain ⟨iz, rfl⟩ := Int.eq_ofNat_of_zero_le ((hx0.trans hxy).trans hyz)
  rw [zeroExtendFin_natCast a (by omega)] at hx
  rw [zeroExtendFin_natCast a (by omega)] at hz
  rw [zeroExtendFin_natCast a (by omega)]
  exact ha (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) hx hz

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Cross-multiplied $2 \times 2$ minor monotonicity**: whenever $1 \le i \le j$ and
$j + 1 < n$, $a_{i - 1} a_{j + 1} \le a_i a_j$. -/
theorem IsLogConcaveFin.mul_sub_one_add_one_le {n : ℕ} {a : Fin n → R}
    (ha0 : ∀ r, 0 ≤ a r) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j + 1 < n) :
    a ⟨i - 1, by omega⟩ * a ⟨j + 1, hj⟩ ≤ a ⟨i, by omega⟩ * a ⟨j, by omega⟩ := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hstep := hlc (i - 1) (by omega : i - 1 + 2 < n)
    have h1 : (⟨i - 1 + 2, by omega⟩ : Fin n) = ⟨i + 1, hj⟩ := Fin.ext (by simp only; omega)
    have h2 : (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
    rw [h1, h2, sq] at hstep; exact hstep
  | succ m him ih =>
    have hm1 : m + 1 < n := by omega
    rcases eq_or_lt_of_le (ha0 ⟨m + 1, hm1⟩) with hm0 | hmpos
    · rcases eq_or_lt_of_le (ha0 ⟨m + 1 + 1, hj⟩) with hm2_0 | hm2_pos
      · rw [← hm2_0, mul_zero]; exact mul_nonneg (ha0 _) (ha0 _)
      · have hi0 : a ⟨i - 1, by omega⟩ = 0 :=
          le_antisymm (le_of_not_gt fun hipos ↦ ne_of_gt (hnoz (i := ⟨i - 1, by omega⟩)
            (j := ⟨m + 1, hm1⟩) (k := ⟨m + 1 + 1, hj⟩) (Fin.mk_le_mk.mpr (by omega))
            (Fin.mk_le_mk.mpr (by omega)) hipos hm2_pos) hm0.symm) (ha0 _)
        rw [hi0, zero_mul]; exact mul_nonneg (ha0 _) (ha0 _)
    · refine le_of_mul_le_mul_left ?_ hmpos
      calc a ⟨m + 1, hm1⟩ * (a ⟨i - 1, by omega⟩ * a ⟨m + 1 + 1, hj⟩)
          = (a ⟨i - 1, by omega⟩ * a ⟨m + 1, hm1⟩) * a ⟨m + 1 + 1, hj⟩ := by ring
        _ ≤ (a ⟨i, by omega⟩ * a ⟨m, by omega⟩) * a ⟨m + 1 + 1, hj⟩ :=
            mul_le_mul_of_nonneg_right (ih hm1) (ha0 _)
        _ = a ⟨i, by omega⟩ * (a ⟨m, by omega⟩ * a ⟨m + 1 + 1, hj⟩) := by ring
        _ ≤ a ⟨i, by omega⟩ * (a ⟨m + 1, hm1⟩ ^ 2) :=
            mul_le_mul_of_nonneg_left (hlc m hj) (ha0 _)
        _ = a ⟨m + 1, hm1⟩ * (a ⟨i, by omega⟩ * a ⟨m + 1, hm1⟩) := by ring

/-- Zero-extended $2 \times 2$ minor monotonicity: for $A = \mathrm{zeroExtendFin}\, a :
\mathbb{Z} \to R$ and any integers $i \le j$, $A_{i - 1} A_{j + 1} \le A_i A_j$. -/
theorem IsLogConcaveFin.zeroExtendFin_mul_le {n : ℕ} {a : Fin n → R}
    (ha0 : ∀ r, 0 ≤ a r) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a)
    {i j : ℤ} (hij : i ≤ j) :
    zeroExtendFin a (i - 1) * zeroExtendFin a (j + 1) ≤
      zeroExtendFin a i * zeroExtendFin a j := by
  by_cases hi1 : i - 1 < 0
  · rw [zeroExtendFin_of_neg a hi1, zero_mul]
    exact mul_nonneg (zeroExtendFin_nonneg ha0 i) (zeroExtendFin_nonneg ha0 j)
  · by_cases hj1 : (n : ℤ) ≤ j + 1
    · rw [zeroExtendFin_of_le a hj1, mul_zero]
      exact mul_nonneg (zeroExtendFin_nonneg ha0 i) (zeroExtendFin_nonneg ha0 j)
    · obtain ⟨ni, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      obtain ⟨nj, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      have hni1 : zeroExtendFin a ((ni : ℤ) - 1) = a ⟨ni - 1, by omega⟩ := by
        rw [show ((ni : ℤ) - 1) = ((ni - 1 : ℕ) : ℤ) by omega, zeroExtendFin_natCast a (by omega)]
      have hnj1 : zeroExtendFin a ((nj : ℤ) + 1) = a ⟨nj + 1, by omega⟩ := by
        rw [show ((nj : ℤ) + 1) = ((nj + 1 : ℕ) : ℤ) by omega, zeroExtendFin_natCast a (by omega)]
      rw [hni1, hnj1, zeroExtendFin_natCast a (by omega), zeroExtendFin_natCast a (by omega)]
      exact hlc.mul_sub_one_add_one_le ha0 hnoz (by omega) (by omega) (by omega)

/-- Descent persistence under non-strict step with positive right endpoint: if $a_{i + 1} \le a_i$
and $0 < a_{i + 1}$, then $a_{j + 1} \le a_j$ for every $i \le j$ with $j + 1 < n$. -/
theorem IsLogConcaveFin.le_of_le_succ_of_pos {n : ℕ} {a : Fin n → R}
    (ha0 : ∀ r, 0 ≤ a r) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n)
    (hstep : a ⟨i + 1, by omega⟩ ≤ a ⟨i, by omega⟩) (hpos : 0 < a ⟨i + 1, by omega⟩) :
    a ⟨j + 1, hj⟩ ≤ a ⟨j, by omega⟩ := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact hstep
  · have hminor := hlc.mul_sub_one_add_one_le ha0 hnoz (i := i + 1) (j := j) (by omega) hlt hj
    rw [show (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ from
      Fin.ext (by simp only; omega)] at hminor
    exact le_of_mul_le_mul_left
      (hminor.trans (mul_le_mul_of_nonneg_right hstep (ha0 _))) (hpos.trans_le hstep)

/-- Descent persistence under strict descent: if $a_{i + 1} < a_i$, then $a_{j + 1} \le a_j$ for
every $i \le j$ with $j + 1 < n$. -/
theorem IsLogConcaveFin.le_of_lt_succ {n : ℕ} {a : Fin n → R}
    (ha0 : ∀ r, 0 ≤ a r) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n)
    (hlt : a ⟨i + 1, by omega⟩ < a ⟨i, by omega⟩) :
    a ⟨j + 1, hj⟩ ≤ a ⟨j, by omega⟩ := by
  rcases eq_or_lt_of_le (ha0 ⟨i + 1, by omega⟩) with hi1_0 | hi1_pos
  · rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact hlt.le
    · have hipos : 0 < a ⟨i, by omega⟩ := by rwa [← hi1_0] at hlt
      have hj1_0 : a ⟨j + 1, hj⟩ = 0 :=
        le_antisymm (le_of_not_gt fun hjpos ↦ ne_of_gt (hnoz (i := ⟨i, by omega⟩)
          (j := ⟨i + 1, by omega⟩) (k := ⟨j + 1, hj⟩) (Fin.mk_le_mk.mpr (by omega))
          (Fin.mk_le_mk.mpr (by omega)) hipos hjpos) hi1_0.symm) (ha0 _)
      rw [hj1_0]; exact ha0 _
  · exact hlc.le_of_le_succ_of_pos ha0 hnoz hij hj hlt.le hi1_pos

/-- **Unimodality of Nonnegative Internal-Zero-Free Log-Concave Sequences**: every nonempty
nonnegative finite sequence over a linearly ordered integral domain without internal zeros that is
log-concave is unimodal. -/
theorem IsLogConcaveFin.isUnimodalFin {n : ℕ} (hn : 0 < n) {a : Fin n → R}
    (ha0 : ∀ i, 0 ≤ a i) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a) :
    IsUnimodalFin a := by
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : R := (Finset.univ.image a).max' (hne_univ.image a)
  have hle_M : ∀ r : Fin n, a r ≤ M := fun r ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ r))
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne_univ.image a))
  let S : Finset (Fin n) := Finset.univ.filter (fun r ↦ a r = M)
  have hS_ne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
  let m : Fin n := S.min' hS_ne
  have hm_eq : a m = M := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  refine ⟨m, IsModeOfFin.of_adjacent (fun i hi him ↦ ?_) (fun j hj hmj ↦ ?_)⟩
  · by_contra hnot
    have hlt : a ⟨i.val + 1, hi⟩ < a i := not_le.mp hnot
    have hdesc : ∀ r : ℕ, i.val ≤ r → (hr : r < m.val) → a ⟨r + 1, by omega⟩ ≤ a i := by
      intro r hir hrm
      induction r, hir using Nat.le_induction with
      | base => exact hlt.le
      | succ t hit ih =>
        exact (hlc.le_of_lt_succ ha0 hnoz (Nat.le_succ_of_le hit) (by omega) hlt).trans
          (ih (by omega))
    have hlast := hdesc (m.val - 1) (by omega) (by omega)
    rw [show (⟨m.val - 1 + 1, by omega⟩ : Fin n) = m from
      Fin.ext (by simp only; omega), hm_eq] at hlast
    exact (lt_of_le_of_ne (hle_M i) fun heq ↦
      not_le_of_gt him (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))).not_ge
      hlast
  · rcases eq_or_lt_of_le (ha0 m) with hm0 | hmpos
    · exact ((hle_M _).trans (hm_eq ▸ hm0.symm.le)).trans (ha0 j)
    · have hm1_lt : m.val + 1 < n := by omega
      rcases eq_or_lt_of_le (ha0 ⟨m.val + 1, hm1_lt⟩) with hm1_0 | hm1_pos
      · exact hlc.le_of_lt_succ ha0 hnoz hmj hj (hm1_0 ▸ hmpos)
      · exact hlc.le_of_le_succ_of_pos ha0 hnoz hmj hj (hm_eq ▸ hle_M ⟨m.val + 1, hm1_lt⟩) hm1_pos

/-- Sharpness witness: $(1, 0, 0, 1) : \mathrm{Fin}\, 4 \to \mathbb{Z}$ is log-concave. -/
theorem isLogConcaveFin_gap_fin4 : IsLogConcaveFin (![1, 0, 0, 1] : Fin 4 → ℤ) := by
  intro k hk; rcases eq_or_lt_of_le (by omega : k ≤ 1) with rfl | hk0
  · norm_num
  · obtain rfl : k = 0 := by omega
    norm_num

/-- Sharpness witness: $(1, 0, 0, 1) : \mathrm{Fin}\, 4 \to \mathbb{Z}$ has internal zeros. -/
theorem not_hasNoInternalZerosFin_gap_fin4 :
    ¬ HasNoInternalZerosFin (![1, 0, 0, 1] : Fin 4 → ℤ) := by
  rw [hasNoInternalZerosFin_iff]; decide

/-- Sharpness witness: $(1, 0, 0, 1) : \mathrm{Fin}\, 4 \to \mathbb{Z}$ is not unimodal. -/
theorem not_isUnimodalFin_gap_fin4 : ¬ IsUnimodalFin (![1, 0, 0, 1] : Fin 4 → ℤ) := by
  simp only [isUnimodalFin_iff, isModeOfFin_iff]; decide

/-- Non-vacuity witness for `HasNoInternalZerosFin` on a nontrivial carrier. -/
theorem exists_nontrivial_hasNoInternalZerosFin :
    ∃ (n : ℕ) (a : Fin n → ℤ), Nontrivial (Fin n) ∧ HasNoInternalZerosFin a :=
  ⟨3, ![1, 1, 1], inferInstance, not_isUltraLogConcaveFin_ones_fin3.2.1⟩

/-- Non-tautology witness for `HasNoInternalZerosFin` on a nontrivial carrier. -/
theorem exists_nontrivial_not_hasNoInternalZerosFin :
    ∃ (n : ℕ) (a : Fin n → ℤ), Nontrivial (Fin n) ∧ ¬ HasNoInternalZerosFin a :=
  ⟨4, ![1, 0, 0, 1], inferInstance, not_hasNoInternalZerosFin_gap_fin4⟩

/-- Non-vacuity witness for `IsLogConcaveFin` on a nontrivial carrier. -/
theorem exists_nontrivial_isLogConcaveFin :
    ∃ (n : ℕ) (a : Fin n → ℤ), Nontrivial (Fin n) ∧ IsLogConcaveFin a :=
  ⟨3, ![1, 1, 1], inferInstance, isLogConcaveFin_ones_fin3⟩

/-- Non-tautology witness for `IsLogConcaveFin` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isLogConcaveFin :
    ∃ (n : ℕ) (a : Fin n → ℤ), Nontrivial (Fin n) ∧ ¬ IsLogConcaveFin a := by
  refine ⟨3, ![1, 0, 1], inferInstance, fun h ↦ ?_⟩
  have h0 := h 0 (by omega); norm_num at h0

end SlopeAndUnimodality

/-! ### 4. Cauchy Convolution and Linear-Factor Stability -/

namespace Polynomial

section CauchyHelpers

private lemma coeff_eq_zeroExtendFin {R : Type*} [Semiring R] {d : ℕ} {p : R[X]}
    (hp : p.degree ≤ d) (z : ℤ) :
    zeroExtendFin (fun i : Fin (d + 1) ↦ p.coeff i) z =
      if 0 ≤ z then p.coeff z.natAbs else 0 := by
  rw [zeroExtendFin]
  split_ifs with h0 hn
  · rfl
  · have hlt : d < z.natAbs := by omega
    exact (coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.mpr hlt))).symm
  · rfl

private lemma coeff_mul_eq_sum_Icc_zeroExtendFin {R : Type*} [CommRing R] {m n : ℕ}
    {p q : R[X]} (hp : p.degree ≤ m) (hq : q.degree ≤ n) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Icc (0 : ℤ) (m : ℤ),
      zeroExtendFin (fun r : Fin (m + 1) ↦ p.coeff r) i *
        zeroExtendFin (fun s : Fin (n + 1) ↦ q.coeff s) ((k : ℤ) - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) k]
  have hterm : ∀ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) =
      zeroExtendFin (fun r : Fin (m + 1) ↦ p.coeff r) (i : ℤ) *
        zeroExtendFin (fun s : Fin (n + 1) ↦ q.coeff s) ((k : ℤ) - (i : ℤ)) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [coeff_eq_zeroExtendFin hp (i : ℤ),
      ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg i) h, Int.natAbs_natCast,
      show ((k : ℤ) - (i : ℤ)) = ((k - i : ℕ) : ℤ) by omega,
      coeff_eq_zeroExtendFin hq ((k - i : ℕ) : ℤ),
      ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h, Int.natAbs_natCast]
  rw [Finset.sum_congr rfl hterm]
  have hrange_Icc : ∑ i ∈ Finset.range (k + 1),
        zeroExtendFin (fun r : Fin (m + 1) ↦ p.coeff r) (i : ℤ) *
          zeroExtendFin (fun s : Fin (n + 1) ↦ q.coeff s) ((k : ℤ) - (i : ℤ)) =
      ∑ i ∈ Icc (0 : ℤ) (k : ℤ), zeroExtendFin (fun r : Fin (m + 1) ↦ p.coeff r) i *
        zeroExtendFin (fun s : Fin (n + 1) ↦ q.coeff s) ((k : ℤ) - i) := by
    refine sum_nbij (fun i : ℕ ↦ (i : ℤ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ ⟨z.natAbs, ?_, ?_⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_range] at hi; simp only [mem_Icc]; omega
    · simp only [mem_coe, mem_Icc] at hz; simp only [mem_coe, Finset.mem_range]; omega
    · simp only [mem_coe, mem_Icc] at hz; dsimp; omega
  rw [hrange_Icc]
  rcases le_or_gt k m with hkm | hmk
  · refine sum_subset (fun x hx ↦ by simp only [mem_Icc] at hx ⊢; omega) fun z hz hnot ↦ ?_
    simp only [mem_Icc] at hz hnot
    rw [zeroExtendFin_of_neg _ (by omega : (k : ℤ) - z < 0), mul_zero]
  · refine (sum_subset (fun x hx ↦ by simp only [mem_Icc] at hx ⊢; omega) fun z hz hnot ↦ ?_).symm
    simp only [mem_Icc] at hz hnot
    rw [zeroExtendFin_of_le _ (by omega : ((m + 1 : ℕ) : ℤ) ≤ z), zero_mul]

private lemma inv_sum_identity {R : Type*} [CommRing R] (A B : ℤ → R) (k N : ℤ)
    (hA_supp : ∀ z : ℤ, (z < 0 ∨ N < z) → A z = 0) :
    (∑ i ∈ Icc 0 N, A i * B (k + 1 - i)) ^ 2 -
      (∑ i ∈ Icc 0 N, A i * B (k - i)) * (∑ j ∈ Icc 0 N, A j * B (k + 2 - j)) =
      ∑ p ∈ (Icc 0 (N + 1) ×ˢ Icc (-1) N).filter (fun p ↦ p.1 ≤ p.2),
        (A p.1 * A p.2 - A (p.1 - 1) * A (p.2 + 1)) *
          (B (k + 1 - p.1) * B (k + 1 - p.2) - B (k - p.2) * B (k + 2 - p.1)) := by
  have hc1 : ∑ i ∈ Icc 0 N, A i * B (k + 1 - i) = ∑ i ∈ Icc 0 (N + 1), A i * B (k + 1 - i) := by
    refine sum_subset (fun x hx ↦ by simp only [mem_Icc] at hx ⊢; omega) fun x hx hnot ↦ ?_
    simp only [mem_Icc] at hx hnot; rw [hA_supp x (Or.inr (by omega)), zero_mul]
  have hc1' : ∑ j ∈ Icc 0 N, A j * B (k + 1 - j) = ∑ j ∈ Icc (-1) N, A j * B (k + 1 - j) := by
    refine sum_subset (fun x hx ↦ by simp only [mem_Icc] at hx ⊢; omega) fun x hx hnot ↦ ?_
    simp only [mem_Icc] at hx hnot; rw [hA_supp x (Or.inl (by omega)), zero_mul]
  have hsq : (∑ i ∈ Icc 0 N, A i * B (k + 1 - i)) ^ 2 =
      (∑ i ∈ Icc 0 (N + 1), A i * B (k + 1 - i)) * (∑ j ∈ Icc (-1) N, A j * B (k + 1 - j)) :=
    (sq _).trans (congrArg₂ (· * ·) hc1 hc1')
  have hshift1 : ∑ i ∈ Icc 0 N, A i * B (k - i) =
      ∑ i ∈ Icc 0 (N + 1), A (i - 1) * B (k + 1 - i) := by
    have hsub : ∑ i ∈ Icc 1 (N + 1), A (i - 1) * B (k + 1 - i) =
        ∑ i ∈ Icc 0 (N + 1), A (i - 1) * B (k + 1 - i) := by
      refine sum_subset (fun x hx ↦ by simp only [mem_Icc] at hx ⊢; omega) fun x hx hnot ↦ ?_
      simp only [mem_Icc] at hx hnot; rw [hA_supp (x - 1) (Or.inl (by omega)), zero_mul]
    rw [← hsub]
    refine sum_nbij (fun i ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun j hj ↦ ⟨j - 1, ?_, by dsimp; omega⟩) (fun _ _ ↦ by congr 2 <;> omega)
    · simp only [mem_Icc] at hi ⊢; omega
    · simp only [mem_coe, mem_Icc] at hj ⊢; omega
  have hshift2 : ∑ j ∈ Icc 0 N, A j * B (k + 2 - j) =
      ∑ j ∈ Icc (-1) N, A (j + 1) * B (k + 1 - j) := by
    have hsub : ∑ j ∈ Icc (-1) (N - 1), A (j + 1) * B (k + 1 - j) =
        ∑ j ∈ Icc (-1) N, A (j + 1) * B (k + 1 - j) := by
      refine sum_subset (fun x hx ↦ by simp only [mem_Icc] at hx ⊢; omega) fun x hx hnot ↦ ?_
      simp only [mem_Icc] at hx hnot; rw [hA_supp (x + 1) (Or.inr (by omega)), zero_mul]
    rw [← hsub]
    refine sum_nbij (fun j ↦ j - 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun i hi ↦ ⟨i + 1, ?_, by dsimp; omega⟩) (fun _ _ ↦ by congr 2 <;> omega)
    · simp only [mem_Icc] at hj ⊢; omega
    · simp only [mem_coe, mem_Icc] at hi ⊢; omega
  set S₁ := Icc 0 (N + 1); set S₂ := Icc (-1) N
  have hprod1 : (∑ i ∈ S₁, A i * B (k + 1 - i)) * (∑ j ∈ S₂, A j * B (k + 1 - j)) =
      ∑ p ∈ S₁ ×ˢ S₂, (A p.1 * B (k + 1 - p.1)) * (A p.2 * B (k + 1 - p.2)) := by
    rw [sum_mul_sum, sum_product]
  have hprod2 : (∑ i ∈ S₁, A (i - 1) * B (k + 1 - i)) * (∑ j ∈ S₂, A (j + 1) * B (k + 1 - j)) =
      ∑ p ∈ S₁ ×ˢ S₂, (A (p.1 - 1) * B (k + 1 - p.1)) * (A (p.2 + 1) * B (k + 1 - p.2)) := by
    rw [sum_mul_sum, sum_product]
  rw [hsq, hshift1, hshift2, hprod1, hprod2, ← sum_sub_distrib]
  simp_rw [show ∀ p : ℤ × ℤ,
      A p.1 * B (k + 1 - p.1) * (A p.2 * B (k + 1 - p.2)) -
        A (p.1 - 1) * B (k + 1 - p.1) * (A (p.2 + 1) * B (k + 1 - p.2)) =
      (A p.1 * A p.2 - A (p.1 - 1) * A (p.2 + 1)) * (B (k + 1 - p.1) * B (k + 1 - p.2))
    from fun _ ↦ by ring]
  let f : ℤ × ℤ → R := fun p ↦
    (A p.1 * A p.2 - A (p.1 - 1) * A (p.2 + 1)) * (B (k + 1 - p.1) * B (k + 1 - p.2))
  change ∑ p ∈ S₁ ×ˢ S₂, f p = _
  rw [(sum_filter_add_sum_filter_not (S₁ ×ˢ S₂) (fun p : ℤ × ℤ ↦ p.1 ≤ p.2) f).symm]
  have hnot : ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ ¬ p.1 ≤ p.2), f p =
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ p.2 + 2 ≤ p.1), f p := by
    refine (sum_subset (fun p hp ↦ by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, by omega⟩)
      fun p hp hnp ↦ ?_).symm
    simp only [mem_filter] at hp hnp
    have hp1 : ¬ p.1 ≤ p.2 := hp.2
    have hp2 : ¬ p.2 + 2 ≤ p.1 := fun h ↦ hnp ⟨hp.1, h⟩
    dsimp [f]; rw [show p.1 = p.2 + 1 by omega, show p.2 + 1 - 1 = p.2 by omega]; ring
  have hbij : ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ p.2 + 2 ≤ p.1), f p =
      ∑ q ∈ (S₁ ×ˢ S₂).filter (fun q ↦ q.1 ≤ q.2), f (q.2 + 1, q.1 - 1) := by
    refine sum_nbij (fun p ↦ (p.2 + 1, p.1 - 1)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun q hq ↦ ⟨(q.2 + 1, q.1 - 1), ?_, by ext <;> dsimp <;> omega⟩)
      (fun _ _ ↦ by congr 1; ext <;> dsimp <;> omega)
    · simp only [mem_filter, mem_product, mem_Icc, S₁, S₂] at hp ⊢; omega
    · simp only [Prod.mk.injEq] at h; ext <;> omega
    · simp only [mem_coe, mem_filter, mem_product, mem_Icc, S₁, S₂] at hq ⊢; omega
  rw [hnot, hbij, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  dsimp [f]
  rw [show p.2 + 1 - 1 = p.2 by omega, show p.1 - 1 + 1 = p.1 by omega,
    show k + 1 - (p.2 + 1) = k - p.2 by omega, show k + 1 - (p.1 - 1) = k + 2 - p.1 by omega]
  ring

private lemma hasNoInternalZerosFin_mul_coeffs {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} {p q : R[X]}
    (hp_deg : p.degree ≤ m) (hq_deg : q.degree ≤ n)
    (hp0 : ∀ i : Fin (m + 1), 0 ≤ p.coeff i) (hq0 : ∀ j : Fin (n + 1), 0 ≤ q.coeff j)
    (hp_noz : HasNoInternalZerosFin (fun i : Fin (m + 1) ↦ p.coeff i))
    (hq_noz : HasNoInternalZerosFin (fun j : Fin (n + 1) ↦ q.coeff j)) :
    HasNoInternalZerosFin (fun k : Fin (m + n + 1) ↦ (p * q).coeff k) := by
  let A := zeroExtendFin (fun r : Fin (m + 1) ↦ p.coeff r)
  let B := zeroExtendFin (fun s : Fin (n + 1) ↦ q.coeff s)
  intro k₁ k₂ k₃ hk12 hk23 hc1 hc3
  dsimp only at hc1 hc3 ⊢
  rw [coeff_mul_eq_sum_Icc_zeroExtendFin hp_deg hq_deg] at hc1 hc3 ⊢
  obtain ⟨i₁, hi₁_mem, hprod1⟩ : ∃ i₁ ∈ Icc (0 : ℤ) (m : ℤ), 0 < A i₁ * B ((k₁ : ℤ) - i₁) := by
    by_contra! hall; exact hc1.not_ge (sum_nonpos hall)
  obtain ⟨i₃, hi₃_mem, hprod3⟩ : ∃ i₃ ∈ Icc (0 : ℤ) (m : ℤ), 0 < A i₃ * B ((k₃ : ℤ) - i₃) := by
    by_contra! hall; exact hc3.not_ge (sum_nonpos hall)
  have hAi1 : 0 < A i₁ := pos_of_mul_pos_left hprod1 (zeroExtendFin_nonneg hq0 _)
  have hBi1 : 0 < B ((k₁ : ℤ) - i₁) := pos_of_mul_pos_right hprod1 (zeroExtendFin_nonneg hp0 _)
  have hAi3 : 0 < A i₃ := pos_of_mul_pos_left hprod3 (zeroExtendFin_nonneg hq0 _)
  have hBi3 : 0 < B ((k₃ : ℤ) - i₃) := pos_of_mul_pos_right hprod3 (zeroExtendFin_nonneg hp0 _)
  let i₂ : ℤ :=
    if i₁ ≤ i₃ then min i₃ (i₁ + ((k₂ : ℤ) - (k₁ : ℤ)))
    else max i₃ (i₁ - ((k₂ : ℤ) - (k₁ : ℤ)))
  have hk12' : (k₁ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast (Fin.le_iff_val_le_val.mp hk12)
  have hk23' : (k₂ : ℤ) ≤ (k₃ : ℤ) := by exact_mod_cast (Fin.le_iff_val_le_val.mp hk23)
  have hi₂_mem : i₂ ∈ Icc (0 : ℤ) (m : ℤ) := by
    simp only [mem_Icc] at hi₁_mem hi₃_mem ⊢; dsimp [i₂]; split_ifs <;> omega
  have hAi2 : 0 < A i₂ := by
    dsimp [i₂]; split_ifs with hle
    · exact hp_noz.zeroExtendFin (by omega) (by omega) hAi1 hAi3
    · exact hp_noz.zeroExtendFin (by omega) (by omega) hAi3 hAi1
  have hBi2 : 0 < B ((k₂ : ℤ) - i₂) := by
    rcases le_total ((k₁ : ℤ) - i₁) ((k₃ : ℤ) - i₃) with hBle | hBge
    · refine hq_noz.zeroExtendFin ?_ ?_ hBi1 hBi3 <;> (dsimp [i₂]; split_ifs <;> omega)
    · refine hq_noz.zeroExtendFin ?_ ?_ hBi3 hBi1 <;> (dsimp [i₂]; split_ifs <;> omega)
  exact sum_pos' (fun i _ ↦ mul_nonneg (zeroExtendFin_nonneg hp0 _) (zeroExtendFin_nonneg hq0 _))
    ⟨i₂, hi₂_mem, mul_pos hAi2 hBi2⟩

end CauchyHelpers

/-- **Cauchy Convolution Stability of Log-Concave Polynomials**: if $p \in R[X]$ has log-concave
coefficients up to degree $m$ and $q \in R[X]$ has log-concave coefficients up to degree $n$ over a
linearly ordered integral domain $R$, then $p q$ has log-concave coefficients up to degree
$m + n$. -/
theorem HasLogConcaveCoeffsAt.mul {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {p q : R[X]} (hp : p.HasLogConcaveCoeffsAt m) (hq : q.HasLogConcaveCoeffsAt n) :
    (p * q).HasLogConcaveCoeffsAt (m + n) := by
  obtain ⟨hp_deg, hp0, hp_noz, hp_lc⟩ := hp
  obtain ⟨hq_deg, hq0, hq_noz, hq_lc⟩ := hq
  let A := zeroExtendFin (fun r : Fin (m + 1) ↦ p.coeff r)
  let B := zeroExtendFin (fun s : Fin (n + 1) ↦ q.coeff s)
  refine ⟨(degree_mul_le p q).trans (add_le_add hp_deg hq_deg), fun k ↦ ?_,
    hasNoInternalZerosFin_mul_coeffs hp_deg hq_deg hp0 hq0 hp_noz hq_noz, fun k _ ↦ ?_⟩
  · rw [coeff_mul_eq_sum_Icc_zeroExtendFin hp_deg hq_deg]
    exact sum_nonneg fun i _ ↦ mul_nonneg (zeroExtendFin_nonneg hp0 i) (zeroExtendFin_nonneg hq0 _)
  · dsimp only
    rw [coeff_mul_eq_sum_Icc_zeroExtendFin hp_deg hq_deg k,
      coeff_mul_eq_sum_Icc_zeroExtendFin hp_deg hq_deg (k + 1),
      coeff_mul_eq_sum_Icc_zeroExtendFin hp_deg hq_deg (k + 2),
      show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
      show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega]
    have hA_supp : ∀ z : ℤ, (z < 0 ∨ (m : ℤ) < z) → A z = 0 := by
      rintro z (hz | hz)
      · exact zeroExtendFin_of_neg _ hz
      · exact zeroExtendFin_of_le _ (by omega : ((m + 1 : ℕ) : ℤ) ≤ z)
    rw [← sub_nonneg, inv_sum_identity A B (k : ℤ) (m : ℤ) hA_supp]
    refine sum_nonneg fun x hx ↦ ?_
    rw [mem_filter] at hx
    have hB := hq_lc.zeroExtendFin_mul_le hq0 hq_noz
      (by omega : (k : ℤ) + 1 - x.2 ≤ (k : ℤ) + 1 - x.1)
    rw [show (k : ℤ) + 1 - x.2 - 1 = (k : ℤ) - x.2 by omega,
      show (k : ℤ) + 1 - x.1 + 1 = (k : ℤ) + 2 - x.1 by omega,
      mul_comm (B ((k : ℤ) + 1 - x.2)) (B ((k : ℤ) + 1 - x.1))] at hB
    exact mul_nonneg (sub_nonneg.mpr (hp_lc.zeroExtendFin_mul_le hp0 hp_noz hx.2))
      (sub_nonneg.mpr hB)

section LinearFactorULC

private lemma ulc_cleared_cross_minor {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} {b : Fin (m + 1) → R}
    (hb0 : ∀ i, 0 ≤ b i) (hb_noz : HasNoInternalZerosFin b) (hb_ulc : IsUltraLogConcaveFin b)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) :
    ((k + 2 : R) * (m + 1 - k : ℕ)) * (b ⟨k - 1, by omega⟩ * b ⟨k + 2, by omega⟩) ≤
      ((k : R) * (m - 1 - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 1, by omega⟩) := by
  have hcl := isUltraLogConcaveFin_iff_cleared.mp hb_ulc
  have h0 := hcl (k - 1) (by omega)
  have h1 := hcl k hk2
  have idx0 : (⟨k - 1 + 2, by omega⟩ : Fin (m + 1)) = ⟨k + 1, by omega⟩ :=
    Fin.ext (by simp only; omega)
  have idx1 : (⟨k - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ :=
    Fin.ext (by simp only; omega)
  have nat0 : (((k - 1 : ℕ) : R) + 2) = (k + 1 : R) := by
    exact_mod_cast (by omega : k - 1 + 2 = k + 1)
  have nat2 : (((k - 1 : ℕ) : R) + 1) = (k : R) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  rw [idx0, idx1, nat0, show m - (k - 1) = m + 1 - k by omega, nat2,
    show m + 1 - k - 1 = m - k by omega] at h0
  rw [show m - k - 1 = m - 1 - k by omega] at h1
  rcases eq_or_lt_of_le (hb0 ⟨k, by omega⟩) with hbk0 | hbk_pos
  · rcases eq_or_lt_of_le (hb0 ⟨k + 2, by omega⟩) with hbk2_0 | hbk2_pos
    · rw [← hbk0, ← hbk2_0, mul_zero, zero_mul, mul_zero, mul_zero]
    · have hbk_1_0 : b ⟨k - 1, by omega⟩ = 0 :=
        le_antisymm (le_of_not_gt fun hp ↦ ne_of_gt (hb_noz (i := ⟨k - 1, by omega⟩)
          (j := ⟨k, by omega⟩) (k := ⟨k + 2, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
          (Fin.mk_le_mk.mpr (by omega)) hp hbk2_pos) hbk0.symm) (hb0 _)
      rw [hbk_1_0, ← hbk0, zero_mul, zero_mul, mul_zero, mul_zero]
  · rcases eq_or_lt_of_le (hb0 ⟨k + 1, by omega⟩) with hbk1_0 | hbk1_pos
    · rcases eq_or_lt_of_le (hb0 ⟨k + 2, by omega⟩) with hbk2_0 | hbk2_pos
      · rw [← hbk2_0, ← hbk1_0, mul_zero, mul_zero, mul_zero, mul_zero]
      · exact absurd hbk1_0.symm (ne_of_gt (hb_noz (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩)
          (k := ⟨k + 2, by omega⟩) (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
          hbk_pos hbk2_pos))
    · have hpos_fac : (0 : R) < (k + 1 : R) * (m - k : ℕ) * b ⟨k + 1, by omega⟩ :=
        mul_pos (mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < m - k))) hbk1_pos
      have hmul0 := mul_le_mul_of_nonneg_right h0
        (mul_nonneg (by positivity : (0 : R) ≤ (k + 2 : R) * (m - k : ℕ)) (hb0 ⟨k + 2, by omega⟩))
      have hmul1 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by positivity : (0 : R) ≤ (k : R) * (m - k : ℕ)) (hb0 ⟨k, by omega⟩))
      refine le_of_mul_le_mul_left ?_ hpos_fac
      calc ((k + 1 : R) * (m - k : ℕ) * b ⟨k + 1, by omega⟩) *
            (((k + 2 : R) * (m + 1 - k : ℕ)) * (b ⟨k - 1, by omega⟩ * b ⟨k + 2, by omega⟩))
          = (((k + 1 : R) * (m + 1 - k : ℕ)) * (b ⟨k - 1, by omega⟩ * b ⟨k + 1, by omega⟩)) *
              (((k + 2 : R) * (m - k : ℕ)) * b ⟨k + 2, by omega⟩) := by ring
        _ ≤ (((k : R) * (m - k : ℕ)) * (b ⟨k, by omega⟩ ^ 2)) *
              (((k + 2 : R) * (m - k : ℕ)) * b ⟨k + 2, by omega⟩) := hmul0
        _ = ((k : R) * (m - k : ℕ) * b ⟨k, by omega⟩) *
              (((k + 2 : R) * (m - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩)) := by ring
        _ ≤ ((k : R) * (m - k : ℕ) * b ⟨k, by omega⟩) *
              (((k + 1 : R) * (m - 1 - k : ℕ)) * (b ⟨k + 1, by omega⟩ ^ 2)) := hmul1
        _ = ((k + 1 : R) * (m - k : ℕ) * b ⟨k + 1, by omega⟩) *
              (((k : R) * (m - 1 - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 1, by omega⟩)) := by ring

private lemma linear_factor_hasLogConcaveCoeffsAt_one {R : Type*} [CommSemiring R] [Preorder R]
    {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (C u * X + C v).HasLogConcaveCoeffsAt 1 := by
  have hdeg : (C u * X + C v).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    degree_add_le_of_degree_le
      ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le))
      (degree_C_le.trans (by decide : (0 : WithBot ℕ) ≤ 1))
  refine ⟨hdeg, fun i ↦ ?_, fun i j k hij hjk hai hak ↦ ?_, isLogConcaveFin_of_le_two le_rfl _⟩
  · fin_cases i <;> [simpa using hv; simpa using hu]
  · fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | exact hai | exact hak | exact absurd hij (by decide) |
      exact absurd hjk (by decide)

private lemma coeff_linear_mul {R : Type*} [CommRing R] {m : ℕ} {p : R[X]}
    (hp : p.degree ≤ m) (u v : R) (r : ℕ) :
    ((C u * X + C v) * p).coeff r =
      v * zeroExtendFin (fun i : Fin (m + 1) ↦ p.coeff i) (r : ℤ) +
        u * zeroExtendFin (fun i : Fin (m + 1) ↦ p.coeff i) ((r : ℤ) - 1) := by
  rcases r with _ | k
  · have hz0 : zeroExtendFin (fun i : Fin (m + 1) ↦ p.coeff i) ((0 : ℕ) : ℤ) = p.coeff 0 :=
      zeroExtendFin_natCast _ (Nat.zero_lt_succ m)
    rw [hz0, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_add,
      coeff_C_mul, zeroExtendFin_of_neg _ (by omega : ((0 : ℕ) : ℤ) - 1 < 0), mul_zero, add_zero]
  · rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul, add_comm,
      coeff_eq_zeroExtendFin hp ((k + 1 : ℕ) : ℤ),
      ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h, Int.natAbs_natCast,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, coeff_eq_zeroExtendFin hp (k : ℤ),
      ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h, Int.natAbs_natCast]

end LinearFactorULC

/-- **Linear-Factor Stability of Ultra-Log-Concavity**: if $p \in R[X]$ has ultra-log-concave
coefficients of order $m$ over a linearly ordered integral domain $R$ and $u, v \ge 0$, then
$(u X + v) p$ has ultra-log-concave coefficients of order $m + 1$. -/
theorem HasUltraLogConcaveCoeffsAt.mul_linear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} {p : R[X]} (hp : p.HasUltraLogConcaveCoeffsAt m)
    {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((C u * X + C v) * p).HasUltraLogConcaveCoeffsAt (m + 1) := by
  have hlc_prod : ((C u * X + C v) * p).HasLogConcaveCoeffsAt (1 + m) :=
    (linear_factor_hasLogConcaveCoeffsAt_one hu hv).mul hp.hasLogConcaveCoeffsAt
  rw [Nat.add_comm 1 m] at hlc_prod
  obtain ⟨hp_deg, hp0, hp_noz, hp_ulc⟩ := hp
  refine ⟨hlc_prod.1, hlc_prod.2.1, hlc_prod.2.2.1, isUltraLogConcaveFin_iff_cleared.mpr ?_⟩
  intro k hk
  let b : Fin (m + 1) → R := fun i ↦ p.coeff i
  change ((k + 2 : R) * (m + 1 - k : ℕ)) *
      (((C u * X + C v) * p).coeff k * ((C u * X + C v) * p).coeff (k + 2)) ≤
    ((k + 1 : R) * (m + 1 - k - 1 : ℕ)) * (((C u * X + C v) * p).coeff (k + 1) ^ 2)
  rw [coeff_linear_mul hp_deg u v k, coeff_linear_mul hp_deg u v (k + 1),
    coeff_linear_mul hp_deg u v (k + 2), show m + 1 - k - 1 = m - k by omega]
  have heq1 : zeroExtendFin b (((k + 1 : ℕ) : ℤ) - 1) = zeroExtendFin b (k : ℤ) := by
    congr 1; omega
  have heq2 : zeroExtendFin b (((k + 2 : ℕ) : ℤ) - 1) = zeroExtendFin b ((k + 1 : ℕ) : ℤ) := by
    congr 1; omega
  change ((k + 2 : R) * (m + 1 - k : ℕ)) *
      ((v * zeroExtendFin b (k : ℤ) + u * zeroExtendFin b ((k : ℤ) - 1)) *
        (v * zeroExtendFin b ((k + 2 : ℕ) : ℤ) + u * zeroExtendFin b (((k + 2 : ℕ) : ℤ) - 1))) ≤
    ((k + 1 : R) * (m - k : ℕ)) *
      ((v * zeroExtendFin b ((k + 1 : ℕ) : ℤ) + u * zeroExtendFin b (((k + 1 : ℕ) : ℤ) - 1)) ^ 2)
  rw [heq1, heq2]
  set a_1 : R := zeroExtendFin b ((k : ℤ) - 1)
  set a0 : R := zeroExtendFin b (k : ℤ)
  set a1 : R := zeroExtendFin b ((k + 1 : ℕ) : ℤ)
  set a2 : R := zeroExtendFin b ((k + 2 : ℕ) : ℤ)
  have ha0_eq : a0 = b ⟨k, by omega⟩ := zeroExtendFin_natCast b (by omega)
  have ha1_eq : a1 = b ⟨k + 1, by omega⟩ := zeroExtendFin_natCast b (by omega)
  let D1 : R := (k + 1 : R) * (m - 1 - k : ℕ) * (a1 ^ 2) - (k + 2 : R) * (m - k : ℕ) * (a0 * a2)
  let D0 : R := (k : R) * (m - k : ℕ) * (a0 ^ 2) - (k + 1 : R) * (m + 1 - k : ℕ) * (a_1 * a1)
  let Dc : R := (k : R) * (m - 1 - k : ℕ) * (a0 * a1) - (k + 2 : R) * (m + 1 - k : ℕ) * (a_1 * a2)
  let S : R := ((k + 1 : R) * v * a1 - (m - k : ℕ) * u * a0) ^ 2
  have hD1 : 0 ≤ D1 := by
    dsimp [D1]; by_cases hkm : k + 2 ≤ m
    · have hstep := (isUltraLogConcaveFin_iff_cleared.mp hp_ulc) k hkm
      rw [show m - k - 1 = m - 1 - k by omega] at hstep
      rw [ha0_eq, ha1_eq, show a2 = b ⟨k + 2, by omega⟩ from zeroExtendFin_natCast b (by omega)]
      exact sub_nonneg.mpr hstep
    · rw [show a2 = 0 from zeroExtendFin_of_le b (by omega : ((m + 1 : ℕ) : ℤ) ≤ _),
        show m - 1 - k = 0 by omega]; simp
  have hD0 : 0 ≤ D0 := by
    dsimp [D0]; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [show a_1 = 0 from zeroExtendFin_of_neg b (by omega : ((0 : ℕ) : ℤ) - 1 < 0)]; simp
    · have ha_1_eq : a_1 = b ⟨k - 1, by omega⟩ := by
        dsimp [a_1]; rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega]
        exact zeroExtendFin_natCast b (by omega)
      have hstep := (isUltraLogConcaveFin_iff_cleared.mp hp_ulc) (k - 1) (by omega)
      have nat1 : (((k - 1 : ℕ) : R) + 2) = (k + 1 : R) := by
        exact_mod_cast (by omega : k - 1 + 2 = k + 1)
      have nat3 : (((k - 1 : ℕ) : R) + 1) = (k : R) := by
        exact_mod_cast (by omega : k - 1 + 1 = k)
      rw [show (⟨k - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ from
          Fin.ext (by simp only; omega),
        show (⟨k - 1 + 2, by omega⟩ : Fin (m + 1)) = ⟨k + 1, by omega⟩ from
          Fin.ext (by simp only; omega),
        nat1, show m - (k - 1) = m + 1 - k by omega, nat3,
        show m + 1 - k - 1 = m - k by omega] at hstep
      rw [ha_1_eq, ha0_eq, ha1_eq]; exact sub_nonneg.mpr hstep
  have hDc : 0 ≤ Dc := by
    dsimp [Dc]; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [show a_1 = 0 from zeroExtendFin_of_neg b (by omega : ((0 : ℕ) : ℤ) - 1 < 0)]; simp
    · by_cases hkm : k + 2 ≤ m
      · have ha_1_eq : a_1 = b ⟨k - 1, by omega⟩ := by
          dsimp [a_1]; rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega]
          exact zeroExtendFin_natCast b (by omega)
        rw [ha_1_eq, ha0_eq, ha1_eq,
          show a2 = b ⟨k + 2, by omega⟩ from zeroExtendFin_natCast b (by omega)]
        exact sub_nonneg.mpr (ulc_cleared_cross_minor hp0 hp_noz hp_ulc hk_pos hkm)
      · rw [show a2 = 0 from zeroExtendFin_of_le b (by omega : ((m + 1 : ℕ) : ℤ) ≤ _),
          show m - 1 - k = 0 by omega]; simp
  have hpos_fac : (0 : R) < (k + 1 : R) * (m - k : ℕ) :=
    mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < m - k))
  have hcast_m1 : ((m + 1 - k : ℕ) : R) = (m - k : ℕ) + 1 := by
    exact_mod_cast (by omega : m + 1 - k = (m - k) + 1)
  have hident : ((k + 1 : R) * (m - k : ℕ)) *
      (((k + 1 : R) * (m - k : ℕ)) * ((v * a1 + u * a0) ^ 2) -
        ((k + 2 : R) * (m + 1 - k : ℕ)) * ((v * a0 + u * a_1) * (v * a2 + u * a1))) =
      (k + 1 : R) * (m + 1 - k : ℕ) * (v ^ 2) * D1 +
        (k + 2 : R) * (m - k : ℕ) * (u ^ 2) * D0 +
        (k + 1 : R) * (m - k : ℕ) * (u * v) * Dc + S := by
    dsimp [D1, D0, Dc, S]; by_cases hkm : k + 2 ≤ m
    · have hcm2 : ((m - k : ℕ) : R) = ((m - 1 - k : ℕ) : R) + 1 := by
        exact_mod_cast (by omega : m - k = (m - 1 - k) + 1)
      rw [hcast_m1, hcm2]; ring
    · rw [show a2 = 0 from zeroExtendFin_of_le b (by omega : ((m + 1 : ℕ) : ℤ) ≤ _),
        show m - k = 1 by omega, show m - 1 - k = 0 by omega, show m + 1 - k = 2 by omega]
      push_cast; ring
  have hnonneg_rhs : 0 ≤ (k + 1 : R) * (m + 1 - k : ℕ) * (v ^ 2) * D1 +
      (k + 2 : R) * (m - k : ℕ) * (u ^ 2) * D0 +
      (k + 1 : R) * (m - k : ℕ) * (u * v) * Dc + S :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) hD1)
      (mul_nonneg (by positivity) hD0))
      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hu hv)) hDc)) (sq_nonneg _)
  rw [← sub_nonneg]
  exact nonneg_of_mul_nonneg_right (hident.symm ▸ hnonneg_rhs) hpos_fac

/-- The constant polynomial $1 \in R[X]$ has ultra-log-concave coefficients of order $0$. -/
theorem hasUltraLogConcaveCoeffsAt_zero_one {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] : (1 : R[X]).HasUltraLogConcaveCoeffsAt 0 := by
  refine ⟨degree_one_le, fun i ↦ ?_, fun i _ _ _ _ hi _ ↦ ?_,
    isUltraLogConcaveFin_of_le_one (Nat.zero_le 1) _⟩
  · fin_cases i; simp
  · fin_cases i; simpa using hi

/-- **Ultra-Log-Concavity of Nonnegative Split Polynomials**: any product
$\prod_{s \in \mathrm{Fin}\, d} (u_s X + v_s) \in R[X]$ with $u_s, v_s \ge 0$ over a linearly
ordered integral domain has ultra-log-concave coefficients of order $d$. -/
theorem hasUltraLogConcaveCoeffsAt_prod_linear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (d : ℕ) (u v : Fin d → R) (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s) :
    (∏ s : Fin d, (C (u s) * X + C (v s))).HasUltraLogConcaveCoeffsAt d := by
  induction d with
  | zero => rw [Fin.prod_univ_zero]; exact hasUltraLogConcaveCoeffsAt_zero_one
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, mul_comm]
    exact (ih (fun s ↦ u s.castSucc) (fun s ↦ v s.castSucc)
      (fun s ↦ hu s.castSucc) (fun s ↦ hv s.castSucc)).mul_linear
      (hu (Fin.last m)) (hv (Fin.last m))

/-- Every product $\prod_{s \in \mathrm{Fin}\, d} (u_s X + v_s) \in R[X]$ with $u_s, v_s \ge 0$ over
a linearly ordered integral domain has log-concave coefficients up to degree $d$. -/
theorem hasLogConcaveCoeffsAt_prod_linear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (d : ℕ) (u v : Fin d → R) (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s) :
    (∏ s : Fin d, (C (u s) * X + C (v s))).HasLogConcaveCoeffsAt d :=
  (hasUltraLogConcaveCoeffsAt_prod_linear d u v hu hv).hasLogConcaveCoeffsAt

/-- The coefficient tuple $(c_0, \dots, c_d)$ of any nonnegative split polynomial
$\prod_{s \in \mathrm{Fin}\, d} (u_s X + v_s) \in R[X]$ ($u_s, v_s \ge 0$) is unimodal. -/
theorem isUnimodalFin_prod_linear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (d : ℕ) (u v : Fin d → R) (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ (∏ s : Fin d, (C (u s) * X + C (v s))).coeff i) := by
  obtain ⟨_, hc0, hc_noz, hc_lc⟩ := hasLogConcaveCoeffsAt_prod_linear d u v hu hv
  exact hc_lc.isUnimodalFin (Nat.succ_pos d) hc0 hc_noz

/-- Degree-$2$ positive witness for `Polynomial.HasUltraLogConcaveCoeffsAt` over $\mathbb{Z}$. -/
theorem exists_nontrivial_hasUltraLogConcaveCoeffsAt :
    ∃ p : ℤ[X], Nontrivial ℤ[X] ∧ p.HasUltraLogConcaveCoeffsAt 2 :=
  ⟨∏ _ : Fin 2, (C (1 : ℤ) * X + C 1), inferInstance,
    hasUltraLogConcaveCoeffsAt_prod_linear 2 _ _ (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)⟩

/-- Degree-$2$ negative witness for `Polynomial.HasUltraLogConcaveCoeffsAt` over $\mathbb{Z}$. -/
theorem exists_nontrivial_not_hasUltraLogConcaveCoeffsAt :
    ∃ p : ℤ[X], Nontrivial ℤ[X] ∧ ¬ p.HasUltraLogConcaveCoeffsAt 2 := by
  refine ⟨X ^ 2 + X + 1, inferInstance, fun h ↦ ?_⟩
  have h0 := h.2.2.2 0 (le_refl 2); norm_num [Nat.choose, coeff_one, coeff_X] at h0

/-- Degree-$2$ positive witness for `Polynomial.HasLogConcaveCoeffsAt` over $\mathbb{Z}$. -/
theorem exists_nontrivial_hasLogConcaveCoeffsAt :
    ∃ p : ℤ[X], Nontrivial ℤ[X] ∧ p.HasLogConcaveCoeffsAt 2 :=
  ⟨∏ _ : Fin 2, (C (1 : ℤ) * X + C 1), inferInstance,
    hasLogConcaveCoeffsAt_prod_linear 2 _ _ (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)⟩

/-- Degree-$2$ negative witness for `Polynomial.HasLogConcaveCoeffsAt` over $\mathbb{Z}$. -/
theorem exists_nontrivial_not_hasLogConcaveCoeffsAt :
    ∃ p : ℤ[X], Nontrivial ℤ[X] ∧ ¬ p.HasLogConcaveCoeffsAt 2 := by
  refine ⟨X ^ 2 + 1, inferInstance, fun h ↦ ?_⟩
  have h0 := h.2.2.2 0 (by omega); norm_num [coeff_one] at h0

end Polynomial
