module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Aperiodic Autocorrelation, Golay Merit Factor, Skew-Symmetry, and LABS Symmetries

This module develops the algebraic and combinatorial theory of finite sequences under Golay's
aperiodic autocorrelation, sidelobe energy, merit factor, skew-symmetric sieving, and the
eight-element dihedral/complement symmetry group of the Low Autocorrelation Binary Sequence (LABS)
problem:

1. **Aperiodic autocorrelation, sidelobe energy, and Golay merit factor**:
   `CodingTheory.aperiodicAutocorr`, `CodingTheory.sidelobeEnergy`, `CodingTheory.IsBinarySeq`,
   and `CodingTheory.golayMeritFactor`, including mainlobe evaluation $C_0(x) = n$ on binary
   words, terminal sidelobe $C_{n-1}(x)^2 = 1$, and strict positivity $\mathbb{E}(x) \ge 1$ and
   $\mathrm{MF}(x) > 0$ for all binary sequences of length $n \ge 2$.
2. **Golay skew-symmetric sequences and vanishing odd-lag sidelobes**:
   `CodingTheory.IsSkewSymmetricSeq`, coordinate reflection formula
   `CodingTheory.IsSkewSymmetricSeq.apply_sub_one_sub`, and Golay's theorem
   `CodingTheory.IsSkewSymmetricSeq.aperiodicAutocorr_eq_zero_of_odd` establishing $C_u(x) = 0$
   for every odd lag $u$ over any characteristic-zero commutative ring with no zero divisors.
3. **Energy-preserving LABS symmetries and Burnside/Losanitsch orbit count**:
   reversal `CodingTheory.seqRev`, negation `CodingTheory.seqNeg`, alternating negation
   `CodingTheory.seqAltNeg`, invariance of sidelobe energy, merit factor, binary membership, and
   skew-symmetry, the generated permutation subgroup `CodingTheory.labsSymmetryGroup` of exact
   order $8$ for length $k \ge 2$, and the exact orbit count
   $2^{k-3} + 2^{\lfloor k/2 \rfloor - 2 + (k \bmod 2)}$ on binary words of length $k \ge 3$.
4. **Barker benchmark witness**: verification on the length-$5$ skew-symmetric Barker sequence
   $(1, 1, 1, -1, 1)$ with sidelobe energy $2$ and Golay merit factor $25/4$.

All results are proved under standard Lean axioms.

## Main declarations

* `CodingTheory.aperiodicAutocorr`, `CodingTheory.sidelobeEnergy`, `CodingTheory.IsBinarySeq`,
  `CodingTheory.golayMeritFactor`.
* `CodingTheory.one_le_sidelobeEnergy_of_isBinarySeq`,
  `CodingTheory.sidelobeEnergy_pos_of_isBinarySeq`,
  `CodingTheory.golayMeritFactor_pos_of_isBinarySeq`.
* `CodingTheory.IsSkewSymmetricSeq`, `CodingTheory.IsSkewSymmetricSeq.apply_sub_one_sub`,
  `CodingTheory.IsSkewSymmetricSeq.aperiodicAutocorr_eq_zero_of_odd`.
* `CodingTheory.seqRev`, `CodingTheory.seqNeg`, `CodingTheory.seqAltNeg`,
  `CodingTheory.labsSymmetryGroup`, `CodingTheory.card_labsSymmetryGroup`,
  `CodingTheory.card_orbits_labsSymmetryGroup`.
* `CodingTheory.barkerFiveSeq`, `CodingTheory.sidelobeEnergy_barkerFiveSeq`,
  `CodingTheory.golayMeritFactor_barkerFiveSeq`.

## References

* Miroslav Dimitrov, *New Classes of Binary Sequences with High Merit Factor*, arXiv:2206.12070
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace CodingTheory

/-! ### 1. Aperiodic Autocorrelation, Sidelobe Energy, and Golay Merit Factor -/

section Autocorrelation

/-- The aperiodic autocorrelation $C_u(x) = \sum_{j=0}^{n-u-1} x_j x_{j+u}$ of a finite sequence
$x \in R^n$ at nonnegative lag $u \in \mathbb{N}$ (equal to $0$ when $u \ge n$). -/
def aperiodicAutocorr {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (u : ℕ) : R :=
  ∑ j : Fin (n - u), x ⟨j.val, by omega⟩ * x ⟨j.val + u, by omega⟩

theorem aperiodicAutocorr_def {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    aperiodicAutocorr x =
      fun u ↦ ∑ j : Fin (n - u), x ⟨j.val, by omega⟩ * x ⟨j.val + u, by omega⟩ := by
  rfl

theorem aperiodicAutocorr_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (u : ℕ) :
    aperiodicAutocorr x u =
      ∑ j : Fin (n - u), x ⟨j.val, by omega⟩ * x ⟨j.val + u, by omega⟩ := by
  rfl

/-- At lag $0$, the mainlobe $C_0(x)$ equals $\sum_{j=0}^{n-1} x_j^2$. -/
@[simp]
theorem aperiodicAutocorr_zero {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    aperiodicAutocorr x 0 = ∑ j : Fin n, x j * x j := by
  simp [aperiodicAutocorr_apply]

/-- For lags $u \ge n$, the aperiodic autocorrelation vanishes. -/
@[simp]
theorem aperiodicAutocorr_of_le {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) {u : ℕ}
    (hu : n ≤ u) : aperiodicAutocorr x u = 0 := by
  have h0 : n - u = 0 := Nat.sub_eq_zero_of_le hu
  rw [aperiodicAutocorr_apply]
  exact Finset.sum_eq_zero fun j _ ↦ (Fin.elim0 (h0 ▸ j))

/-- For $n \ge 1$, the terminal autocorrelation $C_{n-1}(x)$ equals $x_0 x_{n-1}$. -/
theorem aperiodicAutocorr_sub_one {n : ℕ} {R : Type*} [Semiring R] (hn : 1 ≤ n)
    (x : Fin n → R) :
    aperiodicAutocorr x (n - 1) = x ⟨0, by omega⟩ * x ⟨n - 1, by omega⟩ := by
  rw [aperiodicAutocorr_apply]
  have hsub : n - (n - 1) = 1 := by omega
  let e : Fin 1 ≃ Fin (n - (n - 1)) := finCongr hsub.symm
  rw [← Equiv.sum_comp e]
  simp [e]

/-- The sidelobe energy $\mathbb{E}(x) = \sum_{u=1}^{n-1} C_u(x)^2$ of a finite sequence
$x \in R^n$. -/
def sidelobeEnergy {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) : R :=
  ∑ u ∈ Finset.Ico 1 n, aperiodicAutocorr x u ^ 2

theorem sidelobeEnergy_def {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    sidelobeEnergy x = ∑ u ∈ Finset.Ico 1 n, aperiodicAutocorr x u ^ 2 := by
  rfl

@[simp]
theorem sidelobeEnergy_zero_len {R : Type*} [Semiring R] (x : Fin 0 → R) :
    sidelobeEnergy x = 0 := by
  simp [sidelobeEnergy_def]

@[simp]
theorem sidelobeEnergy_one_len {R : Type*} [Semiring R] (x : Fin 1 → R) :
    sidelobeEnergy x = 0 := by
  simp [sidelobeEnergy_def]

/-- Over a linearly ordered commutative ring, the sidelobe energy is always nonnegative. -/
theorem sidelobeEnergy_nonneg {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (x : Fin n → R) : 0 ≤ sidelobeEnergy x := by
  rw [sidelobeEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Predicate stating that every entry of $x \in R^n$ lies in $\{1, -1\}$. -/
def IsBinarySeq {n : ℕ} {R : Type*} [One R] [Neg R] (x : Fin n → R) : Prop :=
  ∀ i : Fin n, x i = 1 ∨ x i = -1

theorem isBinarySeq_def {n : ℕ} {R : Type*} [One R] [Neg R] (x : Fin n → R) :
    IsBinarySeq x = ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  rfl

theorem isBinarySeq_iff {n : ℕ} {R : Type*} [One R] [Neg R] {x : Fin n → R} :
    IsBinarySeq x ↔ ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  rfl

/-- Every coordinate of a binary sequence squares to $1$. -/
theorem IsBinarySeq.mul_self {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsBinarySeq x) (i : Fin n) : x i * x i = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- Every coordinate of a binary sequence has square $1$. -/
theorem IsBinarySeq.sq_eq_one {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsBinarySeq x) (i : Fin n) : x i ^ 2 = 1 := by
  rw [sq, hx.mul_self i]

/-- The mainlobe $C_0(x)$ of a binary sequence of length $n$ equals $n$. -/
theorem aperiodicAutocorr_zero_of_isBinarySeq {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsBinarySeq x) : aperiodicAutocorr x 0 = (n : R) := by
  rw [aperiodicAutocorr_zero]
  simp [hx.mul_self]

/-- For a binary sequence of length $n \ge 1$, the terminal sidelobe squares to $1$. -/
theorem aperiodicAutocorr_sub_one_sq_of_isBinarySeq {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) {x : Fin n → R} (hx : IsBinarySeq x) :
    aperiodicAutocorr x (n - 1) ^ 2 = 1 := by
  rw [aperiodicAutocorr_sub_one hn, mul_pow, hx.sq_eq_one, hx.sq_eq_one, one_mul]

/-- Every binary sequence of length $n \ge 2$ over a linearly ordered commutative ring has
sidelobe energy at least $1$. -/
theorem one_le_sidelobeEnergy_of_isBinarySeq {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) {x : Fin n → R} (hx : IsBinarySeq x) :
    1 ≤ sidelobeEnergy x := by
  rw [sidelobeEnergy_def]
  have hmem : n - 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    (1 : R) = aperiodicAutocorr x (n - 1) ^ 2 :=
      (aperiodicAutocorr_sub_one_sq_of_isBinarySeq (by omega) hx).symm
    _ ≤ ∑ u ∈ Finset.Ico 1 n, aperiodicAutocorr x u ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem

/-- Every binary sequence of length $n \ge 2$ over a linearly ordered commutative ring has
strictly positive sidelobe energy. -/
theorem sidelobeEnergy_pos_of_isBinarySeq {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) {x : Fin n → R} (hx : IsBinarySeq x) :
    0 < sidelobeEnergy x :=
  lt_of_lt_of_le zero_lt_one (one_le_sidelobeEnergy_of_isBinarySeq hn hx)

/-- Golay's merit factor $\mathrm{MF}(x) = \frac{n^2}{2\,\mathbb{E}(x)}$ of an integer sequence
$x \in \mathbb{Z}^n$. -/
noncomputable def golayMeritFactor {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  (n : ℝ) ^ 2 / (2 * (Int.cast (sidelobeEnergy x) : ℝ))

theorem golayMeritFactor_def {n : ℕ} (x : Fin n → ℤ) :
    golayMeritFactor x = (n : ℝ) ^ 2 / (2 * (Int.cast (sidelobeEnergy x) : ℝ)) := by
  rfl

/-- Every binary sequence of length $n \ge 2$ has strictly positive Golay merit factor, and its
denominator $2\,\mathbb{E}(x)$ is strictly positive. -/
theorem golayMeritFactor_pos_of_isBinarySeq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℤ}
    (hx : IsBinarySeq x) : 0 < golayMeritFactor x := by
  rw [golayMeritFactor_def]
  have hE : (0 : ℝ) < (Int.cast (sidelobeEnergy x) : ℝ) :=
    Int.cast_pos.mpr (sidelobeEnergy_pos_of_isBinarySeq hn hx)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

end Autocorrelation

/-! ### 2. Golay Skew-Symmetric Sequences and Vanishing Odd-Lag Autocorrelations -/

section SkewSymmetric

/-- Golay's skew-symmetry property on $x \in R^n$: the length $n = 2l + 1$ is odd and
$x_{l + i} = (-1)^i x_{l - i}$ for all $0 \le i \le l$ (where $l = \lfloor n / 2 \rfloor$). -/
def IsSkewSymmetricSeq {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) : Prop :=
  Odd n ∧ ∀ i : ℕ, (hi : n / 2 + i < n) →
    x ⟨n / 2 + i, hi⟩ = (-1 : R) ^ i * x ⟨n / 2 - i, by omega⟩

theorem isSkewSymmetricSeq_def {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    IsSkewSymmetricSeq x =
      (Odd n ∧ ∀ i : ℕ, (hi : n / 2 + i < n) →
        x ⟨n / 2 + i, hi⟩ = (-1 : R) ^ i * x ⟨n / 2 - i, by omega⟩) := by
  rfl

theorem isSkewSymmetricSeq_iff {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R} :
    IsSkewSymmetricSeq x ↔
      Odd n ∧ ∀ i : ℕ, (hi : n / 2 + i < n) →
        x ⟨n / 2 + i, hi⟩ = (-1 : R) ^ i * x ⟨n / 2 - i, by omega⟩ := by
  rfl

private lemma neg_one_pow_mul_neg_one_pow_eq_one {R : Type*} [Ring R] (a : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_parity_eq {R : Type*} [Ring R] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  have ha : (-1 : R) ^ a = (-1 : R) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hb : (-1 : R) ^ b = (-1 : R) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [ha, hb, h]

/-- Uniform reflection identity for skew-symmetric sequences: if $x \in R^n$ is skew-symmetric,
then $x_{n - 1 - k} = (-1)^{\lfloor n/2 \rfloor + k} x_k$ for all $0 \le k < n$. -/
theorem IsSkewSymmetricSeq.apply_sub_one_sub {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsSkewSymmetricSeq x) {k : ℕ} (hk : k < n) :
    x ⟨n - 1 - k, by omega⟩ = (-1 : R) ^ (n / 2 + k) * x ⟨k, hk⟩ := by
  rcases hx with ⟨⟨l, rfl⟩, hrel⟩
  have hl : (2 * l + 1) / 2 = l := by omega
  by_cases hkl : k ≤ l
  · have hi : (2 * l + 1) / 2 + (l - k) < 2 * l + 1 := by omega
    have h1 := hrel (l - k) hi
    have idx1 : (⟨(2 * l + 1) / 2 + (l - k), hi⟩ : Fin (2 * l + 1)) =
        ⟨2 * l + 1 - 1 - k, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have idx2 : (⟨(2 * l + 1) / 2 - (l - k), by omega⟩ : Fin (2 * l + 1)) = ⟨k, hk⟩ := by
      apply Fin.ext; dsimp; omega
    rw [idx1, idx2] at h1
    rw [h1, hl]
    congr 1
    exact neg_one_pow_parity_eq (by omega)
  · push Not at hkl
    have hi : (2 * l + 1) / 2 + (k - l) < 2 * l + 1 := by omega
    have h1 := hrel (k - l) hi
    have idx1 : (⟨(2 * l + 1) / 2 + (k - l), hi⟩ : Fin (2 * l + 1)) = ⟨k, hk⟩ := by
      apply Fin.ext; dsimp; omega
    have idx2 : (⟨(2 * l + 1) / 2 - (k - l), by omega⟩ : Fin (2 * l + 1)) =
        ⟨2 * l + 1 - 1 - k, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [idx1, idx2] at h1
    have hmul : (-1 : R) ^ (k - l) * x ⟨k, hk⟩ = x ⟨2 * l + 1 - 1 - k, by omega⟩ := by
      rw [h1, ← mul_assoc, neg_one_pow_mul_neg_one_pow_eq_one, one_mul]
    rw [← hmul, hl]
    congr 1
    exact neg_one_pow_parity_eq (by omega)

/-- Characterization of skew-symmetry on odd-length sequences by the uniform reflection identity
$x_{n - 1 - k} = (-1)^{\lfloor n/2 \rfloor + k} x_k$. -/
theorem isSkewSymmetricSeq_iff_apply_sub_one_sub {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R} :
    IsSkewSymmetricSeq x ↔
      Odd n ∧ ∀ k : ℕ, (hk : k < n) →
        x ⟨n - 1 - k, by omega⟩ = (-1 : R) ^ (n / 2 + k) * x ⟨k, hk⟩ := by
  refine ⟨fun hx ↦ ⟨hx.1, fun k hk ↦ hx.apply_sub_one_sub hk⟩, ?_⟩
  rintro ⟨⟨l, rfl⟩, h⟩
  refine ⟨⟨l, rfl⟩, fun i hi ↦ ?_⟩
  have hl : (2 * l + 1) / 2 = l := by omega
  have hil : i ≤ l := by omega
  have hk : l - i < 2 * l + 1 := by omega
  have h1 := h (l - i) hk
  have idx1 : (⟨2 * l + 1 - 1 - (l - i), by omega⟩ : Fin (2 * l + 1)) =
      ⟨(2 * l + 1) / 2 + i, hi⟩ := by
    apply Fin.ext; dsimp; omega
  have idx2 : (⟨l - i, hk⟩ : Fin (2 * l + 1)) = ⟨(2 * l + 1) / 2 - i, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [idx1, idx2] at h1
  rw [h1]
  congr 1
  exact neg_one_pow_parity_eq (by omega)

/-- Golay's theorem on skew-symmetric sequences: over any characteristic-zero commutative ring $R$
with no zero divisors (in particular $\mathbb{Z}$ and $\mathbb{R}$), all odd-lag aperiodic
autocorrelations $C_u(x)$ of a skew-symmetric sequence vanish. -/
theorem IsSkewSymmetricSeq.aperiodicAutocorr_eq_zero_of_odd {n : ℕ} {R : Type*} [CommRing R]
    [NoZeroDivisors R] [CharZero R] {x : Fin n → R} (hx : IsSkewSymmetricSeq x) {u : ℕ}
    (hu : Odd u) : aperiodicAutocorr x u = 0 := by
  by_cases hlt : n ≤ u
  · exact aperiodicAutocorr_of_le x hlt
  push Not at hlt
  rcases hx.1 with ⟨l, hnl⟩
  rcases hu with ⟨m, rfl⟩
  have hsum_neg : aperiodicAutocorr x (2 * m + 1) = -aperiodicAutocorr x (2 * m + 1) := by
    rw [aperiodicAutocorr_apply]
    let revIdx : Fin (n - (2 * m + 1)) ≃ Fin (n - (2 * m + 1)) := Fin.revPerm
    conv_lhs => rw [← Equiv.sum_comp revIdx]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : (revIdx j).val = n - (2 * m + 1) - (j.val + 1) := Fin.val_rev j
    have idxA : (⟨(revIdx j).val, by omega⟩ : Fin n) =
        ⟨n - 1 - (j.val + (2 * m + 1)), by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have idxB : (⟨(revIdx j).val + (2 * m + 1), by omega⟩ : Fin n) =
        ⟨n - 1 - j.val, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [idxA, idxB, hx.apply_sub_one_sub (by omega), hx.apply_sub_one_sub (by omega)]
    have hpar : (-1 : R) ^ (n / 2 + (j.val + (2 * m + 1))) * (-1 : R) ^ (n / 2 + j.val) = -1 := by
      rw [← pow_add]
      have hmod : (n / 2 + (j.val + (2 * m + 1)) + (n / 2 + j.val)) % 2 = 1 % 2 := by omega
      rw [neg_one_pow_parity_eq hmod, pow_one]
    calc
      ((-1 : R) ^ (n / 2 + (j.val + (2 * m + 1))) * x ⟨j.val + (2 * m + 1), by omega⟩) *
          ((-1 : R) ^ (n / 2 + j.val) * x ⟨j.val, by omega⟩)
        = ((-1 : R) ^ (n / 2 + (j.val + (2 * m + 1))) * (-1 : R) ^ (n / 2 + j.val)) *
            (x ⟨j.val, by omega⟩ * x ⟨j.val + (2 * m + 1), by omega⟩) := by ring
      _ = -(x ⟨j.val, by omega⟩ * x ⟨j.val + (2 * m + 1), by omega⟩) := by rw [hpar]; ring
  have htwo : (2 : R) * aperiodicAutocorr x (2 * m + 1) = 0 := by
    calc
      (2 : R) * aperiodicAutocorr x (2 * m + 1) =
          aperiodicAutocorr x (2 * m + 1) + aperiodicAutocorr x (2 * m + 1) := two_mul _
      _ = -aperiodicAutocorr x (2 * m + 1) + aperiodicAutocorr x (2 * m + 1) := by
          nth_rw 1 [hsum_neg]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left (OfNat.ofNat_ne_zero 2)

end SkewSymmetric

/-! ### 3. LABS Symmetry Operators and Burnside/Losanitsch Orbit Counting -/

section Symmetries

/-- Sequence reversal $(\delta_1(x))_i = x_{n - 1 - i}$. -/
def seqRev {n : ℕ} {R : Type*} (x : Fin n → R) : Fin n → R :=
  fun i ↦ x i.rev

theorem seqRev_def {n : ℕ} {R : Type*} (x : Fin n → R) :
    seqRev x = fun i ↦ x i.rev := by
  rfl

@[simp]
theorem seqRev_apply {n : ℕ} {R : Type*} (x : Fin n → R) (i : Fin n) :
    seqRev x i = x i.rev := by
  rfl

@[simp]
theorem seqRev_seqRev {n : ℕ} {R : Type*} (x : Fin n → R) :
    seqRev (seqRev x) = x := by
  ext i
  simp

/-- Sequence negation/complement $(\delta_2(x))_i = -x_i$. -/
def seqNeg {n : ℕ} {R : Type*} [Neg R] (x : Fin n → R) : Fin n → R :=
  fun i ↦ -x i

theorem seqNeg_def {n : ℕ} {R : Type*} [Neg R] (x : Fin n → R) :
    seqNeg x = fun i ↦ -x i := by
  rfl

@[simp]
theorem seqNeg_apply {n : ℕ} {R : Type*} [Neg R] (x : Fin n → R) (i : Fin n) :
    seqNeg x i = -x i := by
  rfl

@[simp]
theorem seqNeg_seqNeg {n : ℕ} {R : Type*} [InvolutiveNeg R] (x : Fin n → R) :
    seqNeg (seqNeg x) = x := by
  ext i
  simp

/-- Alternating coordinate negation $(\delta_3(x))_i = (-1)^i x_i$. -/
def seqAltNeg {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) : Fin n → R :=
  fun i ↦ (-1 : R) ^ i.val * x i

theorem seqAltNeg_def {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    seqAltNeg x = fun i ↦ (-1 : R) ^ i.val * x i := by
  rfl

@[simp]
theorem seqAltNeg_apply {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) (i : Fin n) :
    seqAltNeg x i = (-1 : R) ^ i.val * x i := by
  rfl

@[simp]
theorem seqAltNeg_seqAltNeg {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    seqAltNeg (seqAltNeg x) = x := by
  ext i
  simp only [seqAltNeg_apply, ← mul_assoc, neg_one_pow_mul_neg_one_pow_eq_one, one_mul]

/-- Reversal preserves every aperiodic autocorrelation value $C_u$. -/
@[simp]
theorem aperiodicAutocorr_seqRev {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) (u : ℕ) :
    aperiodicAutocorr (seqRev x) u = aperiodicAutocorr x u := by
  by_cases hlt : n ≤ u
  · rw [aperiodicAutocorr_of_le _ hlt, aperiodicAutocorr_of_le _ hlt]
  push Not at hlt
  rw [aperiodicAutocorr_apply, aperiodicAutocorr_apply]
  let e : Fin (n - u) ≃ Fin (n - u) := Fin.revPerm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (e j).val = n - u - (j.val + 1) := Fin.val_rev j
  have h1 : (⟨(e j).val, by omega⟩ : Fin n).rev = ⟨j.val + u, by omega⟩ := by
    apply Fin.ext; simp [Fin.val_rev, hj]; omega
  have h2 : (⟨(e j).val + u, by omega⟩ : Fin n).rev = ⟨j.val, by omega⟩ := by
    apply Fin.ext; simp [Fin.val_rev, hj]; omega
  simp only [seqRev_apply, h1, h2]
  exact mul_comm _ _

/-- Negation preserves every aperiodic autocorrelation value $C_u$. -/
@[simp]
theorem aperiodicAutocorr_seqNeg {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) (u : ℕ) :
    aperiodicAutocorr (seqNeg x) u = aperiodicAutocorr x u := by
  simp [aperiodicAutocorr_apply]

/-- Alternating negation multiplies $C_u(x)$ by $(-1)^u$. -/
theorem aperiodicAutocorr_seqAltNeg {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (u : ℕ) :
    aperiodicAutocorr (seqAltNeg x) u = (-1 : R) ^ u * aperiodicAutocorr x u := by
  rw [aperiodicAutocorr_apply, aperiodicAutocorr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [seqAltNeg_apply, pow_add]
  calc
    ((-1 : R) ^ j.val * x ⟨j.val, by omega⟩) *
        ((-1 : R) ^ j.val * (-1 : R) ^ u * x ⟨j.val + u, by omega⟩)
      = ((-1 : R) ^ j.val * (-1 : R) ^ j.val) * ((-1 : R) ^ u *
          (x ⟨j.val, by omega⟩ * x ⟨j.val + u, by omega⟩)) := by ring
    _ = (-1 : R) ^ u * (x ⟨j.val, by omega⟩ * x ⟨j.val + u, by omega⟩) := by
        rw [neg_one_pow_mul_neg_one_pow_eq_one, one_mul]

/-- Reversal preserves sidelobe energy. -/
@[simp]
theorem sidelobeEnergy_seqRev {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) :
    sidelobeEnergy (seqRev x) = sidelobeEnergy x := by
  simp [sidelobeEnergy_def]

/-- Negation preserves sidelobe energy. -/
@[simp]
theorem sidelobeEnergy_seqNeg {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    sidelobeEnergy (seqNeg x) = sidelobeEnergy x := by
  simp [sidelobeEnergy_def]

/-- Alternating negation preserves sidelobe energy. -/
@[simp]
theorem sidelobeEnergy_seqAltNeg {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    sidelobeEnergy (seqAltNeg x) = sidelobeEnergy x := by
  rw [sidelobeEnergy_def, sidelobeEnergy_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [aperiodicAutocorr_seqAltNeg, mul_pow, ← pow_mul, mul_comm u 2, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- Reversal preserves Golay merit factor. -/
@[simp]
theorem golayMeritFactor_seqRev {n : ℕ} (x : Fin n → ℤ) :
    golayMeritFactor (seqRev x) = golayMeritFactor x := by
  rw [golayMeritFactor_def, golayMeritFactor_def, sidelobeEnergy_seqRev]

/-- Negation preserves Golay merit factor. -/
@[simp]
theorem golayMeritFactor_seqNeg {n : ℕ} (x : Fin n → ℤ) :
    golayMeritFactor (seqNeg x) = golayMeritFactor x := by
  rw [golayMeritFactor_def, golayMeritFactor_def, sidelobeEnergy_seqNeg]

/-- Alternating negation preserves Golay merit factor. -/
@[simp]
theorem golayMeritFactor_seqAltNeg {n : ℕ} (x : Fin n → ℤ) :
    golayMeritFactor (seqAltNeg x) = golayMeritFactor x := by
  rw [golayMeritFactor_def, golayMeritFactor_def, sidelobeEnergy_seqAltNeg]

/-- Reversal preserves binary sequences. -/
theorem IsBinarySeq.seqRev {n : ℕ} {R : Type*} [One R] [Neg R] {x : Fin n → R}
    (hx : IsBinarySeq x) : IsBinarySeq (CodingTheory.seqRev x) :=
  fun i ↦ hx i.rev

/-- Negation preserves binary sequences. -/
theorem IsBinarySeq.seqNeg {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsBinarySeq x) : IsBinarySeq (CodingTheory.seqNeg x) := by
  intro i
  rcases hx i with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- Alternating negation preserves binary sequences. -/
theorem IsBinarySeq.seqAltNeg {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsBinarySeq x) : IsBinarySeq (CodingTheory.seqAltNeg x) := by
  intro i
  rcases Nat.even_or_odd i.val with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hp : (-1 : R) ^ i.val = 1 := by rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
    simpa [CodingTheory.seqAltNeg_apply, hp] using hx i
  · have hp : (-1 : R) ^ i.val = -1 := by
      rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rcases hx i with h | h
    · exact Or.inr (by simp [CodingTheory.seqAltNeg_apply, hp, h])
    · exact Or.inl (by simp [CodingTheory.seqAltNeg_apply, hp, h])

/-- Reversal preserves skew-symmetric sequences. -/
theorem IsSkewSymmetricSeq.seqRev {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsSkewSymmetricSeq x) : IsSkewSymmetricSeq (CodingTheory.seqRev x) := by
  rw [isSkewSymmetricSeq_iff_apply_sub_one_sub] at hx ⊢
  refine ⟨hx.1, fun k hk ↦ ?_⟩
  have hrev1 : (⟨n - 1 - k, by omega⟩ : Fin n).rev = ⟨k, hk⟩ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  have hrev2 : (⟨k, hk⟩ : Fin n).rev = ⟨n - 1 - k, by omega⟩ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  simp only [CodingTheory.seqRev_apply, hrev1, hrev2]
  rw [hx.2 k hk, ← mul_assoc, neg_one_pow_mul_neg_one_pow_eq_one, one_mul]

/-- Negation preserves skew-symmetric sequences. -/
theorem IsSkewSymmetricSeq.seqNeg {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsSkewSymmetricSeq x) : IsSkewSymmetricSeq (CodingTheory.seqNeg x) := by
  refine ⟨hx.1, fun i hi ↦ ?_⟩
  simp [CodingTheory.seqNeg_apply, hx.2 i hi]

/-- Alternating negation preserves skew-symmetric sequences. -/
theorem IsSkewSymmetricSeq.seqAltNeg {n : ℕ} {R : Type*} [Ring R] {x : Fin n → R}
    (hx : IsSkewSymmetricSeq x) : IsSkewSymmetricSeq (CodingTheory.seqAltNeg x) := by
  rw [isSkewSymmetricSeq_iff_apply_sub_one_sub] at hx ⊢
  rcases hx with ⟨⟨l, rfl⟩, hrel⟩
  refine ⟨⟨l, rfl⟩, fun k hk ↦ ?_⟩
  simp only [CodingTheory.seqAltNeg_apply, hrel k hk]
  have hpar : (-1 : R) ^ (2 * l + 1 - 1 - k) * (-1 : R) ^ ((2 * l + 1) / 2 + k) =
      (-1 : R) ^ ((2 * l + 1) / 2 + k) * (-1 : R) ^ k := by
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_parity_eq (by omega)
  rw [← mul_assoc, hpar, mul_assoc]

/-- Reversal as an involutive permutation of binary integer sequences of length $k$. -/
def seqRevPerm (k : ℕ) : Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x} where
  toFun x := ⟨seqRev x.val, x.property.seqRev⟩
  invFun x := ⟨seqRev x.val, x.property.seqRev⟩
  left_inv x := Subtype.ext (seqRev_seqRev x.val)
  right_inv x := Subtype.ext (seqRev_seqRev x.val)

@[simp]
theorem seqRevPerm_apply_val (k : ℕ) (x : {x : Fin k → ℤ // IsBinarySeq x}) :
    (seqRevPerm k x).val = seqRev x.val := by
  rfl

/-- Negation as an involutive permutation of binary integer sequences of length $k$. -/
def seqNegPerm (k : ℕ) : Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x} where
  toFun x := ⟨seqNeg x.val, x.property.seqNeg⟩
  invFun x := ⟨seqNeg x.val, x.property.seqNeg⟩
  left_inv x := Subtype.ext (seqNeg_seqNeg x.val)
  right_inv x := Subtype.ext (seqNeg_seqNeg x.val)

@[simp]
theorem seqNegPerm_apply_val (k : ℕ) (x : {x : Fin k → ℤ // IsBinarySeq x}) :
    (seqNegPerm k x).val = seqNeg x.val := by
  rfl

/-- Alternating negation as an involutive permutation of binary integer sequences of length $k$. -/
def seqAltNegPerm (k : ℕ) : Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x} where
  toFun x := ⟨seqAltNeg x.val, x.property.seqAltNeg⟩
  invFun x := ⟨seqAltNeg x.val, x.property.seqAltNeg⟩
  left_inv x := Subtype.ext (seqAltNeg_seqAltNeg x.val)
  right_inv x := Subtype.ext (seqAltNeg_seqAltNeg x.val)

@[simp]
theorem seqAltNegPerm_apply_val (k : ℕ) (x : {x : Fin k → ℤ // IsBinarySeq x}) :
    (seqAltNegPerm k x).val = seqAltNeg x.val := by
  rfl

/-- The LABS symmetry group $G_k \le \mathrm{Perm}(\{-1, 1\}^k)$ generated by reversal
$\delta_1$, complement $\delta_2$, and alternating complement $\delta_3$. -/
def labsSymmetryGroup (k : ℕ) : Subgroup (Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x}) :=
  Subgroup.closure {seqRevPerm k, seqNegPerm k, seqAltNegPerm k}

theorem labsSymmetryGroup_def (k : ℕ) :
    labsSymmetryGroup k = Subgroup.closure {seqRevPerm k, seqNegPerm k, seqAltNegPerm k} := by
  rfl

private def boolToSign (b : Bool) : ℤ :=
  if b then 1 else -1

private lemma boolToSign_isBinary (b : Bool) : boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp [boolToSign]

private lemma decide_boolToSign_eq_one (c : Bool) : decide (boolToSign c = 1) = c := by
  cases c <;> decide

private def binarySeqEquivBool (k : ℕ) :
    {x : Fin k → ℤ // IsBinarySeq x} ≃ (Fin k → Bool) where
  toFun x i := decide (x.val i = 1)
  invFun b := ⟨fun i ↦ boolToSign (b i), fun i ↦ boolToSign_isBinary (b i)⟩
  left_inv x := by
    ext i
    rcases x.property i with h | h <;> simp [boolToSign, h]
  right_inv b := by
    ext i
    exact decide_boolToSign_eq_one (b i)

private def labsElem (k : ℕ) (s a r : Bool) :
    Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x} :=
  (if s then seqNegPerm k else 1) * (if a then seqAltNegPerm k else 1) *
    (if r then seqRevPerm k else 1)

private lemma seqNegPerm_mul_self (k : ℕ) : seqNegPerm k * seqNegPerm k = 1 := by
  ext x i; simp [seqNegPerm]

private lemma seqAltNegPerm_mul_self (k : ℕ) : seqAltNegPerm k * seqAltNegPerm k = 1 := by
  ext x i
  change seqAltNeg (seqAltNeg x.val) i = x.val i
  rw [seqAltNeg_seqAltNeg]

private lemma seqRevPerm_mul_self (k : ℕ) : seqRevPerm k * seqRevPerm k = 1 := by
  ext x i; simp [seqRevPerm]

private lemma seqNegPerm_comm_seqAltNegPerm (k : ℕ) :
    seqNegPerm k * seqAltNegPerm k = seqAltNegPerm k * seqNegPerm k := by
  ext x i; simp [seqNegPerm, seqAltNegPerm]

private lemma seqNegPerm_comm_seqRevPerm (k : ℕ) :
    seqNegPerm k * seqRevPerm k = seqRevPerm k * seqNegPerm k := by
  ext x i; simp [seqNegPerm, seqRevPerm]

private lemma seqRevPerm_mul_seqAltNegPerm (k : ℕ) :
    seqRevPerm k * seqAltNegPerm k =
      (if Even k then seqNegPerm k else 1) * seqAltNegPerm k * seqRevPerm k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    ext x i
    simp only [hev, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply, seqRevPerm,
      seqAltNegPerm, seqNegPerm, Equiv.coe_fn_mk, seqRev_apply, seqAltNeg_apply, seqNeg_apply]
    by_cases hk0 : m + m = 0
    · exact Fin.elim0 (hk0 ▸ i)
    have hpar : (-1 : ℤ) ^ i.rev.val = -((-1 : ℤ) ^ i.val) := by
      have hr : i.rev.val = m + m - (i.val + 1) := Fin.val_rev i
      have hmod : (m + m - (i.val + 1)) % 2 = (i.val + 1) % 2 := by omega
      rw [hr, neg_one_pow_parity_eq hmod, pow_add, pow_one, mul_neg_one]
    rw [hpar, neg_mul]
  · have hnev : ¬ Even (2 * m + 1) := Nat.not_even_bit1 m
    ext x i
    simp only [hnev, ↓reduceIte, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, seqRevPerm,
      seqAltNegPerm, Equiv.coe_fn_mk, seqRev_apply, seqAltNeg_apply]
    have hpar : (-1 : ℤ) ^ i.rev.val = (-1 : ℤ) ^ i.val := by
      have hr : i.rev.val = 2 * m + 1 - (i.val + 1) := Fin.val_rev i
      rw [hr]
      exact neg_one_pow_parity_eq (by omega)
    rw [hpar]

private lemma mul_if_self {G : Type*} [Group G] (g : G) (hg : g * g = 1) (b : Bool) :
    g * (if b then g else 1) = if !b then g else 1 := by
  cases b <;> simp [hg]

private lemma left_mul_seqNegPerm_labsElem (k : ℕ) (s a r : Bool) :
    seqNegPerm k * labsElem k s a r = labsElem k (!s) a r := by
  simp only [labsElem]
  rw [← mul_assoc (seqNegPerm k), ← mul_assoc (seqNegPerm k),
    mul_if_self (seqNegPerm k) (seqNegPerm_mul_self k) s]

private lemma left_mul_seqAltNegPerm_labsElem (k : ℕ) (s a r : Bool) :
    seqAltNegPerm k * labsElem k s a r = labsElem k s (!a) r := by
  simp only [labsElem]
  have hcomm : seqAltNegPerm k * (if s then seqNegPerm k else 1) =
      (if s then seqNegPerm k else 1) * seqAltNegPerm k := by
    cases s <;> simp [seqNegPerm_comm_seqAltNegPerm]
  calc
    seqAltNegPerm k * ((if s then seqNegPerm k else 1) * (if a then seqAltNegPerm k else 1) *
        (if r then seqRevPerm k else 1))
      = (seqAltNegPerm k * (if s then seqNegPerm k else 1)) *
          (if a then seqAltNegPerm k else 1) * (if r then seqRevPerm k else 1) := by
          simp [mul_assoc]
    _ = (if s then seqNegPerm k else 1) *
          (seqAltNegPerm k * (if a then seqAltNegPerm k else 1)) *
          (if r then seqRevPerm k else 1) := by simp [hcomm, mul_assoc]
    _ = labsElem k s (!a) r := by
        rw [mul_if_self (seqAltNegPerm k) (seqAltNegPerm_mul_self k) a]; rfl

private lemma left_mul_seqRevPerm_labsElem (k : ℕ) (s a r : Bool) :
    ∃ s' a' r', seqRevPerm k * labsElem k s a r = labsElem k s' a' r' := by
  have hcomm_s : seqRevPerm k * (if s then seqNegPerm k else 1) =
      (if s then seqNegPerm k else 1) * seqRevPerm k := by
    cases s <;> simp [seqNegPerm_comm_seqRevPerm]
  cases a
  · refine ⟨s, false, !r, ?_⟩
    simp only [labsElem, Bool.false_eq_true, ↓reduceIte, mul_one]
    calc
      seqRevPerm k * ((if s then seqNegPerm k else 1) * (if r then seqRevPerm k else 1))
        = (seqRevPerm k * (if s then seqNegPerm k else 1)) *
            (if r then seqRevPerm k else 1) := by simp [mul_assoc]
      _ = (if s then seqNegPerm k else 1) *
            (seqRevPerm k * (if r then seqRevPerm k else 1)) := by simp [hcomm_s, mul_assoc]
      _ = (if s then seqNegPerm k else 1) * (if !r then seqRevPerm k else 1) := by
          rw [mul_if_self (seqRevPerm k) (seqRevPerm_mul_self k) r]
  · by_cases hev : Even k
    · refine ⟨!s, true, !r, ?_⟩
      simp only [labsElem, ↓reduceIte]
      have hite : (if Even k then seqNegPerm k else 1) = seqNegPerm k :=
        ite_eq_left_iff.mpr fun h ↦ absurd hev h
      calc
        seqRevPerm k * ((if s then seqNegPerm k else 1) * seqAltNegPerm k *
            (if r then seqRevPerm k else 1))
          = (if s then seqNegPerm k else 1) * (seqRevPerm k * seqAltNegPerm k) *
              (if r then seqRevPerm k else 1) := by
              calc
                seqRevPerm k * ((if s then seqNegPerm k else 1) * seqAltNegPerm k *
                    (if r then seqRevPerm k else 1))
                  = (seqRevPerm k * (if s then seqNegPerm k else 1)) * seqAltNegPerm k *
                      (if r then seqRevPerm k else 1) := by simp [mul_assoc]
                _ = (if s then seqNegPerm k else 1) * (seqRevPerm k * seqAltNegPerm k) *
                      (if r then seqRevPerm k else 1) := by simp [hcomm_s, mul_assoc]
        _ = ((if s then seqNegPerm k else 1) * seqNegPerm k) * seqAltNegPerm k *
              (seqRevPerm k * (if r then seqRevPerm k else 1)) := by
              rw [seqRevPerm_mul_seqAltNegPerm, hite]; simp [mul_assoc]
        _ = (if !s then seqNegPerm k else 1) * seqAltNegPerm k *
              (if !r then seqRevPerm k else 1) := by
              have hs : (if s then seqNegPerm k else 1) * seqNegPerm k =
                  if !s then seqNegPerm k else 1 := by
                cases s <;> simp [seqNegPerm_mul_self]
              rw [hs, mul_if_self (seqRevPerm k) (seqRevPerm_mul_self k) r]
    · refine ⟨s, true, !r, ?_⟩
      simp only [labsElem, ↓reduceIte]
      have hite : (if Even k then seqNegPerm k else 1) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hev
      calc
        seqRevPerm k * ((if s then seqNegPerm k else 1) * seqAltNegPerm k *
            (if r then seqRevPerm k else 1))
          = (seqRevPerm k * (if s then seqNegPerm k else 1)) * seqAltNegPerm k *
              (if r then seqRevPerm k else 1) := by simp [mul_assoc]
        _ = (if s then seqNegPerm k else 1) * (seqRevPerm k * seqAltNegPerm k) *
              (if r then seqRevPerm k else 1) := by simp [hcomm_s, mul_assoc]
        _ = (if s then seqNegPerm k else 1) * seqAltNegPerm k *
              (seqRevPerm k * (if r then seqRevPerm k else 1)) := by
              rw [seqRevPerm_mul_seqAltNegPerm, hite, one_mul]; simp [mul_assoc]
        _ = (if s then seqNegPerm k else 1) * seqAltNegPerm k *
              (if !r then seqRevPerm k else 1) := by
              rw [mul_if_self (seqRevPerm k) (seqRevPerm_mul_self k) r]

private lemma labsElem_mul_mem_range (k : ℕ) (s₁ a₁ r₁ s₂ a₂ r₂ : Bool) :
    ∃ s₃ a₃ r₃, labsElem k s₁ a₁ r₁ * labsElem k s₂ a₂ r₂ = labsElem k s₃ a₃ r₃ := by
  obtain ⟨s', a', r', hr'⟩ :
      ∃ s' a' r', (if r₁ then seqRevPerm k else 1) * labsElem k s₂ a₂ r₂ =
        labsElem k s' a' r' := by
    cases r₁
    · exact ⟨s₂, a₂, r₂, one_mul _⟩
    · exact left_mul_seqRevPerm_labsElem k s₂ a₂ r₂
  obtain ⟨s'', a'', r'', ha''⟩ :
      ∃ s'' a'' r'', (if a₁ then seqAltNegPerm k else 1) * labsElem k s' a' r' =
        labsElem k s'' a'' r'' := by
    cases a₁
    · exact ⟨s', a', r', one_mul _⟩
    · exact ⟨s', !a', r', left_mul_seqAltNegPerm_labsElem k s' a' r'⟩
  obtain ⟨s₃, a₃, r₃, hs₃⟩ :
      ∃ s₃ a₃ r₃, (if s₁ then seqNegPerm k else 1) * labsElem k s'' a'' r'' =
        labsElem k s₃ a₃ r₃ := by
    cases s₁
    · exact ⟨s'', a'', r'', one_mul _⟩
    · exact ⟨!s'', a'', r'', left_mul_seqNegPerm_labsElem k s'' a'' r''⟩
  refine ⟨s₃, a₃, r₃, ?_⟩
  calc
    labsElem k s₁ a₁ r₁ * labsElem k s₂ a₂ r₂
      = (if s₁ then seqNegPerm k else 1) *
          ((if a₁ then seqAltNegPerm k else 1) *
            ((if r₁ then seqRevPerm k else 1) * labsElem k s₂ a₂ r₂)) := by
          simp [labsElem, mul_assoc]
    _ = (if s₁ then seqNegPerm k else 1) *
          ((if a₁ then seqAltNegPerm k else 1) * labsElem k s' a' r') := by rw [hr']
    _ = (if s₁ then seqNegPerm k else 1) * labsElem k s'' a'' r'' := by rw [ha'']
    _ = labsElem k s₃ a₃ r₃ := hs₃

private lemma labsSymmetryGroup_carrier_eq_range (k : ℕ) :
    (labsSymmetryGroup k : Set (Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x})) =
      Set.range (fun p : Bool × Bool × Bool ↦ labsElem k p.1 p.2.1 p.2.2) := by
  let S : Set (Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x}) :=
    Set.range (fun p : Bool × Bool × Bool ↦ labsElem k p.1 p.2.1 p.2.2)
  have hmem : ∀ s a r, labsElem k s a r ∈ labsSymmetryGroup k := by
    intro s a r
    have hR : seqRevPerm k ∈ labsSymmetryGroup k := Subgroup.subset_closure (by simp)
    have hN : seqNegPerm k ∈ labsSymmetryGroup k := Subgroup.subset_closure (by simp)
    have hA : seqAltNegPerm k ∈ labsSymmetryGroup k := Subgroup.subset_closure (by simp)
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · cases s <;> simp [hN]
    · cases a <;> simp [hA]
    · cases r <;> simp [hR]
  have hmul : ∀ {g₁ g₂}, g₁ ∈ S → g₂ ∈ S → g₁ * g₂ ∈ S := by
    rintro _ _ ⟨⟨s₁, a₁, r₁⟩, rfl⟩ ⟨⟨s₂, a₂, r₂⟩, rfl⟩
    obtain ⟨s₃, a₃, r₃, h⟩ := labsElem_mul_mem_range k s₁ a₁ r₁ s₂ a₂ r₂
    exact ⟨⟨s₃, a₃, r₃⟩, h.symm⟩
  let H : Subgroup (Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x}) :=
    { carrier := S
      one_mem' := ⟨⟨false, false, false⟩, by simp [labsElem]⟩
      mul_mem' := hmul
      inv_mem' := by
        rintro g ⟨⟨s, a, r⟩, rfl⟩
        have hinv : (labsElem k s a r)⁻¹ =
            (if r then seqRevPerm k else 1) * (if a then seqAltNegPerm k else 1) *
              (if s then seqNegPerm k else 1) := by
          apply inv_eq_of_mul_eq_one_right
          simp only [labsElem]
          have hr : (if r then seqRevPerm k else 1) * (if r then seqRevPerm k else 1) = 1 := by
            cases r <;> simp [seqRevPerm_mul_self]
          have ha : (if a then seqAltNegPerm k else 1) *
              (if a then seqAltNegPerm k else 1) = 1 := by
            cases a <;> simp [seqAltNegPerm_mul_self]
          have hs : (if s then seqNegPerm k else 1) * (if s then seqNegPerm k else 1) = 1 := by
            cases s <;> simp [seqNegPerm_mul_self]
          calc
            ((if s then seqNegPerm k else 1) * (if a then seqAltNegPerm k else 1) *
                (if r then seqRevPerm k else 1)) *
              ((if r then seqRevPerm k else 1) * (if a then seqAltNegPerm k else 1) *
                (if s then seqNegPerm k else 1))
              = (if s then seqNegPerm k else 1) * ((if a then seqAltNegPerm k else 1) *
                  (((if r then seqRevPerm k else 1) * (if r then seqRevPerm k else 1)) *
                    (if a then seqAltNegPerm k else 1))) *
                  (if s then seqNegPerm k else 1) := by simp [mul_assoc]
            _ = 1 := by rw [hr, one_mul, ha, mul_one, hs]
        rw [hinv]
        have h1 : (if r then seqRevPerm k else 1) ∈ S := ⟨⟨false, false, r⟩, by simp [labsElem]⟩
        have h2 : (if a then seqAltNegPerm k else 1) ∈ S := ⟨⟨false, a, false⟩, by simp [labsElem]⟩
        have h3 : (if s then seqNegPerm k else 1) ∈ S := ⟨⟨s, false, false⟩, by simp [labsElem]⟩
        exact hmul (hmul h1 h2) h3 }
  have hle1 : labsSymmetryGroup k ≤ H := by
    rw [labsSymmetryGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact ⟨⟨false, false, true⟩, by simp [labsElem]⟩
    · exact ⟨⟨true, false, false⟩, by simp [labsElem]⟩
    · exact ⟨⟨false, true, false⟩, by simp [labsElem]⟩
  have hle2 : H ≤ labsSymmetryGroup k := by
    rintro _ ⟨⟨s, a, r⟩, rfl⟩
    exact hmem s a r
  exact congrArg SetLike.coe (le_antisymm hle1 hle2)

private lemma labsElem_apply_val (k : ℕ) (s a r : Bool)
    (x : {x : Fin k → ℤ // IsBinarySeq x}) (i : Fin k) :
    (labsElem k s a r x).val i =
      (if s then -1 else 1) * (if a then (-1 : ℤ) ^ i.val else 1) *
        (if r then x.val i.rev else x.val i) := by
  cases s <;> cases a <;> cases r <;>
    simp [labsElem, seqNegPerm, seqAltNegPerm, seqRevPerm, mul_assoc]

private lemma labsElem_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun p : Bool × Bool × Bool ↦ labsElem k p.1 p.2.1 p.2.2) := by
  rintro ⟨s₁, a₁, r₁⟩ ⟨s₂, a₂, r₂⟩ h
  let u : {x : Fin k → ℤ // IsBinarySeq x} := ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl⟩
  let v : {x : Fin k → ℤ // IsBinarySeq x} :=
    ⟨fun i ↦ if i.val = 0 then 1 else -1, fun i ↦ by dsimp; split_ifs <;> simp⟩
  have hu0 := congrArg (fun g : Equiv.Perm _ ↦ (g u).val ⟨0, by omega⟩) h
  have hu1 := congrArg (fun g : Equiv.Perm _ ↦ (g u).val ⟨1, by omega⟩) h
  have hv0 := congrArg (fun g : Equiv.Perm _ ↦ (g v).val ⟨0, by omega⟩) h
  simp only [labsElem_apply_val, u] at hu0 hu1
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂ <;> norm_num at hu0 <;> rfl
  subst hs
  have ha : a₁ = a₂ := by
    cases s₁ <;> cases a₁ <;> cases a₂ <;> norm_num at hu1 <;> rfl
  subst ha
  have hrev0 : (⟨0, by omega⟩ : Fin k).rev.val ≠ 0 := by
    simp [Fin.val_rev]; omega
  simp only [labsElem_apply_val, v, hrev0, ↓reduceIte] at hv0
  have hr : r₁ = r₂ := by
    cases s₁ <;> cases r₁ <;> cases r₂ <;> norm_num at hv0 <;> rfl
  subst hr
  rfl

private noncomputable def labsGroupEquivBool3 {k : ℕ} (hk : 2 ≤ k) :
    Bool × Bool × Bool ≃ labsSymmetryGroup k :=
  Equiv.ofBijective
    (fun p ↦ ⟨labsElem k p.1 p.2.1 p.2.2, by
      rw [← SetLike.mem_coe, labsSymmetryGroup_carrier_eq_range]
      exact ⟨p, rfl⟩⟩)
    ⟨fun p₁ p₂ h ↦ labsElem_injective hk (congrArg Subtype.val h), fun g ↦ by
      have hg : (g : Equiv.Perm _) ∈
          Set.range (fun p : Bool × Bool × Bool ↦ labsElem k p.1 p.2.1 p.2.2) := by
        rw [← labsSymmetryGroup_carrier_eq_range]; exact g.property
      rcases hg with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩⟩

/-- For every length $k \ge 2$, the LABS symmetry group $G_k$ generated by reversal, complement,
and alternating complement has exact order $8$. -/
theorem card_labsSymmetryGroup {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (labsSymmetryGroup k) = 8 := by
  rw [← Nat.card_congr (labsGroupEquivBool3 hk)]
  simp

private lemma natCard_fixedBy_labsElem_false {k : ℕ} (hk : 3 ≤ k) (s a : Bool) :
    Nat.card (MulAction.fixedBy {x : Fin k → ℤ // IsBinarySeq x} (labsElem k s a false)) =
      if !s && !a then 2 ^ k else 0 := by
  cases s <;> cases a
  · have hid : labsElem k false false false = 1 := by simp [labsElem]
    rw [hid]
    have hfix :
        MulAction.fixedBy {x : Fin k → ℤ // IsBinarySeq x}
          (1 : Equiv.Perm {x : Fin k → ℤ // IsBinarySeq x}) = Set.univ :=
      Set.ext fun x ↦ by simp [MulAction.mem_fixedBy]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [hfix, Nat.card_congr (Equiv.Set.univ _), Nat.card_congr (binarySeqEquivBool k)]
    simp
  · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have h1 := congrArg (fun y : {x : Fin k → ℤ // IsBinarySeq x} ↦ y.val ⟨1, by omega⟩) hx
    simp only [Equiv.Perm.smul_def, labsElem_apply_val] at h1
    rcases x.property ⟨1, by omega⟩ with h0 | h0 <;> norm_num [h0] at h1
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have h0 := congrArg (fun y : {x : Fin k → ℤ // IsBinarySeq x} ↦ y.val ⟨0, by omega⟩) hx
    simp only [Equiv.Perm.smul_def, labsElem_apply_val] at h0
    rcases x.property ⟨0, by omega⟩ with hv | hv <;> norm_num [hv] at h0
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have h0 := congrArg (fun y : {x : Fin k → ℤ // IsBinarySeq x} ↦ y.val ⟨0, by omega⟩) hx
    simp only [Equiv.Perm.smul_def, labsElem_apply_val] at h0
    rcases x.property ⟨0, by omega⟩ with hv | hv <;> norm_num [hv] at h0

private def fixedPointTwist (s a : Bool) (i : ℕ) : ℤ :=
  (if s then -1 else 1) * (if a then (-1 : ℤ) ^ i else 1)

private lemma fixedPointTwist_mul_self (s a : Bool) (i : ℕ) :
    fixedPointTwist s a i * fixedPointTwist s a i = 1 := by
  cases s <;> cases a <;> simp [fixedPointTwist, neg_one_pow_mul_neg_one_pow_eq_one]

private lemma fixedPointTwist_isBinary (s a : Bool) (i : ℕ) :
    fixedPointTwist s a i = 1 ∨ fixedPointTwist s a i = -1 := by
  cases s <;> cases a
  · exact Or.inl (by simp [fixedPointTwist])
  · rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl (by simp [fixedPointTwist, ← two_mul, pow_mul])
    · exact Or.inr (by simp [fixedPointTwist, pow_add, pow_mul])
  · exact Or.inr (by simp [fixedPointTwist])
  · rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr (by simp [fixedPointTwist, ← two_mul, pow_mul])
    · exact Or.inl (by simp [fixedPointTwist, pow_add, pow_mul])

private lemma isBinary_mul_twist {v : ℤ} (hv : v = 1 ∨ v = -1) (s a : Bool) (i : ℕ) :
    fixedPointTwist s a i * v = 1 ∨ fixedPointTwist s a i * v = -1 := by
  rcases fixedPointTwist_isBinary s a i with ht | ht <;> rcases hv with h | h <;> simp [ht, h]

private lemma natCard_fixedBy_labsElem_true_even {m : ℕ} (hm : 1 ≤ m) (s a : Bool) :
    Nat.card
        (MulAction.fixedBy {x : Fin (2 * m) → ℤ // IsBinarySeq x}
          (labsElem (2 * m) s a true)) =
      if !a then 2 ^ m else 0 := by
  cases a
  · simp only [Bool.not_false, ↓reduceIte]
    let equivHalf :
        MulAction.fixedBy {x : Fin (2 * m) → ℤ // IsBinarySeq x}
          (labsElem (2 * m) s false true) ≃ (Fin m → Bool) :=
      { toFun := fun x i ↦ decide (x.val.val ⟨i.val, by omega⟩ = 1)
        invFun := fun b ↦
          ⟨⟨fun j ↦
              if hj : j.val < m then boolToSign (b ⟨j.val, hj⟩)
              else fixedPointTwist s false j.val *
                boolToSign (b ⟨2 * m - 1 - j.val, by omega⟩),
            fun j ↦ by
              dsimp
              split_ifs with hj
              · exact boolToSign_isBinary _
              · exact isBinary_mul_twist (boolToSign_isBinary _) s false j.val⟩,
           by
            ext j
            simp only [Equiv.Perm.smul_def, labsElem_apply_val, Bool.false_eq_true, ↓reduceIte,
              mul_one]
            by_cases hj : j.val < m
            · have hrev : ¬ j.rev.val < m := by simp [Fin.val_rev]; omega
              have hidx : 2 * m - 1 - j.rev.val = j.val := by simp [Fin.val_rev]; omega
              simp only [hj, hrev, ↓reduceDIte, fixedPointTwist, Bool.false_eq_true, ↓reduceIte,
                mul_one]
              have hfin : (⟨2 * m - 1 - j.rev.val, by omega⟩ : Fin m) = ⟨j.val, hj⟩ := by
                apply Fin.ext; exact hidx
              rw [hfin]
              cases s <;> norm_num
            · have hrev : j.rev.val < m := by simp [Fin.val_rev]; omega
              have hfin : (⟨j.rev.val, hrev⟩ : Fin m) = ⟨2 * m - 1 - j.val, by omega⟩ := by
                apply Fin.ext; simp [Fin.val_rev]; omega
              simp only [hj, hrev, ↓reduceDIte, fixedPointTwist, Bool.false_eq_true, ↓reduceIte,
                mul_one, hfin]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext j
          by_cases hj : j.val < m
          · simp only [hj, ↓reduceDIte]
            rcases x.property j with h | h <;> simp [boolToSign, h]
          · simp only [hj, ↓reduceDIte]
            have hxj := congrArg (fun y : {x : Fin (2 * m) → ℤ // IsBinarySeq x} ↦ y.val j) hx
            simp only [Equiv.Perm.smul_def, labsElem_apply_val, Bool.false_eq_true, ↓reduceIte,
              mul_one] at hxj
            have hrev : (⟨2 * m - 1 - j.val, by omega⟩ : Fin (2 * m)) = j.rev := by
              apply Fin.ext; simp [Fin.val_rev]; omega
            have hb : boolToSign (decide (x.val ⟨2 * m - 1 - j.val, by omega⟩ = 1)) =
                x.val j.rev := by
              rw [hrev]; rcases x.property j.rev with h | h <;> simp [boolToSign, h]
            rw [hb, ← hxj]
            simp [fixedPointTwist]
        right_inv := fun b ↦ by
          ext i
          have hi : i.val < m := i.isLt
          simp only [hi, ↓reduceDIte]
          cases b i <;> simp [boolToSign] }
    rw [Nat.card_congr equivHalf]
    simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have h0 := congrArg (fun y : {x : Fin (2 * m) → ℤ // IsBinarySeq x} ↦ y.val ⟨0, by omega⟩) hx
    have hlast :=
      congrArg (fun y : {x : Fin (2 * m) → ℤ // IsBinarySeq x} ↦ y.val ⟨2 * m - 1, by omega⟩) hx
    simp only [Equiv.Perm.smul_def, labsElem_apply_val, ↓reduceIte] at h0 hlast
    have hr0 : (⟨0, by omega⟩ : Fin (2 * m)).rev = ⟨2 * m - 1, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev]
    have hrl : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)).rev = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [hr0] at h0
    rw [hrl] at hlast
    have hpow : (-1 : ℤ) ^ (2 * m - 1) = -1 := by
      have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [hm1, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rw [pow_zero] at h0
    rw [hpow] at hlast
    cases s <;> norm_num at h0 hlast <;> rcases x.property ⟨0, by omega⟩ with hv | hv <;> linarith

private lemma natCard_fixedBy_labsElem_true_odd (m : ℕ) (s a : Bool) :
    Nat.card
        (MulAction.fixedBy {x : Fin (2 * m + 1) → ℤ // IsBinarySeq x}
          (labsElem (2 * m + 1) s a true)) =
      if fixedPointTwist s a m = 1 then 2 ^ (m + 1) else 0 := by
  split_ifs with hmid
  · let equivHalf :
        MulAction.fixedBy {x : Fin (2 * m + 1) → ℤ // IsBinarySeq x}
          (labsElem (2 * m + 1) s a true) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun x i ↦ decide (x.val.val ⟨i.val, by omega⟩ = 1)
        invFun := fun b ↦
          ⟨⟨fun j ↦
              if hj : j.val ≤ m then boolToSign (b ⟨j.val, by omega⟩)
              else fixedPointTwist s a j.val *
                boolToSign (b ⟨2 * m - j.val, by omega⟩),
            fun j ↦ by
              dsimp
              split_ifs with hj
              · exact boolToSign_isBinary _
              · exact isBinary_mul_twist (boolToSign_isBinary _) s a j.val⟩,
           by
            ext j
            simp only [Equiv.Perm.smul_def, labsElem_apply_val, ↓reduceIte]
            have hfold : (if s then (-1 : ℤ) else 1) * (if a then (-1 : ℤ) ^ j.val else 1) =
                fixedPointTwist s a j.val := rfl
            rw [hfold]
            by_cases hj : j.val < m
            · have hjle : j.val ≤ m := by omega
              have hrev : ¬ j.rev.val ≤ m := by simp [Fin.val_rev]; omega
              have hpar : fixedPointTwist s a j.rev.val = fixedPointTwist s a j.val := by
                have hr : j.rev.val = 2 * m - j.val := by simp [Fin.val_rev]
                have hpow : (-1 : ℤ) ^ j.rev.val = (-1 : ℤ) ^ j.val := by
                  rw [hr]; exact neg_one_pow_parity_eq (by omega)
                simp only [fixedPointTwist, hpow]
              have hfin : (⟨2 * m - j.rev.val, by omega⟩ : Fin (m + 1)) = ⟨j.val, by omega⟩ := by
                apply Fin.ext; simp [Fin.val_rev]; omega
              simp only [hjle, hrev, ↓reduceDIte, hpar, hfin, ← mul_assoc,
                fixedPointTwist_mul_self, one_mul]
            · by_cases hjeq : j.val = m
              · have hjle : j.val ≤ m := by omega
                have hrev_eq : j.rev = j := by apply Fin.ext; simp [Fin.val_rev, hjeq]; omega
                have htwist_j : fixedPointTwist s a j.val = 1 := by rw [hjeq]; exact hmid
                simp only [hrev_eq, hjle, ↓reduceDIte, htwist_j, one_mul]
              · have hjgt : ¬ j.val ≤ m := by omega
                have hrev : j.rev.val ≤ m := by simp [Fin.val_rev]; omega
                have hfin : (⟨j.rev.val, by omega⟩ : Fin (m + 1)) = ⟨2 * m - j.val, by omega⟩ := by
                  apply Fin.ext; simp [Fin.val_rev]
                simp only [hjgt, hrev, ↓reduceDIte, hfin]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext j
          by_cases hj : j.val ≤ m
          · simp only [hj, ↓reduceDIte]
            rcases x.property j with h | h <;> simp [boolToSign, h]
          · simp only [hj, ↓reduceDIte]
            have hxj := congrArg (fun y : {x : Fin (2 * m + 1) → ℤ // IsBinarySeq x} ↦ y.val j) hx
            simp only [Equiv.Perm.smul_def, labsElem_apply_val, ↓reduceIte] at hxj
            have hrev : (⟨2 * m - j.val, by omega⟩ : Fin (2 * m + 1)) = j.rev := by
              apply Fin.ext; simp [Fin.val_rev]
            have hb : boolToSign (decide (x.val ⟨2 * m - j.val, by omega⟩ = 1)) = x.val j.rev := by
              rw [hrev]; rcases x.property j.rev with h | h <;> simp [boolToSign, h]
            rw [hb]
            exact hxj
        right_inv := fun b ↦ by
          ext i
          have hi : i.val ≤ m := by omega
          simp only [hi, ↓reduceDIte]
          cases b i <;> simp [boolToSign] }
    rw [Nat.card_congr equivHalf]
    simp
  · refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have hm_eq :=
      congrArg (fun y : {x : Fin (2 * m + 1) → ℤ // IsBinarySeq x} ↦ y.val ⟨m, by omega⟩) hx
    simp only [Equiv.Perm.smul_def, labsElem_apply_val, ↓reduceIte] at hm_eq
    have hrev_m : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [hrev_m] at hm_eq
    have ht : fixedPointTwist s a m = -1 :=
      (fixedPointTwist_isBinary s a m).resolve_left hmid
    have hfold : (if s then (-1 : ℤ) else 1) * (if a then (-1 : ℤ) ^ m else 1) = -1 := ht
    rw [hfold] at hm_eq
    rcases x.property ⟨m, by omega⟩ with hv | hv <;> linarith

/-- Burnside/Losanitsch symmetry-class formula (Packebusch and Mertens, 2016; Losanitsch, 1897):
for every length $k \ge 3$, the action of $G_k$ on binary sequences $\{-1, 1\}^k$ has exactly
$2^{k - 3} + 2^{\lfloor k / 2 \rfloor + (k \bmod 2) - 2}$ orbits. -/
theorem card_orbits_labsSymmetryGroup {k : ℕ} (hk : 3 ≤ k) :
    Nat.card
        (MulAction.orbitRel.Quotient (labsSymmetryGroup k)
          {x : Fin k → ℤ // IsBinarySeq x}) =
      2 ^ (k - 3) + 2 ^ (k / 2 + k % 2 - 2) := by
  classical
  let X := {x : Fin k → ℤ // IsBinarySeq x}
  let _ : Fintype X := Fintype.ofEquiv (Fin k → Bool) (binarySeqEquivBool k).symm
  let G := labsSymmetryGroup k
  let eG : Bool × Bool × Bool ≃ G := labsGroupEquivBool3 (by omega)
  let _ : Fintype G := Fintype.ofEquiv (Bool × Bool × Bool) eG
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hcardG : Fintype.card G = 8 := by
    rw [← Fintype.card_congr eG]; decide
  have hsum_eq :
      (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
        ∑ p : Bool × Bool × Bool,
          Nat.card (MulAction.fixedBy X (labsElem k p.1 p.2.1 p.2.2)) := by
    rw [← Equiv.sum_comp eG]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    symm
    exact Nat.card_eq_fintype_card
  have hsum_val :
      (∑ p : Bool × Bool × Bool,
          Nat.card (MulAction.fixedBy X (labsElem k p.1 p.2.1 p.2.2))) =
        (2 ^ (k - 3) + 2 ^ (k / 2 + k % 2 - 2)) * 8 := by
    change (∑ p : Bool × Bool × Bool,
        Nat.card
          (MulAction.fixedBy {x : Fin k → ℤ // IsBinarySeq x}
            (labsElem k p.1 p.2.1 p.2.2))) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool,
      natCard_fixedBy_labsElem_false hk]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm2 : 2 ≤ m := by omega
      have h2m : m + m = 2 * m := (two_mul m).symm
      rw [h2m]
      have hpow1 : 2 ^ (2 * m) = 2 ^ (2 * m - 3) * 8 := by
        have he1 : 2 * m = (2 * m - 3) + 3 := by omega
        nth_rw 1 [he1]; rw [pow_add]; norm_num
      have hexp2 : (2 * m) / 2 + (2 * m) % 2 - 2 = m - 2 := by omega
      have hpow3 : 2 ^ m = 2 ^ (m - 2) * 4 := by
        have he3 : m = (m - 2) + 2 := by omega
        nth_rw 1 [he3]; rw [pow_add]; norm_num
      simp only [natCard_fixedBy_labsElem_true_even (by omega : 1 ≤ m), Bool.not_true,
        Bool.not_false, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hexp2, hpow1, hpow3]
      ring
    · have hm1 : 1 ≤ m := by omega
      have hpow1 : 2 ^ (2 * m + 1) = 2 ^ (2 * m + 1 - 3) * 8 := by
        have he1 : 2 * m + 1 = (2 * m + 1 - 3) + 3 := by omega
        nth_rw 1 [he1]; rw [pow_add]; norm_num
      have hexp2 : (2 * m + 1) / 2 + (2 * m + 1) % 2 - 2 = m - 1 := by omega
      have hpow3 : 2 ^ (m + 1) = 2 ^ (m - 1) * 4 := by
        have he3 : m + 1 = (m - 1) + 2 := by omega
        nth_rw 1 [he3]; rw [pow_add]; norm_num
      simp only [natCard_fixedBy_labsElem_true_odd m]
      have ht_ff : fixedPointTwist false false m = 1 := by simp [fixedPointTwist]
      have ht_tf : fixedPointTwist true false m ≠ 1 := by simp [fixedPointTwist]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have ht_ft : fixedPointTwist false true (r + r) = 1 := by
          simp [fixedPointTwist, ← two_mul, pow_mul]
        have ht_tt : fixedPointTwist true true (r + r) ≠ 1 := by
          simp [fixedPointTwist, ← two_mul, pow_mul]
        simp only [ht_ff, ht_tf, ht_ft, ht_tt, Bool.not_true, Bool.not_false, Bool.and_self,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hexp2, hpow1, hpow3]
        ring
      · have ht_ft : fixedPointTwist false true (2 * r + 1) ≠ 1 := by
          simp [fixedPointTwist, pow_add, pow_mul]
        have ht_tt : fixedPointTwist true true (2 * r + 1) = 1 := by
          simp [fixedPointTwist, pow_add, pow_mul]
        simp only [ht_ff, ht_tf, ht_ft, ht_tt, Bool.not_true, Bool.not_false, Bool.and_self,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hexp2, hpow1, hpow3]
        ring
  rw [Nat.card_eq_fintype_card]
  rw [hsum_eq, hcardG] at hburn
  exact Nat.mul_right_cancel (by decide : 0 < 8) (hburn.symm.trans hsum_val)

end Symmetries

/-! ### 4. Benchmark Witness: Length-5 Skew-Symmetric Barker Sequence -/

section BarkerWitness

/-- The length-$5$ Barker sequence $(1, 1, 1, -1, 1)$. -/
def barkerFiveSeq : Fin 5 → ℤ :=
  ![1, 1, 1, -1, 1]

theorem barkerFiveSeq_def : barkerFiveSeq = ![1, 1, 1, -1, 1] := by
  rfl

/-- The length-$5$ Barker sequence is binary. -/
theorem isBinarySeq_barkerFiveSeq : IsBinarySeq barkerFiveSeq := by
  intro i
  fin_cases i <;> decide

/-- The length-$5$ Barker sequence is skew-symmetric. -/
theorem isSkewSymmetricSeq_barkerFiveSeq : IsSkewSymmetricSeq barkerFiveSeq := by
  refine ⟨⟨2, rfl⟩, ?_⟩
  intro i hi
  have hi2 : i ≤ 2 := by omega
  interval_cases i <;> revert hi <;> decide

/-- The length-$5$ Barker sequence has sidelobe energy $2$. -/
theorem sidelobeEnergy_barkerFiveSeq : sidelobeEnergy barkerFiveSeq = 2 := by
  decide

/-- The length-$5$ Barker sequence has Golay merit factor $25 / 4 = 6.25$. -/
theorem golayMeritFactor_barkerFiveSeq : golayMeritFactor barkerFiveSeq = 25 / 4 := by
  rw [golayMeritFactor_def, sidelobeEnergy_barkerFiveSeq]
  norm_num

end BarkerWitness

end CodingTheory
