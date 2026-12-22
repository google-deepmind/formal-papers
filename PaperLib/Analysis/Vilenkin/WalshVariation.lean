module

public import PaperLib.Analysis.Vilenkin.LebesgueConstants

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Bitwise

/-!
# Walsh-Dirichlet Lebesgue Constants, Binary Variation, and Fine's Asymptotic

This module develops the binary variation `V(n)` of a natural number `n`, establishes the
Schipp--Wade--Simon--Pál two-sided equivalence `V(n) / 4 ≤ L_n ≤ V(n)` for the Walsh--Dirichlet
Lebesgue constants `L_n = lebesgueConst (fun _ ↦ 2) hm n` (from Schipp, Wade, Simon, and Pál,
*Walsh Series: An Introduction to Dyadic Harmonic Analysis*, 1990), and proves N. J. Fine's (1949)
exact dyadic block summation formula and Cesàro asymptotic `1 / (2 * log 2)` for `V(n)`.

## Main declarations

- `Vilenkin.binaryVariation`: the binary variation `V(n)` of `n : ℕ`, together with
  `binaryVariation_def`, `binaryVariation_eq_sum_range`, `binaryVariation_zero`,
  `binaryVariation_one`, `binaryVariation_two_pow`, `binaryVariation_le_of_lt_two_pow`,
  `even_binaryVariation`, and `binaryVariation_pos`.
- `Vilenkin.dirichletKernel_two_pow_sub`, `Vilenkin.dirichletKernel_two_pow_sub_add`: dyadic
  subtraction and shifted decomposition identities for Walsh--Dirichlet kernels.
- `Vilenkin.lebesgueConst_two_le_binaryVariation`,
  `Vilenkin.binaryVariation_div_four_le_lebesgueConst_two`,
  `Vilenkin.binaryVariation_div_eight_le_lebesgueConst_two`: the Schipp--Wade--Simon--Pál
  two-sided bounds relating Walsh--Dirichlet Lebesgue constants and `binaryVariation`.
- `Vilenkin.sum_range_two_pow_binaryVariation`, `Vilenkin.sum_Icc_two_pow_binaryVariation`,
  `Vilenkin.tendsto_cesaro_binaryVariation`: Fine's dyadic block sums and Cesàro asymptotic.

## References

* George Tephnadze, *A note on the strong convergence of two-dimensional Walsh-Fourier series*,
  arXiv:1410.7634 (2014) (source licensed under CC-PDDC).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Binary variation and basic arithmetic API -/

private def bit (n k : ℕ) : ℕ := (n / 2 ^ k) % 2

private def diffBit (n k : ℕ) : ℕ :=
  Int.natAbs ((((n / 2 ^ (k + 1)) % 2 : ℕ) : ℤ) - (((n / 2 ^ k) % 2 : ℕ) : ℤ))

private lemma diffBit_eq_zero_of_lt {n k : ℕ} (hn : n < 2 ^ k) : diffBit n k = 0 := by
  have hk1 : n < 2 ^ (k + 1) := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
  simp [diffBit, Nat.div_eq_of_lt hn, Nat.div_eq_of_lt hk1]

private lemma diffBit_le_one (n k : ℕ) : diffBit n k ≤ 1 := by
  have h1 : (n / 2 ^ (k + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h0 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  dsimp only [diffBit]; omega

private lemma diffBit_cast_zmod2 (n k : ℕ) :
    ((diffBit n k : ℕ) : ZMod 2) =
      (((n / 2 ^ (k + 1)) % 2 : ℕ) : ZMod 2) - (((n / 2 ^ k) % 2 : ℕ) : ZMod 2) := by
  dsimp only [diffBit]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (k + 1)) with h1' | h1' <;>
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0' | h0' <;> simp [h1', h0']

/-- The binary variation `V(n)` of `n : ℕ`, given by `n % 2` plus the number of bit transitions
in the binary expansion of `n`. -/
def binaryVariation (n : ℕ) : ℕ :=
  n % 2 + ∑ k ∈ Finset.range (Nat.log 2 n + 1),
    Int.natAbs ((((n / 2 ^ (k + 1)) % 2 : ℕ) : ℤ) - (((n / 2 ^ k) % 2 : ℕ) : ℤ))

/-- Definitional unfolding of `Vilenkin.binaryVariation`. -/
theorem binaryVariation_def (n : ℕ) :
    binaryVariation n = n % 2 + ∑ k ∈ Finset.range (Nat.log 2 n + 1),
      Int.natAbs ((((n / 2 ^ (k + 1)) % 2 : ℕ) : ℤ) - (((n / 2 ^ k) % 2 : ℕ) : ℤ)) := by
  rfl

/-- Representation of `binaryVariation n` as a sum over `Finset.range M` whenever `n < 2 ^ M`. -/
theorem binaryVariation_eq_sum_range {n M : ℕ} (hn : n < 2 ^ M) :
    binaryVariation n = n % 2 + ∑ k ∈ Finset.range M,
      Int.natAbs ((((n / 2 ^ (k + 1)) % 2 : ℕ) : ℤ) - (((n / 2 ^ k) % 2 : ℕ) : ℤ)) := by
  rw [binaryVariation_def]; congr 1
  set N := max (Nat.log 2 n + 1) M
  have hsub : ∀ {A : ℕ}, n < 2 ^ A → A ≤ N →
      ∑ k ∈ Finset.range A, diffBit n k = ∑ k ∈ Finset.range N, diffBit n k :=
    fun hA hle ↦ Finset.sum_subset (Finset.range_mono hle) fun k _ hk ↦
      diffBit_eq_zero_of_lt <| lt_of_lt_of_le hA
        (Nat.pow_le_pow_right (by norm_num) (by simpa [Finset.mem_range] using hk))
  exact (hsub (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n) (le_max_left _ _)).trans
    (hsub hn (le_max_right _ _)).symm

/-- The binary variation of `0` is `0`. -/
@[simp]
theorem binaryVariation_zero : binaryVariation 0 = 0 := by
  rw [binaryVariation_eq_sum_range (M := 0) (by norm_num)]; simp

/-- The binary variation of `1` is `2`. -/
@[simp]
theorem binaryVariation_one : binaryVariation 1 = 2 := by
  rw [binaryVariation_eq_sum_range (M := 1) (by norm_num)]; simp

private lemma bit_two_pow (k j : ℕ) : bit (2 ^ k) j = if j = k then 1 else 0 := by
  dsimp only [bit]
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
      rw [mul_left_comm, ← pow_add, ← pow_succ']; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right,
      ite_eq_right (by omega)]
  · rw [Nat.div_self (by positivity)]; simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hjk), Nat.zero_mod,
      ite_eq_right (by omega)]

/-- The binary variation of every power of two `2 ^ k` is `2`. -/
@[simp]
theorem binaryVariation_two_pow (k : ℕ) : binaryVariation (2 ^ k) = 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [binaryVariation_eq_sum_range
      (Nat.pow_lt_pow_right (by norm_num) (by omega : m + 1 < m + 2))]
    have hmod : 2 ^ (m + 1) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
    have hterm : ∀ j ∈ Finset.range (m + 2),
        diffBit (2 ^ (m + 1)) j = (if j = m then 1 else 0) + (if j = m + 1 then 1 else 0) :=
      fun j _ ↦ by
        dsimp only [diffBit]
        rw [show (2 ^ (m + 1) / 2 ^ (j + 1)) % 2 = bit (2 ^ (m + 1)) (j + 1) from rfl,
          show (2 ^ (m + 1) / 2 ^ j) % 2 = bit (2 ^ (m + 1)) j from rfl,
          bit_two_pow, bit_two_pow]
        split_ifs <;> omega
    change 2 ^ (m + 1) % 2 + ∑ j ∈ Finset.range (m + 2), diffBit (2 ^ (m + 1)) j = 2
    rw [hmod, zero_add, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [Finset.mem_range]

/-- Upper bound `binaryVariation n ≤ N + 1` whenever `n < 2 ^ N`. -/
theorem binaryVariation_le_of_lt_two_pow {n N : ℕ} (hn : n < 2 ^ N) :
    binaryVariation n ≤ N + 1 := by
  rw [binaryVariation_eq_sum_range hn]
  have hsum : ∑ k ∈ Finset.range N, diffBit n k ≤ N :=
    (Finset.sum_le_sum fun k _ ↦ diffBit_le_one n k).trans (by simp)
  change n % 2 + ∑ k ∈ Finset.range N, diffBit n k ≤ N + 1
  omega

/-- Every binary variation `binaryVariation n` is an even natural number. -/
theorem even_binaryVariation (n : ℕ) : Even (binaryVariation n) := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  set M := Nat.log 2 n + 1
  have hlt : n < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [binaryVariation_eq_sum_range hlt]; push_cast
  have hsum : ∑ k ∈ Finset.range M, ((diffBit n k : ℕ) : ZMod 2) =
      (((n / 2 ^ M) % 2 : ℕ) : ZMod 2) - (((n / 2 ^ 0) % 2 : ℕ) : ZMod 2) := by
    rw [Finset.sum_congr rfl fun k _ ↦ diffBit_cast_zmod2 n k]
    exact Finset.sum_range_sub (fun k ↦ (((n / 2 ^ k) % 2 : ℕ) : ZMod 2)) M
  change ((n % 2 : ℕ) : ZMod 2) + ∑ k ∈ Finset.range M, ((diffBit n k : ℕ) : ZMod 2) = 0
  rw [hsum, Nat.div_eq_of_lt hlt, pow_zero, Nat.div_one]
  simp only [Nat.zero_mod, Nat.cast_zero, zero_sub, ZMod.natCast_mod, add_neg_cancel]

/-- Positivity of `binaryVariation n` for every `n > 0` (in fact `2 ≤ binaryVariation n`). -/
theorem binaryVariation_pos {n : ℕ} (hn : 0 < n) : 0 < binaryVariation n := by
  rw [binaryVariation_def]
  set m := Nat.log 2 n
  have hm_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hm_bit : (n / 2 ^ m) % 2 = 1 := by
    have h1 : 1 ≤ n / 2 ^ m := Nat.div_pos (Nat.pow_log_le_self 2 hn.ne') (by positivity)
    have h2 : n / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [pow_succ', mul_comm] using hm_lt)
    omega
  have hdiff_m : diffBit n m = 1 := by simp [diffBit, hm_bit, Nat.div_eq_of_lt hm_lt]
  have hle : diffBit n m ≤ ∑ k ∈ Finset.range (m + 1), diffBit n k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self m))
  change 0 < n % 2 + ∑ k ∈ Finset.range (m + 1), diffBit n k
  omega

/-! ### Section 2: Walsh-Dirichlet kernel identities and Schipp-Wade-Simon-Pal bounds -/

private lemma add_div_two_pow_mod_of_dvd {a N k : ℕ} (hdiv : 2 ^ a ∣ N) (hk : k < 2 ^ a)
    (j : ℕ) : ((N + k) / 2 ^ j) % 2 = (N / 2 ^ j) % 2 + (k / 2 ^ j) % 2 := by
  rcases lt_or_ge j a with hja | haj
  · obtain ⟨q, rfl⟩ := dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hja)) hdiv
    rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity),
      Nat.mul_add_div (by positivity), Nat.mul_mod_right, Nat.mul_add_mod, zero_add]
  · have hdiv_j : 2 ^ a ∣ 2 ^ j := Nat.pow_dvd_pow 2 haj
    have hk_j : k < 2 ^ j := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) haj)
    have hrem_pos : 0 < 2 ^ j - N % 2 ^ j := Nat.sub_pos_of_lt (Nat.mod_lt N (by positivity))
    have hrem_dvd : 2 ^ a ∣ 2 ^ j - N % 2 ^ j :=
      Nat.dvd_sub hdiv_j (Nat.dvd_mod_iff hdiv_j |>.2 hdiv)
    have hrem_lt : N % 2 ^ j + k < 2 ^ j := by
      have : 2 ^ a ≤ 2 ^ j - N % 2 ^ j := Nat.le_of_dvd hrem_pos hrem_dvd
      omega
    have hdiv_eq : (N + k) / 2 ^ j = N / 2 ^ j := by
      conv_lhs => rw [← Nat.div_add_mod N (2 ^ j), add_assoc]
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [hdiv_eq, Nat.div_eq_of_lt hk_j, Nat.zero_mod, add_zero]

private lemma vilenkinFun_const_two_add_of_dvd {a N k : ℕ} (hdiv : 2 ^ a ∣ N) (hk : k < 2 ^ a)
    (x : Group (fun _ ↦ 2)) :
    vilenkinFun (fun _ ↦ 2) (N + k) x =
      vilenkinFun (fun _ ↦ 2) N x * vilenkinFun (fun _ ↦ 2) k x := by
  have hm : ∀ j, 2 ≤ (fun _ : ℕ ↦ 2) j := fun _ ↦ le_rfl
  set M := N + k
  have hNk : N + k < radix (fun _ ↦ 2) M := by
    rw [radix_const_two]; exact Nat.lt_pow_self one_lt_two
  rw [vilenkinFun_eq_prod_of_lt hm hNk,
    vilenkinFun_eq_prod_of_lt hm (lt_of_le_of_lt (Nat.le_add_right _ _) hNk),
    vilenkinFun_eq_prod_of_lt hm (lt_of_le_of_lt (Nat.le_add_left _ _) hNk),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add]
  congr 1
  simp only [digit_def, radix_const_two]
  exact add_div_two_pow_mod_of_dvd hdiv hk j

private lemma dirichletKernel_two_pow_sub_add_le {a b n' : ℕ} (hab : a < b) (hn' : n' ≤ 2 ^ a)
    (x : Group (fun _ ↦ 2)) :
    dirichletKernel (fun _ ↦ 2) ((2 ^ b - 2 ^ a) + n') x =
      dirichletKernel (fun _ ↦ 2) (2 ^ b - 2 ^ a) x +
        vilenkinFun (fun _ ↦ 2) (2 ^ b - 2 ^ a) x * dirichletKernel (fun _ ↦ 2) n' x := by
  have hdiv : 2 ^ a ∣ 2 ^ b - 2 ^ a := Nat.dvd_sub (Nat.pow_dvd_pow 2 hab.le) (dvd_refl _)
  rw [dirichletKernel_def, Finset.sum_range_add, ← dirichletKernel_def,
    dirichletKernel_def (fun _ ↦ 2) n', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    vilenkinFun_const_two_add_of_dvd hdiv (lt_of_lt_of_le (Finset.mem_range.1 hk) hn') x

/-- Dyadic subtraction identity for Walsh--Dirichlet kernels: for `a < b`,
`D_{2^b - 2^a}(x) = D_{2^b}(x) - ψ_{2^b - 2^a}(x) D_{2^a}(x)`. -/
theorem dirichletKernel_two_pow_sub {a b : ℕ} (hab : a < b) (x : Group (fun _ ↦ 2)) :
    dirichletKernel (fun _ ↦ 2) (2 ^ b - 2 ^ a) x =
      dirichletKernel (fun _ ↦ 2) (2 ^ b) x -
        vilenkinFun (fun _ ↦ 2) (2 ^ b - 2 ^ a) x * dirichletKernel (fun _ ↦ 2) (2 ^ a) x := by
  have h := dirichletKernel_two_pow_sub_add_le hab (le_refl (2 ^ a)) x
  rw [Nat.sub_add_cancel (Nat.pow_le_pow_right (by norm_num) hab.le)] at h
  exact eq_sub_of_add_eq h.symm

/-- Dyadic shifted decomposition identity for Walsh--Dirichlet kernels: for `a < b` and
`n' < 2 ^ a`, `D_{2^b - 2^a + n'}(x) = D_{2^b - 2^a}(x) + ψ_{2^b - 2^a}(x) D_{n'}(x)`. -/
theorem dirichletKernel_two_pow_sub_add {a b n' : ℕ} (hab : a < b) (hn' : n' < 2 ^ a)
    (x : Group (fun _ ↦ 2)) :
    dirichletKernel (fun _ ↦ 2) ((2 ^ b - 2 ^ a) + n') x =
      dirichletKernel (fun _ ↦ 2) (2 ^ b - 2 ^ a) x +
        vilenkinFun (fun _ ↦ 2) (2 ^ b - 2 ^ a) x * dirichletKernel (fun _ ↦ 2) n' x :=
  dirichletKernel_two_pow_sub_add_le hab hn'.le x

private lemma sum_range_two_pow_eq (k : ℕ) : ∑ i ∈ Finset.range k, (2 : ℕ) ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have := Nat.one_le_pow k 2 (by norm_num); omega

private lemma eq_two_pow_sub_one_of_bits :
    ∀ k q : ℕ, q < 2 ^ k → (∀ i < k, (q / 2 ^ i) % 2 = 1) → q = 2 ^ k - 1
  | 0, q, hq, _ => by simp only [pow_zero] at hq; omega
  | k + 1, q, hq, hb => by
    have hq2 : q / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by norm_num)).2
      (by simpa [pow_succ] using hq)
    have ih := eq_two_pow_sub_one_of_bits k (q / 2) hq2 fun i hi ↦ by
      simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using hb (i + 1) (by omega)
    have h0 : q % 2 = 1 := by simpa using hb 0 (by omega)
    have := Nat.one_le_pow k 2 (by norm_num)
    rw [← Nat.div_add_mod q 2, ih, h0, pow_succ']; omega

private lemma bit_two_pow_sub {a b j : ℕ} (hab : a < b) :
    bit (2 ^ b - 2 ^ a) j = if a ≤ j ∧ j < b then 1 else 0 := by
  dsimp only [bit]
  by_cases hja : j < a
  · have hdiv : 2 ^ (j + 1) ∣ 2 ^ b - 2 ^ a :=
      Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 hja)
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right,
      ite_eq_right (by omega)]
  · push Not at hja
    by_cases hjb : j < b
    · have hpow : 2 ^ (b - j) * 2 ^ j = 2 ^ b := by rw [← pow_add]; congr 1; omega
      have h1 := Nat.one_le_pow (b - j) 2 (by norm_num)
      have h2j := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hjb.le
      have h2a := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hja
      have heq : 2 ^ b - 2 ^ a = 2 ^ j * (2 ^ (b - j) - 1) + (2 ^ j - 2 ^ a) := by
        rw [Nat.mul_sub, mul_one, mul_comm (2 ^ j), hpow]; omega
      have hrem : 2 ^ j - 2 ^ a < 2 ^ j := Nat.sub_lt (by positivity) (by positivity)
      obtain ⟨t, ht⟩ := (by rw [← pow_one 2]; exact pow_dvd_pow 2 (by omega) : 2 ∣ 2 ^ (b - j))
      rw [heq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, add_zero,
        ite_eq_left ⟨hja, hjb⟩, ht]; omega
    · push Not at hjb
      have hlt : 2 ^ b - 2 ^ a < 2 ^ j := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hjb
        have := Nat.pow_pos (a := 2) (n := a) (by norm_num)
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hab.le; omega
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, ite_eq_right (by omega)]

private lemma binaryVariation_two_pow_sub {a b : ℕ} (hab : a < b) :
    binaryVariation (2 ^ b - 2 ^ a) = 2 := by
  have hlt : 2 ^ b - 2 ^ a < 2 ^ (b + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self b))
  rw [binaryVariation_eq_sum_range hlt]
  have hbit : ∀ j, (2 ^ b - 2 ^ a) / 2 ^ j % 2 = if a ≤ j ∧ j < b then 1 else 0 :=
    fun j ↦ bit_two_pow_sub hab
  have hbpos : 0 < b := by omega
  have hmod : (2 ^ b - 2 ^ a) % 2 = if a = 0 then 1 else 0 := by
    simpa [Nat.le_zero, hbpos] using hbit 0
  have hterm : ∀ j ∈ Finset.range (b + 1), diffBit (2 ^ b - 2 ^ a) j =
      (if 0 < a ∧ j = a - 1 then 1 else 0) + (if j = b - 1 then 1 else 0) := fun j _ ↦ by
    dsimp only [diffBit]; rw [hbit (j + 1), hbit j]; split_ifs <;> omega
  change (2 ^ b - 2 ^ a) % 2 + ∑ j ∈ Finset.range (b + 1), diffBit (2 ^ b - 2 ^ a) j = 2
  rw [hmod, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_range, show b - 1 < b + 1 by omega, ↓reduceIte]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · simp [ha0, Nat.pos_of_ne_zero ha0, show a - 1 < b + 1 by omega]

private lemma binary_run_decomp {n : ℕ} (hn : 1 ≤ n) :
    ∃ a b n' : ℕ, a < b ∧ n = (2 ^ b - 2 ^ a) + n' ∧ n' < 2 ^ a ∧
      ((n' = 0 ∧ binaryVariation n = 2) ∨
        (2 ≤ a ∧ 0 < n' ∧ n' < 2 ^ (a - 1) ∧ binaryVariation n = binaryVariation n' + 2)) := by
  classical
  let b := Nat.log 2 n + 1
  have h2b : n < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hb_top : (n / 2 ^ (b - 1)) % 2 = 1 := by
    have h1 : 1 ≤ n / 2 ^ (b - 1) :=
      Nat.div_pos (Nat.pow_log_le_self 2 (by omega)) (by positivity)
    have h2 : n / 2 ^ (b - 1) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [b, pow_succ', mul_comm] using h2b)
    omega
  let P : ℕ → Prop := fun a ↦ ∀ j, a ≤ j → j < b → (n / 2 ^ j) % 2 = 1
  have hbP : P (b - 1) := fun j hj1 hj2 ↦ by rw [show j = b - 1 by omega]; exact hb_top
  have hex : ∃ a, P a := ⟨b - 1, hbP⟩
  let a := Nat.find hex; have haP := Nat.find_spec hex
  have hab : a < b := lt_of_le_of_lt (Nat.find_min' hex hbP) (by omega)
  let n' := n % 2 ^ a; have hn'_lt : n' < 2 ^ a := Nat.mod_lt n (by positivity)
  have hq_lt : n / 2 ^ a < 2 ^ (b - a) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show b - a + a = b by omega]; exact h2b
  have hq_eq : n / 2 ^ a = 2 ^ (b - a) - 1 := eq_two_pow_sub_one_of_bits (b - a) _ hq_lt
    fun i hi ↦ by rw [Nat.div_div_eq_div_mul, ← pow_add]; exact haP (a + i) (by omega) (by omega)
  have hn_eq : n = (2 ^ b - 2 ^ a) + n' := by
    have hmul : (n / 2 ^ a) * 2 ^ a = 2 ^ b - 2 ^ a := by
      rw [hq_eq, Nat.sub_mul, one_mul, ← pow_add, show b - a + a = b by omega]
    rw [← hmul]; exact (Nat.div_add_mod' n (2 ^ a)).symm
  refine ⟨a, b, n', hab, hn_eq, hn'_lt, ?_⟩
  rcases eq_or_ne n' 0 with hn'0 | hn'0
  · exact Or.inl ⟨hn'0, by rw [hn_eq, hn'0, add_zero]; exact binaryVariation_two_pow_sub hab⟩
  · right
    have ha_pos : 1 ≤ a :=
      Nat.pos_of_ne_zero fun ha0 ↦ by rw [ha0, pow_zero] at hn'_lt; omega
    have ha1_bit : (n / 2 ^ (a - 1)) % 2 = 0 := by
      have hmod2 : (n / 2 ^ (a - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_contra hne; apply Nat.find_min hex (by omega : a - 1 < a)
      intro j hj1 hj2; rcases eq_or_lt_of_le hj1 with rfl | _
      · omega
      · exact haP j (by omega) hj2
    have h2a_div : 2 ^ a ∣ 2 ^ b - 2 ^ a := Nat.dvd_sub (Nat.pow_dvd_pow 2 hab.le) (dvd_refl _)
    have hbit_add : ∀ j, (n / 2 ^ j) % 2 = ((2 ^ b - 2 ^ a) / 2 ^ j) % 2 + (n' / 2 ^ j) % 2 :=
      fun j ↦ by rw [hn_eq]; exact add_div_two_pow_mod_of_dvd h2a_div hn'_lt j
    have hsub_zero : ∀ {j}, j < a → ((2 ^ b - 2 ^ a) / 2 ^ j) % 2 = 0 := fun hj ↦ by
      simpa [bit] using (bit_two_pow_sub hab (j := _)).trans (ite_eq_right (by omega))
    have hn'_half : n' < 2 ^ (a - 1) := by
      have hbit := hbit_add (a - 1)
      rw [ha1_bit, hsub_zero (by omega), zero_add] at hbit
      have hdiv_lt : n' / 2 ^ (a - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [← pow_succ', show a - 1 + 1 = a by omega] using hn'_lt
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hbit.symm; rw [hk] at hdiv_lt
      exact (Nat.div_eq_zero_iff_lt (by positivity)).1 (by rw [hk]; omega)
    have ha2 : 2 ≤ a := by_contra fun ha1 ↦ by
      have : a - 1 = 0 := by omega
      rw [this, pow_zero] at hn'_half; omega
    have hV : binaryVariation n = binaryVariation n' + 2 := by
      have hsub_lt : 2 ^ b - 2 ^ a < 2 ^ b := Nat.sub_lt (by positivity) (by positivity)
      have hn'_lt_b : n' < 2 ^ b :=
        lt_trans hn'_lt (Nat.pow_lt_pow_right (by norm_num) hab)
      have hsub_V := binaryVariation_two_pow_sub hab
      rw [binaryVariation_eq_sum_range h2b, binaryVariation_eq_sum_range hn'_lt_b]
      rw [binaryVariation_eq_sum_range hsub_lt] at hsub_V
      have hmod_eq : n % 2 = n' % 2 + (2 ^ b - 2 ^ a) % 2 := by
        simpa using (hbit_add 0).trans (add_comm _ _)
      have hdiff : ∀ j, diffBit n j = diffBit n' j + diffBit (2 ^ b - 2 ^ a) j := fun j ↦ by
        dsimp only [diffBit]; rw [hbit_add (j + 1), hbit_add j]
        rcases lt_or_ge j (a - 1) with hj | hj
        · rw [hsub_zero (by omega), hsub_zero (by omega)]; omega
        · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hn'_half (Nat.pow_le_pow_right (by norm_num)
            (by omega))), Nat.div_eq_of_lt (lt_of_lt_of_le hn'_half
            (Nat.pow_le_pow_right (by norm_num) hj))]; omega
      change n % 2 + ∑ j ∈ Finset.range b, diffBit n j =
        n' % 2 + ∑ j ∈ Finset.range b, diffBit n' j + 2
      have hcongr : ∑ j ∈ Finset.range b, diffBit n j =
          (∑ j ∈ Finset.range b, diffBit n' j) +
            ∑ j ∈ Finset.range b, diffBit (2 ^ b - 2 ^ a) j :=
        (Finset.sum_congr rfl fun j _ ↦ hdiff j).trans Finset.sum_add_distrib
      change (2 ^ b - 2 ^ a) % 2 + ∑ j ∈ Finset.range b, diffBit (2 ^ b - 2 ^ a) j = 2 at hsub_V
      omega
    exact ⟨ha2, Nat.pos_of_ne_zero hn'0, hn'_half, hV⟩

private lemma dirichletKernel_const_two_eq_nat_on_zeroCylinder {k c : ℕ} (hk : k ≤ 2 ^ c)
    {x : Group (fun _ ↦ 2)} (hx : x ∈ zeroCylinder (fun _ ↦ 2) c) :
    dirichletKernel (fun _ ↦ 2) k x = (k : ℂ) := by
  rw [dirichletKernel_def, Finset.sum_congr rfl fun j hj ↦
    vilenkinFun_eq_one_of_mem_zeroCylinder (fun _ ↦ le_rfl)
      (by rw [radix_const_two]; exact lt_of_lt_of_le (Finset.mem_range.1 hj) hk) hx]
  simp

private lemma lebesgueConst_le_add_of_pointwise (hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k)
    {n u v : ℕ} (hpt : ∀ x : Group (fun _ ↦ 2), ‖dirichletKernel (fun _ ↦ 2) n x‖ ≤
      ‖dirichletKernel (fun _ ↦ 2) u x‖ + ‖dirichletKernel (fun _ ↦ 2) v x‖) :
    lebesgueConst (fun _ ↦ 2) hm n ≤
      lebesgueConst (fun _ ↦ 2) hm u + lebesgueConst (fun _ ↦ 2) hm v := by
  rw [lebesgueConst_def]
  refine (integral_mono (integrable_dirichletKernel _ hm _).norm
    ((integrable_dirichletKernel _ hm _).norm.add (integrable_dirichletKernel _ hm _).norm)
    hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_dirichletKernel _ hm _).norm
    (integrable_dirichletKernel _ hm _).norm, lebesgueConst_def, lebesgueConst_def]

/-- Schipp--Wade--Simon--Pál upper bound: `L_n ≤ binaryVariation n` for the Walsh--Dirichlet
Lebesgue constants `lebesgueConst (fun _ ↦ 2) hm n`. -/
theorem lebesgueConst_two_le_binaryVariation (hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k) (n : ℕ) :
    lebesgueConst (fun _ ↦ 2) hm n ≤ (binaryVariation n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨a, b, n', hab, hn_eq, hn'_lt, hcase⟩ := binary_run_decomp (Nat.pos_of_ne_zero hn0)
      have hsub_le : lebesgueConst (fun _ ↦ 2) hm (2 ^ b - 2 ^ a) ≤ 2 := by
        have h1 := lebesgueConst_le_add_of_pointwise hm (n := 2 ^ b - 2 ^ a) (u := 2 ^ b)
          (v := 2 ^ a) fun x ↦ by
            rw [dirichletKernel_two_pow_sub hab x]
            exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_vilenkinFun, one_mul])
        rw [← radix_const_two b, lebesgueConst_radix, radix_const_two,
          ← radix_const_two a, lebesgueConst_radix, radix_const_two] at h1
        linarith
      rcases hcase with ⟨rfl, hV⟩ | ⟨_, _, _, hV⟩
      · rw [hV, hn_eq, add_zero]; simpa using hsub_le
      · have hLn_le := lebesgueConst_le_add_of_pointwise hm
          (n := n) (u := 2 ^ b - 2 ^ a) (v := n') fun x ↦ by
            rw [hn_eq, dirichletKernel_two_pow_sub_add hab hn'_lt x]
            exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_vilenkinFun, one_mul])
        have hih := ih n' (by
          have := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hab); omega)
        rw [hV, Nat.cast_add, Nat.cast_ofNat]; linarith

private lemma lebesgueConst_sub_of_binary_run (hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k)
    {n a b n' : ℕ} (hab : a < b) (hn_eq : n = (2 ^ b - 2 ^ a) + n') (hn'_lt : n' < 2 ^ a) :
    lebesgueConst (fun _ ↦ 2) hm n - lebesgueConst (fun _ ↦ 2) hm n' =
      (2 - 2 * (n' : ℝ) / (2 ^ a : ℝ)) * (1 - (2 ^ a : ℝ) / (2 ^ b : ℝ)) := by
  let μ := haarMeasure (fun _ ↦ 2) hm
  let Ia := zeroCylinder (fun _ ↦ 2) a
  let Ib := zeroCylinder (fun _ ↦ 2) b
  have hIa_m : MeasurableSet Ia := measurableSet_zeroCylinder _ a
  have hIb_m : MeasurableSet Ib := measurableSet_zeroCylinder _ b
  have hIb_sub : Ib ⊆ Ia := zeroCylinder_anti hab.le
  have hf_n := (integrable_dirichletKernel _ hm n).norm
  have hf_n' := (integrable_dirichletKernel _ hm n').norm
  have hsetConst : ∀ {s : Set (Group (fun _ ↦ 2))} {m : ℕ} {c : ℝ}, MeasurableSet s →
      (∀ x ∈ s, ‖dirichletKernel (fun _ ↦ 2) m x‖ = c) →
      ∫ x in s, ‖dirichletKernel (fun _ ↦ 2) m x‖ ∂μ = μ.real s * c := fun hm' hc ↦ by
    rw [setIntegral_congr_fun hm' hc, setIntegral_const, smul_eq_mul]
  have hcompl : ∫ x in Iaᶜ, ‖dirichletKernel (fun _ ↦ 2) n x‖ ∂μ =
      ∫ x in Iaᶜ, ‖dirichletKernel (fun _ ↦ 2) n' x‖ ∂μ :=
    setIntegral_congr_fun hIa_m.compl fun x hx ↦ by
      have hDb : dirichletKernel (fun _ ↦ 2) (2 ^ b) x = 0 := by
        rw [← radix_const_two b]
        exact dirichletKernel_radix_of_notMem hm (fun h ↦ hx (hIb_sub h))
      have hDa : dirichletKernel (fun _ ↦ 2) (2 ^ a) x = 0 := by
        rw [← radix_const_two a]; exact dirichletKernel_radix_of_notMem hm hx
      rw [hn_eq, dirichletKernel_two_pow_sub_add hab hn'_lt x,
        dirichletKernel_two_pow_sub hab x, hDb, hDa]; simp [norm_vilenkinFun]
  have hn_lt_2b : n < 2 ^ b := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hab.le; omega
  have hIb_n := hsetConst hIb_m (m := n) fun x hx ↦ by
    rw [dirichletKernel_const_two_eq_nat_on_zeroCylinder hn_lt_2b.le hx, Complex.norm_natCast]
  have hIa_n' := hsetConst hIa_m (m := n') fun x hx ↦ by
    rw [dirichletKernel_const_two_eq_nat_on_zeroCylinder hn'_lt.le hx, Complex.norm_natCast]
  have hIab_n : ∫ x in Ia \ Ib, ‖dirichletKernel (fun _ ↦ 2) n x‖ ∂μ =
      μ.real (Ia \ Ib) * ((2 ^ a : ℝ) - (n' : ℝ)) := by
    refine hsetConst (hIa_m.diff hIb_m) fun x hx ↦ ?_
    have hDb : dirichletKernel (fun _ ↦ 2) (2 ^ b) x = 0 := by
      rw [← radix_const_two b]; exact dirichletKernel_radix_of_notMem hm hx.2
    have hDa : dirichletKernel (fun _ ↦ 2) (2 ^ a) x = (2 ^ a : ℂ) := by
      rw [← radix_const_two a]; simpa [radix_const_two] using dirichletKernel_radix_of_mem hm hx.1
    have hDn : dirichletKernel (fun _ ↦ 2) n x =
        vilenkinFun (fun _ ↦ 2) (2 ^ b - 2 ^ a) x * ((n' : ℂ) - (2 ^ a : ℂ)) := by
      rw [hn_eq, dirichletKernel_two_pow_sub_add hab hn'_lt x, dirichletKernel_two_pow_sub hab x,
        hDb, hDa, dirichletKernel_const_two_eq_nat_on_zeroCylinder hn'_lt.le hx.1]; ring
    have hnonpos : (n' : ℝ) - (2 ^ a : ℝ) ≤ 0 := sub_nonpos.2 (by exact_mod_cast hn'_lt.le)
    rw [hDn, norm_mul, norm_vilenkinFun, one_mul,
      show ((n' : ℂ) - (2 ^ a : ℂ)) = (((n' : ℝ) - (2 ^ a : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hnonpos]; ring
  have hsplit_n : ∫ x, ‖dirichletKernel (fun _ ↦ 2) n x‖ ∂μ =
      (∫ x in Ia \ Ib, ‖dirichletKernel (fun _ ↦ 2) n x‖ ∂μ) +
        (∫ x in Ib, ‖dirichletKernel (fun _ ↦ 2) n x‖ ∂μ) +
        (∫ x in Iaᶜ, ‖dirichletKernel (fun _ ↦ 2) n x‖ ∂μ) := by
    rw [← integral_add_compl hIa_m hf_n]; congr 1
    rw [← setIntegral_union disjoint_sdiff_self_left hIb_m hf_n.integrableOn
      hf_n.integrableOn, Set.sdiff_union_of_subset hIb_sub]
  have hμa : μ.real Ia = (2 ^ a : ℝ)⁻¹ := by
    simpa [Ia, radix_const_two] using haarMeasure_real_zeroCylinder hm a
  have hμb : μ.real Ib = (2 ^ b : ℝ)⁻¹ := by
    simpa [Ib, radix_const_two] using haarMeasure_real_zeroCylinder hm b
  have hμab : μ.real (Ia \ Ib) = (2 ^ a : ℝ)⁻¹ - (2 ^ b : ℝ)⁻¹ := by
    rw [measureReal_sdiff hIb_sub hIb_m, hμa, hμb]
  have hn_cast : (n : ℝ) = (2 ^ b : ℝ) - (2 ^ a : ℝ) + (n' : ℝ) := by
    rw [hn_eq, Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hab.le)]
    push_cast; rfl
  rw [lebesgueConst_def, lebesgueConst_def, hsplit_n, ← integral_add_compl hIa_m hf_n',
    hcompl, hIb_n, hIab_n, hIa_n', hμa, hμb, hμab, hn_cast]
  field_simp [show (2 ^ a : ℝ) ≠ 0 by positivity, show (2 ^ b : ℝ) ≠ 0 by positivity]; ring

/-- Schipp--Wade--Simon--Pál lower bound (sharp quarter factor):
`binaryVariation n / 4 ≤ lebesgueConst (fun _ ↦ 2) hm n`. -/
theorem binaryVariation_div_four_le_lebesgueConst_two (hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k)
    (n : ℕ) :
    (binaryVariation n : ℝ) / 4 ≤ lebesgueConst (fun _ ↦ 2) hm n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨a, b, n', hab, hn_eq, hn'_lt, hcase⟩ := binary_run_decomp (Nat.pos_of_ne_zero hn0)
      have hdiff := lebesgueConst_sub_of_binary_run hm hab hn_eq hn'_lt
      have h2ab : (2 ^ a : ℝ) / (2 ^ b : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        exact_mod_cast (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hab :
          2 ^ a * 2 ≤ 2 ^ b)
      rcases hcase with ⟨rfl, hV⟩ | ⟨ha2, _, hn'_half, hV⟩
      · simp only [lebesgueConst_zero, sub_zero, Nat.cast_zero, mul_zero, zero_div] at hdiff
        rw [hV, Nat.cast_ofNat]; linarith
      · have hih := ih n' (by
          have := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hab); omega)
        have hn'_le : 2 * (n' : ℝ) / (2 ^ a : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ']; congr 1; omega
          exact_mod_cast (by omega : 2 * n' ≤ 2 ^ a)
        have h12 : (1 / 2 : ℝ) ≤ lebesgueConst (fun _ ↦ 2) hm n -
            lebesgueConst (fun _ ↦ 2) hm n' := by rw [hdiff]; nlinarith
        rw [hV, Nat.cast_add, Nat.cast_ofNat]; linarith

/-- Schipp--Wade--Simon--Pál lower bound (eighth factor):
`binaryVariation n / 8 ≤ lebesgueConst (fun _ ↦ 2) hm n`. -/
theorem binaryVariation_div_eight_le_lebesgueConst_two (hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k)
    (n : ℕ) :
    (binaryVariation n : ℝ) / 8 ≤ lebesgueConst (fun _ ↦ 2) hm n := by
  linarith [binaryVariation_div_four_le_lebesgueConst_two hm n,
    (Nat.cast_nonneg (binaryVariation n) : (0 : ℝ) ≤ _)]

/-! ### Section 3: Fine's dyadic block summation and Cesàro asymptotic -/

private lemma div_two_pow_succ_xor_two_pow (k j : ℕ) :
    (k ^^^ 2 ^ j) / 2 ^ (j + 1) = k / 2 ^ (j + 1) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)), Nat.xor_zero]

private lemma xor_two_pow_lt_mul_iff (k M j : ℕ) :
    k ^^^ 2 ^ j < M * 2 ^ (j + 1) ↔ k < M * 2 ^ (j + 1) := by
  rw [← Nat.div_lt_iff_lt_mul (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity),
    div_two_pow_succ_xor_two_pow]

private lemma diffBit_xor_two_pow_add_self (k j : ℕ) :
    diffBit (k ^^^ 2 ^ j) j + diffBit k j = 1 := by
  have h1 := Nat.testBit_xor k (2 ^ j) j
  rw [Nat.testBit_two_pow, decide_eq_true rfl, Bool.xor_true] at h1
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h1
  have b0 : (k ^^^ 2 ^ j) / 2 ^ j % 2 = 1 - k / 2 ^ j % 2 := by
    have ha : (k ^^^ 2 ^ j) / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ j) with hb0 | hb1 <;> simp_all
  dsimp only [diffBit]
  rw [div_two_pow_succ_xor_two_pow, b0]
  have h1' : k / 2 ^ (j + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h0' : k / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

private lemma sum_range_xor_two_pow_eq (M j : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), f (k ^^^ 2 ^ j) =
      ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), f k := by
  refine Finset.sum_nbij (fun k ↦ k ^^^ 2 ^ j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact Finset.mem_range.2 ((xor_two_pow_lt_mul_iff k M j).2 (Finset.mem_range.1 hk))
  · intro k₁ _ k₂ _ heq
    have h := congrArg (· ^^^ 2 ^ j) heq
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero] at h
  · intro y hy
    refine ⟨y ^^^ 2 ^ j, Finset.mem_coe.2 (Finset.mem_range.2
      ((xor_two_pow_lt_mul_iff y M j).2 (Finset.mem_range.1 hy))), by
      simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩

private lemma sum_range_mul_mod_two (M : ℕ) : ∑ k ∈ Finset.range (M * 2), k % 2 = M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.sum_range_one]
    omega

private lemma sum_range_mul_diffBit (M j : ℕ) :
    ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), diffBit k j = M * 2 ^ j := by
  have hinv := sum_range_xor_two_pow_eq M j (diffBit · j)
  have hdouble : 2 * ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), diffBit k j = M * 2 ^ (j + 1) := by
    calc 2 * ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), diffBit k j
        = (∑ k ∈ Finset.range (M * 2 ^ (j + 1)), diffBit (k ^^^ 2 ^ j) j) +
            ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), diffBit k j := by rw [hinv, two_mul]
      _ = ∑ k ∈ Finset.range (M * 2 ^ (j + 1)), (diffBit (k ^^^ 2 ^ j) j + diffBit k j) :=
          Finset.sum_add_distrib.symm
      _ = M * 2 ^ (j + 1) := by
          rw [Finset.sum_congr rfl fun k _ ↦ diffBit_xor_two_pow_add_self k j]; simp
  have h2 : M * 2 ^ (j + 1) = 2 * (M * 2 ^ j) := by rw [pow_succ']; ring
  omega

/-- Fine's dyadic block sum formula for `binaryVariation` over `Finset.range (2 ^ n)`:
for every `n ≥ 1`, `∑ k ∈ Finset.range (2 ^ n), binaryVariation k = (n + 1) * 2 ^ (n - 1)`. -/
theorem sum_range_two_pow_binaryVariation {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (2 ^ n), binaryVariation k = (n + 1) * 2 ^ (n - 1) := by
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      binaryVariation k = k % 2 + ∑ j ∈ Finset.range n, diffBit k j := fun k hk ↦
    binaryVariation_eq_sum_range (Finset.mem_range.1 hk)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
  have hmod : ∑ k ∈ Finset.range (2 ^ n), k % 2 = 2 ^ (n - 1) := by
    rw [show 2 ^ n = 2 ^ (n - 1) * 2 by rw [← pow_succ]; congr 1; omega]
    exact sum_range_mul_mod_two (2 ^ (n - 1))
  have hdiff : ∀ j ∈ Finset.range n,
      ∑ k ∈ Finset.range (2 ^ n), diffBit k j = 2 ^ (n - 1) := fun j hj ↦ by
    have hj_lt : j < n := Finset.mem_range.1 hj
    rw [show 2 ^ n = 2 ^ (n - 1 - j) * 2 ^ (j + 1) by rw [← pow_add]; congr 1; omega,
      sum_range_mul_diffBit, ← pow_add]
    congr 1; omega
  rw [hmod, Finset.sum_congr rfl hdiff]
  simp [Finset.sum_const, Finset.card_range]; ring

/-- Fine's dyadic block sum formula for `binaryVariation` over `Finset.Icc 1 (2 ^ n)`:
for every `n ≥ 1`, `∑ k ∈ Finset.Icc 1 (2 ^ n), binaryVariation k = (n + 1) * 2 ^ (n - 1) + 2`. -/
theorem sum_Icc_two_pow_binaryVariation {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (2 ^ n), binaryVariation k = (n + 1) * 2 ^ (n - 1) + 2 := by
  have hsplit : Finset.range (2 ^ n + 1) = insert 0 (Finset.Icc 1 (2 ^ n)) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hrange := congrArg (Finset.sum · binaryVariation) hsplit
  rw [Finset.sum_range_succ, Finset.sum_insert (by simp), sum_range_two_pow_binaryVariation hn,
    binaryVariation_two_pow, binaryVariation_zero, zero_add] at hrange
  exact hrange.symm

private lemma sum_range_diffBit_bounds (N j : ℕ) :
    (N : ℝ) / 2 - (2 ^ j : ℝ) ≤ (∑ k ∈ Finset.range N, (diffBit k j : ℝ)) ∧
      (∑ k ∈ Finset.range N, (diffBit k j : ℝ)) ≤ (N : ℝ) / 2 + (2 ^ (j + 1) : ℝ) := by
  set B := 2 ^ (j + 1); set q := N / B; set r := N % B
  have hN_eq : q * B + r = N := by dsimp only [q, r]; rw [mul_comm]; exact Nat.div_add_mod N B
  have hr_lt : r < B := Nat.mod_lt N (by positivity)
  have hqb_le : q * B ≤ N := Nat.le.intro hN_eq
  have hsum_ge : q * 2 ^ j ≤ ∑ k ∈ Finset.range N, diffBit k j :=
    (sum_range_mul_diffBit q j).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.range_mono hqb_le))
  have hdiff_le : ∑ k ∈ Finset.range N, diffBit k j ≤ q * 2 ^ j + r := by
    rw [← Finset.sum_range_add_sum_Ico _ hqb_le, sum_range_mul_diffBit]
    have htail : ∑ k ∈ Finset.Ico (q * B) N, diffBit k j ≤ r :=
      (Finset.sum_le_sum fun k _ ↦ diffBit_le_one k j).trans (by simp; omega)
    omega
  have hN_real : (N : ℝ) = (q : ℝ) * (2 * (2 ^ j : ℝ)) + (r : ℝ) := by
    exact_mod_cast (by simpa [B, pow_succ'] using hN_eq.symm : N = q * (2 * 2 ^ j) + r)
  have hr_half : (r : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
    simpa [pow_succ'] using (by exact_mod_cast hr_lt.le : (r : ℝ) ≤ (2 ^ (j + 1) : ℝ))
  have hge_r : (q : ℝ) * (2 ^ j : ℝ) ≤ ∑ k ∈ Finset.range N, (diffBit k j : ℝ) := by
    exact_mod_cast hsum_ge
  have hle_r : ∑ k ∈ Finset.range N, (diffBit k j : ℝ) ≤ (q : ℝ) * (2 ^ j : ℝ) + (r : ℝ) := by
    exact_mod_cast hdiff_le
  constructor <;> linarith [pow_succ' (2 : ℝ) j]

private lemma cesaro_sum_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n : ℝ) * (n : ℝ) / 2 - (n : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) ∧
      (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ) ≤
        (Nat.log 2 n : ℝ) * (n : ℝ) / 2 + 4 * (n : ℝ) + (Nat.log 2 n : ℝ) + 2) := by
  set L := Nat.log 2 n
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hIcc_eq : ∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ) =
      (∑ k ∈ Finset.range n, (binaryVariation k : ℝ)) + (binaryVariation n : ℝ) := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h := congrArg (Finset.sum · (fun k ↦ (binaryVariation k : ℝ))) hsplit
    rw [Finset.sum_range_succ, Finset.sum_insert (by simp), binaryVariation_zero] at h
    simpa using h.symm
  have hterm : ∀ k ∈ Finset.range n, (binaryVariation k : ℝ) =
      ((k % 2 : ℕ) : ℝ) + ∑ j ∈ Finset.range (L + 1), (diffBit k j : ℝ) := fun k hk ↦ by
    rw [binaryVariation_eq_sum_range (lt_trans (Finset.mem_range.1 hk) hn_lt), Nat.cast_add,
      Nat.cast_sum]; rfl
  constructor
  · have hpow : ∑ j ∈ Finset.range L, (2 ^ j : ℝ) ≤ (n : ℝ) := by
      have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast (by rw [sum_range_two_pow_eq]; omega : ∑ j ∈ Finset.range L, 2 ^ j ≤ n)
    calc (L : ℝ) * (n : ℝ) / 2 - (n : ℝ)
        ≤ ∑ j ∈ Finset.range L, ((n : ℝ) / 2 - (2 ^ j : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
      _ ≤ ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range n, (diffBit k j : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (sum_range_diffBit_bounds n j).1
      _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range L, (diffBit k j : ℝ) := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range n, (binaryVariation k : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [hterm k hk, Finset.sum_range_succ]
          linarith [(Nat.cast_nonneg (k % 2) : (0 : ℝ) ≤ _),
            (Nat.cast_nonneg (diffBit k L) : (0 : ℝ) ≤ _)]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ) := by
          rw [hIcc_eq]; linarith [(Nat.cast_nonneg (binaryVariation n) : (0 : ℝ) ≤ _)]
  · have hVn : (binaryVariation n : ℝ) ≤ (L : ℝ) + 2 :=
      by exact_mod_cast binaryVariation_le_of_lt_two_pow hn_lt
    have hmod : ∑ k ∈ Finset.range n, ((k % 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦
        (by exact_mod_cast (by omega : k % 2 ≤ 1) : ((k % 2 : ℕ) : ℝ) ≤ 1)).trans (by simp)
    have hpow : ∑ j ∈ Finset.range L, (2 ^ (j + 1) : ℝ) ≤ 2 * (n : ℝ) := by
      have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : ∑ j ∈ Finset.range L, 2 ^ (j + 1) = 2 * ∑ j ∈ Finset.range L, 2 ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' 2 j
      exact_mod_cast (by rw [h2, sum_range_two_pow_eq]; omega :
        ∑ j ∈ Finset.range L, 2 ^ (j + 1) ≤ 2 * n)
    have hL_term : ∑ k ∈ Finset.range n, (diffBit k L : ℝ) ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦
        (by exact_mod_cast diffBit_le_one k L : (diffBit k L : ℝ) ≤ 1)).trans (by simp)
    have hmain : ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range n, (diffBit k j : ℝ) ≤
        (L : ℝ) * (n : ℝ) / 2 + 2 * (n : ℝ) := by
      calc ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range n, (diffBit k j : ℝ)
          ≤ ∑ j ∈ Finset.range L, ((n : ℝ) / 2 + (2 ^ (j + 1) : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ (sum_range_diffBit_bounds n j).2
        _ = (L : ℝ) * (n : ℝ) / 2 + ∑ j ∈ Finset.range L, (2 ^ (j + 1) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) * (n : ℝ) / 2 + 2 * (n : ℝ) := by linarith
    rw [hIcc_eq, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_range_succ]; linarith

/-- Fine's Cesàro asymptotic for binary variation:
`(∑ k ∈ Finset.Icc 1 n, V(k)) / (n * log n) → 1 / (2 * log 2)` as `n → ∞`. -/
theorem tendsto_cesaro_binaryVariation :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) / ((n : ℝ) * Real.log n))
      Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : ∀ {g : ℕ → ℝ}, Filter.Tendsto g Filter.atTop Filter.atTop → ∀ c : ℝ,
      Filter.Tendsto (fun n ↦ c / g n) Filter.atTop (nhds 0) := fun hg c ↦ by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul c (tendsto_inv_atTop_zero.comp hg)
  let lo : ℕ → ℝ := fun n ↦ 1 / (2 * Real.log 2) - 3 / (2 * Real.log n)
  let hi : ℕ → ℝ := fun n ↦ 1 / (2 * Real.log 2) + 6 / Real.log n + 2 / ((n : ℝ) * Real.log n)
  have hlo_lim : Filter.Tendsto lo Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
    simpa [lo] using tendsto_const_nhds.sub
      (hinv_zero (Filter.Tendsto.const_mul_atTop (by norm_num) hlogn) 3)
  have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
    simpa [hi] using (tendsto_const_nhds.add (hinv_zero hlogn 6)).add
      (hinv_zero ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀ hlogn) 2)
  have hbounds : ∀ᶠ n : ℕ in Filter.atTop,
      lo n ≤ (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) / ((n : ℝ) * Real.log n) ∧
      (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) / ((n : ℝ) * Real.log n) ≤ hi n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    set L := Nat.log 2 n
    have hnpos : (0 : ℝ) < n := by positivity
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hden_pos : 0 < (n : ℝ) * Real.log n := mul_pos hnpos hlogn_pos
    have hL_ge : Real.log n / Real.log 2 - 1 ≤ (L : ℝ) := by
      have hlt : (n : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have h := Real.log_lt_log hnpos hlt
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_succ,
        ← div_lt_iff₀ hlog2] at h; linarith
    have hL_le : (L : ℝ) ≤ Real.log n / Real.log 2 := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ L : ℕ))
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ L : ℕ) : ℝ) ≤ n)
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, ← le_div_iff₀ hlog2] at h
    have hL_n : (L : ℝ) ≤ 2 * (n : ℝ) := by
      have : L < 2 ^ L := Nat.lt_pow_self (by norm_num : 1 < 2)
      have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast (by omega : L ≤ 2 * n)
    have hcb := cesaro_sum_bounds hn
    refine ⟨(le_div_iff₀ hden_pos).2 ?_, (div_le_iff₀ hden_pos).2 ?_⟩
    · rw [show lo n * ((n : ℝ) * Real.log n) = (n : ℝ) * (Real.log n / (2 * Real.log 2) - 3 / 2)
        by dsimp only [lo]; field_simp [hlog2.ne', hlogn_pos.ne']]
      nlinarith [show Real.log n / (2 * Real.log 2) = (Real.log n / Real.log 2) / 2 by ring,
        hcb.1]
    · rw [show hi n * ((n : ℝ) * Real.log n) =
        (n : ℝ) * Real.log n / (2 * Real.log 2) + 6 * (n : ℝ) + 2
        by dsimp only [hi]; field_simp [hlog2.ne', hlogn_pos.ne']]
      nlinarith [show (Real.log n / Real.log 2) * (n : ℝ) / 2 =
        (n : ℝ) * Real.log n / (2 * Real.log 2) by ring, hcb.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end Vilenkin
