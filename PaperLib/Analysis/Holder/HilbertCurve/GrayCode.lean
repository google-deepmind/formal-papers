module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# Binary-Reflected Gray Codes and Hypercube Orientation Frames

This module develops the binary-reflected Gray code `PaperLib.Nat.grayCode` (`k ↦ k ^^^ (k / 2)`),
its prefix-exclusive-or inverse `PaperLib.Nat.grayCodeInv`, its `2`-adic step formula and unit
Hamming adjacency (stated on `Nat.bitHammingDist` from `PaperLib.Data.Nat.Popcount`), and the
Hamilton–Butz child subcube entry vertices `PaperLib.Nat.hilbertEntry`, exit vertices
`PaperLib.Nat.hilbertExit`, internal traversal directions `PaperLib.Nat.hilbertDir`, cyclic
coordinate shifts `PaperLib.Nat.hilbertCoordEquiv` / `PaperLib.Nat.hilbertShift`, and affine
hypercube orientations `PaperLib.Nat.hilbertOrient` / `PaperLib.Nat.hilbertOrientEquiv` together
with their inter-subcube face-gluing identities under standard Lean axioms.

## Main definitions

* `PaperLib.Nat.grayCode`, `PaperLib.Nat.grayCodeInv`, `PaperLib.Nat.grayCodeEquiv`:
  binary-reflected Gray code, prefix-XOR inverse, and bundled bijection on `Fin (2 ^ d)`.
* `PaperLib.Nat.hilbertEntry`, `PaperLib.Nat.hilbertExit`, `PaperLib.Nat.hilbertDir`:
  Hamilton–Butz child subcube entry vertex, exit vertex, and internal traversal axis.
* `PaperLib.Nat.hilbertCoordEquiv`, `PaperLib.Nat.hilbertShift`, `PaperLib.Nat.hilbertShiftInv`,
  `PaperLib.Nat.hilbertOrient`, `PaperLib.Nat.hilbertOrientEquiv`: cyclic coordinate permutation
  and affine hypercube orientation mapping `0` to `PaperLib.Nat.hilbertEntry q` and `2 ^ (d - 1)`
  to `PaperLib.Nat.hilbertExit d q`.

## Main results

* `PaperLib.Nat.grayCode_xor_grayCode_succ`, `PaperLib.Nat.bitHammingDist_eq_one_of_xor_eq_two_pow`,
  `PaperLib.Nat.bitHammingDist_grayCode_succ`, `PaperLib.Nat.bitHammingDist_eq_sum_abs_int`,
  `PaperLib.Nat.sum_abs_testBit_grayCode_sub_succ`: `2`-adic consecutive Gray-code step and unit
  Hamming distance via `Nat.bitHammingDist`.
* `PaperLib.Nat.bitHammingDist_hilbertOrient`, `PaperLib.Nat.hilbertExit_xor_hilbertEntry_succ`,
  `PaperLib.Nat.testBit_hilbertExit_eq_testBit_hilbertEntry_succ_of_ne`,
  `PaperLib.Nat.testBit_hilbertEntry_succ_at_step`, `PaperLib.Nat.testBit_hilbertExit_at_step`:
  Hamming isometry and inter-subcube face gluing across consecutive Gray-code orthants.

## References

* J. Alber and R. Niedermeier, *On Multidimensional Curves with Hilbert Property*, Theory Comput.
  Syst. **33** (2000), 295–312, DOI `10.1007/s002240010003`.
* M. Bader, *Space-Filling Curves*, Springer, 2012, DOI `10.1007/978-3-642-31046-1`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511623813`.
* H. Sagan, *Space-Filling Curves*, Springer, 1994, DOI `10.1007/978-1-4612-0871-6`.
* Michael Griebel, Marc Alexander Schweitzer, Lukas Troska, *A Dimension-Oblivious Domain
  Decomposition Method Based on Space-Filling Curves*, arXiv:2110.11211 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Bitwise arithmetic helpers -/

private lemma xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  have h1 := congr_arg (· ^^^ b) h
  simpa [xor_cancel_right] using h1

private lemma div_two_testBit (k j : ℕ) : (k / 2).testBit j = k.testBit (j + 1) := by
  rw [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.add_comm]

private lemma two_mul_testBit_zero (m : ℕ) : (2 * m).testBit 0 = false := by
  simp [Nat.testBit_zero]

private lemma two_mul_add_one_testBit_zero (m : ℕ) : (2 * m + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]

private lemma two_mul_testBit_succ (m j : ℕ) : (2 * m).testBit (j + 1) = m.testBit j := by
  rw [← div_two_testBit, Nat.mul_div_right m (by decide : 0 < 2)]

private lemma two_mul_add_one_testBit_succ (m j : ℕ) :
    (2 * m + 1).testBit (j + 1) = m.testBit j := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [← div_two_testBit, hdiv]

private lemma add_two_pow_eq_xor_of_lt {a d : ℕ} (ha : a < 2 ^ d) :
    a + 2 ^ d = a ^^^ 2 ^ d := by
  induction d generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ d ih =>
    have hdiv : a / 2 < 2 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [Nat.pow_succ] using ha
    apply eq_of_testBit_eq; intro j
    cases j with
    | zero =>
      have hpow : (2 ^ (d + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
      simp [Nat.testBit_zero, Nat.add_mod, hpow]
    | succ j =>
      have hadd_div : (a + 2 ^ (d + 1)) / 2 = a / 2 + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hpow_div : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ]; omega
      rw [← div_two_testBit, hadd_div, ih hdiv, ← hpow_div, ← Nat.xor_div_two, div_two_testBit]

private lemma two_pow_sub_one_sub_eq_xor {d t : ℕ} (ht : t < 2 ^ d) :
    2 ^ d - 1 - t = (2 ^ d - 1) ^^^ t := by
  induction d generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; rfl
  | succ d ih =>
    have ht_div : t / 2 < 2 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [Nat.pow_succ] using ht
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    apply eq_of_testBit_eq; intro j
    cases j with
    | zero =>
      have h1 : (2 ^ (d + 1) - 1 - t) % 2 = 1 - t % 2 := by rw [Nat.pow_succ]; omega
      have h2 : (2 ^ (d + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_zero, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, h1, h2]
      rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod <;> simp [hmod]
    | succ j =>
      have hdiv_sub : (2 ^ (d + 1) - 1 - t) / 2 = 2 ^ d - 1 - t / 2 := by rw [Nat.pow_succ]; omega
      have hdiv_ones : (2 ^ (d + 1) - 1) / 2 = 2 ^ d - 1 := by rw [Nat.pow_succ]; omega
      rw [← div_two_testBit, hdiv_sub, ih ht_div, ← hdiv_ones, ← Nat.xor_div_two, div_two_testBit]

/-! ### Binary-reflected Gray code and prefix-XOR inverse -/

/-- The binary-reflected Gray code `g(k) = k ⊕ ⌊k / 2⌋`. -/
def grayCode (k : ℕ) : ℕ := k ^^^ (k / 2)

lemma grayCode_def (k : ℕ) : grayCode k = k ^^^ (k / 2) := by rfl

@[simp, grind =] lemma grayCode_zero : grayCode 0 = 0 := by rfl

@[simp, grind =] lemma grayCode_one : grayCode 1 = 1 := by rfl

@[simp, grind =]
lemma testBit_grayCode (k j : ℕ) :
    (grayCode k).testBit j = (k.testBit j != k.testBit (j + 1)) := by
  rw [grayCode_def, testBit_xor, div_two_testBit]

lemma grayCode_xor (a b : ℕ) : grayCode (a ^^^ b) = grayCode a ^^^ grayCode b := by
  rw [grayCode_def, grayCode_def, grayCode_def, Nat.xor_div_two]; ac_rfl

lemma grayCode_div_two (k : ℕ) : grayCode k / 2 = grayCode (k / 2) := by
  rw [grayCode_def, grayCode_def, Nat.xor_div_two]

@[simp, grind =]
lemma grayCode_eq_zero_iff {k : ℕ} : grayCode k = 0 ↔ k = 0 := by
  constructor
  · intro hk
    by_contra hne
    have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide : 1 < 2)
    have heq : k = k / 2 := eq_of_xor_eq_zero hk
    omega
  · rintro rfl; rfl

/-- The prefix-exclusive-or inverse `g⁻¹(m) = ⨁_{r ≥ 0} ⌊m / 2^r⌋` of the binary-reflected Gray
code. -/
def grayCodeInv (m : ℕ) : ℕ :=
  if m = 0 then 0 else m ^^^ grayCodeInv (m / 2)
termination_by m
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹m ≠ 0›) (by decide : 1 < 2)

lemma grayCodeInv_def (m : ℕ) : grayCodeInv m = if m = 0 then 0 else m ^^^ grayCodeInv (m / 2) := by
  rw [grayCodeInv]

@[simp, grind =] lemma grayCodeInv_zero : grayCodeInv 0 = 0 := by rw [grayCodeInv_def]; rfl

lemma grayCodeInv_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    grayCodeInv m = m ^^^ grayCodeInv (m / 2) := by
  rw [grayCodeInv_def, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]

@[simp, grind =] lemma grayCodeInv_one : grayCodeInv 1 = 1 := by
  rw [grayCodeInv_of_ne_zero one_ne_zero]; simp

private lemma foldl_xor_shift (m : ℕ) :
    ∀ (k init : ℕ),
      (List.range k).foldl (fun acc r ↦ acc ^^^ (m / 2 ^ r)) init =
        init ^^^ (List.range k).foldl (fun acc r ↦ acc ^^^ (m / 2 ^ r)) 0
  | 0, init => by simp
  | k + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, foldl_xor_shift m k init, Nat.xor_assoc]

/-- Finite prefix-exclusive-or representation `g⁻¹(m) = ⨁_{r=0}^{n-1} ⌊m / 2^r⌋` whenever
`m < 2 ^ n`. -/
theorem grayCodeInv_eq_foldl_xor {m n : ℕ} (hm : m < 2 ^ n) :
    grayCodeInv m = (List.range n).foldl (fun acc r ↦ acc ^^^ (m / 2 ^ r)) 0 := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_xor]
    have hshift :
        (List.range n).foldl (fun acc r ↦ acc ^^^ (m / 2 ^ (r + 1))) m =
          m ^^^ (List.range n).foldl (fun acc r ↦ acc ^^^ ((m / 2) / 2 ^ r)) 0 := by
      have hfun :
          (fun acc r ↦ acc ^^^ (m / 2 ^ (r + 1))) =
            (fun acc r ↦ acc ^^^ ((m / 2) / 2 ^ r)) := by
        funext acc r
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hfun, foldl_xor_shift]
    have hm_div : m / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [Nat.pow_succ] using hm
    rw [hshift, ← ih hm_div]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · exact grayCodeInv_of_ne_zero hm0

/-- Finite prefix-exclusive-or representation `g⁻¹(m) = ⨁_{r=0}^{m-1} ⌊m / 2^r⌋` valid for all
`m : ℕ`. -/
theorem grayCodeInv_eq_foldl_xor_self (m : ℕ) :
    grayCodeInv m = (List.range m).foldl (fun acc r ↦ acc ^^^ (m / 2 ^ r)) 0 :=
  grayCodeInv_eq_foldl_xor Nat.lt_two_pow_self

/-- `Nat.grayCodeInv` is a left inverse to `Nat.grayCode` on all of `ℕ`. -/
@[simp, grind =]
theorem grayCodeInv_grayCode (k : ℕ) : grayCodeInv (grayCode k) = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hgk : grayCode k ≠ 0 := mt grayCode_eq_zero_iff.mp hk
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide : 1 < 2)
      rw [grayCodeInv_of_ne_zero hgk, grayCode_div_two, ih (k / 2) hlt, grayCode_def,
        xor_cancel_right]

/-- `Nat.grayCodeInv` is a right inverse to `Nat.grayCode` on all of `ℕ`. -/
@[simp, grind =]
theorem grayCode_grayCodeInv (m : ℕ) : grayCode (grayCodeInv m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide : 1 < 2)
      rw [grayCodeInv_of_ne_zero hm, grayCode_xor, ih (m / 2) hlt, grayCode_def,
        xor_cancel_right]

/-- The binary-reflected Gray code is a bijection on `ℕ`. -/
theorem grayCode_bijective : Function.Bijective grayCode :=
  ⟨Function.LeftInverse.injective grayCodeInv_grayCode,
    Function.RightInverse.surjective grayCode_grayCodeInv⟩

/-- The prefix-XOR Gray-code inverse is a bijection on `ℕ`. -/
theorem grayCodeInv_bijective : Function.Bijective grayCodeInv :=
  ⟨Function.LeftInverse.injective grayCode_grayCodeInv,
    Function.RightInverse.surjective grayCodeInv_grayCode⟩

theorem grayCode_injective : Function.Injective grayCode :=
  grayCode_bijective.injective

private lemma grayCodeInv_lt_two_pow {m d : ℕ} (hm : m < 2 ^ d) : grayCodeInv m < 2 ^ d := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [hm]
    · rw [grayCodeInv_of_ne_zero hm0]
      exact Nat.xor_lt_two_pow hm (ih (m / 2)
        (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide))
        (lt_of_le_of_lt (Nat.div_le_self m 2) hm))

@[simp, grind =]
lemma grayCode_lt_two_pow_iff {k d : ℕ} : grayCode k < 2 ^ d ↔ k < 2 ^ d :=
  ⟨fun h ↦ grayCodeInv_grayCode k ▸ grayCodeInv_lt_two_pow h,
    fun h ↦ Nat.xor_lt_two_pow h (lt_of_le_of_lt (Nat.div_le_self k 2) h)⟩

@[simp, grind =]
lemma grayCodeInv_lt_two_pow_iff {m d : ℕ} : grayCodeInv m < 2 ^ d ↔ m < 2 ^ d := by
  rw [← grayCode_lt_two_pow_iff, grayCode_grayCodeInv]

/-- The binary-reflected Gray code restricted to `{0, ..., 2 ^ d - 1}` as a bijection on
`Fin (2 ^ d)`. -/
def grayCodeEquiv (d : ℕ) : Fin (2 ^ d) ≃ Fin (2 ^ d) where
  toFun k := ⟨grayCode k.val, grayCode_lt_two_pow_iff.mpr k.isLt⟩
  invFun m := ⟨grayCodeInv m.val, grayCodeInv_lt_two_pow_iff.mpr m.isLt⟩
  left_inv k := Fin.ext (grayCodeInv_grayCode k.val)
  right_inv m := Fin.ext (grayCode_grayCodeInv m.val)

lemma grayCodeEquiv_def (d : ℕ) (k : Fin (2 ^ d)) :
    grayCodeEquiv d k = ⟨grayCode k.val, grayCode_lt_two_pow_iff.mpr k.isLt⟩ := by rfl

@[simp, grind =]
lemma val_grayCodeEquiv (d : ℕ) (k : Fin (2 ^ d)) : (grayCodeEquiv d k).val = grayCode k.val := by
  rfl

@[simp, grind =]
lemma val_grayCodeEquiv_symm (d : ℕ) (m : Fin (2 ^ d)) :
    ((grayCodeEquiv d).symm m).val = grayCodeInv m.val := by rfl

/-! ### Endpoints, reflection symmetry, 2-adic step, and Hamming distance -/

/-- At the upper endpoint `2 ^ d - 1` (`d ≥ 1`), the Gray code takes value `2 ^ (d - 1)`. -/
theorem grayCode_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    grayCode (2 ^ d - 1) = 2 ^ (d - 1) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [Nat.add_sub_cancel_left]
  apply eq_of_testBit_eq
  intro j
  rw [testBit_grayCode, testBit_two_pow_sub_one, testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hj1 : j < 1 + d'
  · by_cases hj2 : j + 1 < 1 + d'
    · have hne : d' ≠ j := by omega
      simp [hj1, hj2, hne]
    · have heq : d' = j := by omega
      subst heq
      have hlt1 : d' < 1 + d' := by omega
      have hnlt2 : ¬ d' + 1 < 1 + d' := by omega
      simp [hlt1, hnlt2]
  · have hj2 : ¬ j + 1 < 1 + d' := by omega
    have hne : d' ≠ j := by omega
    simp [hj1, hj2, hne]

/-- Reflection symmetry of the binary-reflected Gray code on `{0, ..., 2 ^ d - 1}`:
`g(2 ^ d - 1 - t) = g(t) ⊕ 2 ^ (d - 1)` for `d ≥ 1` and `t < 2 ^ d`. -/
theorem grayCode_two_pow_sub_one_sub {d t : ℕ} (hd : 1 ≤ d) (ht : t < 2 ^ d) :
    grayCode (2 ^ d - 1 - t) = grayCode t ^^^ 2 ^ (d - 1) := by
  rw [two_pow_sub_one_sub_eq_xor ht, grayCode_xor, grayCode_two_pow_sub_one hd, Nat.xor_comm]

@[simp, grind =]
theorem grayCode_two_mul_xor_succ (m : ℕ) :
    grayCode (2 * m) ^^^ grayCode (2 * m + 1) = 1 := by
  have hdiv0 : (2 * m) / 2 = m := by omega
  have hdiv1 : (2 * m + 1) / 2 = m := by omega
  have hxor : (2 * m) ^^^ (2 * m + 1) = 1 := by
    have heven : Even (2 * m) := even_two_mul m
    rw [← xor_one_of_even heven, xor_cancel_left]
  rw [grayCode_def, grayCode_def, hdiv0, hdiv1]
  calc
    ((2 * m) ^^^ m) ^^^ ((2 * m + 1) ^^^ m) = ((2 * m) ^^^ (2 * m + 1)) ^^^ (m ^^^ m) := by ac_rfl
    _ = 1 := by rw [hxor, Nat.xor_self, Nat.xor_zero]

theorem grayCode_odd_xor_succ (m : ℕ) :
    grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2) = 2 * (grayCode m ^^^ grayCode (m + 1)) := by
  apply eq_of_testBit_eq
  intro j
  have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
  cases j with
  | zero =>
    rw [testBit_xor, testBit_grayCode, testBit_grayCode, two_mul_testBit_zero,
      two_mul_add_one_testBit_zero, two_mul_add_one_testBit_succ, h2m2, two_mul_testBit_zero,
      two_mul_testBit_succ]
    have hbit : (m + 1).testBit 0 = !m.testBit 0 := by
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    rw [hbit]
    cases m.testBit 0 <;> rfl
  | succ j =>
    rw [testBit_xor, two_mul_testBit_succ, testBit_xor, testBit_grayCode, testBit_grayCode,
      two_mul_add_one_testBit_succ, two_mul_add_one_testBit_succ, h2m2, two_mul_testBit_succ,
      two_mul_testBit_succ, ← testBit_grayCode, ← testBit_grayCode]

/-- Consecutive Gray-code XOR step in terms of the odd-part factorization
`k + 1 = 2 ^ r * (2 * s + 1)`. -/
theorem grayCode_xor_grayCode_succ_of_eq {k r s : ℕ} (hk : k + 1 = 2 ^ r * (2 * s + 1)) :
    grayCode k ^^^ grayCode (k + 1) = 2 ^ r := by
  induction r generalizing k with
  | zero =>
    have hk0 : k = 2 * s := by simpa using hk
    subst hk0
    exact grayCode_two_mul_xor_succ s
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r * (2 * s + 1) :=
      Nat.mul_pos (Nat.two_pow_pos r) (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
    have hm' : m + 1 = 2 ^ r * (2 * s + 1) := by omega
    have hk1 : k = 2 * m + 1 := by
      rw [Nat.pow_succ', mul_assoc] at hk
      omega
    have hk2 : k + 1 = 2 * m + 2 := by omega
    rw [hk2, hk1, grayCode_odd_xor_succ, ih hm', Nat.pow_succ']

/-- Consecutive Gray-code values differ by XOR with `2 ^ padicValNat 2 (k + 1)`. -/
theorem grayCode_xor_grayCode_succ (k : ℕ) :
    grayCode k ^^^ grayCode (k + 1) = 2 ^ padicValNat 2 (k + 1) := by
  set r := padicValNat 2 (k + 1)
  set q := (k + 1).divMaxPow 2
  have hmul : 2 ^ r * q = k + 1 := by
    rw [mul_comm]
    exact divMaxPow_mul_pow_padicValNat 2 (k + 1)
  have hndvd : ¬ 2 ∣ q := not_dvd_divMaxPow (by decide : 1 < 2) (Nat.succ_ne_zero k)
  have hqodd : q = 2 * (q / 2) + 1 := by omega
  rw [hqodd] at hmul
  exact grayCode_xor_grayCode_succ_of_eq hmul.symm

private lemma popcount_eq_sum_testBit {d w : ℕ} (hw : w < 2 ^ d) :
    w.popcount = ∑ j : Fin d, if w.testBit j.val then 1 else 0 := by
  induction d generalizing w with
  | zero =>
    have hw0 : w = 0 := by omega
    subst hw0
    rw [Nat.popcount_zero]
    simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    rcases Nat.even_or_odd' w with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ d := by rw [Nat.pow_succ'] at hw; omega
      rw [Nat.popcount_two_mul, Fin.val_zero, two_mul_testBit_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih hm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, two_mul_testBit_succ]
    · have hm : m < 2 ^ d := by rw [Nat.pow_succ'] at hw; omega
      rw [Nat.popcount_two_mul_add_one, Fin.val_zero, two_mul_add_one_testBit_zero]
      simp only [↓reduceIte, ih hm, Nat.add_comm 1]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, two_mul_add_one_testBit_succ]

private lemma bitHammingDist_eq_sum_of_lt_two_pow {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    bitHammingDist u v = ∑ j : Fin d, if u.testBit j.val = v.testBit j.val then 0 else 1 := by
  rw [Nat.bitHammingDist_def, popcount_eq_sum_testBit (Nat.xor_lt_two_pow hu hv)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [testBit_xor]
  cases u.testBit j.val <;> cases v.testBit j.val <;> rfl

/-- Two numbers whose bitwise XOR is `2 ^ r` have unit Hamming distance. -/
theorem bitHammingDist_eq_one_of_xor_eq_two_pow {u v r : ℕ} (huv : u ^^^ v = 2 ^ r) :
    bitHammingDist u v = 1 := by
  rw [Nat.bitHammingDist_def, huv, Nat.popcount_two_pow]

/-- Consecutive Gray-code values have unit Hamming distance on `ℕ`. -/
theorem bitHammingDist_grayCode_succ (k : ℕ) :
    bitHammingDist (grayCode k) (grayCode (k + 1)) = 1 :=
  bitHammingDist_eq_one_of_xor_eq_two_pow (grayCode_xor_grayCode_succ k)

/-- For `u, v < 2 ^ d`, `Nat.bitHammingDist u v` cast to `ℤ` equals
`∑ j : Fin d, |bit_j(u) - bit_j(v)|`. -/
theorem bitHammingDist_eq_sum_abs_int {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    (bitHammingDist u v : ℤ) =
      ∑ j : Fin d, |(if u.testBit j.val then (1 : ℤ) else 0) -
        (if v.testBit j.val then 1 else 0)| := by
  rw [bitHammingDist_eq_sum_of_lt_two_pow hu hv, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases u.testBit j.val <;> cases v.testBit j.val <;> simp [abs_of_nonneg]

private lemma padicValNat_two_lt_of_lt_two_pow {n d : ℕ} (hn : 0 < n) (hlt : n < 2 ^ d) :
    padicValNat 2 n < d := by
  by_contra hge
  have hle : d ≤ padicValNat 2 n := Nat.le_of_not_lt hge
  have hdvd : 2 ^ padicValNat 2 n ∣ n := by rw [padicValNat_def]; exact pow_multiplicity_dvd 2 n
  have hpow_le : 2 ^ d ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle) (Nat.le_of_dvd hn hdvd)
  omega

/-- Sum-of-absolute-bit-differences form of unit Gray-code Hamming adjacency on
`{0, ..., 2 ^ d - 1}`. -/
theorem sum_abs_testBit_grayCode_sub_succ {d k : ℕ} (hk : k + 1 < 2 ^ d) :
    ∑ j : Fin d, |(if (grayCode k).testBit j.val then (1 : ℤ) else 0) -
      (if (grayCode (k + 1)).testBit j.val then 1 else 0)| = 1 := by
  have hk0 : grayCode k < 2 ^ d :=
    grayCode_lt_two_pow_iff.mpr (lt_trans (Nat.lt_succ_self k) hk)
  have hk1 : grayCode (k + 1) < 2 ^ d := grayCode_lt_two_pow_iff.mpr hk
  rw [← bitHammingDist_eq_sum_abs_int hk0 hk1, bitHammingDist_grayCode_succ, Nat.cast_one]

/-! ### Hamilton–Butz child subcube entry, exit, and internal traversal direction -/

/-- The Hamilton–Butz child subcube entry vertex `e(q)`: `0` at `q = 0`, and
`grayCode (2 * ((q - 1) / 2))` for `q ≥ 1`. -/
def hilbertEntry (q : ℕ) : ℕ := if q = 0 then 0 else grayCode (2 * ((q - 1) / 2))

lemma hilbertEntry_def (q : ℕ) :
    hilbertEntry q = if q = 0 then 0 else grayCode (2 * ((q - 1) / 2)) := by rfl

@[simp, grind =] lemma hilbertEntry_zero : hilbertEntry 0 = 0 := by rfl

@[simp, grind =] lemma hilbertEntry_one : hilbertEntry 1 = 0 := by rfl

lemma hilbertEntry_of_pos {q : ℕ} (hq : 0 < q) :
    hilbertEntry q = grayCode (2 * ((q - 1) / 2)) := by
  simp [hilbertEntry_def, Nat.ne_of_gt hq]

@[simp, grind =]
lemma hilbertEntry_two_mul_add_one (m : ℕ) : hilbertEntry (2 * m + 1) = grayCode (2 * m) := by
  rw [hilbertEntry_of_pos (by omega)]; congr 1; omega

@[simp, grind =]
lemma hilbertEntry_two_mul_add_two (m : ℕ) : hilbertEntry (2 * m + 2) = grayCode (2 * m) := by
  rw [hilbertEntry_of_pos (by omega)]; congr 1; omega

lemma hilbertEntry_of_lt_two {q : ℕ} (hq : q < 2) : hilbertEntry q = 0 := by
  rcases q with _ | _ | q
  · rfl
  · rfl
  · omega

lemma hilbertEntry_lt_two_pow {d q : ℕ} (hq : q < 2 ^ d) : hilbertEntry q < 2 ^ d := by
  by_cases hq0 : q = 0
  · subst hq0; simp [hq]
  · rw [hilbertEntry_of_pos (Nat.pos_of_ne_zero hq0), grayCode_lt_two_pow_iff]; omega

/-- The Hamilton–Butz child subcube exit vertex `f(q) = e(2 ^ d - 1 - q) ⊕ 2 ^ (d - 1)`. -/
def hilbertExit (d q : ℕ) : ℕ := hilbertEntry (2 ^ d - 1 - q) ^^^ 2 ^ (d - 1)

lemma hilbertExit_def (d q : ℕ) :
    hilbertExit d q = hilbertEntry (2 ^ d - 1 - q) ^^^ 2 ^ (d - 1) := by rfl

/-- At the final orthant `q = 2 ^ d - 1`, the exit vertex is `2 ^ (d - 1)`. -/
@[simp, grind =]
theorem hilbertExit_two_pow_sub_one (d : ℕ) : hilbertExit d (2 ^ d - 1) = 2 ^ (d - 1) := by
  simp [hilbertExit_def]

private lemma two_pow_ge_four_of_two_le {d : ℕ} (hd2 : 2 ≤ d) :
    4 ≤ 2 ^ d ∧ 2 * ((2 ^ d - 1 - 1) / 2) = 2 ^ d - 2 ∧
      2 ^ d - 1 = 2 * (2 ^ (d - 1) - 1) + 1 ∧ 2 ^ d - 2 = 2 * (2 ^ (d - 1) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd2
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (2 + k) = 4 * 2 ^ k := by rw [Nat.pow_add]
  have h3 : 2 ^ (2 + k - 1) = 2 * 2 ^ k := by
    have hsub : 2 + k - 1 = 1 + k := by omega
    rw [hsub, Nat.pow_add]
  omega

/-- At the initial orthant `q = 0` (`d ≥ 1`), the exit vertex is `1`. -/
theorem hilbertExit_zero {d : ℕ} (hd : 1 ≤ d) : hilbertExit d 0 = 1 := by
  obtain rfl | hd2 : d = 1 ∨ 2 ≤ d := by omega
  · simp [hilbertExit_def]
  · obtain ⟨_, heven, hstep, hprev⟩ := two_pow_ge_four_of_two_le hd2
    rw [hilbertExit_def, Nat.sub_zero, hilbertEntry_of_pos (by omega), heven,
      ← grayCode_two_pow_sub_one hd, hprev, hstep, grayCode_two_mul_xor_succ]

/-- Closed-form Gray-code expression `f(q) = g(2 ⌊(q - 1) / 2⌋ + 3)` for interior orthants
`1 ≤ q < 2 ^ d - 1`. -/
theorem hilbertExit_eq_grayCode {d q : ℕ} (hq1 : 1 ≤ q) (hq2 : q + 1 < 2 ^ d) :
    hilbertExit d q = grayCode (2 * ((q - 1) / 2) + 3) := by
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hdle : d ≤ 1 := by omega
    have hpow : 2 ^ d ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) hdle) (by decide)
    omega
  have hd1 : 1 ≤ d := by omega
  have hsub_pos : 0 < 2 ^ d - 1 - q := by omega
  obtain ⟨m, hm_eq, hqm⟩ : ∃ m, (q - 1) / 2 = m ∧ (q = 2 * m + 1 ∨ q = 2 * m + 2) :=
    ⟨(q - 1) / 2, rfl, by omega⟩
  obtain ⟨h4, _, _, _⟩ := two_pow_ge_four_of_two_le hd2
  have h2m3_lt : 2 * m + 3 < 2 ^ d := by omega
  have hdiv : 2 * ((2 ^ d - 1 - q - 1) / 2) = 2 ^ d - 1 - (2 * m + 3) := by omega
  rw [hm_eq, hilbertExit_def, hilbertEntry_of_pos hsub_pos, hdiv,
    grayCode_two_pow_sub_one_sub hd1 h2m3_lt, xor_cancel_right]

/-- For every even orthant `2 * m + 1 < 2 ^ d`, `hilbertExit d (2 * m) = grayCode (2 * m + 1)`. -/
theorem hilbertExit_two_mul {d m : ℕ} (hm : 2 * m + 1 < 2 ^ d) :
    hilbertExit d (2 * m) = grayCode (2 * m + 1) := by
  have hd1 : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    subst hd0; omega
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hilbertExit_zero hd1]
  · rw [hilbertExit_eq_grayCode (by omega) hm]; congr 1; omega

lemma hilbertExit_lt_two_pow {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    hilbertExit d q < 2 ^ d :=
  Nat.xor_lt_two_pow (hilbertEntry_lt_two_pow (by omega))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

/-- The internal traversal direction `δ(q) = log₂(e(q) ⊕ f(q))` of the `q`-th child subcube. -/
def hilbertDir (d q : ℕ) : ℕ := Nat.log 2 (hilbertEntry q ^^^ hilbertExit d q)

lemma hilbertDir_def (d q : ℕ) :
    hilbertDir d q = Nat.log 2 (hilbertEntry q ^^^ hilbertExit d q) := by rfl

private lemma grayCode_two_mul_xor_add_three (m : ℕ) :
    grayCode (2 * m) ^^^ grayCode (2 * m + 3) =
      grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2) := by
  have h3 :
      grayCode (2 * m) ^^^ grayCode (2 * m + 3) =
        (grayCode (2 * m) ^^^ grayCode (2 * m + 1)) ^^^
          (grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2)) ^^^
          (grayCode (2 * m + 2) ^^^ grayCode (2 * m + 3)) := by
    calc
      grayCode (2 * m) ^^^ grayCode (2 * m + 3) =
          (grayCode (2 * m) ^^^ (grayCode (2 * m + 1) ^^^ grayCode (2 * m + 1))) ^^^
            ((grayCode (2 * m + 2) ^^^ grayCode (2 * m + 2)) ^^^ grayCode (2 * m + 3)) := by simp
      _ = (grayCode (2 * m) ^^^ grayCode (2 * m + 1)) ^^^
            (grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2)) ^^^
            (grayCode (2 * m + 2) ^^^ grayCode (2 * m + 3)) := by ac_rfl
  have hstep2 : grayCode (2 * m + 2) ^^^ grayCode (2 * m + 3) = 1 := by
    have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
    have h2m3 : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
    rw [h2m2, h2m3, grayCode_two_mul_xor_succ]
  rw [h3, grayCode_two_mul_xor_succ m, hstep2]
  calc
    (1 ^^^ (grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2))) ^^^ 1 =
        (grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2)) ^^^ (1 ^^^ 1) := by ac_rfl
    _ = grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2) := by simp

private lemma hilbertEntry_xor_hilbertExit_exists_pow {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    ∃ r < d, hilbertEntry q ^^^ hilbertExit d q = 2 ^ r := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨0, by omega, ?_⟩
    rw [hilbertEntry_zero, hilbertExit_zero hd, Nat.zero_xor, Nat.pow_zero]
  · by_cases hlast : q = 2 ^ d - 1
    · subst hlast
      obtain rfl | hd2 : d = 1 ∨ 2 ≤ d := by omega
      · exact ⟨0, by omega, by rfl⟩
      · refine ⟨0, by omega, ?_⟩
        obtain ⟨_, heven, hstep, hprev⟩ := two_pow_ge_four_of_two_le hd2
        rw [hilbertEntry_of_pos (by omega), heven, hilbertExit_two_pow_sub_one,
          ← grayCode_two_pow_sub_one hd, hprev, hstep, grayCode_two_mul_xor_succ, Nat.pow_zero]
    · have hq1 : 1 ≤ q := by omega
      have hq2 : q + 1 < 2 ^ d := by omega
      obtain ⟨m, hm_eq, hqm⟩ : ∃ m, (q - 1) / 2 = m ∧ (q = 2 * m + 1 ∨ q = 2 * m + 2) :=
        ⟨(q - 1) / 2, rfl, by omega⟩
      refine ⟨padicValNat 2 (2 * m + 2), padicValNat_two_lt_of_lt_two_pow (by omega) (by omega),
        ?_⟩
      rw [hilbertEntry_of_pos hq1, hilbertExit_eq_grayCode hq1 hq2, hm_eq,
        grayCode_two_mul_xor_add_three, grayCode_xor_grayCode_succ (2 * m + 1)]

/-- For every `d ≥ 1` and `q < 2 ^ d`, the entry and exit vertices differ by
`2 ^ hilbertDir d q`. -/
theorem hilbertEntry_xor_hilbertExit {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    hilbertEntry q ^^^ hilbertExit d q = 2 ^ hilbertDir d q := by
  obtain ⟨r, _, hr⟩ := hilbertEntry_xor_hilbertExit_exists_pow hd hq
  rw [hilbertDir_def, hr, Nat.log_pow (by decide : 1 < 2)]

/-- For every `d ≥ 1` and `q < 2 ^ d`, the internal traversal axis satisfies
`hilbertDir d q < d`. -/
theorem hilbertDir_lt {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    hilbertDir d q < d := by
  obtain ⟨r, hr_lt, hr⟩ := hilbertEntry_xor_hilbertExit_exists_pow hd hq
  rw [hilbertDir_def, hr, Nat.log_pow (by decide : 1 < 2)]
  exact hr_lt

/-- The child entry and exit vertices lie at unit Hamming distance on `{0, 1}^d`. -/
theorem bitHammingDist_hilbertEntry_hilbertExit {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    bitHammingDist (hilbertEntry q) (hilbertExit d q) = 1 :=
  bitHammingDist_eq_one_of_xor_eq_two_pow (hilbertEntry_xor_hilbertExit hd hq)

/-! ### Cyclic coordinate shift and affine hypercube orientation -/

/-- The cyclic coordinate permutation on `Fin d` shifting coordinate `i` to
`(i + hilbertDir d q + 1) % d`, mapping `d - 1` to `hilbertDir d q` when `q < 2 ^ d`. -/
def hilbertCoordEquiv (d q : ℕ) : Fin d ≃ Fin d where
  toFun i := ⟨(i.val + (hilbertDir d q + 1) % d) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  invFun j := ⟨(j.val + d - (hilbertDir d q + 1) % d) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  left_inv i := by
    ext
    dsimp only
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    set s := (hilbertDir d q + 1) % d
    have hs : s < d := Nat.mod_lt _ hd
    have hsub : (i.val + s) % d + d - s = (i.val + s) % d + (d - s) := by omega
    rw [hsub, Nat.mod_add_mod]
    have hsum : i.val + s + (d - s) = i.val + d := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    ext
    dsimp only
    have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
    set s := (hilbertDir d q + 1) % d
    have hs : s < d := Nat.mod_lt _ hd
    rw [Nat.mod_add_mod]
    have hsum : j.val + d - s + s = j.val + d := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma hilbertCoordEquiv_def (d q : ℕ) (i : Fin d) :
    hilbertCoordEquiv d q i =
      ⟨(i.val + (hilbertDir d q + 1) % d) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

@[simp, grind =]
lemma val_hilbertCoordEquiv (d q : ℕ) (i : Fin d) :
    (hilbertCoordEquiv d q i).val = (i.val + (hilbertDir d q + 1) % d) % d := by rfl

@[simp, grind =]
lemma val_hilbertCoordEquiv_symm (d q : ℕ) (j : Fin d) :
    ((hilbertCoordEquiv d q).symm j).val = (j.val + d - (hilbertDir d q + 1) % d) % d := by rfl

/-- Under `(hilbertCoordEquiv d q).symm`, coordinate `j` pulls back to the reference exit axis
`d - 1` if and only if `j = hilbertDir d q` (`d ≥ 1`, `q < 2 ^ d`). -/
theorem hilbertCoordEquiv_symm_eq_pred_iff {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) (j : Fin d) :
    ((hilbertCoordEquiv d q).symm j).val = d - 1 ↔ j.val = hilbertDir d q := by
  have hδ : hilbertDir d q < d := hilbertDir_lt hd hq
  have hj : j.val < d := j.isLt
  rw [val_hilbertCoordEquiv_symm]
  by_cases htop : hilbertDir d q + 1 = d
  · have hmod : (hilbertDir d q + 1) % d = 0 := by rw [htop, Nat.mod_self]
    have hval : (j.val + d - 0) % d = j.val := by simp [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [hmod, hval]; omega
  · have hmod : (hilbertDir d q + 1) % d = hilbertDir d q + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hge : hilbertDir d q + 1 ≤ j.val
    · have hsub : j.val + d - (hilbertDir d q + 1) = (j.val - (hilbertDir d q + 1)) + d := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma valOfBits_lt_two_pow (d : ℕ) (P : Fin d → Bool) :
    (∑ j : Fin d, if P j then 2 ^ j.val else 0) < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ i : Fin d, if P i.castSucc then 2 ^ i.val else 0) < 2 ^ d :=
      ih (fun i ↦ P i.castSucc)
    cases P (Fin.last d) <;> simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
      Bool.false_eq_true, add_zero]
    · exact lt_trans hlow (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d))
    · rw [Nat.pow_succ]; omega

private lemma testBit_valOfBits (d : ℕ) (P : Fin d → Bool) (k : ℕ) :
    (∑ j : Fin d, if P j then 2 ^ j.val else 0).testBit k =
      if hk : k < d then P ⟨k, hk⟩ else false := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : (∑ i : Fin d, if P i.castSucc then 2 ^ i.val else 0) < 2 ^ d :=
      valOfBits_lt_two_pow d (fun i ↦ P i.castSucc)
    cases hlast : P (Fin.last d)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; rw [ih (fun i ↦ P i.castSucc)]
      by_cases hk : k < d
      · simp [hk, show k < d + 1 by omega, Fin.castSucc_mk]
      · by_cases hk' : k < d + 1
        · obtain rfl : k = d := by omega
          simp [hk', show (⟨k, hk'⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl, hlast]
        · simp [hk, hk']
    · simp only [↓reduceIte]
      rw [add_two_pow_eq_xor_of_lt hlow, testBit_xor, ih (fun i ↦ P i.castSucc),
        Nat.testBit_two_pow]
      by_cases hk : k < d
      · simp [hk, show k < d + 1 by omega, show d ≠ k by omega, Fin.castSucc_mk]
      · by_cases hk' : k < d + 1
        · obtain rfl : d = k := by omega
          simp [hk', show (⟨d, hk'⟩ : Fin (d + 1)) = Fin.last d from Fin.ext rfl, hlast]
        · simp [hk, hk', show d ≠ k by omega]

/-- The cyclic bit shift `σ_q(v)` on `{0, ..., 2 ^ d - 1}` shifting bit position `i` (`0 ≤ i < d`)
to `(i + hilbertDir d q + 1) % d`. -/
def hilbertShift (d q v : ℕ) : ℕ :=
  ∑ j : Fin d, if v.testBit ((j.val + d - (hilbertDir d q + 1) % d) % d) then 2 ^ j.val else 0

lemma hilbertShift_def (d q v : ℕ) :
    hilbertShift d q v =
      ∑ j : Fin d, if v.testBit ((j.val + d - (hilbertDir d q +
        1) % d) % d) then 2 ^ j.val else 0 := by
  rfl

/-- Inverse cyclic bit shift `σ_q⁻¹(v)` on `{0, ..., 2 ^ d - 1}`. -/
def hilbertShiftInv (d q v : ℕ) : ℕ :=
  ∑ i : Fin d, if v.testBit ((i.val + (hilbertDir d q + 1) % d) % d) then 2 ^ i.val else 0

lemma hilbertShiftInv_def (d q v : ℕ) :
    hilbertShiftInv d q v =
      ∑ i : Fin d, if v.testBit ((i.val + (hilbertDir d q + 1) % d) % d) then 2 ^ i.val else 0 := by
  rfl

@[simp, grind =] lemma hilbertShift_zero (d q : ℕ) : hilbertShift d q 0 = 0 := by
  simp [hilbertShift_def]

lemma hilbertShift_lt_two_pow (d q v : ℕ) : hilbertShift d q v < 2 ^ d := valOfBits_lt_two_pow d _

lemma hilbertShiftInv_lt_two_pow (d q v : ℕ) : hilbertShiftInv d q v < 2 ^ d :=
  valOfBits_lt_two_pow d _

@[simp, grind =]
lemma testBit_hilbertShift {d q v j : ℕ} (hj : j < d) :
    (hilbertShift d q v).testBit j = v.testBit ((j + d - (hilbertDir d q + 1) % d) % d) := by
  rw [hilbertShift_def, testBit_valOfBits]; simp [hj]

lemma testBit_hilbertShift_of_le {d q v j : ℕ} (hj : d ≤ j) :
    (hilbertShift d q v).testBit j = false := by
  have hnot : ¬ j < d := by omega
  rw [hilbertShift_def, testBit_valOfBits]; simp [hnot]

@[simp, grind =]
lemma testBit_hilbertShiftInv {d q v i : ℕ} (hi : i < d) :
    (hilbertShiftInv d q v).testBit i = v.testBit ((i + (hilbertDir d q + 1) % d) % d) := by
  rw [hilbertShiftInv_def, testBit_valOfBits]; simp [hi]

lemma testBit_hilbertShiftInv_of_le {d q v i : ℕ} (hi : d ≤ i) :
    (hilbertShiftInv d q v).testBit i = false := by
  have hnot : ¬ i < d := by omega
  rw [hilbertShiftInv_def, testBit_valOfBits]; simp [hnot]

@[simp, grind =]
lemma hilbertShiftInv_hilbertShift {d q v : ℕ} (hv : v < 2 ^ d) :
    hilbertShiftInv d q (hilbertShift d q v) = v := by
  apply eq_of_testBit_eq; intro i
  by_cases hi : i < d
  · rw [testBit_hilbertShiftInv hi, testBit_hilbertShift (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)),
      show ((i + (hilbertDir d q + 1) % d) % d + d - (hilbertDir d q + 1) % d) % d = i from
        congr_arg Fin.val ((hilbertCoordEquiv d q).symm_apply_apply ⟨i, hi⟩)]
  · rw [testBit_hilbertShiftInv_of_le (Nat.le_of_not_lt hi),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))]

@[simp, grind =]
lemma hilbertShift_hilbertShiftInv {d q v : ℕ} (hv : v < 2 ^ d) :
    hilbertShift d q (hilbertShiftInv d q v) = v := by
  apply eq_of_testBit_eq; intro j
  by_cases hj : j < d
  · rw [testBit_hilbertShift hj, testBit_hilbertShiftInv (Nat.mod_lt _ (Nat.zero_lt_of_lt hj)),
      show ((j + d - (hilbertDir d q + 1) % d) % d + (hilbertDir d q + 1) % d) % d = j from
        congr_arg Fin.val ((hilbertCoordEquiv d q).apply_symm_apply ⟨j, hj⟩)]
  · rw [testBit_hilbertShift_of_le (Nat.le_of_not_lt hj),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- `Nat.hilbertShift d q` maps the reference exit corner `2 ^ (d - 1)` to `2 ^ hilbertDir d q`. -/
theorem hilbertShift_two_pow_pred {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    hilbertShift d q (2 ^ (d - 1)) = 2 ^ hilbertDir d q := by
  have hδ : hilbertDir d q < d := hilbertDir_lt hd hq
  apply eq_of_testBit_eq; intro j
  by_cases hj : j < d
  · rw [testBit_hilbertShift hj, Nat.testBit_two_pow, Nat.testBit_two_pow]
    have hiff := hilbertCoordEquiv_symm_eq_pred_iff hd hq ⟨j, hj⟩
    simp only [val_hilbertCoordEquiv_symm] at hiff
    by_cases h1 : d - 1 = (j + d - (hilbertDir d q + 1) % d) % d
    · simp [h1, (hiff.mp h1.symm).symm]
    · simp [h1, show hilbertDir d q ≠ j from fun h ↦ h1 (hiff.mpr h.symm).symm]
  · rw [testBit_hilbertShift_of_le (Nat.le_of_not_lt hj), Nat.testBit_two_pow,
      decide_eq_false (by omega)]

/-- Cyclic bit permutation preserves Hamming distance on `{0, ..., 2 ^ d - 1}`. -/
theorem bitHammingDist_hilbertShift {d q u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    bitHammingDist (hilbertShift d q u) (hilbertShift d q v) = bitHammingDist u v := by
  rw [bitHammingDist_eq_sum_of_lt_two_pow (hilbertShift_lt_two_pow d q u)
    (hilbertShift_lt_two_pow d q v), bitHammingDist_eq_sum_of_lt_two_pow hu hv]
  have hrew : ∀ j : Fin d,
      (if (hilbertShift d q u).testBit j.val = (hilbertShift d q v).testBit j.val then 0 else 1) =
        if u.testBit ((hilbertCoordEquiv d q).symm j).val =
          v.testBit ((hilbertCoordEquiv d q).symm j).val then 0 else 1 := by
    intro j
    rw [testBit_hilbertShift j.isLt, testBit_hilbertShift j.isLt, val_hilbertCoordEquiv_symm]
  simp_rw [hrew]
  exact Equiv.sum_comp (hilbertCoordEquiv d q).symm
    (fun i : Fin d ↦ if u.testBit i.val = v.testBit i.val then 0 else 1)

/-- The `q`-th child hypercube orientation `Φ_{d, q}(v) = σ_q(v) ⊕ e(q)`. -/
def hilbertOrient (d q v : ℕ) : ℕ := hilbertShift d q v ^^^ hilbertEntry q

lemma hilbertOrient_def (d q v : ℕ) :
    hilbertOrient d q v = hilbertShift d q v ^^^ hilbertEntry q := by rfl

/-- `Φ_{d, q}(0) = e(q)`. -/
@[simp, grind =]
theorem hilbertOrient_zero (d q : ℕ) : hilbertOrient d q 0 = hilbertEntry q := by
  simp [hilbertOrient_def]

/-- `Φ_{d, q}(2 ^ (d - 1)) = f(q)` for `d ≥ 1` and `q < 2 ^ d`. -/
theorem hilbertOrient_two_pow_pred {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) :
    hilbertOrient d q (2 ^ (d - 1)) = hilbertExit d q := by
  rw [hilbertOrient_def, hilbertShift_two_pow_pred hd hq, ← hilbertEntry_xor_hilbertExit hd hq,
    Nat.xor_comm, xor_cancel_left]

lemma hilbertOrient_lt_two_pow {d q v : ℕ} (hq : q < 2 ^ d) : hilbertOrient d q v < 2 ^ d :=
  Nat.xor_lt_two_pow (hilbertShift_lt_two_pow d q v) (hilbertEntry_lt_two_pow hq)

@[simp, grind =]
lemma testBit_hilbertOrient {d q v j : ℕ} (hj : j < d) :
    (hilbertOrient d q v).testBit j =
      (v.testBit ((j + d - (hilbertDir d q + 1) % d) % d) != (hilbertEntry q).testBit j) := by
  rw [hilbertOrient_def, testBit_xor, testBit_hilbertShift hj]

/-- Each child hypercube orientation `Φ_{d, q}` preserves Hamming distance on
`{0, ..., 2 ^ d - 1}`. -/
theorem bitHammingDist_hilbertOrient {d q u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    bitHammingDist (hilbertOrient d q u) (hilbertOrient d q v) = bitHammingDist u v := by
  rw [hilbertOrient_def, hilbertOrient_def, Nat.bitHammingDist_xor_right,
    bitHammingDist_hilbertShift hu hv]

/-- The `q`-th child hypercube orientation bundled as a bijection on `Fin (2 ^ d)`. -/
def hilbertOrientEquiv (d q : ℕ) (hq : q < 2 ^ d) : Fin (2 ^ d) ≃ Fin (2 ^ d) where
  toFun v := ⟨hilbertOrient d q v.val, hilbertOrient_lt_two_pow hq⟩
  invFun w := ⟨hilbertShiftInv d q (w.val ^^^ hilbertEntry q), hilbertShiftInv_lt_two_pow d q _⟩
  left_inv v := by
    ext; dsimp only
    rw [hilbertOrient_def, xor_cancel_right, hilbertShiftInv_hilbertShift v.isLt]
  right_inv w := by
    ext; dsimp only
    have hw : w.val ^^^ hilbertEntry q < 2 ^ d :=
      Nat.xor_lt_two_pow w.isLt (hilbertEntry_lt_two_pow hq)
    rw [hilbertOrient_def, hilbertShift_hilbertShiftInv hw, xor_cancel_right]

@[simp, grind =]
lemma val_hilbertOrientEquiv (d q : ℕ) (hq : q < 2 ^ d) (v : Fin (2 ^ d)) :
    (hilbertOrientEquiv d q hq v).val = hilbertOrient d q v.val := by rfl

@[simp, grind =]
lemma val_hilbertOrientEquiv_symm (d q : ℕ) (hq : q < 2 ^ d) (w : Fin (2 ^ d)) :
    ((hilbertOrientEquiv d q hq).symm w).val = hilbertShiftInv d q (w.val ^^^ hilbertEntry q) := by
  rfl

/-! ### Bit-level exit identity and inter-subcube face gluing -/

/-- Bitwise formula relating `hilbertExit d q` to `hilbertDir d q` and `hilbertEntry q`:
for `j < d`, bit `j` of `f(q)` flips bit `j` of `e(q)` precisely at `j = δ(q)`. -/
theorem testBit_hilbertExit_eq_bne {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d) (j : Fin d) :
    (hilbertExit d q).testBit j.val =
      (decide (j.val = hilbertDir d q) != (hilbertEntry q).testBit j.val) := by
  have heq : hilbertExit d q = 2 ^ hilbertDir d q ^^^ hilbertEntry q := by
    rw [← hilbertEntry_xor_hilbertExit hd hq, Nat.xor_comm, xor_cancel_left]
  rw [heq, testBit_xor, Nat.testBit_two_pow]
  have hcomm : decide (hilbertDir d q = j.val) = decide (j.val = hilbertDir d q) := by
    simp [eq_comm]
  rw [hcomm]

/-- Inter-subcube face gluing: for every `0 ≤ q < 2 ^ d - 1`, the exit vertex `f(q)` in orthant
`g(q)` and the entry vertex `e(q + 1)` in orthant `g(q + 1)` satisfy
`f(q) ⊕ e(q + 1) = g(q) ⊕ g(q + 1)`. -/
theorem hilbertExit_xor_hilbertEntry_succ {d q : ℕ} (hq : q + 1 < 2 ^ d) :
    hilbertExit d q ^^^ hilbertEntry (q + 1) = grayCode q ^^^ grayCode (q + 1) := by
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m] at hq ⊢
    rw [hilbertExit_two_mul hq, hilbertEntry_two_mul_add_one, Nat.xor_comm]
  · have hq1 : 1 ≤ 2 * m + 1 := by omega
    have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [hilbertExit_eq_grayCode hq1 hq, h2m2, hilbertEntry_two_mul_add_two]
    have hmdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hmdiv, Nat.xor_comm, grayCode_two_mul_xor_add_three]

/-- On all coordinates `j ≠ r` away from the Gray-code transition axis `g(q) ⊕ g(q + 1) = 2 ^ r`,
the exit vertex `f(q)` and next entry vertex `e(q + 1)` coincide. -/
theorem testBit_hilbertExit_eq_testBit_hilbertEntry_succ_of_ne {d q r j : ℕ}
    (hq : q + 1 < 2 ^ d) (hr : grayCode q ^^^ grayCode (q + 1) = 2 ^ r) (hj : j ≠ r) :
    (hilbertExit d q).testBit j = (hilbertEntry (q + 1)).testBit j := by
  have hxor : (hilbertExit d q ^^^ hilbertEntry (q + 1)).testBit j = false := by
    rw [hilbertExit_xor_hilbertEntry_succ hq, hr, Nat.testBit_two_pow,
      decide_eq_false (Ne.symm hj)]
  rw [testBit_xor] at hxor; revert hxor
  cases (hilbertExit d q).testBit j <;> cases (hilbertEntry (q + 1)).testBit j <;> decide

/-- On all coordinates `j ≠ r` away from `g(q) ⊕ g(q + 1) = 2 ^ r`, `g(q)` and `g(q + 1)` have
identical `j`-th bits. -/
theorem testBit_grayCode_eq_succ_of_ne {q r j : ℕ}
    (hr : grayCode q ^^^ grayCode (q + 1) = 2 ^ r) (hj : j ≠ r) :
    (grayCode q).testBit j = (grayCode (q + 1)).testBit j := by
  have hxor : (grayCode q ^^^ grayCode (q + 1)).testBit j = false := by
    rw [hr, Nat.testBit_two_pow, decide_eq_false (Ne.symm hj)]
  rw [testBit_xor] at hxor; revert hxor
  cases (grayCode q).testBit j <;> cases (grayCode (q + 1)).testBit j <;> decide

/-- At the Gray-code transition axis `g(q) ⊕ g(q + 1) = 2 ^ r`, `g(q + 1)` flips bit `r` of
`g(q)`. -/
theorem testBit_grayCode_succ_at_step {q r : ℕ}
    (hr : grayCode q ^^^ grayCode (q + 1) = 2 ^ r) :
    (grayCode (q + 1)).testBit r = !(grayCode q).testBit r := by
  have hxor : (grayCode q ^^^ grayCode (q + 1)).testBit r = true := by
    rw [hr, Nat.testBit_two_pow_self]
  rw [testBit_xor] at hxor; revert hxor
  cases (grayCode q).testBit r <;> cases (grayCode (q + 1)).testBit r <;> decide

/-- At the Gray-code transition axis `g(q) ⊕ g(q + 1) = 2 ^ r`, the entry vertex `e(q + 1)` has
the same `r`-th bit as `g(q)` (and therefore opposite to `g(q + 1)`). -/
theorem testBit_hilbertEntry_succ_at_step {q r : ℕ}
    (hr : grayCode q ^^^ grayCode (q + 1) = 2 ^ r) :
    (hilbertEntry (q + 1)).testBit r = (grayCode q).testBit r := by
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, hilbertEntry_two_mul_add_one]
  · have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [h2m2] at hr ⊢
    rw [hilbertEntry_two_mul_add_two]
    have hr_ne_zero : r ≠ 0 := by
      intro hr0; subst hr0
      have hbit0 : (grayCode (2 * m + 1) ^^^ grayCode (2 * m + 2)).testBit 0 = false := by
        rw [grayCode_odd_xor_succ, two_mul_testBit_zero]
      rw [hr] at hbit0; simp at hbit0
    have hstep0 : grayCode (2 * m) ^^^ grayCode (2 * m + 1) = 2 ^ 0 := by simp
    exact testBit_grayCode_eq_succ_of_ne hstep0 hr_ne_zero

/-- At the Gray-code transition axis `g(q) ⊕ g(q + 1) = 2 ^ r` (`q + 1 < 2 ^ d`), the exit vertex
`f(q)` has `r`-th bit opposite to `g(q)` (equivalently `1 - bit_r(g(q))`). -/
theorem testBit_hilbertExit_at_step {d q r : ℕ} (hq : q + 1 < 2 ^ d)
    (hr : grayCode q ^^^ grayCode (q + 1) = 2 ^ r) :
    (hilbertExit d q).testBit r = !(grayCode q).testBit r := by
  have hxor : (hilbertExit d q ^^^ hilbertEntry (q + 1)).testBit r = true := by
    rw [hilbertExit_xor_hilbertEntry_succ hq, hr, Nat.testBit_two_pow_self]
  rw [testBit_xor, testBit_hilbertEntry_succ_at_step hr] at hxor; revert hxor
  cases (hilbertExit d q).testBit r <;> cases (grayCode q).testBit r <;> decide

/-! ### Additional low-dimensional and boundary specializations -/

lemma testBit_zero_grayCode_of_lt_two {q : ℕ} (hq : q < 2) :
    (if (grayCode q).testBit 0 then 1 else 0) = q := by
  rcases q with _ | _ | q
  · rfl
  · rfl
  · omega

lemma testBit_grayCode_two_pow_sub_one {d j : ℕ} (hd : 1 ≤ d) :
    (grayCode (2 ^ d - 1)).testBit j = decide (j = d - 1) := by
  rw [grayCode_two_pow_sub_one hd, Nat.testBit_two_pow]; simp [eq_comm]

end PaperLib.Nat
