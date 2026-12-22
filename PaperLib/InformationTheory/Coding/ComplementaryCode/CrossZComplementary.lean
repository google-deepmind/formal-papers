module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase
import Mathlib.Tactic.FinCases

/-!
# Cross Z-Complementary Sets and Little-Endian Boolean Phase Sequences

This module develops little-endian binary coordinate infrastructure on `Fin (2 ^ m)`, single-bit
flip involutions, generalized Boolean function (GBF) phase sequences over $\mathbb{Z}/q\mathbb{Z}$,
even-modulus root-of-unity cancellation, and Cross $Z$-Complementary Sets (CZCS) and Pairs
(CZCP) alongside $Z$-Complementary Pairs (ZCP) and Complementary Sets (CS).

## Main declarations

* `PaperLib.InformationTheory.littleEndianBit`, `PaperLib.InformationTheory.littleEndianBitEquiv`,
  `PaperLib.InformationTheory.littleEndianBit_eq_bigEndianDigit`: little-endian binary coordinate
  extraction, bijection `Fin (2 ^ m) ≃ (Fin m → Fin 2)`, and reversal identity with
  `PaperLib.InformationTheory.bigEndianDigit`.
* `PaperLib.InformationTheory.flipBit`, `PaperLib.InformationTheory.intCast_flipBit_sub_eq`,
  `PaperLib.InformationTheory.natCast_flipBit_sub_eq`: single-coordinate bit-flip involution
  $r \oplus 2^c$ on `Fin (2 ^ m)` and difference preservation under matched-bit flips.
* `PaperLib.InformationTheory.le_add_two_pow_of_littleEndianBit_eq`,
  `PaperLib.InformationTheory.flipBit_mem_upperIco`,
  `PaperLib.InformationTheory.exists_littleEndianBit_ne_of_upperIco`,
  `PaperLib.InformationTheory.abs_sub_le_of_top_and_coord_eq`: binary prefix separation bounds,
  upper-half bit-flip range preservation, and non-maximal coordinate separation bounds.
* `PaperLib.InformationTheory.gbfComplement`, `PaperLib.InformationTheory.gbfPhaseSeq`,
  `PaperLib.InformationTheory.rootOfUnity_half_mul_fin2_sub_eq_neg_one`,
  `PaperLib.InformationTheory.rootOfUnity_add_eq_zero_of_sub_eq_half`,
  `PaperLib.InformationTheory.sum_eq_zero_of_invol`: GBF complement involution, unimodular phase
  sequences $\psi(f)$, even-modulus half-period sign flips, and fixed-point-free involution
  cancellation.
* `PaperLib.InformationTheory.zmodCrossCorr`, `PaperLib.InformationTheory.zmodAutoCorr`,
  `PaperLib.InformationTheory.IsZComplementaryPair`,
  `PaperLib.InformationTheory.IsComplementarySet`, `PaperLib.InformationTheory.frontZCZ`,
  `PaperLib.InformationTheory.tailZCZ`, `PaperLib.InformationTheory.IsCrossZComplementarySet`,
  `PaperLib.InformationTheory.IsCrossZComplementaryPair`: modular aperiodic correlation,
  ZCP/CS/Golay equivalences, front/tail zero-correlation zones, and Cross $Z$-Complementary Sets
  and Pairs.

## References

* Praveen Kumar, Sudhan Majhi, Subhabrata Paul, *A Direct Construction of Cross Z-Complementary
  Sets with Flexible Lengths and Large Zero Correlation Zone*, arXiv:2207.11730 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Little-Endian Binary Coordinates -/

section LittleEndianBits

/-- Little-endian $i$-th binary bit $r_i := \lfloor r / 2^i \rfloor \bmod 2 \in \{0, 1\}$ for
$r \in \mathbb{N}$ and $i \in \mathrm{Fin}\,m$. -/
def littleEndianBit (m r : ℕ) (i : Fin m) : Fin 2 :=
  ⟨(r / 2 ^ i.val) % 2, Nat.mod_lt _ zero_lt_two⟩

/-- Definitional formula for `PaperLib.InformationTheory.littleEndianBit`. -/
theorem littleEndianBit_def (m r : ℕ) (i : Fin m) :
    littleEndianBit m r i = ⟨(r / 2 ^ i.val) % 2, Nat.mod_lt _ zero_lt_two⟩ := by rfl

/-- Underlying natural number value of `PaperLib.InformationTheory.littleEndianBit`. -/
@[simp, grind =]
theorem littleEndianBit_val (m r : ℕ) (i : Fin m) :
    (littleEndianBit m r i).val = (r / 2 ^ i.val) % 2 := by rfl

/-- Little-endian binary positional reconstruction
$\sum_{i = 0}^{m - 1} 2^i r_i = r$ for $r \in \{0, \dots, 2^m - 1\}$. -/
theorem sum_pow_mul_littleEndianBit (m : ℕ) (r : Fin (2 ^ m)) :
    ∑ i : Fin m, 2 ^ i.val * (littleEndianBit m r.val i).val = r.val := by
  induction m with
  | zero =>
    have hr : r.val < 1 := by simp
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hqLt : r.val / 2 < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul zero_lt_two, mul_comm, ← pow_succ']
      exact r.isLt
    let r' : Fin (2 ^ m) := ⟨r.val / 2, hqLt⟩
    have hhead : 2 ^ (0 : Fin (m + 1)).val * (littleEndianBit (m + 1) r.val 0).val =
        r.val % 2 := by
      simp only [Fin.val_zero, pow_zero, Nat.div_one, one_mul, littleEndianBit_val]
    have htail : (∑ i : Fin m, 2 ^ i.succ.val * (littleEndianBit (m + 1) r.val i.succ).val) =
        2 * ∑ i : Fin m, 2 ^ i.val * (littleEndianBit m r'.val i).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, littleEndianBit_val, r']
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hhead, htail, ih r']
    exact Nat.mod_add_div r.val 2

/-- Strict upper bound $\sum_{i = 0}^{m - 1} 2^i d_i < 2^m$ for any binary bit tuple
$d \in \{0, 1\}^m$. -/
theorem sum_pow_mul_two_lt_pow (m : ℕ) (d : Fin m → Fin 2) :
    ∑ i : Fin m, 2 ^ i.val * (d i).val < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hhead : 2 ^ (0 : Fin (m + 1)).val * (d 0).val = (d 0).val := by simp
    have htail : (∑ i : Fin m, 2 ^ i.succ.val * (d i.succ).val) =
        2 * ∑ i : Fin m, 2 ^ i.val * (d i.succ).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hhead, htail, pow_succ']
    have hih := ih (fun i ↦ d i.succ)
    have h0 : (d 0).val < 2 := (d 0).isLt
    omega

/-- Little-endian binary coordinate bijection `Fin (2 ^ m) ≃ (Fin m → Fin 2)`. -/
def littleEndianBitEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Fin 2) where
  toFun r := littleEndianBit m r.val
  invFun d := ⟨∑ i : Fin m, 2 ^ i.val * (d i).val, sum_pow_mul_two_lt_pow m d⟩
  left_inv r := Fin.ext (sum_pow_mul_littleEndianBit m r)
  right_inv d := by
    induction m with
    | zero => ext i; exact Fin.elim0 i
    | succ m ih =>
      let S : ℕ := ∑ i : Fin m, 2 ^ i.val * (d i.succ).val
      let b0 : ℕ := (d 0).val
      have hb0 : b0 < 2 := (d 0).isLt
      have hN : (∑ i : Fin (m + 1), 2 ^ i.val * (d i).val) = b0 + 2 * S := by
        rw [Fin.sum_univ_succ]
        have h1 : 2 ^ (0 : Fin (m + 1)).val * (d 0).val = b0 := by simp [b0]
        have h2 : (∑ i : Fin m, 2 ^ i.succ.val * (d i.succ).val) = 2 * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.val_succ, pow_succ']
          ring
        rw [h1, h2]
      ext i
      induction i using Fin.cases with
      | zero =>
        simp only [littleEndianBit_val, hN, Fin.val_zero, pow_zero, Nat.div_one,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0, b0]
      | succ i =>
        have hdiv2 : (b0 + 2 * S) / 2 = S := by
          rw [add_comm, Nat.mul_add_div zero_lt_two, Nat.div_eq_of_lt hb0, add_zero]
        have hih := congrArg (fun f ↦ (f i).val) (ih (fun k ↦ d k.succ))
        simp only [littleEndianBit_val] at hih ⊢
        rw [hN, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv2]
        exact hih

/-- Forward evaluation of `PaperLib.InformationTheory.littleEndianBitEquiv`. -/
@[simp, grind =]
theorem littleEndianBitEquiv_apply (m : ℕ) (r : Fin (2 ^ m)) :
    littleEndianBitEquiv m r = littleEndianBit m r.val := by rfl

/-- Underlying natural number of `(PaperLib.InformationTheory.littleEndianBitEquiv m).symm d`. -/
@[simp, grind =]
theorem littleEndianBitEquiv_symm_val (m : ℕ) (d : Fin m → Fin 2) :
    ((littleEndianBitEquiv m).symm d).val = ∑ i : Fin m, 2 ^ i.val * (d i).val := by rfl

/-- Injectivity of little-endian bit extraction on `Fin (2 ^ m)`. -/
theorem eq_of_littleEndianBit_eq {m : ℕ} {r s : Fin (2 ^ m)}
    (h : ∀ i : Fin m, littleEndianBit m r.val i = littleEndianBit m s.val i) : r = s :=
  (littleEndianBitEquiv m).injective (funext h)

/-- Reversal identity relating `PaperLib.InformationTheory.littleEndianBit` at index $i$ and
`PaperLib.InformationTheory.bigEndianDigit` at index $m - 1 - i$. -/
theorem littleEndianBit_eq_bigEndianDigit (m : ℕ) (r : Fin (2 ^ m)) (i : Fin m) :
    littleEndianBit m r.val i =
      bigEndianDigit 2 m zero_lt_two r ⟨m - 1 - i.val, by omega⟩ := by
  ext
  simp only [littleEndianBit_val, bigEndianDigit_val]
  have hi : i.val < m := i.isLt
  have hexp : m - 1 - (m - 1 - i.val) = i.val := by omega
  rw [hexp]

end LittleEndianBits

/-! ### Single-Bit Flip Involution on `Fin (2 ^ m)` -/

section BitFlipInvolution

/-- Single-coordinate binary bit flip $r \mapsto r \oplus 2^c$ on `Fin (2 ^ m)`, complementing
little-endian bit $c$ and leaving all other bits unchanged. -/
def flipBit (m : ℕ) (c : Fin m) (r : Fin (2 ^ m)) : Fin (2 ^ m) :=
  (littleEndianBitEquiv m).symm
    (fun i ↦ if i = c then (1 : Fin 2) - littleEndianBit m r.val c
      else littleEndianBit m r.val i)

/-- Definitional formula for `PaperLib.InformationTheory.flipBit`. -/
theorem flipBit_def (m : ℕ) (c : Fin m) (r : Fin (2 ^ m)) :
    flipBit m c r = (littleEndianBitEquiv m).symm
      (fun i ↦ if i = c then (1 : Fin 2) - littleEndianBit m r.val c
        else littleEndianBit m r.val i) := by rfl

/-- Action of `PaperLib.InformationTheory.flipBit` on every little-endian bit coordinate
$i \in \mathrm{Fin}\,m$. -/
@[simp, grind =]
theorem littleEndianBit_flipBit (m : ℕ) (c : Fin m) (r : Fin (2 ^ m)) (i : Fin m) :
    littleEndianBit m (flipBit m c r).val i =
      if i = c then (1 : Fin 2) - littleEndianBit m r.val c
      else littleEndianBit m r.val i := by
  change (littleEndianBitEquiv m) (flipBit m c r) i = _
  rw [flipBit_def, Equiv.apply_symm_apply]

/-- Involution property `flipBit m c (flipBit m c r) = r`. -/
@[simp, grind =]
theorem flipBit_flipBit (m : ℕ) (c : Fin m) (r : Fin (2 ^ m)) :
    flipBit m c (flipBit m c r) = r := by
  apply eq_of_littleEndianBit_eq; intro i
  rw [littleEndianBit_flipBit]
  split_ifs with hic
  · subst hic
    rw [littleEndianBit_flipBit, ite_eq_left rfl]
    generalize littleEndianBit m r.val i = b; fin_cases b <;> rfl
  · rw [littleEndianBit_flipBit, ite_eq_right hic]

/-- A single-bit flip `PaperLib.InformationTheory.flipBit` has no fixed points. -/
theorem flipBit_ne (m : ℕ) (c : Fin m) (r : Fin (2 ^ m)) : flipBit m c r ≠ r := by
  intro h
  have hc := congrArg (fun x ↦ littleEndianBit m x.val c) h
  rw [littleEndianBit_flipBit, ite_eq_left rfl] at hc
  generalize littleEndianBit m r.val c = b at hc
  fin_cases b <;> simp at hc

/-- Preservation of signed integer differences $(s \oplus 2^c) - (r \oplus 2^c) = s - r$
under simultaneous bit flip at a coordinate $c$ where $r_c = s_c$. -/
theorem intCast_flipBit_sub_eq {m : ℕ} (c : Fin m) {r s : Fin (2 ^ m)}
    (h : littleEndianBit m r.val c = littleEndianBit m s.val c) :
    ((flipBit m c s).val : ℤ) - ((flipBit m c r).val : ℤ) = (s.val : ℤ) - (r.val : ℤ) := by
  have hr := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m r)
  have hs := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m s)
  have hr' := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m (flipBit m c r))
  have hs' := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m (flipBit m c s))
  push_cast at hr hs hr' hs'
  rw [← hr, ← hs, ← hr', ← hs', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [littleEndianBit_flipBit, littleEndianBit_flipBit]
  split_ifs with hic
  · subst hic; rw [h, sub_self, sub_self]
  · rfl

/-- Preservation of order and natural-number differences under simultaneous bit flip at a
coordinate $c$ where $r_c = s_c$. -/
theorem natCast_flipBit_sub_eq {m : ℕ} (c : Fin m) {r s : Fin (2 ^ m)}
    (hrs : r.val ≤ s.val) (h : littleEndianBit m r.val c = littleEndianBit m s.val c) :
    (flipBit m c r).val ≤ (flipBit m c s).val ∧
      (flipBit m c s).val - (flipBit m c r).val = s.val - r.val := by
  have hint := intCast_flipBit_sub_eq c h
  omega

end BitFlipInvolution

/-! ### Binary Prefix, Upper-Half Bit-Flip, and Separation Bounds -/

section BinaryBounds

private lemma littleEndianBit_top_of_mem_upperIco {m δ : ℕ} (hm : 2 ≤ m) (hδm : δ ≤ m - 1)
    {r : Fin (2 ^ m)} (hrLow : 2 ^ (m - 1) ≤ r.val) (hrHigh : r.val < 2 ^ (m - 1) + 2 ^ δ) :
    littleEndianBit m r.val ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1 := by
  ext
  have hpowLe : 2 ^ δ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right zero_lt_two hδm
  let d : ℕ := r.val - 2 ^ (m - 1)
  have hd : d < 2 ^ (m - 1) := by omega
  have hrEq : r.val = d + 1 * 2 ^ (m - 1) := by omega
  simp only [littleEndianBit_val, Fin.val_one]
  rw [hrEq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hd, zero_add]

private lemma littleEndianBit_mid_of_mem_upperIco {m δ : ℕ} (hm : 2 ≤ m)
    {r : Fin (2 ^ m)} (hrLow : 2 ^ (m - 1) ≤ r.val) (hrHigh : r.val < 2 ^ (m - 1) + 2 ^ δ)
    (i : Fin m) (hδi : δ ≤ i.val) (him : i.val < m - 1) :
    littleEndianBit m r.val i = 0 := by
  ext
  have hpowLe : 2 ^ δ ≤ 2 ^ i.val := Nat.pow_le_pow_right zero_lt_two hδi
  let d : ℕ := r.val - 2 ^ (m - 1)
  have hd : d < 2 ^ i.val := by omega
  have hexp : m - 1 = (m - 2 - i.val) + 1 + i.val := by omega
  have hpowM : 2 ^ (m - 1) = (2 * 2 ^ (m - 2 - i.val)) * 2 ^ i.val := by
    rw [hexp, pow_add, pow_succ']
  have hrEq : r.val = d + (2 * 2 ^ (m - 2 - i.val)) * 2 ^ i.val := by omega
  simp only [littleEndianBit_val, Fin.val_zero]
  rw [hrEq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hd, zero_add,
    Nat.mul_mod_right]

private lemma sum_fin_prefix_eq {n δ : ℕ} (hδ : δ ≤ n) (f : Fin n → ℕ)
    (hf : ∀ i : Fin n, δ ≤ i.val → f i = 0) :
    ∑ i : Fin n, f i = ∑ j : Fin δ, f ⟨j.val, lt_of_lt_of_le j.isLt hδ⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hδ
  have hzero : ∑ j : Fin k, f (Fin.natAdd δ j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hf _ (by simp)
  rw [Fin.sum_univ_add, hzero, add_zero]
  rfl

private lemma val_mem_upperIco_of_top_and_mid {m δ : ℕ} (hm : 2 ≤ m) (hδm : δ ≤ m - 1)
    (x : Fin (2 ^ m))
    (htop : littleEndianBit m x.val ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    (hmid : ∀ i : Fin m, δ ≤ i.val → i.val < m - 1 → littleEndianBit m x.val i = 0) :
    2 ^ (m - 1) ≤ x.val ∧ x.val < 2 ^ (m - 1) + 2 ^ δ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hδm' : δ ≤ m' := by omega
  have hx := sum_pow_mul_littleEndianBit (m' + 1) x
  rw [Fin.sum_univ_castSucc] at hx
  have hlast : 2 ^ (Fin.last m').val *
      (littleEndianBit (m' + 1) x.val (Fin.last m')).val = 2 ^ m' := by
    have htop' : (littleEndianBit (m' + 1) x.val (Fin.last m')).val = 1 := congrArg Fin.val htop
    rw [Fin.val_last, htop', mul_one]
  have hpref :
      (∑ i : Fin m', 2 ^ i.castSucc.val * (littleEndianBit (m' + 1) x.val i.castSucc).val) =
      ∑ j : Fin δ, 2 ^ j.val *
        (littleEndianBit (m' + 1) x.val ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩).val := by
    refine sum_fin_prefix_eq hδm'
      (fun i : Fin m' ↦ 2 ^ i.castSucc.val * (littleEndianBit (m' + 1) x.val i.castSucc).val)
      fun i hi ↦ ?_
    rw [hmid i.castSucc (by simpa using hi) (by simp), Fin.val_zero, mul_zero]
  have hlt := sum_pow_mul_two_lt_pow δ
    (fun j ↦ littleEndianBit (m' + 1) x.val ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩)
  have hmSub : (m' + 1) - 1 = m' := Nat.succ_sub_one m'
  rw [hmSub]
  omega

private lemma sum_two_pow_eq (m : ℕ) : ∑ i : Fin m, (2 ^ i.val : ℤ) = (2 ^ m : ℤ) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, pow_succ']
    ring

/-- Binary prefix lower bound: if $r < s$ in `Fin (2 ^ m)` agree on all little-endian bits
$i < \delta$, then $r + 2^\delta \le s$. -/
theorem le_add_two_pow_of_littleEndianBit_eq {m δ : ℕ} {r s : Fin (2 ^ m)}
    (hrs : r.val < s.val)
    (hprefix : ∀ i : Fin m, i.val < δ → littleEndianBit m r.val i = littleEndianBit m s.val i) :
    r.val + 2 ^ δ ≤ s.val := by
  have hr := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m r)
  have hs := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m s)
  push_cast at hr hs
  have hdiff : (s.val : ℤ) - (r.val : ℤ) =
      ∑ i : Fin m, (2 ^ i.val : ℤ) *
        (((littleEndianBit m s.val i).val : ℤ) - ((littleEndianBit m r.val i).val : ℤ)) := by
    rw [← hr, ← hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdvd : ((2 ^ δ : ℕ) : ℤ) ∣ (s.val : ℤ) - (r.val : ℤ) := by
    rw [hdiff]
    refine Finset.dvd_sum fun i _ ↦ ?_
    by_cases hi : i.val < δ
    · rw [hprefix i hi, sub_self, mul_zero]; exact dvd_zero _
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      have hpow : (2 ^ i.val : ℤ) = ((2 ^ δ : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
        rw [hk, pow_add]; push_cast; rfl
      rw [hpow, mul_assoc]; exact dvd_mul_right _ _
  rcases hdvd with ⟨q, hq⟩
  have hpowPos : (0 : ℤ) < ((2 ^ δ : ℕ) : ℤ) := by positivity
  have hdiffPos : (0 : ℤ) < (s.val : ℤ) - (r.val : ℤ) := by omega
  have hqPos : 0 < q := by nlinarith
  have hleZ : ((2 ^ δ : ℕ) : ℤ) ≤ (s.val : ℤ) - (r.val : ℤ) := by nlinarith
  omega

/-- Upper-half interval preservation under low-coordinate bit flips: for $2 \le m$,
$\delta \le m - 1$, $\alpha < \delta$, and $r \in [2^{m - 1}, 2^{m - 1} + 2^\delta)$, the
bit-flipped index $r \oplus 2^\alpha$ remains in $[2^{m - 1}, 2^{m - 1} + 2^\delta)$. -/
theorem flipBit_mem_upperIco {m δ : ℕ} (hm : 2 ≤ m) (hδm : δ ≤ m - 1) (α : Fin m)
    (hα : α.val < δ) {r : Fin (2 ^ m)} (hrLow : 2 ^ (m - 1) ≤ r.val)
    (hrHigh : r.val < 2 ^ (m - 1) + 2 ^ δ) :
    2 ^ (m - 1) ≤ (flipBit m α r).val ∧ (flipBit m α r).val < 2 ^ (m - 1) + 2 ^ δ := by
  refine val_mem_upperIco_of_top_and_mid hm hδm (flipBit m α r) ?_ ?_
  · have hne : (⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin m) ≠ α := by
      intro heq; have hv : m - 1 = α.val := congrArg Fin.val heq; omega
    rw [littleEndianBit_flipBit, ite_eq_right hne]
    exact littleEndianBit_top_of_mem_upperIco hm hδm hrLow hrHigh
  · intro i hδi him
    have hne : i ≠ α := by intro heq; subst heq; omega
    rw [littleEndianBit_flipBit, ite_eq_right hne]
    exact littleEndianBit_mid_of_mem_upperIco hm hrLow hrHigh i hδi him

/-- Existence of a differing bit coordinate $\alpha < \delta$ for distinct $r < s$ inside the
upper-half interval $[2^{m - 1}, 2^{m - 1} + 2^\delta)$. -/
theorem exists_littleEndianBit_ne_of_upperIco {m δ : ℕ} (hm : 2 ≤ m) (hδm : δ ≤ m - 1)
    {r s : Fin (2 ^ m)} (hrs : r.val < s.val)
    (hrLow : 2 ^ (m - 1) ≤ r.val) (hsHigh : s.val < 2 ^ (m - 1) + 2 ^ δ) :
    ∃ α : Fin m, α.val < δ ∧ littleEndianBit m r.val α ≠ littleEndianBit m s.val α := by
  have hmSub : δ + 1 ≤ m := by omega
  by_contra h
  push Not at h
  have hle := le_add_two_pow_of_littleEndianBit_eq hrs h
  omega

/-- Separation bound $\lvert s - r \rvert \le 2^{m - 1} - 1 - 2^c$ for $r, s \in
\mathrm{Fin}\,(2^m)$ whose most significant bit $m - 1$ and coordinate $c < m - 1$ coincide. -/
theorem abs_sub_le_of_top_and_coord_eq {m : ℕ} (hm : 2 ≤ m) (c : Fin (m - 1))
    {r s : Fin (2 ^ m)}
    (htop : littleEndianBit m r.val ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ =
      littleEndianBit m s.val ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (hcoord : littleEndianBit m r.val ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.sub_le m 1)⟩ =
      littleEndianBit m s.val ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.sub_le m 1)⟩) :
    |(s.val : ℤ) - (r.val : ℤ)| ≤ (2 ^ (m - 1) : ℤ) - 1 - (2 ^ c.val : ℤ) := by
  let iTop : Fin m := ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let iCoord : Fin m := ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.sub_le m 1)⟩
  have hne : iTop ≠ iCoord := by
    intro h; have hv : (m - 1 : ℕ) = c.val := congrArg Fin.val h; omega
  have hr := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m r)
  have hs := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_littleEndianBit m s)
  push_cast at hr hs
  have hdiff : (s.val : ℤ) - (r.val : ℤ) =
      ∑ i : Fin m, (2 ^ i.val : ℤ) *
        (((littleEndianBit m s.val i).val : ℤ) - ((littleEndianBit m r.val i).val : ℤ)) := by
    rw [← hr, ← hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiff]
  have habs := Finset.abs_sum_le_sum_abs
    (fun i : Fin m ↦ (2 ^ i.val : ℤ) *
      (((littleEndianBit m s.val i).val : ℤ) - ((littleEndianBit m r.val i).val : ℤ)))
    Finset.univ
  have hterm : ∀ i : Fin m,
      |(2 ^ i.val : ℤ) *
        (((littleEndianBit m s.val i).val : ℤ) - ((littleEndianBit m r.val i).val : ℤ))| ≤
      (2 ^ i.val : ℤ) - (if i = iTop then (2 ^ (m - 1) : ℤ) else 0) -
        (if i = iCoord then (2 ^ c.val : ℤ) else 0) := by
    intro i
    by_cases hiTop : i = iTop
    · subst hiTop
      rw [ite_eq_left rfl, ite_eq_right hne, htop, sub_self, mul_zero, abs_zero, sub_self,
        sub_zero]
    · rw [ite_eq_right hiTop, sub_zero]
      by_cases hiCoord : i = iCoord
      · subst hiCoord
        rw [ite_eq_left rfl, hcoord, sub_self, mul_zero, abs_zero, sub_self]
      · rw [ite_eq_right hiCoord, sub_zero]
        have h1 : (littleEndianBit m s.val i).val < 2 := (littleEndianBit m s.val i).isLt
        have h2 : (littleEndianBit m r.val i).val < 2 := (littleEndianBit m r.val i).isLt
        have hpowPos : (0 : ℤ) ≤ (2 ^ i.val : ℤ) := by positivity
        rw [abs_mul, abs_of_nonneg hpowPos]
        have hbitAbs : |((littleEndianBit m s.val i).val : ℤ) -
            ((littleEndianBit m r.val i).val : ℤ)| ≤ 1 := by
          rw [abs_le]; constructor <;> omega
        nlinarith
  have hsumLe := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hterm i
  have hsumEq :
      (∑ i : Fin m, ((2 ^ i.val : ℤ) - (if i = iTop then (2 ^ (m - 1) : ℤ) else 0) -
        (if i = iCoord then (2 ^ c.val : ℤ) else 0))) =
      (2 ^ (m - 1) : ℤ) - 1 - (2 ^ c.val : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_two_pow_eq m,
      Finset.sum_ite_eq' Finset.univ iTop (fun _ ↦ (2 ^ (m - 1) : ℤ)),
      Finset.sum_ite_eq' Finset.univ iCoord (fun _ ↦ (2 ^ c.val : ℤ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hmEq : m = (m - 1) + 1 := by omega
    have hpowM : (2 ^ m : ℤ) = 2 * (2 ^ (m - 1) : ℤ) := by conv_lhs => rw [hmEq, pow_succ']
    linarith
  linarith

end BinaryBounds

/-! ### Generalized Boolean Functions and Root-of-Unity Involution -/

section GeneralizedBooleanFunctions

/-- Complement $\overline{f}(x_0, \dots, x_{m - 1}) := f(1 - x_0, \dots, 1 - x_{m - 1})$ of a
generalized Boolean function $f \colon \{0, 1\}^m \to \mathbb{Z}/q\mathbb{Z}$. -/
def gbfComplement {q m : ℕ} (f : (Fin m → Fin 2) → ZMod q) : (Fin m → Fin 2) → ZMod q :=
  fun x ↦ f (fun i ↦ (1 : Fin 2) - x i)

/-- Definitional formula for `PaperLib.InformationTheory.gbfComplement`. -/
theorem gbfComplement_def {q m : ℕ} (f : (Fin m → Fin 2) → ZMod q) :
    gbfComplement f = fun x ↦ f (fun i ↦ (1 : Fin 2) - x i) := by rfl

/-- Evaluation of `PaperLib.InformationTheory.gbfComplement`. -/
@[simp, grind =]
theorem gbfComplement_apply {q m : ℕ} (f : (Fin m → Fin 2) → ZMod q) (x : Fin m → Fin 2) :
    gbfComplement f x = f (fun i ↦ (1 : Fin 2) - x i) := by rfl

/-- Involutivity $\overline{\overline{f}} = f$ of `PaperLib.InformationTheory.gbfComplement`. -/
theorem gbfComplement_involutive {q m : ℕ} :
    Function.Involutive (gbfComplement (q := q) (m := m)) := by
  intro f
  ext x
  simp only [gbfComplement_apply]
  congr 1; ext i; generalize x i = b; fin_cases b <;> rfl

/-- Little-endian $q$-ary unimodular phase sequence $\psi(f) \in \mathbb{C}^N$ associated with a
generalized Boolean function $f \colon \{0, 1\}^m \to \mathbb{Z}/q\mathbb{Z}$, defined at
$r \in \mathrm{Fin}\,N$ by $\psi(f)_r := \zeta_q^{f(\mathbf{r})}$. -/
noncomputable def gbfPhaseSeq (q m N : ℕ) (hq : 0 < q)
    (f : (Fin m → Fin 2) → ZMod q) : Fin N → ℂ :=
  fun r ↦ rootOfUnity q hq (f (littleEndianBit m r.val))

/-- Definitional formula for `PaperLib.InformationTheory.gbfPhaseSeq`. -/
theorem gbfPhaseSeq_def (q m N : ℕ) (hq : 0 < q) (f : (Fin m → Fin 2) → ZMod q) :
    gbfPhaseSeq q m N hq f = fun r ↦ rootOfUnity q hq (f (littleEndianBit m r.val)) := by rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.gbfPhaseSeq`. -/
@[simp, grind =]
theorem gbfPhaseSeq_apply (q m N : ℕ) (hq : 0 < q)
    (f : (Fin m → Fin 2) → ZMod q) (r : Fin N) :
    gbfPhaseSeq q m N hq f r = rootOfUnity q hq (f (littleEndianBit m r.val)) := by rfl

/-- Unimodularity $\lvert \psi(f)_r \rvert = 1$ of `PaperLib.InformationTheory.gbfPhaseSeq`. -/
@[grind =]
theorem norm_gbfPhaseSeq (q m N : ℕ) (hq : 0 < q)
    (f : (Fin m → Fin 2) → ZMod q) (r : Fin N) :
    ‖gbfPhaseSeq q m N hq f r‖ = 1 :=
  norm_rootOfUnity hq (f (littleEndianBit m r.val))

/-- Sign flip $\zeta_q^{(q / 2)(a - b)} = -1$ for distinct $a \neq b \in \mathrm{Fin}\,2$ when
$q \ge 2$ is even. -/
theorem rootOfUnity_half_mul_fin2_sub_eq_neg_one {q : ℕ} (hq : 2 ≤ q) (hqEven : Even q)
    {a b : Fin 2} (hab : a ≠ b) :
    rootOfUnity q (by omega)
      (((q / 2 : ℕ) : ZMod q) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod q)) = -1 := by
  have hqPos : 0 < q := by omega
  have h2q : 2 ∣ q := even_iff_two_dvd.mp hqEven
  rw [rootOfUnity_mul_div zero_lt_two hqPos h2q ((a.val : ℤ) - (b.val : ℤ))]
  have hmod : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod 2) = (1 : ZMod 2) := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · decide
    · decide
    · exact absurd rfl hab
  rw [hmod, ← Int.cast_one, rootOfUnity_intCast zero_lt_two 1]; simp only [Int.cast_one, mul_one]
  have harg : 2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Cancellation $\zeta_q^x + \zeta_q^y = 0$ whenever $x - y \equiv \pm q / 2 \pmod{q}$ for an
even integer $q \ge 2$. -/
theorem rootOfUnity_add_eq_zero_of_sub_eq_half {q : ℕ} (hq : 2 ≤ q) (hqEven : Even q)
    (x y : ZMod q)
    (hxy : x - y = ((q / 2 : ℕ) : ZMod q) ∨ y - x = ((q / 2 : ℕ) : ZMod q)) :
    rootOfUnity q (by omega) x + rootOfUnity q (by omega) y = 0 := by
  have hqPos : 0 < q := by omega
  have hhalf : rootOfUnity q hqPos ((q / 2 : ℕ) : ZMod q) = -1 := by
    simpa using rootOfUnity_half_mul_fin2_sub_eq_neg_one hq hqEven
      (a := (1 : Fin 2)) (b := (0 : Fin 2)) (by decide)
  rcases hxy with h1 | h2
  · rw [(add_sub_cancel y x).symm, rootOfUnity_add hqPos, h1, hhalf]; ring
  · rw [(add_sub_cancel x y).symm, rootOfUnity_add hqPos, h2, hhalf]; ring

/-- Fixed-point-free sign-reversing involution cancellation on a finite set: if
$\iota \colon s \to s$ satisfies $\iota(a) \neq a$, $\iota(\iota(a)) = a$, and
$f(a) + f(\iota(a)) = 0$ for all $a \in s$, then $\sum_{a \in s} f(a) = 0$. -/
theorem sum_eq_zero_of_invol {α : Type*} (s : Finset α) (f : α → ℂ) (ι : α → α)
    (hmem : ∀ a ∈ s, ι a ∈ s) (hne : ∀ a ∈ s, ι a ≠ a) (hinv : ∀ a ∈ s, ι (ι a) = a)
    (hneg : ∀ a ∈ s, f a + f (ι a) = 0) :
    ∑ a ∈ s, f a = 0 :=
  Finset.sum_involution (fun a _ ↦ ι a) hneg (fun a ha _ ↦ hne a ha) hmem hinv

end GeneralizedBooleanFunctions

/-! ### Modular Aperiodic Correlation and Cross Z-Complementary Sets -/

section CrossZComplementarySets

private lemma sum_aperiodicAutoCorr_neg {M N : ℕ} (A : Fin M → Fin N → ℂ) (τ : ℤ) :
    (∑ i : Fin M, aperiodicAutoCorr (A i) τ) =
      star (∑ i : Fin M, aperiodicAutoCorr (A i) (-τ)) := by
  change _ = starRingEnd ℂ _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := aperiodicAutoCorr_neg (A i) (-τ)
  rw [neg_neg] at hs
  exact hs

/-- Modular aperiodic cross-correlation sum of two sequences $u, v \colon \mathrm{Fin}\,N \to
\mathbb{Z}/q\mathbb{Z}$ at integer shift $\tau \in \mathbb{Z}$, defined as
$\sum_{i} \zeta_q^{u_i - v_{i + \tau}}$ for $\tau \ge 0$ and
$\sum_{i} \zeta_q^{u_{i + |\tau|} - v_i}$ for $\tau < 0$. -/
noncomputable def zmodCrossCorr {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q) (τ : ℤ) : ℂ :=
  aperiodicCrossCorr (fun i ↦ rootOfUnity q hq (u i)) (fun i ↦ rootOfUnity q hq (v i)) (-τ)

/-- Definitional formula for `PaperLib.InformationTheory.zmodCrossCorr`. -/
theorem zmodCrossCorr_def {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q) (τ : ℤ) :
    zmodCrossCorr hq u v τ = aperiodicCrossCorr (fun i ↦ rootOfUnity q hq (u i))
      (fun i ↦ rootOfUnity q hq (v i)) (-τ) := by rfl

/-- Evaluation of `PaperLib.InformationTheory.zmodCrossCorr` at non-negative shift
$\tau \ge 0$. -/
theorem zmodCrossCorr_of_nonneg {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q)
    {τ : ℤ} (hτ : 0 ≤ τ) :
    zmodCrossCorr hq u v τ =
      ∑ i : Fin N, if h : i.val + τ.natAbs < N then
        rootOfUnity q hq (u i - v ⟨i.val + τ.natAbs, h⟩) else 0 := by
  rw [zmodCrossCorr_def]
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [neg_zero, aperiodicCrossCorr_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Int.natAbs_zero, add_zero, i.isLt, ↓reduceDIte, Fin.eta]
    exact rootOfUnity_mul_star hq (u i) (v i)
  · rw [aperiodicCrossCorr_of_neg _ _ (neg_lt_zero.mpr hpos)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Int.natAbs_neg]
    split_ifs with h
    exacts [rootOfUnity_mul_star hq (u i) (v ⟨i.val + τ.natAbs, h⟩), rfl]

/-- Evaluation of `PaperLib.InformationTheory.zmodCrossCorr` at negative shift $\tau < 0$. -/
theorem zmodCrossCorr_of_neg {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q)
    {τ : ℤ} (hτ : τ < 0) :
    zmodCrossCorr hq u v τ =
      ∑ i : Fin N, if h : i.val + τ.natAbs < N then
        rootOfUnity q hq (u ⟨i.val + τ.natAbs, h⟩ - v i) else 0 := by
  rw [zmodCrossCorr_def, aperiodicCrossCorr_of_nonneg _ _ (le_of_lt (neg_pos.mpr hτ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Int.natAbs_neg]
  split_ifs with h
  exacts [rootOfUnity_mul_star hq (u ⟨i.val + τ.natAbs, h⟩) (v i), rfl]

/-- Vanishing of `PaperLib.InformationTheory.zmodCrossCorr` outside $\lvert \tau \rvert < N$. -/
theorem zmodCrossCorr_eq_zero_of_le {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q)
    {τ : ℤ} (hτ : (N : ℤ) ≤ |τ|) : zmodCrossCorr hq u v τ = 0 :=
  aperiodicCrossCorr_eq_zero_of_le _ _ (by simpa [abs_neg] using hτ)

/-- Conjugate reflection symmetry of `PaperLib.InformationTheory.zmodCrossCorr`. -/
theorem zmodCrossCorr_neg {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q) (τ : ℤ) :
    zmodCrossCorr hq u v (-τ) = star (zmodCrossCorr hq v u τ) :=
  aperiodicCrossCorr_neg _ _ (-τ)

/-- Modular aperiodic auto-correlation sum of $u \colon \mathrm{Fin}\,N \to \mathbb{Z}/q\mathbb{Z}$
at integer shift $\tau \in \mathbb{Z}$. -/
noncomputable def zmodAutoCorr {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (τ : ℤ) : ℂ :=
  zmodCrossCorr hq u u τ

/-- Definitional formula for `PaperLib.InformationTheory.zmodAutoCorr`. -/
theorem zmodAutoCorr_def {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (τ : ℤ) :
    zmodAutoCorr hq u τ = zmodCrossCorr hq u u τ := by rfl

/-- Reduction of `PaperLib.InformationTheory.zmodAutoCorr` to
`PaperLib.InformationTheory.zmodCrossCorr`. -/
@[simp, grind =]
theorem zmodAutoCorr_apply {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (τ : ℤ) :
    zmodAutoCorr hq u τ = zmodCrossCorr hq u u τ := by rfl

/-- Identification of `PaperLib.InformationTheory.zmodAutoCorr` with
`PaperLib.InformationTheory.aperiodicAutoCorr` at negated shift $-\tau$. -/
theorem zmodAutoCorr_eq_aperiodicAutoCorr {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (τ : ℤ) :
    zmodAutoCorr hq u τ = aperiodicAutoCorr (fun i ↦ rootOfUnity q hq (u i)) (-τ) := by
  rw [zmodAutoCorr_def, zmodCrossCorr_def, aperiodicAutoCorr_apply]

/-- A pair $(u, v)$ of length-$N$ complex sequences is an $(N, Z)$-$Z$-complementary pair (ZCP)
if $\mathcal{C}_u(\tau) + \mathcal{C}_v(\tau) = 0$ for all $0 < \tau < Z$. -/
def IsZComplementaryPair (N Z : ℕ) (u v : Fin N → ℂ) : Prop :=
  ∀ τ : ℤ, 0 < τ → τ < (Z : ℤ) → aperiodicAutoCorr u τ + aperiodicAutoCorr v τ = 0

/-- Definitional characterization of `PaperLib.InformationTheory.IsZComplementaryPair`. -/
theorem isZComplementaryPair_def (N Z : ℕ) (u v : Fin N → ℂ) :
    IsZComplementaryPair N Z u v ↔
      ∀ τ : ℤ, 0 < τ → τ < (Z : ℤ) → aperiodicAutoCorr u τ + aperiodicAutoCorr v τ = 0 := Iff.rfl

/-- Two-sided zero-correlation-zone characterization of
`PaperLib.InformationTheory.IsZComplementaryPair`. -/
theorem isZComplementaryPair_iff (N Z : ℕ) (u v : Fin N → ℂ) :
    IsZComplementaryPair N Z u v ↔
      ∀ τ : ℤ, 1 ≤ |τ| → |τ| < (Z : ℤ) → aperiodicAutoCorr u τ + aperiodicAutoCorr v τ = 0 := by
  rw [isZComplementaryPair_def]
  constructor
  · intro h τ hlow hhigh
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg] at hlow hhigh
      have h0 := h (-τ) (by omega) hhigh
      have hu := aperiodicAutoCorr_neg u (-τ); have hv := aperiodicAutoCorr_neg v (-τ)
      rw [neg_neg] at hu hv; rw [hu, hv, ← star_add, h0, star_zero]
    · simp at hlow
    · rw [abs_of_pos hpos] at hhigh; exact h τ hpos hhigh
  · intro h τ hpos hhigh
    have habs : |τ| = τ := abs_of_pos hpos
    exact h τ (by rw [habs]; omega) (by rw [habs]; exact hhigh)

/-- Equivalence between $(N, N)$-$Z$-complementary pairs and $2$-sequence Golay complementary
sets when $N \ge 1$. -/
theorem isZComplementaryPair_self_iff_isGolayComplementarySet {N : ℕ} (hN : 1 ≤ N)
    (u v : Fin N → ℂ) :
    IsZComplementaryPair N N u v ↔ IsGolayComplementarySet 2 N ![u, v] := by
  have hNPos : (0 : ℤ) < (N : ℤ) := by omega
  rw [isZComplementaryPair_iff, isGolayComplementarySet_def]
  constructor
  · intro h
    refine ⟨by omega, fun τ hτ ↦ ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hlt : |τ| < (N : ℤ)
    · exact h τ (Int.one_le_abs hτ) hlt
    · have hle : (N : ℤ) ≤ |τ| := not_lt.mp hlt
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_zero_of_le u u hle,
        aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_zero_of_le v v hle, add_zero]
  · rintro ⟨_, h⟩ τ hlow hhigh
    have hne : τ ≠ 0 := by rintro rfl; simp at hlow
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h τ hne

/-- A family $A = (A_0, \dots, A_{M - 1})$ of $M$ length-$N$ complex sequences is an
$(M, N)$-complementary set (CS) if $\sum_{i = 0}^{M - 1} \mathcal{C}_{A_i}(\tau) = 0$ for all
$0 < \tau < N$. -/
def IsComplementarySet (M N : ℕ) (A : Fin M → Fin N → ℂ) : Prop :=
  ∀ τ : ℤ, 0 < τ → τ < (N : ℤ) → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0

/-- Definitional characterization of `PaperLib.InformationTheory.IsComplementarySet`. -/
theorem isComplementarySet_def (M N : ℕ) (A : Fin M → Fin N → ℂ) :
    IsComplementarySet M N A ↔
      ∀ τ : ℤ, 0 < τ → τ < (N : ℤ) → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := Iff.rfl

/-- All-nonzero-shifts characterization of `PaperLib.InformationTheory.IsComplementarySet`. -/
theorem isComplementarySet_iff (M N : ℕ) (A : Fin M → Fin N → ℂ) :
    IsComplementarySet M N A ↔
      ∀ τ : ℤ, τ ≠ 0 → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by
  rw [isComplementarySet_def]
  constructor
  · intro h τ hτ
    by_cases hlt : |τ| < (N : ℤ)
    · rcases lt_trichotomy τ 0 with hneg | rfl | hpos
      · rw [abs_of_neg hneg] at hlt
        rw [sum_aperiodicAutoCorr_neg, h (-τ) (by omega) hlt, star_zero]
      · exact absurd rfl hτ
      · rw [abs_of_pos hpos] at hlt; exact h τ hpos hlt
    · have hle : (N : ℤ) ≤ |τ| := not_lt.mp hlt
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [aperiodicAutoCorr_apply]
      exact aperiodicCrossCorr_eq_zero_of_le (A i) (A i) hle
  · intro h τ hpos _
    exact h τ (by omega)

/-- Equivalence between `PaperLib.InformationTheory.IsComplementarySet` and
`PaperLib.InformationTheory.IsGolayComplementarySet` when $M \ge 1$. -/
theorem isComplementarySet_iff_isGolayComplementarySet {M N : ℕ} (hM : 1 ≤ M)
    (A : Fin M → Fin N → ℂ) :
    IsComplementarySet M N A ↔ IsGolayComplementarySet M N A := by
  rw [isComplementarySet_iff, isGolayComplementarySet_def]
  exact (and_iff_right hM).symm

/-- Front zero-correlation zone index set $\{1, \dots, Z\} \subseteq \mathbb{Z}$. -/
def frontZCZ (Z : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) Z

/-- Definitional formula for `PaperLib.InformationTheory.frontZCZ`. -/
theorem frontZCZ_def (Z : ℕ) : frontZCZ Z = Finset.Icc (1 : ℤ) Z := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.frontZCZ`. -/
@[simp, grind =]
theorem mem_frontZCZ (Z : ℕ) (τ : ℤ) : τ ∈ frontZCZ Z ↔ (1 : ℤ) ≤ τ ∧ τ ≤ (Z : ℤ) :=
  Finset.mem_Icc

/-- Tail zero-correlation zone index set $\{N - Z, \dots, N - 1\} \subseteq \mathbb{Z}$. -/
def tailZCZ (N Z : ℕ) : Finset ℤ := Finset.Icc ((N : ℤ) - Z) (N - 1)

/-- Definitional formula for `PaperLib.InformationTheory.tailZCZ`. -/
theorem tailZCZ_def (N Z : ℕ) : tailZCZ N Z = Finset.Icc ((N : ℤ) - Z) (N - 1) := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.tailZCZ`. -/
@[simp, grind =]
theorem mem_tailZCZ (N Z : ℕ) (τ : ℤ) :
    τ ∈ tailZCZ N Z ↔ (N : ℤ) - (Z : ℤ) ≤ τ ∧ τ ≤ (N : ℤ) - 1 :=
  Finset.mem_Icc

/-- A family $A = (A_0, \dots, A_{M - 1})$ of $M$ length-$N$ complex sequences is an
$(M, N, Z)$-Cross $Z$-Complementary Set (CZCS) if:
1. $\sum_{i = 0}^{M - 1} \mathcal{C}_{A_i}(\tau) = 0$ for all
   $\lvert \tau \rvert \in \{1, \dots, Z\} \cup \{N - Z, \dots, N - 1\}$, and
2. $\sum_{i = 0}^{M - 1} \mathcal{C}_{A_i, A_{(i + 1) \bmod M}}(-\tau) = 0$ for all
   $\lvert \tau \rvert \in \{N - Z, \dots, N - 1\}$. -/
def IsCrossZComplementarySet (M N Z : ℕ) (A : Fin M → Fin N → ℂ) : Prop :=
  (∀ τ : ℤ, |τ| ∈ frontZCZ Z ∪ tailZCZ N Z → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0) ∧
  (∀ τ : ℤ, |τ| ∈ tailZCZ N Z →
    ∑ i : Fin M, aperiodicCrossCorr (A i) (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (-τ) = 0)

/-- Definitional characterization of `PaperLib.InformationTheory.IsCrossZComplementarySet`. -/
theorem isCrossZComplementarySet_def (M N Z : ℕ) (A : Fin M → Fin N → ℂ) :
    IsCrossZComplementarySet M N Z A ↔
      (∀ τ : ℤ, |τ| ∈ frontZCZ Z ∪ tailZCZ N Z → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0) ∧
      (∀ τ : ℤ, |τ| ∈ tailZCZ N Z →
        ∑ i : Fin M, aperiodicCrossCorr (A i)
          (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (-τ) = 0) := Iff.rfl

/-- Explicit integer-inequality characterization of
`PaperLib.InformationTheory.IsCrossZComplementarySet`. -/
theorem isCrossZComplementarySet_iff (M N Z : ℕ) (A : Fin M → Fin N → ℂ) :
    IsCrossZComplementarySet M N Z A ↔
      (∀ τ : ℤ, ((1 : ℤ) ≤ |τ| ∧ |τ| ≤ (Z : ℤ)) ∨
          ((N : ℤ) - (Z : ℤ) ≤ |τ| ∧ |τ| ≤ (N : ℤ) - 1) →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0) ∧
      (∀ τ : ℤ, (N : ℤ) - (Z : ℤ) ≤ |τ| ∧ |τ| ≤ (N : ℤ) - 1 →
        ∑ i : Fin M, aperiodicCrossCorr (A i)
          (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (-τ) = 0) := by
  simp only [isCrossZComplementarySet_def, Finset.mem_union, mem_frontZCZ, mem_tailZCZ]

/-- Positive-shift reduction for `PaperLib.InformationTheory.IsCrossZComplementarySet` when
$Z < N$. -/
theorem isCrossZComplementarySet_of_pos {M N Z : ℕ} (hZN : Z < N)
    {A : Fin M → Fin N → ℂ}
    (hauto : ∀ τ : ℤ, τ ∈ frontZCZ Z ∪ tailZCZ N Z →
      ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0)
    (hcrossFwd : ∀ τ : ℤ, τ ∈ tailZCZ N Z →
      ∑ i : Fin M, aperiodicCrossCorr (A i)
        (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (-τ) = 0)
    (hcrossBwd : ∀ τ : ℤ, τ ∈ tailZCZ N Z →
      ∑ i : Fin M, aperiodicCrossCorr
        (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (A i) (-τ) = 0) :
    IsCrossZComplementarySet M N Z A := by
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hposAbs : 1 ≤ |τ| := by
      simp only [Finset.mem_union, mem_frontZCZ, mem_tailZCZ] at hτ; omega
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg] at hτ
      rw [sum_aperiodicAutoCorr_neg, hauto (-τ) hτ, star_zero]
    · simp at hposAbs
    · rw [abs_of_pos hpos] at hτ; exact hauto τ hτ
  · have hposAbs : 1 ≤ |τ| := by rw [mem_tailZCZ] at hτ; omega
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg] at hτ
      have hstar :
          (∑ i : Fin M, aperiodicCrossCorr (A i)
            (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (-τ)) =
          star (∑ i : Fin M, aperiodicCrossCorr
            (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (A i) (-(-τ))) := by
        change _ = starRingEnd ℂ _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs := aperiodicCrossCorr_neg (A i)
          (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) τ
        rw [neg_neg]
        exact hs
      rw [hstar, hcrossBwd (-τ) hτ, star_zero]
    · simp at hposAbs
    · rw [abs_of_pos hpos] at hτ; exact hcrossFwd τ hτ

/-- Every $(M, N)$-complementary set satisfying the cyclic tail cross-correlation vanishing
condition for $\lvert \tau \rvert \in \{N - Z, \dots, N - 1\}$ with $Z < N$ is an
$(M, N, Z)$-Cross $Z$-Complementary Set. -/
theorem isCrossZComplementarySet_of_isComplementarySet {M N Z : ℕ} (hZN : Z < N)
    {A : Fin M → Fin N → ℂ} (hCS : IsComplementarySet M N A)
    (hcross : ∀ τ : ℤ, |τ| ∈ tailZCZ N Z →
      ∑ i : Fin M, aperiodicCrossCorr (A i)
        (A ⟨(i.val + 1) % M, Nat.mod_lt _ (Fin.pos i)⟩) (-τ) = 0) :
    IsCrossZComplementarySet M N Z A := by
  refine ⟨fun τ hτ ↦ ?_, hcross⟩
  rw [isComplementarySet_iff] at hCS
  refine hCS τ fun h0 ↦ ?_
  rw [h0, abs_zero] at hτ
  simp only [Finset.mem_union, mem_frontZCZ, mem_tailZCZ] at hτ
  omega

/-- Congruence transfer of `PaperLib.InformationTheory.IsCrossZComplementarySet` across equal
dimensions and entrywise-equal sequence families. -/
theorem isCrossZComplementarySet_congr {M M' N N' Z Z' : ℕ}
    (hM : M = M') (hN : N = N') (hZ : Z = Z')
    {A : Fin M → Fin N → ℂ} {A' : Fin M' → Fin N' → ℂ}
    (hA : ∀ (i : Fin M) (j : Fin N),
      A i j = A' ⟨i.val, hM ▸ i.isLt⟩ ⟨j.val, hN ▸ j.isLt⟩) :
    IsCrossZComplementarySet M N Z A ↔ IsCrossZComplementarySet M' N' Z' A' := by
  subst hM hN hZ
  have hfun : A = A' := funext fun i ↦ funext fun j ↦ hA i j
  rw [hfun]

/-- A pair $(u, v)$ of length-$N$ complex sequences is an $(N, Z)$-Cross $Z$-Complementary Pair
(CZCP) if `![u, v]` is a $(2, N, Z)$-Cross $Z$-Complementary Set. -/
def IsCrossZComplementaryPair (N Z : ℕ) (u v : Fin N → ℂ) : Prop :=
  IsCrossZComplementarySet 2 N Z ![u, v]

/-- Definitional characterization of `PaperLib.InformationTheory.IsCrossZComplementaryPair`. -/
theorem isCrossZComplementaryPair_def (N Z : ℕ) (u v : Fin N → ℂ) :
    IsCrossZComplementaryPair N Z u v ↔ IsCrossZComplementarySet 2 N Z ![u, v] := Iff.rfl

/-- Explicit correlation characterization of
`PaperLib.InformationTheory.IsCrossZComplementaryPair`. -/
theorem isCrossZComplementaryPair_iff (N Z : ℕ) (u v : Fin N → ℂ) :
    IsCrossZComplementaryPair N Z u v ↔
      (∀ τ : ℤ, |τ| ∈ frontZCZ Z ∪ tailZCZ N Z →
        aperiodicAutoCorr u τ + aperiodicAutoCorr v τ = 0) ∧
      (∀ τ : ℤ, |τ| ∈ tailZCZ N Z →
        aperiodicCrossCorr u v (-τ) + aperiodicCrossCorr v u (-τ) = 0) := by
  rw [isCrossZComplementaryPair_def, isCrossZComplementarySet_def]
  simp only [Fin.sum_univ_two, Fin.val_zero, zero_add, Nat.one_mod, Fin.val_one, Nat.reduceAdd,
    Nat.mod_self, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

end CrossZComplementarySets

end PaperLib.InformationTheory
