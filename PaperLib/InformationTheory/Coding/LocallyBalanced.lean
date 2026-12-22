module

public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locally Balanced Codes, Running Digital Sum Discrepancy, and Concatenation Digraphs

This module develops reusable coding-theoretic and combinatorial foundations for binary
$(\ell, \delta)$-locally balanced constraints, strongly $(\ell, \delta)$-locally balanced
constraints, running digital sum (RDS) discrepancy constraints, constrained capacities, and
block-concatenation digraphs on `Fin n → ZMod 2` and `DeBruijnVertex (ZMod 2) ℓ`.

## Main declarations

- `Coding.wordSlice`, `Coding.concatWords`, `Coding.concatWords_inj`:
  contiguous subword extraction, block concatenation, and injectivity on binary words.
- `Coding.IsLocallyBalanced`, `Coding.IsStronglyLocallyBalanced`,
  `Coding.locallyBalancedWords`, `Coding.stronglyLocallyBalancedWords`,
  `Coding.locallyBalancedCapacity`, `Coding.stronglyLocallyBalancedCapacity`:
  $(\ell, \delta)$-locally balanced and strongly $(\ell, \delta)$-locally balanced predicates,
  decidability instances, finite word sets $\Sigma^n(\ell, \delta)$ and
  $\Sigma^n(\ge \ell, \delta)$, and base-$2$ constrained capacities $\mathbb{C}(\ell, \delta)$
  and $\mathbb{C}(\ge \ell, \delta)$.
- `Coding.rdsPrefixSum`, `Coding.rdsSeq`, `Coding.rdsMax`, `Coding.rdsMin`,
  `Coding.rdsDiscrepancy`, `Coding.IsRDSWord`, `Coding.rdsWords`, `Coding.rdsCapacity`,
  `Coding.isStronglyLocallyBalanced_of_rdsDiscrepancy_le`:
  running digital sum sequences, discrepancy $dis(\boldsymbol{x})$, $\delta$-RDS words, and the
  parity bridge showing $dis(\boldsymbol{x}) \le 2\delta + 1$ implies strong
  $(\ell, \delta)$-local balance.
- `Coding.alternatingWord`, `Coding.rdsDiscrepancy_alternatingWord_le_one`,
  `Coding.alternatingWord_mem_stronglyLocallyBalancedWords`,
  `Coding.locallyBalancedCapacity_nonneg`, `Coding.locallyBalancedCapacity_le_one`:
  alternating-word non-vacuity and $[0, 1]$ capacity bounds.
- `Coding.locallyBalancedDeBruijnDigraph`, `Coding.concatLocallyBalancedDigraph`,
  `Coding.alternatingWord_adj_concatLocallyBalancedDigraph`,
  `Coding.isLocallyBalanced_concatWords_of_adj`:
  induced locally balanced de Bruijn digraphs, block-concatenation digraphs $G_m$, self-loop
  nonemptiness, and walk concatenation soundness.

## References

* Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian Ge, Yiwei Zhang, *Coding schemes for locally
  balanced constraints*, arXiv:2201.12238 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Coding

section BinaryWords

/-- Every element of `ZMod 2` is either `0` or `1`. -/
lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | _, hb⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp at hb

/-- In `ZMod 2`, `b ≠ 0` if and only if `b = 1`. -/
lemma zmod_two_ne_zero_iff {b : ZMod 2} : b ≠ 0 ↔ b = 1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

/-- Every element of `ZMod 2` has canonical representative `0` or `1` with `b.val ≤ 1`. -/
lemma zmod_two_val_le_one (b : ZMod 2) : b.val ≤ 1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

/-- The Hamming weight of a binary word of length `n` is at most `n`. -/
theorem hammingNorm_binary_le {n : ℕ} (x : Fin n → ZMod 2) : hammingNorm x ≤ n := by
  simpa [hammingNorm] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0))

/-- The Hamming weight of a binary word equals the integer sum of `1`s over its coordinates. -/
theorem hammingNorm_eq_sum_ite {n : ℕ} (x : Fin n → ZMod 2) :
    (hammingNorm x : ℤ) = ∑ i : Fin n, if x i = 1 then (1 : ℤ) else 0 := by
  rw [hammingNorm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (x i) with h | h <;> simp [h]

/-- Contiguous subword `x[i; ℓ]` of length `ℓ` starting at `0`-based index `i` in `x`. -/
def wordSlice {n : ℕ} (x : Fin n → ZMod 2) (i ℓ : ℕ) (h : i + ℓ ≤ n) : Fin ℓ → ZMod 2 :=
  fun j ↦ x ⟨i + j.val, by omega⟩

/-- Definitional unfolding of `wordSlice`. -/
lemma wordSlice_def {n : ℕ} (x : Fin n → ZMod 2) (i ℓ : ℕ) (h : i + ℓ ≤ n) :
    wordSlice x i ℓ h = fun j ↦ x ⟨i + j.val, by omega⟩ :=
  rfl

/-- Coordinate evaluation of a contiguous subword `wordSlice x i ℓ h`. -/
@[simp, grind =]
lemma wordSlice_apply {n : ℕ} (x : Fin n → ZMod 2) (i ℓ : ℕ) (h : i + ℓ ≤ n) (j : Fin ℓ) :
    wordSlice x i ℓ h j = x ⟨i + j.val, by omega⟩ :=
  rfl

/-- Slicing the full length `n` starting at index `0` recovers `x`. -/
@[simp]
lemma wordSlice_zero_left {n : ℕ} (x : Fin n → ZMod 2) (h : 0 + n ≤ n) :
    wordSlice x 0 n h = x := by
  ext j
  simp

/-- Slicing a contiguous subword yields a contiguous subword of the ambient word. -/
lemma wordSlice_wordSlice {n : ℕ} (x : Fin n → ZMod 2) (i ℓ j m : ℕ)
    (hi : i + ℓ ≤ n) (hj : j + m ≤ ℓ) :
    wordSlice (wordSlice x i ℓ hi) j m hj = wordSlice x (i + j) m (by omega) := by
  ext r
  simp [Nat.add_assoc]

/-- A subword of `Fin.append u v` lying completely inside `u` equals a subword of `u`. -/
lemma wordSlice_append_left {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
    (i ℓ : ℕ) (h : i + ℓ ≤ m) :
    wordSlice (Fin.append u v) i ℓ (by omega) = wordSlice u i ℓ h := by
  ext j
  have hj : i + j.val < m := by omega
  have hidx : (⟨i + j.val, by omega⟩ : Fin (m + n)) = Fin.castAdd n ⟨i + j.val, hj⟩ := rfl
  rw [wordSlice_apply, hidx, Fin.append_left]
  rfl

/-- A subword of `Fin.append u v` starting at or after `m` equals a subword of `v`. -/
lemma wordSlice_append_right {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
    (i ℓ : ℕ) (hm : m ≤ i) (h : i + ℓ ≤ m + n) :
    wordSlice (Fin.append u v) i ℓ h = wordSlice v (i - m) ℓ (by omega) := by
  ext j
  have h2 : i + j.val < m + n := by omega
  have hidx : (⟨i + j.val, h2⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m + j.val, by omega⟩ := by
    ext
    simp
    omega
  rw [wordSlice_apply, hidx, Fin.append_right]
  simp

/-- Concatenation of `k` binary blocks of uniform length `m` into a binary word of length
`k * m`. -/
def concatWords {m : ℕ} : ∀ k : ℕ, (Fin k → (Fin m → ZMod 2)) → (Fin (k * m) → ZMod 2)
  | 0, _ => fun i ↦ Fin.elim0 (i.cast (Nat.zero_mul m))
  | k + 1, w =>
      fun i ↦
        if h : i.val < k * m then
          concatWords k (fun j ↦ w j.castSucc) ⟨i.val, h⟩
        else
          w (Fin.last k) ⟨i.val - k * m,
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.succ_mul k m ▸ i.isLt)⟩

/-- Coordinate evaluation of `concatWords (k + 1) w` in the prefix of `k` blocks. -/
lemma concatWords_succ_lt {m k : ℕ} (w : Fin (k + 1) → (Fin m → ZMod 2))
    (i : Fin ((k + 1) * m)) (hi : i.val < k * m) :
    concatWords (k + 1) w i = concatWords k (fun j ↦ w j.castSucc) ⟨i.val, hi⟩ := by
  rw [concatWords]
  dsimp only
  split_ifs
  rfl

/-- Coordinate evaluation of `concatWords (k + 1) w` in the final block. -/
lemma concatWords_succ_ge {m k : ℕ} (w : Fin (k + 1) → (Fin m → ZMod 2))
    (i : Fin ((k + 1) * m)) (hi : ¬ i.val < k * m) :
    concatWords (k + 1) w i =
      w (Fin.last k) ⟨i.val - k * m,
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (Nat.succ_mul k m ▸ i.isLt)⟩ := by
  rw [concatWords]
  dsimp only
  split_ifs
  rfl

/-- Concatenating `k` uniform-length binary blocks is injective on the block tuple. -/
theorem concatWords_inj {m k : ℕ} : Function.Injective (concatWords (m := m) k) := by
  induction k with
  | zero =>
      intro w₁ w₂ _
      ext j
      exact Fin.elim0 j
  | succ k ih =>
      intro w₁ w₂ h
      have hinit : concatWords k (fun j ↦ w₁ j.castSucc) =
          concatWords k (fun j ↦ w₂ j.castSucc) := by
        ext i
        have hi : i.val < (k + 1) * m := by
          have := i.isLt
          rw [Nat.succ_mul]
          omega
        have hcongr := congr_fun h ⟨i.val, hi⟩
        rw [concatWords_succ_lt w₁ _ i.isLt, concatWords_succ_lt w₂ _ i.isLt] at hcongr
        exact hcongr
      have hlast : w₁ (Fin.last k) = w₂ (Fin.last k) := by
        ext i
        have hi : k * m + i.val < (k + 1) * m := by
          have := i.isLt
          rw [Nat.succ_mul]
          omega
        have hge : ¬ (k * m + i.val < k * m) := by omega
        have hcongr := congr_fun h ⟨k * m + i.val, hi⟩
        rw [concatWords_succ_ge w₁ _ hge, concatWords_succ_ge w₂ _ hge] at hcongr
        simpa [Nat.add_sub_cancel_left] using hcongr
      have hinit' := ih hinit
      ext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact congr_fun hlast _
      · exact congr_fun (congr_fun hinit' j') _

/-- Extracting the `t`-th block of length `m` from `concatWords k w` recovers `w t`. -/
lemma wordSlice_concatWords_block {m k : ℕ} (w : Fin k → (Fin m → ZMod 2)) (t : Fin k) :
    wordSlice (concatWords k w) (t.val * m) m
      (by
        calc t.val * m + m = (t.val + 1) * m := (Nat.succ_mul t.val m).symm
          _ ≤ k * m := Nat.mul_le_mul_right m t.isLt) = w t := by
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
      refine Fin.lastCases ?_ (fun t' ↦ ?_) t
      · ext j
        rw [wordSlice_apply]
        have hge : ¬ ((Fin.last k).val * m + j.val < k * m) := by
          simp
        rw [concatWords_succ_ge w _ hge]
        congr 1
        ext
        simp
      · ext j
        rw [wordSlice_apply]
        have hlt : t'.castSucc.val * m + j.val < k * m := by
          have hj := j.isLt
          have ht := t'.isLt
          calc t'.castSucc.val * m + j.val = t'.val * m + j.val := rfl
            _ < t'.val * m + m := by omega
            _ = (t'.val + 1) * m := (Nat.succ_mul t'.val m).symm
            _ ≤ k * m := Nat.mul_le_mul_right m ht
        rw [concatWords_succ_lt w _ hlt]
        have hrec := congr_fun (ih (fun r ↦ w r.castSucc) t') j
        simpa [wordSlice_apply] using hrec

/-- Every contiguous subword of length `ℓ ≤ m + 1` in `concatWords k w` (for `k ≥ 2`) lies
inside two consecutive blocks `Fin.append (w t) (w (t + 1))`. -/
lemma exists_wordSlice_concatWords_eq_append {m k ℓ : ℕ} (hm : ℓ ≤ m + 1) (hk : 2 ≤ k)
    (w : Fin k → (Fin m → ZMod 2)) (i : ℕ) (hi : i + ℓ ≤ k * m) :
    ∃ (t : ℕ) (ht : t + 1 < k) (j : ℕ) (hj : j + ℓ ≤ m + m),
      wordSlice (concatWords k w) i ℓ hi =
        wordSlice (Fin.append (w ⟨t, by omega⟩) (w ⟨t + 1, ht⟩)) j ℓ hj := by
  by_cases hm0 : m = 0
  · subst hm0
    have hℓ0 : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases hℓ0 with rfl | rfl
    · refine ⟨0, hk, 0, by omega, ?_⟩
      ext r
      exact Fin.elim0 r
    · simp at hi
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hblock : ∀ (t : ℕ) (ht : t + 1 < k) (j : ℕ) (hj : j + ℓ ≤ m + m),
        i = t * m + j →
        wordSlice (concatWords k w) i ℓ hi =
          wordSlice (Fin.append (w ⟨t, by omega⟩) (w ⟨t + 1, ht⟩)) j ℓ hj := by
      intro t ht j hj hij
      ext r
      simp only [wordSlice_apply]
      by_cases hr : j + r.val < m
      · have hidx1 : (⟨j + r.val, by omega⟩ : Fin (m + m)) =
            Fin.castAdd m ⟨j + r.val, hr⟩ := rfl
        rw [hidx1, Fin.append_left]
        have hblk := congr_fun (wordSlice_concatWords_block w ⟨t, by omega⟩) ⟨j + r.val, hr⟩
        simp only [wordSlice_apply] at hblk
        rw [← hblk]
        congr 1
        ext
        simp [hij, Nat.add_assoc]
      · have hr_ge : m ≤ j + r.val := by omega
        have hr_sub : j + r.val - m < m := by omega
        have hidx2 : (⟨j + r.val, by omega⟩ : Fin (m + m)) =
            Fin.natAdd m ⟨j + r.val - m, hr_sub⟩ := by
          ext
          simp
          omega
        rw [hidx2, Fin.append_right]
        have hblk := congr_fun (wordSlice_concatWords_block w ⟨t + 1, ht⟩)
          ⟨j + r.val - m, hr_sub⟩
        simp only [wordSlice_apply] at hblk
        rw [← hblk]
        congr 1
        ext
        have hsucc : (t + 1) * m = t * m + m := Nat.succ_mul t m
        simp [hij, hsucc]
        omega
    by_cases hlast : (k - 1) * m ≤ i
    · have hk2 : k - 2 + 1 = k - 1 := by omega
      have hk1 : k - 1 + 1 = k := by omega
      have h1 : (k - 2) * m + m = (k - 1) * m := by
        rw [← hk2, Nat.succ_mul]
      have h2 : (k - 1) * m + m = k * m := by
        calc (k - 1) * m + m = (k - 1 + 1) * m := (Nat.succ_mul (k - 1) m).symm
          _ = k * m := by rw [hk1]
      have hle2 : (k - 2) * m ≤ i := by omega
      refine ⟨k - 2, by omega, i - (k - 2) * m, by omega, ?_⟩
      exact hblock (k - 2) (by omega) (i - (k - 2) * m) (by omega) (by omega)
    · have hi_lt : i < (k - 1) * m := by omega
      set t := i / m
      have ht_lt_k1 : t < k - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi_lt)
      have ht : t + 1 < k := by omega
      have htm_le : t * m ≤ i := Nat.div_mul_le_self i m
      have hi_lt_succ : i < (t + 1) * m := by
        rw [Nat.succ_mul]
        exact Nat.lt_div_mul_add hm_pos
      have hsucc : t * m + m = (t + 1) * m := (Nat.succ_mul t m).symm
      refine ⟨t, ht, i - t * m, by omega, ?_⟩
      exact hblock t ht (i - t * m) (by omega) (by omega)

end BinaryWords

section LocallyBalancedDefs

/-- A binary word `x` of length `n` is `(ℓ, δ)`-locally balanced if every contiguous subword of
length `ℓ` has Hamming weight in `[ℓ / 2 - δ, ℓ / 2 + δ]`. -/
def IsLocallyBalanced {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) : Prop :=
  ∀ (i : ℕ) (h : i + ℓ ≤ n),
    (ℓ : ℝ) / 2 - (δ : ℝ) ≤ (hammingNorm (wordSlice x i ℓ h) : ℝ) ∧
      (hammingNorm (wordSlice x i ℓ h) : ℝ) ≤ (ℓ : ℝ) / 2 + (δ : ℝ)

/-- Definitional unfolding of `IsLocallyBalanced`. -/
lemma isLocallyBalanced_def {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) :
    IsLocallyBalanced ℓ δ x ↔
      ∀ (i : ℕ) (h : i + ℓ ≤ n),
        (ℓ : ℝ) / 2 - (δ : ℝ) ≤ (hammingNorm (wordSlice x i ℓ h) : ℝ) ∧
          (hammingNorm (wordSlice x i ℓ h) : ℝ) ≤ (ℓ : ℝ) / 2 + (δ : ℝ) :=
  Iff.rfl

/-- Any word strictly shorter than `ℓ` is vacuously `(ℓ, δ)`-locally balanced. -/
theorem isLocallyBalanced_of_lt {n ℓ δ : ℕ} (hn : n < ℓ) (x : Fin n → ZMod 2) :
    IsLocallyBalanced ℓ δ x := by
  intro i h
  omega

/-- Exact integer doubled-weight characterization of `IsLocallyBalanced`, valid for all `ℓ, δ`. -/
theorem isLocallyBalanced_iff_two_mul_int {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) :
    IsLocallyBalanced ℓ δ x ↔
      ∀ (i : ℕ) (h : i + ℓ ≤ n),
        (ℓ : ℤ) - 2 * (δ : ℤ) ≤ 2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) ∧
          2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) ≤ (ℓ : ℤ) + 2 * (δ : ℤ) := by
  refine forall₂_congr fun i h ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩
  · have h1r :
        (((ℓ : ℤ) - 2 * (δ : ℤ) : ℤ) : ℝ) ≤
          ((2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2r :
        ((2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) : ℤ) : ℝ) ≤
          (((ℓ : ℤ) + 2 * (δ : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact ⟨Int.cast_le.mp h1r, Int.cast_le.mp h2r⟩
  · have h1r :
        (((ℓ : ℤ) - 2 * (δ : ℤ) : ℤ) : ℝ) ≤
          ((2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr h1
    have h2r :
        ((2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) : ℤ) : ℝ) ≤
          (((ℓ : ℤ) + 2 * (δ : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr h2
    push_cast at h1r h2r
    exact ⟨by linarith, by linarith⟩

/-- Exact integer characterization of `IsLocallyBalanced` when `ℓ` is even. -/
theorem isLocallyBalanced_iff_int {n ℓ δ : ℕ} (hℓ : Even ℓ) (x : Fin n → ZMod 2) :
    IsLocallyBalanced ℓ δ x ↔
      ∀ (i : ℕ) (h : i + ℓ ≤ n),
        ((ℓ / 2 : ℕ) : ℤ) - (δ : ℤ) ≤ (hammingNorm (wordSlice x i ℓ h) : ℤ) ∧
          (hammingNorm (wordSlice x i ℓ h) : ℤ) ≤ ((ℓ / 2 : ℕ) : ℤ) + (δ : ℤ) := by
  rw [isLocallyBalanced_iff_two_mul_int]
  rcases hℓ with ⟨k, rfl⟩
  have hk2 : (k + k) / 2 = k := by omega
  refine forall₂_congr fun i h ↦ ?_
  rw [hk2]
  omega

/-- Bounded `Fin` characterization of `IsLocallyBalanced` for decidability. -/
lemma isLocallyBalanced_iff_fin {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) :
    IsLocallyBalanced ℓ δ x ↔
      ∀ i : Fin (n + 1 - ℓ),
        (ℓ : ℤ) - 2 * (δ : ℤ) ≤
          2 * (hammingNorm (wordSlice x i.val ℓ (by omega)) : ℤ) ∧
        2 * (hammingNorm (wordSlice x i.val ℓ (by omega)) : ℤ) ≤
          (ℓ : ℤ) + 2 * (δ : ℤ) := by
  rw [isLocallyBalanced_iff_two_mul_int]
  constructor
  · intro h i
    exact h i.val (by omega)
  · intro h i hi
    exact h ⟨i, by omega⟩

/-- Decidability of `IsLocallyBalanced ℓ δ` on binary words of length `n`. -/
instance instDecidablePredIsLocallyBalanced (n ℓ δ : ℕ) :
    DecidablePred (IsLocallyBalanced (n := n) ℓ δ) :=
  fun x ↦ decidable_of_iff _ (isLocallyBalanced_iff_fin ℓ δ x).symm

/-- Simplification of `(6, 1)`-local balance on a length-`6` window to `2 ≤ wt ≤ 4`. -/
@[simp]
lemma isLocallyBalanced_six_one_iff {n : ℕ} (x : Fin n → ZMod 2) :
    IsLocallyBalanced 6 1 x ↔
      ∀ (i : ℕ) (h : i + 6 ≤ n),
        2 ≤ hammingNorm (wordSlice x i 6 h) ∧ hammingNorm (wordSlice x i 6 h) ≤ 4 := by
  rw [isLocallyBalanced_iff_two_mul_int]
  refine forall₂_congr fun i h ↦ ?_
  omega

/-- Simplification of `(4, 1)`-local balance on a length-`4` window to `1 ≤ wt ≤ 3`. -/
@[simp]
lemma isLocallyBalanced_four_one_iff {n : ℕ} (x : Fin n → ZMod 2) :
    IsLocallyBalanced 4 1 x ↔
      ∀ (i : ℕ) (h : i + 4 ≤ n),
        1 ≤ hammingNorm (wordSlice x i 4 h) ∧ hammingNorm (wordSlice x i 4 h) ≤ 3 := by
  rw [isLocallyBalanced_iff_two_mul_int]
  refine forall₂_congr fun i h ↦ ?_
  omega

/-- Any contiguous subword of an `(ℓ, δ)`-locally balanced word is `(ℓ, δ)`-locally balanced. -/
theorem IsLocallyBalanced.wordSlice {n ℓ δ : ℕ} {x : Fin n → ZMod 2}
    (hx : IsLocallyBalanced ℓ δ x) (i m : ℕ) (hi : i + m ≤ n) :
    IsLocallyBalanced ℓ δ (wordSlice x i m hi) := by
  intro j hj
  rw [wordSlice_wordSlice]
  exact hx (i + j) (by omega)

/-- The left factor of an `(ℓ, δ)`-locally balanced concatenation `Fin.append u v` is
`(ℓ, δ)`-locally balanced. -/
theorem isLocallyBalanced_left_of_append {m n ℓ δ : ℕ} {u : Fin m → ZMod 2}
    {v : Fin n → ZMod 2} (h : IsLocallyBalanced ℓ δ (Fin.append u v)) :
    IsLocallyBalanced ℓ δ u := by
  intro i hi
  have h1 := h i (by omega)
  rwa [wordSlice_append_left u v i ℓ hi] at h1

/-- The right factor of an `(ℓ, δ)`-locally balanced concatenation `Fin.append u v` is
`(ℓ, δ)`-locally balanced. -/
theorem isLocallyBalanced_right_of_append {m n ℓ δ : ℕ} {u : Fin m → ZMod 2}
    {v : Fin n → ZMod 2} (h : IsLocallyBalanced ℓ δ (Fin.append u v)) :
    IsLocallyBalanced ℓ δ v := by
  intro i hi
  have h1 := h (m + i) (by omega)
  rw [wordSlice_append_right u v (m + i) ℓ (Nat.le_add_right m i) (by omega)] at h1
  have hsub : wordSlice v (m + i - m) ℓ (by omega) = wordSlice v i ℓ hi := by
    congr 1
    omega
  rwa [hsub] at h1

/-- A binary word `x` is strongly `(ℓ, δ)`-locally balanced if it is `(ℓ', δ)`-locally balanced
for every even integer `ℓ' ≥ ℓ`. -/
def IsStronglyLocallyBalanced {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) : Prop :=
  ∀ ℓ' : ℕ, ℓ ≤ ℓ' → Even ℓ' → IsLocallyBalanced ℓ' δ x

/-- Definitional unfolding of `IsStronglyLocallyBalanced`. -/
lemma isStronglyLocallyBalanced_def {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) :
    IsStronglyLocallyBalanced ℓ δ x ↔
      ∀ ℓ' : ℕ, ℓ ≤ ℓ' → Even ℓ' → IsLocallyBalanced ℓ' δ x :=
  Iff.rfl

/-- Bounded characterization of `IsStronglyLocallyBalanced`, since lengths `ℓ' > n` hold
vacuously. -/
theorem isStronglyLocallyBalanced_iff_bounded {n : ℕ} (ℓ δ : ℕ) (x : Fin n → ZMod 2) :
    IsStronglyLocallyBalanced ℓ δ x ↔
      ∀ ℓ' ∈ Finset.Icc ℓ n, Even ℓ' → IsLocallyBalanced ℓ' δ x := by
  constructor
  · intro h ℓ' hmem heven
    exact h ℓ' (Finset.mem_Icc.mp hmem).1 heven
  · intro h ℓ' hle heven
    by_cases hle_n : ℓ' ≤ n
    · exact h ℓ' (Finset.mem_Icc.mpr ⟨hle, hle_n⟩) heven
    · exact isLocallyBalanced_of_lt (by omega) x

/-- Decidability of `IsStronglyLocallyBalanced ℓ δ` on binary words of length `n`. -/
instance instDecidablePredIsStronglyLocallyBalanced (n ℓ δ : ℕ) :
    DecidablePred (IsStronglyLocallyBalanced (n := n) ℓ δ) :=
  fun x ↦ decidable_of_iff _ (isStronglyLocallyBalanced_iff_bounded ℓ δ x).symm

/-- A strongly `(ℓ, δ)`-locally balanced word is `(ℓ, δ)`-locally balanced when `ℓ` is even. -/
theorem IsStronglyLocallyBalanced.isLocallyBalanced {n ℓ δ : ℕ} {x : Fin n → ZMod 2}
    (hx : IsStronglyLocallyBalanced ℓ δ x) (hℓ : Even ℓ) :
    IsLocallyBalanced ℓ δ x :=
  hx ℓ le_rfl hℓ

/-- Any contiguous subword of a strongly `(ℓ, δ)`-locally balanced word is strongly
`(ℓ, δ)`-locally balanced. -/
theorem IsStronglyLocallyBalanced.wordSlice {n ℓ δ : ℕ} {x : Fin n → ZMod 2}
    (hx : IsStronglyLocallyBalanced ℓ δ x) (i m : ℕ) (hi : i + m ≤ n) :
    IsStronglyLocallyBalanced ℓ δ (wordSlice x i m hi) :=
  fun ℓ' hle heven ↦ (hx ℓ' hle heven).wordSlice i m hi

/-- The set `Σ^n(ℓ, δ)` of all `(ℓ, δ)`-locally balanced binary words of length `n`. -/
def locallyBalancedWords (n ℓ δ : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (IsLocallyBalanced ℓ δ)

/-- Membership in `locallyBalancedWords n ℓ δ`. -/
@[simp, grind =]
lemma mem_locallyBalancedWords {n ℓ δ : ℕ} {x : Fin n → ZMod 2} :
    x ∈ locallyBalancedWords n ℓ δ ↔ IsLocallyBalanced ℓ δ x := by
  simp [locallyBalancedWords]

/-- The set `Σ^n(≥ ℓ, δ)` of all strongly `(ℓ, δ)`-locally balanced binary words of length `n`. -/
def stronglyLocallyBalancedWords (n ℓ δ : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (IsStronglyLocallyBalanced ℓ δ)

/-- Membership in `stronglyLocallyBalancedWords n ℓ δ`. -/
@[simp, grind =]
lemma mem_stronglyLocallyBalancedWords {n ℓ δ : ℕ} {x : Fin n → ZMod 2} :
    x ∈ stronglyLocallyBalancedWords n ℓ δ ↔ IsStronglyLocallyBalanced ℓ δ x := by
  simp [stronglyLocallyBalancedWords]

/-- Every strongly `(ℓ, δ)`-locally balanced word of length `n` belongs to `Σ^n(ℓ, δ)` when `ℓ`
is even. -/
theorem stronglyLocallyBalancedWords_subset_locallyBalancedWords {n ℓ δ : ℕ} (hℓ : Even ℓ) :
    stronglyLocallyBalancedWords n ℓ δ ⊆ locallyBalancedWords n ℓ δ := by
  intro x hx
  rw [mem_locallyBalancedWords]
  exact (mem_stronglyLocallyBalancedWords.mp hx).isLocallyBalanced hℓ

/-- The base-`2` capacity `ℂ(ℓ, δ) = limsup_{n → ∞} log₂ |Σ^n(ℓ, δ)| / n` of `(ℓ, δ)`-locally
balanced binary words. -/
noncomputable def locallyBalancedCapacity (ℓ δ : ℕ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb 2 ((locallyBalancedWords n ℓ δ).card : ℝ) / (n : ℝ))
    Filter.atTop

/-- Definitional unfolding of `locallyBalancedCapacity`. -/
lemma locallyBalancedCapacity_def (ℓ δ : ℕ) :
    locallyBalancedCapacity ℓ δ =
      Filter.limsup
        (fun n : ℕ ↦ Real.logb 2 ((locallyBalancedWords n ℓ δ).card : ℝ) / (n : ℝ))
        Filter.atTop :=
  rfl

/-- The base-`2` capacity `ℂ(≥ ℓ, δ) = limsup_{n → ∞} log₂ |Σ^n(≥ ℓ, δ)| / n` of strongly
`(ℓ, δ)`-locally balanced binary words. -/
noncomputable def stronglyLocallyBalancedCapacity (ℓ δ : ℕ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb 2 ((stronglyLocallyBalancedWords n ℓ δ).card : ℝ) / (n : ℝ))
    Filter.atTop

/-- Definitional unfolding of `stronglyLocallyBalancedCapacity`. -/
lemma stronglyLocallyBalancedCapacity_def (ℓ δ : ℕ) :
    stronglyLocallyBalancedCapacity ℓ δ =
      Filter.limsup
        (fun n : ℕ ↦ Real.logb 2 ((stronglyLocallyBalancedWords n ℓ δ).card : ℝ) / (n : ℝ))
        Filter.atTop :=
  rfl

end LocallyBalancedDefs

section RunningDigitalSum

/-- Running digital sum prefix `s_i = ∑_{j < i} (-1)^(1 - x_j)` of a binary word `x`. -/
def rdsPrefixSum {n : ℕ} (x : Fin n → ZMod 2) (i : ℕ) : ℤ :=
  ∑ j : Fin n, if j.val < i then (if x j = 1 then (1 : ℤ) else -1) else 0

/-- Definitional unfolding of `rdsPrefixSum`. -/
lemma rdsPrefixSum_def {n : ℕ} (x : Fin n → ZMod 2) (i : ℕ) :
    rdsPrefixSum x i = ∑ j : Fin n, if j.val < i then (if x j = 1 then (1 : ℤ) else -1) else 0 :=
  rfl

/-- At `i = 0`, the running digital sum is `0`. -/
@[simp]
lemma rdsPrefixSum_zero {n : ℕ} (x : Fin n → ZMod 2) : rdsPrefixSum x 0 = 0 := by
  simp [rdsPrefixSum]

/-- One-step recurrence for `rdsPrefixSum` at `i < n`. -/
lemma rdsPrefixSum_succ {n : ℕ} (x : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    rdsPrefixSum x (i + 1) = rdsPrefixSum x i + (if x ⟨i, hi⟩ = 1 then (1 : ℤ) else -1) := by
  simp only [rdsPrefixSum]
  have hsplit : ∀ j : Fin n,
      (if j.val < i + 1 then (if x j = 1 then (1 : ℤ) else -1) else 0) =
        (if j.val < i then (if x j = 1 then (1 : ℤ) else -1) else 0) +
          (if j = ⟨i, hi⟩ then (if x j = 1 then (1 : ℤ) else -1) else 0) := by
    rintro ⟨j, hj_lt⟩
    by_cases hj1 : j < i
    · have hjne : (⟨j, hj_lt⟩ : Fin n) ≠ ⟨i, hi⟩ := by intro heq; simp at heq; omega
      have hj2 : j < i + 1 := by omega
      simp [hj1, hj2, hjne]
    · by_cases hjeq : (⟨j, hj_lt⟩ : Fin n) = ⟨i, hi⟩
      · have hji : j = i := Fin.ext_iff.mp hjeq
        subst hji
        simp
      · have hjne : j ≠ i := fun h ↦ hjeq (Fin.ext h)
        have hj2 : ¬ (j < i + 1) := by omega
        simp [hj1, hj2, hjeq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp

/-- For `i ≤ n`, `rdsPrefixSum x i = 2 * wt(x[0; i]) - i`. -/
theorem rdsPrefixSum_eq_two_mul_hammingNorm_sub {n : ℕ} (x : Fin n → ZMod 2) (i : ℕ)
    (hi : i ≤ n) :
    rdsPrefixSum x i = 2 * (hammingNorm (wordSlice x 0 i (by omega)) : ℤ) - (i : ℤ) := by
  induction i with
  | zero =>
      simp [hammingNorm]
  | succ i ih =>
      have hi' : i ≤ n := by omega
      rw [rdsPrefixSum_succ x i (by omega), ih hi']
      have hwt : (hammingNorm (wordSlice x 0 (i + 1) (by omega)) : ℤ) =
          (hammingNorm (wordSlice x 0 i (by omega)) : ℤ) +
            (if x ⟨i, by omega⟩ = 1 then (1 : ℤ) else 0) := by
        rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite, Fin.sum_univ_castSucc]
        simp only [wordSlice_apply, Fin.val_castSucc, Fin.val_last, zero_add]
      rw [hwt]
      rcases zmod_two_eq_zero_or_one (x ⟨i, by omega⟩) with hb | hb <;> simp [hb] <;> omega

/-- Difference of running digital sums across a contiguous subword `x[i; ℓ]` equals
`2 * wt(x[i; ℓ]) - ℓ`. -/
theorem rdsPrefixSum_sub_rdsPrefixSum {n : ℕ} (x : Fin n → ZMod 2) (i ℓ : ℕ)
    (h : i + ℓ ≤ n) :
    rdsPrefixSum x (i + ℓ) - rdsPrefixSum x i =
      2 * (hammingNorm (wordSlice x i ℓ h) : ℤ) - (ℓ : ℤ) := by
  induction ℓ with
  | zero =>
      simp [hammingNorm]
  | succ ℓ ih =>
      have h' : i + ℓ ≤ n := by omega
      have hsucc : i + (ℓ + 1) = (i + ℓ) + 1 := by omega
      rw [hsucc, rdsPrefixSum_succ x (i + ℓ) (by omega)]
      have hsub := ih h'
      have hwt : (hammingNorm (wordSlice x i (ℓ + 1) h) : ℤ) =
          (hammingNorm (wordSlice x i ℓ h') : ℤ) +
            (if x ⟨i + ℓ, by omega⟩ = 1 then (1 : ℤ) else 0) := by
        rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite, Fin.sum_univ_castSucc]
        simp only [wordSlice_apply, Fin.val_castSucc, Fin.val_last]
        congr 1
      rw [hwt]
      rcases zmod_two_eq_zero_or_one (x ⟨i + ℓ, by omega⟩) with hb | hb <;>
        simp [hb] <;> omega

/-- Running digital sum of a concatenation `Fin.append u v` splits additively. -/
theorem rdsPrefixSum_append_right {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
    (r : ℕ) (hr : r ≤ n) :
    rdsPrefixSum (Fin.append u v) (m + r) = rdsPrefixSum u m + rdsPrefixSum v r := by
  induction r with
  | zero =>
      simp only [add_zero, rdsPrefixSum_zero]
      rw [rdsPrefixSum_eq_two_mul_hammingNorm_sub _ m (by omega),
        rdsPrefixSum_eq_two_mul_hammingNorm_sub u m (by omega)]
      have hslice : wordSlice (Fin.append u v) 0 m (by omega) = wordSlice u 0 m (by omega) :=
        wordSlice_append_left u v 0 m (by omega)
      rw [hslice]
  | succ r ih =>
      have hr' : r ≤ n := by omega
      have hsucc : m + (r + 1) = (m + r) + 1 := by omega
      rw [hsucc, rdsPrefixSum_succ _ (m + r) (by omega), ih hr', rdsPrefixSum_succ v r (by omega)]
      have hidx : (⟨m + r, by omega⟩ : Fin (m + n)) = Fin.natAdd m ⟨r, by omega⟩ := by
        ext
        simp
      rw [hidx, Fin.append_right]
      ring

/-- Running digital sum on the prefix of `Fin.append u v` of length `i ≤ m`. -/
theorem rdsPrefixSum_append_left {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
    (i : ℕ) (hi : i ≤ m) :
    rdsPrefixSum (Fin.append u v) i = rdsPrefixSum u i := by
  rw [rdsPrefixSum_eq_two_mul_hammingNorm_sub _ i (by omega),
    rdsPrefixSum_eq_two_mul_hammingNorm_sub u i (by omega)]
  have hslice : wordSlice (Fin.append u v) 0 i (by omega) = wordSlice u 0 i (by omega) :=
    wordSlice_append_left u v 0 i (by omega)
  rw [hslice]

/-- Running digital sum sequence `RDS(x) = (s_0, s_1, ..., s_n) ∈ ℤ^(n+1)` of `x`. -/
def rdsSeq {n : ℕ} (x : Fin n → ZMod 2) : Fin (n + 1) → ℤ :=
  fun i ↦ rdsPrefixSum x i.val

/-- Evaluation of `rdsSeq x i`. -/
@[simp, grind =]
lemma rdsSeq_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin (n + 1)) :
    rdsSeq x i = rdsPrefixSum x i.val :=
  rfl

/-- Maximum entry of `RDS(x)`. -/
def rdsMax {n : ℕ} (x : Fin n → ZMod 2) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (rdsSeq x)

/-- Minimum entry of `RDS(x)`. -/
def rdsMin {n : ℕ} (x : Fin n → ZMod 2) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (rdsSeq x)

/-- Running digital sum discrepancy `dis(x) = max_{0 ≤ i ≤ n} s_i - min_{0 ≤ i ≤ n} s_i`. -/
def rdsDiscrepancy {n : ℕ} (x : Fin n → ZMod 2) : ℤ :=
  rdsMax x - rdsMin x

/-- Definitional unfolding of `rdsDiscrepancy`. -/
lemma rdsDiscrepancy_def {n : ℕ} (x : Fin n → ZMod 2) :
    rdsDiscrepancy x = rdsMax x - rdsMin x :=
  rfl

/-- Every entry `rdsSeq x i` lies between `rdsMin x` and `rdsMax x`. -/
lemma rdsMin_le_rdsSeq_le_rdsMax {n : ℕ} (x : Fin n → ZMod 2) (i : Fin (n + 1)) :
    rdsMin x ≤ rdsSeq x i ∧ rdsSeq x i ≤ rdsMax x :=
  ⟨Finset.inf'_le (rdsSeq x) (Finset.mem_univ i),
   Finset.le_sup' (rdsSeq x) (Finset.mem_univ i)⟩

/-- Difference of any two entries of `RDS(x)` is bounded by `rdsDiscrepancy x`. -/
theorem rdsSeq_sub_le_rdsDiscrepancy {n : ℕ} (x : Fin n → ZMod 2) (i j : Fin (n + 1)) :
    rdsSeq x i - rdsSeq x j ≤ rdsDiscrepancy x := by
  have hi := (rdsMin_le_rdsSeq_le_rdsMax x i).2
  have hj := (rdsMin_le_rdsSeq_le_rdsMax x j).1
  rw [rdsDiscrepancy_def]
  omega

/-- `rdsMin x ≤ 0` and `0 ≤ rdsMax x`, so `0 ≤ rdsDiscrepancy x`. -/
theorem rdsDiscrepancy_nonneg {n : ℕ} (x : Fin n → ZMod 2) : 0 ≤ rdsDiscrepancy x := by
  have h0 := rdsMin_le_rdsSeq_le_rdsMax x 0
  simp only [rdsSeq_apply, Fin.val_zero, rdsPrefixSum_zero] at h0
  rw [rdsDiscrepancy_def]
  omega

/-- If every entry of `RDS(x)` lies in `[a, b]`, then `dis(x) ≤ b - a`. -/
theorem rdsDiscrepancy_le_of_mem_Icc {n : ℕ} (x : Fin n → ZMod 2) {a b : ℤ}
    (h : ∀ i : Fin (n + 1), a ≤ rdsSeq x i ∧ rdsSeq x i ≤ b) :
    rdsDiscrepancy x ≤ b - a := by
  have hmax : rdsMax x ≤ b := Finset.sup'_le Finset.univ_nonempty (rdsSeq x) fun i _ ↦ (h i).2
  have hmin : a ≤ rdsMin x := Finset.le_inf' Finset.univ_nonempty (rdsSeq x) fun i _ ↦ (h i).1
  rw [rdsDiscrepancy_def]
  omega

/-- A binary word `x` is a `δ`-RDS word if `dis(x) ≤ δ`. -/
def IsRDSWord {n : ℕ} (δ : ℤ) (x : Fin n → ZMod 2) : Prop :=
  rdsDiscrepancy x ≤ δ

/-- Definitional unfolding of `IsRDSWord`. -/
lemma isRDSWord_def {n : ℕ} (δ : ℤ) (x : Fin n → ZMod 2) :
    IsRDSWord δ x ↔ rdsDiscrepancy x ≤ δ :=
  Iff.rfl

/-- Decidability of `IsRDSWord δ` on binary words of length `n`. -/
instance instDecidablePredIsRDSWord (n : ℕ) (δ : ℤ) :
    DecidablePred (IsRDSWord (n := n) δ) :=
  fun x ↦ inferInstanceAs (Decidable (rdsDiscrepancy x ≤ δ))

/-- The set `Σ^n_RDS(δ)` of all `δ`-RDS binary words of length `n`. -/
def rdsWords (n : ℕ) (δ : ℤ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (IsRDSWord δ)

/-- Membership in `rdsWords n δ`. -/
@[simp, grind =]
lemma mem_rdsWords {n : ℕ} {δ : ℤ} {x : Fin n → ZMod 2} :
    x ∈ rdsWords n δ ↔ IsRDSWord δ x := by
  simp [rdsWords]

/-- The base-`2` capacity `ℂ_RDS(δ) = limsup_{n → ∞} log₂ |Σ^n_RDS(δ)| / n`. -/
noncomputable def rdsCapacity (δ : ℤ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb 2 ((rdsWords n δ).card : ℝ) / (n : ℝ))
    Filter.atTop

/-- Definitional unfolding of `rdsCapacity`. -/
lemma rdsCapacity_def (δ : ℤ) :
    rdsCapacity δ =
      Filter.limsup
        (fun n : ℕ ↦ Real.logb 2 ((rdsWords n δ).card : ℝ) / (n : ℝ))
        Filter.atTop :=
  rfl

/-- Fundamental parity bridge: any binary word with RDS discrepancy `dis(x) ≤ 2δ + 1` is
strongly `(ℓ, δ)`-locally balanced for every `ℓ`. -/
theorem isStronglyLocallyBalanced_of_rdsDiscrepancy_le {n ℓ δ : ℕ}
    {x : Fin n → ZMod 2} (hdis : rdsDiscrepancy x ≤ 2 * (δ : ℤ) + 1) :
    IsStronglyLocallyBalanced ℓ δ x := by
  intro ℓ' _ heven
  rw [isLocallyBalanced_iff_two_mul_int]
  intro i hi
  have hdiff := rdsPrefixSum_sub_rdsPrefixSum x i ℓ' hi
  have hle1 : rdsSeq x ⟨i + ℓ', by omega⟩ - rdsSeq x ⟨i, by omega⟩ ≤ rdsDiscrepancy x :=
    rdsSeq_sub_le_rdsDiscrepancy x ⟨i + ℓ', by omega⟩ ⟨i, by omega⟩
  have hle2 : rdsSeq x ⟨i, by omega⟩ - rdsSeq x ⟨i + ℓ', by omega⟩ ≤ rdsDiscrepancy x :=
    rdsSeq_sub_le_rdsDiscrepancy x ⟨i, by omega⟩ ⟨i + ℓ', by omega⟩
  simp only [rdsSeq_apply] at hle1 hle2
  rcases heven with ⟨k, rfl⟩
  omega

end RunningDigitalSum

section NonVacuityAndCapacityBounds

/-- The alternating binary word `(0, 1, 0, 1, ...)` of length `n`. -/
def alternatingWord (n : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if Even i.val then 0 else 1

/-- Coordinate evaluation of `alternatingWord`. -/
@[simp, grind =]
lemma alternatingWord_apply (n : ℕ) (i : Fin n) :
    alternatingWord n i = if Even i.val then 0 else 1 :=
  rfl

/-- The running digital sum of `alternatingWord n` at prefix `i ≤ n` is `0` if `i` is even
and `-1` if `i` is odd. -/
theorem rdsPrefixSum_alternatingWord (n i : ℕ) (hi : i ≤ n) :
    rdsPrefixSum (alternatingWord n) i = if Even i then 0 else -1 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [rdsPrefixSum_succ (alternatingWord n) i (by omega), ih (by omega)]
      simp only [alternatingWord_apply]
      by_cases hev : Even i
      · have hodd : ¬ Even (i + 1) := by
          rcases hev with ⟨k, rfl⟩
          intro ⟨m, hm⟩
          omega
        simp [hev, hodd]
      · have hodd : Odd i := Nat.not_even_iff_odd.mp hev
        have hev1 : Even (i + 1) := hodd.add_one
        simp [hev, hev1]

/-- Every prefix sum of `alternatingWord n` lies in `[-1, 0]`, so `dis(alternatingWord n) ≤ 1`. -/
theorem rdsDiscrepancy_alternatingWord_le_one (n : ℕ) :
    rdsDiscrepancy (alternatingWord n) ≤ 1 := by
  have h := rdsDiscrepancy_le_of_mem_Icc (alternatingWord n) (a := -1) (b := 0) fun i ↦ by
    rw [rdsSeq_apply, rdsPrefixSum_alternatingWord n i.val (by omega)]
    split_ifs <;> omega
  omega

/-- For all `n, ℓ, δ`, `alternatingWord n` is strongly `(ℓ, δ)`-locally balanced. -/
theorem alternatingWord_isStronglyLocallyBalanced (n ℓ δ : ℕ) :
    IsStronglyLocallyBalanced ℓ δ (alternatingWord n) :=
  isStronglyLocallyBalanced_of_rdsDiscrepancy_le
    (le_trans (rdsDiscrepancy_alternatingWord_le_one n) (by omega))

/-- For all `n, ℓ, δ`, `alternatingWord n` belongs to `Σ^n(≥ ℓ, δ)`. -/
theorem alternatingWord_mem_stronglyLocallyBalancedWords (n ℓ δ : ℕ) :
    alternatingWord n ∈ stronglyLocallyBalancedWords n ℓ δ :=
  mem_stronglyLocallyBalancedWords.mpr (alternatingWord_isStronglyLocallyBalanced n ℓ δ)

/-- For `Even ℓ` and all `n, δ`, `alternatingWord n` belongs to `Σ^n(ℓ, δ)`. -/
theorem alternatingWord_mem_locallyBalancedWords_of_even {ℓ : ℕ} (hℓ : Even ℓ) (n δ : ℕ) :
    alternatingWord n ∈ locallyBalancedWords n ℓ δ :=
  mem_locallyBalancedWords.mpr (alternatingWord_isStronglyLocallyBalanced n ℓ δ ℓ le_rfl hℓ)

/-- For any `ℓ` and `0 < δ`, `alternatingWord n` belongs to `Σ^n(ℓ, δ)`. -/
theorem alternatingWord_mem_locallyBalancedWords {δ : ℕ} (hδ : 0 < δ) (n ℓ : ℕ) :
    alternatingWord n ∈ locallyBalancedWords n ℓ δ := by
  rw [mem_locallyBalancedWords, isLocallyBalanced_iff_two_mul_int]
  intro i hi
  have hdiff := rdsPrefixSum_sub_rdsPrefixSum (alternatingWord n) i ℓ hi
  have h1 := rdsPrefixSum_alternatingWord n (i + ℓ) hi
  have h2 := rdsPrefixSum_alternatingWord n i (by omega)
  split_ifs at h1 h2 <;> omega

/-- For all `n, ℓ, δ`, `Σ^n(≥ ℓ, δ)` is nonempty (`card ≥ 1`). -/
theorem one_le_card_stronglyLocallyBalancedWords (n ℓ δ : ℕ) :
    1 ≤ (stronglyLocallyBalancedWords n ℓ δ).card :=
  Finset.card_pos.mpr ⟨alternatingWord n, alternatingWord_mem_stronglyLocallyBalancedWords n ℓ δ⟩

/-- For `0 < δ`, `Σ^n(ℓ, δ)` is nonempty (`card ≥ 1`). -/
theorem one_le_card_locallyBalancedWords {δ : ℕ} (hδ : 0 < δ) (n ℓ : ℕ) :
    1 ≤ (locallyBalancedWords n ℓ δ).card :=
  Finset.card_pos.mpr ⟨alternatingWord n, alternatingWord_mem_locallyBalancedWords hδ n ℓ⟩

/-- Cardinality of `Σ^n(ℓ, δ)` is at most `2 ^ n`. -/
theorem card_locallyBalancedWords_le_two_pow (n ℓ δ : ℕ) :
    (locallyBalancedWords n ℓ δ).card ≤ 2 ^ n := by
  calc (locallyBalancedWords n ℓ δ).card
      ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp

/-- Cardinality of `Σ^n(≥ ℓ, δ)` is at most `2 ^ n`. -/
theorem card_stronglyLocallyBalancedWords_le_two_pow (n ℓ δ : ℕ) :
    (stronglyLocallyBalancedWords n ℓ δ).card ≤ 2 ^ n := by
  calc (stronglyLocallyBalancedWords n ℓ δ).card
      ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp

private lemma logb_two_card_div_nonneg {α : Type*} (s : Finset α) (hs : 1 ≤ s.card) (n : ℕ) :
    0 ≤ Real.logb 2 (s.card : ℝ) / (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs
  have hlog : 0 ≤ Real.logb 2 (s.card : ℝ) := Real.logb_nonneg (by norm_num) h1
  positivity

private lemma logb_two_card_div_le_one {α : Type*} (s : Finset α) {n : ℕ}
    (hn : 0 < n) (hs : s.card ≤ 2 ^ n) :
    Real.logb 2 (s.card : ℝ) / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_one hn_pos]
  by_cases hs0 : s.card = 0
  · simp only [hs0, CharP.cast_eq_zero, Real.logb_zero]
    positivity
  · have hs_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
    have hle : (s.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hs
    calc Real.logb 2 (s.card : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) hs_pos hle
      _ = Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) := by rw [Real.rpow_natCast]
      _ = n := Real.logb_rpow (by norm_num) (by norm_num)

/-- For `0 < δ`, the capacity `ℂ(ℓ, δ)` is nonnegative. -/
theorem locallyBalancedCapacity_nonneg {δ : ℕ} (hδ : 0 < δ) (ℓ : ℕ) :
    0 ≤ locallyBalancedCapacity ℓ δ := by
  have h0 : Filter.limsup (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop = 0 := Filter.limsup_const (0 : ℝ)
  rw [locallyBalancedCapacity_def, ← h0]
  refine Filter.limsup_le_limsup ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      logb_two_card_div_nonneg _ (one_le_card_locallyBalancedWords hδ n ℓ) n
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun _ ↦ le_rfl
  · refine ⟨(1 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    exact logb_two_card_div_le_one _ hn (card_locallyBalancedWords_le_two_pow n ℓ δ)

/-- For `0 < δ`, the capacity `ℂ(ℓ, δ)` is at most `1`. -/
theorem locallyBalancedCapacity_le_one {δ : ℕ} (hδ : 0 < δ) (ℓ : ℕ) :
    locallyBalancedCapacity ℓ δ ≤ 1 := by
  have h1 : Filter.limsup (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop = 1 := Filter.limsup_const (1 : ℝ)
  rw [locallyBalancedCapacity_def, ← h1]
  refine Filter.limsup_le_limsup ?_ ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      logb_two_card_div_le_one _ hn (card_locallyBalancedWords_le_two_pow n ℓ δ)⟩
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦
      logb_two_card_div_nonneg _ (one_le_card_locallyBalancedWords hδ n ℓ) n
  · exact ⟨(1 : ℝ), Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ le_rfl⟩⟩

/-- For `Even ℓ`, `ℂ(≥ ℓ, δ) ≤ ℂ(ℓ, δ)`. -/
theorem stronglyLocallyBalancedCapacity_le_locallyBalancedCapacity {ℓ : ℕ} (hℓ : Even ℓ)
    (δ : ℕ) :
    stronglyLocallyBalancedCapacity ℓ δ ≤ locallyBalancedCapacity ℓ δ := by
  rw [stronglyLocallyBalancedCapacity_def, locallyBalancedCapacity_def]
  refine Filter.limsup_le_limsup ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hcard : (stronglyLocallyBalancedWords n ℓ δ).card ≤
        (locallyBalancedWords n ℓ δ).card :=
      Finset.card_le_card (stronglyLocallyBalancedWords_subset_locallyBalancedWords hℓ)
    have hpos : (0 : ℝ) < ((stronglyLocallyBalancedWords n ℓ δ).card : ℝ) := by
      exact_mod_cast one_le_card_stronglyLocallyBalancedWords n ℓ δ
    have hle : ((stronglyLocallyBalancedWords n ℓ δ).card : ℝ) ≤
        ((locallyBalancedWords n ℓ δ).card : ℝ) := by exact_mod_cast hcard
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) hpos hle)
      (Nat.cast_nonneg n)
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦
      logb_two_card_div_nonneg _ (one_le_card_stronglyLocallyBalancedWords n ℓ δ) n
  · refine ⟨(1 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    exact logb_two_card_div_le_one _ hn (card_locallyBalancedWords_le_two_pow n ℓ δ)

end NonVacuityAndCapacityBounds

section DigraphConstructions

/-- Induced subgraph `G_{ℓ, δ}` of the binary de Bruijn digraph of order `ℓ` on
`(ℓ, δ)`-locally balanced vertices. -/
def locallyBalancedDeBruijnDigraph (ℓ δ : ℕ) :
    Digraph { u : DeBruijnVertex (ZMod 2) ℓ //
      IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) } where
  Adj u v := DeBruijnAdj u.val v.val

/-- Adjacency in `locallyBalancedDeBruijnDigraph ℓ δ`. -/
@[simp, grind =]
lemma locallyBalancedDeBruijnDigraph_adj (ℓ δ : ℕ)
    (u v : { u : DeBruijnVertex (ZMod 2) ℓ //
      IsLocallyBalanced ℓ δ (DeBruijnVertex.equivTuple (ZMod 2) ℓ u) }) :
    (locallyBalancedDeBruijnDigraph ℓ δ).Adj u v ↔ DeBruijnAdj u.val v.val :=
  Iff.rfl

/-- Concatenation digraph `G_m` with vertex set `Fin m → ZMod 2` and a directed edge `u → v`
iff the concatenation `Fin.append u v` of length `2m` is `(ℓ, δ)`-locally balanced. -/
def concatLocallyBalancedDigraph (ℓ δ m : ℕ) : Digraph (Fin m → ZMod 2) where
  Adj u v := IsLocallyBalanced ℓ δ (Fin.append u v)

/-- Adjacency in `concatLocallyBalancedDigraph ℓ δ m`. -/
@[simp, grind =]
lemma concatLocallyBalancedDigraph_adj (ℓ δ m : ℕ) (u v : Fin m → ZMod 2) :
    (concatLocallyBalancedDigraph ℓ δ m).Adj u v ↔ IsLocallyBalanced ℓ δ (Fin.append u v) :=
  Iff.rfl

/-- Decidability of adjacency in `concatLocallyBalancedDigraph ℓ δ m`. -/
instance instDecidableRelConcatLocallyBalancedDigraphAdj (ℓ δ m : ℕ) :
    DecidableRel (concatLocallyBalancedDigraph ℓ δ m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (IsLocallyBalanced ℓ δ (Fin.append u v)))

/-- For `Even ℓ` and `0 < δ`, `alternatingWord m` has a self-loop in `G_m`. -/
theorem alternatingWord_adj_concatLocallyBalancedDigraph {ℓ δ : ℕ} (hℓ : Even ℓ)
    (hδ : 0 < δ) (m : ℕ) :
    (concatLocallyBalancedDigraph ℓ δ m).Adj (alternatingWord m) (alternatingWord m) := by
  rw [concatLocallyBalancedDigraph_adj]
  refine (isStronglyLocallyBalanced_of_rdsDiscrepancy_le (ℓ := ℓ) (δ := δ) ?_).isLocallyBalanced hℓ
  have hdis : rdsDiscrepancy (Fin.append (alternatingWord m) (alternatingWord m)) ≤ 2 := by
    refine rdsDiscrepancy_le_of_mem_Icc _ (a := -2) (b := 0) fun i ↦ ?_
    rw [rdsSeq_apply]
    by_cases him : i.val ≤ m
    · rw [rdsPrefixSum_append_left (alternatingWord m) (alternatingWord m) i.val him,
        rdsPrefixSum_alternatingWord m i.val him]
      split_ifs <;> omega
    · have him_ge : m ≤ i.val := by omega
      have hir : i.val - m ≤ m := by omega
      have hieq : i.val = m + (i.val - m) := by omega
      rw [hieq, rdsPrefixSum_append_right (alternatingWord m) (alternatingWord m) (i.val - m) hir,
        rdsPrefixSum_alternatingWord m m (le_refl m),
        rdsPrefixSum_alternatingWord m (i.val - m) hir]
      split_ifs <;> omega
  omega

/-- Concatenating a directed walk of `k ≥ 1` vertices in `G_m` (for `m + 1 ≥ ℓ`, where the final
vertex has at least one out-edge in `G_m`) yields an `(ℓ, δ)`-locally balanced word of length
`k * m`. -/
theorem isLocallyBalanced_concatWords_of_adj {ℓ δ m k : ℕ} (hm : ℓ ≤ m + 1) (hk : 1 ≤ k)
    (w : Fin k → (Fin m → ZMod 2))
    (hadj : ∀ (t : ℕ) (ht : t + 1 < k),
      (concatLocallyBalancedDigraph ℓ δ m).Adj (w ⟨t, by omega⟩) (w ⟨t + 1, ht⟩))
    (hlast : ∃ v, (concatLocallyBalancedDigraph ℓ δ m).Adj (w ⟨k - 1, by omega⟩) v) :
    IsLocallyBalanced ℓ δ (concatWords k w) := by
  by_cases hk1 : k = 1
  · subst hk1
    rcases hlast with ⟨v, hv⟩
    rw [concatLocallyBalancedDigraph_adj] at hv
    have hw0 : IsLocallyBalanced ℓ δ (w 0) := isLocallyBalanced_left_of_append hv
    intro i hi
    have hi' : i + ℓ ≤ 1 * m := hi
    have him : i + ℓ ≤ m := by omega
    have hslice : wordSlice (concatWords 1 w) i ℓ hi = wordSlice (w 0) i ℓ him := by
      have hblk := wordSlice_concatWords_block w 0
      simp only [Fin.val_zero] at hblk
      ext j
      have hj := congr_fun hblk ⟨i + j.val, by omega⟩
      simpa [wordSlice_apply] using hj
    rw [hslice]
    exact hw0 i him
  · have hk2 : 2 ≤ k := by omega
    intro i hi
    obtain ⟨t, ht, j, hj, hslice⟩ := exists_wordSlice_concatWords_eq_append hm hk2 w i hi
    have hadj_t := hadj t ht
    rw [concatLocallyBalancedDigraph_adj] at hadj_t
    have hbound := hadj_t j hj
    rwa [← hslice] at hbound

end DigraphConstructions

end Coding
