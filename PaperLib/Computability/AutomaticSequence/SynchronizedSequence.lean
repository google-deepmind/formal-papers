module

public import PaperLib.Computability.AutomaticSequence.Basic
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.IntervalCases
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# `k`-Synchronized Sequences

A sequence `a : ℕ → ℕ` is **`k`-synchronized** (`Computability.IsSynchronizedSeq k a`) if the
language of zero-padded base-`k` digit pairs `(n, a n)` of minimal common length
`max (Nat.digits k n).length (Nat.digits k (a n)).length` is recognized by a deterministic finite
automaton over `Fin k × Fin k`.

Sitting strictly between `k`-automatic sequences and `k`-regular sequences (for `2 ≤ k`),
`k`-synchronized sequences capture functions whose base-`k` graph is synchronous regular. This
module establishes:

1. **Zero-padded base-`k` digit words and paired input words**: `Computability.paddedDigits` (built
   on `TauCeti.paddedDigitsWord`) and `Computability.pairedDigits`, together with length,
   `Nat.ofDigits` evaluation, zero-input, and radix-decomposition (`k * m + r`) identities.
2. **Padding and reading-direction equivalences (`2 ≤ k`)**: equivalence of canonical minimal-length
   acceptance with arbitrary common-length zero-padded acceptance
   (`Computability.isSynchronizedSeq_iff_exists_dfa_padded`), all-word least-significant-digit-first
   acceptance (`Computability.isSynchronizedSeq_iff_exists_dfa_all_words`), and all-word
   most-significant-digit-first acceptance
   (`Computability.isSynchronizedSeq_iff_exists_dfa_reverse`).
3. **Transition-invariant verification**: `DFA.accepts_iff_of_lsd_invariant` and
   `Computability.IsSynchronizedSeq.of_lsd_invariant`, reducing synchronized DFA correctness to a
   step-compatible relational invariant `P : σ → ℕ → ℕ → Prop`.
4. **Automaticity embedding, closure properties, linear growth, and witnesses (`2 ≤ k`)**: every
   `k`-automatic sequence `ℕ → ℕ` is `k`-synchronized
   (`Computability.IsSynchronizedSeq.of_isAutomatic`), closure under pointwise sum
   (`Computability.IsSynchronizedSeq.add`), constant scaling
   (`Computability.IsSynchronizedSeq.const_mul`), constant addition
   (`Computability.IsSynchronizedSeq.add_const`), and input shifts
   (`Computability.IsSynchronizedSeq.comp_add`), the linear growth bound
   `∃ C, ∀ n, a n ≤ C * (n + 1)` (`Computability.IsSynchronizedSeq.exists_le_mul_add`), and
   separating witnesses (`n ↦ n`, `n ↦ 2 * n`, and `n ↦ k ^ n`).

## Main declarations

- `Computability.paddedDigits`, `Computability.paddedDigits_def`,
  `Computability.paddedDigits_eq_paddedDigitsWord`, `Computability.length_paddedDigits_of_le`,
  `Computability.ofDigits_paddedDigits`, `Computability.paddedDigits_zero`,
  `Computability.paddedDigits_mul_add`.
- `Computability.pairedDigits`, `Computability.pairedDigits_def`,
  `Computability.length_pairedDigits_of_le`, `Computability.ofDigits_fst_pairedDigits`,
  `Computability.ofDigits_snd_pairedDigits`, `Computability.pairedDigits_mul_add`.
- `Computability.IsSynchronizedSeq`, `Computability.isSynchronizedSeq_def`,
  `Computability.isSynchronizedSeq_iff`, `Computability.IsSynchronizedSeq.of_all_words`,
  `Computability.isSynchronizedSeq_iff_exists_dfa_padded`,
  `Computability.isSynchronizedSeq_iff_exists_dfa_all_words`,
  `Computability.isSynchronizedSeq_iff_exists_dfa_reverse`.
- `DFA.accepts_iff_of_lsd_invariant`, `Computability.IsSynchronizedSeq.of_lsd_invariant`.
- `Computability.IsSynchronizedSeq.of_isAutomatic`, `Computability.isSynchronizedSeq_const`,
  `Computability.IsSynchronizedSeq.add`, `Computability.IsSynchronizedSeq.const_mul`,
  `Computability.IsSynchronizedSeq.add_const`, `Computability.IsSynchronizedSeq.comp_add_one`,
  `Computability.IsSynchronizedSeq.comp_add`, `Computability.IsSynchronizedSeq.exists_le_mul_add`.
- `Computability.isSynchronizedSeq_id`, `Computability.isSynchronizedSeq_two_mul`,
  `Computability.not_isSynchronizedSeq_pow`.

## References

* Jeffrey Shallit, *Cloitre's Self-Generating Sequence*, arXiv:2501.00784 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Computability

open TauCeti

/-! ### 1. Zero-padded base-`k` digit words and paired input words -/

section PaddedAndPairedDigits

/-- The base-`k` digit word of `n` (least significant digit first) over `Fin k`, padded on the
right with `0`s up to length `len` when `(Nat.digits k n).length ≤ len`. -/
def paddedDigits (k : ℕ) [NeZero k] (n len : ℕ) : List (Fin k) :=
  TauCeti.paddedDigitsWord k len n

/-- Definitional unfolding of `Computability.paddedDigits`. -/
theorem paddedDigits_def (k : ℕ) [NeZero k] (n len : ℕ) :
    paddedDigits k n len =
      let ds := (Nat.digits k n).map (Fin.ofNat k)
      ds ++ List.replicate (len - ds.length) 0 := by
  simp [paddedDigits, TauCeti.paddedDigitsWord_def, List.map_replicate]

/-- Bridge between `Computability.paddedDigits` and `TauCeti.paddedDigitsWord`. -/
theorem paddedDigits_eq_paddedDigitsWord (k : ℕ) [NeZero k] (n len : ℕ) :
    paddedDigits k n len = TauCeti.paddedDigitsWord k len n := (rfl)

/-- If `n` has at most `len` base-`k` digits, then `paddedDigits k n len` has length `len`. -/
@[simp, grind =]
theorem length_paddedDigits_of_le {k n len : ℕ} [NeZero k]
    (h : (Nat.digits k n).length ≤ len) :
    (paddedDigits k n len).length = len := by
  simp only [paddedDigits_def, List.length_append, List.length_map, List.length_replicate]
  omega

/-- For `2 ≤ k`, evaluating the digits of `paddedDigits k n len` least significant digit first in
base `k` recovers `n`. -/
theorem ofDigits_paddedDigits {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n len : ℕ) :
    Nat.ofDigits k ((paddedDigits k n len).map Fin.val) = n :=
  TauCeti.ofDigits_map_val_paddedDigitsWord hk len n

/-- The zero-padded base-`k` word of `0` of length `len` consists of `len` copies of `0`. -/
theorem paddedDigits_zero (k : ℕ) [NeZero k] (len : ℕ) :
    paddedDigits k 0 len = List.replicate len 0 := by
  simp [paddedDigits_def]

/-- For `2 ≤ k` and a digit `r < k`, prepending `r` in base `k` (`k * m + r`) prepends
`Fin.ofNat k r` to `paddedDigits k m len` whenever `(Nat.digits k (k * m + r)).length ≤ len + 1`. -/
theorem paddedDigits_mul_add {k m r len : ℕ} [NeZero k] (hk : 2 ≤ k) (hr : r < k)
    (hlen : (Nat.digits k (k * m + r)).length ≤ len + 1) :
    paddedDigits k (k * m + r) (len + 1) = Fin.ofNat k r :: paddedDigits k m len := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [mul_zero, zero_add]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [paddedDigits_zero, paddedDigits_zero]
      rfl
    · have hdig : Nat.digits k r = [r] := Nat.digits_of_lt k r hr0 hr
      simp [paddedDigits_def, hdig]
  · have hdig : Nat.digits k (k * m + r) = r :: Nat.digits k m := by
      rw [add_comm]
      exact Nat.digits_add k (by omega) r m hr (Or.inr hm)
    simp only [paddedDigits_def, hdig, List.map_cons, List.length_cons, List.cons_append]
    congr 3
    omega

/-- The paired base-`k` digit word of `(n, m)` of length `len`, obtained by zipping
`paddedDigits k n len` and `paddedDigits k m len`. -/
def pairedDigits (k : ℕ) [NeZero k] (n m len : ℕ) : List (Fin k × Fin k) :=
  (paddedDigits k n len).zip (paddedDigits k m len)

/-- Definitional unfolding of `Computability.pairedDigits`. -/
theorem pairedDigits_def (k : ℕ) [NeZero k] (n m len : ℕ) :
    pairedDigits k n m len = (paddedDigits k n len).zip (paddedDigits k m len) :=
  (rfl)

/-- If both `n` and `m` have at most `len` base-`k` digits, then `pairedDigits k n m len` has
length `len`. -/
@[simp, grind =]
theorem length_pairedDigits_of_le {k n m len : ℕ} [NeZero k]
    (hn : (Nat.digits k n).length ≤ len) (hm : (Nat.digits k m).length ≤ len) :
    (pairedDigits k n m len).length = len := by
  rw [pairedDigits_def, List.length_zip, length_paddedDigits_of_le hn,
    length_paddedDigits_of_le hm, min_self]

private lemma map_val_map_fst {k : ℕ} (w : List (Fin k × Fin k)) :
    (w.map Prod.fst).map Fin.val = w.map fun p ↦ (p.1 : ℕ) := by
  rw [List.map_map]
  rfl

private lemma map_val_map_snd {k : ℕ} (w : List (Fin k × Fin k)) :
    (w.map Prod.snd).map Fin.val = w.map fun p ↦ (p.2 : ℕ) := by
  rw [List.map_map]
  rfl

/-- For `2 ≤ k` and `max (Nat.digits k n).length (Nat.digits k m).length ≤ len`, the first track of
`pairedDigits k n m len` evaluates in base `k` to `n`. -/
theorem ofDigits_fst_pairedDigits {k n m len : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hlen : max (Nat.digits k n).length (Nat.digits k m).length ≤ len) :
    Nat.ofDigits k ((pairedDigits k n m len).map fun p ↦ (p.1 : ℕ)) = n := by
  have hn : (paddedDigits k n len).length = len :=
    length_paddedDigits_of_le ((le_max_left _ _).trans hlen)
  have hm : (paddedDigits k m len).length = len :=
    length_paddedDigits_of_le ((le_max_right _ _).trans hlen)
  rw [← map_val_map_fst, pairedDigits_def, List.map_fst_zip (by omega), ofDigits_paddedDigits hk]

/-- For `2 ≤ k` and `max (Nat.digits k n).length (Nat.digits k m).length ≤ len`, the second track
of `pairedDigits k n m len` evaluates in base `k` to `m`. -/
theorem ofDigits_snd_pairedDigits {k n m len : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hlen : max (Nat.digits k n).length (Nat.digits k m).length ≤ len) :
    Nat.ofDigits k ((pairedDigits k n m len).map fun p ↦ (p.2 : ℕ)) = m := by
  have hn : (paddedDigits k n len).length = len :=
    length_paddedDigits_of_le ((le_max_left _ _).trans hlen)
  have hm : (paddedDigits k m len).length = len :=
    length_paddedDigits_of_le ((le_max_right _ _).trans hlen)
  rw [← map_val_map_snd, pairedDigits_def, List.map_snd_zip (by omega), ofDigits_paddedDigits hk]

/-- For `2 ≤ k` and digits `r₁, r₂ < k`, prepending `(r₁, r₂)` in base `k` prepends
`(Fin.ofNat k r₁, Fin.ofNat k r₂)` to `pairedDigits k n m len` whenever both numbers have at most
`len + 1` digits. -/
theorem pairedDigits_mul_add {k n m r₁ r₂ len : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hr₁ : r₁ < k) (hr₂ : r₂ < k)
    (hlen : max (Nat.digits k (k * n + r₁)).length (Nat.digits k (k * m + r₂)).length ≤ len + 1) :
    pairedDigits k (k * n + r₁) (k * m + r₂) (len + 1) =
      (Fin.ofNat k r₁, Fin.ofNat k r₂) :: pairedDigits k n m len := by
  rw [pairedDigits_def,
    paddedDigits_mul_add hk hr₁ ((le_max_left _ _).trans hlen),
    paddedDigits_mul_add hk hr₂ ((le_max_right _ _).trans hlen),
    List.zip_cons_cons, ← pairedDigits_def]

end PaddedAndPairedDigits

section DigitWordHelpers

private lemma ofDigits_lt_pow_length {k : ℕ} (L : List ℕ) (hL : ∀ d ∈ L, d < k) :
    Nat.ofDigits k L < k ^ L.length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd : d < k := hL d List.mem_cons_self
    have hL' : Nat.ofDigits k L < k ^ L.length :=
      ih fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc d + k * Nat.ofDigits k L < k + k * Nat.ofDigits k L := Nat.add_lt_add_right hd _
      _ = k * (Nat.ofDigits k L + 1) := by ring
      _ ≤ k * k ^ L.length := Nat.mul_le_mul_left k hL'

private lemma length_digits_ofDigits_le {k : ℕ} (hk : 2 ≤ k) (L : List ℕ) (hL : ∀ d ∈ L, d < k) :
    (Nat.digits k (Nat.ofDigits k L)).length ≤ L.length :=
  (Nat.digits_length_le_iff (by omega) _).mpr (ofDigits_lt_pow_length L hL)

private lemma eq_digits_append_replicate_zero {k : ℕ} (hk : 2 ≤ k) (L : List ℕ)
    (hL : ∀ d ∈ L, d < k) :
    L = Nat.digits k (Nat.ofDigits k L) ++
      List.replicate (L.length - (Nat.digits k (Nat.ofDigits k L)).length) 0 := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd : d < k := hL d List.mem_cons_self
    have hL' : ∀ x ∈ L, x < k := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    have hlen : (Nat.digits k (Nat.ofDigits k L)).length ≤ L.length :=
      length_digits_ofDigits_le hk L hL'
    rw [Nat.ofDigits_cons, List.length_cons]
    by_cases h0 : d = 0 ∧ Nat.ofDigits k L = 0
    · obtain ⟨rfl, hL0⟩ := h0
      have hL_rep : L = List.replicate L.length 0 := by
        have h1 := ih hL'
        rw [hL0, Nat.digits_zero, List.length_nil, Nat.sub_zero, List.nil_append] at h1
        exact h1
      rw [hL0, mul_zero, add_zero, Nat.digits_zero, List.length_nil, Nat.sub_zero,
        List.nil_append]
      conv_lhs => rw [hL_rep]
      rw [List.replicate_succ]
    · have hne : d ≠ 0 ∨ Nat.ofDigits k L ≠ 0 := by tauto
      rw [Nat.digits_add k (by omega) d (Nat.ofDigits k L) hd hne]
      simp only [List.length_cons, Nat.reduceSubDiff, List.cons_append]
      exact congrArg (d :: ·) (ih hL')

private lemma paddedDigits_add_right {k : ℕ} [NeZero k] (n L t : ℕ)
    (h : (Nat.digits k n).length ≤ L) :
    paddedDigits k n (L + t) = paddedDigits k n L ++ List.replicate t 0 := by
  simp only [paddedDigits_def, List.length_map, List.append_assoc, ← List.replicate_add]
  congr 3
  omega

private lemma pairedDigits_add_right {k : ℕ} [NeZero k] (n m L t : ℕ)
    (hn : (Nat.digits k n).length ≤ L) (hm : (Nat.digits k m).length ≤ L) :
    pairedDigits k n m (L + t) = pairedDigits k n m L ++ List.replicate t (0, 0) := by
  rw [pairedDigits_def, paddedDigits_add_right n L t hn, paddedDigits_add_right m L t hm,
    List.zip_append (by rw [length_paddedDigits_of_le hn, length_paddedDigits_of_le hm]),
    List.zip_replicate, min_self, ← pairedDigits_def]

private lemma zip_map_fst_snd {α β : Type*} (w : List (α × β)) :
    (w.map Prod.fst).zip (w.map Prod.snd) = w := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [ih]

private lemma word_eq_pairedDigits_append_replicate_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (w : List (Fin k × Fin k)) :
    let n := Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ))
    let m := Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ))
    let L := max (Nat.digits k n).length (Nat.digits k m).length
    L ≤ w.length ∧ w = pairedDigits k n m L ++ List.replicate (w.length - L) (0, 0) := by
  intro n m L
  have hn_lt : ∀ d ∈ w.map (fun p ↦ (p.1 : ℕ)), d < k := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
    exact p.1.isLt
  have hm_lt : ∀ d ∈ w.map (fun p ↦ (p.2 : ℕ)), d < k := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
    exact p.2.isLt
  have hn_len : (Nat.digits k n).length ≤ w.length := by
    simpa [n] using length_digits_ofDigits_le hk (w.map fun p ↦ (p.1 : ℕ)) hn_lt
  have hm_len : (Nat.digits k m).length ≤ w.length := by
    simpa [m] using length_digits_ofDigits_le hk (w.map fun p ↦ (p.2 : ℕ)) hm_lt
  have hL : L ≤ w.length := max_le hn_len hm_len
  refine ⟨hL, ?_⟩
  have hfst_val : w.map (fun p ↦ (p.1 : ℕ)) =
      Nat.digits k n ++ List.replicate (w.length - (Nat.digits k n).length) 0 := by
    simpa [n] using eq_digits_append_replicate_zero hk (w.map fun p ↦ (p.1 : ℕ)) hn_lt
  have hsnd_val : w.map (fun p ↦ (p.2 : ℕ)) =
      Nat.digits k m ++ List.replicate (w.length - (Nat.digits k m).length) 0 := by
    simpa [m] using eq_digits_append_replicate_zero hk (w.map fun p ↦ (p.2 : ℕ)) hm_lt
  have hfst : w.map Prod.fst = paddedDigits k n w.length := by
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [paddedDigits_def, List.map_append, List.map_replicate, Fin.val_zero,
      Nat.map_val_map_ofNat_digits hk, List.length_map, map_val_map_fst]
    exact hfst_val
  have hsnd : w.map Prod.snd = paddedDigits k m w.length := by
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [paddedDigits_def, List.map_append, List.map_replicate, Fin.val_zero,
      Nat.map_val_map_ofNat_digits hk, List.length_map, map_val_map_snd]
    exact hsnd_val
  have hw : w = pairedDigits k n m w.length := by
    rw [pairedDigits_def, ← hfst, ← hsnd, zip_map_fst_snd]
  conv_lhs => rw [hw]
  rw [← pairedDigits_add_right n m L (w.length - L) (le_max_left _ _) (le_max_right _ _),
    Nat.add_sub_of_le hL]

private lemma getLast_paddedDigits_of_length_eq {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : n ≠ 0) (h : (paddedDigits k n (Nat.digits k n).length).map Fin.val ≠ []) :
    ((paddedDigits k n (Nat.digits k n).length).map Fin.val).getLast h ≠ 0 := by
  have hmap : (paddedDigits k n (Nat.digits k n).length).map Fin.val = Nat.digits k n := by
    simp [paddedDigits_def, Nat.map_val_map_ofNat_digits hk]
  have hd : Nat.digits k n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : ((paddedDigits k n (Nat.digits k n).length).map Fin.val).getLast h =
      (Nat.digits k n).getLast hd := by
    congr 1
  rw [hlast]
  exact Nat.getLast_digit_ne_zero k hn

private lemma getLast_pairedDigits_max_ne_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n m : ℕ)
    (hw : pairedDigits k n m (max (Nat.digits k n).length (Nat.digits k m).length) ≠ []) :
    (pairedDigits k n m (max (Nat.digits k n).length (Nat.digits k m).length)).getLast hw ≠
      (0, 0) := by
  generalize hL_eq : max (Nat.digits k n).length (Nat.digits k m).length = L at hw ⊢
  have hn_le : (Nat.digits k n).length ≤ L := hL_eq ▸ le_max_left _ _
  have hm_le : (Nat.digits k m).length ≤ L := hL_eq ▸ le_max_right _ _
  have hlen : (pairedDigits k n m L).length = L := length_pairedDigits_of_le hn_le hm_le
  have hLpos : 0 < L := by
    rw [← hlen]
    exact List.length_pos_of_ne_nil hw
  have hn_len : (paddedDigits k n L).length = L := length_paddedDigits_of_le hn_le
  have hm_len : (paddedDigits k m L).length = L := length_paddedDigits_of_le hm_le
  intro hzero
  rcases max_choice (Nat.digits k n).length (Nat.digits k m).length with hL | hL
  · have hL' : L = (Nat.digits k n).length := hL_eq.symm.trans hL
    have hn0 : n ≠ 0 := by
      intro rfl
      simp at hL'
      omega
    have hfst_eq : (pairedDigits k n m L).map Prod.fst = paddedDigits k n L :=
      List.map_fst_zip (by omega)
    have hne1 : paddedDigits k n L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne_map : (pairedDigits k n m L).map Prod.fst ≠ [] := by simp [hw]
    have hne2 : (paddedDigits k n L).map Fin.val ≠ [] := by simp [hne1]
    have hlast1 : (paddedDigits k n L).getLast hne1 = 0 := by
      have h1 : ((pairedDigits k n m L).map Prod.fst).getLast hne_map =
          ((pairedDigits k n m L).getLast hw).1 := List.getLast_map hne_map
      rw [hzero] at h1
      exact (List.getLast_congr hne1 hne_map hfst_eq.symm).trans h1
    have hlast2 : ((paddedDigits k n L).map Fin.val).getLast hne2 = 0 := by
      rw [List.getLast_map hne2, hlast1, Fin.val_zero]
    subst hL'
    exact getLast_paddedDigits_of_length_eq hk hn0 hne2 hlast2
  · have hL' : L = (Nat.digits k m).length := hL_eq.symm.trans hL
    have hm0 : m ≠ 0 := by
      intro rfl
      simp at hL'
      omega
    have hsnd_eq : (pairedDigits k n m L).map Prod.snd = paddedDigits k m L :=
      List.map_snd_zip (by omega)
    have hne1 : paddedDigits k m L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne_map : (pairedDigits k n m L).map Prod.snd ≠ [] := by simp [hw]
    have hne2 : (paddedDigits k m L).map Fin.val ≠ [] := by simp [hne1]
    have hlast1 : (paddedDigits k m L).getLast hne1 = 0 := by
      have h1 : ((pairedDigits k n m L).map Prod.snd).getLast hne_map =
          ((pairedDigits k n m L).getLast hw).2 := List.getLast_map hne_map
      rw [hzero] at h1
      exact (List.getLast_congr hne1 hne_map hsnd_eq.symm).trans h1
    have hlast2 : ((paddedDigits k m L).map Fin.val).getLast hne2 = 0 := by
      rw [List.getLast_map hne2, hlast1, Fin.val_zero]
    subst hL'
    exact getLast_paddedDigits_of_length_eq hk hm0 hne2 hlast2

end DigitWordHelpers

/-! ### 2. `k`-Synchronized sequences and reading/padding equivalences -/

section SynchronizedDefinition

/-- A sequence `a : ℕ → ℕ` is **`k`-synchronized** if some finite-state `DFA` over
`Fin k × Fin k` accepts the minimal common-length zero-padded base-`k` digit word
`pairedDigits k n m (max (Nat.digits k n).length (Nat.digits k m).length)` if and only if
`m = a n`. -/
def IsSynchronizedSeq (k : ℕ) [NeZero k] (a : ℕ → ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin k × Fin k) σ),
    ∀ n m : ℕ,
      pairedDigits k n m (max (Nat.digits k n).length (Nat.digits k m).length) ∈ M.accepts ↔
        m = a n

/-- Definitional unfolding of `Computability.IsSynchronizedSeq`. -/
theorem isSynchronizedSeq_def (k : ℕ) [NeZero k] (a : ℕ → ℕ) :
    IsSynchronizedSeq k a =
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin k × Fin k) σ),
        ∀ n m : ℕ,
          pairedDigits k n m (max (Nat.digits k n).length (Nat.digits k m).length) ∈ M.accepts ↔
            m = a n :=
  (rfl)

/-- Characterization of `Computability.IsSynchronizedSeq`. -/
@[simp, grind =]
theorem isSynchronizedSeq_iff {k : ℕ} [NeZero k] {a : ℕ → ℕ} :
    IsSynchronizedSeq k a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin k × Fin k) σ),
        ∀ n m : ℕ,
          pairedDigits k n m (max (Nat.digits k n).length (Nat.digits k m).length) ∈ M.accepts ↔
            m = a n :=
  Iff.rfl

/-- For `2 ≤ k`, any finite-state `DFA` over `Fin k × Fin k` that accepts a word `w` if and only if
its second track evaluates to `a` of its first track witnesses `IsSynchronizedSeq k a`. -/
theorem IsSynchronizedSeq.of_all_words {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    {σ : Type*} [Finite σ] (M : DFA (Fin k × Fin k) σ)
    (hM : ∀ w : List (Fin k × Fin k),
      w ∈ M.accepts ↔
        Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) =
          a (Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)))) :
    IsSynchronizedSeq k a := by
  obtain ⟨N, ⟨g⟩⟩ := Finite.exists_equiv_fin σ
  refine isSynchronizedSeq_iff.mpr ⟨Fin N, inferInstance, M.reindex g, fun n m ↦ ?_⟩
  rw [DFA.accepts_reindex, hM, ofDigits_fst_pairedDigits hk le_rfl,
    ofDigits_snd_pairedDigits hk le_rfl]

private theorem exists_dfa_accepts_reverse {α σ : Type*} [Finite σ] (M : DFA α σ) :
    ∃ (N : ℕ) (M' : DFA α (Fin N)), ∀ w : List α, w ∈ M'.accepts ↔ w.reverse ∈ M.accepts := by
  classical
  let D : DFAO α σ Bool :=
    { step := M.step
      start := M.start
      output := fun s ↦ decide (s ∈ M.accept) }
  have heval : ∀ (s : σ) (v : List α), D.evalFrom s v = M.evalFrom s v := by
    intro s v
    induction v generalizing s with
    | nil => simp
    | cons a v ih => simp [ih, D]
  have : Fintype σ := Fintype.ofFinite σ
  have : Fintype (Set.range D.output) := Fintype.ofFinite (Set.range D.output)
  obtain ⟨N, ⟨g⟩⟩ := Finite.exists_equiv_fin (σ → Set.range D.output)
  refine ⟨N, (D.reverse.toDFA {true}).reindex g, fun w ↦ ?_⟩
  rw [DFA.accepts_reindex, DFAO.mem_accepts_toDFA, Set.mem_singleton_iff,
    DFAO.output_eval_reverse]
  simp only [D, DFAO.eval_eq_evalFrom, heval, decide_eq_true_eq, DFA.mem_accepts, DFA.eval]

/-- **Most-significant-first all-word characterization of `k`-synchronized sequences.** For
`2 ≤ k`, `a : ℕ → ℕ` is `k`-synchronized if and only if some finite-state `DFA` over
`Fin k × Fin k` accepts `w` precisely when `w` read most significant digit first encodes
`(n, a n)` (with arbitrary leading `(0, 0)` padding). -/
theorem isSynchronizedSeq_iff_exists_dfa_reverse {k : ℕ} [NeZero k] (hk : 2 ≤ k) (a : ℕ → ℕ) :
    IsSynchronizedSeq k a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin k × Fin k) σ),
        ∀ w : List (Fin k × Fin k),
          w ∈ M.accepts ↔
            Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)).reverse =
              a (Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)).reverse) := by
  constructor
  · intro ha
    obtain ⟨σ, _, M₀, hM₀⟩ := isSynchronizedSeq_iff.mp ha
    obtain ⟨N₀, M_rev, hM_rev⟩ := exists_dfa_accepts_reverse M₀
    let M_msd : DFA (Fin k × Fin k) (Option (Fin N₀)) :=
      { step := fun s c ↦
          match s with
          | none => if c = (0, 0) then none else some (M_rev.step M_rev.start c)
          | some q => some (M_rev.step q c)
        start := none
        accept :=
          {s | match s with | none => M_rev.start ∈ M_rev.accept | some q => q ∈ M_rev.accept} }
    have heval_rep : ∀ t : ℕ, M_msd.eval (List.replicate t (0, 0)) = none := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [List.replicate_succ', DFA.eval_append_singleton, ih]
        simp [M_msd]
    have heval_some : ∀ (q : Fin N₀) (v : List (Fin k × Fin k)),
        M_msd.evalFrom (some q) v = some (M_rev.evalFrom q v) := by
      intro q v
      induction v generalizing q with
      | nil => rfl
      | cons c v ih => exact ih (M_rev.step q c)
    refine ⟨Option (Fin N₀), inferInstance, M_msd, fun u ↦ ?_⟩
    set w := u.reverse
    set n := Nat.ofDigits k (u.map fun p ↦ (p.1 : ℕ)).reverse
    set m := Nat.ofDigits k (u.map fun p ↦ (p.2 : ℕ)).reverse
    set L := max (Nat.digits k n).length (Nat.digits k m).length
    set w₀ := pairedDigits k n m L
    have hn_w : Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) = n := by
      simp [n, w, List.map_reverse]
    have hm_w : Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) = m := by
      simp [m, w, List.map_reverse]
    have hdecomp := word_eq_pairedDigits_append_replicate_zero hk w
    rw [hn_w, hm_w] at hdecomp
    have hu : u = List.replicate (w.length - L) (0, 0) ++ w₀.reverse := by
      have hrev := congrArg List.reverse hdecomp.2
      simpa [w, List.reverse_append, List.reverse_replicate] using hrev
    have hw₀_acc : w₀ ∈ M₀.accepts ↔ m = a n := hM₀ n m
    by_cases hw₀ : w₀ = []
    · have hu_rep : u = List.replicate (w.length - L) (0, 0) := by
        simpa [hw₀] using hu
      rw [hu_rep, DFA.mem_accepts, heval_rep]
      have hstart : (none ∈ M_msd.accept) ↔ ([] : List (Fin k × Fin k)) ∈ M₀.accepts := by
        simpa [M_msd, DFA.mem_accepts] using hM_rev []
      rw [hstart, ← hw₀]
      exact hw₀_acc
    · have hlast : w₀.getLast hw₀ ≠ (0, 0) := getLast_pairedDigits_max_ne_zero hk n m hw₀
      have hw₀_eq : w₀ = w₀.dropLast ++ [w₀.getLast hw₀] :=
        (List.dropLast_append_getLast hw₀).symm
      have hw₀_rev : w₀.reverse = w₀.getLast hw₀ :: w₀.dropLast.reverse := by
        conv_lhs => rw [hw₀_eq]
        simp
      rw [hu, hw₀_rev, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, ← DFA.eval,
        heval_rep, DFA.evalFrom_cons]
      have hstep : M_msd.step none (w₀.getLast hw₀) =
          some (M_rev.step M_rev.start (w₀.getLast hw₀)) := by
        simp [M_msd, hlast]
      rw [hstep, heval_some]
      have hmem : (some (M_rev.evalFrom (M_rev.step M_rev.start (w₀.getLast hw₀))
          w₀.dropLast.reverse) ∈ M_msd.accept) ↔
          (w₀.getLast hw₀ :: w₀.dropLast.reverse) ∈ M_rev.accepts := by
        rfl
      rw [hmem, ← hw₀_rev, hM_rev, List.reverse_reverse]
      exact hw₀_acc
  · rintro ⟨σ, _, M, hM⟩
    obtain ⟨N, M', hM'⟩ := exists_dfa_accepts_reverse M
    refine IsSynchronizedSeq.of_all_words hk M' fun w ↦ ?_
    rw [hM', hM]
    simp [List.map_reverse]

/-- **Least-significant-digit-first all-word characterization of `k`-synchronized sequences.**
For `2 ≤ k`, `a : ℕ → ℕ` is `k`-synchronized if and only if some finite-state `DFA` over
`Fin k × Fin k` accepts `w` precisely when `w` read least significant digit first encodes
`(n, a n)` (with arbitrary trailing `(0, 0)` padding). -/
theorem isSynchronizedSeq_iff_exists_dfa_all_words {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (a : ℕ → ℕ) :
    IsSynchronizedSeq k a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin k × Fin k) σ),
        ∀ w : List (Fin k × Fin k),
          w ∈ M.accepts ↔
            Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) =
              a (Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ))) := by
  constructor
  · intro ha
    obtain ⟨σ, _, M_rev, hM_rev⟩ := (isSynchronizedSeq_iff_exists_dfa_reverse hk a).mp ha
    obtain ⟨N, M, hM⟩ := exists_dfa_accepts_reverse M_rev
    refine ⟨Fin N, inferInstance, M, fun w ↦ ?_⟩
    rw [hM, hM_rev]
    simp [List.map_reverse]
  · rintro ⟨σ, _, M, hM⟩
    exact IsSynchronizedSeq.of_all_words hk M hM

/-- **Arbitrary zero-padded common-length characterization of `k`-synchronized sequences.**
For `2 ≤ k`, `a : ℕ → ℕ` is `k`-synchronized if and only if some finite-state `DFA` over
`Fin k × Fin k` accepts `pairedDigits k n m len` if and only if `m = a n` for every common
padding length `len ≥ max (Nat.digits k n).length (Nat.digits k m).length`. -/
theorem isSynchronizedSeq_iff_exists_dfa_padded {k : ℕ} [NeZero k] (hk : 2 ≤ k) (a : ℕ → ℕ) :
    IsSynchronizedSeq k a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin k × Fin k) σ),
        ∀ n m len : ℕ,
          max (Nat.digits k n).length (Nat.digits k m).length ≤ len →
            (pairedDigits k n m len ∈ M.accepts ↔ m = a n) := by
  constructor
  · intro ha
    obtain ⟨σ, _, M, hM⟩ := (isSynchronizedSeq_iff_exists_dfa_all_words hk a).mp ha
    refine ⟨σ, inferInstance, M, fun n m len hlen ↦ ?_⟩
    rw [hM, ofDigits_fst_pairedDigits hk hlen, ofDigits_snd_pairedDigits hk hlen]
  · rintro ⟨σ, _, M, hM⟩
    exact isSynchronizedSeq_iff.mpr ⟨σ, inferInstance, M, fun n m ↦ hM n m _ le_rfl⟩

end SynchronizedDefinition

end Computability

/-! ### 3. General transition-invariant verification for synchronized DFAs -/

namespace DFA

/-- **Transition-invariant verification for paired LSD-first DFAs.** If a relation
`P : σ → ℕ → ℕ → Prop` agrees with acceptance at `(0, 0)` and satisfies
`P s (k * x + d.1) (k * y + d.2) ↔ P (M.step s d) x y` for every transition step `d`, then
`M.evalFrom s w ∈ M.accept` if and only if `P s` holds of the base-`k` values of the two tracks
of `w`. -/
theorem accepts_iff_of_lsd_invariant {k : ℕ} {σ : Type*} (M : DFA (Fin k × Fin k) σ)
    (P : σ → ℕ → ℕ → Prop)
    (hacc : ∀ s, s ∈ M.accept ↔ P s 0 0)
    (hstep : ∀ s x y (d : Fin k × Fin k),
      P s (k * x + (d.1 : ℕ)) (k * y + (d.2 : ℕ)) ↔ P (M.step s d) x y)
    (s : σ) (w : List (Fin k × Fin k)) :
    M.evalFrom s w ∈ M.accept ↔
      P s (Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)))
        (Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ))) := by
  induction w generalizing s with
  | nil => simpa using hacc s
  | cons d w ih =>
    rw [DFA.evalFrom_cons, ih (M.step s d), ← hstep s _ _ d]
    simp only [List.map_cons, Nat.ofDigits_cons, add_comm]

end DFA

namespace Computability

open TauCeti

/-- Sufficient invariant criterion for `IsSynchronizedSeq`: if a finite-state `DFA` `M` over
`Fin k × Fin k` (`2 ≤ k`) admits a transition invariant `P : σ → ℕ → ℕ → Prop` whose start-state
predicate is `P M.start x y ↔ y = a x`, then `a` is `k`-synchronized. -/
theorem IsSynchronizedSeq.of_lsd_invariant {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    {σ : Type*} [Finite σ] (M : DFA (Fin k × Fin k) σ) (P : σ → ℕ → ℕ → Prop)
    (hacc : ∀ s, s ∈ M.accept ↔ P s 0 0)
    (hstep : ∀ s x y (d : Fin k × Fin k),
      P s (k * x + (d.1 : ℕ)) (k * y + (d.2 : ℕ)) ↔ P (M.step s d) x y)
    (hstart : ∀ x y, P M.start x y ↔ y = a x) :
    IsSynchronizedSeq k a :=
  IsSynchronizedSeq.of_all_words hk M fun w ↦
    (M.accepts_iff_of_lsd_invariant P hacc hstep M.start w).trans (hstart _ _)

/-! ### 4. Automaticity embedding, closure properties, linear growth, and witnesses -/

section ClosureAndGrowth

/-- **Every `k`-automatic sequence is `k`-synchronized (`2 ≤ k`).** If `a : ℕ → ℕ` is
`k`-automatic, then `a` takes finitely many values bounded by some `B`, and running an all-word
MSD-first `DFAO` for `a` in parallel with a `B`-capped base-`k` accumulator on the second track
yields a synchronized `DFA`. -/
theorem IsSynchronizedSeq.of_isAutomatic {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : TauCeti.IsAutomatic k a) : IsSynchronizedSeq k a := by
  obtain ⟨σ₁, _, M₁', hM₁'⟩ :=
    (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := k - 1) hk
      (by omega)).mp ha
  let e : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
  let M₁ : DFAO (Fin k) σ₁ ℕ := M₁'.comap e
  have hM₁ : ∀ u : List (Fin k),
      M₁.output (M₁.eval u) = a (Nat.ofDigits k (u.map Fin.val).reverse) := by
    intro u
    rw [DFAO.comap_output, DFAO.eval_comap, hM₁']
    have hmap : (u.map e).map Fin.val = u.map Fin.val := by
      simp [e]
    rw [hmap]
  let B : ℕ := Finset.univ.sup M₁.output
  have hB : ∀ s : σ₁, M₁.output s ≤ B := fun s ↦ Finset.le_sup (Finset.mem_univ s)
  let M₂ : DFAO (Fin k) (Fin (B + 2)) (Fin (B + 2)) :=
    { step := fun q d ↦ ⟨min (k * q.val + d.val) (B + 1), by omega⟩
      start := 0
      output := id }
  have hM₂ : ∀ u : List (Fin k),
      (M₂.eval u).val = min (Nat.ofDigits k (u.map Fin.val).reverse) (B + 1) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [M₂]
    | append_singleton u d ih =>
      rw [DFAO.eval_append_singleton]
      simp only [M₂, ih, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
      set V := Nat.ofDigits k (u.map Fin.val).reverse
      rcases le_total V (B + 1) with hV | hV
      · rw [min_eq_left hV]
        ring_nf
      · rw [min_eq_right hV]
        have h1 : B + 1 ≤ k * (B + 1) + d.val := by nlinarith
        have h2 : B + 1 ≤ d.val + k * V := by nlinarith
        rw [min_eq_right h1, min_eq_right h2]
  let M : DFA (Fin k × Fin k) (σ₁ × Fin (B + 2)) :=
    { step := fun q p ↦ (M₁.step q.1 p.1, M₂.step q.2 p.2)
      start := (M₁.start, M₂.start)
      accept := {q | q.2.val = M₁.output q.1} }
  have hM_eval : ∀ u : List (Fin k × Fin k),
      M.eval u = (M₁.eval (u.map Prod.fst), M₂.eval (u.map Prod.snd)) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [M]
    | append_singleton u p ih =>
      simp only [DFA.eval_append_singleton, ih, List.map_append, List.map_singleton,
        DFAO.eval_append_singleton]
      rfl
  refine (isSynchronizedSeq_iff_exists_dfa_reverse hk a).mpr
    ⟨σ₁ × Fin (B + 2), inferInstance, M, fun u ↦ ?_⟩
  rw [DFA.mem_accepts, hM_eval]
  change (M₂.eval (u.map Prod.snd)).val = M₁.output (M₁.eval (u.map Prod.fst)) ↔ _
  rw [hM₂, hM₁]
  have hle : M₁.output (M₁.eval (u.map Prod.fst)) ≤ B := hB _
  have hfst : ((u.map Prod.fst).map Fin.val).reverse = (u.map fun p ↦ (p.1 : ℕ)).reverse := by
    rw [List.map_map]
    rfl
  have hsnd : ((u.map Prod.snd).map Fin.val).reverse = (u.map fun p ↦ (p.2 : ℕ)).reverse := by
    rw [List.map_map]
    rfl
  have hle' : a (Nat.ofDigits k (u.map fun p ↦ (p.1 : ℕ)).reverse) ≤ B := by
    rw [← map_val_map_fst, ← hM₁]
    exact hle
  rw [hfst, hsnd]
  set out := a (Nat.ofDigits k (u.map fun p ↦ (p.1 : ℕ)).reverse)
  set val₂ := Nat.ofDigits k (u.map fun p ↦ (p.2 : ℕ)).reverse
  change min val₂ (B + 1) = out ↔ val₂ = out
  rcases le_total val₂ (B + 1) with hY | hY
  · rw [min_eq_left hY]
  · rw [min_eq_right hY]
    omega

/-- Constant natural-number sequences are `k`-synchronized for every `2 ≤ k`. -/
theorem isSynchronizedSeq_const (k : ℕ) [NeZero k] (hk : 2 ≤ k) (c : ℕ) :
    IsSynchronizedSeq k fun _ ↦ c :=
  IsSynchronizedSeq.of_isAutomatic hk (TauCeti.isAutomatic_const c)

/-- **Pointwise addition closure for `k`-synchronized sequences (`2 ≤ k`).** If `a` and `b` are
`k`-synchronized, then `a + b` is `k`-synchronized, recognized by the powerset determinization of a
base-`k` carry-adder automaton with binary carry `c ∈ Fin 2`. -/
theorem IsSynchronizedSeq.add {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a b : ℕ → ℕ}
    (ha : IsSynchronizedSeq k a) (hb : IsSynchronizedSeq k b) :
    IsSynchronizedSeq k (a + b) := by
  obtain ⟨σ₁, _, M₁, hM₁⟩ := (isSynchronizedSeq_iff_exists_dfa_all_words hk a).mp ha
  obtain ⟨σ₂, _, M₂, hM₂⟩ := (isSynchronizedSeq_iff_exists_dfa_all_words hk b).mp hb
  let Q := σ₁ × σ₂ × Fin 2
  let addDFA : DFA (Fin k × Fin k) (Set Q) :=
    { step := fun S d ↦
        {q' | ∃ q ∈ S, ∃ e₁ e₂ : Fin k,
          q'.1 = M₁.step q.1 (d.1, e₁) ∧
          q'.2.1 = M₂.step q.2.1 (d.1, e₂) ∧
          (q.2.2 : ℕ) + e₁.val + e₂.val = d.2.val + k * (q'.2.2 : ℕ)}
      start := {(M₁.start, M₂.start, 0)}
      accept := {S | ∃ s₁ ∈ M₁.accept, ∃ s₂ ∈ M₂.accept, (s₁, s₂, 0) ∈ S} }
  have heval : ∀ (w : List (Fin k × Fin k)) (q : Q),
      q ∈ addDFA.eval w ↔
        ∃ u₁ u₂ : List (Fin k),
          u₁.length = w.length ∧ u₂.length = w.length ∧
          M₁.eval ((w.map Prod.fst).zip u₁) = q.1 ∧
          M₂.eval ((w.map Prod.fst).zip u₂) = q.2.1 ∧
          Nat.ofDigits k (u₁.map Fin.val) + Nat.ofDigits k (u₂.map Fin.val) =
            Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) + k ^ w.length * (q.2.2 : ℕ) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      rintro ⟨s₁, s₂, c⟩
      constructor
      · intro hq
        have hq' : (s₁, s₂, c) = (M₁.start, M₂.start, 0) := hq
        obtain ⟨rfl, h⟩ := Prod.ext_iff.mp hq'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        exact ⟨[], [], rfl, rfl, rfl, rfl, by simp⟩
      · rintro ⟨u₁, u₂, hu₁, hu₂, h1, h2, hsum⟩
        obtain rfl : u₁ = [] := List.length_eq_zero_iff.mp hu₁
        obtain rfl : u₂ = [] := List.length_eq_zero_iff.mp hu₂
        have hs₁ : s₁ = M₁.start := h1.symm
        have hs₂ : s₂ = M₂.start := h2.symm
        have hc : c = 0 := Fin.ext (by simpa using hsum.symm)
        subst hs₁ hs₂ hc
        exact Set.mem_singleton _
    | append_singleton w d ih =>
      rcases d with ⟨d₁, d₂⟩
      intro q'
      rw [DFA.eval_append_singleton]
      constructor
      · rintro ⟨q, hq, e₁, e₂, hq₁, hq₂, hcarry⟩
        obtain ⟨u₁, u₂, hu₁, hu₂, h1, h2, hsum⟩ := (ih q).mp hq
        refine ⟨u₁ ++ [e₁], u₂ ++ [e₂], by simp [hu₁], by simp [hu₂], ?_, ?_, ?_⟩
        · rw [List.map_append, List.map_singleton,
            List.zip_append (by rw [List.length_map, hu₁])]
          change M₁.eval ((w.map Prod.fst).zip u₁ ++ [(d₁, e₁)]) = q'.1
          rw [DFA.eval_append_singleton, h1, ← hq₁]
        · rw [List.map_append, List.map_singleton,
            List.zip_append (by rw [List.length_map, hu₂])]
          change M₂.eval ((w.map Prod.fst).zip u₂ ++ [(d₁, e₂)]) = q'.2.1
          rw [DFA.eval_append_singleton, h2, ← hq₂]
        · simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
            Nat.ofDigits_singleton, List.length_map, hu₁, hu₂, List.length_append,
            List.length_singleton]
          calc Nat.ofDigits k (u₁.map Fin.val) + k ^ w.length * e₁.val +
                (Nat.ofDigits k (u₂.map Fin.val) + k ^ w.length * e₂.val)
              = (Nat.ofDigits k (u₁.map Fin.val) + Nat.ofDigits k (u₂.map Fin.val)) +
                  k ^ w.length * (e₁.val + e₂.val) := by ring
            _ = (Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) + k ^ w.length * (q.2.2 : ℕ)) +
                  k ^ w.length * (e₁.val + e₂.val) := by rw [hsum]
            _ = Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) +
                  k ^ w.length * ((q.2.2 : ℕ) + e₁.val + e₂.val) := by ring
            _ = Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) +
                  k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ)) := by rw [hcarry]
            _ = Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) + k ^ w.length * d₂.val +
                  k ^ (w.length + 1) * (q'.2.2 : ℕ) := by rw [pow_succ]; ring
      · rintro ⟨u₁', u₂', hu₁', hu₂', h1', h2', hsum'⟩
        have hu₁_ne : u₁' ≠ [] := List.ne_nil_of_length_pos (by simp [hu₁'])
        have hu₂_ne : u₂' ≠ [] := List.ne_nil_of_length_pos (by simp [hu₂'])
        set u₁ := u₁'.dropLast
        set e₁ := u₁'.getLast hu₁_ne
        set u₂ := u₂'.dropLast
        set e₂ := u₂'.getLast hu₂_ne
        have hu₁'_eq : u₁' = u₁ ++ [e₁] := (List.dropLast_append_getLast hu₁_ne).symm
        have hu₂'_eq : u₂' = u₂ ++ [e₂] := (List.dropLast_append_getLast hu₂_ne).symm
        have hu₁ : u₁.length = w.length := by
          simp [u₁, hu₁']
        have hu₂ : u₂.length = w.length := by
          simp [u₂, hu₂']
        rw [hu₁'_eq] at h1' hsum'
        rw [hu₂'_eq] at h2' hsum'
        rw [List.map_append, List.map_singleton,
          List.zip_append (by rw [List.length_map, hu₁])] at h1'
        change M₁.eval ((w.map Prod.fst).zip u₁ ++ [(d₁, e₁)]) = q'.1 at h1'
        rw [DFA.eval_append_singleton] at h1'
        rw [List.map_append, List.map_singleton,
          List.zip_append (by rw [List.length_map, hu₂])] at h2'
        change M₂.eval ((w.map Prod.fst).zip u₂ ++ [(d₁, e₂)]) = q'.2.1 at h2'
        rw [DFA.eval_append_singleton] at h2'
        simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
          Nat.ofDigits_singleton, List.length_map, hu₁, hu₂, List.length_append,
          List.length_singleton] at hsum'
        set Z₁ := Nat.ofDigits k (u₁.map Fin.val)
        set Z₂ := Nat.ofDigits k (u₂.map Fin.val)
        set Y := Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ))
        have hZ₁ : Z₁ < k ^ w.length := by
          simpa [Z₁, hu₁] using ofDigits_lt_pow_length (u₁.map Fin.val) (by simp)
        have hZ₂ : Z₂ < k ^ w.length := by
          simpa [Z₂, hu₂] using ofDigits_lt_pow_length (u₂.map Fin.val) (by simp)
        have hY_lt : ∀ d ∈ w.map (fun p ↦ (p.2 : ℕ)), d < k := by
          intro d hd
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
          exact p.2.isLt
        have hY : Y < k ^ w.length := by
          simpa [Y] using ofDigits_lt_pow_length (w.map fun p ↦ (p.2 : ℕ)) hY_lt
        have hkpow : 0 < k ^ w.length := by positivity
        have hc_lt : (Z₁ + Z₂) / k ^ w.length < 2 := by
          rw [Nat.div_lt_iff_lt_mul hkpow]
          omega
        let c : Fin 2 := ⟨(Z₁ + Z₂) / k ^ w.length, hc_lt⟩
        have hdm : k ^ w.length * (c : ℕ) + (Z₁ + Z₂) % k ^ w.length = Z₁ + Z₂ :=
          Nat.div_add_mod (Z₁ + Z₂) (k ^ w.length)
        rw [pow_succ] at hsum'
        have hA : (Z₁ + Z₂) % k ^ w.length + k ^ w.length * ((c : ℕ) + e₁.val + e₂.val) =
            Y + k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ)) := by
          calc (Z₁ + Z₂) % k ^ w.length + k ^ w.length * ((c : ℕ) + e₁.val + e₂.val)
              = (k ^ w.length * (c : ℕ) + (Z₁ + Z₂) % k ^ w.length) +
                  k ^ w.length * (e₁.val + e₂.val) := by ring
            _ = Z₁ + Z₂ + k ^ w.length * (e₁.val + e₂.val) := by rw [hdm]
            _ = Z₁ + k ^ w.length * e₁.val + (Z₂ + k ^ w.length * e₂.val) := by ring
            _ = Y + k ^ w.length * d₂.val + k ^ w.length * k * (q'.2.2 : ℕ) := hsum'
            _ = Y + k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ)) := by ring
        have hdm1 : (Y + k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ))) / k ^ w.length =
            d₂.val + k * (q'.2.2 : ℕ) ∧
            (Y + k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ))) % k ^ w.length = Y :=
          (Nat.div_mod_unique hkpow).mpr ⟨by ring, hY⟩
        have hdm2 : (Y + k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ))) / k ^ w.length =
            (c : ℕ) + e₁.val + e₂.val ∧
            (Y + k ^ w.length * (d₂.val + k * (q'.2.2 : ℕ))) % k ^ w.length =
              (Z₁ + Z₂) % k ^ w.length :=
          (Nat.div_mod_unique hkpow).mpr ⟨hA, Nat.mod_lt _ hkpow⟩
        have hcarry : (c : ℕ) + e₁.val + e₂.val = d₂.val + k * (q'.2.2 : ℕ) :=
          hdm2.1.symm.trans hdm1.1
        have hsum : Z₁ + Z₂ = Y + k ^ w.length * (c : ℕ) := by
          have hrem : (Z₁ + Z₂) % k ^ w.length = Y := hdm2.2.symm.trans hdm1.2
          omega
        have hq_mem : (M₁.eval ((w.map Prod.fst).zip u₁),
            M₂.eval ((w.map Prod.fst).zip u₂), c) ∈ addDFA.eval w :=
          (ih (M₁.eval ((w.map Prod.fst).zip u₁),
            M₂.eval ((w.map Prod.fst).zip u₂), c)).mpr
            ⟨u₁, u₂, hu₁, hu₂, rfl, rfl, hsum⟩
        exact ⟨_, hq_mem, e₁, e₂, h1'.symm, h2'.symm, hcarry⟩
  classical
  have : Finite (Set Q) :=
    Finite.of_injective (fun S : Set Q ↦ fun q : Q ↦ decide (q ∈ S))
      (fun S₁ S₂ h ↦ Set.ext fun q ↦ by simpa using congr_fun h q)
  refine IsSynchronizedSeq.of_all_words hk addDFA fun w ↦ ?_
  rw [DFA.mem_accepts]
  change (∃ s₁ ∈ M₁.accept, ∃ s₂ ∈ M₂.accept, (s₁, s₂, 0) ∈ addDFA.eval w) ↔ _
  simp_rw [heval w]
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, u₁, u₂, hu₁, hu₂, h1, h2, hsum⟩
    have hw₁ : (w.map Prod.fst).zip u₁ ∈ M₁.accepts := by
      rw [DFA.mem_accepts, h1]
      exact hs₁
    have hw₂ : (w.map Prod.fst).zip u₂ ∈ M₂.accepts := by
      rw [DFA.mem_accepts, h2]
      exact hs₂
    have hfst₁ : (((w.map Prod.fst).zip u₁).map fun p ↦ (p.1 : ℕ)) =
        w.map fun p ↦ (p.1 : ℕ) := by
      rw [← map_val_map_fst, List.map_fst_zip (by rw [List.length_map, hu₁]), map_val_map_fst]
    have hsnd₁ : (((w.map Prod.fst).zip u₁).map fun p ↦ (p.2 : ℕ)) = u₁.map Fin.val := by
      rw [← map_val_map_snd, List.map_snd_zip (by rw [List.length_map, hu₁])]
    have hfst₂ : (((w.map Prod.fst).zip u₂).map fun p ↦ (p.1 : ℕ)) =
        w.map fun p ↦ (p.1 : ℕ) := by
      rw [← map_val_map_fst, List.map_fst_zip (by rw [List.length_map, hu₂]), map_val_map_fst]
    have hsnd₂ : (((w.map Prod.fst).zip u₂).map fun p ↦ (p.2 : ℕ)) = u₂.map Fin.val := by
      rw [← map_val_map_snd, List.map_snd_zip (by rw [List.length_map, hu₂])]
    rw [hM₁, hfst₁, hsnd₁] at hw₁
    rw [hM₂, hfst₂, hsnd₂] at hw₂
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, mul_zero, add_zero] at hsum
    rw [← hsum, hw₁, hw₂]
    rfl
  · intro hy
    set x := Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ))
    have hY_lt : ∀ d ∈ w.map (fun p ↦ (p.2 : ℕ)), d < k := by
      intro d hd
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
      exact p.2.isLt
    have hy_lt : Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) < k ^ w.length := by
      simpa using ofDigits_lt_pow_length (w.map fun p ↦ (p.2 : ℕ)) hY_lt
    have hy' : a x + b x = Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) := hy.symm
    have ha_len : (Nat.digits k (a x)).length ≤ w.length :=
      (Nat.digits_length_le_iff (by omega) _).mpr (by omega)
    have hb_len : (Nat.digits k (b x)).length ≤ w.length :=
      (Nat.digits_length_le_iff (by omega) _).mpr (by omega)
    set u₁ := paddedDigits k (a x) w.length
    set u₂ := paddedDigits k (b x) w.length
    have hu₁ : u₁.length = w.length := length_paddedDigits_of_le ha_len
    have hu₂ : u₂.length = w.length := length_paddedDigits_of_le hb_len
    have hfst₁ : (((w.map Prod.fst).zip u₁).map fun p ↦ (p.1 : ℕ)) =
        w.map fun p ↦ (p.1 : ℕ) := by
      rw [← map_val_map_fst, List.map_fst_zip (by rw [List.length_map, hu₁]), map_val_map_fst]
    have hsnd₁ : (((w.map Prod.fst).zip u₁).map fun p ↦ (p.2 : ℕ)) = u₁.map Fin.val := by
      rw [← map_val_map_snd, List.map_snd_zip (by rw [List.length_map, hu₁])]
    have hfst₂ : (((w.map Prod.fst).zip u₂).map fun p ↦ (p.1 : ℕ)) =
        w.map fun p ↦ (p.1 : ℕ) := by
      rw [← map_val_map_fst, List.map_fst_zip (by rw [List.length_map, hu₂]), map_val_map_fst]
    have hsnd₂ : (((w.map Prod.fst).zip u₂).map fun p ↦ (p.2 : ℕ)) = u₂.map Fin.val := by
      rw [← map_val_map_snd, List.map_snd_zip (by rw [List.length_map, hu₂])]
    have hw₁ : (w.map Prod.fst).zip u₁ ∈ M₁.accepts := by
      rw [hM₁, hfst₁, hsnd₁, ofDigits_paddedDigits hk]
    have hw₂ : (w.map Prod.fst).zip u₂ ∈ M₂.accepts := by
      rw [hM₂, hfst₂, hsnd₂, ofDigits_paddedDigits hk]
    refine ⟨_, hw₁, _, hw₂, u₁, u₂, hu₁, hu₂, rfl, rfl, ?_⟩
    rw [ofDigits_paddedDigits hk, ofDigits_paddedDigits hk, hy']
    simp

/-- Scaling a `k`-synchronized sequence by a natural constant `c` preserves `k`-synchronization
for `2 ≤ k`. -/
theorem IsSynchronizedSeq.const_mul {k : ℕ} [NeZero k] (hk : 2 ≤ k) (c : ℕ) {a : ℕ → ℕ}
    (ha : IsSynchronizedSeq k a) :
    IsSynchronizedSeq k fun n ↦ c * a n := by
  induction c with
  | zero => simpa using isSynchronizedSeq_const k hk 0
  | succ c ih =>
    have hfn : (fun n ↦ (c + 1) * a n) = (fun n ↦ c * a n) + a := by
      ext n
      simp [add_mul]
    rw [hfn]
    exact ih.add hk ha

/-- Adding a natural constant `c` to a `k`-synchronized sequence preserves `k`-synchronization for
`2 ≤ k`. -/
theorem IsSynchronizedSeq.add_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : IsSynchronizedSeq k a) (c : ℕ) :
    IsSynchronizedSeq k fun n ↦ a n + c :=
  ha.add hk (isSynchronizedSeq_const k hk c)

/-- Shifting the input of a `k`-synchronized sequence by `1` (`n ↦ a (n + 1)`) preserves
`k`-synchronization for `2 ≤ k`. -/
theorem IsSynchronizedSeq.comp_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : IsSynchronizedSeq k a) :
    IsSynchronizedSeq k fun n ↦ a (n + 1) := by
  obtain ⟨σ, _, M, hM⟩ := (isSynchronizedSeq_iff_exists_dfa_all_words hk a).mp ha
  let oneFin : Fin k := ⟨1, by omega⟩
  let shiftDFA : DFA (Fin k × Fin k) (σ × Fin 2) :=
    { step := fun q d ↦
        let sum := d.1.val + q.2.val
        let e₁ : Fin k := ⟨sum % k, Nat.mod_lt sum (by omega)⟩
        let c' : Fin 2 := ⟨sum / k, Nat.div_lt_of_lt_mul (by omega)⟩
        (M.step q.1 (e₁, d.2), c')
      start := (M.start, 1)
      accept := {q | if q.2 = 0 then q.1 ∈ M.accept else M.step q.1 (oneFin, 0) ∈ M.accept} }
  have hinv : ∀ w : List (Fin k × Fin k),
      ∃ w₁ : List (Fin k × Fin k),
        w₁.length = w.length ∧
        M.eval w₁ = (shiftDFA.eval w).1 ∧
        Nat.ofDigits k (w₁.map fun p ↦ (p.1 : ℕ)) + k ^ w.length * ((shiftDFA.eval w).2 : ℕ) =
          Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) + 1 ∧
        Nat.ofDigits k (w₁.map fun p ↦ (p.2 : ℕ)) =
          Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨[], rfl, rfl, by simp [shiftDFA], rfl⟩
    | append_singleton w d ih =>
      rcases d with ⟨d₁, d₂⟩
      obtain ⟨w₁, hw₁_len, hw₁_eval, hw₁_fst, hw₁_snd⟩ := ih
      rcases hq : shiftDFA.eval w with ⟨s, c⟩
      rw [hq] at hw₁_eval hw₁_fst
      let sum := d₁.val + c.val
      let e₁ : Fin k := ⟨sum % k, Nat.mod_lt sum (by omega)⟩
      let c' : Fin 2 := ⟨sum / k, Nat.div_lt_of_lt_mul (by omega)⟩
      have hstep : shiftDFA.eval (w ++ [(d₁, d₂)]) = (M.step s (e₁, d₂), c') := by
        rw [DFA.eval_append_singleton, hq]
      refine ⟨w₁ ++ [(e₁, d₂)], by simp [hw₁_len], ?_, ?_, ?_⟩
      · rw [hstep, DFA.eval_append_singleton, hw₁_eval]
      · rw [hstep]
        simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
          Nat.ofDigits_singleton, List.length_map, hw₁_len, List.length_append,
          List.length_singleton]
        have hdm : e₁.val + k * c'.val = d₁.val + c.val := by
          simpa [e₁, c', sum] using Nat.mod_add_div sum k
        calc Nat.ofDigits k (w₁.map fun p ↦ (p.1 : ℕ)) + k ^ w.length * e₁.val +
              k ^ (w.length + 1) * c'.val
            = Nat.ofDigits k (w₁.map fun p ↦ (p.1 : ℕ)) +
                k ^ w.length * (e₁.val + k * c'.val) := by rw [pow_succ]; ring
          _ = Nat.ofDigits k (w₁.map fun p ↦ (p.1 : ℕ)) +
                k ^ w.length * (d₁.val + c.val) := by rw [hdm]
          _ = (Nat.ofDigits k (w₁.map fun p ↦ (p.1 : ℕ)) + k ^ w.length * c.val) +
                k ^ w.length * d₁.val := by ring
          _ = Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) + 1 +
                k ^ w.length * d₁.val := by rw [hw₁_fst]
          _ = Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) +
                k ^ w.length * d₁.val + 1 := by ring
      · simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
          Nat.ofDigits_singleton, List.length_map, hw₁_len, hw₁_snd]
  refine IsSynchronizedSeq.of_all_words hk shiftDFA fun w ↦ ?_
  obtain ⟨w₁, hw₁_len, hw₁_eval, hw₁_fst, hw₁_snd⟩ := hinv w
  rw [DFA.mem_accepts]
  rcases hq : shiftDFA.eval w with ⟨s, c⟩
  rw [hq] at hw₁_eval hw₁_fst
  obtain ⟨c, hc⟩ := c
  interval_cases c
  · have hw₁_acc : s ∈ M.accept ↔ w₁ ∈ M.accepts := by
      rw [DFA.mem_accepts, hw₁_eval]
    change (if (⟨0, hc⟩ : Fin 2) = 0 then s ∈ M.accept else M.step s (oneFin, 0) ∈ M.accept) ↔ _
    split_ifs with h0
    · rw [hw₁_acc, hM, hw₁_snd]
      simp only [mul_zero, add_zero] at hw₁_fst
      rw [hw₁_fst]
    · exact absurd rfl h0
  · have hw₁_acc : M.step s (oneFin, 0) ∈ M.accept ↔ w₁ ++ [(oneFin, 0)] ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval_append_singleton, hw₁_eval]
    change (if (⟨1, hc⟩ : Fin 2) = 0 then s ∈ M.accept else M.step s (oneFin, 0) ∈ M.accept) ↔ _
    split_ifs with h1
    · exact absurd (Fin.ext_iff.mp h1) (by simp)
    · rw [hw₁_acc, hM]
      simp only [List.map_append, List.map_singleton, Nat.ofDigits_append,
        Nat.ofDigits_singleton, List.length_map, hw₁_len, oneFin, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, mul_zero, add_zero, mul_one, hw₁_snd]
      dsimp only at hw₁_fst
      rw [mul_one] at hw₁_fst
      rw [hw₁_fst]

/-- Shifting the input of a `k`-synchronized sequence by any natural constant `c`
(`n ↦ a (n + c)`) preserves `k`-synchronization for `2 ≤ k`. -/
theorem IsSynchronizedSeq.comp_add {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : IsSynchronizedSeq k a) (c : ℕ) :
    IsSynchronizedSeq k fun n ↦ a (n + c) := by
  induction c with
  | zero => simpa using ha
  | succ c ih =>
    have hfn : (fun n ↦ a (n + (c + 1))) = fun n ↦ a ((n + 1) + c) := by
      ext n
      ring_nf
    rw [hfn]
    exact ih.comp_add_one hk

private lemma getLast_append_right_eq {α : Type*} {A B C : List α} (hC : C ≠ [])
    (hAC : A ++ C ≠ []) (hBC : B ++ C ≠ []) :
    (A ++ C).getLast hAC = (B ++ C).getLast hBC := by
  rw [List.getLast_append_of_right_ne_nil A C hC,
    List.getLast_append_of_right_ne_nil B C hC]

/-- **Linear growth bound for `k`-synchronized sequences (`2 ≤ k`).** Every `k`-synchronized
sequence `a : ℕ → ℕ` satisfies `a n ≤ C * (n + 1)` for some constant `C : ℕ` and all `n : ℕ`,
proved by pigeonhole pumping on trailing `(0, 0)`-first-track steps in an all-word DFA. -/
theorem IsSynchronizedSeq.exists_le_mul_add {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : IsSynchronizedSeq k a) :
    ∃ C : ℕ, ∀ n : ℕ, a n ≤ C * (n + 1) := by
  obtain ⟨σ, _, M, hM⟩ := (isSynchronizedSeq_iff_exists_dfa_all_words hk a).mp ha
  set N := Fintype.card σ
  have hdig_le : ∀ n : ℕ, (Nat.digits k (a n)).length ≤ (Nat.digits k n).length + N := by
    intro n
    by_contra! hgt
    set m := a n
    set L_n := (Nat.digits k n).length
    set L_m := (Nat.digits k m).length
    have hm0 : m ≠ 0 := by
      intro hm_zero
      have hLm0 : L_m = 0 := by simp [L_m, hm_zero]
      omega
    set w := pairedDigits k n m L_m
    have hw_len : w.length = L_m := length_pairedDigits_of_le (by omega) le_rfl
    have hfst : Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) = n :=
      ofDigits_fst_pairedDigits hk (max_le (by omega) le_rfl)
    have hsnd : Nat.ofDigits k (w.map fun p ↦ (p.2 : ℕ)) = m :=
      ofDigits_snd_pairedDigits hk (max_le (by omega) le_rfl)
    have hw_acc : w ∈ M.accepts := (hM w).mpr (by rw [hfst, hsnd])
    set u := w.take L_n
    set v := w.drop L_n
    have huv : u ++ v = w := List.take_append_drop L_n w
    have hv_len : v.length = L_m - L_n := by simp [v, hw_len]
    have hv_fst : v.map (fun p ↦ (p.1 : ℕ)) = List.replicate (L_m - L_n) 0 := by
      have hw_fst : w.map Prod.fst = paddedDigits k n L_m :=
        List.map_fst_zip (by rw [length_paddedDigits_of_le (by omega),
          length_paddedDigits_of_le le_rfl])
      have hv_fst' : v.map Prod.fst = List.replicate (L_m - L_n) 0 := by
        dsimp only [v]
        rw [List.map_drop, hw_fst, paddedDigits_def]
        have hlen_ds : ((Nat.digits k n).map (Fin.ofNat k)).length = L_n := by simp [L_n]
        rw [← hlen_ds, List.drop_left, hlen_ds]
      rw [← map_val_map_fst, hv_fst', List.map_replicate, Fin.val_zero]
    have heval_w : M.evalFrom (M.eval u) v = M.eval w := by
      rw [DFA.eval, ← DFA.evalFrom_of_append, huv]
    obtain ⟨q, v₁, v₂, v₃, hv_eq, _, hv₂_ne, hv₁, hv₂, hv₃⟩ :=
      M.evalFrom_split (by omega : Fintype.card σ ≤ v.length) heval_w
    set w' := u ++ (v₁ ++ v₂ ++ v₂ ++ v₃)
    have hw'_acc : w' ∈ M.accepts := by
      have hw'_eval : M.eval w' = M.eval w := by
        simp only [w', DFA.eval, DFA.evalFrom_of_append]
        rw [← DFA.eval, hv₁, hv₂, hv₂, hv₃]
      rw [DFA.mem_accepts, hw'_eval, ← DFA.mem_accepts]
      exact hw_acc
    have hv_zero : ∀ p ∈ v, (p.1 : ℕ) = 0 := by
      intro p hp
      have hp' : (p.1 : ℕ) ∈ List.replicate (L_m - L_n) 0 := by
        rw [← hv_fst]
        exact List.mem_map_of_mem hp
      exact List.eq_of_mem_replicate hp'
    have hw'_fst : Nat.ofDigits k (w'.map fun p ↦ (p.1 : ℕ)) = n := by
      have hv'_zero : ∀ p ∈ v₁ ++ v₂ ++ v₂ ++ v₃, (p.1 : ℕ) = 0 := by
        intro p hp
        apply hv_zero p
        rw [hv_eq]
        simp only [List.mem_append] at hp ⊢
        tauto
      have hv'_rep : (v₁ ++ v₂ ++ v₂ ++ v₃).map (fun p ↦ (p.1 : ℕ)) =
          List.replicate (v₁ ++ v₂ ++ v₂ ++ v₃).length 0 := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun d hd ↦ ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact hv'_zero p hp
      have hw_fst' : Nat.ofDigits k (w.map fun p ↦ (p.1 : ℕ)) =
          Nat.ofDigits k (u.map fun p ↦ (p.1 : ℕ)) := by
        rw [← huv, List.map_append, hv_fst, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
          mul_zero, add_zero]
      rw [← hfst, hw_fst', List.map_append, hv'_rep, Nat.ofDigits_append,
        Nat.ofDigits_replicate_zero, mul_zero, add_zero]
    have hw'_snd : Nat.ofDigits k (w'.map fun p ↦ (p.2 : ℕ)) = m := by
      have h := (hM w').mp hw'_acc
      rw [hw'_fst] at h
      exact h
    set L' := w'.map fun p ↦ (p.2 : ℕ)
    have hL'_lt : ∀ d ∈ L', d < k := by
      intro d hd
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
      exact p.2.isLt
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw'_ne : w' ≠ [] := by
      intro heq
      have hlen0 : w'.length = 0 := congrArg List.length heq
      have hv₂_pos : 0 < v₂.length := List.length_pos_of_ne_nil hv₂_ne
      simp only [w', List.length_append] at hlen0
      omega
    have hL'_ne : L' ≠ [] := by simp [L', hw'_ne]
    have hv₂₃_ne : v₂ ++ v₃ ≠ [] := List.append_ne_nil_of_left_ne_nil hv₂_ne v₃
    have hw_eq' : w = (u ++ v₁) ++ (v₂ ++ v₃) := by
      rw [← huv, hv_eq]
      simp only [List.append_assoc]
    have hw'_eq' : w' = (u ++ v₁ ++ v₂) ++ (v₂ ++ v₃) := by
      simp only [w', List.append_assoc]
    have hlast_w : w'.getLast hw'_ne = w.getLast hw_ne := by
      have hneA : ((u ++ v₁ ++ v₂) ++ (v₂ ++ v₃)) ≠ [] := hw'_eq' ▸ hw'_ne
      have hneB : ((u ++ v₁) ++ (v₂ ++ v₃)) ≠ [] := hw_eq' ▸ hw_ne
      have h1 := getLast_append_right_eq hv₂₃_ne hneA hneB
      exact (List.getLast_congr hw'_ne hneA hw'_eq').trans
        (h1.trans (List.getLast_congr hneB hw_ne hw_eq'.symm))
    have hw_snd : w.map (fun p ↦ (p.2 : ℕ)) = Nat.digits k m := by
      rw [← map_val_map_snd]
      dsimp only [w]
      rw [pairedDigits_def, List.map_snd_zip (le_of_eq (by
        rw [length_paddedDigits_of_le le_rfl, length_paddedDigits_of_le (by omega)]))]
      simp [paddedDigits_def, L_m, Nat.map_val_map_ofNat_digits hk]
    have hlast_L' : L'.getLast hL'_ne ≠ 0 := by
      have hne_w2 : w.map (fun p ↦ (p.2 : ℕ)) ≠ [] := by simp [hw_ne]
      have h1 : L'.getLast hL'_ne = (w.map fun p ↦ (p.2 : ℕ)).getLast hne_w2 := by
        simp only [L', List.getLast_map hL'_ne, List.getLast_map hne_w2, hlast_w]
      rw [h1]
      have hd_ne : Nat.digits k m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
      rw [List.getLast_congr hne_w2 hd_ne hw_snd]
      exact Nat.getLast_digit_ne_zero k hm0
    have hL'_dig : L' = Nat.digits k m := by
      rw [← hw'_snd]
      exact (Nat.digits_ofDigits k (by omega) L' hL'_lt (fun _ ↦ hlast_L')).symm
    have hlen_eq : L'.length = L_m := congrArg List.length hL'_dig
    have hlen_gt : L_m < L'.length := by
      have hv₂_pos : 0 < v₂.length := List.length_pos_of_ne_nil hv₂_ne
      have hw_sum : w.length = u.length + v₁.length + v₂.length + v₃.length := by
        rw [← huv, hv_eq]
        simp [List.length_append, add_assoc]
      have hw'_sum : w'.length = u.length + v₁.length + v₂.length + v₂.length + v₃.length := by
        simp [w', List.length_append, add_assoc]
      simp only [L', List.length_map]
      omega
    omega
  refine ⟨k ^ (N + 1), fun n ↦ ?_⟩
  have han_lt : a n < k ^ (Nat.digits k (a n)).length :=
    (Nat.digits_length_le_iff (by omega) (a n)).mp le_rfl
  have hpow_le : k ^ (Nat.digits k (a n)).length ≤ k ^ ((Nat.digits k n).length + N) :=
    Nat.pow_le_pow_right (by omega) (hdig_le n)
  have hn_pow : k ^ (Nat.digits k n).length ≤ k * (n + 1) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
      omega
    · exact (Nat.base_pow_length_digits_le k n (by omega) hn0).trans
        (Nat.mul_le_mul_left k (Nat.le_succ n))
  calc a n ≤ k ^ (Nat.digits k (a n)).length := han_lt.le
    _ ≤ k ^ ((Nat.digits k n).length + N) := hpow_le
    _ = k ^ N * k ^ (Nat.digits k n).length := by rw [pow_add, mul_comm]
    _ ≤ k ^ N * (k * (n + 1)) := Nat.mul_le_mul_left _ hn_pow
    _ = k ^ (N + 1) * (n + 1) := by rw [pow_succ]; ring

/-! ### Concrete positive and negative witnesses -/

/-- The identity sequence `n ↦ n` is `k`-synchronized for every `2 ≤ k`, recognized by a
two-state equality `DFA` over `Bool` verifying digit-by-digit agreement. -/
theorem isSynchronizedSeq_id (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    IsSynchronizedSeq k fun n ↦ n := by
  let M : DFA (Fin k × Fin k) Bool :=
    { step := fun s d ↦ s && decide (d.1 = d.2)
      start := true
      accept := {true} }
  refine IsSynchronizedSeq.of_lsd_invariant hk M (fun s x y ↦ s = true ∧ x = y)
    (fun s ↦ by simp [M]) (fun s x y d ↦ ?_) (fun x y ↦ by simp [M, eq_comm])
  have hdigit : k * x + (d.1 : ℕ) = k * y + (d.2 : ℕ) ↔ x = y ∧ d.1 = d.2 := by
    constructor
    · intro h
      have hk0 : 0 < k := by omega
      have h1 : (d.1 : ℕ) < k := d.1.isLt
      have h2 : (d.2 : ℕ) < k := d.2.isLt
      have hdm1 : (k * x + (d.1 : ℕ)) / k = x ∧ (k * x + (d.1 : ℕ)) % k = (d.1 : ℕ) :=
        (Nat.div_mod_unique hk0).mpr ⟨add_comm _ _, h1⟩
      have hdm2 : (k * x + (d.1 : ℕ)) / k = y ∧ (k * x + (d.1 : ℕ)) % k = (d.2 : ℕ) :=
        (Nat.div_mod_unique hk0).mpr ⟨by rw [add_comm, h], h2⟩
      exact ⟨hdm1.1.symm.trans hdm2.1, Fin.ext (hdm1.2.symm.trans hdm2.2)⟩
    · rintro ⟨rfl, hd⟩
      rw [hd]
  cases s <;> simp [M, hdigit]
  tauto

/-- The doubling sequence `n ↦ 2 * n` is `2`-synchronized, recognized by a three-state carry
`DFA` over `Fin 3` (carry `0`, carry `1`, and dead sink `2`). -/
theorem isSynchronizedSeq_two_mul : IsSynchronizedSeq 2 fun n ↦ 2 * n := by
  let M : DFA (Fin 2 × Fin 2) (Fin 3) :=
    { step := fun s d ↦
        match s with
        | 0 => if (d.2 : ℕ) = 0 then ⟨d.1.val, by omega⟩ else 2
        | 1 => if (d.2 : ℕ) = 1 then ⟨d.1.val, by omega⟩ else 2
        | 2 => 2
      start := 0
      accept := {0} }
  let P : Fin 3 → ℕ → ℕ → Prop
    | 0, x, y => y = 2 * x
    | 1, x, y => y = 2 * x + 1
    | 2, _, _ => False
  refine IsSynchronizedSeq.of_lsd_invariant (by decide : 2 ≤ 2) M P
    (fun s ↦ ?_) (fun s x y d ↦ ?_) (fun x y ↦ Iff.rfl)
  · rcases s with ⟨s, hs⟩
    interval_cases s <;> simp [M, P]
  · rcases d with ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    rcases s with ⟨s, hs⟩
    interval_cases s <;> interval_cases d₁ <;> interval_cases d₂ <;> simp [M, P] <;> omega

/-- For every `2 ≤ k`, the exponential sequence `n ↦ k ^ n` is not `k`-synchronized, since it
violates the linear growth bound `IsSynchronizedSeq.exists_le_mul_add`. -/
theorem not_isSynchronizedSeq_pow (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ¬ IsSynchronizedSeq k fun n ↦ k ^ n := by
  have hlin : ∀ m : ℕ, 2 * m + 4 ≤ 2 ^ (m + 2) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ']
      omega
  have hpow : ∀ m : ℕ, m * (m + 3) < 2 ^ (m + 2) := by
    intro m
    induction m with
    | zero => decide
    | succ c ih =>
      have h2 := hlin c
      rw [pow_succ']
      nlinarith
  intro h
  obtain ⟨C, hC⟩ := h.exists_le_mul_add hk
  have hle : 2 ^ (C + 2) ≤ k ^ (C + 2) := Nat.pow_le_pow_left hk (C + 2)
  have hC' : k ^ (C + 2) ≤ C * (C + 3) := hC (C + 2)
  have hpowC := hpow C
  omega

end ClosureAndGrowth

end Computability
