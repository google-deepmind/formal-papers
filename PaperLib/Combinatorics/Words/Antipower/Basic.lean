module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Powers, Antipowers, Antipower Prefix Lengths, and Minimal Non-Antipower Orders

This module develops the foundational combinatorics on words for finite $k$-powers, finite
$k$-antipowers, antipower prefix length sets $\mathrm{AP}(x, k)$, and the minimal non-antipower
order $\mathfrak{K}_x(n)$ of a right-infinite word $x : \mathbb{N} \to \alpha$ over an arbitrary
alphabet $\alpha$. All results are proved under standard Lean axioms.

All infinite-word prefixes `List.infPrefix`, contiguous slices `List.infSlice`, and factor
predicates `List.IsFactorOfInf` are reused directly from `PaperLib.Combinatorics.Words.Bifix`.

## Main declarations

- `PaperLib.List.wordBlock`, `PaperLib.List.infBlock`:
  the $i$-th consecutive block of length $n$ in a finite word `w : List α` or a right-infinite word
  `x : ℕ → α`, together with length, indexing, functoriality, and prefix compatibility lemmas.
- `PaperLib.List.IsWordPower`:
  finite $k$-powers $w = u^k$, characterized via `List.replicate` and `List.flatten`, with
  specializations for $k \in \{0, 1, 2, 3\}$ and transfer across injective alphabet maps.
- `PaperLib.List.IsAntipower`:
  finite $k$-antipowers (words of length $k n$ whose $k$ consecutive length-$n$ blocks are pairwise
  distinct), with equivalent tuple-decomposition characterization
  `PaperLib.List.isAntipower_iff_exists_ofFn` and transfer across injective alphabet maps.
- `PaperLib.List.antipowerPrefixLengths`:
  the set $\mathrm{AP}(x, k)$ of positive block lengths $n$ for which the length-$k n$ prefix of $x$
  is a $k$-antipower, with anti-monotonicity in $k$ and alphabet-embedding invariance.
- `PaperLib.List.minNonAntipowerOrder`:
  the minimal positive order $\mathfrak{K}_x(n)$ for which the length-$k n$ prefix of $x$ fails to
  be a $k$-antipower, together with the finite-alphabet pigeonhole bound
  `PaperLib.List.not_isAntipower_card_pow_add_one`, order-theoretic characterization
  `PaperLib.List.isLeast_minNonAntipowerOrder`, the threshold equivalence
  `PaperLib.List.mem_antipowerPrefixLengths_iff_lt_minNonAntipowerOrder`, and the
  repeated-last-block theorem `PaperLib.List.exists_infBlock_eq_sub_one_minNonAntipowerOrder`.

## References

- J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  doi:10.1017/cbo9780511546563.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  doi:10.1017/cbo9781107326019.
- J.-P. Allouche and J. Shallit, *The Ubiquitous Prouhet-Thue-Morse Sequence*, Sequences and their
  Applications, Springer, 1999, pp. 1–16, doi:10.1007/978-1-4471-0551-0_1.
- S. Brlek, *Enumeration of factors in the Thue-Morse word*, Discrete Applied Mathematics 24
  (1989), 83–96, doi:10.1016/0166-218x(92)90274-e.
- J. Karhumäki, A. Saarela, and L. Q. Zamboni, *On a generalization of Abelian equivalence and
  complexity of infinite words*, J. Combin. Theory Ser. A 120 (2013), 2189–2206,
  doi:10.1016/j.jcta.2013.08.008.
-/

public section

namespace PaperLib.List

open _root_.List

section BlockExtraction

variable {α β : Type*}

/-- The `i`-th consecutive block of length `n` in a finite word `w : List α`, obtained by dropping
the first `i * n` letters and taking the next `n` letters. -/
@[expose] def wordBlock (w : List α) (n i : ℕ) : List α := (w.drop (i * n)).take n

lemma wordBlock_def (w : List α) (n i : ℕ) : wordBlock w n i = (w.drop (i * n)).take n := rfl

@[simp, grind =] lemma wordBlock_zero_left (n i : ℕ) : wordBlock ([] : List α) n i = [] := by
  simp only [wordBlock, drop_nil, take_nil]

@[simp, grind =] lemma wordBlock_zero_mid (w : List α) (i : ℕ) : wordBlock w 0 i = [] := by
  simp only [wordBlock, take_zero]

@[simp, grind =] lemma wordBlock_zero_right (w : List α) (n : ℕ) : wordBlock w n 0 = w.take n := by
  simp only [wordBlock, Nat.zero_mul, drop_zero]

/-- If `(i + 1) * n ≤ w.length`, then the `i`-th block `wordBlock w n i` has length `n`. -/
lemma length_wordBlock {w : List α} {n i : ℕ} (h : (i + 1) * n ≤ w.length) :
    (wordBlock w n i).length = n := by
  simp only [wordBlock, length_take, length_drop]
  have hle : n ≤ w.length - i * n := by
    have : i * n + n ≤ w.length := by simpa only [Nat.add_mul, Nat.one_mul] using h
    omega
  exact Nat.min_eq_left hle

/-- The `j`-th letter of `wordBlock w n i` is the `(i * n + j)`-th letter of `w`. -/
lemma getElem_wordBlock {w : List α} {n i j : ℕ} (hj : j < (wordBlock w n i).length) :
    (wordBlock w n i)[j] = w[i * n + j]'(by
      simp only [wordBlock, length_take, length_drop, Nat.lt_min] at hj
      omega) := by
  simp only [wordBlock, getElem_take, getElem_drop]

/-- Block extraction on finite words commutes with letterwise mapping `List.map f`. -/
@[simp, grind =] lemma wordBlock_map (f : α → β) (w : List α) (n i : ℕ) :
    wordBlock (w.map f) n i = (wordBlock w n i).map f := by
  simp only [wordBlock, ← map_drop, ← map_take]

/-- The `i`-th consecutive block of length `n` in a right-infinite word `x : ℕ → α`, defined as
the contiguous slice `infSlice x (i * n) n`. -/
@[expose] def infBlock (x : ℕ → α) (n i : ℕ) : List α := infSlice x (i * n) n

lemma infBlock_def (x : ℕ → α) (n i : ℕ) : infBlock x n i = infSlice x (i * n) n := rfl

/-- The length of `infBlock x n i` is `n`. -/
@[simp, grind =] lemma length_infBlock (x : ℕ → α) (n i : ℕ) : (infBlock x n i).length = n := by
  simp only [infBlock, length_infSlice]

/-- The `j`-th letter of `infBlock x n i` is `x (i * n + j)`. -/
@[simp, grind =] lemma getElem_infBlock (x : ℕ → α) (n i j : ℕ)
    (hj : j < (infBlock x n i).length) : (infBlock x n i)[j] = x (i * n + j) := by
  simp only [infBlock, getElem_infSlice]

/-- Every block of length `0` in a right-infinite word is the empty list. -/
@[simp, grind =] lemma infBlock_zero (x : ℕ → α) (i : ℕ) : infBlock x 0 i = [] := by
  simp only [infBlock, infSlice_zero_right]

/-- The `0`-th block of length `n` of `x` equals the prefix `infPrefix x n`. -/
@[simp, grind =] lemma infBlock_zero_right (x : ℕ → α) (n : ℕ) :
    infBlock x n 0 = infPrefix x n := by
  simp only [infBlock, Nat.zero_mul, infSlice_zero_left]

/-- Block extraction on right-infinite words commutes with letterwise composition `f ∘ x`. -/
@[simp, grind =] lemma infBlock_comp (f : α → β) (x : ℕ → α) (n i : ℕ) :
    infBlock (f ∘ x) n i = (infBlock x n i).map f := by
  simp only [infBlock, infSlice_comp]

/-- Extracting the `i`-th block of length `n` from a prefix `infPrefix x m` of length at least
`(i + 1) * n` recovers `infBlock x n i`. -/
lemma wordBlock_infPrefix_eq_infBlock {x : ℕ → α} {m n i : ℕ} (h : (i + 1) * n ≤ m) :
    wordBlock (infPrefix x m) n i = infBlock x n i := by
  simp only [wordBlock, infBlock, infPrefix_drop, infSlice_take]
  have hle : n ≤ m - i * n := by
    have : i * n + n ≤ m := by simpa only [Nat.add_mul, Nat.one_mul] using h
    omega
  rw [Nat.min_eq_left hle]

/-- Flattening `k` blocks of uniform length `n` produces a word of length `k * n`. -/
lemma length_flatten_ofFn_of_length_eq {k n : ℕ} {f : Fin k → List α}
    (hf : ∀ i, (f i).length = n) :
    (ofFn f).flatten.length = k * n := by
  induction k with
  | zero => simp only [ofFn_zero, flatten_nil, length_nil, Nat.zero_mul]
  | succ k ih =>
    rw [ofFn_succ, flatten_cons, length_append, hf 0, ih (fun i ↦ hf i.succ),
      Nat.succ_mul, Nat.add_comm]

/-- A finite word of length `k * n` is the concatenation of its `k` consecutive blocks of
length `n`. -/
lemma eq_flatten_ofFn_wordBlock {w : List α} {k n : ℕ} (hlen : w.length = k * n) :
    w = (ofFn fun i : Fin k ↦ wordBlock w n i).flatten := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_mul, length_eq_zero_iff] at hlen
    simp only [hlen, ofFn_zero, flatten_nil]
  | succ k ih =>
    have hdrop_len : (w.drop n).length = k * n := by
      simp only [length_drop, hlen, Nat.succ_mul]
      omega
    have hrest := ih hdrop_len
    rw [ofFn_succ, flatten_cons, Fin.val_zero, wordBlock_zero_right]
    have hshift :
        (fun i : Fin k ↦ wordBlock w n i.succ) = fun i : Fin k ↦ wordBlock (w.drop n) n i := by
      funext i
      simp only [wordBlock, Fin.val_succ, drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hshift, ← hrest, take_append_drop]

/-- Extracting the `i`-th length-`n` block from the concatenation of `k` uniform length-`n`
blocks recovers the `i`-th block `f i`. -/
lemma wordBlock_flatten_ofFn {k n : ℕ} {f : Fin k → List α}
    (hf : ∀ i, (f i).length = n) (i : Fin k) :
    wordBlock (ofFn f).flatten n i = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, wordBlock_zero_right, ofFn_succ, flatten_cons]
      rw [take_left' (hf 0)]
    · intro j
      have hdrop : ((ofFn f).flatten).drop ((j.val + 1) * n) =
          ((ofFn (fun t : Fin k ↦ f t.succ)).flatten).drop (j.val * n) := by
        rw [ofFn_succ, flatten_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, ← drop_drop,
          drop_left' (hf 0)]
      simp only [wordBlock, Fin.val_succ, hdrop]
      exact ih (fun t ↦ hf t.succ) j

end BlockExtraction

section WordPowers

variable {α β : Type*}

/-- A finite word `w : List α` is a `k`-power if `w` is the concatenation of `k` copies of some
finite word `u : List α`. -/
@[expose] def IsWordPower (k : ℕ) (w : List α) : Prop := ∃ u : List α, w = (replicate k u).flatten

@[grind =] lemma isWordPower_iff {k : ℕ} {w : List α} :
    IsWordPower k w ↔ ∃ u : List α, w = (replicate k u).flatten := Iff.rfl

/-- A word is a `0`-power if and only if it is empty. -/
lemma isWordPower_zero_iff {w : List α} : IsWordPower 0 w ↔ w = [] := by
  simp only [isWordPower_iff, replicate_zero, flatten_nil, exists_const]

/-- Every finite word is a `1`-power. -/
lemma isWordPower_one (w : List α) : IsWordPower 1 w :=
  ⟨w, by simp only [replicate_one, flatten_singleton]⟩

/-- The empty word is a `k`-power for every `k : ℕ`. -/
lemma isWordPower_nil (k : ℕ) : IsWordPower k ([] : List α) :=
  ⟨[], by simp only [flatten_replicate_nil]⟩

/-- A word is a `2`-power (square) if and only if it equals `u ++ u` for some word `u`. -/
lemma isWordPower_two_iff {w : List α} : IsWordPower 2 w ↔ ∃ u : List α, w = u ++ u := by
  simp only [isWordPower_iff, replicate_succ, replicate_zero, flatten_cons, flatten_nil, append_nil]

/-- A word is a `3`-power (cube) if and only if it equals `u ++ u ++ u` for some word `u`. -/
lemma isWordPower_three_iff {w : List α} : IsWordPower 3 w ↔ ∃ u : List α, w = u ++ u ++ u := by
  simp only [isWordPower_iff, replicate_succ, replicate_zero, flatten_cons, flatten_nil, append_nil,
    append_assoc]

/-- Any letterwise map `List.map f` preserves `k`-powers. -/
lemma IsWordPower.map (f : α → β) {k : ℕ} {w : List α} (h : IsWordPower k w) :
    IsWordPower k (w.map f) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u.map f, by simp only [map_flatten, map_replicate]⟩

/-- Under an injective map `f : α → β`, `w.map f` is a `k`-power if and only if `w` is a
`k`-power. -/
lemma isWordPower_map_iff {f : α → β} (hf : Function.Injective f) {k : ℕ} {w : List α} :
    IsWordPower k (w.map f) ↔ IsWordPower k w := by
  refine ⟨fun h ↦ ?_, IsWordPower.map f⟩
  rcases k with _ | k
  · rw [isWordPower_zero_iff, map_eq_nil_iff] at h
    exact isWordPower_zero_iff.mpr h
  · rcases h with ⟨v, hv⟩
    have hv_eq : (w.take v.length).map f = v := by
      have htake := congrArg (fun l ↦ l.take v.length) hv
      simp only [← map_take, replicate_succ, flatten_cons, take_left] at htake
      exact htake
    refine ⟨w.take v.length, map_injective_iff.mpr hf ?_⟩
    rw [hv, map_flatten, map_replicate, hv_eq]

/-- `[false, true, false, true, false, true]` is a `3`-power over `Bool`. -/
lemma isWordPower_three_bool :
    IsWordPower 3 ([false, true, false, true, false, true] : List Bool) :=
  ⟨[false, true], rfl⟩

/-- `[false, true, false]` is not a `3`-power over `Bool`. -/
lemma not_isWordPower_three_bool :
    ¬ IsWordPower 3 ([false, true, false] : List Bool) := by
  rw [isWordPower_three_iff]
  rintro ⟨u, hu⟩
  have hlen : u.length = 1 := by
    have := congrArg length hu
    simp only [length_cons, length_nil, length_append] at this
    omega
  rcases length_eq_one_iff.mp hlen with ⟨a, rfl⟩
  simp only [cons_append, nil_append, cons.injEq, and_true] at hu
  cases a <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at hu

end WordPowers

section Antipowers

variable {α β : Type*}

/-- A finite word `w : List α` is a `k`-antipower if its length is `k * n` for some `n : ℕ` and
its `k` consecutive blocks `wordBlock w n i` (`i : Fin k`) are pairwise distinct. -/
@[expose] def IsAntipower (k : ℕ) (w : List α) : Prop :=
  ∃ n : ℕ, w.length = k * n ∧ Function.Injective (fun i : Fin k ↦ wordBlock w n i)

lemma isAntipower_iff {k : ℕ} {w : List α} :
    IsAntipower k w ↔
      ∃ n : ℕ, w.length = k * n ∧ Function.Injective (fun i : Fin k ↦ wordBlock w n i) :=
  Iff.rfl

/-- A word is a `0`-antipower if and only if it is empty. -/
@[simp, grind =] lemma isAntipower_zero_iff {w : List α} : IsAntipower 0 w ↔ w = [] := by
  refine ⟨fun ⟨_, hlen, _⟩ ↦ ?_, fun h ↦ ⟨0, by simp only [h, length_nil, Nat.zero_mul],
    fun i ↦ i.elim0⟩⟩
  simpa only [Nat.zero_mul, length_eq_zero_iff] using hlen

/-- Every finite word is a `1`-antipower. -/
@[simp] lemma isAntipower_one (w : List α) : IsAntipower 1 w :=
  ⟨w.length, (Nat.one_mul w.length).symm, fun i j _ ↦ Subsingleton.elim i j⟩

/-- The empty word is a `k`-antipower if and only if `k ≤ 1`. -/
lemma isAntipower_nil_iff {k : ℕ} : IsAntipower k ([] : List α) ↔ k ≤ 1 := by
  rcases k with _ | _ | k
  · simp only [isAntipower_zero_iff, Nat.zero_le]
  · simp only [Nat.zero_add, isAntipower_one, Nat.le_refl]
  · constructor
    · rintro ⟨n, _, hinj⟩
      have h01 : (⟨0, by omega⟩ : Fin (k + 2)) = ⟨1, by omega⟩ :=
        hinj (by simp only [wordBlock_zero_left])
      simp only [Fin.mk.injEq] at h01
      omega
    · intro hk; omega

/-- When `w.length = k * n`, `w` is a `k`-antipower if and only if its `k` consecutive blocks of
length `n` are pairwise distinct. -/
lemma isAntipower_of_length_eq {k n : ℕ} {w : List α} (hlen : w.length = k * n) :
    IsAntipower k w ↔ Function.Injective (fun i : Fin k ↦ wordBlock w n i) := by
  refine ⟨fun ⟨m, hm, hinj⟩ ↦ ?_, fun hinj ↦ ⟨n, hlen, hinj⟩⟩
  rcases k with _ | k
  · exact fun i ↦ i.elim0
  · have hmn : m = n := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (hm.symm.trans hlen)
    exact hmn ▸ hinj

/-- A word `w` is a `k`-antipower if and only if it is the concatenation of `k` pairwise distinct
words of equal length. -/
lemma isAntipower_iff_exists_ofFn {k : ℕ} {w : List α} :
    IsAntipower k w ↔
      ∃ (n : ℕ) (f : Fin k → List α),
        (∀ i, (f i).length = n) ∧ Function.Injective f ∧ w = (ofFn f).flatten := by
  constructor
  · rintro ⟨n, hlen, hinj⟩
    refine ⟨n, fun i : Fin k ↦ wordBlock w n i, fun i ↦ ?_, hinj, eq_flatten_ofFn_wordBlock hlen⟩
    refine length_wordBlock ?_
    rw [hlen]
    exact Nat.mul_le_mul_right n i.isLt
  · rintro ⟨n, f, hf, hinj, rfl⟩
    refine ⟨n, length_flatten_ofFn_of_length_eq hf, ?_⟩
    have hfun : (fun i : Fin k ↦ wordBlock (ofFn f).flatten n i) = f :=
      funext (wordBlock_flatten_ofFn hf)
    rwa [hfun]

/-- Under an injective map `f : α → β`, `w.map f` is a `k`-antipower if and only if `w` is a
`k`-antipower. -/
lemma isAntipower_map_iff {f : α → β} (hf : Function.Injective f) {k : ℕ} {w : List α} :
    IsAntipower k (w.map f) ↔ IsAntipower k w := by
  simp only [isAntipower_iff, length_map]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  have hcomp :
      (fun i : Fin k ↦ wordBlock (w.map f) n i) =
        _root_.List.map f ∘ (fun i : Fin k ↦ wordBlock w n i) := by
    funext i
    exact wordBlock_map f w n i
  rw [hcomp]
  exact Function.Injective.of_comp_iff (map_injective_iff.mpr hf) _

/-- The length-`k * n` prefix of `x` is a `k`-antipower if and only if the first `k` blocks
`infBlock x n 0, ..., infBlock x n (k - 1)` are pairwise distinct. -/
lemma isAntipower_infPrefix_iff {x : ℕ → α} {k n : ℕ} :
    IsAntipower k (infPrefix x (k * n)) ↔ Function.Injective (fun i : Fin k ↦ infBlock x n i) := by
  rw [isAntipower_of_length_eq (length_infPrefix x (k * n))]
  have hfun :
      (fun i : Fin k ↦ wordBlock (infPrefix x (k * n)) n i) = fun i : Fin k ↦ infBlock x n i := by
    funext i
    exact wordBlock_infPrefix_eq_infBlock (Nat.mul_le_mul_right n i.isLt)
  rw [hfun]

/-- If `k₁ ≤ k₂` and `infPrefix x (k₂ * n)` is a `k₂`-antipower, then `infPrefix x (k₁ * n)` is
a `k₁`-antipower. -/
lemma isAntipower_infPrefix_of_le {x : ℕ → α} {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂)
    (h₂ : IsAntipower k₂ (infPrefix x (k₂ * n))) :
    IsAntipower k₁ (infPrefix x (k₁ * n)) := by
  rw [isAntipower_infPrefix_iff] at h₂ ⊢
  exact h₂.comp (Fin.castLE_injective h)

/-- `[false, true]` is a `2`-antipower over `Bool`. -/
lemma isAntipower_two_bool : IsAntipower 2 ([false, true] : List Bool) :=
  ⟨1, rfl, by decide⟩

/-- `[false, false]` is not a `2`-antipower over `Bool`. -/
lemma not_isAntipower_two_bool : ¬ IsAntipower 2 ([false, false] : List Bool) := by
  rintro ⟨n, hlen, hinj⟩
  have hn : n = 1 := by simp only [length_cons, length_nil] at hlen; omega
  subst hn
  have h01 : (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := hinj rfl
  simp only [Fin.mk.injEq] at h01
  omega

end Antipowers

section AntipowerPrefixLengths

variable {α β : Type*}

/-- The set `AP(x, k)` of positive block lengths `n` for which the prefix of length `k * n` of
`x : ℕ → α` is a `k`-antipower. -/
@[expose] def antipowerPrefixLengths (x : ℕ → α) (k : ℕ) : Set ℕ :=
  { n : ℕ | 0 < n ∧ IsAntipower k (infPrefix x (k * n)) }

lemma antipowerPrefixLengths_def (x : ℕ → α) (k : ℕ) :
    antipowerPrefixLengths x k = { n : ℕ | 0 < n ∧ IsAntipower k (infPrefix x (k * n)) } := rfl

lemma mem_antipowerPrefixLengths_iff_isAntipower {x : ℕ → α} {k n : ℕ} :
    n ∈ antipowerPrefixLengths x k ↔ 0 < n ∧ IsAntipower k (infPrefix x (k * n)) := Iff.rfl

@[simp, grind =] lemma mem_antipowerPrefixLengths_iff {x : ℕ → α} {k n : ℕ} :
    n ∈ antipowerPrefixLengths x k ↔
      0 < n ∧ Function.Injective (fun i : Fin k ↦ infBlock x n i) := by
  rw [mem_antipowerPrefixLengths_iff_isAntipower, isAntipower_infPrefix_iff]

/-- Membership `n ∈ antipowerPrefixLengths x k` expressed via decomposition of `infPrefix x (k * n)`
into `k` pairwise distinct blocks of length `n`. -/
lemma mem_antipowerPrefixLengths_iff_exists_ofFn {x : ℕ → α} {k n : ℕ} :
    n ∈ antipowerPrefixLengths x k ↔
      0 < n ∧ ∃ f : Fin k → List α,
        (∀ i, (f i).length = n) ∧ Function.Injective f ∧
          infPrefix x (k * n) = (ofFn f).flatten := by
  rw [mem_antipowerPrefixLengths_iff_isAntipower, isAntipower_iff_exists_ofFn]
  refine and_congr_right fun _ ↦ ⟨fun ⟨m, f, hf, hinj, heq⟩ ↦ ?_, fun ⟨f, hf, hinj, heq⟩ ↦
    ⟨n, f, hf, hinj, heq⟩⟩
  rcases k with _ | k
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp only [Nat.zero_mul, infPrefix_zero,
      ofFn_zero, flatten_nil]⟩
  · have hmn : m = n := by
      have hlen := congrArg length heq
      rw [length_infPrefix, length_flatten_ofFn_of_length_eq hf] at hlen
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hlen.symm
    exact ⟨f, hmn ▸ hf, hinj, heq⟩

/-- Every positive block length belongs to `antipowerPrefixLengths x 0`. -/
lemma antipowerPrefixLengths_zero (x : ℕ → α) : antipowerPrefixLengths x 0 = Set.Ioi 0 := by
  ext n
  simp only [mem_antipowerPrefixLengths_iff_isAntipower, Nat.zero_mul, infPrefix_zero,
    isAntipower_zero_iff, and_true, Set.mem_Ioi]

/-- Every positive block length belongs to `antipowerPrefixLengths x 1`. -/
lemma antipowerPrefixLengths_one (x : ℕ → α) : antipowerPrefixLengths x 1 = Set.Ioi 0 := by
  ext n
  simp only [mem_antipowerPrefixLengths_iff_isAntipower, isAntipower_one, and_true, Set.mem_Ioi]

/-- The antipower prefix length sets `antipowerPrefixLengths x k` are antitone in `k`. -/
lemma antipowerPrefixLengths_anti (x : ℕ → α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    antipowerPrefixLengths x k₂ ⊆ antipowerPrefixLengths x k₁ :=
  fun _ ⟨hn, h₂⟩ ↦ ⟨hn, isAntipower_infPrefix_of_le h h₂⟩

/-- Composing `x` with an injective alphabet map preserves `antipowerPrefixLengths x k`. -/
lemma antipowerPrefixLengths_comp {f : α → β} (hf : Function.Injective f) (x : ℕ → α) (k : ℕ) :
    antipowerPrefixLengths (f ∘ x) k = antipowerPrefixLengths x k := by
  ext n
  simp only [mem_antipowerPrefixLengths_iff_isAntipower, infPrefix_comp, isAntipower_map_iff hf]

/-- For the alternating binary word `fun n ↦ decide (n % 2 = 1)`, `1` belongs to `AP(x, 2)`. -/
lemma one_mem_antipowerPrefixLengths_alt_two :
    1 ∈ antipowerPrefixLengths (fun n ↦ decide (n % 2 = 1)) 2 := by
  rw [mem_antipowerPrefixLengths_iff]
  exact ⟨Nat.one_pos, by decide⟩

/-- For the alternating binary word `fun n ↦ decide (n % 2 = 1)`, `1` does not belong to
`AP(x, 3)`. -/
lemma one_notMem_antipowerPrefixLengths_alt_three :
    1 ∉ antipowerPrefixLengths (fun n ↦ decide (n % 2 = 1)) 3 := by
  rw [mem_antipowerPrefixLengths_iff]
  rintro ⟨_, hinj⟩
  have h02 : (⟨0, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := hinj (by decide)
  simp only [Fin.mk.injEq] at h02
  omega

end AntipowerPrefixLengths

section MinNonAntipowerOrder

variable {α β : Type*}

/-- The minimal positive order `k` for which the prefix `infPrefix x (k * n)` fails to be a
`k`-antipower. Over a finite alphabet `α`, this set is nonempty by the pigeonhole principle, so
`minNonAntipowerOrder x n` is its least element. -/
noncomputable def minNonAntipowerOrder (x : ℕ → α) (n : ℕ) : ℕ :=
  sInf { k : ℕ | 0 < k ∧ ¬ IsAntipower k (infPrefix x (k * n)) }

lemma minNonAntipowerOrder_def (x : ℕ → α) (n : ℕ) :
    minNonAntipowerOrder x n = sInf { k : ℕ | 0 < k ∧ ¬ IsAntipower k (infPrefix x (k * n)) } := by
  rw [minNonAntipowerOrder]

/-- Composing `x` with an injective alphabet map preserves `minNonAntipowerOrder x n`. -/
lemma minNonAntipowerOrder_comp {f : α → β} (hf : Function.Injective f) (x : ℕ → α) (n : ℕ) :
    minNonAntipowerOrder (f ∘ x) n = minNonAntipowerOrder x n := by
  simp only [minNonAntipowerOrder_def, infPrefix_comp, isAntipower_map_iff hf]

/-- If `infPrefix x (k * n)` is not a `k`-antipower, then `minNonAntipowerOrder x n ≤ k`. -/
lemma minNonAntipowerOrder_le_of_not_isAntipower {x : ℕ → α} {k n : ℕ}
    (h : ¬ IsAntipower k (infPrefix x (k * n))) :
    minNonAntipowerOrder x n ≤ k := by
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd (by simp only [Nat.zero_mul, infPrefix_zero, isAntipower_zero_iff]) h
    · exact hpos
  exact Nat.sInf_le ⟨hk_pos, h⟩

/-- If two blocks `infBlock x n c` and `infBlock x n c'` with `c < c'` coincide, then
`minNonAntipowerOrder x n ≤ c' + 1`. -/
lemma minNonAntipowerOrder_le_of_infBlock_eq {x : ℕ → α} {n c c' : ℕ}
    (hlt : c < c') (heq : infBlock x n c = infBlock x n c') :
    minNonAntipowerOrder x n ≤ c' + 1 := by
  refine minNonAntipowerOrder_le_of_not_isAntipower ?_
  rw [isAntipower_infPrefix_iff]
  intro hinj
  have hcc' : (⟨c, by omega⟩ : Fin (c' + 1)) = ⟨c', by omega⟩ := hinj heq
  simp only [Fin.mk.injEq] at hcc'
  omega

/-- If two contiguous slices `infSlice x (c * n) n` and `infSlice x (c' * n) n` with `c < c'`
coincide, then `minNonAntipowerOrder x n ≤ c' + 1`. -/
lemma minNonAntipowerOrder_le_of_infSlice_eq {x : ℕ → α} {n c c' : ℕ}
    (hlt : c < c') (heq : infSlice x (c * n) n = infSlice x (c' * n) n) :
    minNonAntipowerOrder x n ≤ c' + 1 :=
  minNonAntipowerOrder_le_of_infBlock_eq hlt heq

end MinNonAntipowerOrder

section MinNonAntipowerOrderFintype

variable {α : Type*} [Fintype α]

/-- Finite-alphabet pigeonhole bound: for any right-infinite word `x : ℕ → α` over a finite
alphabet and any `n : ℕ`, the prefix of length `(|α|^n + 1) * n` is not an `(|α|^n + 1)`-antipower,
since there are only `|α|^n` distinct words of length `n` over `α`. -/
theorem not_isAntipower_card_pow_add_one (x : ℕ → α) (n : ℕ) :
    ¬ IsAntipower (Fintype.card α ^ n + 1) (infPrefix x ((Fintype.card α ^ n + 1) * n)) := by
  rw [isAntipower_infPrefix_iff]
  intro hinj
  let g : Fin (Fintype.card α ^ n + 1) → (Fin n → α) := fun i j ↦ x (i.val * n + j.val)
  have hlt : Fintype.card (Fin n → α) < Fintype.card (Fin (Fintype.card α ^ n + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.lt_succ_self]
  obtain ⟨i₁, i₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hblk : infBlock x n i₁ = infBlock x n i₂ := by
    refine ext_getElem (by simp only [length_infBlock]) fun j hj₁ _ ↦ ?_
    rw [length_infBlock] at hj₁
    simp only [getElem_infBlock]
    exact congrFun hgeq ⟨j, hj₁⟩
  exact hne (hinj hblk)

/-- Over a finite alphabet `α`, `minNonAntipowerOrder x n ≤ Fintype.card α ^ n + 1`. -/
lemma minNonAntipowerOrder_le_card_pow_add_one (x : ℕ → α) (n : ℕ) :
    minNonAntipowerOrder x n ≤ Fintype.card α ^ n + 1 :=
  minNonAntipowerOrder_le_of_not_isAntipower (not_isAntipower_card_pow_add_one x n)

end MinNonAntipowerOrderFintype

section MinNonAntipowerOrderFinite

variable {α : Type*} [Finite α]

/-- `minNonAntipowerOrder x n` is the least positive integer `k` for which `infPrefix x (k * n)`
is not a `k`-antipower. -/
lemma isLeast_minNonAntipowerOrder (x : ℕ → α) (n : ℕ) :
    IsLeast { k : ℕ | 0 < k ∧ ¬ IsAntipower k (infPrefix x (k * n)) }
      (minNonAntipowerOrder x n) := by
  have := Fintype.ofFinite α
  have hne : { k : ℕ | 0 < k ∧ ¬ IsAntipower k (infPrefix x (k * n)) }.Nonempty :=
    ⟨Fintype.card α ^ n + 1, Nat.succ_pos _, not_isAntipower_card_pow_add_one x n⟩
  exact ⟨Nat.sInf_mem hne, fun _ hk ↦ Nat.sInf_le hk⟩

/-- `minNonAntipowerOrder x n` is the least natural number `k` (without needing `0 < k`) for which
`infPrefix x (k * n)` is not a `k`-antipower. -/
lemma isLeast_not_isAntipower_minNonAntipowerOrder (x : ℕ → α) (n : ℕ) :
    IsLeast { k : ℕ | ¬ IsAntipower k (infPrefix x (k * n)) } (minNonAntipowerOrder x n) := by
  have hset :
      { k : ℕ | 0 < k ∧ ¬ IsAntipower k (infPrefix x (k * n)) } =
        { k : ℕ | ¬ IsAntipower k (infPrefix x (k * n)) } := by
    ext k
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hnot
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exfalso
      exact hnot (by simp only [Nat.zero_mul, infPrefix_zero, isAntipower_zero_iff])
    · exact hpos
  rw [← hset]
  exact isLeast_minNonAntipowerOrder x n

/-- Over a finite alphabet `α`, `minNonAntipowerOrder x n ≥ 2`, since every prefix is trivially a
`0`- or `1`-antipower. -/
lemma two_le_minNonAntipowerOrder (x : ℕ → α) (n : ℕ) : 2 ≤ minNonAntipowerOrder x n := by
  obtain ⟨hpos, hnot⟩ := (isLeast_minNonAntipowerOrder x n).1
  by_contra hlt
  have heq : minNonAntipowerOrder x n = 1 := by omega
  rw [heq] at hnot
  exact hnot (isAntipower_one _)

/-- Over a finite alphabet `α`, `minNonAntipowerOrder x n` is strictly positive. -/
lemma minNonAntipowerOrder_pos (x : ℕ → α) (n : ℕ) : 0 < minNonAntipowerOrder x n :=
  (isLeast_minNonAntipowerOrder x n).1.1

/-- The prefix of length `minNonAntipowerOrder x n * n` is not a
`minNonAntipowerOrder x n`-antipower. -/
lemma not_isAntipower_minNonAntipowerOrder (x : ℕ → α) (n : ℕ) :
    ¬ IsAntipower (minNonAntipowerOrder x n) (infPrefix x (minNonAntipowerOrder x n * n)) :=
  (isLeast_minNonAntipowerOrder x n).1.2

/-- Over a finite alphabet `α`, `infPrefix x (k * n)` is a `k`-antipower if and only if
`k < minNonAntipowerOrder x n`. -/
lemma isAntipower_infPrefix_iff_lt_minNonAntipowerOrder {x : ℕ → α} {k n : ℕ} :
    IsAntipower k (infPrefix x (k * n)) ↔ k < minNonAntipowerOrder x n := by
  constructor
  · intro hk
    by_contra hle
    exact not_isAntipower_minNonAntipowerOrder x n
      (isAntipower_infPrefix_of_le (Nat.le_of_not_lt hle) hk)
  · intro hlt
    by_contra hnot
    exact Nat.not_le_of_lt hlt (minNonAntipowerOrder_le_of_not_isAntipower hnot)

/-- Threshold characterization of `antipowerPrefixLengths`: over a finite alphabet `α`,
`n ∈ antipowerPrefixLengths x k` if and only if `0 < n` and `k < minNonAntipowerOrder x n`. -/
theorem mem_antipowerPrefixLengths_iff_lt_minNonAntipowerOrder {x : ℕ → α} {k n : ℕ} :
    n ∈ antipowerPrefixLengths x k ↔ 0 < n ∧ k < minNonAntipowerOrder x n := by
  rw [mem_antipowerPrefixLengths_iff_isAntipower,
    isAntipower_infPrefix_iff_lt_minNonAntipowerOrder]

/-- The `(minNonAntipowerOrder x n - 1)`-th block of length `n` in `x` repeats an earlier block of
length `n`. -/
theorem exists_infBlock_eq_sub_one_minNonAntipowerOrder (x : ℕ → α) (n : ℕ) :
    ∃ c < minNonAntipowerOrder x n - 1,
      infBlock x n c = infBlock x n (minNonAntipowerOrder x n - 1) := by
  set K := minNonAntipowerOrder x n
  have hK2 : 2 ≤ K := two_le_minNonAntipowerOrder x n
  have hnot : ¬ Function.Injective (fun i : Fin K ↦ infBlock x n i) := by
    rw [← isAntipower_infPrefix_iff]
    exact not_isAntipower_minNonAntipowerOrder x n
  have hinj_prev : Function.Injective (fun i : Fin (K - 1) ↦ infBlock x n i) := by
    rw [← isAntipower_infPrefix_iff, isAntipower_infPrefix_iff_lt_minNonAntipowerOrder]
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
  have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hij_ne
  suffices h : ∀ a b : Fin K, a.val < b.val → infBlock x n a = infBlock x n b →
      ∃ c < K - 1, infBlock x n c = infBlock x n (K - 1) by
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact h i j hlt hij_eq
    · exact h j i hgt hij_eq.symm
  intro a b hab hblk
  have hb : b.val = K - 1 := by
    by_contra hne
    have hb_lt : b.val < K - 1 := by omega
    have ha_lt : a.val < K - 1 := by omega
    have heq : (⟨a.val, ha_lt⟩ : Fin (K - 1)) = ⟨b.val, hb_lt⟩ := hinj_prev hblk
    simp only [Fin.mk.injEq] at heq
    omega
  exact ⟨a.val, by omega, hb ▸ hblk⟩

end MinNonAntipowerOrderFinite

section MinNonAntipowerOrderWitnesses

/-- For the constant word `fun _ ↦ false`, `minNonAntipowerOrder _ 1 = 2`. -/
lemma minNonAntipowerOrder_const_one : minNonAntipowerOrder (fun _ : ℕ ↦ false) 1 = 2 := by
  refine Nat.le_antisymm ?_ (two_le_minNonAntipowerOrder _ 1)
  exact minNonAntipowerOrder_le_of_infBlock_eq (c := 0) (c' := 1) (by omega) rfl

/-- For the alternating binary word `fun n ↦ decide (n % 2 = 1)`, `minNonAntipowerOrder _ 1 = 3`. -/
lemma minNonAntipowerOrder_alt_one :
    minNonAntipowerOrder (fun n ↦ decide (n % 2 = 1)) 1 = 3 := by
  have hlt : 2 < minNonAntipowerOrder (fun n ↦ decide (n % 2 = 1)) 1 :=
    (mem_antipowerPrefixLengths_iff_lt_minNonAntipowerOrder.mp
      one_mem_antipowerPrefixLengths_alt_two).2
  have hle : minNonAntipowerOrder (fun n ↦ decide (n % 2 = 1)) 1 ≤ 3 :=
    minNonAntipowerOrder_le_of_infBlock_eq (c := 0) (c' := 2) (by omega) rfl
  omega

end MinNonAntipowerOrderWitnesses

end PaperLib.List
