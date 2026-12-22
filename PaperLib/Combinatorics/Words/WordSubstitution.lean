module

public import PaperLib.Combinatorics.Words.Morphic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Variable-Length Word Morphisms: Block Offsets, Self-Similarity, and Diagonal Sumsets

This module extends `WordMorphism α` (from `PaperLib.Combinatorics.Words.Morphic`) with
length and semigroup laws for finite-word expansion, exact block-offset index decompositions, a
non-erasing criterion for prolongability, power invariance of fixed points, self-similarity and
factor closure/reduction for `WordMorphism.fixedPoint`, and 0-based / 1-based letter-fiber
position sets `List.fiberPos₀` and `List.fiberPos₁` bridged to antidiagonal words
`List.diagWord₀` and `List.diagWord₁` via pointwise sumsets in `Set ℕ`.

## Main declarations

- `PaperLib.WordMorphism.length_expand`, `PaperLib.WordMorphism.length_le_length_expand`,
  `PaperLib.WordMorphism.iterWord_add`, `PaperLib.WordMorphism.iterWord_succ_apply`,
  `PaperLib.WordMorphism.iterWord_pow`, `PaperLib.WordMorphism.blockOffset`,
  `PaperLib.WordMorphism.getElem_blockOffset`,
  `PaperLib.WordMorphism.exists_blockOffset_eq_of_lt_length_expand`: length laws, iterate semigroup
  laws, and block-offset indexing on `WordMorphism α`.
- `PaperLib.WordMorphism.IsProlongable.of_nonerasing`, `PaperLib.WordMorphism.IsProlongable.pow`,
  `PaperLib.WordMorphism.fixedPoint_pow_eq`,
  `PaperLib.WordMorphism.IsProlongable.expand_infPrefix_eq`,
  `PaperLib.WordMorphism.IsProlongable.expand_infPrefix_isPrefix`,
  `PaperLib.WordMorphism.IsProlongable.expand_iterate_infPrefix_isPrefix`,
  `PaperLib.WordMorphism.IsProlongable.fixedPoint_blockOffset`,
  `PaperLib.WordMorphism.IsProlongable.fixedPoint_pow_blockOffset`,
  `PaperLib.WordMorphism.IsProlongable.exists_fixedPoint_pow_blockOffset`,
  `PaperLib.WordMorphism.IsProlongable.isFactorOfInf_iff_exists_iterWord`,
  `PaperLib.WordMorphism.IsProlongable.expand_isFactorOfInf`,
  `PaperLib.WordMorphism.IsProlongable.isFactorOfInf_of_infix_expand_factor`,
  `PaperLib.WordMorphism.IsProlongable.exists_factor_infix_expand`: prolongability, power
  stability, fixed-point self-similarity, and factor closure/reduction.
- `PaperLib.List.fiberPos₀`, `PaperLib.List.fiberPos₁`, `PaperLib.List.diagWord₀`,
  `PaperLib.List.diagWord₁`, `PaperLib.List.mem_fiberPos₀_add_iff`,
  `PaperLib.List.fiberPos₀_add_eq`, `PaperLib.List.mem_fiberPos₁_add_iff`,
  `PaperLib.List.fiberPos₁_add_eq`, `PaperLib.List.one_notMem_fiberPos₁_add`: letter-fiber
  position sets, antidiagonal words, and pointwise sumset bridges.
- `PaperLib.WordMorphism.periodDoubling`, `PaperLib.WordMorphism.erasingHalf`,
  `PaperLib.WordMorphism.flipDouble`: concrete positive and hypothesis-sharpness witnesses.

## References

* F. Michel Dekking, *Sumsets and fixed points of substitutions*, arXiv:2105.04959 (2021)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.WordMorphism

open _root_.WordMorphism

section AlgebraAndIterates

variable {α : Type u} {β : Type v}

/-- Distributivity of `φ.expand` over `List.flatMap`. -/
lemma expand_flatMap (φ : WordMorphism α) (l : List β) (f : β → List α) :
    φ.expand (l.flatMap f) = l.flatMap (fun x ↦ φ.expand (f x)) := by
  simp only [expand_def, List.flatMap_assoc]

/-- The length of `φ.expand w` equals the sum of `(φ.mapLetter a).length` over `a` in `w`. -/
lemma length_expand (φ : WordMorphism α) (w : List α) :
    (φ.expand w).length = (w.map (fun a ↦ (φ.mapLetter a).length)).sum := by
  simp only [expand_def, List.length_flatMap]

/-- Non-erasing morphisms never decrease word length. -/
lemma length_le_length_expand (φ : WordMorphism α) (hne : ∀ a : α, φ.mapLetter a ≠ [])
    (w : List α) : w.length ≤ (φ.expand w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : 1 ≤ (φ.mapLetter a).length := List.length_pos_of_ne_nil (hne a)
    simp only [expand_cons, List.length_append, List.length_cons]
    omega

/-- Expansion under the `n`-fold power `φ.pow n` expands each letter `a` by `φ.iterWord a n`. -/
lemma expand_pow_eq_flatMap (φ : WordMorphism α) (w : List α) (n : ℕ) :
    (φ.pow n).expand w = w.flatMap (φ.iterWord · n) := by
  rw [expand_def]
  congr 1
  funext a
  exact (φ.iterWord_eq_mapLetter_pow a n).symm

/-- Iterated expansion `φ.expand^[n] w` expands each letter `a` of `w` by `φ.iterWord a n`. -/
lemma expand_iterate_eq (φ : WordMorphism α) (w : List α) (n : ℕ) :
    φ.expand^[n] w = w.flatMap (φ.iterWord · n) := by
  rw [← expand_pow, expand_pow_eq_flatMap]

/-- Iterating `φ.expand` `n` times on `[a]` produces `φ.iterWord a n`. -/
lemma expand_iterate_singleton (φ : WordMorphism α) (a : α) (n : ℕ) :
    φ.expand^[n] [a] = φ.iterWord a n := by
  rw [expand_iterate_eq, List.flatMap_singleton]

/-- Semigroup law for iterates: `φ.iterWord a (m + n)` expands each letter of `φ.iterWord a m` by
`φ.iterWord · n`. -/
lemma iterWord_add (φ : WordMorphism α) (a : α) (m n : ℕ) :
    φ.iterWord a (m + n) = (φ.iterWord a m).flatMap (φ.iterWord · n) := by
  induction n with
  | zero => simp only [Nat.add_zero, iterWord_zero, List.flatMap_singleton']
  | succ n ih =>
    rw [← Nat.add_assoc, iterWord_succ, ih, expand_flatMap]
    congr 1
    funext x
    exact (iterWord_succ φ x n).symm

/-- Applying `φ` once before `n` iterations expands `φ.mapLetter a` by `φ.iterWord · n`. -/
lemma iterWord_succ_apply (φ : WordMorphism α) (a : α) (n : ℕ) :
    φ.iterWord a (n + 1) = (φ.mapLetter a).flatMap (φ.iterWord · n) := by
  rw [Nat.add_comm, iterWord_add, iterWord_one]

/-- Iterating the `K`-th power `φ.pow K` `n` times equals `φ.iterWord a (n * K)`. -/
lemma iterWord_pow (φ : WordMorphism α) (a : α) (K n : ℕ) :
    (φ.pow K).iterWord a n = φ.iterWord a (n * K) := by
  rw [iterWord_eq_mapLetter_pow, ← pow_mul, Nat.mul_comm K n, ← iterWord_eq_mapLetter_pow]

end AlgebraAndIterates

section BlockOffset

variable {α : Type u}

/-- Starting index in `φ.expand u` of the image block coming from position `m` of `u`. -/
def blockOffset (φ : WordMorphism α) (u : List α) (m : ℕ) : ℕ :=
  (φ.expand (u.take m)).length

/-- Definitional unfolding of `blockOffset`. -/
lemma blockOffset_def (φ : WordMorphism α) (u : List α) (m : ℕ) :
    blockOffset φ u m = (φ.expand (u.take m)).length := by rfl

/-- The initial block offset at index `0` is `0`. -/
@[simp, grind =]
lemma blockOffset_zero (φ : WordMorphism α) (u : List α) : blockOffset φ u 0 = 0 := by
  simp only [blockOffset_def, List.take_zero, expand_nil, List.length_nil]

/-- Step recurrence for `blockOffset` at an in-bounds index `m < u.length`. -/
lemma blockOffset_succ_of_lt (φ : WordMorphism α) {u : List α} {m : ℕ} (hm : m < u.length) :
    blockOffset φ u (m + 1) = blockOffset φ u m + (φ.mapLetter u[m]).length := by
  rw [blockOffset_def, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
    expand_append, expand_singleton, List.length_append, blockOffset_def]

/-- `blockOffset φ u` is monotone in the block index `m`. -/
lemma blockOffset_mono (φ : WordMorphism α) (u : List α) : Monotone (blockOffset φ u) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  by_cases hm : m < u.length
  · rw [blockOffset_succ_of_lt φ hm]
    exact Nat.le_add_right _ _
  · rw [blockOffset_def, List.take_of_length_le (by omega),
      blockOffset_def, List.take_of_length_le (by omega)]

/-- Every block offset in `u` is bounded above by `(φ.expand u).length`. -/
lemma blockOffset_le_length_expand (φ : WordMorphism α) (u : List α) (m : ℕ) :
    blockOffset φ u m ≤ (φ.expand u).length :=
  (φ.expand_prefix_of_prefix (List.take_prefix m u)).length_le

/-- Beyond `u.length`, `blockOffset φ u m` stabilizes at `(φ.expand u).length`. -/
lemma blockOffset_eq_length_expand_of_le (φ : WordMorphism α) {u : List α} {m : ℕ}
    (hm : u.length ≤ m) : blockOffset φ u m = (φ.expand u).length := by
  rw [blockOffset_def, List.take_of_length_le hm]

private lemma expand_split_at (φ : WordMorphism α) {u : List α} {m : ℕ} (hm : m < u.length) :
    φ.expand u = φ.expand (u.take m) ++ φ.mapLetter u[m] ++ φ.expand (u.drop (m + 1)) := by
  conv_lhs => rw [← List.take_append_drop m u, List.drop_eq_getElem_cons hm]
  simp only [expand_append, expand_cons, List.append_assoc]

/-- Adding an intra-block offset `r < (φ.mapLetter u[m]).length` stays below
`(φ.expand u).length`. -/
lemma blockOffset_add_lt_length_expand (φ : WordMorphism α) {u : List α} {m r : ℕ}
    (hm : m < u.length) (hr : r < (φ.mapLetter u[m]).length) :
    blockOffset φ u m + r < (φ.expand u).length := by
  rw [expand_split_at φ hm, blockOffset_def]
  simp only [List.length_append]
  omega

/-- Exact block-offset indexing: inside block `m` at local offset `r`, `(φ.expand u)` equals
`(φ.mapLetter u[m])[r]`. -/
theorem getElem_blockOffset (φ : WordMorphism α) (u : List α) {m r : ℕ}
    (hm : m < u.length) (hr : r < (φ.mapLetter u[m]).length) :
    (φ.expand u)[blockOffset φ u m + r]'(blockOffset_add_lt_length_expand φ hm hr) =
      (φ.mapLetter u[m])[r] := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem (blockOffset_add_lt_length_expand φ hm hr),
    ← List.getElem?_eq_getElem hr, expand_split_at φ hm, List.append_assoc,
    List.getElem?_append_right (by rw [blockOffset_def]; omega),
    show blockOffset φ u m + r - (φ.expand (u.take m)).length = r by rw [blockOffset_def]; omega,
    List.getElem?_append_left hr]

/-- Inverse block-offset decomposition: every position `k < (φ.expand u).length` identifies a
block `m < u.length` and intra-block offset `r < (φ.mapLetter u[m]).length`. -/
theorem exists_blockOffset_eq_of_lt_length_expand (φ : WordMorphism α) {u : List α} {k : ℕ}
    (hk : k < (φ.expand u).length) :
    ∃ (m : ℕ) (hm : m < u.length) (r : ℕ) (hr : r < (φ.mapLetter u[m]).length),
      k = blockOffset φ u m + r ∧ (φ.expand u)[k] = (φ.mapLetter u[m])[r] := by
  induction u generalizing k with
  | nil => simp at hk
  | cons a u ih =>
    simp only [expand_cons, List.length_append] at hk
    by_cases hlt : k < (φ.mapLetter a).length
    · refine ⟨0, Nat.zero_lt_succ u.length, k, hlt,
        by simp only [blockOffset_zero, Nat.zero_add],
        by simp only [expand_cons, List.getElem_append_left hlt, List.getElem_cons_zero]⟩
    · obtain ⟨m', hm', r, hr, hkeq, hget⟩ :=
        ih (by omega : k - (φ.mapLetter a).length < (φ.expand u).length)
      have hbo : blockOffset φ (a :: u) (m' + 1) = (φ.mapLetter a).length + blockOffset φ u m' := by
        simp only [blockOffset_def, List.take_succ_cons, expand_cons, List.length_append]
      exact ⟨m' + 1, Nat.succ_lt_succ hm', r, hr, by omega, by
        simpa only [expand_cons, List.getElem_append_right (Nat.le_of_not_lt hlt),
          List.getElem_cons_succ] using hget⟩

private lemma blockOffset_sub_blockOffset_ge_of_ne_nil (φ : WordMorphism α)
    (hne : ∀ a : α, φ.mapLetter a ≠ []) {u : List α} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ u.length) :
    j - i ≤ blockOffset φ u j - blockOffset φ u i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij' ih =>
    have h1 := ih (Nat.le_of_succ_le hj)
    have hmono := blockOffset_mono φ u hij'
    have h2 : blockOffset φ u j + 1 ≤ blockOffset φ u (j + 1) := by
      rw [blockOffset_succ_of_lt φ hj]
      exact Nat.add_le_add_left (List.length_pos_of_ne_nil (hne u[j])) _
    omega

end BlockOffset

section ProlongableExtensions

variable {α : Type u}

/-- A non-erasing morphism with `[a₀] <+: φ.mapLetter a₀` and `2 ≤ (φ.mapLetter a₀).length`
produces strictly increasing iterate lengths `n < (φ.iterWord a₀ n).length`. -/
lemma lt_length_iterWord_of_nonerasing (φ : WordMorphism α) {a₀ : α}
    (hpref : [a₀] <+: φ.mapLetter a₀) (hlen : 2 ≤ (φ.mapLetter a₀).length)
    (hne : ∀ a : α, φ.mapLetter a ≠ []) (n : ℕ) : n < (φ.iterWord a₀ n).length := by
  induction n with
  | zero => simp only [iterWord_zero, List.length_singleton, Nat.zero_lt_one]
  | succ n ih =>
    have hpref_n : [a₀] <+: φ.iterWord a₀ n := by
      clear ih hlen hne
      induction n with
      | zero => simp only [iterWord_zero, List.prefix_rfl]
      | succ n ih_n =>
        rw [iterWord_succ]
        exact hpref.trans (by simpa only [expand_singleton] using φ.expand_prefix_of_prefix ih_n)
    obtain ⟨t, ht⟩ := hpref_n
    have hlen_t : (φ.iterWord a₀ n).length = t.length + 1 := by
      rw [← ht, List.singleton_append, List.length_cons]
    have hle_exp : t.length ≤ (φ.expand t).length := length_le_length_expand φ hne t
    have hstep :
        (φ.iterWord a₀ (n + 1)).length = (φ.mapLetter a₀).length + (φ.expand t).length := by
      rw [iterWord_succ, ← ht, List.singleton_append, expand_cons, List.length_append]
    omega

/-- Sufficient condition for prolongability: fixed prefix `[a₀] <+: φ.mapLetter a₀`,
`2 ≤ (φ.mapLetter a₀).length`, and no erased letters. -/
theorem IsProlongable.of_nonerasing {φ : WordMorphism α} {a₀ : α}
    (hpref : [a₀] <+: φ.mapLetter a₀) (hlen : 2 ≤ (φ.mapLetter a₀).length)
    (hne : ∀ a : α, φ.mapLetter a ≠ []) : φ.IsProlongable a₀ :=
  ⟨hpref, fun k ↦ ⟨k, lt_length_iterWord_of_nonerasing φ hpref hlen hne k⟩⟩

/-- Any positive power `φ.pow K` (`0 < K`) of a morphism prolongable at `a₀` is again prolongable
at `a₀`. -/
theorem IsProlongable.pow {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) {K : ℕ}
    (hK : 0 < K) : (φ.pow K).IsProlongable a₀ := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [← iterWord_eq_mapLetter_pow]
    simpa only [iterWord_zero] using hφ.iterWord_isPrefix_of_le (Nat.zero_le K)
  · obtain ⟨n, hn⟩ := hφ.2 k
    refine ⟨n, ?_⟩
    rw [iterWord_pow]
    have hpref : φ.iterWord a₀ n <+: φ.iterWord a₀ (n * K) :=
      hφ.iterWord_isPrefix_of_le (Nat.le_mul_of_pos_right n hK)
    exact lt_of_lt_of_le hn hpref.length_le

/-- Positive powers `φ.pow K` (`0 < K`) share the same infinite fixed point as `φ`. -/
theorem fixedPoint_pow_eq {φ : WordMorphism α} {a₀ : α} (hφ : φ.IsProlongable a₀) {K : ℕ}
    (hK : 0 < K) : (φ.pow K).fixedPoint (IsProlongable.pow hφ hK) = φ.fixedPoint hφ := by
  have hpow := IsProlongable.pow hφ hK
  rw [eq_fixedPoint_iff hφ]
  intro n
  have hpref_n : φ.iterWord a₀ n <+: φ.iterWord a₀ (n * K) :=
    hφ.iterWord_isPrefix_of_le (Nat.le_mul_of_pos_right n hK)
  have heq : List.infPrefix ((φ.pow K).fixedPoint hpow) ((φ.pow K).iterWord a₀ n).length =
      (φ.pow K).iterWord a₀ n := infPrefix_fixedPoint_iterWord hpow n
  rw [iterWord_pow] at heq
  have htake := congrArg (List.take (φ.iterWord a₀ n).length) heq
  rcases hpref_n with ⟨t, ht⟩
  have hlen_le : (φ.iterWord a₀ n).length ≤ (φ.iterWord a₀ (n * K)).length := by
    rw [← ht, List.length_append]
    omega
  rw [List.infPrefix_take, Nat.min_eq_left hlen_le] at htake
  conv_rhs at htake => rw [← ht, List.take_left]
  exact htake

/-- `φ.iterWord a₀ n` is a prefix of `List.infPrefix (φ.fixedPoint hφ) m` whenever
`(φ.iterWord a₀ n).length ≤ m`. -/
lemma IsProlongable.iterWord_isPrefix_infPrefix {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {n m : ℕ} (hm : (φ.iterWord a₀ n).length ≤ m) :
    φ.iterWord a₀ n <+: List.infPrefix (φ.fixedPoint hφ) m := by
  rw [← infPrefix_fixedPoint_iterWord hφ n]
  exact List.infPrefix_prefix_of_le hm

/-- `List.infPrefix (φ.fixedPoint hφ) m` is a prefix of `φ.iterWord a₀ n` whenever
`m ≤ (φ.iterWord a₀ n).length`. -/
lemma IsProlongable.infPrefix_isPrefix_iterWord {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {n m : ℕ} (hm : m ≤ (φ.iterWord a₀ n).length) :
    List.infPrefix (φ.fixedPoint hφ) m <+: φ.iterWord a₀ n := by
  rw [← infPrefix_fixedPoint_iterWord hφ n]
  exact List.infPrefix_prefix_of_le hm

private lemma eq_infPrefix_of_isPrefix_infPrefix {u : List α} {w : ℕ → α} {L : ℕ}
    (h : u <+: List.infPrefix w L) : u = List.infPrefix w u.length := by
  rcases h with ⟨t, ht⟩
  have hlen : u.length ≤ L := by
    have := congrArg List.length ht
    simp only [List.length_append, List.length_infPrefix] at this
    omega
  simpa only [List.take_left, List.infPrefix_take, Nat.min_eq_left hlen] using
    congrArg (List.take u.length) ht

/-- Fixed-point self-similarity on iterate-length prefixes. -/
theorem IsProlongable.expand_infPrefix_eq {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (n : ℕ) :
    φ.expand (List.infPrefix (φ.fixedPoint hφ) (φ.iterWord a₀ n).length) =
      List.infPrefix (φ.fixedPoint hφ) (φ.iterWord a₀ (n + 1)).length := by
  rw [infPrefix_fixedPoint_iterWord hφ n, infPrefix_fixedPoint_iterWord hφ (n + 1), iterWord_succ]

/-- Expanding any finite prefix of `φ.fixedPoint hφ` yields the prefix of its expanded length. -/
theorem IsProlongable.expand_infPrefix_eq_infPrefix {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) :
    φ.expand (List.infPrefix (φ.fixedPoint hφ) m) =
      List.infPrefix (φ.fixedPoint hφ) (φ.expand (List.infPrefix (φ.fixedPoint hφ) m)).length := by
  obtain ⟨n, hn⟩ := hφ.2 m
  have hpref : φ.expand (List.infPrefix (φ.fixedPoint hφ) m) <+:
      List.infPrefix (φ.fixedPoint hφ) (φ.iterWord a₀ (n + 1)).length := by
    rw [infPrefix_fixedPoint_iterWord hφ (n + 1), iterWord_succ]
    exact φ.expand_prefix_of_prefix (IsProlongable.infPrefix_isPrefix_iterWord hφ hn.le)
  exact eq_infPrefix_of_isPrefix_infPrefix hpref

/-- Every `φ.expand (List.infPrefix (φ.fixedPoint hφ) m)` is a prefix of `φ.fixedPoint hφ`. -/
theorem IsProlongable.expand_infPrefix_isPrefix {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) :
    φ.expand (List.infPrefix (φ.fixedPoint hφ) m) <+:
      List.infPrefix (φ.fixedPoint hφ) (φ.expand (List.infPrefix (φ.fixedPoint hφ) m)).length := by
  rw [← IsProlongable.expand_infPrefix_eq_infPrefix hφ m]

/-- Iterating `φ.expand^[r]` on any finite prefix of `φ.fixedPoint hφ` produces the prefix of its
resulting length. -/
theorem IsProlongable.expand_iterate_infPrefix_eq {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (r m : ℕ) :
    φ.expand^[r] (List.infPrefix (φ.fixedPoint hφ) m) =
      List.infPrefix (φ.fixedPoint hφ)
        (φ.expand^[r] (List.infPrefix (φ.fixedPoint hφ) m)).length := by
  induction r with
  | zero => simp only [Function.iterate_zero, id_eq, List.length_infPrefix]
  | succ r ih =>
    have hstep := IsProlongable.expand_infPrefix_eq_infPrefix hφ
      (φ.expand^[r] (List.infPrefix (φ.fixedPoint hφ) m)).length
    rw [Function.iterate_succ_apply', ih]
    exact hstep

/-- Every `r`-fold expansion `φ.expand^[r] (List.infPrefix (φ.fixedPoint hφ) m)` is a prefix of
`φ.fixedPoint hφ`. -/
theorem IsProlongable.expand_iterate_infPrefix_isPrefix {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (r m : ℕ) :
    φ.expand^[r] (List.infPrefix (φ.fixedPoint hφ) m) <+:
      List.infPrefix (φ.fixedPoint hφ)
        (φ.expand^[r] (List.infPrefix (φ.fixedPoint hφ) m)).length := by
  rw [← IsProlongable.expand_iterate_infPrefix_eq hφ r m]

/-- Exact block-offset equation for the infinite fixed point: the image block `φ.mapLetter (w m)`
occurs in `w := φ.fixedPoint hφ` starting at `(φ.expand (List.infPrefix w m)).length`. -/
theorem IsProlongable.fixedPoint_blockOffset {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m r : ℕ) (hr : r < (φ.mapLetter (φ.fixedPoint hφ m)).length) :
    φ.fixedPoint hφ ((φ.expand (List.infPrefix (φ.fixedPoint hφ) m)).length + r) =
      (φ.mapLetter (φ.fixedPoint hφ m))[r] := by
  let u := List.infPrefix (φ.fixedPoint hφ) (m + 1)
  have hm : m < u.length := by simp only [u, List.length_infPrefix, Nat.lt_succ_self]
  have hum : u[m] = φ.fixedPoint hφ m := by simp only [u, List.getElem_infPrefix]
  have hbo : blockOffset φ u m = (φ.expand (List.infPrefix (φ.fixedPoint hφ) m)).length := by
    simp only [blockOffset_def, u, List.infPrefix_take, Nat.min_eq_left (Nat.le_succ m)]
  have hr' : r < (φ.mapLetter u[m]).length := by simpa only [hum] using hr
  have hlt := blockOffset_add_lt_length_expand φ hm hr'
  have hq := congrArg (·[blockOffset φ u m + r]?)
    (IsProlongable.expand_infPrefix_eq_infPrefix hφ (m + 1))
  rw [List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem (by simpa only [List.length_infPrefix] using hlt),
    Option.some_inj, List.getElem_infPrefix] at hq
  rw [← hbo, ← hq, getElem_blockOffset φ u hm hr']
  simp only [hum]

/-- One-dimensional `K`-step block-offset identity: for `0 < K`, the `K`-th iterate block
`φ.iterWord (w m) K` occurs in `w := φ.fixedPoint hφ` starting at
`((φ.pow K).expand (List.infPrefix w m)).length`. -/
theorem IsProlongable.fixedPoint_pow_blockOffset {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {K : ℕ} (hK : 0 < K) (m r : ℕ)
    (hr : r < (φ.iterWord (φ.fixedPoint hφ m) K).length) :
    φ.fixedPoint hφ (((φ.pow K).expand (List.infPrefix (φ.fixedPoint hφ) m)).length + r) =
      (φ.iterWord (φ.fixedPoint hφ m) K)[r] := by
  have hpow := IsProlongable.pow hφ hK
  have hfp : (φ.pow K).fixedPoint hpow = φ.fixedPoint hφ := fixedPoint_pow_eq hφ hK
  have hr' : r < ((φ.pow K).mapLetter ((φ.pow K).fixedPoint hpow m)).length := by
    simpa only [hfp, ← iterWord_eq_mapLetter_pow] using hr
  have hr'' : r < ((φ.pow K).mapLetter (φ.fixedPoint hφ m)).length := by
    simpa only [← iterWord_eq_mapLetter_pow] using hr
  have hblk := IsProlongable.fixedPoint_blockOffset hpow m r hr'
  simp only [hfp] at hblk
  rw [hblk, ← Option.some_inj, ← List.getElem?_eq_getElem hr'',
    ← List.getElem?_eq_getElem hr, ← iterWord_eq_mapLetter_pow]

/-- Every coordinate `y : ℕ` decomposes into a `K`-step block offset
`((φ.pow K).expand (List.infPrefix w m)).length + r` with `r < (φ.iterWord (w m) K).length`. -/
theorem IsProlongable.exists_fixedPoint_pow_blockOffset {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {K : ℕ} (hK : 0 < K) (y : ℕ) :
    ∃ m r : ℕ, r < (φ.iterWord (φ.fixedPoint hφ m) K).length ∧
      y = ((φ.pow K).expand (List.infPrefix (φ.fixedPoint hφ) m)).length + r := by
  have hpow := IsProlongable.pow hφ hK
  have hfp : (φ.pow K).fixedPoint hpow = φ.fixedPoint hφ := fixedPoint_pow_eq hφ hK
  obtain ⟨n, hn⟩ := hpow.2 y
  cases n with
  | zero =>
    have hy0 : y = 0 := by simp only [iterWord_zero, List.length_singleton] at hn; omega
    obtain ⟨t, ht⟩ := hpow.1
    have hpos : 0 < (φ.iterWord (φ.fixedPoint hφ 0) K).length := by
      rw [fixedPoint_zero hφ, iterWord_eq_mapLetter_pow, ← ht, List.singleton_append,
        List.length_cons]
      exact Nat.zero_lt_succ t.length
    exact ⟨0, 0, hpos, by
      simp only [hy0, List.infPrefix_zero, expand_nil, List.length_nil, Nat.add_zero]⟩
  | succ n' =>
    rw [iterWord_succ] at hn
    obtain ⟨m, hm, r, hr, hy, _⟩ := exists_blockOffset_eq_of_lt_length_expand (φ.pow K) hn
    let u := (φ.pow K).iterWord a₀ n'
    have hu_pref : u = List.infPrefix (φ.fixedPoint hφ) u.length := by
      simpa only [hfp] using (infPrefix_fixedPoint_iterWord hpow n').symm
    have hbo : blockOffset (φ.pow K) u m =
        ((φ.pow K).expand (List.infPrefix (φ.fixedPoint hφ) m)).length := by
      rw [blockOffset_def]
      conv_lhs => rw [hu_pref, List.infPrefix_take, Nat.min_eq_left hm.le]
    have hum : u[m] = φ.fixedPoint hφ m := by
      rw [← hfp]
      exact getElem_iterWord_eq_fixedPoint hpow n' hm
    rw [hum, ← iterWord_eq_mapLetter_pow] at hr
    exact ⟨m, r, hr, by rw [hy, hbo]⟩

/-- A finite word is a `List.IsFactorOfInf` factor of `φ.fixedPoint hφ` iff it is an infix of
some iterate `φ.iterWord a₀ n`. -/
theorem IsProlongable.isFactorOfInf_iff_exists_iterWord {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {u : List α} :
    u.IsFactorOfInf (φ.fixedPoint hφ) ↔ ∃ n : ℕ, u <:+: φ.iterWord a₀ n := by
  rw [List.isFactorOfInf_iff_exists_infix_infPrefix]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ := hφ.2 m
    exact ⟨n, hm.trans (IsProlongable.infPrefix_isPrefix_iterWord hφ hn.le).isInfix⟩
  · rintro ⟨n, hn⟩
    exact ⟨(φ.iterWord a₀ n).length, by rwa [infPrefix_fixedPoint_iterWord hφ n]⟩

/-- The factor language of `φ.fixedPoint hφ` is closed under `φ.expand`. -/
theorem IsProlongable.expand_isFactorOfInf {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {u : List α} (hu : u.IsFactorOfInf (φ.fixedPoint hφ)) :
    (φ.expand u).IsFactorOfInf (φ.fixedPoint hφ) := by
  obtain ⟨n, hn⟩ := IsProlongable.isFactorOfInf_iff_exists_iterWord hφ |>.mp hu
  exact IsProlongable.isFactorOfInf_iff_exists_iterWord hφ |>.mpr
    ⟨n + 1, by rw [iterWord_succ]; exact φ.expand_infix_of_infix hn⟩

/-- Every infix of `φ.expand u` for a factor `u` of `φ.fixedPoint hφ` is again a factor. -/
theorem IsProlongable.isFactorOfInf_of_infix_expand_factor {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {u v : List α} (hu : u.IsFactorOfInf (φ.fixedPoint hφ))
    (hv : v <:+: φ.expand u) : v.IsFactorOfInf (φ.fixedPoint hφ) :=
  (IsProlongable.expand_isFactorOfInf hφ hu).of_infix hv

/-- Unbounded preimage lemma: every factor `v` of `φ.fixedPoint hφ` occurs in `φ.expand u` for
some factor `u` of `φ.fixedPoint hφ`. -/
theorem IsProlongable.exists_factor_infix_expand_unbounded {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {v : List α} (hv : v.IsFactorOfInf (φ.fixedPoint hφ)) :
    ∃ u : List α, u.IsFactorOfInf (φ.fixedPoint hφ) ∧ v <:+: φ.expand u := by
  obtain ⟨n, hn⟩ := IsProlongable.isFactorOfInf_iff_exists_iterWord hφ |>.mp hv
  exact ⟨φ.iterWord a₀ n,
    IsProlongable.isFactorOfInf_iff_exists_iterWord hφ |>.mpr ⟨n, List.infix_rfl⟩,
    hn.trans (by rw [← iterWord_succ]; exact (hφ.iterWord_isPrefix_succ n).isInfix)⟩

private lemma infix_of_append_eq_bounds {A B C s v t : List α}
    (heq : A ++ B ++ C = s ++ v ++ t) (h1 : A.length ≤ s.length)
    (h2 : s.length + v.length ≤ A.length + B.length) : v <:+: B := by
  have heq' : A ++ (B ++ C) = s ++ (v ++ t) := by simpa only [List.append_assoc] using heq
  have hdrop := congrArg (List.drop A.length) heq'
  rw [List.drop_left, List.drop_append, Nat.sub_eq_zero_of_le h1, List.drop_zero] at hdrop
  have htake := congrArg (List.take B.length) hdrop
  have hlen_sv : (s.drop A.length ++ v).length ≤ B.length := by
    simp only [List.length_append, List.length_drop]
    omega
  rw [List.take_left, ← List.append_assoc (s.drop A.length) v t,
    List.take_append, List.take_of_length_le hlen_sv] at htake
  exact ⟨s.drop A.length, t.take (B.length - (s.drop A.length ++ v).length), htake.symm⟩

/-- For a non-erasing prolongable morphism `φ`, every factor `v` of `φ.fixedPoint hφ` is an infix
of `φ.expand u` for some factor `u` of `φ.fixedPoint hφ` with `u.length ≤ v.length`. -/
theorem IsProlongable.exists_factor_infix_expand {φ : WordMorphism α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (hne : ∀ a : α, φ.mapLetter a ≠ []) {v : List α}
    (hv : v.IsFactorOfInf (φ.fixedPoint hφ)) :
    ∃ u : List α, u.length ≤ v.length ∧ u.IsFactorOfInf (φ.fixedPoint hφ) ∧
      v <:+: φ.expand u := by
  by_cases hvnil : v = []
  · subst hvnil
    exact ⟨[], le_rfl, List.isFactorOfInf_nil _, List.nil_infix⟩
  · have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hvnil
    obtain ⟨U, hU_fac, s, t, hst⟩ := IsProlongable.exists_factor_infix_expand_unbounded hφ hv
    have hk₁ : s.length < (φ.expand U).length := by
      rw [← hst]
      simp only [List.length_append]
      omega
    have hk₂ : s.length + v.length - 1 < (φ.expand U).length := by
      rw [← hst]
      simp only [List.length_append]
      omega
    obtain ⟨m₁, hm₁, r₁, hr₁, hs₁, _⟩ := exists_blockOffset_eq_of_lt_length_expand φ hk₁
    obtain ⟨m₂, hm₂, r₂, hr₂, hs₂, _⟩ := exists_blockOffset_eq_of_lt_length_expand φ hk₂
    have hbo₁ : s.length < blockOffset φ U (m₁ + 1) := by
      rw [blockOffset_succ_of_lt φ hm₁]
      omega
    have hbo₂ : s.length + v.length ≤ blockOffset φ U (m₂ + 1) := by
      rw [blockOffset_succ_of_lt φ hm₂]
      omega
    have hm₁₂ : m₁ ≤ m₂ := by
      by_contra hlt
      have hle := blockOffset_mono φ U (show m₂ + 1 ≤ m₁ by omega)
      omega
    let u := (U.drop m₁).take (m₂ + 1 - m₁)
    have htake_eq : U.take m₁ ++ u = U.take (m₂ + 1) := by
      rw [← List.take_append_drop m₁ (U.take (m₂ + 1))]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (by omega)]
      · simp only [u, List.drop_take]
    have hU_split : U.take m₁ ++ u ++ U.drop (m₂ + 1) = U := by
      rw [htake_eq, List.take_append_drop]
    have hlen_app : (φ.expand (U.take m₁)).length + (φ.expand u).length =
        (φ.expand (U.take (m₂ + 1))).length := by
      rw [← List.length_append, ← φ.expand_append, htake_eq]
    have hv_inf : v <:+: φ.expand u := infix_of_append_eq_bounds
      (by rw [← φ.expand_append, ← φ.expand_append, hU_split, ← hst])
      (by rw [← blockOffset_def]; omega) (by rw [hlen_app, ← blockOffset_def]; exact hbo₂)
    have hu_len : u.length ≤ v.length := by
      have hulen : u.length = m₂ + 1 - m₁ := by
        simp only [u, List.length_take, List.length_drop]
        omega
      rcases eq_or_lt_of_le hm₁₂ with rfl | hlt
      · omega
      · have hmono := blockOffset_mono φ U (show m₁ + 1 ≤ m₂ by omega)
        have hgap := blockOffset_sub_blockOffset_ge_of_ne_nil φ hne
          (show m₁ + 1 ≤ m₂ by omega) hm₂.le
        omega
    exact ⟨u, hu_len, hU_fac.of_infix ⟨U.take m₁, U.drop (m₂ + 1), hU_split⟩, hv_inf⟩

end ProlongableExtensions

end PaperLib.WordMorphism

namespace PaperLib.List

open _root_.List

section FiberAndDiagonal

variable {α : Type u} {γ : Type*}

/-- The 0-based position fiber `{k : ℕ | w k = c}` of a letter `c : α` in `w : ℕ → α`. -/
def fiberPos₀ (w : ℕ → α) (c : α) : Set ℕ := {k : ℕ | w k = c}

/-- Definitional unfolding of `fiberPos₀`. -/
lemma fiberPos₀_def (w : ℕ → α) (c : α) : fiberPos₀ w c = {k : ℕ | w k = c} := by rfl

/-- Membership in `fiberPos₀ w c`: `k ∈ fiberPos₀ w c` iff `w k = c`. -/
@[simp, grind =] lemma mem_fiberPos₀ {w : ℕ → α} {c : α} {k : ℕ} :
    k ∈ fiberPos₀ w c ↔ w k = c := Iff.rfl

/-- The 1-based position fiber `{k : ℕ | 1 ≤ k ∧ w (k - 1) = c}` of `c : α` in `w : ℕ → α`. -/
def fiberPos₁ (w : ℕ → α) (c : α) : Set ℕ := {k : ℕ | 1 ≤ k ∧ w (k - 1) = c}

/-- Definitional unfolding of `fiberPos₁`. -/
lemma fiberPos₁_def (w : ℕ → α) (c : α) :
    fiberPos₁ w c = {k : ℕ | 1 ≤ k ∧ w (k - 1) = c} := by rfl

/-- Membership in `fiberPos₁ w c`: `k ∈ fiberPos₁ w c` iff `1 ≤ k` and `w (k - 1) = c`. -/
@[simp, grind =] lemma mem_fiberPos₁ {w : ℕ → α} {c : α} {k : ℕ} :
    k ∈ fiberPos₁ w c ↔ 1 ≤ k ∧ w (k - 1) = c := Iff.rfl

/-- `0` never belongs to the 1-based position fiber `fiberPos₁ w c`. -/
lemma zero_notMem_fiberPos₁ (w : ℕ → α) (c : α) : 0 ∉ fiberPos₁ w c := by simp

/-- Shifted membership in `fiberPos₁ w c`: `k + 1 ∈ fiberPos₁ w c` iff `w k = c`. -/
lemma succ_mem_fiberPos₁ (w : ℕ → α) (c : α) (k : ℕ) :
    k + 1 ∈ fiberPos₁ w c ↔ w k = c := by
  simp only [mem_fiberPos₁, Nat.le_add_left, Nat.add_sub_cancel, true_and]

/-- The 0-based antidiagonal word `[M 0 (n - 1), ..., M (n - 1) 0]` of length `n` along
`i + j = n - 1` on a 2D array `M : ℕ → ℕ → γ`. -/
def diagWord₀ (M : ℕ → ℕ → γ) (n : ℕ) : List γ := (range n).map (fun i ↦ M i (n - 1 - i))

/-- Definitional unfolding of `diagWord₀`. -/
lemma diagWord₀_def (M : ℕ → ℕ → γ) (n : ℕ) :
    diagWord₀ M n = (range n).map (fun i ↦ M i (n - 1 - i)) := by rfl

/-- The 0-based antidiagonal word of length `0` is empty. -/
@[simp, grind =] lemma diagWord₀_zero (M : ℕ → ℕ → γ) : diagWord₀ M 0 = [] := by rfl

/-- The 0-based antidiagonal word of length `1` is `[M 0 0]`. -/
@[simp, grind =] lemma diagWord₀_one (M : ℕ → ℕ → γ) : diagWord₀ M 1 = [M 0 0] := by rfl

/-- The 0-based antidiagonal word `diagWord₀ M n` has length `n`. -/
@[simp, grind =] lemma length_diagWord₀ (M : ℕ → ℕ → γ) (n : ℕ) :
    (diagWord₀ M n).length = n := by simp only [diagWord₀_def, length_map, length_range]

/-- Indexing into `diagWord₀ M n` gives `M i (n - 1 - i)`. -/
@[simp, grind =] lemma getElem_diagWord₀ (M : ℕ → ℕ → γ) (n i : ℕ)
    (hi : i < (diagWord₀ M n).length) : (diagWord₀ M n)[i] = M i (n - 1 - i) := by
  simp only [diagWord₀_def, getElem_map, getElem_range]

/-- Membership in `diagWord₀ M n`: `z` occurs iff `∃ i < n, M i (n - 1 - i) = z`. -/
@[simp, grind =] lemma mem_diagWord₀ {M : ℕ → ℕ → γ} {n : ℕ} {z : γ} :
    z ∈ diagWord₀ M n ↔ ∃ i < n, M i (n - 1 - i) = z := by
  simp only [diagWord₀_def, mem_map, mem_range]

/-- The 1-based antidiagonal word `[M 0 (n - 2), ..., M (n - 2) 0]` of length `n - 1` along
`(i + 1) + (j + 1) = n` on a 2D array `M : ℕ → ℕ → γ`. -/
def diagWord₁ (M : ℕ → ℕ → γ) (n : ℕ) : List γ := (range (n - 1)).map (fun i ↦ M i (n - 2 - i))

/-- Definitional unfolding of `diagWord₁`. -/
lemma diagWord₁_def (M : ℕ → ℕ → γ) (n : ℕ) :
    diagWord₁ M n = (range (n - 1)).map (fun i ↦ M i (n - 2 - i)) := by rfl

/-- Relating 1-based and 0-based diagonals: `diagWord₁ M n = diagWord₀ M (n - 1)`. -/
lemma diagWord₁_eq_diagWord₀ (M : ℕ → ℕ → γ) (n : ℕ) :
    diagWord₁ M n = diagWord₀ M (n - 1) := by
  simp only [diagWord₁_def, diagWord₀_def]
  exact List.map_congr_left fun i _ ↦ by rw [show n - 1 - 1 - i = n - 2 - i by omega]

/-- The 1-based antidiagonal word at sum `0` is empty. -/
@[simp, grind =] lemma diagWord₁_zero (M : ℕ → ℕ → γ) : diagWord₁ M 0 = [] := by rfl

/-- The 1-based antidiagonal word at sum `1` is empty. -/
@[simp, grind =] lemma diagWord₁_one (M : ℕ → ℕ → γ) : diagWord₁ M 1 = [] := by rfl

/-- The 1-based antidiagonal word `diagWord₁ M n` has length `n - 1`. -/
@[simp, grind =] lemma length_diagWord₁ (M : ℕ → ℕ → γ) (n : ℕ) :
    (diagWord₁ M n).length = n - 1 := by simp only [diagWord₁_def, length_map, length_range]

/-- Indexing into `diagWord₁ M n` gives `M i (n - 2 - i)`. -/
@[simp, grind =] lemma getElem_diagWord₁ (M : ℕ → ℕ → γ) (n i : ℕ)
    (hi : i < (diagWord₁ M n).length) : (diagWord₁ M n)[i] = M i (n - 2 - i) := by
  simp only [diagWord₁_def, getElem_map, getElem_range]

/-- Membership in `diagWord₁ M n`: `z` occurs iff `∃ i < n - 1, M i (n - 2 - i) = z`. -/
@[simp, grind =] lemma mem_diagWord₁ {M : ℕ → ℕ → γ} {n : ℕ} {z : γ} :
    z ∈ diagWord₁ M n ↔ ∃ i < n - 1, M i (n - 2 - i) = z := by
  simp only [diagWord₁_def, mem_map, mem_range]

end FiberAndDiagonal

section Sumset

open scoped Pointwise

variable {α : Type u} {β : Type v}

/-- Sumset characterization for 0-based position fibers: `s ∈ fiberPos₀ x c₁ + fiberPos₀ y c₂` iff
`(c₁, c₂)` occurs on the 0-based antidiagonal `diagWord₀ (fun i j ↦ (x i, y j)) (s + 1)`. -/
theorem mem_fiberPos₀_add_iff (x : ℕ → α) (y : ℕ → β) (c₁ : α) (c₂ : β) (s : ℕ) :
    s ∈ fiberPos₀ x c₁ + fiberPos₀ y c₂ ↔
      (c₁, c₂) ∈ diagWord₀ (fun i j ↦ (x i, y j)) (s + 1) := by
  rw [Set.mem_add, mem_diagWord₀]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i j), ?_⟩
    rw [show i + j + 1 - 1 - i = j by omega, mem_fiberPos₀.mp hi, mem_fiberPos₀.mp hj]
  · rintro ⟨i, hi, hpair⟩
    rw [show s + 1 - 1 - i = s - i by omega] at hpair
    cases hpair
    exact ⟨i, rfl, s - i, rfl, by omega⟩

/-- Set identity bridging `fiberPos₀ x c₁ + fiberPos₀ y c₂` to `diagWord₀`. -/
theorem fiberPos₀_add_eq (x : ℕ → α) (y : ℕ → β) (c₁ : α) (c₂ : β) :
    fiberPos₀ x c₁ + fiberPos₀ y c₂ =
      {s : ℕ | (c₁, c₂) ∈ diagWord₀ (fun i j ↦ (x i, y j)) (s + 1)} := by
  ext s
  exact mem_fiberPos₀_add_iff x y c₁ c₂ s

/-- Sumset characterization for 1-based position fibers: `n ∈ fiberPos₁ x c₁ + fiberPos₁ y c₂` iff
`(c₁, c₂)` occurs on the 1-based antidiagonal `diagWord₁ (fun i j ↦ (x i, y j)) n`. -/
theorem mem_fiberPos₁_add_iff (x : ℕ → α) (y : ℕ → β) (c₁ : α) (c₂ : β) (n : ℕ) :
    n ∈ fiberPos₁ x c₁ + fiberPos₁ y c₂ ↔
      (c₁, c₂) ∈ diagWord₁ (fun i j ↦ (x i, y j)) n := by
  rw [Set.mem_add, mem_diagWord₁]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_fiberPos₁] at ha hb
    refine ⟨a - 1, by omega, ?_⟩
    rw [show a + b - 2 - (a - 1) = b - 1 by omega, ha.2, hb.2]
  · rintro ⟨i, hi, hpair⟩
    cases hpair
    refine ⟨i + 1, (succ_mem_fiberPos₁ x (x i) i).mpr rfl, n - 1 - i, ?_, by omega⟩
    rw [mem_fiberPos₁]
    exact ⟨by omega, by rw [show n - 1 - i - 1 = n - 2 - i by omega]⟩

/-- Set identity bridging `fiberPos₁ x c₁ + fiberPos₁ y c₂` to `diagWord₁` with `2 ≤ n`. -/
theorem fiberPos₁_add_eq (x : ℕ → α) (y : ℕ → β) (c₁ : α) (c₂ : β) :
    fiberPos₁ x c₁ + fiberPos₁ y c₂ =
      {n : ℕ | 2 ≤ n ∧ (c₁, c₂) ∈ diagWord₁ (fun i j ↦ (x i, y j)) n} := by
  ext n
  simp only [Set.mem_ofPred_eq, mem_fiberPos₁_add_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rcases mem_diagWord₁.mp h with ⟨i, hi, _⟩
  omega

/-- Sharpness threshold: `1` never belongs to `fiberPos₁ x c₁ + fiberPos₁ y c₂`. -/
theorem one_notMem_fiberPos₁_add (x : ℕ → α) (y : ℕ → β) (c₁ : α) (c₂ : β) :
    1 ∉ fiberPos₁ x c₁ + fiberPos₁ y c₂ := by
  rw [mem_fiberPos₁_add_iff, diagWord₁_one]
  exact _root_.List.not_mem_nil

end Sumset

end PaperLib.List

namespace PaperLib.WordMorphism

open _root_.WordMorphism

section Witnesses

open scoped Pointwise

/-- The binary period-doubling morphism (`false ↦ [false, true]`, `true ↦ [false, false]`). -/
def periodDoubling : WordMorphism Bool :=
  ⟨fun b ↦ if b then [false, false] else [false, true]⟩

/-- `periodDoubling` is prolongable at `false`. -/
theorem isProlongable_periodDoubling : periodDoubling.IsProlongable false := by
  refine IsProlongable.of_nonerasing (⟨[true], rfl⟩) (by decide) fun b ↦ ?_
  cases b <;> decide

/-- First 8 letters of the period-doubling fixed point: `0, 1, 0, 0, 0, 1, 0, 1`. -/
theorem infPrefix_periodDoubling_eight :
    List.infPrefix (periodDoubling.fixedPoint isProlongable_periodDoubling) 8 =
      [false, true, false, false, false, true, false, true] := by
  have hiter : periodDoubling.iterWord false 3 =
      [false, true, false, false, false, true, false, true] := by
    simp only [iterWord_def, pow_succ, pow_zero, comp_id, expand_def, periodDoubling]
    decide
  rw [← hiter]
  exact infPrefix_fixedPoint_iterWord isProlongable_periodDoubling 3

/-- Positive 0-based sumset witness: `1 ∈ fiberPos₀ w false + fiberPos₀ w true` via `diagWord₀`. -/
theorem one_mem_fiberPos₀_add_periodDoubling :
    1 ∈ PaperLib.List.fiberPos₀ (periodDoubling.fixedPoint isProlongable_periodDoubling) false +
      PaperLib.List.fiberPos₀ (periodDoubling.fixedPoint isProlongable_periodDoubling) true := by
  rw [PaperLib.List.mem_fiberPos₀_add_iff, PaperLib.List.mem_diagWord₀]
  have h0 : periodDoubling.fixedPoint isProlongable_periodDoubling 0 = false :=
    fixedPoint_zero isProlongable_periodDoubling
  have h1 : periodDoubling.fixedPoint isProlongable_periodDoubling 1 = true := by
    have hlt : 1 < (periodDoubling.iterWord false 1).length := by
      simp only [iterWord_one, periodDoubling]
      decide
    have heq := (getElem_iterWord_eq_fixedPoint isProlongable_periodDoubling 1 hlt).symm
    have hval : (periodDoubling.iterWord false 1)[1]'hlt = true := by rfl
    exact heq.trans hval
  exact ⟨0, by decide, by simp only [h0, h1]⟩

/-- Sharpness witness for 1-based sumsets: `1 ∉ fiberPos₁ w false + fiberPos₁ w true`. -/
theorem one_notMem_fiberPos₁_add_periodDoubling :
    1 ∉ PaperLib.List.fiberPos₁ (periodDoubling.fixedPoint isProlongable_periodDoubling) false +
      PaperLib.List.fiberPos₁ (periodDoubling.fixedPoint isProlongable_periodDoubling) true :=
  PaperLib.List.one_notMem_fiberPos₁_add _ _ false true

/-- Positive 1-based sumset witness: `3 ∈ fiberPos₁ w false + fiberPos₁ w true` via `diagWord₁`. -/
theorem three_mem_fiberPos₁_add_periodDoubling :
    3 ∈ PaperLib.List.fiberPos₁ (periodDoubling.fixedPoint isProlongable_periodDoubling) false +
      PaperLib.List.fiberPos₁ (periodDoubling.fixedPoint isProlongable_periodDoubling) true := by
  rw [PaperLib.List.mem_fiberPos₁_add_iff, PaperLib.List.mem_diagWord₁]
  have h0 : periodDoubling.fixedPoint isProlongable_periodDoubling 0 = false :=
    fixedPoint_zero isProlongable_periodDoubling
  have h1 : periodDoubling.fixedPoint isProlongable_periodDoubling 1 = true := by
    have hlt : 1 < (periodDoubling.iterWord false 1).length := by
      simp only [iterWord_one, periodDoubling]
      decide
    have heq := (getElem_iterWord_eq_fixedPoint isProlongable_periodDoubling 1 hlt).symm
    have hval : (periodDoubling.iterWord false 1)[1]'hlt = true := by rfl
    exact heq.trans hval
  exact ⟨0, by decide, by simp only [h0, h1]⟩

/-- Erasing binary morphism `false ↦ [false, true]`, `true ↦ []`, demonstrating sharpness of the
non-erasing hypothesis in `PaperLib.WordMorphism.IsProlongable.of_nonerasing`. -/
def erasingHalf : WordMorphism Bool := ⟨fun b ↦ if b then [] else [false, true]⟩

/-- `erasingHalf` is not prolongable at `false` despite starting with `false` of length `2`. -/
theorem not_isProlongable_erasingHalf : ¬ erasingHalf.IsProlongable false := by
  have hstep : ∀ m : ℕ, erasingHalf.iterWord false (m + 1) = [false, true] := by
    intro m
    induction m with
    | zero =>
      simp only [erasingHalf]
      rfl
    | succ m ih =>
      rw [iterWord_succ, ih]
      simp only [expand_cons, expand_nil, List.append_nil, erasingHalf]
      rfl
  rintro ⟨_, hgrowth⟩
  obtain ⟨n, hn⟩ := hgrowth 2
  cases n with
  | zero =>
    simp only [iterWord_zero, List.length_singleton] at hn
    omega
  | succ m =>
    rw [hstep m] at hn
    revert hn
    decide

/-- Sharpness witness for `2 ≤ (φ.mapLetter a₀).length`: `WordMorphism.id` is not prolongable. -/
theorem not_isProlongable_id :
    ¬ (_root_.WordMorphism.id : WordMorphism Bool).IsProlongable false := by
  have hlen :
      ∀ n : ℕ, ((_root_.WordMorphism.id : WordMorphism Bool).iterWord false n).length = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa only [iterWord_succ, expand_id] using ih
  rintro ⟨_, hgrowth⟩
  obtain ⟨n, hn⟩ := hgrowth 1
  have := hlen n
  omega

/-- Non-erasing length-`2` morphism `false ↦ [true, false]`, `true ↦ [false, true]`, demonstrating
sharpness of `[a₀] <+: φ.mapLetter a₀`. -/
def flipDouble : WordMorphism Bool := ⟨fun b ↦ if b then [false, true] else [true, false]⟩

/-- `flipDouble` fails prolongability at `false` because its first letter flips. -/
theorem not_isProlongable_flipDouble : ¬ flipDouble.IsProlongable false := by
  rintro ⟨⟨t, ht⟩, _⟩
  simp only [flipDouble, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
    List.cons.injEq] at ht
  exact ht.1

end Witnesses

end PaperLib.WordMorphism
