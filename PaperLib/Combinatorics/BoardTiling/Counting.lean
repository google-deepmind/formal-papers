module

public import PaperLib.Combinatorics.BoardTiling.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Board Tiling Enumeration, Linear Recurrences, and Fibonacci Specialization

Enumeration theory for one-dimensional $\Lambda$-board tilings of $[n] = \{1, \dots, n\}$,
extending the tiling count by zero to negative integers to obtain a uniform finite-support
linear recurrence, endpoint-tile star counts, monotonicity in $n$, and the Fibonacci identity
for $\{1, 2\}$-board tilings.

## Main declarations

- `Finpartition.boardTilingCount`, `Finpartition.boardTilingCount_ofNat`,
  `Finpartition.boardTilingCount_of_neg`, `Finpartition.boardTilingCount_zero`,
  `Finpartition.boardTilingCount_eq_card_boardWords`, `Finpartition.boardTilingCount_diff_zero`,
  `Finpartition.boardTilingCount_mono`: integer-indexed $\Lambda$-board tiling count $a_m^\Lambda$.
- `Finpartition.boardTilingCount_eq_sum_Icc`, `Finpartition.boardTilingCount_eq_sum_filter_Icc`,
  `Finpartition.hasSum_boardTilingCount_diff_zero`, `Finpartition.tsum_boardTilingCount_diff_zero`,
  `Finpartition.hasSum_boardTilingCount`, `Finpartition.tsum_boardTilingCount`,
  `Finpartition.boardTilingCount_finset_eq_sum`: finite-support linear recurrence
  $a_m^\Lambda = \sum_{\lambda \in \Lambda \setminus \{0\}} a_{m - \lambda}^\Lambda$ for $m \ge 1$.
- `Finpartition.card_filter_singleton_one_mem_parts`,
  `Finpartition.card_filter_singleton_last_mem_parts`,
  `Finpartition.one_le_boardTilingCount_of_one_mem`, `Finpartition.boardTilingCount_mono_nat`:
  endpoint-tile star counts and monotonicity under $1 \in \Lambda$.
- `Finpartition.boardTilingCount_one_two`, `Finpartition.card_boardTilings_one_two`,
  `Finpartition.boardTilingCount_one_two_pred`, `Finpartition.boardTilingCount_empty_of_pos`,
  `Finpartition.boardTilingCount_singleton_one`,
  `Finpartition.not_boardTilingCount_eq_sum_zero_one`,
  `Finpartition.not_mono_boardTilingCount_singleton_two`: Fibonacci specialization, elementary
  special cases, and hypothesis-sharpness witnesses.

## References

* Michael A. Allen, Kenneth Edwards, *Connections between two classes of generalized Fibonacci
  numbers squared and permanents of (0,1) Toeplitz matrices*, arXiv:2107.02589 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finpartition

/-! ### Integer-Indexed Board Tiling Count -/

section BoardTilingCount

variable {Λ Λ₁ Λ₂ : Set ℕ}

/-- The integer-indexed `Λ`-board tiling count: `#(boardTilings Λ m.toNat)` for `0 ≤ m` and `0`
for `m < 0`. -/
noncomputable def boardTilingCount (Λ : Set ℕ) (m : ℤ) : ℕ :=
  if 0 ≤ m then #(boardTilings Λ m.toNat) else 0

/-- Definitional unfolding of `Finpartition.boardTilingCount`. -/
theorem boardTilingCount_def (Λ : Set ℕ) (m : ℤ) :
    boardTilingCount Λ m = if 0 ≤ m then #(boardTilings Λ m.toNat) else 0 := by rfl

@[simp, grind =]
theorem boardTilingCount_ofNat (Λ : Set ℕ) (n : ℕ) :
    boardTilingCount Λ n = #(boardTilings Λ n) := by
  simp [boardTilingCount]

/-- `boardTilingCount Λ m` vanishes for every negative integer `m`. -/
theorem boardTilingCount_of_neg {m : ℤ} (hm : m < 0) : boardTilingCount Λ m = 0 := by
  simp [boardTilingCount, not_le.mpr hm]

/-- The empty board has exactly one `Λ`-board tiling. -/
@[simp]
theorem boardTilingCount_zero (Λ : Set ℕ) : boardTilingCount Λ 0 = 1 := by
  simp [boardTilingCount]

/-- For every `n : ℕ`, `boardTilingCount Λ n` equals `#(boardWords Λ n)`. -/
theorem boardTilingCount_eq_card_boardWords (Λ : Set ℕ) (n : ℕ) :
    boardTilingCount Λ n = #(boardWords Λ n) := by
  rw [boardTilingCount_ofNat, card_boardTilings_eq_card_boardWords]

/-- Removing `0` from `Λ` does not change `boardTilingCount`. -/
@[simp]
theorem boardTilingCount_diff_zero (Λ : Set ℕ) (m : ℤ) :
    boardTilingCount (Λ \ {0}) m = boardTilingCount Λ m := by
  simp [boardTilingCount]

/-- Enlarging the allowed length set `Λ` can only increase `boardTilingCount`. -/
theorem boardTilingCount_mono (h : Λ₁ ⊆ Λ₂) (m : ℤ) :
    boardTilingCount Λ₁ m ≤ boardTilingCount Λ₂ m := by
  simp only [boardTilingCount]
  split_ifs
  · exact Finset.card_le_card (boardTilings_mono h _)
  · exact le_rfl

end BoardTilingCount

/-! ### Linear Recurrence -/

section LinearRecurrence

variable {Λ : Set ℕ}

private lemma card_boardWords_eq_sum_filter_Icc (Λ : Set ℕ) [DecidablePred (· ∈ Λ)] {n : ℕ}
    (hn : 1 ≤ n) :
    #(boardWords Λ n) = ∑ l ∈ (Finset.Icc 1 n).filter (· ∈ Λ), #(boardWords Λ (n - l)) := by
  have hbiUnion :
      boardWords Λ n =
        ((Finset.Icc 1 n).filter (· ∈ Λ)).biUnion fun l ↦
          (boardWords Λ (n - l)).image (List.cons l) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · cases w with
      | nil =>
        have hsum := (mem_boardWords.mp hw).1
        simp only [List.sum_nil] at hsum
        omega
      | cons l t =>
        rcases cons_mem_boardWords_iff.mp hw with ⟨hl1, hln, hlΛ, ht⟩
        exact ⟨l, ⟨⟨hl1, hln⟩, hlΛ⟩, t, ht, rfl⟩
    · rintro ⟨l, ⟨⟨hl1, hln⟩, hlΛ⟩, t, ht, rfl⟩
      exact cons_mem_boardWords_iff.mpr ⟨hl1, hln, hlΛ, ht⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.card_image_of_injective _ ?_
    intro w₁ w₂ h
    exact (List.cons.inj h).2
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨t₂, _, hEq⟩
    exact hne (List.cons.inj hEq).1.symm

/-- Finite-sum linear recurrence for `boardTilingCount Λ n` (`1 ≤ n`) over the filtered interval
`(Finset.Icc 1 n).filter (· ∈ Λ)`. -/
theorem boardTilingCount_eq_sum_filter_Icc (Λ : Set ℕ) [DecidablePred (· ∈ Λ)] {n : ℕ}
    (hn : 1 ≤ n) :
    boardTilingCount Λ n =
      ∑ l ∈ (Finset.Icc 1 n).filter (· ∈ Λ), boardTilingCount Λ (n - l) := by
  rw [boardTilingCount_eq_card_boardWords, card_boardWords_eq_sum_filter_Icc Λ hn]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
  rw [← Nat.cast_sub hln, boardTilingCount_eq_card_boardWords]

/-- Finite-sum linear recurrence for `boardTilingCount Λ n` (`1 ≤ n`) over `Finset.Icc 1 n` via
`Set.indicator`. -/
theorem boardTilingCount_eq_sum_Icc (Λ : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    boardTilingCount Λ n =
      ∑ l ∈ Finset.Icc 1 n, Λ.indicator (fun k ↦ boardTilingCount Λ (n - k)) l := by
  classical
  rw [boardTilingCount_eq_sum_filter_Icc Λ hn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l ∈ Λ <;> simp [Set.indicator, hl]

/-- For `m ≥ 1`, the support of `l ↦ boardTilingCount Λ (m - l.1)` on `Λ \ {0}` is contained in
`{l | l.1 ∈ Finset.Icc 1 m.toNat}`. -/
theorem support_boardTilingCount_sub_subset (Λ : Set ℕ) {m : ℤ} (hm : 1 ≤ m) :
    Function.support (fun l : ↥(Λ \ {0}) ↦ boardTilingCount Λ (m - l.val)) ⊆
      {l | l.val ∈ Finset.Icc 1 m.toNat} := by
  intro l hl
  rw [Function.mem_support] at hl
  have hl1 : 1 ≤ l.val := Nat.pos_of_ne_zero l.property.2
  have hle : (l.val : ℤ) ≤ m := by
    by_contra hlt
    exact hl (boardTilingCount_of_neg (by omega))
  exact Finset.mem_Icc.mpr ⟨hl1, by omega⟩

/-- For `m ≥ 1`, the function `l ↦ boardTilingCount Λ (m - l.1)` on `Λ \ {0}` has finite
support. -/
theorem finite_support_boardTilingCount_sub (Λ : Set ℕ) {m : ℤ} (hm : 1 ≤ m) :
    (Function.support fun l : ↥(Λ \ {0}) ↦ boardTilingCount Λ (m - l.val)).Finite := by
  have hfin : ({l : ↥(Λ \ {0}) | l.val ∈ Finset.Icc 1 m.toNat}).Finite :=
    (Finset.Icc 1 m.toNat).finite_toSet.preimage Subtype.val_injective.injOn
  exact hfin.subset (support_boardTilingCount_sub_subset Λ hm)

/-- Unconditional infinite-sum linear recurrence on `Λ \ {0}`: for every integer `m ≥ 1`,
`l ↦ boardTilingCount Λ (m - l.1)` has sum `boardTilingCount Λ m`. -/
theorem hasSum_boardTilingCount_diff_zero (Λ : Set ℕ) {m : ℤ} (hm : 1 ≤ m) :
    HasSum (fun l : ↥(Λ \ {0}) ↦ boardTilingCount Λ (m - l.val)) (boardTilingCount Λ m) := by
  classical
  set n : ℕ := m.toNat with hn_def
  have hmn : (n : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hn1 : 1 ≤ n := by omega
  let s : Finset ↥(Λ \ {0}) := (Finset.Icc 1 n).subtype (· ∈ Λ \ {0})
  have hzero : ∀ l : ↥(Λ \ {0}), l ∉ s → boardTilingCount Λ (m - l.val) = 0 := by
    intro l hl
    by_contra hne
    have hmem : l.val ∈ Finset.Icc 1 n := support_boardTilingCount_sub_subset Λ hm hne
    exact hl (Finset.mem_subtype.mpr hmem)
  have hsum :
      ∑ l ∈ s, boardTilingCount Λ (m - l.val) = boardTilingCount Λ m := by
    rw [← hmn, boardTilingCount_eq_sum_filter_Icc Λ hn1]
    refine Finset.sum_bij (fun l _ ↦ l.val) ?_ ?_ ?_ ?_
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hl, l.property.1⟩
    · intro l₁ _ l₂ _ hEq
      exact Subtype.ext hEq
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkΛ⟩
      have hk0 : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hkIcc).1
        omega
      exact ⟨⟨k, hkΛ, hk0⟩, Finset.mem_subtype.mpr hkIcc, rfl⟩
    · intro _ _
      rfl
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- For `m ≥ 1`, `l ↦ boardTilingCount Λ (m - l.1)` is summable on `Λ \ {0}`. -/
theorem summable_boardTilingCount_diff_zero (Λ : Set ℕ) {m : ℤ} (hm : 1 ≤ m) :
    Summable (fun l : ↥(Λ \ {0}) ↦ boardTilingCount Λ (m - l.val)) :=
  (hasSum_boardTilingCount_diff_zero Λ hm).summable

/-- Unconditional `tsum` linear recurrence on `Λ \ {0}` for every integer `m ≥ 1`. -/
theorem tsum_boardTilingCount_diff_zero (Λ : Set ℕ) {m : ℤ} (hm : 1 ≤ m) :
    (∑' l : ↥(Λ \ {0}), boardTilingCount Λ (m - l.val)) = boardTilingCount Λ m :=
  (hasSum_boardTilingCount_diff_zero Λ hm).tsum_eq

/-- Infinite-sum linear recurrence on `Λ` when `0 ∉ Λ`: for every integer `m ≥ 1`,
`l ↦ boardTilingCount Λ (m - l.1)` has sum `boardTilingCount Λ m`. -/
theorem hasSum_boardTilingCount (h0 : 0 ∉ Λ) {m : ℤ} (hm : 1 ≤ m) :
    HasSum (fun l : ↥Λ ↦ boardTilingCount Λ (m - l.val)) (boardTilingCount Λ m) := by
  have haux : ∀ (S : Set ℕ), S = Λ \ {0} →
      HasSum (fun l : ↥S ↦ boardTilingCount Λ (m - l.val)) (boardTilingCount Λ m) := by
    rintro _ rfl
    exact hasSum_boardTilingCount_diff_zero Λ hm
  exact haux Λ (Set.sdiff_singleton_eq_self h0).symm

/-- When `0 ∉ Λ` and `m ≥ 1`, `l ↦ boardTilingCount Λ (m - l.1)` is summable on `Λ`. -/
theorem summable_boardTilingCount (h0 : 0 ∉ Λ) {m : ℤ} (hm : 1 ≤ m) :
    Summable (fun l : ↥Λ ↦ boardTilingCount Λ (m - l.val)) :=
  (hasSum_boardTilingCount h0 hm).summable

/-- `tsum` linear recurrence on `Λ` when `0 ∉ Λ` and `m ≥ 1`. -/
theorem tsum_boardTilingCount (h0 : 0 ∉ Λ) {m : ℤ} (hm : 1 ≤ m) :
    (∑' l : ↥Λ, boardTilingCount Λ (m - l.val)) = boardTilingCount Λ m :=
  (hasSum_boardTilingCount h0 hm).tsum_eq

/-- Finite-set linear recurrence: for a finite set `S : Finset ℕ` with `0 ∉ S` and every integer
`m ≥ 1`, `boardTilingCount (S : Set ℕ) m = ∑ l ∈ S, boardTilingCount (S : Set ℕ) (m - l)`. -/
theorem boardTilingCount_finset_eq_sum {S : Finset ℕ} (h0 : 0 ∉ S) {m : ℤ} (hm : 1 ≤ m) :
    boardTilingCount (S : Set ℕ) m = ∑ l ∈ S, boardTilingCount (S : Set ℕ) (m - l) := by
  have h0' : (0 : ℕ) ∉ (S : Set ℕ) := by simpa using h0
  have h1 := hasSum_boardTilingCount h0' hm
  have h2 :
      HasSum (fun l : ↥(S : Set ℕ) ↦ boardTilingCount (S : Set ℕ) (m - l.val))
        (∑ l : ↥(S : Set ℕ), boardTilingCount (S : Set ℕ) (m - l.val)) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.univ) fun _ h ↦ (h (Finset.mem_univ _)).elim
  rw [h1.unique h2]
  exact Finset.sum_coe_sort S fun l ↦ boardTilingCount (S : Set ℕ) (m - l)

end LinearRecurrence

/-! ### Endpoint-Tile Star Counts and Monotonicity -/

section EndpointStarsAndMonotonicity

variable {Λ : Set ℕ}

/-- Board reversal gives a bijection between tilings containing `{n}` and tilings containing
`{1}`, so both endpoint stars have the same cardinality for every `1 ≤ n`. -/
theorem card_filter_singleton_last_eq_singleton_one (Λ : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    #((boardTilings Λ n).filter fun T ↦ {n} ∈ T.parts) =
      #((boardTilings Λ n).filter fun T ↦ {1} ∈ T.parts) :=
  Finset.card_bij (fun T _ ↦ reverseBoard n T)
    (fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hmem, hlast⟩
      exact Finset.mem_filter.mpr
        ⟨reverseBoard_mem_boardTilings_iff.mpr hmem,
          (singleton_one_mem_parts_reverseBoard_iff hn).mpr hlast⟩)
    (fun T₁ _ T₂ _ hEq ↦ by
      have h := congrArg (reverseBoard n) hEq
      rwa [reverseBoard_reverseBoard, reverseBoard_reverseBoard] at h)
    (fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hmem, hfirst⟩
      exact ⟨reverseBoard n T,
        Finset.mem_filter.mpr
          ⟨reverseBoard_mem_boardTilings_iff.mpr hmem,
            (singleton_last_mem_parts_reverseBoard_iff hn).mpr hfirst⟩,
        reverseBoard_reverseBoard n T⟩)

/-- For `1 ∈ Λ` and `1 ≤ n`, the number of `Λ`-board tilings of `[n]` containing the initial
singleton tile `{1}` equals `#(boardTilings Λ (n - 1))`. -/
theorem card_filter_singleton_one_mem_parts_eq_card_boardTilings (h1 : 1 ∈ Λ) {n : ℕ}
    (hn : 1 ≤ n) :
    #((boardTilings Λ n).filter fun T ↦ {1} ∈ T.parts) = #(boardTilings Λ (n - 1)) := by
  rw [card_boardTilings_eq_card_boardWords]
  refine Finset.card_bij (fun T _ ↦ (wordOfBoardTiling T).tail) ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hmem, hfirst⟩
    have hIso := mem_boardTilings.mp hmem
    have hcard : #(T.part 1) = 1 := (singleton_one_mem_parts_iff hn).mp hfirst
    have hw : 1 :: (wordOfBoardTiling T).tail ∈ boardWords Λ n := by
      have hcons := wordOfBoardTiling_eq_cons_tail hIso hn
      rw [hcard] at hcons
      exact hcons ▸ wordOfBoardTiling_mem_boardWords hIso
    exact (cons_mem_boardWords_iff.mp hw).2.2.2
  · intro T₁ hT₁ T₂ hT₂ htail
    rcases Finset.mem_filter.mp hT₁ with ⟨hmem₁, hfirst₁⟩
    rcases Finset.mem_filter.mp hT₂ with ⟨hmem₂, hfirst₂⟩
    have hIso₁ := mem_boardTilings.mp hmem₁
    have hIso₂ := mem_boardTilings.mp hmem₂
    have hwEq : wordOfBoardTiling T₁ = wordOfBoardTiling T₂ := by
      rw [wordOfBoardTiling_eq_cons_tail hIso₁ hn, wordOfBoardTiling_eq_cons_tail hIso₂ hn,
        (singleton_one_mem_parts_iff hn).mp hfirst₁,
        (singleton_one_mem_parts_iff hn).mp hfirst₂, htail]
    rw [← boardTilingOfWord_wordOfBoardTiling hIso₁,
      ← boardTilingOfWord_wordOfBoardTiling hIso₂, hwEq]
  · intro w hw
    have hcons : 1 :: w ∈ boardWords Λ n := cons_mem_boardWords_iff.mpr ⟨le_rfl, hn, h1, hw⟩
    refine ⟨boardTilingOfWord n (1 :: w), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact boardTilingOfWord_mem_boardTilings hcons
    · rw [singleton_one_mem_parts_iff_head?_wordOfBoardTiling
        (isBoardTiling_boardTilingOfWord hcons) hn,
        wordOfBoardTiling_boardTilingOfWord hcons]
      rfl
    · rw [wordOfBoardTiling_boardTilingOfWord hcons]
      rfl

/-- For `1 ∈ Λ` and `1 ≤ n`, the number of `Λ`-board tilings of `[n]` containing the initial
singleton tile `{1}` equals `boardTilingCount Λ (n - 1)`. -/
theorem card_filter_singleton_one_mem_parts (h1 : 1 ∈ Λ) {n : ℕ} (hn : 1 ≤ n) :
    #((boardTilings Λ n).filter fun T ↦ {1} ∈ T.parts) = boardTilingCount Λ (n - 1) := by
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, boardTilingCount_ofNat]
  exact card_filter_singleton_one_mem_parts_eq_card_boardTilings h1 hn

/-- For `1 ∈ Λ` and `1 ≤ n`, the number of `Λ`-board tilings of `[n]` containing the terminal
singleton tile `{n}` equals `#(boardTilings Λ (n - 1))`. -/
theorem card_filter_singleton_last_mem_parts_eq_card_boardTilings (h1 : 1 ∈ Λ) {n : ℕ}
    (hn : 1 ≤ n) :
    #((boardTilings Λ n).filter fun T ↦ {n} ∈ T.parts) = #(boardTilings Λ (n - 1)) := by
  rw [card_filter_singleton_last_eq_singleton_one Λ hn]
  exact card_filter_singleton_one_mem_parts_eq_card_boardTilings h1 hn

/-- For `1 ∈ Λ` and `1 ≤ n`, the number of `Λ`-board tilings of `[n]` containing the terminal
singleton tile `{n}` equals `boardTilingCount Λ (n - 1)`. -/
theorem card_filter_singleton_last_mem_parts (h1 : 1 ∈ Λ) {n : ℕ} (hn : 1 ≤ n) :
    #((boardTilings Λ n).filter fun T ↦ {n} ∈ T.parts) = boardTilingCount Λ (n - 1) := by
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, boardTilingCount_ofNat]
  exact card_filter_singleton_last_mem_parts_eq_card_boardTilings h1 hn

/-- If `1 ∈ Λ`, then every board `[n]` has at least one `Λ`-board tiling. -/
theorem one_le_boardTilingCount_of_one_mem (h1 : 1 ∈ Λ) (n : ℕ) :
    1 ≤ boardTilingCount Λ n := by
  rw [boardTilingCount_ofNat]
  exact Finset.card_pos.mpr ⟨⊥, bot_mem_boardTilings h1 n⟩

/-- If `1 ∈ Λ`, then `boardTilingCount Λ n ≤ boardTilingCount Λ (n + 1)` for every `n : ℕ`. -/
theorem boardTilingCount_le_succ (h1 : 1 ∈ Λ) (n : ℕ) :
    boardTilingCount Λ n ≤ boardTilingCount Λ (n + 1) := by
  have h := card_filter_singleton_one_mem_parts h1 (n := n + 1) (Nat.succ_pos n)
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] at h
  rw [← h, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, boardTilingCount_ofNat]
  exact Finset.card_filter_le _ _

/-- If `1 ∈ Λ`, then `n ↦ boardTilingCount Λ n` is monotone on `ℕ`. -/
theorem boardTilingCount_mono_nat (h1 : 1 ∈ Λ) {m n : ℕ} (hmn : m ≤ n) :
    boardTilingCount Λ m ≤ boardTilingCount Λ n :=
  monotone_nat_of_le_succ (f := fun k : ℕ ↦ boardTilingCount Λ k)
    (fun k ↦ by rw [Nat.cast_add_one]; exact boardTilingCount_le_succ h1 k) hmn

end EndpointStarsAndMonotonicity

/-! ### Fibonacci Specialization, Special Cases, and Sharpness Witnesses -/

section SpecializationsAndWitnesses

/-- For every `n : ℕ`, the number of `{1, 2}`-board tilings of `[n]` is `Nat.fib (n + 1)`. -/
theorem boardTilingCount_one_two (n : ℕ) :
    boardTilingCount ({1, 2} : Set ℕ) n = Nat.fib (n + 1) := by
  have hS : (({1, 2} : Finset ℕ) : Set ℕ) = ({1, 2} : Set ℕ) := by simp
  have h0 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hrec := boardTilingCount_finset_eq_sum h0 (m := (1 : ℤ)) le_rfl
    rw [hS, Finset.sum_pair (by decide)] at hrec
    have hneg : boardTilingCount ({1, 2} : Set ℕ) ((1 : ℤ) - (2 : ℕ)) = 0 :=
      boardTilingCount_of_neg (by omega)
    have hzero : boardTilingCount ({1, 2} : Set ℕ) ((1 : ℤ) - (1 : ℕ)) = 1 := by
      simp
    rw [hzero, hneg] at hrec
    simpa [Nat.fib_two] using hrec
  | more k ih₀ ih₁ =>
    have hrec := boardTilingCount_finset_eq_sum h0 (m := ((k + 2 : ℕ) : ℤ)) (by omega)
    rw [hS, Finset.sum_pair (by decide)] at hrec
    have h1 : ((k + 2 : ℕ) : ℤ) - (1 : ℕ) = ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : ((k + 2 : ℕ) : ℤ) - (2 : ℕ) = (k : ℤ) := by omega
    rw [h1, h2, ih₁, ih₀] at hrec
    rw [hrec, show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1), add_comm]

/-- For every `n : ℕ`, `#(boardTilings {1, 2} n) = Nat.fib (n + 1)`. -/
theorem card_boardTilings_one_two (n : ℕ) :
    #(boardTilings ({1, 2} : Set ℕ) n) = Nat.fib (n + 1) := by
  rw [← boardTilingCount_ofNat, boardTilingCount_one_two]

/-- For every `n ≥ 1`, `boardTilingCount {1, 2} (n - 1) = Nat.fib n`. -/
theorem boardTilingCount_one_two_pred {n : ℕ} (hn : 1 ≤ n) :
    boardTilingCount ({1, 2} : Set ℕ) (n - 1) = Nat.fib n := by
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, boardTilingCount_one_two,
    Nat.sub_add_cancel hn]

/-- For every `n ≥ 1`, the left endpoint star in `boardTilings {1, 2} n` has size `Nat.fib n`. -/
theorem card_filter_singleton_one_one_two {n : ℕ} (hn : 1 ≤ n) :
    #((boardTilings ({1, 2} : Set ℕ) n).filter fun T ↦ {1} ∈ T.parts) = Nat.fib n := by
  rw [card_filter_singleton_one_mem_parts (by simp) hn, boardTilingCount_one_two_pred hn]

/-- For every `n ≥ 1`, the right endpoint star in `boardTilings {1, 2} n` has size `Nat.fib n`. -/
theorem card_filter_singleton_last_one_two {n : ℕ} (hn : 1 ≤ n) :
    #((boardTilings ({1, 2} : Set ℕ) n).filter fun T ↦ {n} ∈ T.parts) = Nat.fib n := by
  rw [card_filter_singleton_last_mem_parts (by simp) hn, boardTilingCount_one_two_pred hn]

/-- There are no `∅`-board tilings of `[n]` for `1 ≤ n`. -/
theorem boardTilingCount_empty_of_pos {n : ℕ} (hn : 1 ≤ n) :
    boardTilingCount (∅ : Set ℕ) n = 0 := by
  rw [boardTilingCount_eq_sum_Icc ∅ hn]
  simp

/-- Every board `[n]` has a unique `{1}`-board tiling. -/
theorem boardTilingCount_singleton_one (n : ℕ) :
    boardTilingCount ({1} : Set ℕ) n = 1 := by
  have hS : (({1} : Finset ℕ) : Set ℕ) = ({1} : Set ℕ) := by simp
  have h0 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
  induction n with
  | zero => simp
  | succ k ih =>
    have hrec := boardTilingCount_finset_eq_sum h0 (m := ((k + 1 : ℕ) : ℤ)) (by omega)
    rw [hS, Finset.sum_singleton] at hrec
    have hk : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ) := by omega
    rw [hk, ih] at hrec
    exact hrec

/-- Sharpness witness for `0 ∉ S` in `boardTilingCount_finset_eq_sum`: for `S = {0, 1}` and
`m = 1`, `boardTilingCount {0, 1} 1 = 1` whereas the sum over `{0, 1}` equals `2`. -/
theorem not_boardTilingCount_eq_sum_zero_one :
    boardTilingCount ({0, 1} : Set ℕ) 1 ≠
      ∑ l ∈ ({0, 1} : Finset ℕ), boardTilingCount ({0, 1} : Set ℕ) (1 - l) := by
  have hdiff : ({0, 1} : Set ℕ) \ {0} = ({1} : Set ℕ) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h1 : boardTilingCount ({0, 1} : Set ℕ) 1 = 1 := by
    rw [← boardTilingCount_diff_zero, hdiff]
    exact boardTilingCount_singleton_one 1
  rw [Finset.sum_pair (by decide)]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, sub_self, h1, boardTilingCount_zero]
  omega

/-- Sharpness witness for `0 ∉ Λ` in `hasSum_boardTilingCount`: for `Λ = {0, 1}` and `m = 1`,
`l ↦ boardTilingCount {0, 1} (1 - l.1)` does not have sum `boardTilingCount {0, 1} 1`. -/
theorem not_hasSum_boardTilingCount_zero_one :
    ¬ HasSum (fun l : ↥({0, 1} : Set ℕ) ↦ boardTilingCount ({0, 1} : Set ℕ) (1 - l.val))
        (boardTilingCount ({0, 1} : Set ℕ) 1) := by
  intro h
  have hfin :
      HasSum (fun l : ↥({0, 1} : Set ℕ) ↦ boardTilingCount ({0, 1} : Set ℕ) (1 - l.val))
        (∑ l ∈ ({0, 1} : Finset ℕ), boardTilingCount ({0, 1} : Set ℕ) (1 - l)) := by
    have haux : ∀ (S : Set ℕ), S = (({0, 1} : Finset ℕ) : Set ℕ) →
        HasSum (fun l : ↥S ↦ boardTilingCount ({0, 1} : Set ℕ) (1 - l.val))
          (∑ l ∈ ({0, 1} : Finset ℕ), boardTilingCount ({0, 1} : Set ℕ) (1 - l)) := by
      rintro _ rfl
      rw [← Finset.sum_coe_sort ({0, 1} : Finset ℕ) fun l ↦
        boardTilingCount ({0, 1} : Set ℕ) (1 - l)]
      exact hasSum_sum_of_ne_finset_zero (s := Finset.univ) fun _ hn ↦
        (hn (Finset.mem_univ _)).elim
    exact haux ({0, 1} : Set ℕ) (by simp)
  exact not_boardTilingCount_eq_sum_zero_one (h.unique hfin)

/-- Sharpness witness for `1 ∈ Λ` in `boardTilingCount_mono_nat`: for `Λ = {2}`,
`boardTilingCount {2} 2 = 1 > 0 = boardTilingCount {2} 3`. -/
theorem not_mono_boardTilingCount_singleton_two :
    ¬ (boardTilingCount ({2} : Set ℕ) 2 ≤ boardTilingCount ({2} : Set ℕ) 3) := by
  have hS : (({2} : Finset ℕ) : Set ℕ) = ({2} : Set ℕ) := by simp
  have h0 : (0 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  have ha1 : boardTilingCount ({2} : Set ℕ) 1 = 0 := by
    have h := boardTilingCount_finset_eq_sum h0 (m := (1 : ℤ)) le_rfl
    rw [hS, Finset.sum_singleton] at h
    rw [h]
    exact boardTilingCount_of_neg (by omega)
  have ha2 : boardTilingCount ({2} : Set ℕ) 2 = 1 := by
    have h := boardTilingCount_finset_eq_sum h0 (m := (2 : ℤ)) (by omega)
    rw [hS, Finset.sum_singleton] at h
    simpa using h
  have ha3 : boardTilingCount ({2} : Set ℕ) 3 = 0 := by
    have h := boardTilingCount_finset_eq_sum h0 (m := (3 : ℤ)) (by omega)
    rw [hS, Finset.sum_singleton] at h
    have hsub : (3 : ℤ) - (2 : ℕ) = 1 := by omega
    rw [h, hsub, ha1]
  rw [ha2, ha3]
  omega

end SpecializationsAndWitnesses

end Finpartition
