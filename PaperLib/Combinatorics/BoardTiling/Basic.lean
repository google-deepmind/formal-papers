module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Partition.Finpartition

/-!
# Board Tilings of `[n]`: Intervals, Word Bijections, and Board Reversal

Foundational theory of one-dimensional $\Lambda$-board tilings of $[n] = \{1, \dots, n\}$,
represented canonically as finite partitions `T : Finpartition (Finset.Icc 1 n)` whose blocks are
contiguous positive-integer intervals with cardinalities in `Λ : Set ℕ`.

## Main declarations

- `Finpartition.IsContiguousInterval`, `Finpartition.isContiguousInterval_iff_max_sub_min`:
  contiguous positive-integer intervals `Finset.Icc a b` (`1 ≤ a ≤ b`) and decidability.
- `Finpartition.IsBoardTiling`, `Finpartition.boardTilings`, `Finpartition.part_one_eq_Icc`,
  `Finpartition.part_last_eq_Icc`: $\Lambda$-board tilings of `[n]` and endpoint tile structure.
- `Finpartition.reverseBoard`, `Finpartition.reverseBoardEquiv`: board-reflection involution
  $i \mapsto n + 1 - i$ preserving tilings, block cardinalities, and shared-tile intersections.
- `Finpartition.boardWords`, `Finpartition.boardTilingOfComposition`,
  `Finpartition.compositionOfBoardTiling`, `Finpartition.boardTilingOfWord`,
  `Finpartition.wordOfBoardTiling`, `Finpartition.boardTilingsEquivComposition`,
  `Finpartition.boardTilingsEquivWords`, `Finpartition.card_boardTilings_eq_card_boardWords`:
  bijections between $\Lambda$-board tilings, `Composition n`, and length words, together with
  tile, singleton, reversal, and first-tile cons characterizations.

## References

* Brody Lynch, Yihan Qin, *Statistics on Almost-Fibonacci Pattern-Avoiding Permutations*,
  arXiv:2203.11416 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finpartition

private lemma max'_Icc {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc a b).max' (Finset.nonempty_Icc.mpr hab) = b :=
  le_antisymm (Finset.mem_Icc.mp (Finset.max'_mem _ _)).2
    (Finset.le_max' _ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I; refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

/-! ### Contiguous Positive-Integer Intervals -/

section ContiguousInterval

/-- `I : Finset ℕ` is a contiguous positive-integer interval if `I = Finset.Icc a b` for some
`1 ≤ a ≤ b`. -/
def IsContiguousInterval (I : Finset ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = Finset.Icc a b

/-- Definitional unfolding of `Finpartition.IsContiguousInterval`. -/
theorem isContiguousInterval_def (I : Finset ℕ) :
    IsContiguousInterval I = ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = Finset.Icc a b := by rfl

@[simp, grind =]
theorem isContiguousInterval_iff {I : Finset ℕ} :
    IsContiguousInterval I ↔ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = Finset.Icc a b := by rfl

/-- Every closed interval `Finset.Icc a b` with `1 ≤ a ≤ b` is a contiguous interval. -/
theorem isContiguousInterval_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IsContiguousInterval (Finset.Icc a b) := ⟨a, b, ha, hab, rfl⟩

/-- Every singleton `{i}` with `1 ≤ i` is a contiguous positive-integer interval. -/
theorem isContiguousInterval_singleton {i : ℕ} (hi : 1 ≤ i) :
    IsContiguousInterval ({i} : Finset ℕ) := ⟨i, i, hi, le_rfl, by simp⟩

/-- Every contiguous positive-integer interval is nonempty. -/
theorem IsContiguousInterval.nonempty {I : Finset ℕ} (hI : IsContiguousInterval I) :
    I.Nonempty := by rcases hI with ⟨_, _, _, hab, rfl⟩; exact Finset.nonempty_Icc.mpr hab

/-- Every element of a contiguous positive-integer interval is at least `1`. -/
theorem IsContiguousInterval.one_le_of_mem {I : Finset ℕ} (hI : IsContiguousInterval I)
    {x : ℕ} (hx : x ∈ I) : 1 ≤ x := by
  rcases hI with ⟨_, _, ha, _, rfl⟩; exact le_trans ha (Finset.mem_Icc.mp hx).1

/-- A contiguous positive-integer interval equals `Finset.Icc (I.min' _) (I.max' _)`. -/
theorem IsContiguousInterval.eq_Icc_min'_max' {I : Finset ℕ} (hI : IsContiguousInterval I) :
    I = Finset.Icc (I.min' hI.nonempty) (I.max' hI.nonempty) := by
  rcases hI with ⟨a, _, _, hab, rfl⟩
  rw [le_antisymm (Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
    (Finset.mem_Icc.mp (Finset.min'_mem _ _)).1, max'_Icc hab]

theorem isContiguousInterval_iff_eq_Icc_min'_max' {I : Finset ℕ} (hI : I.Nonempty)
    (hpos : ∀ x ∈ I, 1 ≤ x) :
    IsContiguousInterval I ↔ I = Finset.Icc (I.min' hI) (I.max' hI) :=
  ⟨fun h ↦ h.eq_Icc_min'_max', fun h ↦ ⟨I.min' hI, I.max' hI, hpos _ (Finset.min'_mem I hI),
    Finset.min'_le I _ (Finset.max'_mem I hI), h⟩⟩

/-- A nonempty finset `I` of positive integers is a contiguous interval iff
`I.max' hI + 1 - I.min' hI = #I`. -/
theorem isContiguousInterval_iff_max_sub_min {I : Finset ℕ} (hI : I.Nonempty)
    (hpos : ∀ x ∈ I, 1 ≤ x) : IsContiguousInterval I ↔ I.max' hI + 1 - I.min' hI = #I := by
  rw [isContiguousInterval_iff_eq_Icc_min'_max' hI hpos]
  exact ⟨fun h ↦ by simpa [Nat.card_Icc] using (congrArg Finset.card h).symm,
    fun hcard ↦ Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le I x hx, Finset.le_max' I x hx⟩)
      (by rw [Nat.card_Icc, hcard])⟩

/-- Decidability of `Finpartition.IsContiguousInterval`. -/
instance instDecidablePredIsContiguousInterval : DecidablePred IsContiguousInterval := fun I ↦
  if hI : I.Nonempty then
    decidable_of_iff ((∀ x ∈ I, 1 ≤ x) ∧ I = Finset.Icc (I.min' hI) (I.max' hI))
      ⟨fun ⟨hp, he⟩ ↦ (isContiguousInterval_iff_eq_Icc_min'_max' hI hp).mpr he,
        fun h ↦ ⟨fun _ hx ↦ h.one_le_of_mem hx, h.eq_Icc_min'_max'⟩⟩
  else isFalse fun h ↦ hI h.nonempty

end ContiguousInterval

/-! ### `Λ`-Board Tilings of `Finset.Icc 1 n` -/

section BoardTilingPred

variable {Λ Λ₁ Λ₂ : Set ℕ} {n : ℕ}

/-- A finite partition `T` of `Finset.Icc 1 n` is a `Λ`-board tiling if every block `I ∈ T.parts`
is a contiguous positive-integer interval with `#I ∈ Λ`. -/
def IsBoardTiling (Λ : Set ℕ) {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : Prop :=
  ∀ I ∈ T.parts, IsContiguousInterval I ∧ #I ∈ Λ

/-- Definitional unfolding of `Finpartition.IsBoardTiling`. -/
theorem isBoardTiling_def (Λ : Set ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    T.IsBoardTiling Λ = ∀ I ∈ T.parts, IsContiguousInterval I ∧ #I ∈ Λ := by rfl

@[simp, grind =]
theorem isBoardTiling_iff {T : Finpartition (Finset.Icc 1 n)} :
    T.IsBoardTiling Λ ↔ ∀ I ∈ T.parts, IsContiguousInterval I ∧ #I ∈ Λ := by rfl

/-- Decidability of `Finpartition.IsBoardTiling` when membership in `Λ` is decidable. -/
instance instDecidableIsBoardTiling (Λ : Set ℕ) [DecidablePred (· ∈ Λ)]
    (T : Finpartition (Finset.Icc 1 n)) : Decidable (T.IsBoardTiling Λ) :=
  decidable_of_iff (∀ I ∈ T.parts, IsContiguousInterval I ∧ #I ∈ Λ) isBoardTiling_iff.symm

/-- Enlarging `Λ` preserves `Finpartition.IsBoardTiling`. -/
theorem IsBoardTiling.mono {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ₁) (hΛ : Λ₁ ⊆ Λ₂) : T.IsBoardTiling Λ₂ :=
  fun I hI ↦ ⟨(hT I hI).1, hΛ (hT I hI).2⟩

/-- Removing `0` from `Λ` does not change `Finpartition.IsBoardTiling`. -/
theorem isBoardTiling_diff_zero_iff {T : Finpartition (Finset.Icc 1 n)} :
    T.IsBoardTiling (Λ \ {0}) ↔ T.IsBoardTiling Λ :=
  ⟨fun hT ↦ hT.mono Set.sdiff_subset,
    fun hT I hI ↦ ⟨(hT I hI).1, (hT I hI).2, Finset.card_ne_zero.mpr (T.nonempty_of_mem_parts hI)⟩⟩

/-- Every partition of the empty board `Finset.Icc 1 0` is a `Λ`-board tiling. -/
theorem isBoardTiling_zero (Λ : Set ℕ) (T : Finpartition (Finset.Icc 1 0)) :
    T.IsBoardTiling Λ := fun I hI ↦ by
  rw [T.parts_eq_empty_iff.mpr (by simp)] at hI; exact (Finset.notMem_empty I hI).elim

/-- The discrete singleton partition `⊥` of `[n]` is a `Λ`-board tiling iff `1 ∈ Λ ∨ n = 0`. -/
theorem isBoardTiling_bot_iff :
    (⊥ : Finpartition (Finset.Icc 1 n)).IsBoardTiling Λ ↔ 1 ∈ Λ ∨ n = 0 := by
  refine ⟨fun hT ↦ if hn : n = 0 then Or.inr hn else Or.inl (by
      simpa using (hT {1} (Finpartition.mem_bot_iff.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩, rfl⟩)).2),
    fun h ↦ h.elim (fun h1 I hI ↦ by
      rcases Finpartition.mem_bot_iff.mp hI with ⟨_, ha, rfl⟩
      exact ⟨isContiguousInterval_singleton (Finset.mem_Icc.mp ha).1, by simpa using h1⟩)
      (fun hn ↦ hn ▸ isBoardTiling_zero Λ _)⟩

/-- For `1 ≤ n` and `n ∈ Λ`, `Finpartition.indiscrete` on `[n]` is a `Λ`-board tiling. -/
theorem isBoardTiling_indiscrete (hn : 1 ≤ n) (hΛ : n ∈ Λ) (hne : Finset.Icc 1 n ≠ ⊥) :
    (Finpartition.indiscrete hne).IsBoardTiling Λ := fun I hI ↦ by
  rcases Finset.mem_singleton.mp hI with rfl
  exact ⟨isContiguousInterval_Icc le_rfl hn, by simpa [Nat.card_Icc] using hΛ⟩

/-- The finite set of all `Λ`-board tilings of `Finset.Icc 1 n`. -/
noncomputable def boardTilings (Λ : Set ℕ) (n : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  @Finset.filter _ (fun T ↦ T.IsBoardTiling Λ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Finpartition.boardTilings`. -/
theorem boardTilings_def (Λ : Set ℕ) (n : ℕ) :
    boardTilings Λ n =
      @Finset.filter _ (fun T ↦ T.IsBoardTiling Λ) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_boardTilings {T : Finpartition (Finset.Icc 1 n)} :
    T ∈ boardTilings Λ n ↔ T.IsBoardTiling Λ := by simp [boardTilings]

/-- Monotonicity of `Finpartition.boardTilings` in `Λ`. -/
theorem boardTilings_mono (hΛ : Λ₁ ⊆ Λ₂) (n : ℕ) : boardTilings Λ₁ n ⊆ boardTilings Λ₂ n :=
  fun _ hT ↦ mem_boardTilings.mpr ((mem_boardTilings.mp hT).mono hΛ)

@[simp]
theorem boardTilings_diff_zero (Λ : Set ℕ) (n : ℕ) :
    boardTilings (Λ \ {0}) n = boardTilings Λ n := by
  ext T; simp only [mem_boardTilings, isBoardTiling_diff_zero_iff]

/-- The empty board `Finset.Icc 1 0` has a unique `Λ`-board tiling. -/
@[simp]
theorem card_boardTilings_zero (Λ : Set ℕ) : #(boardTilings Λ 0) = 1 :=
  Finset.card_eq_one.mpr ⟨⊥, Finset.ext fun T ↦ by
    simp only [mem_boardTilings, Finset.mem_singleton]
    exact ⟨fun _ ↦ Finpartition.ext (by
      rw [T.parts_eq_empty_iff.mpr (by simp),
        (⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)]),
      fun h ↦ h ▸ isBoardTiling_zero Λ _⟩⟩

/-- If `1 ∈ Λ`, the discrete singleton partition `⊥` lies in `boardTilings Λ n`. -/
theorem bot_mem_boardTilings (h1 : 1 ∈ Λ) (n : ℕ) :
    (⊥ : Finpartition (Finset.Icc 1 n)) ∈ boardTilings Λ n :=
  mem_boardTilings.mpr (isBoardTiling_bot_iff.mpr (Or.inl h1))

end BoardTilingPred

/-! ### Initial and Terminal Tile Structure -/

section EndpointTiles

variable {Λ : Set ℕ} {n : ℕ}

private lemma card_part_mem_and_bounds {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    #(T.part k) ∈ Λ ∧ 1 ≤ #(T.part k) ∧ #(T.part k) ≤ n :=
  ⟨(hT _ (T.part_mem.mpr hk)).2, Finset.card_pos.mpr (T.part_nonempty.mpr hk),
    le_trans (Finset.card_le_card (T.part_subset k)) (by rw [Nat.card_Icc]; omega)⟩

private lemma singleton_mem_parts_iff_card_part {T : Finpartition (Finset.Icc 1 n)} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 n) : ({k} : Finset ℕ) ∈ T.parts ↔ #(T.part k) = 1 := by
  refine ⟨fun h ↦ by rw [T.part_eq_of_mem h (Finset.mem_singleton_self k), Finset.card_singleton],
    fun hcard ↦ ?_⟩
  rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
  have hak : a = k := (Finset.mem_singleton.mp (ha ▸ T.mem_part_self.mpr hk)).symm
  rw [hak] at ha; exact ha ▸ T.part_mem.mpr hk

/-- For `1 ≤ n` and a `Λ`-board tiling `T` of `[n]`, `T.part 1 = Finset.Icc 1 #(T.part 1)`. -/
theorem part_one_eq_Icc {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) : T.part 1 = Finset.Icc 1 #(T.part 1) := by
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rcases (hT _ (T.part_mem.mpr h1mem)).1 with ⟨a, b, ha, _, heq⟩
  have ha1 : a = 1 := le_antisymm (Finset.mem_Icc.mp (heq ▸ T.mem_part_self.mpr h1mem)).1 ha
  rw [ha1] at heq; rw [heq, Nat.card_Icc, show b + 1 - 1 = b by omega]

/-- For `1 ≤ n` and a `Λ`-board tiling `T` of `[n]`, `#(T.part 1) ∈ Λ` and
`1 ≤ #(T.part 1) ≤ n`. -/
theorem card_part_one_mem_and_bounds {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) :
    #(T.part 1) ∈ Λ ∧ 1 ≤ #(T.part 1) ∧ #(T.part 1) ≤ n :=
  card_part_mem_and_bounds hT (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)

/-- For `1 ≤ n`, `{1} ∈ T.parts` iff `#(T.part 1) = 1`. -/
theorem singleton_one_mem_parts_iff {T : Finpartition (Finset.Icc 1 n)} (hn : 1 ≤ n) :
    ({1} : Finset ℕ) ∈ T.parts ↔ #(T.part 1) = 1 :=
  singleton_mem_parts_iff_card_part (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)

/-- For `1 ≤ n` and a `Λ`-board tiling `T` of `[n]`,
`T.part n = Finset.Icc (n + 1 - #(T.part n)) n`. -/
theorem part_last_eq_Icc {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) : T.part n = Finset.Icc (n + 1 - #(T.part n)) n := by
  have hnmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  rcases (hT _ (T.part_mem.mpr hnmem)).1 with ⟨a, b, ha, hab, heq⟩
  have hble : b ≤ n :=
    (Finset.mem_Icc.mp (T.part_subset n (heq ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
  have hbn : b = n := le_antisymm hble (Finset.mem_Icc.mp (heq ▸ T.mem_part_self.mpr hnmem)).2
  rw [hbn] at heq hab; rw [heq, Nat.card_Icc, show n + 1 - (n + 1 - a) = a by omega]

/-- For `1 ≤ n` and a `Λ`-board tiling `T` of `[n]`, `#(T.part n) ∈ Λ` and
`1 ≤ #(T.part n) ≤ n`. -/
theorem card_part_last_mem_and_bounds {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) :
    #(T.part n) ∈ Λ ∧ 1 ≤ #(T.part n) ∧ #(T.part n) ≤ n :=
  card_part_mem_and_bounds hT (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

/-- For `1 ≤ n`, `{n} ∈ T.parts` iff `#(T.part n) = 1`. -/
theorem singleton_last_mem_parts_iff {T : Finpartition (Finset.Icc 1 n)} (hn : 1 ≤ n) :
    ({n} : Finset ℕ) ∈ T.parts ↔ #(T.part n) = 1 :=
  singleton_mem_parts_iff_card_part (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

end EndpointTiles

/-! ### Board Reversal Involution -/

section BoardReversal

variable {Λ : Set ℕ} {n : ℕ}

private lemma injOn_revBoard (n : ℕ) :
    Set.InjOn (fun i ↦ n + 1 - i) (Finset.Icc 1 n : Set ℕ) := fun _ hx _ hy hxy ↦ by
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega

private lemma image_rev_invol {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    (I.image fun i ↦ n + 1 - i).image (fun i ↦ n + 1 - i) = I := by
  rw [Finset.image_image]; ext x; simp only [Finset.mem_image, Function.comp_apply]
  refine ⟨?_, fun hx ↦ ⟨x, hx, by have := Finset.mem_Icc.mp (hI hx); omega⟩⟩
  rintro ⟨y, hy, rfl⟩; have := Finset.mem_Icc.mp (hI hy)
  rwa [show n + 1 - (n + 1 - y) = y by omega]

private lemma card_image_rev_of_subset {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    #(I.image fun i ↦ n + 1 - i) = #I :=
  Finset.card_image_of_injOn ((injOn_revBoard n).mono hI)

/-- Reflecting `Finset.Icc a b` (`1 ≤ a ≤ b ≤ n`) by `i ↦ n + 1 - i` yields
`Finset.Icc (n + 1 - b) (n + 1 - a)`. -/
theorem image_rev_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    (Finset.Icc a b).image (fun i ↦ n + 1 - i) = Finset.Icc (n + 1 - b) (n + 1 - a) := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨_, ⟨_, _⟩, hx⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨n + 1 - x, ⟨by omega, by omega⟩, by omega⟩⟩

/-- The board-reversal involution on `Finpartition (Finset.Icc 1 n)`, reflecting every block
under `i ↦ n + 1 - i`. -/
def reverseBoard (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    Finpartition (Finset.Icc 1 n) where
  parts := T.parts.image fun I ↦ I.image fun i ↦ n + 1 - i
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨I, hI, rfl⟩; rcases Finset.mem_image.mp hB with ⟨J, hJ, rfl⟩
    have hdisj := T.supIndep.pairwiseDisjoint hI hJ fun h ↦ hAB (by rw [h])
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxI hxJ
    rcases Finset.mem_image.mp hxI with ⟨a, haI, rfl⟩
    rcases Finset.mem_image.mp hxJ with ⟨b, hbJ, hba⟩
    exact Finset.disjoint_left.mp hdisj haI
      ((injOn_revBoard n (T.subset hI haI) (T.subset hJ hbJ) hba.symm) ▸ hbJ)
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_Icc]
    refine ⟨fun ⟨_, ⟨I, hI, rfl⟩, hx⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨y, hyI, rfl⟩
      have := Finset.mem_Icc.mp (T.subset hI hyI); omega
    · rcases T.exists_mem (a := n + 1 - x) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with
        ⟨I, hI, hmem⟩
      exact ⟨_, ⟨I, hI, rfl⟩, Finset.mem_image.mpr ⟨n + 1 - x, hmem, by omega⟩⟩
  bot_notMem := fun hbot ↦ by
    rcases Finset.mem_image.mp hbot with ⟨I, hI, hIeq⟩
    exact ((T.nonempty_of_mem_parts hI).image _).ne_empty (Finset.bot_eq_empty ▸ hIeq)

/-- The blocks of `reverseBoard n T` are the images of blocks of `T` under `i ↦ n + 1 - i`. -/
theorem parts_reverseBoard (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    (reverseBoard n T).parts = T.parts.image fun I ↦ I.image fun i ↦ n + 1 - i := by rfl

theorem mem_parts_reverseBoard {T : Finpartition (Finset.Icc 1 n)} {I : Finset ℕ} :
    I ∈ (reverseBoard n T).parts ↔ ∃ J ∈ T.parts, J.image (fun i ↦ n + 1 - i) = I := by
  simp [parts_reverseBoard]

theorem image_rev_mem_parts_reverseBoard_iff {T : Finpartition (Finset.Icc 1 n)}
    {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    I.image (fun i ↦ n + 1 - i) ∈ (reverseBoard n T).parts ↔ I ∈ T.parts := by
  rw [mem_parts_reverseBoard]
  refine ⟨fun ⟨J, hJ, hJI⟩ ↦ ?_, fun hmem ↦ ⟨I, hmem, rfl⟩⟩
  have h1 := congrArg (Finset.image fun i ↦ n + 1 - i) hJI
  rw [image_rev_invol (T.subset hJ), image_rev_invol hI] at h1; rwa [← h1]

/-- `Finpartition.reverseBoard n` is an involution. -/
@[simp]
theorem reverseBoard_reverseBoard (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    reverseBoard n (reverseBoard n T) = T :=
  eq_of_parts_subset fun _ hI ↦ by
    rcases mem_parts_reverseBoard.mp hI with ⟨J, hJ, rfl⟩
    rcases mem_parts_reverseBoard.mp hJ with ⟨K, hK, rfl⟩
    rwa [image_rev_invol (T.subset hK)]

/-- Board reversal packaged as a self-inverse equivalence on `Finpartition (Finset.Icc 1 n)`. -/
def reverseBoardEquiv (n : ℕ) : Finpartition (Finset.Icc 1 n) ≃ Finpartition (Finset.Icc 1 n) :=
  ⟨reverseBoard n, reverseBoard n, reverseBoard_reverseBoard n, reverseBoard_reverseBoard n⟩

@[simp]
theorem reverseBoardEquiv_apply (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    reverseBoardEquiv n T = reverseBoard n T := by rfl

@[simp]
theorem reverseBoardEquiv_symm_apply (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    (reverseBoardEquiv n).symm T = reverseBoard n T := by rfl

/-- `reverseBoard n` preserves the number of blocks of a partition. -/
theorem card_parts_reverseBoard (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    #(reverseBoard n T).parts = #T.parts :=
  Finset.card_image_of_injOn fun I hI J hJ hIJ ↦ by
    have h1 := congrArg (Finset.image fun i ↦ n + 1 - i) hIJ
    rwa [image_rev_invol (T.subset hI), image_rev_invol (T.subset hJ)] at h1

/-- Board reversal preserves the cardinality of the block containing any `i ∈ Finset.Icc 1 n`. -/
theorem card_part_reverseBoard (T : Finpartition (Finset.Icc 1 n)) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : #((reverseBoard n T).part (n + 1 - i)) = #(T.part i) := by
  rw [(reverseBoard n T).part_eq_of_mem
    (mem_parts_reverseBoard.mpr ⟨T.part i, T.part_mem.mpr hi, rfl⟩)
    (Finset.mem_image_of_mem _ (T.mem_part_self.mpr hi)),
    card_image_rev_of_subset (T.part_subset i)]

theorem Icc_mem_parts_reverseBoard_iff {a b : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    Finset.Icc (n + 1 - b) (n + 1 - a) ∈ (reverseBoard n T).parts ↔ Finset.Icc a b ∈ T.parts := by
  rw [← image_rev_Icc ha hab hb]
  exact image_rev_mem_parts_reverseBoard_iff (Finset.Icc_subset_Icc ha hb)

theorem singleton_one_mem_parts_reverseBoard_iff {T : Finpartition (Finset.Icc 1 n)} (hn : 1 ≤ n) :
    ({1} : Finset ℕ) ∈ (reverseBoard n T).parts ↔ ({n} : Finset ℕ) ∈ T.parts := by
  simpa [Nat.sub_self] using Icc_mem_parts_reverseBoard_iff (T := T) hn le_rfl le_rfl

theorem singleton_last_mem_parts_reverseBoard_iff {T : Finpartition (Finset.Icc 1 n)}
    (hn : 1 ≤ n) : ({n} : Finset ℕ) ∈ (reverseBoard n T).parts ↔ ({1} : Finset ℕ) ∈ T.parts := by
  simpa using (singleton_one_mem_parts_reverseBoard_iff (T := reverseBoard n T) hn).symm

/-- Board reversal preserves and reflects `Finpartition.IsBoardTiling Λ`. -/
theorem isBoardTiling_reverseBoard_iff {T : Finpartition (Finset.Icc 1 n)} :
    (reverseBoard n T).IsBoardTiling Λ ↔ T.IsBoardTiling Λ := by
  have hdir : ∀ U : Finpartition (Finset.Icc 1 n),
      U.IsBoardTiling Λ → (reverseBoard n U).IsBoardTiling Λ := fun U hU I hI ↦ by
    rcases mem_parts_reverseBoard.mp hI with ⟨J, hJ, rfl⟩
    rcases (hU J hJ).1 with ⟨a, b, ha, hab, rfl⟩
    have hbn : b ≤ n := (Finset.mem_Icc.mp (U.subset hJ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
    exact ⟨by rw [image_rev_Icc ha hab hbn]; exact isContiguousInterval_Icc (by omega) (by omega),
      by rw [card_image_rev_of_subset (U.subset hJ)]; exact (hU _ hJ).2⟩
  exact ⟨fun h ↦ by simpa using hdir (reverseBoard n T) h, hdir T⟩

theorem reverseBoard_mem_boardTilings_iff {T : Finpartition (Finset.Icc 1 n)} :
    reverseBoard n T ∈ boardTilings Λ n ↔ T ∈ boardTilings Λ n := by
  simp only [mem_boardTilings, isBoardTiling_reverseBoard_iff]

/-- Two partitions of `Finset.Icc 1 n` share a block iff their board reversals share a block. -/
theorem inter_parts_reverseBoard_nonempty_iff {T U : Finpartition (Finset.Icc 1 n)} :
    ((reverseBoard n T).parts ∩ (reverseBoard n U).parts).Nonempty ↔
      (T.parts ∩ U.parts).Nonempty := by
  have hdir : ∀ P Q : Finpartition (Finset.Icc 1 n), (P.parts ∩ Q.parts).Nonempty →
      ((reverseBoard n P).parts ∩ (reverseBoard n Q).parts).Nonempty := fun P Q ⟨I, hI⟩ ↦ by
    rw [Finset.mem_inter] at hI
    exact ⟨_, Finset.mem_inter.mpr
      ⟨mem_parts_reverseBoard.mpr ⟨I, hI.1, rfl⟩, mem_parts_reverseBoard.mpr ⟨I, hI.2, rfl⟩⟩⟩
  exact ⟨fun h ↦ by simpa using hdir (reverseBoard n T) (reverseBoard n U) h, hdir T U⟩

end BoardReversal

/-! ### Length Words and Equivalences with `Composition n` -/

section WordsAndCompositions

variable {Λ Λ₁ Λ₂ : Set ℕ} {n : ℕ}

/-- The finite set of positive-integer length words summing to `n` with entries in `Λ`. -/
noncomputable def boardWords (Λ : Set ℕ) (n : ℕ) : Finset (List ℕ) :=
  (@Finset.filter _ (fun c : Composition n ↦ ∀ l ∈ c.blocks, l ∈ Λ) (Classical.decPred _)
    Finset.univ).image Composition.blocks

/-- Definitional unfolding of `Finpartition.boardWords`. -/
theorem boardWords_def (Λ : Set ℕ) (n : ℕ) :
    boardWords Λ n =
      (@Finset.filter _ (fun c : Composition n ↦ ∀ l ∈ c.blocks, l ∈ Λ) (Classical.decPred _)
        Finset.univ).image Composition.blocks := by rfl

@[simp, grind =]
theorem mem_boardWords {w : List ℕ} :
    w ∈ boardWords Λ n ↔ w.sum = n ∧ ∀ l ∈ w, 1 ≤ l ∧ l ∈ Λ := by
  simp only [boardWords, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hc, hcb⟩ ↦ hcb ▸ ⟨c.blocks_sum, fun l hl ↦ ⟨c.one_le_blocks hl, hc l hl⟩⟩,
    fun ⟨hsum, hmem⟩ ↦
      ⟨⟨w, fun hl ↦ Nat.pos_of_ne_zero (by have := (hmem _ hl).1; omega), hsum⟩,
        fun l hl ↦ (hmem l hl).2, rfl⟩⟩

/-- Monotonicity of `Finpartition.boardWords` in `Λ`. -/
theorem boardWords_mono (hΛ : Λ₁ ⊆ Λ₂) (n : ℕ) : boardWords Λ₁ n ⊆ boardWords Λ₂ n := fun _ hw ↦
  mem_boardWords.mpr ⟨(mem_boardWords.mp hw).1,
    fun l hl ↦ ⟨((mem_boardWords.mp hw).2 l hl).1, hΛ ((mem_boardWords.mp hw).2 l hl).2⟩⟩

@[simp]
theorem boardWords_diff_zero (Λ : Set ℕ) (n : ℕ) : boardWords (Λ \ {0}) n = boardWords Λ n := by
  ext w; simp only [mem_boardWords, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hs, hm⟩ ↦ ⟨hs, fun l hl ↦ ⟨(hm l hl).1, (hm l hl).2.1⟩⟩,
    fun ⟨hs, hm⟩ ↦ ⟨hs, fun l hl ↦ ⟨(hm l hl).1, (hm l hl).2, by have := (hm l hl).1; omega⟩⟩⟩

@[simp]
theorem boardWords_zero (Λ : Set ℕ) : boardWords Λ 0 = {[]} := by
  ext w; simp only [mem_boardWords, Finset.mem_singleton]
  refine ⟨fun ⟨hsum, hmem⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  cases w with
  | nil => rfl
  | cons a _ => have := (hmem a (by simp)).1; simp only [List.sum_cons] at hsum; omega

theorem cons_mem_boardWords_iff {l : ℕ} {w : List ℕ} :
    l :: w ∈ boardWords Λ n ↔ 1 ≤ l ∧ l ≤ n ∧ l ∈ Λ ∧ w ∈ boardWords Λ (n - l) := by
  simp only [mem_boardWords, List.sum_cons, List.mem_cons, forall_eq_or_imp]
  exact ⟨fun ⟨hs, ⟨hl1, hlΛ⟩, hm⟩ ↦ ⟨hl1, by omega, hlΛ, by omega, hm⟩,
    fun ⟨hl1, hln, hlΛ, hs, hm⟩ ↦ ⟨by omega, ⟨hl1, hlΛ⟩, hm⟩⟩

theorem reverse_mem_boardWords_iff {w : List ℕ} :
    w.reverse ∈ boardWords Λ n ↔ w ∈ boardWords Λ n := by simp [mem_boardWords]

/-- The board tiling of `Finset.Icc 1 n` induced by `c : Composition n`, with blocks
`Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1))`. -/
def boardTilingOfComposition (c : Composition n) : Finpartition (Finset.Icc 1 n) where
  parts := Finset.univ.image fun i : Fin c.length ↦
    Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxi hxj
    dsimp only [id_eq] at hxi hxj; rw [Finset.mem_Icc] at hxi hxj
    rcases lt_or_gt_of_ne (show i ≠ j from fun h ↦ hAB (by rw [h])) with hlt | hgt
    · have := c.monotone_sizeUpTo (show (i : ℕ) + 1 ≤ j by omega); omega
    · have := c.monotone_sizeUpTo (show (j : ℕ) + 1 ≤ i by omega); omega
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      Finset.mem_Icc]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
    · rcases Finset.mem_Icc.mp hx with ⟨_, hx2⟩
      exact ⟨by omega, le_trans hx2 (c.sizeUpTo_le _)⟩
    · let j : Fin n := ⟨x - 1, by omega⟩; let i : Fin c.length := c.index j
      have h1 : c.sizeUpTo i ≤ x - 1 := c.sizeUpTo_index_le j
      have h2 : x - 1 < c.sizeUpTo (i + 1) := c.lt_sizeUpTo_index_succ j
      exact ⟨_, ⟨i, rfl⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  bot_notMem := fun hbot ↦ by
    rcases Finset.mem_image.mp hbot with ⟨i, _, hi⟩
    exact (Finset.nonempty_Icc.mpr (c.sizeUpTo_strict_mono i.isLt)).ne_empty
      (Finset.bot_eq_empty ▸ hi)

theorem mem_parts_boardTilingOfComposition {c : Composition n} {I : Finset ℕ} :
    I ∈ (boardTilingOfComposition c).parts ↔
      ∃ i : Fin c.length, I = Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1)) := by
  simp [boardTilingOfComposition, eq_comm]

theorem isBoardTiling_boardTilingOfComposition_iff {c : Composition n} :
    (boardTilingOfComposition c).IsBoardTiling Λ ↔ ∀ b ∈ c.blocks, b ∈ Λ := by
  rw [isBoardTiling_iff]
  have hcard (i : Fin c.length) :
      #(Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1))) = c.blocksFun i := by
    rw [Nat.card_Icc, c.sizeUpTo_succ' i]; omega
  refine ⟨fun hT b hb ↦ ?_, fun hc I hI ↦ ?_⟩
  · rcases List.mem_iff_get.mp hb with ⟨i, rfl⟩
    have hΛ := (hT _ (mem_parts_boardTilingOfComposition.mpr ⟨⟨i.val, i.isLt⟩, rfl⟩)).2
    rwa [hcard ⟨i.val, i.isLt⟩] at hΛ
  · rcases mem_parts_boardTilingOfComposition.mp hI with ⟨i, rfl⟩
    exact ⟨isContiguousInterval_Icc (by omega) (c.sizeUpTo_strict_mono i.isLt),
      hcard i ▸ hc _ (c.blocksFun_mem_blocks i)⟩

private def compositionAsSetOfBoardTiling (T : Finpartition (Finset.Icc 1 n)) :
    CompositionAsSet n where
  boundaries := insert 0 (T.parts.attach.image fun I ↦
    ⟨I.val.max' (T.nonempty_of_mem_parts I.property),
      Nat.lt_succ_of_le (Finset.mem_Icc.mp (T.subset I.property (Finset.max'_mem _ _))).2⟩)
  zero_mem := Finset.mem_insert_self _ _
  getLast_mem := by
    by_cases hn : n = 0
    · subst hn; exact Finset.mem_insert_self _ _
    · have hnmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, le_rfl⟩
      have hpart := T.part_mem.mpr hnmem
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨T.part n, hpart⟩,
        Finset.mem_attach _ _, Fin.ext (le_antisymm
          (Finset.mem_Icc.mp (T.subset hpart (Finset.max'_mem _ (T.nonempty_of_mem_parts hpart)))).2
          (Finset.le_max' _ n (T.mem_part_self.mpr hnmem)))⟩)

/-- The `Composition n` extracted from `T : Finpartition (Finset.Icc 1 n)` via block endpoints. -/
def compositionOfBoardTiling (T : Finpartition (Finset.Icc 1 n)) : Composition n :=
  (compositionAsSetOfBoardTiling T).toComposition

/-- The length word `List ℕ` extracted from `T : Finpartition (Finset.Icc 1 n)`. -/
def wordOfBoardTiling (T : Finpartition (Finset.Icc 1 n)) : List ℕ :=
  (compositionOfBoardTiling T).blocks

/-- Definitional unfolding of `Finpartition.wordOfBoardTiling`. -/
theorem wordOfBoardTiling_def (T : Finpartition (Finset.Icc 1 n)) :
    wordOfBoardTiling T = (compositionOfBoardTiling T).blocks := by rfl

private lemma mem_boundaries_compositionOfBoardTiling {T : Finpartition (Finset.Icc 1 n)}
    {x : Fin (n + 1)} :
    x ∈ (compositionOfBoardTiling T).boundaries ↔
      x = 0 ∨ ∃ I : Finset ℕ, ∃ hI : I ∈ T.parts,
        (x : ℕ) = I.max' (T.nonempty_of_mem_parts hI) := by
  rw [compositionOfBoardTiling, CompositionAsSet.toComposition_boundaries]
  simp only [compositionAsSetOfBoardTiling, Finset.mem_insert, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun h ↦ h.imp id fun ⟨I, hI, hm⟩ ↦ ⟨I, hI, (congrArg Fin.val hm).symm⟩,
    fun h ↦ h.imp id fun ⟨I, hI, hm⟩ ↦ ⟨I, hI, Fin.ext hm.symm⟩⟩

/-- `compositionOfBoardTiling` is a left inverse to `boardTilingOfComposition`. -/
theorem compositionOfBoardTiling_boardTilingOfComposition (c : Composition n) :
    compositionOfBoardTiling (boardTilingOfComposition c) = c := by
  apply (compositionEquiv n).injective; ext x
  change x ∈ (compositionOfBoardTiling (boardTilingOfComposition c)).boundaries ↔ x ∈ c.boundaries
  rw [mem_boundaries_compositionOfBoardTiling]
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases h with rfl | ⟨I, hI, hx⟩
    · exact ⟨0, Composition.boundary_zero c⟩
    · rcases mem_parts_boardTilingOfComposition.mp hI with ⟨i, rfl⟩
      exact ⟨i.succ, Fin.ext (by
        simpa [Composition.boundary, max'_Icc (c.sizeUpTo_strict_mono i.isLt)] using hx.symm)⟩
  · revert hk
    refine Fin.cases (fun hk ↦ Or.inl (by rw [← hk, Composition.boundary_zero])) (fun i hk ↦
      Or.inr ⟨_, mem_parts_boardTilingOfComposition.mpr ⟨i, rfl⟩,
        by rw [max'_Icc (c.sizeUpTo_strict_mono i.isLt), ← hk]; rfl⟩) k

/-- `boardTilingOfComposition` is a left inverse to `compositionOfBoardTiling` on every
`Set.univ`-board tiling. -/
theorem boardTilingOfComposition_compositionOfBoardTiling
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling Set.univ) :
    boardTilingOfComposition (compositionOfBoardTiling T) = T := by
  let c := compositionOfBoardTiling T
  suffices hsub : T.parts ⊆ (boardTilingOfComposition c).parts from (eq_of_parts_subset hsub).symm
  intro I hI; rcases (hT I hI).1 with ⟨a, b, ha, hab, rfl⟩
  have hbn : b ≤ n := (Finset.mem_Icc.mp (T.subset hI (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
  have hb_mem : (⟨b, Nat.lt_succ_of_le hbn⟩ : Fin (n + 1)) ∈ c.boundaries :=
    mem_boundaries_compositionOfBoardTiling.mpr (Or.inr ⟨_, hI, (max'_Icc hab).symm⟩)
  have ha_mem : (⟨a - 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
    rw [mem_boundaries_compositionOfBoardTiling]
    by_cases ha1 : a = 1
    · exact Or.inl (Fin.ext (by simp [ha1]))
    · have hmem1 : a - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hJ := T.part_mem.mpr hmem1
      rcases (hT _ hJ).1 with ⟨a', b', _, _, hJeq⟩
      have hmemJ := Finset.mem_Icc.mp (hJeq ▸ T.mem_part_self.mpr hmem1)
      have hb'le : b' ≤ a - 1 := by
        by_contra hgt
        have hEq := T.eq_of_mem_parts hJ hI
          (hJeq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
        have := (Finset.mem_Icc.mp (hEq ▸ T.mem_part_self.mpr hmem1)).1; omega
      have hmaxJ : (T.part (a - 1)).max' (T.nonempty_of_mem_parts hJ) ∈ Finset.Icc a' b' :=
        hJeq ▸ Finset.max'_mem (T.part (a - 1)) (T.nonempty_of_mem_parts hJ)
      exact Or.inr ⟨_, hJ, le_antisymm (Finset.le_max' _ _ (T.mem_part_self.mpr hmem1))
        (le_trans (Finset.mem_Icc.mp hmaxJ).2 hb'le)⟩
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding] at ha_mem hb_mem
  rcases ha_mem with ⟨i, hi⟩; rcases hb_mem with ⟨j, hj⟩
  have hival : (c.boundary i : ℕ) = a - 1 := congrArg Fin.val hi
  have hjval : (c.boundary j : ℕ) = b := congrArg Fin.val hj
  have hij : i < j := by by_contra hle; have := c.boundary.monotone (not_lt.mp hle); omega
  have hj_eq : (j : ℕ) = (i : ℕ) + 1 := by
    by_contra hne
    let k : Fin (c.length + 1) := ⟨(i : ℕ) + 1, lt_trans (show (i : ℕ) + 1 < j by omega) j.isLt⟩
    have hk_gt : a - 1 < (c.boundary k : ℕ) :=
      hival ▸ c.boundary.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
    have hk_lt : (c.boundary k : ℕ) < b :=
      hjval ▸ c.boundary.strictMono (Fin.lt_def.mpr (show (i : ℕ) + 1 < j by omega))
    rcases mem_boundaries_compositionOfBoardTiling.mp
      (show c.boundary k ∈ c.boundaries by simp [Composition.boundaries]) with hk0 | ⟨K, hK, hkK⟩
    · have : (c.boundary k : ℕ) = 0 := by simpa using congrArg Fin.val hk0
      omega
    · have hKI := T.eq_of_mem_parts hK hI (hkK ▸ Finset.max'_mem _ _)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have : (c.boundary k : ℕ) = b := by subst hKI; rw [hkK, max'_Icc hab]
      omega
  refine mem_parts_boardTilingOfComposition.mpr ⟨⟨i.val, by omega⟩, ?_⟩
  rw [show c.sizeUpTo i.val = a - 1 from hival,
    show c.sizeUpTo (i.val + 1) = b by simpa [Composition.boundary, hj_eq] using hjval,
    show a - 1 + 1 = a by omega]

/-- The board tiling of `[n]` induced by `w : List ℕ`, totalized as `⊥` when `w` is not a list
of positive integers summing to `n`. -/
def boardTilingOfWord (n : ℕ) (w : List ℕ) : Finpartition (Finset.Icc 1 n) :=
  if hw : w.sum = n ∧ ∀ l ∈ w, 0 < l then boardTilingOfComposition ⟨w, fun h ↦ hw.2 _ h, hw.1⟩
  else ⊥

/-- Definitional unfolding of `Finpartition.boardTilingOfWord`. -/
theorem boardTilingOfWord_def (n : ℕ) (w : List ℕ) :
    boardTilingOfWord n w =
      if hw : w.sum = n ∧ ∀ l ∈ w, 0 < l then
        boardTilingOfComposition ⟨w, fun h ↦ hw.2 _ h, hw.1⟩
      else ⊥ := by rfl

/-- Evaluating `boardTilingOfWord` on `c.blocks` recovers `boardTilingOfComposition c`. -/
theorem boardTilingOfWord_blocks (c : Composition n) :
    boardTilingOfWord n c.blocks = boardTilingOfComposition c := by
  rw [boardTilingOfWord]; split_ifs with hw
  · rfl
  · exact (hw ⟨c.blocks_sum, fun _ ↦ c.blocks_pos⟩).elim

/-- Outside valid positive words of sum `n`, `boardTilingOfWord n w` evaluates to `⊥`. -/
theorem boardTilingOfWord_of_not {w : List ℕ} (hw : ¬ (w.sum = n ∧ ∀ l ∈ w, 0 < l)) :
    boardTilingOfWord n w = ⊥ := by simp [boardTilingOfWord, hw]

private def compositionOfWord {w : List ℕ} (hw : w ∈ boardWords Λ n) : Composition n :=
  ⟨w, fun hl ↦ Nat.pos_of_ne_zero (by have := ((mem_boardWords.mp hw).2 _ hl).1; omega),
    (mem_boardWords.mp hw).1⟩

private lemma boardTilingOfWord_eq_of_mem {w : List ℕ} (hw : w ∈ boardWords Λ n) :
    boardTilingOfWord n w = boardTilingOfComposition (compositionOfWord hw) :=
  boardTilingOfWord_blocks (compositionOfWord hw)

/-- Every word `w ∈ boardWords Λ n` induces a `Λ`-board tiling. -/
theorem isBoardTiling_boardTilingOfWord {w : List ℕ} (hw : w ∈ boardWords Λ n) :
    (boardTilingOfWord n w).IsBoardTiling Λ := by
  rw [boardTilingOfWord_eq_of_mem hw, isBoardTiling_boardTilingOfComposition_iff]
  exact fun b hb ↦ ((mem_boardWords.mp hw).2 b hb).2

/-- Every word `w ∈ boardWords Λ n` maps into `boardTilings Λ n`. -/
theorem boardTilingOfWord_mem_boardTilings {w : List ℕ} (hw : w ∈ boardWords Λ n) :
    boardTilingOfWord n w ∈ boardTilings Λ n :=
  mem_boardTilings.mpr (isBoardTiling_boardTilingOfWord hw)

/-- The length word of a `Λ`-board tiling lies in `boardWords Λ n`. -/
theorem wordOfBoardTiling_mem_boardWords {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) : wordOfBoardTiling T ∈ boardWords Λ n :=
  have hrec := boardTilingOfComposition_compositionOfBoardTiling (hT.mono (Set.subset_univ _))
  mem_boardWords.mpr ⟨(compositionOfBoardTiling T).blocks_sum, fun l hl ↦
    ⟨(compositionOfBoardTiling T).one_le_blocks hl,
      isBoardTiling_boardTilingOfComposition_iff.mp (hrec.symm ▸ hT) l hl⟩⟩

/-- `wordOfBoardTiling` is a left inverse to `boardTilingOfWord n` on `boardWords Λ n`. -/
theorem wordOfBoardTiling_boardTilingOfWord {w : List ℕ} (hw : w ∈ boardWords Λ n) :
    wordOfBoardTiling (boardTilingOfWord n w) = w := by
  rw [boardTilingOfWord_eq_of_mem hw, wordOfBoardTiling,
    compositionOfBoardTiling_boardTilingOfComposition]; rfl

/-- `boardTilingOfWord n` is a left inverse to `wordOfBoardTiling` on every `Λ`-board tiling. -/
theorem boardTilingOfWord_wordOfBoardTiling {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) : boardTilingOfWord n (wordOfBoardTiling T) = T := by
  rw [wordOfBoardTiling, boardTilingOfWord_blocks]
  exact boardTilingOfComposition_compositionOfBoardTiling (hT.mono (Set.subset_univ _))

/-- Canonical equivalence between `Λ`-board tilings of `[n]` and `Λ`-restricted compositions in
`Composition n`. -/
def boardTilingsEquivComposition (Λ : Set ℕ) (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ} ≃
      {c : Composition n // ∀ b ∈ c.blocks, b ∈ Λ} :=
  ⟨fun T ↦ ⟨compositionOfBoardTiling T.val, fun b hb ↦
      ((mem_boardWords.mp (wordOfBoardTiling_mem_boardWords T.property)).2 b hb).2⟩,
    fun c ↦ ⟨boardTilingOfComposition c.val,
      isBoardTiling_boardTilingOfComposition_iff.mpr c.property⟩,
    fun T ↦ Subtype.ext <|
      boardTilingOfComposition_compositionOfBoardTiling (T.property.mono (Set.subset_univ _)),
    fun c ↦ Subtype.ext (compositionOfBoardTiling_boardTilingOfComposition c.val)⟩

@[simp]
theorem coe_boardTilingsEquivComposition_apply
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ}) :
    (boardTilingsEquivComposition Λ n T : Composition n) = compositionOfBoardTiling T.val := by rfl

@[simp]
theorem coe_boardTilingsEquivComposition_symm_apply
    (c : {c : Composition n // ∀ b ∈ c.blocks, b ∈ Λ}) :
    ((boardTilingsEquivComposition Λ n).symm c : Finpartition (Finset.Icc 1 n)) =
      boardTilingOfComposition c.val := by rfl

/-- Canonical equivalence between `Λ`-board tilings of `[n]` and `boardWords Λ n`. -/
def boardTilingsEquivWords (Λ : Set ℕ) (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ} ≃
      {w : List ℕ // w ∈ boardWords Λ n} :=
  ⟨fun T ↦ ⟨wordOfBoardTiling T.val, wordOfBoardTiling_mem_boardWords T.property⟩,
    fun w ↦ ⟨boardTilingOfWord n w.val, isBoardTiling_boardTilingOfWord w.property⟩,
    fun T ↦ Subtype.ext (boardTilingOfWord_wordOfBoardTiling T.property),
    fun w ↦ Subtype.ext (wordOfBoardTiling_boardTilingOfWord w.property)⟩

@[simp]
theorem coe_boardTilingsEquivWords_apply
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ}) :
    (boardTilingsEquivWords Λ n T : List ℕ) = wordOfBoardTiling T.val := by rfl

@[simp]
theorem coe_boardTilingsEquivWords_symm_apply (w : {w : List ℕ // w ∈ boardWords Λ n}) :
    ((boardTilingsEquivWords Λ n).symm w : Finpartition (Finset.Icc 1 n)) =
      boardTilingOfWord n w.val := by rfl

/-- The number of `Λ`-board tilings of `[n]` equals `#(boardWords Λ n)`. -/
theorem card_boardTilings_eq_card_boardWords (Λ : Set ℕ) (n : ℕ) :
    #(boardTilings Λ n) = #(boardWords Λ n) :=
  Finset.card_bij (fun T _ ↦ wordOfBoardTiling T)
    (fun _ hT ↦ wordOfBoardTiling_mem_boardWords (mem_boardTilings.mp hT))
    (fun _ h₁ _ h₂ heq ↦ by
      rw [← boardTilingOfWord_wordOfBoardTiling (mem_boardTilings.mp h₁),
        ← boardTilingOfWord_wordOfBoardTiling (mem_boardTilings.mp h₂), heq])
    (fun w hw ↦ ⟨boardTilingOfWord n w, boardTilingOfWord_mem_boardTilings hw,
      wordOfBoardTiling_boardTilingOfWord hw⟩)

end WordsAndCompositions

/-! ### Explicit Tile, Reversal, and First-Tile Word Characterizations -/

section WordTileStructure

variable {Λ : Set ℕ} {n : ℕ}

/-- Explicit description of the tiles of `boardTilingOfWord n w`: `I` is a tile iff
`w = u ++ l :: v` with `I = Finset.Icc (u.sum + 1) (u.sum + l)`. -/
theorem mem_parts_boardTilingOfWord_iff {w : List ℕ} (hw : w ∈ boardWords Set.univ n)
    {I : Finset ℕ} :
    I ∈ (boardTilingOfWord n w).parts ↔
      ∃ u l v, w = u ++ l :: v ∧ I = Finset.Icc (u.sum + 1) (u.sum + l) := by
  let c := compositionOfWord hw
  rw [boardTilingOfWord_eq_of_mem hw, mem_parts_boardTilingOfComposition]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨u, l, v, hsplit, hI⟩ ↦ ?_⟩
  · refine ⟨w.take i, w[i.val]'i.isLt, w.drop (i.val + 1), ?_, ?_⟩
    · rw [show w[i.val]'i.isLt :: w.drop (i.val + 1) =
      w.drop i.val from List.cons_getElem_drop_succ,
        List.take_append_drop]
    · rw [hi, show c.sizeUpTo i = (w.take i).sum from rfl, c.sizeUpTo_succ' i]; rfl
  · have hlen : u.length < c.length := by change u.length < w.length; rw [hsplit]; simp
    refine ⟨⟨u.length, hlen⟩, ?_⟩; rw [hI, c.sizeUpTo_succ' ⟨u.length, hlen⟩]
    change _ = Finset.Icc ((w.take u.length).sum + 1) ((w.take u.length).sum + w[u.length]'hlen)
    rw [show w.take u.length = u by rw [hsplit, List.take_left],
      show w[u.length]'hlen = l by simp [hsplit]]

/-- Singleton-tile characterization for `boardTilingOfWord n w`: `{i}` is a tile iff
`w = u ++ 1 :: v` with `u.sum + 1 = i`. -/
theorem singleton_mem_parts_boardTilingOfWord_iff {w : List ℕ} (hw : w ∈ boardWords Set.univ n)
    {i : ℕ} :
    ({i} : Finset ℕ) ∈ (boardTilingOfWord n w).parts ↔
      ∃ u v, w = u ++ 1 :: v ∧ u.sum + 1 = i := by
  rw [mem_parts_boardTilingOfWord_iff hw]
  refine ⟨fun ⟨u, l, v, hsplit, hI⟩ ↦ ?_, fun ⟨u, v, h, hs⟩ ↦ ⟨u, 1, v, h, by simp [hs]⟩⟩
  have hl1 : 1 ≤ l := ((mem_boardWords.mp hw).2 l (by simp [hsplit])).1
  have hcard := congrArg Finset.card hI; rw [Finset.card_singleton, Nat.card_Icc] at hcard
  have hleq : l = 1 := by omega
  subst hleq; have := Finset.mem_Icc.mp (hI ▸ Finset.mem_singleton_self i)
  exact ⟨u, v, hsplit, by omega⟩

private lemma sizeUpTo_reverse_aux (c : Composition n) (i : ℕ) :
    c.reverse.sizeUpTo i = n - c.sizeUpTo (c.length - i) := by
  have hsum : (c.blocks.take (c.length - i)).sum + (c.blocks.drop (c.length - i)).sum = n := by
    rw [List.sum_take_add_sum_drop, c.blocks_sum]
  dsimp [Composition.sizeUpTo]
  rw [c.reverse_blocks, List.take_reverse, List.sum_reverse, c.blocks_length]; omega

/-- Reversing a composition corresponds to board reversal of its induced tiling. -/
theorem boardTilingOfComposition_reverse (c : Composition n) :
    boardTilingOfComposition c.reverse = reverseBoard n (boardTilingOfComposition c) :=
  eq_of_parts_subset fun _ hI ↦ by
    have hlen : c.reverse.length = c.length := by
      change c.reverse.blocks.length = c.blocks.length; rw [c.reverse_blocks, List.length_reverse]
    rcases mem_parts_boardTilingOfComposition.mp hI with ⟨i, rfl⟩
    have hi : (i : ℕ) < c.length := hlen ▸ i.isLt
    let j : Fin c.length := ⟨c.length - 1 - i.val, by omega⟩
    refine mem_parts_reverseBoard.mpr ⟨_, mem_parts_boardTilingOfComposition.mpr ⟨j, rfl⟩, ?_⟩
    have hj_lt := c.sizeUpTo_strict_mono j.isLt; have hj_le := c.sizeUpTo_le (j + 1)
    rw [image_rev_Icc (by omega) hj_lt hj_le, sizeUpTo_reverse_aux, sizeUpTo_reverse_aux,
      show c.length - i.val = (j : ℕ) + 1 by dsimp only [j]; omega,
      show c.length - (i.val + 1) = j.val by dsimp only [j]; omega]
    congr 1 <;> omega

/-- Reversing a length word corresponds to board reversal of its induced tiling. -/
theorem boardTilingOfWord_reverse {w : List ℕ} (hw : w ∈ boardWords Set.univ n) :
    boardTilingOfWord n w.reverse = reverseBoard n (boardTilingOfWord n w) := by
  let c := compositionOfWord hw
  rw [boardTilingOfWord_eq_of_mem hw,
    show boardTilingOfWord n w.reverse = boardTilingOfComposition c.reverse by
      simpa [c, compositionOfWord, Composition.reverse_blocks]
        using boardTilingOfWord_blocks c.reverse,
    boardTilingOfComposition_reverse]

/-- Reversing a board tiling reverses its length word. -/
theorem wordOfBoardTiling_reverseBoard {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Set.univ) :
    wordOfBoardTiling (reverseBoard n T) = (wordOfBoardTiling T).reverse := by
  have hw := wordOfBoardTiling_mem_boardWords hT
  rw [← boardTilingOfWord_wordOfBoardTiling hT, ← boardTilingOfWord_reverse hw,
    wordOfBoardTiling_boardTilingOfWord (reverse_mem_boardWords_iff.mpr hw),
    boardTilingOfWord_wordOfBoardTiling hT]

/-- Prepending `l` (`1 ≤ l ≤ n`) to `w ∈ boardWords Λ (n - l)` places the initial tile
`Finset.Icc 1 l` at position `1`. -/
theorem part_one_boardTilingOfWord_cons {l : ℕ} {w : List ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hw : w ∈ boardWords Λ (n - l)) :
    (boardTilingOfWord n (l :: w)).part 1 = Finset.Icc 1 l :=
  Finpartition.part_eq_of_mem _
    ((mem_parts_boardTilingOfWord_iff (cons_mem_boardWords_iff.mpr
      ⟨hl1, hln, trivial, boardWords_mono (Set.subset_univ _) _ hw⟩)).mpr ⟨[], l, w, rfl, by simp⟩)
    (Finset.mem_Icc.mpr ⟨le_rfl, hl1⟩)

/-- For `1 ≤ n` and `w ∈ boardWords Λ n`, `w = #((boardTilingOfWord n w).part 1) :: w.tail`. -/
theorem eq_card_part_one_cons_tail {w : List ℕ} (hw : w ∈ boardWords Λ n) (hn : 1 ≤ n) :
    w = #((boardTilingOfWord n w).part 1) :: w.tail := by
  cases w with
  | nil => have hsum := (mem_boardWords.mp hw).1; simp at hsum; omega
  | cons l t =>
    rcases cons_mem_boardWords_iff.mp hw with ⟨hl1, hln, _, ht⟩
    rw [part_one_boardTilingOfWord_cons hl1 hln ht, Nat.card_Icc]; simp

/-- For `1 ≤ n` and a `Λ`-board tiling `T` of `[n]`,
`wordOfBoardTiling T = #(T.part 1) :: (wordOfBoardTiling T).tail`. -/
theorem wordOfBoardTiling_eq_cons_tail {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) :
    wordOfBoardTiling T = #(T.part 1) :: (wordOfBoardTiling T).tail := by
  have heq := eq_card_part_one_cons_tail (wordOfBoardTiling_mem_boardWords hT) hn
  rwa [boardTilingOfWord_wordOfBoardTiling hT] at heq

/-- For `1 ≤ n` and a `Λ`-board tiling `T` of `[n]`, `(wordOfBoardTiling T).head?` is
`some #(T.part 1)`. -/
theorem head?_wordOfBoardTiling {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) :
    (wordOfBoardTiling T).head? = some #(T.part 1) := by
  rw [wordOfBoardTiling_eq_cons_tail hT hn]; rfl

theorem singleton_one_mem_parts_iff_head?_wordOfBoardTiling {T : Finpartition (Finset.Icc 1 n)}
    (hT : T.IsBoardTiling Λ) (hn : 1 ≤ n) :
    ({1} : Finset ℕ) ∈ T.parts ↔ (wordOfBoardTiling T).head? = some 1 := by
  rw [singleton_one_mem_parts_iff hn, head?_wordOfBoardTiling hT hn, Option.some.injEq]

end WordTileStructure

/-! ### Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- The type of `{1, 2}`-board tilings of `[3]` is nontrivial (containing `[1, 1, 1]` and
`[2, 1]`). -/
instance instNontrivialBoardTilingsThree :
    Nontrivial {T : Finpartition (Finset.Icc 1 3) // T.IsBoardTiling ({1, 2} : Set ℕ)} := by
  have hw : ([2, 1] : List ℕ) ∈ boardWords ({1, 2} : Set ℕ) 3 := mem_boardWords.mpr ⟨rfl, by simp⟩
  refine ⟨⟨⊥, isBoardTiling_bot_iff.mpr (Or.inl (by simp))⟩,
    ⟨boardTilingOfWord 3 [2, 1], isBoardTiling_boardTilingOfWord hw⟩, fun heq ↦ ?_⟩
  have hpart := congrArg (fun x ↦ #(x.val.part 1)) heq
  have hbot := (singleton_one_mem_parts_iff (T := (⊥ : Finpartition (Finset.Icc 1 3)))
    (by omega)).mp (Finpartition.mem_bot_iff.mpr ⟨1, by simp, rfl⟩)
  rw [hbot, part_one_boardTilingOfWord_cons (by omega) (by omega)
    (cons_mem_boardWords_iff.mp hw).2.2.2] at hpart
  simp at hpart

/-- The indiscrete partition of `[3]` is not a `{1, 2}`-board tiling (violating `#I ∈ Λ`). -/
theorem indiscrete_notMem_boardTilings_one_two_three (hne : Finset.Icc 1 3 ≠ ⊥) :
    Finpartition.indiscrete hne ∉ boardTilings ({1, 2} : Set ℕ) 3 := fun hT ↦ by
  have := ((mem_boardTilings.mp hT) _ (Finset.mem_singleton_self (Finset.Icc 1 3))).2
  simp [Nat.card_Icc] at this

/-- The partition `{{1, 3}, {2}}` of `[3]` has all block sizes in `{1, 2}` yet is not a
`{1, 2}`-board tiling because `{1, 3}` is not a contiguous interval. -/
theorem exists_not_isBoardTiling_card_mem :
    ∃ T : Finpartition (Finset.Icc 1 3),
      (∀ I ∈ T.parts, #I ∈ ({1, 2} : Set ℕ)) ∧ T ∉ boardTilings ({1, 2} : Set ℕ) 3 := by
  let T : Finpartition (Finset.Icc 1 3) :=
    { parts := {{1, 3}, {2}}, sup_parts := by decide, bot_notMem := by decide
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
          first | exact (hAB rfl).elim | decide }
  refine ⟨T, fun I hI ↦ (by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> simp), fun hT ↦ ?_⟩
  rcases ((mem_boardTilings.mp hT) {1, 3} (by simp [T])).1 with ⟨a, b, _, _, heq⟩
  have h1 := Finset.mem_Icc.mp (heq ▸ (by simp : 1 ∈ ({1, 3} : Finset ℕ)))
  have h3 := Finset.mem_Icc.mp (heq ▸ (by simp : 3 ∈ ({1, 3} : Finset ℕ)))
  have h2 : 2 ∈ ({1, 3} : Finset ℕ) := heq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp at h2

end Witnesses

end Finpartition
