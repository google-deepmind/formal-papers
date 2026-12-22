module

public import PaperLib.Combinatorics.Enumerative.ColoredTiling.Basic

/-!
# Breakable Colored Board Tilings and Convolution Identities

Breakability theory for one-dimensional interval partitions and colored board tilings of `[n + k]`.
A board tiling `T : Finpartition (Finset.Icc 1 N)` is *breakable* at position `n` if no block
`I ∈ T.parts` contains both `n` and `n + 1`. Partitioning `coloredBoardTilings a (n + k)` into
breakable and non-breakable tilings at `n` yields explicit combinatorial bijections proving the
breakable-tiling convolution identity for `coloredTilingCount a (n + k)` in both finite-sum and
infinite-sum (`HasSum` / `tsum`) forms.

## Main definitions

- `PaperLib.Finpartition.IsBreakableAt`, `PaperLib.Finpartition.instDecidableIsBreakableAt`:
  breakability predicate on `Finpartition (Finset.Icc 1 N)` and its decidability instance.

## Main results

- `PaperLib.Finpartition.isBreakableAt_iff`, `PaperLib.Finpartition.isBreakableAt_iff_part_ne`,
  `PaperLib.Finpartition.isBreakableAt_zero`, `PaperLib.Finpartition.isBreakableAt_self`:
  boundary and distinct-block characterizations of breakability.
- `PaperLib.Finpartition.card_filter_isBreakableAt_coloredBoardTilings`,
  `PaperLib.Finpartition.card_filter_not_isBreakableAt_coloredBoardTilings`: combinatorial
  bijections counting breakable and non-breakable `a`-colored board tilings of `[n + k]` at `n`.
- `PaperLib.Finpartition.coloredTilingCount_add_eq_finite`,
  `PaperLib.Finpartition.support_coloredTilingCount_convolution_subset`,
  `PaperLib.Finpartition.hasSum_coloredTilingCount_convolution`,
  `PaperLib.Finpartition.coloredTilingCount_add_eq_tsum`: finite-sum and unconditional
  `HasSum` / `tsum` master convolution identities for `coloredTilingCount a (n + k)`.
- `PaperLib.Finpartition.isBreakableAt_one_two_one`,
  `PaperLib.Finpartition.not_isBreakableAt_one_two_two`,
  `PaperLib.Finpartition.not_isBreakableAt_indiscrete_three`: positive and negative breakability
  witnesses.

## References

- Arthur T. Benjamin and Jennifer J. Quinn, *Proofs that Really Count*, Dolciani Mathematical
  Expositions, American Mathematical Society (2003), doi:`10.5948/9781614442080`.
- Louis Comtet, *Advanced Combinatorics*, Springer (1974), doi:`10.1007/978-94-010-2196-8`.
* Tomislav Došlić, Luka Podrug, *Identities for full-history Horadam sequences*,
  arXiv:2212.06734 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset _root_.Finpartition

namespace PaperLib.Finpartition

/-! ### Breakability at a Position -/

section BreakablePredicate

/-- A partition `T : Finpartition (Finset.Icc 1 N)` is *breakable* at position `n` if no block
`I ∈ T.parts` contains both `n` and `n + 1`. -/
def IsBreakableAt {N : ℕ} (T : Finpartition (Finset.Icc 1 N)) (n : ℕ) : Prop :=
  ∀ I ∈ T.parts, ¬ (n ∈ I ∧ n + 1 ∈ I)

/-- Definitional unfolding of `PaperLib.Finpartition.IsBreakableAt`. -/
theorem isBreakableAt_def {N : ℕ} (T : Finpartition (Finset.Icc 1 N)) (n : ℕ) :
    IsBreakableAt T n = ∀ I ∈ T.parts, ¬ (n ∈ I ∧ n + 1 ∈ I) := by rfl

/-- Characterization of `PaperLib.Finpartition.IsBreakableAt`. -/
@[grind =]
theorem isBreakableAt_iff {N : ℕ} {T : Finpartition (Finset.Icc 1 N)} {n : ℕ} :
    IsBreakableAt T n ↔ ∀ I ∈ T.parts, ¬ (n ∈ I ∧ n + 1 ∈ I) := by rfl

/-- Decidability of `PaperLib.Finpartition.IsBreakableAt`. -/
instance instDecidableIsBreakableAt {N : ℕ} (T : Finpartition (Finset.Icc 1 N)) (n : ℕ) :
    Decidable (IsBreakableAt T n) :=
  decidable_of_iff (∀ I ∈ T.parts, ¬ (n ∈ I ∧ n + 1 ∈ I)) isBreakableAt_iff.symm

/-- For `1 ≤ n < N`, `T : Finpartition (Finset.Icc 1 N)` is breakable at `n` iff the blocks
containing `n` and `n + 1` are distinct. -/
theorem isBreakableAt_iff_part_ne {N : ℕ} {T : Finpartition (Finset.Icc 1 N)} {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < N) :
    IsBreakableAt T n ↔ T.part n ≠ T.part (n + 1) := by
  have hn_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_lt hnN⟩
  have hns_mem : n + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
  refine ⟨fun hb heq ↦ ?_, fun hne I hI ⟨hnI, hnsI⟩ ↦ hne ?_⟩
  · exact hb (T.part n) (T.part_mem.mpr hn_mem)
      ⟨T.mem_part_self.mpr hn_mem, heq ▸ T.mem_part_self.mpr hns_mem⟩
  · exact (T.part_eq_of_mem hI hnI).trans (T.part_eq_of_mem hI hnsI).symm

/-- Every partition of `[N]` is vacuously breakable at `0`. -/
theorem isBreakableAt_zero {N : ℕ} (T : Finpartition (Finset.Icc 1 N)) : IsBreakableAt T 0 := by
  intro I hI ⟨h0, _⟩
  have hmem := Finset.mem_Icc.mp (T.subset hI h0)
  omega

/-- Every partition of `[n]` is vacuously breakable at `n`. -/
theorem isBreakableAt_self {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : IsBreakableAt T n := by
  intro I hI ⟨_, hns⟩
  have hmem := Finset.mem_Icc.mp (T.subset hI hns)
  omega

end BreakablePredicate

/-! ### Breakable and Spanning Splits on Colored Words -/

section WordSplitting

private def breakWordAt : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [], _ => ([], [])
  | (i, c) :: rest, n =>
    if n < i then ([], (i, c) :: rest)
    else
      let r := breakWordAt rest (n - i)
      ((i, c) :: r.1, r.2)

private def straddleWordAt : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ)
  | [], _ => ([], 0, 0, [])
  | (i, c) :: rest, n =>
    if n < i then ([], i, c, rest)
    else
      let r := straddleWordAt rest (n - i)
      ((i, c) :: r.1, r.2.1, r.2.2.1, r.2.2.2)

private lemma breakWordAt_eq_of_append {u v : List (ℕ × ℕ)} (hv : ∀ p ∈ v, 1 ≤ p.1) :
    breakWordAt (u ++ v) (u.map Prod.fst).sum = (u, v) := by
  induction u with
  | nil =>
    cases v with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨i, c⟩
      have hi : 1 ≤ i := hv (i, c) List.mem_cons_self
      simp [breakWordAt, Nat.pos_of_ne_zero (by omega : i ≠ 0)]
  | cons p u' ih =>
    rcases p with ⟨i, c⟩
    simp only [List.cons_append, List.map_cons, List.sum_cons, breakWordAt]
    have hnot : ¬ i + (u'.map Prod.fst).sum < i := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [ih]

private lemma straddleWordAt_eq_of_append {u v : List (ℕ × ℕ)} {i c n : ℕ}
    (h1 : (u.map Prod.fst).sum < n) (h2 : n < (u.map Prod.fst).sum + i) :
    straddleWordAt (u ++ (i, c) :: v) n = (u, i, c, v) := by
  induction u generalizing n with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_add] at h1 h2
    simp [straddleWordAt, h2]
  | cons p u' ih =>
    rcases p with ⟨i', c'⟩
    simp only [List.map_cons, List.sum_cons] at h1 h2
    simp only [List.cons_append, straddleWordAt]
    have hnot : ¬ n < i' := by omega
    simp only [hnot, ↓reduceIte]
    rw [ih (by omega) (by omega)]

private lemma exists_breakable_or_straddle (w : List (ℕ × ℕ)) (hw : ∀ p ∈ w, 1 ≤ p.1)
    {n : ℕ} (hn : n ≤ (w.map Prod.fst).sum) :
    (∃ u v, w = u ++ v ∧ (u.map Prod.fst).sum = n) ∨
      (∃ u i c v, w = u ++ (i, c) :: v ∧
        (u.map Prod.fst).sum < n ∧ n < (u.map Prod.fst).sum + i) := by
  induction w generalizing n with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.le_zero] at hn
    subst hn
    exact Or.inl ⟨[], [], rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    have hrest : ∀ q ∈ rest, 1 ≤ q.1 := fun q hq ↦ hw q (List.mem_cons_of_mem _ hq)
    rcases lt_trichotomy n i with hlt | hEq_ni | hgt
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact Or.inl ⟨[], (i, c) :: rest, rfl, rfl⟩
      · exact Or.inr ⟨[], i, c, rest, rfl, by simpa using hn0, by simpa using hlt⟩
    · refine Or.inl ⟨[(i, c)], rest, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact hEq_ni.symm
    · simp only [List.map_cons, List.sum_cons] at hn
      rcases ih hrest (by omega : n - i ≤ (rest.map Prod.fst).sum) with
        ⟨u, v, hsplit, hsum⟩ | ⟨u, i', c', v, hsplit, h1, h2⟩
      · exact Or.inl ⟨(i, c) :: u, v, by rw [hsplit]; rfl, by simp [hsum]; omega⟩
      · exact Or.inr ⟨(i, c) :: u, i', c', v, by rw [hsplit]; rfl,
          by simp only [List.map_cons, List.sum_cons]; omega,
          by simp only [List.map_cons, List.sum_cons]; omega⟩

private lemma not_isBreakableAt_coloredBoardTilingOfWord_iff {a : ℕ → ℕ} {n k : ℕ}
    {w : List (ℕ × ℕ)} (hw : w ∈ coloredBoardWords a (n + k)) :
    ¬ IsBreakableAt (coloredBoardTilingOfWord (n + k) w).1 n ↔
      ∃ u i c v, w = u ++ (i, c) :: v ∧
        (u.map Prod.fst).sum < n ∧ n < (u.map Prod.fst).sum + i := by
  rcases mem_coloredBoardWords.mp hw with ⟨hsum, hmem⟩
  have hw_univ : w.map Prod.fst ∈ boardWords Set.univ (n + k) :=
    mem_boardWords.mpr ⟨hsum, fun l hl ↦ by
      rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
      exact ⟨(hmem p hp).1, trivial⟩⟩
  rw [coloredBoardTilingOfWord_fst, isBreakableAt_iff]
  push Not
  constructor
  · rintro ⟨I, hI, hnI, hnsI⟩
    rcases (mem_parts_boardTilingOfWord_iff hw_univ).mp hI with ⟨u', l, v', hmap, hIeq⟩
    have hlen_lt : u'.length < w.length := by
      have hm := congrArg List.length hmap
      simp only [List.length_map, List.length_append, List.length_cons] at hm
      omega
    let u := w.take u'.length
    let p := w[u'.length]'hlen_lt
    let v := w.drop (u'.length + 1)
    have hsplit : w = u ++ p :: v := by
      change w = w.take u'.length ++ w[u'.length]'hlen_lt :: w.drop (u'.length + 1)
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    have hu_map : u.map Prod.fst = u' := by
      have ht := congrArg (List.take u'.length) hmap
      rw [← List.map_take, List.take_left' (by simp)] at ht
      exact ht
    have hp1 : p.1 = l := by
      have hg := congrArg (fun xs : List ℕ ↦ xs[u'.length]?) hmap
      have hLHS : (w.map Prod.fst)[u'.length]? = some p.1 := by simp [hlen_lt, p]
      have hRHS : (u' ++ l :: v')[u'.length]? = some l := by simp
      rw [hLHS, hRHS] at hg
      exact Option.some.inj hg
    rw [hIeq, Finset.mem_Icc] at hnI hnsI
    refine ⟨u, p.1, p.2, v, hsplit, ?_, ?_⟩
    · rw [hu_map]; omega
    · rw [hu_map, hp1]; omega
  · rintro ⟨u, i, c, v, hsplit, h1, h2⟩
    refine ⟨Finset.Icc ((u.map Prod.fst).sum + 1) ((u.map Prod.fst).sum + i), ?_,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [mem_parts_boardTilingOfWord_iff hw_univ]
    refine ⟨u.map Prod.fst, i, v.map Prod.fst, ?_, rfl⟩
    have := congrArg (List.map Prod.fst) hsplit
    simpa using this

private lemma not_both_breakable_and_straddle {u₁ v₁ u₂ v₂ : List (ℕ × ℕ)} {i c n : ℕ}
    (hu₁ : ∀ p ∈ u₁, 1 ≤ p.1)
    (heq : u₁ ++ v₁ = u₂ ++ (i, c) :: v₂)
    (hs₁ : (u₁.map Prod.fst).sum = n)
    (h1 : (u₂.map Prod.fst).sum < n) (h2 : n < (u₂.map Prod.fst).sum + i) : False := by
  induction u₁ generalizing u₂ n with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hs₁
    omega
  | cons p₁ u₁' ih =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      simp only [List.map_nil, List.sum_nil, zero_add] at h2
      simp only [List.map_cons, List.sum_cons] at hs₁
      omega
    | cons p₂ u₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simp only [List.map_cons, List.sum_cons] at hs₁ h1 h2
      exact ih (fun q hq ↦ hu₁ q (List.mem_cons_of_mem _ hq)) htail
        (n := n - p₁.1) (by omega) (by omega) (by omega)

private lemma isBreakableAt_coloredBoardTilingOfWord_iff {a : ℕ → ℕ} {n k : ℕ}
    {w : List (ℕ × ℕ)} (hw : w ∈ coloredBoardWords a (n + k)) :
    IsBreakableAt (coloredBoardTilingOfWord (n + k) w).1 n ↔
      ∃ u v, w = u ++ v ∧ (u.map Prod.fst).sum = n := by
  rcases mem_coloredBoardWords.mp hw with ⟨hsum, hmem⟩
  rw [← not_iff_not, not_isBreakableAt_coloredBoardTilingOfWord_iff hw]
  constructor
  · rintro ⟨u₂, i, c, v₂, heq₂, h1, h2⟩ ⟨u₁, v₁, heq₁, hs₁⟩
    exact not_both_breakable_and_straddle
      (fun q hq ↦ (hmem q (by rw [heq₁]; exact List.mem_append_left v₁ hq)).1)
      (heq₁.symm.trans heq₂) hs₁ h1 h2
  · intro hnot
    rcases exists_breakable_or_straddle w (fun p hp ↦ (hmem p hp).1) (n := n)
        (by rw [hsum]; omega) with hbrk | hstr
    · exact (hnot hbrk).elim
    · exact hstr

end WordSplitting

/-! ### Combinatorial Partition and Master Convolution Identity -/

section ConvolutionIdentity

/-- The number of `a`-colored board tilings of `[n + k]` that are breakable at `n` equals
`coloredTilingCount a n * coloredTilingCount a k`. -/
theorem card_filter_isBreakableAt_coloredBoardTilings (a : ℕ → ℕ) (n k : ℕ) :
    #((coloredBoardTilings a (n + k)).filter fun p ↦ IsBreakableAt p.1 n) =
      coloredTilingCount a n * coloredTilingCount a k := by
  classical
  rw [coloredTilingCount_eq_card_coloredBoardWords, coloredTilingCount_eq_card_coloredBoardWords,
    ← Finset.card_product]
  refine Finset.card_bij
    (fun p _ ↦ breakWordAt (coloredWordOfBoardTiling p.1 p.2) n) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hbrk⟩
    have hp_valid := mem_coloredBoardTilings.mp hmem
    have hw := coloredWordOfBoardTiling_mem_coloredBoardWords hp_valid
    have hbrk_w :
        IsBreakableAt
          (coloredBoardTilingOfWord (n + k) (coloredWordOfBoardTiling p.1 p.2)).1 n := by
      rwa [coloredBoardTilingOfWord_coloredWordOfBoardTiling hp_valid]
    rcases (isBreakableAt_coloredBoardTilingOfWord_iff hw).mp hbrk_w with ⟨u, v, hsplit, hsum_u⟩
    have hw_mem := mem_coloredBoardWords.mp hw
    have hv_pos : ∀ q ∈ v, 1 ≤ q.1 := fun q hq ↦ (hw_mem.2 q (by rw [hsplit]; simp [hq])).1
    have hbw : breakWordAt (coloredWordOfBoardTiling p.1 p.2) n = (u, v) := by
      rw [hsplit, ← hsum_u]
      exact breakWordAt_eq_of_append hv_pos
    rw [hbw]
    refine Finset.mem_product.mpr ⟨mem_coloredBoardWords.mpr ⟨hsum_u, fun q hq ↦ ?_⟩,
      mem_coloredBoardWords.mpr ⟨?_, fun q hq ↦ ?_⟩⟩
    · exact hw_mem.2 q (by rw [hsplit]; simp [hq])
    · dsimp only
      have htot := hw_mem.1
      rw [hsplit, List.map_append, List.sum_append, hsum_u] at htot
      omega
    · exact hw_mem.2 q (by rw [hsplit]; simp [hq])
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := mem_coloredBoardTilings.mp (Finset.mem_filter.mp hp₁).1
    have h2 := mem_coloredBoardTilings.mp (Finset.mem_filter.mp hp₂).1
    have hw₁ := coloredWordOfBoardTiling_mem_coloredBoardWords h1
    have hw₂ := coloredWordOfBoardTiling_mem_coloredBoardWords h2
    have hb₁ :
        IsBreakableAt
          (coloredBoardTilingOfWord (n + k) (coloredWordOfBoardTiling p₁.1 p₁.2)).1 n := by
      rw [coloredBoardTilingOfWord_coloredWordOfBoardTiling h1]
      exact (Finset.mem_filter.mp hp₁).2
    have hb₂ :
        IsBreakableAt
          (coloredBoardTilingOfWord (n + k) (coloredWordOfBoardTiling p₂.1 p₂.2)).1 n := by
      rw [coloredBoardTilingOfWord_coloredWordOfBoardTiling h2]
      exact (Finset.mem_filter.mp hp₂).2
    rcases (isBreakableAt_coloredBoardTilingOfWord_iff hw₁).mp hb₁ with ⟨u₁, v₁, hs₁, hsum₁⟩
    rcases (isBreakableAt_coloredBoardTilingOfWord_iff hw₂).mp hb₂ with ⟨u₂, v₂, hs₂, hsum₂⟩
    have hv₁ : ∀ q ∈ v₁, 1 ≤ q.1 :=
      fun q hq ↦ ((mem_coloredBoardWords.mp hw₁).2 q (by rw [hs₁]; simp [hq])).1
    have hv₂ : ∀ q ∈ v₂, 1 ≤ q.1 :=
      fun q hq ↦ ((mem_coloredBoardWords.mp hw₂).2 q (by rw [hs₂]; simp [hq])).1
    have hbw₁ : breakWordAt (coloredWordOfBoardTiling p₁.1 p₁.2) n = (u₁, v₁) := by
      rw [hs₁, ← hsum₁]
      exact breakWordAt_eq_of_append hv₁
    have hbw₂ : breakWordAt (coloredWordOfBoardTiling p₂.1 p₂.2) n = (u₂, v₂) := by
      rw [hs₂, ← hsum₂]
      exact breakWordAt_eq_of_append hv₂
    rw [hbw₁, hbw₂] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hwEq : coloredWordOfBoardTiling p₁.1 p₁.2 = coloredWordOfBoardTiling p₂.1 p₂.2 :=
      hs₁.trans hs₂.symm
    have hrec₁ := coloredBoardTilingOfWord_coloredWordOfBoardTiling h1
    have hrec₂ := coloredBoardTilingOfWord_coloredWordOfBoardTiling h2
    exact (hrec₁.symm.trans (by rw [hwEq])).trans hrec₂
  · rintro ⟨u, v⟩ huv
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rcases mem_coloredBoardWords.mp hu with ⟨hsum_u, hmem_u⟩
    rcases mem_coloredBoardWords.mp hv with ⟨hsum_v, hmem_v⟩
    have huv_mem : u ++ v ∈ coloredBoardWords a (n + k) :=
      mem_coloredBoardWords.mpr ⟨by simp [hsum_u, hsum_v], fun q hq ↦ by
        rcases List.mem_append.mp hq with hqu | hqv
        · exact hmem_u q hqu
        · exact hmem_v q hqv⟩
    refine ⟨coloredBoardTilingOfWord (n + k) (u ++ v), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_coloredBoardTilings.mpr (isColoredBoardTiling_coloredBoardTilingOfWord huv_mem)
    · exact (isBreakableAt_coloredBoardTilingOfWord_iff huv_mem).mpr ⟨u, v, rfl, hsum_u⟩
    · have hw_rec := coloredWordOfBoardTiling_coloredBoardTilingOfWord huv_mem
      dsimp only at hw_rec
      rw [hw_rec, ← hsum_u]
      exact breakWordAt_eq_of_append fun q hq ↦ (hmem_v q hq).1

private structure StraddleSplit where
  i : ℕ
  j : ℕ
  c : ℕ
  u : List (ℕ × ℕ)
  v : List (ℕ × ℕ)
  deriving DecidableEq

private noncomputable def straddleDomain (a : ℕ → ℕ) (n k : ℕ) : Finset StraddleSplit :=
  ((Finset.Icc 2 (n + k)).filter fun i ↦ 0 < a i).biUnion fun i ↦
    (Finset.Icc 1 (i - 1)).biUnion fun j ↦
      (Finset.range (a i)).biUnion fun c ↦
        if j ≤ n ∧ i - j ≤ k then
          (coloredBoardWords a (n - j) ×ˢ coloredBoardWords a (k - (i - j))).image fun uv ↦
            ⟨i, j, c, uv.1, uv.2⟩
        else ∅

private lemma mem_straddleDomain {a : ℕ → ℕ} {n k : ℕ} {t : StraddleSplit} :
    t ∈ straddleDomain a n k ↔
      2 ≤ t.i ∧ t.i ≤ n + k ∧ 0 < a t.i ∧
        1 ≤ t.j ∧ t.j ≤ t.i - 1 ∧ t.c < a t.i ∧
        t.j ≤ n ∧ t.i - t.j ≤ k ∧
        t.u ∈ coloredBoardWords a (n - t.j) ∧
        t.v ∈ coloredBoardWords a (k - (t.i - t.j)) := by
  rcases t with ⟨i, j, c, u, v⟩
  dsimp only
  simp only [straddleDomain, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_range]
  constructor
  · rintro ⟨i', ⟨⟨hi2, hik⟩, hai⟩, j', ⟨hj1, hji⟩, c', hc', hmem⟩
    split_ifs at hmem with hjn
    · simp only [Finset.mem_image, Finset.mem_product] at hmem
      rcases hmem with ⟨⟨u', v'⟩, ⟨hu', hv'⟩, hEq⟩
      cases hEq
      exact ⟨hi2, hik, hai, hj1, hji, hc', hjn.1, hjn.2, hu', hv'⟩
    · simp at hmem
  · rintro ⟨hi2, hik, hai, hj1, hji, hc', hjn, hijk, hu, hv⟩
    refine ⟨i, ⟨⟨hi2, hik⟩, hai⟩, j, ⟨hj1, hji⟩, c, hc', ?_⟩
    split_ifs with hcond
    · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · exact (hcond ⟨hjn, hijk⟩).elim

private lemma card_straddleDomain (a : ℕ → ℕ) (n k : ℕ) :
    #(straddleDomain a n k) =
      ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          coloredTilingCount a ((n : ℤ) - j) * coloredTilingCount a ((k : ℤ) - i + j) := by
  rw [straddleDomain, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_biUnion]
    · trans ∑ j ∈ Finset.Icc 1 (i - 1),
          a i * (coloredTilingCount a ((n : ℤ) - j) * coloredTilingCount a ((k : ℤ) - i + j))
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≤ i - 1 := (Finset.mem_Icc.mp hj).2
        rw [Finset.card_biUnion]
        · have hconst : ∀ c ∈ Finset.range (a i),
              #(if j ≤ n ∧ i - j ≤ k then
                  (coloredBoardWords a (n - j) ×ˢ coloredBoardWords a (k - (i - j))).image
                    fun uv ↦ (⟨i, j, c, uv.1, uv.2⟩ : StraddleSplit)
                else ∅) =
                coloredTilingCount a ((n : ℤ) - j) *
                  coloredTilingCount a ((k : ℤ) - i + j) := by
            intro c _
            split_ifs with hjn
            · rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
                  rcases p₁ with ⟨u₁, v₁⟩
                  rcases p₂ with ⟨u₂, v₂⟩
                  simp only [StraddleSplit.mk.injEq] at h
                  exact Prod.ext h.2.2.2.1 h.2.2.2.2),
                Finset.card_product, ← coloredTilingCount_eq_card_coloredBoardWords,
                ← coloredTilingCount_eq_card_coloredBoardWords,
                show (n : ℤ) - (j : ℤ) = ((n - j : ℕ) : ℤ) by omega,
                show (k : ℤ) - (i : ℤ) + (j : ℤ) = ((k - (i - j) : ℕ) : ℤ) by omega]
            · rw [Finset.card_empty]
              rcases not_and_or.mp hjn with hnj | hkij
              · have hlt : (n : ℤ) - (j : ℤ) < 0 := by omega
                rw [coloredTilingCount_of_neg a hlt, zero_mul]
              · have hlt : (k : ℤ) - (i : ℤ) + (j : ℤ) < 0 := by omega
                rw [coloredTilingCount_of_neg a hlt, mul_zero]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
        · intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          split_ifs at ht₁ ht₂ with hjn
          · rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp ht₂ with ⟨_, _, hEq⟩
            exact hne (congrArg StraddleSplit.c hEq).symm
          · simp at ht₁
      · rw [← Finset.mul_sum]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_biUnion.mp ht₁ with ⟨c₁, _, ht₁'⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨c₂, _, ht₂'⟩
      split_ifs at ht₁' ht₂' with h1 h2
      · rcases Finset.mem_image.mp ht₁' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht₂' with ⟨_, _, hEq⟩
        exact hne (congrArg StraddleSplit.j hEq).symm
      · simp at ht₂'
      · simp at ht₁'
      · simp at ht₁'
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_biUnion.mp ht₁ with ⟨j₁, _, ht₁'⟩
    rcases Finset.mem_biUnion.mp ht₁' with ⟨c₁, _, ht₁''⟩
    rcases Finset.mem_biUnion.mp ht₂ with ⟨j₂, _, ht₂'⟩
    rcases Finset.mem_biUnion.mp ht₂' with ⟨c₂, _, ht₂''⟩
    split_ifs at ht₁'' ht₂'' with h1 h2
    · rcases Finset.mem_image.mp ht₁'' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht₂'' with ⟨_, _, hEq⟩
      exact hne (congrArg StraddleSplit.i hEq).symm
    · simp at ht₂''
    · simp at ht₁''
    · simp at ht₁''

/-- The number of `a`-colored board tilings of `[n + k]` that are not breakable at `n` equals
`∑ i ∈ (Finset.Icc 2 (n + k)).filter (0 < a ·), a i * ∑ j ∈ Icc 1 (i - 1), S_{n-j} * S_{k-i+j}`.
-/
theorem card_filter_not_isBreakableAt_coloredBoardTilings (a : ℕ → ℕ) (n k : ℕ) :
    #((coloredBoardTilings a (n + k)).filter fun p ↦ ¬ IsBreakableAt p.1 n) =
      ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          coloredTilingCount a ((n : ℤ) - j) * coloredTilingCount a ((k : ℤ) - i + j) := by
  rw [← card_straddleDomain a n k]
  refine Finset.card_bij
    (fun p _ ↦
      let r := straddleWordAt (coloredWordOfBoardTiling p.1 p.2) n
      ⟨r.2.1, n - (r.1.map Prod.fst).sum, r.2.2.1, r.1, r.2.2.2⟩) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hnbrk⟩
    have hp_valid := mem_coloredBoardTilings.mp hmem
    have hw := coloredWordOfBoardTiling_mem_coloredBoardWords hp_valid
    have hnbrk_w :
        ¬ IsBreakableAt
          (coloredBoardTilingOfWord (n + k) (coloredWordOfBoardTiling p.1 p.2)).1 n := by
      rwa [coloredBoardTilingOfWord_coloredWordOfBoardTiling hp_valid]
    rcases (not_isBreakableAt_coloredBoardTilingOfWord_iff hw).mp hnbrk_w with
      ⟨u, i, c, v, hsplit, h1, h2⟩
    have hw_mem := mem_coloredBoardWords.mp hw
    have hstr := straddleWordAt_eq_of_append (v := v) (c := c) h1 h2
    rw [← hsplit] at hstr
    dsimp only
    rw [hstr]
    dsimp only
    have hi_mem := hw_mem.2 (i, c) (by rw [hsplit]; simp)
    have htot := hw_mem.1
    rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at htot
    set s := (u.map Prod.fst).sum
    refine mem_straddleDomain.mpr ?_
    dsimp only
    refine ⟨by omega, by omega, lt_of_le_of_lt (Nat.zero_le _) hi_mem.2,
      by omega, by omega, hi_mem.2, by omega, by omega, ?_, ?_⟩
    · refine mem_coloredBoardWords.mpr ⟨by omega, fun q hq ↦ ?_⟩
      exact hw_mem.2 q (by rw [hsplit]; simp [hq])
    · refine mem_coloredBoardWords.mpr ⟨by omega, fun q hq ↦ ?_⟩
      exact hw_mem.2 q (by rw [hsplit]; simp [hq])
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := mem_coloredBoardTilings.mp (Finset.mem_filter.mp hp₁).1
    have h2 := mem_coloredBoardTilings.mp (Finset.mem_filter.mp hp₂).1
    have hw₁ := coloredWordOfBoardTiling_mem_coloredBoardWords h1
    have hw₂ := coloredWordOfBoardTiling_mem_coloredBoardWords h2
    have hnb₁ :
        ¬ IsBreakableAt
          (coloredBoardTilingOfWord (n + k) (coloredWordOfBoardTiling p₁.1 p₁.2)).1 n := by
      rw [coloredBoardTilingOfWord_coloredWordOfBoardTiling h1]
      exact (Finset.mem_filter.mp hp₁).2
    have hnb₂ :
        ¬ IsBreakableAt
          (coloredBoardTilingOfWord (n + k) (coloredWordOfBoardTiling p₂.1 p₂.2)).1 n := by
      rw [coloredBoardTilingOfWord_coloredWordOfBoardTiling h2]
      exact (Finset.mem_filter.mp hp₂).2
    rcases (not_isBreakableAt_coloredBoardTilingOfWord_iff hw₁).mp hnb₁ with
      ⟨u₁, i₁, c₁, v₁, hs₁, ha₁, hb₁⟩
    rcases (not_isBreakableAt_coloredBoardTilingOfWord_iff hw₂).mp hnb₂ with
      ⟨u₂, i₂, c₂, v₂, hs₂, ha₂, hb₂⟩
    have hstr₁ := straddleWordAt_eq_of_append (v := v₁) (c := c₁) ha₁ hb₁
    have hstr₂ := straddleWordAt_eq_of_append (v := v₂) (c := c₂) ha₂ hb₂
    rw [← hs₁] at hstr₁
    rw [← hs₂] at hstr₂
    dsimp only at hEq
    rw [hstr₁, hstr₂] at hEq
    dsimp only at hEq
    have hiEq : i₁ = i₂ := congrArg StraddleSplit.i hEq
    have hcEq : c₁ = c₂ := congrArg StraddleSplit.c hEq
    have huEq : u₁ = u₂ := congrArg StraddleSplit.u hEq
    have hvEq : v₁ = v₂ := congrArg StraddleSplit.v hEq
    have hwEq : coloredWordOfBoardTiling p₁.1 p₁.2 = coloredWordOfBoardTiling p₂.1 p₂.2 := by
      rw [hs₁, hs₂, hiEq, hcEq, huEq, hvEq]
    have hrec₁ := coloredBoardTilingOfWord_coloredWordOfBoardTiling h1
    have hrec₂ := coloredBoardTilingOfWord_coloredWordOfBoardTiling h2
    exact (hrec₁.symm.trans (by rw [hwEq])).trans hrec₂
  · intro t ht
    rcases t with ⟨i, j, c, u, v⟩
    rcases mem_straddleDomain.mp ht with ⟨hi2, hik, _, hj1, hji, hc, hjn, hijk, hu, hv⟩
    dsimp only at hi2 hik hj1 hji hc hjn hijk hu hv
    rcases mem_coloredBoardWords.mp hu with ⟨hsum_u, hmem_u⟩
    rcases mem_coloredBoardWords.mp hv with ⟨hsum_v, hmem_v⟩
    have huv_mem : u ++ (i, c) :: v ∈ coloredBoardWords a (n + k) := by
      refine mem_coloredBoardWords.mpr ⟨?_, fun q hq ↦ ?_⟩
      · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hsum_u, hsum_v]
        omega
      · rcases List.mem_append.mp hq with hqu | hqv
        · exact hmem_u q hqu
        · rcases List.mem_cons.mp hqv with rfl | hqv'
          · exact ⟨by omega, hc⟩
          · exact hmem_v q hqv'
    refine ⟨coloredBoardTilingOfWord (n + k) (u ++ (i, c) :: v), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_coloredBoardTilings.mpr (isColoredBoardTiling_coloredBoardTilingOfWord huv_mem)
    · exact (not_isBreakableAt_coloredBoardTilingOfWord_iff huv_mem).mpr
        ⟨u, i, c, v, rfl, by omega, by omega⟩
    · have hw_rec := coloredWordOfBoardTiling_coloredBoardTilingOfWord huv_mem
      dsimp only at hw_rec
      dsimp only
      rw [hw_rec, straddleWordAt_eq_of_append (by omega) (by omega)]
      dsimp only
      rw [hsum_u, show n - (n - j) = j by omega]

/-- **Master finite-sum breakable-tiling convolution identity**: for any `a : ℕ → ℕ` and
`n, k : ℕ`, `coloredTilingCount a (n + k)` splits into breakable and spanning contributions. -/
theorem coloredTilingCount_add_eq_finite (a : ℕ → ℕ) (n k : ℕ) :
    coloredTilingCount a (n + k) =
      coloredTilingCount a n * coloredTilingCount a k +
        ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            coloredTilingCount a ((n : ℤ) - j) * coloredTilingCount a ((k : ℤ) - i + j) := by
  have hcast : (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) := by omega
  rw [hcast, coloredTilingCount_ofNat]
  have hpart :
      #((coloredBoardTilings a (n + k)).filter fun p ↦ IsBreakableAt p.1 n) +
        #((coloredBoardTilings a (n + k)).filter fun p ↦ ¬ IsBreakableAt p.1 n) =
        #(coloredBoardTilings a (n + k)) := by
    simpa only [Finset.card_eq_sum_ones] using
      Finset.sum_filter_add_sum_filter_not (coloredBoardTilings a (n + k))
        (fun p ↦ IsBreakableAt p.1 n) (fun _ ↦ 1)
  rw [← hpart, card_filter_isBreakableAt_coloredBoardTilings,
    card_filter_not_isBreakableAt_coloredBoardTilings]

/-- Support containment for the infinite-sum convolution over active tile lengths
`{i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}`. -/
theorem support_coloredTilingCount_convolution_subset (a : ℕ → ℕ) (n k : ℕ) :
    Function.support
        (fun i : ↥({i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}) ↦
          a i.val * ∑ j ∈ Finset.Icc 1 (i.val - 1),
            coloredTilingCount a ((n : ℤ) - j) *
              coloredTilingCount a ((k : ℤ) - i.val + j)) ⊆
      {i | i.val ∈ Finset.Icc 2 (n + k)} := by
  intro i hi
  rw [Function.mem_support] at hi
  have hi1 : 1 ≤ i.val := i.property.1.1
  have hine : i.val ≠ 1 := i.property.2
  have hi2 : 2 ≤ i.val := by omega
  have hik : i.val ≤ n + k := by
    by_contra hgt
    have hzero :
        ∑ j ∈ Finset.Icc 1 (i.val - 1),
            coloredTilingCount a ((n : ℤ) - j) *
              coloredTilingCount a ((k : ℤ) - i.val + j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases le_or_gt j n with hjn | hnj
      · have hlt : (k : ℤ) - (i.val : ℤ) + (j : ℤ) < 0 := by omega
        rw [coloredTilingCount_of_neg a hlt, mul_zero]
      · have hlt : (n : ℤ) - (j : ℤ) < 0 := by omega
        rw [coloredTilingCount_of_neg a hlt, zero_mul]
    rw [hzero, mul_zero] at hi
    exact hi rfl
  exact Finset.mem_Icc.mpr ⟨hi2, hik⟩

/-- Unconditional `HasSum` form of the master convolution identity over active tile lengths
`{i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}`. -/
theorem hasSum_coloredTilingCount_convolution (a : ℕ → ℕ) (n k : ℕ) :
    HasSum
      (fun i : ↥({i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}) ↦
        a i.val * ∑ j ∈ Finset.Icc 1 (i.val - 1),
          coloredTilingCount a ((n : ℤ) - j) *
            coloredTilingCount a ((k : ℤ) - i.val + j))
      (∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          coloredTilingCount a ((n : ℤ) - j) * coloredTilingCount a ((k : ℤ) - i + j)) := by
  let s : Finset ↥({i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}) :=
    (Finset.Icc 2 (n + k)).subtype (· ∈ {i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1})
  have hzero :
      ∀ i : ↥({i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}), i ∉ s →
        a i.val * ∑ j ∈ Finset.Icc 1 (i.val - 1),
            coloredTilingCount a ((n : ℤ) - j) *
              coloredTilingCount a ((k : ℤ) - i.val + j) = 0 := by
    intro i hi
    by_contra hne
    have hmem := support_coloredTilingCount_convolution_subset a n k hne
    exact hi (Finset.mem_subtype.mpr hmem)
  have hsum :
      ∑ i ∈ s,
          a i.val * ∑ j ∈ Finset.Icc 1 (i.val - 1),
            coloredTilingCount a ((n : ℤ) - j) *
              coloredTilingCount a ((k : ℤ) - i.val + j) =
        ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            coloredTilingCount a ((n : ℤ) - j) *
              coloredTilingCount a ((k : ℤ) - i + j) := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hi, i.property.1.2⟩
    · intro _ _ _ _ hEq
      exact Subtype.ext hEq
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiIcc, hai⟩
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hiIcc).1
      have himem : i ∈ ({i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1} : Set ℕ) :=
        ⟨⟨by omega, hai⟩, Set.notMem_singleton_iff.mpr (by omega)⟩
      exact ⟨⟨i, himem⟩, Finset.mem_subtype.mpr hiIcc, rfl⟩
    · intro _ _
      rfl
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- **Master `tsum` breakable-tiling convolution identity** over
`{i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}`: valid for every `a : ℕ → ℕ` and all `n, k : ℕ`. -/
theorem coloredTilingCount_add_eq_tsum (a : ℕ → ℕ) (n k : ℕ) :
    coloredTilingCount a (n + k) =
      coloredTilingCount a n * coloredTilingCount a k +
        ∑' i : ↥({i : ℕ | 1 ≤ i ∧ 0 < a i} \ {1}),
          a i.val * ∑ j ∈ Finset.Icc 1 (i.val - 1),
            coloredTilingCount a ((n : ℤ) - j) *
              coloredTilingCount a ((k : ℤ) - i.val + j) := by
  rw [(hasSum_coloredTilingCount_convolution a n k).tsum_eq]
  exact coloredTilingCount_add_eq_finite a n k

end ConvolutionIdentity

/-! ### Breakability Witnesses -/

section BreakabilityWitnesses

/-- Positive breakability witness: the tiling `boardTilingOfWord 3 [1, 2]` of `[3]` is breakable
at position `1`. -/
theorem isBreakableAt_one_two_one :
    IsBreakableAt (boardTilingOfWord 3 [1, 2]) 1 := by
  have hw : ([1, 2] : List ℕ) ∈ boardWords Set.univ 3 :=
    mem_boardWords.mpr ⟨rfl, by simp⟩
  rw [isBreakableAt_iff]
  intro I hI ⟨h1, h2⟩
  rcases (mem_parts_boardTilingOfWord_iff hw).mp hI with ⟨u, l, v, hsplit, hIeq⟩
  rw [hIeq, Finset.mem_Icc] at h1 h2
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    simp at h2
  | cons x u' =>
    simp only [List.cons_append, List.cons.injEq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    simp only [List.sum_cons] at h1
    omega

/-- Negative breakability witness: the tiling `boardTilingOfWord 3 [1, 2]` of `[3]` is not
breakable at position `2`. -/
theorem not_isBreakableAt_one_two_two :
    ¬ IsBreakableAt (boardTilingOfWord 3 [1, 2]) 2 := by
  have hw : ([1, 2] : List ℕ) ∈ boardWords Set.univ 3 :=
    mem_boardWords.mpr ⟨rfl, by simp⟩
  rw [isBreakableAt_iff]
  push Not
  refine ⟨Finset.Icc 2 3, ?_, by decide, by decide⟩
  rw [mem_parts_boardTilingOfWord_iff hw]
  exact ⟨[1], 2, [], rfl, rfl⟩

/-- Negative breakability witness: the indiscrete tiling of `[3]` is not breakable at `1`
(nor at `2`). -/
theorem not_isBreakableAt_indiscrete_three (hne : Finset.Icc 1 3 ≠ ⊥) :
    ¬ IsBreakableAt (_root_.Finpartition.indiscrete hne) 1 := by
  rw [isBreakableAt_iff]
  push Not
  exact ⟨Finset.Icc 1 3, Finset.mem_singleton_self _, by decide, by decide⟩

end BreakabilityWitnesses

end PaperLib.Finpartition
