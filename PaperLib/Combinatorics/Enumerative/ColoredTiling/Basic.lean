module

public import PaperLib.Combinatorics.BoardTiling.Counting

/-!
# Colored Board Tilings of `[n]`: Words, Partition Bijections, and Full-History Recurrences

Foundational theory of colored one-dimensional interval board tilings of $[n] = \{1, \dots, n\}$
with an arbitrary length-dependent color multiplicity function `a : ℕ → ℕ`. An $a$-colored board
tiling pairs a contiguous interval partition `T : Finpartition (Finset.Icc 1 n)` with a coloring
function `col : Finset ℕ → ℕ` assigning each tile `I ∈ T.parts` a color `col I < a (#I)` and
normalized to `0` outside `T.parts`.

## Main definitions

- `PaperLib.Finpartition.coloredWordsOfList`, `PaperLib.Finpartition.coloredBoardWords`: finite
  sets of colored length words `(l, c) : ℕ × ℕ` with `1 ≤ l`, `c < a l`, and length sum `n`.
- `PaperLib.Finpartition.IsColoredBoardTiling`, `PaperLib.Finpartition.coloredTileColorAt`,
  `PaperLib.Finpartition.coloredBoardTilingOfWord`,
  `PaperLib.Finpartition.coloredWordOfBoardTiling`,
  `PaperLib.Finpartition.coloredBoardTilingsEquivWords`,
  `PaperLib.Finpartition.coloredBoardTilingsEquivBoardTilings`,
  `PaperLib.Finpartition.coloredBoardTilings`: canonical colored partition carrier,
  word-to-partition bijection, forgetting bijection for `{0, 1}`-valued multiplicities, and
  `Finset` enumeration.
- `PaperLib.Finpartition.coloredTilingCount`: integer-indexed colored tiling count.

## Main results

- `PaperLib.Finpartition.mem_coloredWordsOfList`, `PaperLib.Finpartition.card_coloredWordsOfList`,
  `PaperLib.Finpartition.card_coloredBoardWords_eq_sum`: membership and product-sum cardinality
  formulas for colored length words.
- `PaperLib.Finpartition.card_coloredBoardTilings_eq_card_coloredBoardWords`,
  `PaperLib.Finpartition.card_coloredBoardTilings_eq_card_boardTilings`: cardinality identities
  via the canonical word and uncolored-tiling bijections.
- `PaperLib.Finpartition.coloredTilingCount_eq_sum_Icc`,
  `PaperLib.Finpartition.coloredTilingCount_eq_sum_range`,
  `PaperLib.Finpartition.coloredTilingCount_eq_sum_Icc_of_le`,
  `PaperLib.Finpartition.eq_coloredTilingCount_of_recurrence`,
  `PaperLib.Finpartition.eq_coloredTilingCount_of_recurrence_bounded`: full-history linear
  recurrence, bounded-order Benjamin–Quinn recurrence, and uniqueness theorems.
- `PaperLib.Finpartition.coloredTilingCount_singleton_one`,
  `PaperLib.Finpartition.coloredTilingCount_all_one`,
  `PaperLib.Finpartition.instNontrivialColoredBoardTilings`,
  `PaperLib.Finpartition.not_mem_coloredBoardTilings_out_of_range`: concrete specializations,
  positive non-vacuity witnesses, and non-tautology coloring checks.

## References

- Arthur T. Benjamin and Jennifer J. Quinn, *Proofs that Really Count*, Dolciani Mathematical
  Expositions, American Mathematical Society (2003), doi:`10.5948/9781614442080`.
- Richard P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press (1997), doi:`10.1017/cbo9780511805967`.
* Tomislav Došlić, Luka Podrug, *Identities for full-history Horadam sequences*,
  arXiv:2212.06734 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset _root_.Finpartition

namespace PaperLib.Finpartition

/-! ### Colored Length Words -/

section ColoredBoardWords

/-- The finite set of `a`-colored words `(k, c)` whose length projection equals `l`. -/
def coloredWordsOfList (a : ℕ → ℕ) : List ℕ → Finset (List (ℕ × ℕ))
  | [] => {[]}
  | k :: ks =>
    (Finset.range (a k)).biUnion fun c ↦
      (coloredWordsOfList a ks).image fun rest ↦ (k, c) :: rest

/-- Definitional unfolding of `PaperLib.Finpartition.coloredWordsOfList` at `[]`. -/
@[simp]
theorem coloredWordsOfList_nil (a : ℕ → ℕ) : coloredWordsOfList a [] = {[]} := by rfl

/-- Definitional unfolding of `PaperLib.Finpartition.coloredWordsOfList` at `k :: ks`. -/
theorem coloredWordsOfList_cons (a : ℕ → ℕ) (k : ℕ) (ks : List ℕ) :
    coloredWordsOfList a (k :: ks) =
      (Finset.range (a k)).biUnion fun c ↦
        (coloredWordsOfList a ks).image fun rest ↦ (k, c) :: rest := by rfl

/-- Membership characterization for `PaperLib.Finpartition.coloredWordsOfList`. -/
@[simp, grind =]
theorem mem_coloredWordsOfList {a : ℕ → ℕ} {l : List ℕ} {w : List (ℕ × ℕ)} :
    w ∈ coloredWordsOfList a l ↔ w.map Prod.fst = l ∧ ∀ p ∈ w, p.2 < a p.1 := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons p rest => simp [coloredWordsOfList]
  | cons k ks ih =>
    cases w with
    | nil => simp [coloredWordsOfList]
    | cons p rest =>
      simp only [coloredWordsOfList_cons, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        List.cons.injEq, List.map_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨c, hc, r, hr, hpr, hrr⟩
        rw [← hpr, ← hrr]
        have hr' := ih.mp hr
        exact ⟨⟨rfl, hr'.1⟩, hc, hr'.2⟩
      · rintro ⟨⟨hpk, hmap⟩, hp2, hrest⟩
        rcases p with ⟨p1, p2⟩
        dsimp only at hpk hp2
        subst hpk
        exact ⟨p2, hp2, rest, ih.mpr ⟨hmap, hrest⟩, rfl, rfl⟩

/-- Cons-form membership characterization for `PaperLib.Finpartition.coloredWordsOfList`. -/
theorem cons_mem_coloredWordsOfList_iff {a : ℕ → ℕ} {k c : ℕ} {ks : List ℕ}
    {rest : List (ℕ × ℕ)} :
    (k, c) :: rest ∈ coloredWordsOfList a (k :: ks) ↔
      c < a k ∧ rest ∈ coloredWordsOfList a ks := by
  simp only [mem_coloredWordsOfList, List.map_cons, List.cons.injEq, true_and, List.mem_cons,
    forall_eq_or_imp]
  tauto

/-- Cardinality of `PaperLib.Finpartition.coloredWordsOfList a l` is `(l.map a).prod`. -/
theorem card_coloredWordsOfList (a : ℕ → ℕ) (l : List ℕ) :
    #(coloredWordsOfList a l) = (l.map a).prod := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [coloredWordsOfList_cons, Finset.card_biUnion]
    · simp only [List.map_cons, List.prod_cons]
      have hconst :
          ∑ _c ∈ Finset.range (a k), #((coloredWordsOfList a ks).image fun rest ↦ (k, _c) :: rest) =
            ∑ _c ∈ Finset.range (a k), #(coloredWordsOfList a ks) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.card_image_of_injective _ ?_
        intro r₁ r₂ h
        exact (List.cons.inj h).2
      rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, ih]
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨r₂, _, hEq⟩
      exact hne (Prod.mk.inj (List.cons.inj hEq).1).2.symm

/-- The finite set of `a`-colored length words summing to `n`. -/
noncomputable def coloredBoardWords (a : ℕ → ℕ) (n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (boardWords {k | 0 < a k} n).biUnion (coloredWordsOfList a)

/-- Definitional unfolding of `PaperLib.Finpartition.coloredBoardWords`. -/
theorem coloredBoardWords_def (a : ℕ → ℕ) (n : ℕ) :
    coloredBoardWords a n = (boardWords {k | 0 < a k} n).biUnion (coloredWordsOfList a) := by rfl

/-- Membership characterization for `PaperLib.Finpartition.coloredBoardWords`. -/
@[simp, grind =]
theorem mem_coloredBoardWords {a : ℕ → ℕ} {n : ℕ} {w : List (ℕ × ℕ)} :
    w ∈ coloredBoardWords a n ↔ (w.map Prod.fst).sum = n ∧ ∀ p ∈ w, 1 ≤ p.1 ∧ p.2 < a p.1 := by
  simp only [coloredBoardWords, Finset.mem_biUnion, mem_boardWords, mem_coloredWordsOfList,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨hsum, hl⟩, rfl, hc⟩
    refine ⟨hsum, fun p hp ↦ ⟨(hl p.1 (List.mem_map_of_mem hp)).1, hc p hp⟩⟩
  · rintro ⟨hsum, hw⟩
    refine ⟨w.map Prod.fst, ⟨hsum, fun k hk ↦ ?_⟩, rfl, fun p hp ↦ (hw p hp).2⟩
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    exact ⟨(hw p hp).1, lt_of_le_of_lt (Nat.zero_le _) (hw p hp).2⟩

/-- The empty board has only the empty colored word `[]`. -/
@[simp]
theorem coloredBoardWords_zero (a : ℕ → ℕ) : coloredBoardWords a 0 = {[]} := by
  ext w
  simp only [mem_coloredBoardWords, Finset.mem_singleton]
  refine ⟨fun ⟨hsum, hw⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  cases w with
  | nil => rfl
  | cons p _ =>
    have hp := (hw p (by simp)).1
    simp only [List.map_cons, List.sum_cons] at hsum
    omega

/-- Prepending `(k, c)` to `w` lies in `coloredBoardWords a n` iff `1 ≤ k ≤ n`, `c < a k`, and
`w ∈ coloredBoardWords a (n - k)`. -/
theorem cons_mem_coloredBoardWords_iff {a : ℕ → ℕ} {n k c : ℕ} {w : List (ℕ × ℕ)} :
    (k, c) :: w ∈ coloredBoardWords a n ↔
      1 ≤ k ∧ k ≤ n ∧ c < a k ∧ w ∈ coloredBoardWords a (n - k) := by
  simp only [mem_coloredBoardWords, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
  refine ⟨fun ⟨hsum, ⟨hk1, hc⟩, hw⟩ ↦ ⟨hk1, hsum ▸ Nat.le_add_right k _, hc, ?_, hw⟩,
    fun ⟨hk1, hkn, hc, hsum, hw⟩ ↦ ⟨by rw [hsum, Nat.add_sub_of_le hkn], ⟨hk1, hc⟩, hw⟩⟩
  rw [← hsum, Nat.add_sub_cancel_left]

/-- Product-sum formula for `#(coloredBoardWords a n)`. -/
theorem card_coloredBoardWords_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    #(coloredBoardWords a n) = ∑ l ∈ boardWords {k | 0 < a k} n, (l.map a).prod := by
  rw [coloredBoardWords_def, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun l _ ↦ card_coloredWordsOfList a l
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne (((mem_coloredWordsOfList.mp hw₁).1).symm.trans (mem_coloredWordsOfList.mp hw₂).1)

end ColoredBoardWords

/-! ### Colored Partition Carrier and Word Equivalence -/

section ColoredBoardTilings

/-- A pair `(T, col)` consisting of a partition `T : Finpartition (Finset.Icc 1 n)` and a
block-coloring map `col : Finset ℕ → ℕ` is an `a`-colored board tiling of `[n]` if `T` is a
contiguous interval board tiling, every block `I ∈ T.parts` receives a color `col I < a (#I)`, and
`col` is normalized to `0` outside `T.parts`. -/
def IsColoredBoardTiling (a : ℕ → ℕ) {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) (col : Finset ℕ → ℕ) : Prop :=
  T.IsBoardTiling Set.univ ∧ (∀ I ∈ T.parts, col I < a (#I)) ∧ (∀ I ∉ T.parts, col I = 0)

/-- Definitional unfolding of `PaperLib.Finpartition.IsColoredBoardTiling`. -/
theorem isColoredBoardTiling_def (a : ℕ → ℕ) {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) (col : Finset ℕ → ℕ) :
    IsColoredBoardTiling a T col =
      (T.IsBoardTiling Set.univ ∧ (∀ I ∈ T.parts, col I < a (#I)) ∧
        (∀ I ∉ T.parts, col I = 0)) := by rfl

/-- Characterization of `PaperLib.Finpartition.IsColoredBoardTiling`. -/
@[grind =]
theorem isColoredBoardTiling_iff {a : ℕ → ℕ} {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} {col : Finset ℕ → ℕ} :
    IsColoredBoardTiling a T col ↔
      T.IsBoardTiling Set.univ ∧ (∀ I ∈ T.parts, col I < a (#I)) ∧ (∀ I ∉ T.parts, col I = 0) := by
  rfl

/-- Recursively assigns colors to contiguous intervals starting at offset `off` from a colored
word `w : List (ℕ × ℕ)`, returning `0` outside those intervals. -/
def coloredTileColorAt (off : ℕ) : List (ℕ × ℕ) → Finset ℕ → ℕ
  | [], _ => 0
  | (l, c) :: rest, I =>
    if I = Finset.Icc (off + 1) (off + l) then c
    else coloredTileColorAt (off + l) rest I

@[simp]
theorem coloredTileColorAt_nil (off : ℕ) (I : Finset ℕ) :
    coloredTileColorAt off [] I = 0 := by rfl

@[simp]
theorem coloredTileColorAt_cons (off l c : ℕ) (rest : List (ℕ × ℕ)) (I : Finset ℕ) :
    coloredTileColorAt off ((l, c) :: rest) I =
      if I = Finset.Icc (off + 1) (off + l) then c
      else coloredTileColorAt (off + l) rest I := by rfl

/-- Pattern-matching unfolding of `PaperLib.Finpartition.coloredTileColorAt`. -/
theorem coloredTileColorAt_def (off : ℕ) (w : List (ℕ × ℕ)) (I : Finset ℕ) :
    coloredTileColorAt off w I = match w with
      | [] => 0
      | (l, c) :: rest =>
        if I = Finset.Icc (off + 1) (off + l) then c
        else coloredTileColorAt (off + l) rest I := by
  cases w with
  | nil => rfl
  | cons p rest => rfl

private lemma coloredTileColorAt_append (off : ℕ) {u v : List (ℕ × ℕ)}
    (hu : ∀ p ∈ u, 1 ≤ p.1) (l c : ℕ) :
    coloredTileColorAt off (u ++ (l, c) :: v)
      (Finset.Icc (off + (u.map Prod.fst).sum + 1) (off + (u.map Prod.fst).sum + l)) = c := by
  induction u generalizing off with
  | nil =>
    simp
  | cons p u' ih =>
    rcases p with ⟨l', c'⟩
    have hl' : 1 ≤ l' := hu (l', c') List.mem_cons_self
    have hne :
        Finset.Icc (off + (l' + (u'.map Prod.fst).sum) + 1)
          (off + (l' + (u'.map Prod.fst).sum) + l) ≠ Finset.Icc (off + 1) (off + l') := by
      intro heq
      have hmem : off + 1 ∈ Finset.Icc (off + 1) (off + l') :=
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← heq, Finset.mem_Icc] at hmem
      omega
    simp only [List.cons_append, coloredTileColorAt_cons, List.map_cons, List.sum_cons]
    split_ifs with heq
    · exact (hne heq).elim
    · have ih' := ih (off + l') (fun q hq ↦ hu q (List.mem_cons_of_mem _ hq))
      simpa only [add_assoc] using ih'

private lemma coloredTileColorAt_eq_zero_of_not_split (off : ℕ) (w : List (ℕ × ℕ)) {I : Finset ℕ}
    (hI : ∀ u l c v, w = u ++ (l, c) :: v →
      I ≠ Finset.Icc (off + (u.map Prod.fst).sum + 1) (off + (u.map Prod.fst).sum + l)) :
    coloredTileColorAt off w I = 0 := by
  induction w generalizing off with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l, c⟩
    have h0 := hI [] l c rest rfl
    simp only [List.map_nil, List.sum_nil, add_zero] at h0
    simp only [coloredTileColorAt_cons]
    split_ifs with heq
    · exact (h0 heq).elim
    · refine ih (off + l) fun u l' c' v hrest ↦ ?_
      have h1 := hI ((l, c) :: u) l' c' v (by rw [hrest]; rfl)
      simpa only [List.map_cons, List.sum_cons, add_assoc] using h1

/-- The `(Finpartition (Finset.Icc 1 n)) × (Finset ℕ → ℕ)` colored board tiling induced by a
colored word `w : List (ℕ × ℕ)`, totalized outside valid positive words of sum `n`. -/
def coloredBoardTilingOfWord (n : ℕ) (w : List (ℕ × ℕ)) :
    Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ) :=
  (boardTilingOfWord n (w.map Prod.fst),
    if (w.map Prod.fst).sum = n ∧ ∀ p ∈ w, 0 < p.1 then coloredTileColorAt 0 w else fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.Finpartition.coloredBoardTilingOfWord`. -/
theorem coloredBoardTilingOfWord_def (n : ℕ) (w : List (ℕ × ℕ)) :
    coloredBoardTilingOfWord n w =
      (boardTilingOfWord n (w.map Prod.fst),
        if (w.map Prod.fst).sum = n ∧ ∀ p ∈ w, 0 < p.1 then coloredTileColorAt 0 w
        else fun _ ↦ 0) := by rfl

/-- First projection of `PaperLib.Finpartition.coloredBoardTilingOfWord`. -/
@[simp]
theorem coloredBoardTilingOfWord_fst (n : ℕ) (w : List (ℕ × ℕ)) :
    (coloredBoardTilingOfWord n w).1 = boardTilingOfWord n (w.map Prod.fst) := by rfl

/-- On a valid positive colored word of sum `n`, the coloring component of
`coloredBoardTilingOfWord n w` is `coloredTileColorAt 0 w`. -/
theorem coloredBoardTilingOfWord_snd_of_valid {n : ℕ} {w : List (ℕ × ℕ)}
    (hsum : (w.map Prod.fst).sum = n) (hpos : ∀ p ∈ w, 0 < p.1) :
    (coloredBoardTilingOfWord n w).2 = coloredTileColorAt 0 w := by
  rw [coloredBoardTilingOfWord_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact (h ⟨hsum, hpos⟩).elim

/-- The colored length word extracted from a partition `T : Finpartition (Finset.Icc 1 n)` and
coloring function `col : Finset ℕ → ℕ`. -/
def coloredWordOfBoardTiling {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) (col : Finset ℕ → ℕ) : List (ℕ × ℕ) :=
  let comp := compositionOfBoardTiling T
  List.ofFn fun i : Fin comp.length ↦
    (comp.blocksFun i, col (Finset.Icc (comp.sizeUpTo i + 1) (comp.sizeUpTo (i + 1))))

/-- Definitional unfolding of `PaperLib.Finpartition.coloredWordOfBoardTiling`. -/
theorem coloredWordOfBoardTiling_def {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) (col : Finset ℕ → ℕ) :
    coloredWordOfBoardTiling T col =
      let comp := compositionOfBoardTiling T
      List.ofFn fun i : Fin comp.length ↦
        (comp.blocksFun i, col (Finset.Icc (comp.sizeUpTo i + 1) (comp.sizeUpTo (i + 1)))) := by
  rfl

private lemma map_fst_coloredWordOfBoardTiling {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) (col : Finset ℕ → ℕ) :
    (coloredWordOfBoardTiling T col).map Prod.fst = wordOfBoardTiling T := by
  rw [coloredWordOfBoardTiling_def, wordOfBoardTiling_def, List.map_ofFn]
  exact List.ofFn_getElem

/-- Every colored word `w ∈ coloredBoardWords a n` maps under `coloredBoardTilingOfWord n` to a
valid `a`-colored board tiling. -/
theorem isColoredBoardTiling_coloredBoardTilingOfWord {a : ℕ → ℕ} {n : ℕ} {w : List (ℕ × ℕ)}
    (hw : w ∈ coloredBoardWords a n) :
    IsColoredBoardTiling a (coloredBoardTilingOfWord n w).1 (coloredBoardTilingOfWord n w).2 := by
  rcases mem_coloredBoardWords.mp hw with ⟨hsum, hmem⟩
  have hw_univ : w.map Prod.fst ∈ boardWords Set.univ n :=
    mem_boardWords.mpr ⟨hsum, fun l hl ↦ by
      rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
      exact ⟨(hmem p hp).1, trivial⟩⟩
  have hsnd : (coloredBoardTilingOfWord n w).2 = coloredTileColorAt 0 w :=
    coloredBoardTilingOfWord_snd_of_valid hsum fun p hp ↦ (hmem p hp).1
  rw [coloredBoardTilingOfWord_fst, hsnd]
  refine ⟨isBoardTiling_boardTilingOfWord hw_univ, fun I hI ↦ ?_, fun I hI ↦ ?_⟩
  · rcases (mem_parts_boardTilingOfWord_iff hw_univ).mp hI with ⟨u', l, v', hmap, hIeq⟩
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
      have hLHS : (w.map Prod.fst)[u'.length]? = some p.1 := by
        simp [hlen_lt, p]
      have hRHS : (u' ++ l :: v')[u'.length]? = some l := by
        simp
      rw [hLHS, hRHS] at hg
      exact Option.some.inj hg
    have hp_mem : p ∈ w := List.getElem_mem hlen_lt
    have hcardI : #I = l := by
      rw [hIeq, Nat.card_Icc]
      omega
    have hcol := coloredTileColorAt_append 0 (u := u) (v := v)
      (fun q hq ↦ (hmem q (List.mem_of_mem_take hq)).1) p.1 p.2
    simp only [zero_add] at hcol
    rw [← hsplit] at hcol
    rw [hIeq, ← hu_map, ← hp1, hcol, hu_map, hp1, ← hIeq, hcardI, ← hp1]
    exact (hmem p hp_mem).2
  · refine coloredTileColorAt_eq_zero_of_not_split 0 w fun u l c v hsplit hIeq ↦ hI ?_
    rw [mem_parts_boardTilingOfWord_iff hw_univ]
    refine ⟨u.map Prod.fst, l, v.map Prod.fst, ?_, ?_⟩
    · have := congrArg (List.map Prod.fst) hsplit
      simpa using this
    · simpa using hIeq

/-- The colored word extracted from any `a`-colored board tiling lies in `coloredBoardWords a n`. -/
theorem coloredWordOfBoardTiling_mem_coloredBoardWords {a : ℕ → ℕ} {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} {col : Finset ℕ → ℕ}
    (hT : IsColoredBoardTiling a T col) :
    coloredWordOfBoardTiling T col ∈ coloredBoardWords a n := by
  rcases isColoredBoardTiling_iff.mp hT with ⟨hBT, hcol, _⟩
  rw [mem_coloredBoardWords, map_fst_coloredWordOfBoardTiling]
  have hw := wordOfBoardTiling_mem_boardWords hBT
  refine ⟨(mem_boardWords.mp hw).1, fun p hp ↦ ?_⟩
  rw [coloredWordOfBoardTiling_def] at hp
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  let comp := compositionOfBoardTiling T
  have hTcomp : boardTilingOfComposition comp = T :=
    boardTilingOfComposition_compositionOfBoardTiling hBT
  let I := Finset.Icc (comp.sizeUpTo i + 1) (comp.sizeUpTo (i + 1))
  have hI_mem : I ∈ T.parts := by
    rw [← hTcomp, mem_parts_boardTilingOfComposition]
    exact ⟨i, rfl⟩
  have hcardI : #I = comp.blocksFun i := by
    change #(Finset.Icc (comp.sizeUpTo i + 1) (comp.sizeUpTo (i + 1))) = comp.blocksFun i
    rw [Nat.card_Icc, comp.sizeUpTo_succ' i]
    omega
  exact ⟨comp.one_le_blocks (comp.blocksFun_mem_blocks i), hcardI ▸ hcol I hI_mem⟩

/-- `coloredWordOfBoardTiling` is a left inverse to `coloredBoardTilingOfWord n` on
`coloredBoardWords a n`. -/
theorem coloredWordOfBoardTiling_coloredBoardTilingOfWord {a : ℕ → ℕ} {n : ℕ}
    {w : List (ℕ × ℕ)} (hw : w ∈ coloredBoardWords a n) :
    let p := coloredBoardTilingOfWord n w
    coloredWordOfBoardTiling p.1 p.2 = w := by
  rcases mem_coloredBoardWords.mp hw with ⟨hsum, hmem⟩
  have hw_univ : w.map Prod.fst ∈ boardWords Set.univ n :=
    mem_boardWords.mpr ⟨hsum, fun l hl ↦ by
      rcases List.mem_map.mp hl with ⟨q, hq, rfl⟩
      exact ⟨(hmem q hq).1, trivial⟩⟩
  have hp2 : (coloredBoardTilingOfWord n w).2 = coloredTileColorAt 0 w :=
    coloredBoardTilingOfWord_snd_of_valid hsum fun q hq ↦ (hmem q hq).1
  have hword : wordOfBoardTiling (coloredBoardTilingOfWord n w).1 = w.map Prod.fst := by
    rw [coloredBoardTilingOfWord_fst]
    exact wordOfBoardTiling_boardTilingOfWord hw_univ
  set comp := compositionOfBoardTiling (coloredBoardTilingOfWord n w).1
  have hblocks : comp.blocks = w.map Prod.fst := by
    rw [← wordOfBoardTiling_def, hword]
  have hlen : comp.length = w.length := by
    change comp.blocks.length = w.length
    rw [hblocks, List.length_map]
  dsimp only
  rw [coloredWordOfBoardTiling_def]
  refine List.ext_getElem (by simpa [comp] using hlen) fun idx hidx₁ hidx₂ ↦ ?_
  rw [List.getElem_ofFn]
  let i : Fin comp.length := ⟨idx, hlen ▸ hidx₂⟩
  have hbl_lt : idx < comp.blocks.length := by rw [comp.blocks_length]; exact i.isLt
  have hbf : comp.blocksFun i = w[idx].1 := by
    change comp.blocks[idx]'hbl_lt = w[idx].1
    have hget := congrArg (fun xs : List ℕ ↦ xs[idx]?) hblocks
    have hmap_lt : idx < (w.map Prod.fst).length := by simpa using hidx₂
    rw [List.getElem?_eq_getElem hbl_lt, List.getElem?_eq_getElem hmap_lt,
      Option.some.injEq, List.getElem_map] at hget
    exact hget
  have htake : comp.sizeUpTo i = ((w.take idx).map Prod.fst).sum := by
    change (comp.blocks.take i.val).sum = ((w.take idx).map Prod.fst).sum
    rw [hblocks, List.map_take]
  have hsucc : comp.sizeUpTo (i + 1) = comp.sizeUpTo i + w[idx].1 := by
    rw [comp.sizeUpTo_succ' i, hbf]
  have hsplit : w = w.take idx ++ w[idx] :: w.drop (idx + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hcol :
      (coloredBoardTilingOfWord n w).2 (Finset.Icc (comp.sizeUpTo i + 1) (comp.sizeUpTo (i + 1))) =
        w[idx].2 := by
    rw [hp2, hsucc, htake]
    have hca := coloredTileColorAt_append 0 (u := w.take idx) (v := w.drop (idx + 1))
      (fun q hq ↦ (hmem q (List.mem_of_mem_take hq)).1) w[idx].1 w[idx].2
    rw [zero_add, ← hsplit] at hca
    exact hca
  exact Prod.ext hbf hcol

/-- `coloredBoardTilingOfWord n` is a left inverse to `coloredWordOfBoardTiling` on every
`a`-colored board tiling. -/
theorem coloredBoardTilingOfWord_coloredWordOfBoardTiling {a : ℕ → ℕ} {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} {col : Finset ℕ → ℕ}
    (hT : IsColoredBoardTiling a T col) :
    coloredBoardTilingOfWord n (coloredWordOfBoardTiling T col) = (T, col) := by
  have hmem := coloredWordOfBoardTiling_mem_coloredBoardWords hT
  rcases mem_coloredBoardWords.mp hmem with ⟨hsum, hw⟩
  rcases isColoredBoardTiling_iff.mp hT with ⟨hBT, _, hcol0⟩
  have hsnd := coloredBoardTilingOfWord_snd_of_valid hsum fun p hp ↦ (hw p hp).1
  refine Prod.ext ?_ ?_
  · change (coloredBoardTilingOfWord n (coloredWordOfBoardTiling T col)).1 = T
    rw [coloredBoardTilingOfWord_fst, map_fst_coloredWordOfBoardTiling]
    exact boardTilingOfWord_wordOfBoardTiling hBT
  · rw [hsnd]
    funext I
    dsimp only
    by_cases hI : I ∈ T.parts
    · let comp := compositionOfBoardTiling T
      have hTcomp : boardTilingOfComposition comp = T :=
        boardTilingOfComposition_compositionOfBoardTiling hBT
      rw [← hTcomp, mem_parts_boardTilingOfComposition] at hI
      rcases hI with ⟨i, rfl⟩
      let w := coloredWordOfBoardTiling T col
      have hwdef : w = List.ofFn fun j : Fin comp.length ↦
          (comp.blocksFun j, col (Finset.Icc (comp.sizeUpTo j + 1) (comp.sizeUpTo (j + 1)))) :=
        rfl
      have hlen : w.length = comp.length := by rw [hwdef, List.length_ofFn]
      have hlt : i.val < w.length := by rw [hlen]; exact i.isLt
      have hsplit : w = w.take i.val ++ w[i.val]'hlt :: w.drop (i.val + 1) := by
        rw [List.cons_getElem_drop_succ, List.take_append_drop]
      have hwi : w[i.val]'hlt =
          (comp.blocksFun i, col (Finset.Icc (comp.sizeUpTo i + 1) (comp.sizeUpTo (i + 1)))) := by
        simp only [hwdef, List.getElem_ofFn]
      have htake : ((w.take i.val).map Prod.fst).sum = comp.sizeUpTo i := by
        have hm : w.map Prod.fst = comp.blocks :=
          (map_fst_coloredWordOfBoardTiling T col).trans (wordOfBoardTiling_def T)
        change ((w.take i.val).map Prod.fst).sum = (comp.blocks.take i.val).sum
        rw [List.map_take, hm]
      have hsucc : comp.sizeUpTo (i + 1) = comp.sizeUpTo i + comp.blocksFun i :=
        comp.sizeUpTo_succ' i
      have hca := coloredTileColorAt_append 0 (u := w.take i.val) (v := w.drop (i.val + 1))
        (fun q hq ↦ (hw q (List.mem_of_mem_take hq)).1)
        (w[i.val]'hlt).1 (w[i.val]'hlt).2
      rw [zero_add, ← hsplit, hwi, htake] at hca
      dsimp only at hca
      rw [← hsucc] at hca
      exact hca
    · rw [hcol0 I hI]
      refine coloredTileColorAt_eq_zero_of_not_split 0 (coloredWordOfBoardTiling T col)
        fun u l c v hsplit hIeq ↦ hI ?_
      have hmap : wordOfBoardTiling T = u.map Prod.fst ++ l :: v.map Prod.fst := by
        rw [← map_fst_coloredWordOfBoardTiling T col]
        simpa using congrArg (List.map Prod.fst) hsplit
      have hmem_bw :=
        wordOfBoardTiling_mem_boardWords (hBT.mono (Set.subset_univ _))
      rw [← boardTilingOfWord_wordOfBoardTiling hBT, mem_parts_boardTilingOfWord_iff hmem_bw]
      refine ⟨u.map Prod.fst, l, v.map Prod.fst, hmap, ?_⟩
      simpa using hIeq

/-- Canonical equivalence between `a`-colored board tilings of `[n]` and
`coloredBoardWords a n`. -/
def coloredBoardTilingsEquivWords (a : ℕ → ℕ) (n : ℕ) :
    {p : Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ) // IsColoredBoardTiling a p.1 p.2} ≃
      {w : List (ℕ × ℕ) // w ∈ coloredBoardWords a n} where
  toFun p :=
    ⟨coloredWordOfBoardTiling p.val.1 p.val.2, coloredWordOfBoardTiling_mem_coloredBoardWords
        p.property⟩
  invFun w := ⟨coloredBoardTilingOfWord n w.val, isColoredBoardTiling_coloredBoardTilingOfWord
      w.property⟩
  left_inv p := Subtype.ext (coloredBoardTilingOfWord_coloredWordOfBoardTiling p.property)
  right_inv w := Subtype.ext (coloredWordOfBoardTiling_coloredBoardTilingOfWord w.property)

@[simp]
theorem coe_coloredBoardTilingsEquivWords_apply (a : ℕ → ℕ) (n : ℕ)
    (p : {p : Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ) //
      IsColoredBoardTiling a p.1 p.2}) :
    (coloredBoardTilingsEquivWords a n p : List (ℕ × ℕ)) =
      coloredWordOfBoardTiling p.val.1 p.val.2 := by rfl

@[simp]
theorem coe_coloredBoardTilingsEquivWords_symm_apply (a : ℕ → ℕ) (n : ℕ)
    (w : {w : List (ℕ × ℕ) // w ∈ coloredBoardWords a n}) :
    ((coloredBoardTilingsEquivWords a n).symm w :
        Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ)) =
      coloredBoardTilingOfWord n w.val := by rfl

/-- The finite set of all `a`-colored board tilings of `[n]`. -/
noncomputable def coloredBoardTilings (a : ℕ → ℕ) (n : ℕ) :
    Finset (Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ)) :=
  @Finset.image _ _ (Classical.decEq _) (coloredBoardTilingOfWord n) (coloredBoardWords a n)

/-- Definitional unfolding of `PaperLib.Finpartition.coloredBoardTilings`. -/
theorem coloredBoardTilings_def (a : ℕ → ℕ) (n : ℕ) :
    coloredBoardTilings a n =
      @Finset.image _ _ (Classical.decEq _) (coloredBoardTilingOfWord n) (coloredBoardWords a n) :=
  by rfl

/-- Membership characterization for `PaperLib.Finpartition.coloredBoardTilings`. -/
@[simp, grind =]
theorem mem_coloredBoardTilings {a : ℕ → ℕ} {n : ℕ}
    {p : Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ)} :
    p ∈ coloredBoardTilings a n ↔ IsColoredBoardTiling a p.1 p.2 := by
  classical
  rw [coloredBoardTilings_def]
  simp only [Finset.mem_image]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact isColoredBoardTiling_coloredBoardTilingOfWord hw
  · exact ⟨coloredWordOfBoardTiling p.1 p.2, coloredWordOfBoardTiling_mem_coloredBoardWords hp,
      coloredBoardTilingOfWord_coloredWordOfBoardTiling hp⟩

/-- `#(coloredBoardTilings a n) = #(coloredBoardWords a n)`. -/
theorem card_coloredBoardTilings_eq_card_coloredBoardWords (a : ℕ → ℕ) (n : ℕ) :
    #(coloredBoardTilings a n) = #(coloredBoardWords a n) := by
  rw [coloredBoardTilings_def]
  refine @Finset.card_image_of_injOn _ _ (coloredBoardWords a n) (coloredBoardTilingOfWord n)
    (Classical.decEq _) fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_
  have h1 := coloredWordOfBoardTiling_coloredBoardTilingOfWord hw₁
  have h2 := coloredWordOfBoardTiling_coloredBoardTilingOfWord hw₂
  dsimp only at h1 h2
  rw [← h1, ← h2, hEq]

/-- The empty board has a unique `a`-colored tiling. -/
@[simp]
theorem card_coloredBoardTilings_zero (a : ℕ → ℕ) :
    #(coloredBoardTilings a 0) = 1 := by
  rw [card_coloredBoardTilings_eq_card_coloredBoardWords, coloredBoardWords_zero,
    Finset.card_singleton]

/-- When `a` takes values only in `{0, 1}`, forgetting the zero-valued colorings gives a
bijection from `a`-colored board tilings onto uncolored `{k | a k = 1}`-board tilings. -/
def coloredBoardTilingsEquivBoardTilings {a : ℕ → ℕ} (ha : ∀ k, a k = 0 ∨ a k = 1) (n : ℕ) :
    {p : Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ) // IsColoredBoardTiling a p.1 p.2} ≃
      {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling {k | a k = 1}} where
  toFun p := ⟨p.val.1, isBoardTiling_iff.mpr fun I hI ↦ by
    rcases isColoredBoardTiling_iff.mp p.property with ⟨hBT, hcol, _⟩
    refine ⟨(isBoardTiling_iff.mp hBT I hI).1, ?_⟩
    rcases ha (#I) with hk | hk
    · have hlt := hcol I hI
      omega
    · exact hk⟩
  invFun T := ⟨(T.val, fun _ ↦ 0), isColoredBoardTiling_iff.mpr
    ⟨T.property.mono (Set.subset_univ _), fun I hI ↦ by
      have hk : a (#I) = 1 := (isBoardTiling_iff.mp T.property I hI).2
      dsimp only
      omega, fun _ _ ↦ rfl⟩⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext I
    dsimp only
    rcases isColoredBoardTiling_iff.mp p.property with ⟨_, hcol, hcol0⟩
    by_cases hI : I ∈ p.val.1.parts
    · have hlt := hcol I hI
      rcases ha (#I) with hk | hk <;> omega
    · exact (hcol0 I hI).symm
  right_inv T := Subtype.ext rfl

@[simp]
theorem coe_coloredBoardTilingsEquivBoardTilings_apply {a : ℕ → ℕ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) (n : ℕ)
    (p : {p : Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ) //
      IsColoredBoardTiling a p.1 p.2}) :
    (coloredBoardTilingsEquivBoardTilings ha n p : Finpartition (Finset.Icc 1 n)) = p.val.1 := by
        rfl

@[simp]
theorem coe_coloredBoardTilingsEquivBoardTilings_symm_apply {a : ℕ → ℕ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) (n : ℕ)
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling {k | a k = 1}}) :
    ((coloredBoardTilingsEquivBoardTilings ha n).symm T :
      Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ)) = (T.val, fun _ ↦ 0) := by rfl

/-- When `a` takes values only in `{0, 1}`, `#(coloredBoardTilings a n)` equals
`#(boardTilings {k | a k = 1} n)`, deduced from `coloredBoardTilingsEquivBoardTilings`. -/
theorem card_coloredBoardTilings_eq_card_boardTilings {a : ℕ → ℕ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) (n : ℕ) :
    #(coloredBoardTilings a n) = #(boardTilings {k | a k = 1} n) := by
  classical
  have e₁ : ↥(coloredBoardTilings a n) ≃
      {p : Finpartition (Finset.Icc 1 n) × (Finset ℕ → ℕ) // IsColoredBoardTiling a p.1 p.2} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_coloredBoardTilings
  have e₂ : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling {k | a k = 1}} ≃
      ↥(boardTilings {k | a k = 1} n) :=
    Equiv.subtypeEquivRight fun _ ↦ mem_boardTilings.symm
  have hcard := Fintype.card_congr ((e₁.trans (coloredBoardTilingsEquivBoardTilings ha n)).trans e₂)
  simpa only [Fintype.card_coe] using hcard

end ColoredBoardTilings

/-! ### Integer-Indexed Colored Tiling Count and Recurrences -/

section ColoredTilingCount

/-- The integer-indexed `a`-colored board tiling count: `#(coloredBoardTilings a m.toNat)` for
`0 ≤ m` and `0` for `m < 0`. -/
noncomputable def coloredTilingCount (a : ℕ → ℕ) (m : ℤ) : ℕ :=
  if 0 ≤ m then #(coloredBoardTilings a m.toNat) else 0

/-- Definitional unfolding of `PaperLib.Finpartition.coloredTilingCount`. -/
theorem coloredTilingCount_def (a : ℕ → ℕ) (m : ℤ) :
    coloredTilingCount a m = if 0 ≤ m then #(coloredBoardTilings a m.toNat) else 0 := by rfl

@[simp, grind =]
theorem coloredTilingCount_ofNat (a : ℕ → ℕ) (n : ℕ) :
    coloredTilingCount a n = #(coloredBoardTilings a n) := by
  simp [coloredTilingCount]

/-- `coloredTilingCount a m` vanishes for every negative integer `m`. -/
theorem coloredTilingCount_of_neg (a : ℕ → ℕ) {m : ℤ} (hm : m < 0) :
    coloredTilingCount a m = 0 := by
  simp [coloredTilingCount, not_le.mpr hm]

/-- The empty board has exactly one `a`-colored tiling. -/
@[simp]
theorem coloredTilingCount_zero (a : ℕ → ℕ) : coloredTilingCount a 0 = 1 := by
  simp [coloredTilingCount]

/-- For `n : ℕ`, `coloredTilingCount a n = #(coloredBoardWords a n)`. -/
theorem coloredTilingCount_eq_card_coloredBoardWords (a : ℕ → ℕ) (n : ℕ) :
    coloredTilingCount a n = #(coloredBoardWords a n) := by
  rw [coloredTilingCount_ofNat, card_coloredBoardTilings_eq_card_coloredBoardWords]

/-- When `a` takes values only in `{0, 1}`, `coloredTilingCount a` coincides with
`boardTilingCount {k | a k = 1}` on all integers `m : ℤ`. -/
theorem coloredTilingCount_eq_boardTilingCount {a : ℕ → ℕ} (ha : ∀ k, a k = 0 ∨ a k = 1) (m : ℤ) :
    coloredTilingCount a m = boardTilingCount {k | a k = 1} m := by
  rw [coloredTilingCount_def, boardTilingCount_def]
  split_ifs
  · exact card_coloredBoardTilings_eq_card_boardTilings ha m.toNat
  · rfl

/-- **Full-history linear recurrence** for `coloredTilingCount a`: for every `n : ℕ` with `1 ≤ n`,
`coloredTilingCount a n = ∑ k ∈ Finset.Icc 1 n, a k * coloredTilingCount a (n - k)`. -/
theorem coloredTilingCount_eq_sum_Icc (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coloredTilingCount a n =
      ∑ k ∈ Finset.Icc 1 n, a k * coloredTilingCount a ((n : ℤ) - k) := by
  rw [coloredTilingCount_eq_card_coloredBoardWords]
  have hbiUnion :
      coloredBoardWords a n =
        (Finset.Icc 1 n).biUnion fun k ↦
          (Finset.range (a k)).biUnion fun c ↦
            (coloredBoardWords a (n - k)).image fun rest ↦ (k, c) :: rest := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, Finset.mem_image]
    refine ⟨fun hw ↦ ?_, fun ⟨k, ⟨hk1, hkn⟩, c, hc, rest, hrest, hw⟩ ↦ ?_⟩
    · cases w with
      | nil =>
        have hsum := (mem_coloredBoardWords.mp hw).1
        simp at hsum
        omega
      | cons p rest =>
        rcases cons_mem_coloredBoardWords_iff.mp hw with ⟨hk1, hkn, hc, hrest⟩
        exact ⟨p.1, ⟨hk1, hkn⟩, p.2, hc, rest, hrest, rfl⟩
    · subst hw
      exact cons_mem_coloredBoardWords_iff.mpr ⟨hk1, hkn, hc, hrest⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [Finset.card_biUnion]
    · have hinner :
          ∑ _c ∈ Finset.range (a k),
              #((coloredBoardWords a (n - k)).image fun rest ↦ (k, _c) :: rest) =
            ∑ _c ∈ Finset.range (a k), #(coloredBoardWords a (n - k)) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.card_image_of_injective _ ?_
        intro r₁ r₂ h
        exact (List.cons.inj h).2
      rw [hinner, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← coloredTilingCount_eq_card_coloredBoardWords,
        show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega]
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj (List.cons.inj hEq).1).2.symm
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_biUnion.mp hw₁ with ⟨_, _, hw₁'⟩
    rcases Finset.mem_image.mp hw₁' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hw₂ with ⟨_, _, hw₂'⟩
    rcases Finset.mem_image.mp hw₂' with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj (List.cons.inj hEq).1).1.symm

/-- Reindexed full-history linear recurrence over `Finset.range n`:
`coloredTilingCount a n = ∑ i ∈ Finset.range n, a (n - i) * coloredTilingCount a i`. -/
theorem coloredTilingCount_eq_sum_range (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coloredTilingCount a n =
      ∑ i ∈ Finset.range n, a (n - i) * coloredTilingCount a i := by
  rw [coloredTilingCount_eq_sum_Icc a hn]
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ hEq
    rcases Finset.mem_Icc.mp hk₁ with ⟨_, hk₁n⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨_, hk₂n⟩
    omega
  · intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    exact ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show n - (n - k) = k by omega, show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega]

/-- **Bounded-order Benjamin–Quinn recurrence**: if `a k = 0` for all `k > m`, then for every
integer `n ≥ 1`,
`coloredTilingCount a n = ∑ k ∈ Finset.Icc 1 m, a k * coloredTilingCount a (n - k)`. -/
theorem coloredTilingCount_eq_sum_Icc_of_le {a : ℕ → ℕ} {m : ℕ} (ha : ∀ k > m, a k = 0)
    {n : ℤ} (hn : 1 ≤ n) :
    coloredTilingCount a n =
      ∑ k ∈ Finset.Icc 1 m, a k * coloredTilingCount a (n - k) := by
  set n' : ℕ := n.toNat
  have hnn' : (n' : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hn'1 : 1 ≤ n' := by omega
  rw [← hnn', coloredTilingCount_eq_sum_Icc a hn'1]
  have hsub1 :
      ∑ k ∈ Finset.Icc 1 n' ∩ Finset.Icc 1 m, a k * coloredTilingCount a ((n' : ℤ) - k) =
        ∑ k ∈ Finset.Icc 1 n', a k * coloredTilingCount a ((n' : ℤ) - k) := by
    refine Finset.sum_subset Finset.inter_subset_left fun k hk hkm ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hgt : k > m := by
      by_contra hle
      exact hkm (Finset.mem_inter.mpr ⟨hk, Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hle⟩⟩)
    rw [ha k hgt, zero_mul]
  have hsub2 :
      ∑ k ∈ Finset.Icc 1 n' ∩ Finset.Icc 1 m, a k * coloredTilingCount a ((n' : ℤ) - k) =
        ∑ k ∈ Finset.Icc 1 m, a k * coloredTilingCount a ((n' : ℤ) - k) := by
    refine Finset.sum_subset Finset.inter_subset_right fun k hk hkn' ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hgt : (k : ℤ) > (n' : ℤ) := by
      by_contra hle
      exact hkn' (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hk⟩)
    rw [coloredTilingCount_of_neg a (by omega), mul_zero]
  rw [← hsub1, hsub2]

/-- Uniqueness of solutions to the full-history colored tiling recurrence on `ℤ`. -/
theorem eq_coloredTilingCount_of_recurrence {a : ℕ → ℕ} {A : ℤ → ℕ}
    (h0 : A 0 = 1) (hneg : ∀ m < 0, A m = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → A n = ∑ k ∈ Finset.Icc 1 n, a k * A ((n : ℤ) - k)) :
    ∀ m : ℤ, A m = coloredTilingCount a m := by
  intro m
  rcases lt_or_ge m 0 with hm | hm
  · rw [hneg m hm, coloredTilingCount_of_neg a hm]
  · set n : ℕ := m.toNat
    have hmn : (n : ℤ) = m := Int.toNat_of_nonneg hm
    rw [← hmn]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using h0
      · rw [hrec n hn, coloredTilingCount_eq_sum_Icc a hn]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hkn := (Finset.mem_Icc.mp hk).2
        rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, ih (n - k) (by omega)]

/-- Uniqueness of solutions to the bounded-order Benjamin–Quinn recurrence on `ℤ`. -/
theorem eq_coloredTilingCount_of_recurrence_bounded {a : ℕ → ℕ} {m : ℕ} (ha : ∀ k > m, a k = 0)
    {A : ℤ → ℕ} (h0 : A 0 = 1) (hneg : ∀ n < 0, A n = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n → A n = ∑ k ∈ Finset.Icc 1 m, a k * A (n - k)) :
    ∀ n : ℤ, A n = coloredTilingCount a n := by
  refine eq_coloredTilingCount_of_recurrence h0 hneg fun n hn ↦ ?_
  rw [hrec n (by omega)]
  have h1 :
      ∑ k ∈ Finset.Icc 1 m ∩ Finset.Icc 1 n, a k * A ((n : ℤ) - k) =
        ∑ k ∈ Finset.Icc 1 m, a k * A ((n : ℤ) - k) := by
    refine Finset.sum_subset Finset.inter_subset_left fun k hk hkn ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hgt : k > n := by
      by_contra hle
      exact hkn (Finset.mem_inter.mpr ⟨hk, Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hle⟩⟩)
    rw [hneg ((n : ℤ) - k) (by omega), mul_zero]
  have h2 :
      ∑ k ∈ Finset.Icc 1 m ∩ Finset.Icc 1 n, a k * A ((n : ℤ) - k) =
        ∑ k ∈ Finset.Icc 1 n, a k * A ((n : ℤ) - k) := by
    refine Finset.sum_subset Finset.inter_subset_right fun k hk hkm ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hgt : k > m := by
      by_contra hle
      exact hkm (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hle⟩, hk⟩)
    rw [ha k hgt, zero_mul]
  rw [← h1, h2]

end ColoredTilingCount

/-! ### Specializations and Non-Vacuity Witnesses -/

section SpecializationsAndWitnesses

/-- When only length-`1` tiles are allowed with `1` color, every board `[n]` has a unique tiling. -/
theorem coloredTilingCount_singleton_one (n : ℕ) :
    coloredTilingCount (fun k ↦ if k = 1 then 1 else 0) n = 1 := by
  have ha : ∀ k, (if k = 1 then 1 else 0) = 0 ∨ (if k = 1 then 1 else 0) = 1 := fun k ↦ by
    split_ifs <;> simp
  have hset : {k | (if k = 1 then 1 else 0) = 1} = ({1} : Set ℕ) := by
    ext k
    simp
  rw [coloredTilingCount_eq_boardTilingCount ha, hset, boardTilingCount_singleton_one]

/-- When every tile length `k ≥ 1` admits `1` color, the number of colored tilings of `[n]` is
`1` for `n = 0` and `2 ^ (n - 1)` for `n ≥ 1`. -/
theorem coloredTilingCount_all_one {n : ℕ} (hn : 1 ≤ n) :
    coloredTilingCount (fun _ ↦ 1) n = 2 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have hrec := coloredTilingCount_eq_sum_range (fun _ ↦ 1) (n := 1) le_rfl
      simpa using hrec
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hrec2 := coloredTilingCount_eq_sum_range (fun _ ↦ 1) (n := k + 2) (by omega)
      have hrec1 := coloredTilingCount_eq_sum_range (fun _ ↦ 1) (n := k + 1) (by omega)
      rw [Finset.sum_range_succ] at hrec2
      rw [← hrec1, one_mul, ← two_mul, ih (k + 1) (by omega) (by omega)] at hrec2
      simpa [pow_succ'] using hrec2

/-- Positive non-vacuity witness: `coloredBoardTilings` on `[3]` with `a 1 = 2`, `a 2 = 1` is
nontrivial (containing differently colored tilings). -/
instance instNontrivialColoredBoardTilings :
    Nontrivial
      {p : Finpartition (Finset.Icc 1 3) × (Finset ℕ → ℕ) //
        IsColoredBoardTiling (fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0) p.1 p.2} := by
  let a : ℕ → ℕ := fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0
  have hw₁ : [(1, 0), (1, 0), (1, 0)] ∈ coloredBoardWords a 3 :=
    mem_coloredBoardWords.mpr ⟨rfl, by simp [a]⟩
  have hw₂ : [(1, 1), (1, 0), (1, 0)] ∈ coloredBoardWords a 3 :=
    mem_coloredBoardWords.mpr ⟨rfl, by simp [a]⟩
  refine ⟨⟨coloredBoardTilingOfWord 3 [(1, 0), (1, 0), (1, 0)],
      isColoredBoardTiling_coloredBoardTilingOfWord hw₁⟩,
    ⟨coloredBoardTilingOfWord 3 [(1, 1), (1, 0), (1, 0)],
      isColoredBoardTiling_coloredBoardTilingOfWord hw₂⟩, fun hEq ↦ ?_⟩
  have hcol := congrArg (fun x ↦ x.val.2 {1}) hEq
  have hc₁ : (coloredBoardTilingOfWord 3 [(1, 0), (1, 0), (1, 0)]).2 {1} = 0 := by
    simp [coloredBoardTilingOfWord_def]
  have hc₂ : (coloredBoardTilingOfWord 3 [(1, 1), (1, 0), (1, 0)]).2 {1} = 1 := by
    simp [coloredBoardTilingOfWord_def]
  rw [hc₁, hc₂] at hcol
  exact Nat.zero_ne_one hcol

/-- Negative non-tautology witness: assigning color `2` on `{1}` when `a 1 = 2` fails
`IsColoredBoardTiling` and is excluded from `coloredBoardTilings`. -/
theorem not_mem_coloredBoardTilings_out_of_range :
    ((⊥ : Finpartition (Finset.Icc 1 1)), fun I : Finset ℕ ↦ if I = {1} then 2 else 0) ∉
      coloredBoardTilings (fun k ↦ if k = 1 then 2 else 0) 1 := by
  intro hmem
  have h := (isColoredBoardTiling_iff.mp (mem_coloredBoardTilings.mp hmem)).2.1 {1}
    (_root_.Finpartition.mem_bot_iff.mpr ⟨1, by simp, rfl⟩)
  simp at h

end SpecializationsAndWitnesses

end PaperLib.Finpartition
